/-
Morphisms of families and their components.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant

/-!
# Morphisms of families from their components

* `FactorizationHomology.Bridge.slot`: the component of a member with a given index.
* `FactorizationHomology.Bridge.hom_ext_slots`, `exists_hom_of_slots`, `continuous_slot`,
  `continuous_of_slots`: morphisms of families are their index maps and components, continuously.
-/

open CategoryTheory InfinityCat Topology

noncomputable section

namespace FactorizationHomology.Bridge

universe u

open OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {X Y Z : Fam U hC}

/-- The component of a member with a given index. -/
def slot (F : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1} (h : Fam.Hom.index F i = some j) :
    X.2 i ⟶ Y.2 j :=
  (Fam.Hom.exists_of_index_eq_some F h).choose

theorem slot_spec (F : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1} (h : Fam.Hom.index F i = some j) :
    F.1 i = Sum.inr ⟨j, slot F h⟩ :=
  (Fam.Hom.exists_of_index_eq_some F h).choose_spec

theorem slot_eq (F : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1} (h : Fam.Hom.index F i = some j)
    {f : X.2 i ⟶ Y.2 j} (hf : F.1 i = Sum.inr ⟨j, f⟩) : slot F h = f :=
  eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((slot_spec F h).symm.trans hf))).2

theorem slot_congr {F G : X ⟶ Y} (e : F = G) {i : Fin X.1} {j : Fin Y.1}
    (h : Fam.Hom.index F i = some j) (h' : Fam.Hom.index G i = some j) : slot F h = slot G h' := by
  subst e
  rfl

theorem slot_comp (F : X ⟶ Y) (G : Y ⟶ Z) {i : Fin X.1} {j : Fin Y.1} {l : Fin Z.1}
    (h : Fam.Hom.index F i = some j) (h' : Fam.Hom.index G j = some l)
    (h'' : Fam.Hom.index (F ≫ G) i = some l) : slot (F ≫ G) h'' = slot F h ≫ slot G h' :=
  slot_eq _ _ ((Fam.compComponent_eq_inr_iff _ _ _ _).2
    ⟨j, _, _, slot_spec F h, slot_spec G h', rfl⟩)

theorem slot_id {i : Fin X.1} (h : Fam.Hom.index (𝟙 X) i = some i) : slot (𝟙 X) h = 𝟙 _ :=
  slot_eq _ _ rfl

theorem injective_slot (F : X ⟶ Y) {i : Fin X.1} {j : Fin Y.1}
    (h : Fam.Hom.index F i = some j) : Function.Injective (U.map (slot F h)) :=
  F.2.1 i j _ (slot_spec F h)

theorem disjoint_slot (F : X ⟶ Y) {i i' : Fin X.1} (hne : i ≠ i') {j : Fin Y.1}
    (h : Fam.Hom.index F i = some j) (h' : Fam.Hom.index F i' = some j) :
    Disjoint (Set.range (U.map (slot F h))) (Set.range (U.map (slot F h'))) :=
  F.2.2 i i' j _ _ hne (slot_spec F h) (slot_spec F h')

/-- Morphisms with one index map and the same components are equal. -/
theorem hom_ext_slots {F G : X ⟶ Y} (e : Fam.Hom.index F = Fam.Hom.index G)
    (h : ∀ i j (hF : Fam.Hom.index F i = some j) (hG : Fam.Hom.index G i = some j),
      slot F hF = slot G hG) : F = G := by
  refine Subtype.ext (funext fun i => ?_)
  rcases hi : Fam.Hom.index F i with _ | j
  · rcases hF : F.1 i with c | s
    · rcases hG : G.1 i with c' | s'
      · rfl
      · exact absurd ((Fam.Hom.index_of_eq_inr G hG).symm.trans ((congrFun e i).symm.trans hi))
          (Option.some_ne_none _)
    · exact absurd ((Fam.Hom.index_of_eq_inr F hF).symm.trans hi) (Option.some_ne_none _)
  · rw [slot_spec F hi, slot_spec G ((congrFun e i).symm.trans hi), h i j hi]

/-- Components with injective maps and disjoint images give a morphism. -/
theorem exists_hom_of_slots (α : Fin X.1 → Option (Fin Y.1))
    (f : ∀ i j, α i = some j → (X.2 i ⟶ Y.2 j))
    (hinj : ∀ i j h, Function.Injective (U.map (f i j h)))
    (hdisj : ∀ i i', i ≠ i' → ∀ j h h',
      Disjoint (Set.range (U.map (f i j h))) (Set.range (U.map (f i' j h')))) :
    ∃ F : X ⟶ Y, Fam.Hom.index F = α ∧
      ∀ i j (h : α i = some j) (hF : Fam.Hom.index F i = some j), slot F hF = f i j h := by
  let c (i : Fin X.1) : Fam.Component X Y i :=
    if h : (α i).isSome then Sum.inr ⟨(α i).get h, f i _ (Option.some_get h).symm⟩
    else Sum.inl PUnit.unit
  have hc : ∀ i j (h : α i = some j), c i = Sum.inr ⟨j, f i j h⟩ := fun i j h => by
    have hs : (α i).isSome := by rw [h]; rfl
    have key : ∀ j' (h' : α i = some j'),
        (Sum.inr ⟨j', f i j' h'⟩ : Fam.Component X Y i) = Sum.inr ⟨j, f i j h⟩ := fun j' h' => by
      obtain rfl := Option.some_injective _ (h'.symm.trans h)
      rfl
    exact (dif_pos hs).trans (key _ _)
  have hidx : ∀ i j g, c i = Sum.inr ⟨j, g⟩ → ∃ h, f i j h = g := fun i j g hg => by
    by_cases hs : (α i).isSome
    · have h₀ : α i = some ((α i).get hs) := (Option.some_get hs).symm
      have e := Sum.inr.inj ((hc i _ h₀).symm.trans hg)
      have hj : (α i).get hs = j := congrArg Sigma.fst e
      refine ⟨hj ▸ h₀, eq_of_heq (Sigma.mk.inj (Sum.inr.inj
        ((hc i j (hj ▸ h₀)).symm.trans hg))).2⟩
    · exact absurd ((dif_neg hs).symm.trans hg) Sum.inl_ne_inr
  let F : X ⟶ Y := ⟨c, fun i j g hg => by
    obtain ⟨h, rfl⟩ := hidx i j g hg
    exact hinj i j h, fun i i' j g g' hne hg hg' => by
    obtain ⟨h, rfl⟩ := hidx i j g hg
    obtain ⟨h', rfl⟩ := hidx i' j g' hg'
    exact hdisj i i' hne j h h'⟩
  have hFα : Fam.Hom.index F = α := funext fun i => by
    rcases hi : α i with _ | j
    · exact Fam.Hom.index_of_eq_inl F (dif_neg (by rw [hi]; simp))
    · exact Fam.Hom.index_of_eq_inr F (hc i j hi)
  exact ⟨F, hFα, fun i j h hF => slot_eq F hF (hc i j h)⟩

/-- The components of a continuous family are continuous. -/
theorem continuous_slot {T : Type*} [TopologicalSpace T] {φ : T → (X ⟶ Y)} (hφ : Continuous φ)
    {i : Fin X.1} {j : Fin Y.1} (h : ∀ t, Fam.Hom.index (φ t) i = some j) :
    Continuous fun t => slot (φ t) (h t) := by
  refine (IsEmbedding.sigmaMk (σ := fun j : Fin Y.1 => (X.2 i ⟶ Y.2 j))
    (i := j)).isInducing.continuous_iff.2 ?_
  refine IsInducing.continuous_iff
    (IsEmbedding.inr (X := PUnit.{u + 1})
      (Y := Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j))).isInducing |>.2 ?_
  exact ((continuous_apply i).comp (continuous_subtype_val.comp hφ)).congr fun t =>
    slot_spec (φ t) (h t)

/-- A family with constant index map and continuous components is continuous. -/
theorem continuous_of_slots {T : Type*} [TopologicalSpace T] {φ : T → (X ⟶ Y)}
    (α : Fin X.1 → Option (Fin Y.1)) (hα : ∀ t, Fam.Hom.index (φ t) = α)
    (h : ∀ i j (hi : α i = some j),
      Continuous fun t => slot (φ t) ((congrFun (hα t) i).trans hi)) :
    Continuous φ := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  rcases hi : α i with _ | j
  · refine (continuous_const (y := (Sum.inl PUnit.unit : Fam.Component X Y i))).congr fun t => ?_
    rcases hF : (φ t).1 i with c | s
    · exact hF.symm
    · exact absurd ((Fam.Hom.index_of_eq_inr _ hF).symm.trans ((congrFun (hα t) i).trans hi))
        (Option.some_ne_none _)
  · have hc : Continuous fun t =>
        (Sum.inr ⟨j, slot (φ t) ((congrFun (hα t) i).trans hi)⟩ : Fam.Component X Y i) :=
      continuous_inr.comp (continuous_sigmaMk.comp (h i j hi))
    exact hc.congr fun t => (slot_spec (φ t) ((congrFun (hα t) i).trans hi)).symm

end FactorizationHomology.Bridge

end
