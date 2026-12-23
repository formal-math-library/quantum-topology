import Canon.Lemmas.HigherFusion.Condensation.FreeReplacement.SegalShapes
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Inner anodyne maps restrict by trivial fibrations into a Segal space

A simplicial set is a diagram of sets on the opposite of the simplex category, so it has a space
of maps into a simplicial space. For a Segal space with fibrant restrictions, restriction along
an inner anodyne map is a trivial fibration.

The Segal condition says this of the union of the faces before and after a vertex of a simplex.
Adding the faces opposite to the other vertices one after the other keeps it true, and ends with
a horn.

## Main definitions

* `Checks.FunctorSpace.splitShape`: the faces before and after a vertex of a simplex, with some
  of the faces opposite to the other vertices.

## Main results

* `Checks.FunctorSpace.hasLiftingProperty_res_iff`: lifting against a restriction is lifting of
  the map of shapes.
* `Checks.FunctorSpace.rlp_res_of_innerAnodyne`: restriction along inner anodyne maps.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherCat HigherFusion

universe u

namespace Checks.FunctorSpace

section Lifting

variable {D : Type} [SmallCategory D] {S T : D ⥤ Type u} {H : D ⥤ SSet.{u}} {K L : SSet.{u}}

/-- Maps into the space of maps out of a shape are maps of the shape into the sets of maps. -/
def homEquiv (S : D ⥤ Type u) (H : D ⥤ SSet.{u}) (K : SSet.{u}) :
    (K ⟶ shapeSpace S H) ≃ (S ⟶ H ⋙ coyoneda.obj (op K)) where
  toFun f :=
    { app := fun d => ↾fun s =>
        { app := fun q => ↾fun k => shapeSpace.value (f.app q k) s
          naturality := fun q q' θ => by
            ext k
            exact congrArg (fun t : (shapeSpace S H).obj q' => shapeSpace.value t s)
              (NatTrans.naturality_apply f θ k) }
      naturality := fun d d' g => by
        ext s
        refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun k => ?_
        exact NatTrans.naturality_apply (f.app q k : S ⟶ H.flip.obj q) g s }
  invFun φ :=
    { app := fun q => ↾fun k =>
        { app := fun d => ↾fun s => (φ.app d s : K ⟶ H.obj d).app q k
          naturality := fun d d' g => by
            ext s
            exact congrArg (fun t : K ⟶ H.obj d' => t.app q k) (NatTrans.naturality_apply φ g s) }
      naturality := fun q q' θ => by
        refine ConcreteCategory.hom_ext _ _ fun k => shapeSpace.hom_ext fun d s => ?_
        exact NatTrans.naturality_apply (φ.app d s : K ⟶ H.obj d) θ k }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map of simplicial sets lifts against restriction along a map of shapes exactly when the map
of shapes lifts against restriction along the map of simplicial sets. -/
theorem hasLiftingProperty_res_iff (α : S ⟶ T) (j : K ⟶ L) :
    HasLiftingProperty j (shapeSpace.res α H) ↔
      HasLiftingProperty α (Functor.whiskerLeft H (coyoneda.map j.op)) := by
  constructor
  · refine fun h => ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq ((homEquiv T H K).symm b) j (shapeSpace.res α H)
        ((homEquiv S H L).symm a) := ⟨(homEquiv S H K).injective sq.w.symm⟩
    exact CommSq.HasLift.mk' ⟨homEquiv T H L sq'.lift,
      congrArg (homEquiv S H L) sq'.fac_right, congrArg (homEquiv T H K) sq'.fac_left⟩
  · refine fun h => ⟨fun {a b} sq => ?_⟩
    have sq' : CommSq (homEquiv S H L b) α (Functor.whiskerLeft H (coyoneda.map j.op))
        (homEquiv T H K a) := ⟨congrArg (homEquiv S H K) sq.w.symm⟩
    exact CommSq.HasLift.mk' ⟨(homEquiv T H L).symm sq'.lift,
      (homEquiv T H K).injective sq'.fac_right, (homEquiv S H L).injective sq'.fac_left⟩

end Lifting

/-- The faces of a simplex before and after the vertex `p`, with the faces opposite to the
vertices in `A`. -/
def splitShape {n : ℕ} (p : Fin (n + 1)) (A : Set (Fin (n + 1))) :
    Subfunctor (corepresented.{u} (op ⦋n⦌)) where
  obj _ := {x | (∀ t, x.down.unop.toOrderHom t ≤ p) ∨ (∀ t, p ≤ x.down.unop.toOrderHom t) ∨
    ∃ a ∈ A, ∀ t, x.down.unop.toOrderHom t ≠ a}
  map f _ := Or.imp (fun h _ => h _) (Or.imp (fun h _ => h _)
    fun ⟨a, ha, h⟩ => ⟨a, ha, fun t => h (f.unop.toOrderHom t)⟩)

/-- A simplex lies in the image of a face when it factors through it. -/
theorem mem_range_map_iff {a b : SimplexCategory} (f : a ⟶ b) {d : SimplexCategoryᵒᵖ}
    (x : (corepresented.{u} (op b)).obj d) :
    x ∈ (Subfunctor.range (corepresented.map.{u} f.op)).obj d ↔
      ∃ y : d.unop ⟶ a, y ≫ f = x.down.unop :=
  ⟨fun ⟨y, hy⟩ => ⟨y.down.unop, congrArg (fun z => z.down.unop) hy⟩,
    fun ⟨y, hy⟩ => ⟨ULift.up y.op, ULift.ext _ _ (Quiver.Hom.unop_inj hy)⟩⟩

/-- A simplex with values in an interval factors through it. -/
theorem exists_comp_subinterval_iff {n j l : ℕ} (h : j + l ≤ n) {a : SimplexCategory}
    (x : a ⟶ ⦋n⦌) : (∃ y, y ≫ SimplexCategory.subinterval j l h = x) ↔
      ∀ t, j ≤ (x.toOrderHom t).val ∧ (x.toOrderHom t).val ≤ j + l := by
  constructor
  · rintro ⟨y, rfl⟩ t
    have : (y.toOrderHom t).val ≤ l := (y.toOrderHom t).is_le
    change j ≤ (y.toOrderHom t).val + j ∧ (y.toOrderHom t).val + j ≤ j + l
    omega
  · intro hx
    refine ⟨SimplexCategory.Hom.mk ⟨fun t => ⟨(x.toOrderHom t).val - j, ?_⟩, fun s t hst => ?_⟩, ?_⟩
    · have := hx t
      change _ < l + 1
      omega
    · exact Fin.le_def.2 (Nat.sub_le_sub_right (Fin.le_def.1 (x.toOrderHom.monotone hst)) j)
    · ext t
      exact Nat.sub_add_cancel (hx t).1

/-- Without further faces the shape is the spine of the two intervals. -/
theorem splitShape_empty (m j : ℕ) (hm : m < m + j + 1) : splitShape.{u} ⟨m, hm⟩ ∅ =
    gluedShape (SimplexCategory.subinterval (n := m + j) 0 m (by omega)).op
      (SimplexCategory.subinterval (n := m + j) m j le_rfl).op := by
  ext d x
  refine Iff.trans ?_ (or_congr (mem_range_map_iff _ x) (mem_range_map_iff _ x)).symm
  rw [exists_comp_subinterval_iff, exists_comp_subinterval_iff]
  refine or_congr (forall_congr' fun t => ?_) ⟨?_, fun h => Or.inl fun t => (h t).1⟩
  · rw [zero_add]
    exact (and_iff_right (Nat.zero_le _)).symm
  · rintro (h | ⟨_, h, -⟩)
    · exact fun t => ⟨h t, (x.down.unop.toOrderHom t).is_le⟩
    · exact h.elim

/-- The part of the shape on a face that contains `p`. -/
theorem comp_δ_mem_splitShape_iff {n : ℕ} {a : Fin (n + 2)} (p : Fin (n + 1))
    {A : Set (Fin (n + 2))} (ha : a ∉ A) {d : SimplexCategoryᵒᵖ}
    (y : (corepresented.{u} (op ⦋n⦌)).obj d) :
    (corepresented.map.{u} (SimplexCategory.δ a).op).app d y ∈
        (splitShape (a.succAbove p) A).obj d ↔
      y ∈ (splitShape p (a.succAbove ⁻¹' A)).obj d := by
  refine or_congr (forall_congr' fun t => ?_) (or_congr (forall_congr' fun t => ?_) ?_)
  · exact Fin.succAbove_le_succAbove_iff
  · exact Fin.succAbove_le_succAbove_iff
  · constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq (fun e : b = a => ha (e ▸ hb))
      exact ⟨b, hb, fun t e => h t (congrArg a.succAbove e)⟩
    · rintro ⟨b, hb, h⟩
      exact ⟨a.succAbove b, hb, fun t e => h t (Fin.succAbove_right_injective e)⟩

/-- An inner horn is the shape of all faces opposite to other vertices. -/
theorem nonempty_horn_iso_splitShape {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i) (hn : i < Fin.last n) :
    Nonempty (Arrow.mk (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).ι ≅
      Arrow.mk (splitShape.{u} i {i}ᶜ).ι) := by
  let e (d : SimplexCategoryᵒᵖ) : (Δ[n] : SSet.{u}).obj d ≃ (corepresented.{u} (op ⦋n⦌)).obj d :=
    SSet.stdSimplex.objEquiv.trans (Quiver.Hom.opEquiv.trans Equiv.ulift.symm)
  have h (d : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj d) :
      x ∈ (Λ[n, i] : (Δ[n] : SSet.{u}).Subcomplex).obj d ↔
        e d x ∈ (splitShape.{u} i {i}ᶜ).obj d := by
    rw [SSet.mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    constructor
    · rintro ⟨a, ha⟩
      exact Or.inr (Or.inr ⟨a, fun h => ha (Or.inr h), fun t h => ha (Or.inl ⟨t, h⟩)⟩)
    · rintro (h | h | ⟨a, ha, h⟩)
      · exact ⟨Fin.last n, fun h' => h'.elim (fun ⟨t, ht⟩ => (h t).not_gt (ht.symm ▸ hn)) hn.ne'⟩
      · exact ⟨0, fun h' => h'.elim (fun ⟨t, ht⟩ => (h t).not_gt (ht.symm ▸ h₀)) h₀.ne⟩
      · exact ⟨a, fun h' => h'.elim (fun ⟨t, ht⟩ => h t ht) ha⟩
  exact ⟨Arrow.isoMk (NatIso.ofComponents fun d => Equiv.toIso ((e d).subtypeEquiv (h d)))
    (NatIso.ofComponents fun d => Equiv.toIso (e d))⟩

section Segal

variable {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (hY : HasFibrantRestrictions Y) (hS : IsSegalSpace Y)

include hY hS

/-- The Segal condition: restriction to the faces before and after a vertex. -/
theorem rlp_res_splitShape_empty {n : ℕ} (p : Fin (n + 1)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (splitShape p ∅).ι Y) := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hp)
  rw [splitShape_empty]
  exact (isHomotopyPullback_iff_rlp_gap (H := Y)
    (SimplexCategory.subinterval (n := p + j) 0 p (by omega)).op
    (SimplexCategory.subinterval (n := p + j) p j le_rfl).op
    (g₁ := (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
    (g₂ := (SimplexCategory.const ⦋0⦌ ⦋j⦌ 0).op)
    (by
      rw [← op_comp, ← op_comp]
      congr 1
      ext t
      change (Fin.last p).val + 0 = 0 + p
      simp)
    (fun d x y e => by
      obtain ⟨z, hx, hy⟩ := subinterval_meet p j d.unop x.unop y.unop
        (congrArg Quiver.Hom.unop e)
      exact ⟨z.op, Quiver.Hom.unop_inj hx, Quiver.Hom.unop_inj hy⟩) hY
    fun d => hS.1 d.unop.len).1 (hS.2 p j)

/-- Restriction of simplices to the faces before and after a vertex, with any faces opposite to
other vertices, is a trivial fibration. -/
theorem rlp_res_splitShape {n : ℕ} (p : Fin (n + 1)) {A : Set (Fin (n + 1))} (hp : p ∉ A) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res (splitShape p A).ι Y) := by
  induction n with
  | zero =>
    obtain rfl : A = ∅ := Set.eq_empty_iff_forall_notMem.2 fun a ha =>
      hp ((Subsingleton.elim (α := Fin 1) a p) ▸ ha)
    exact rlp_res_splitShape_empty hY hS p
  | succ n ih =>
    induction A, A.toFinite using Set.Finite.induction_on with
    | empty => exact rlp_res_splitShape_empty hY hS p
    | @insert a A ha _ ihA =>
      have hpA : p ∉ A := fun h => hp (Or.inr h)
      obtain ⟨p, rfl⟩ := Fin.exists_succAbove_eq (fun e : p = a => hp (Or.inl e))
      have h₁ := ih p (A := a.succAbove ⁻¹' A) hpA
      let δ' := corepresented.map.{u} (SimplexCategory.δ a).op
      have hle : splitShape.{u} (a.succAbove p) A ≤ splitShape (a.succAbove p) (insert a A) :=
        fun _ _ => Or.imp id (Or.imp id fun ⟨b, hb, h⟩ => ⟨b, Or.inr hb, h⟩)
      have hδ : Subfunctor.range δ' ≤ splitShape (a.succAbove p) (insert a A) := by
        rintro d _ ⟨y, rfl⟩
        exact Or.inr (Or.inr ⟨a, Or.inl rfl, fun t => Fin.succAbove_ne a _⟩)
      have hα : Subfunctor.range ((splitShape p (a.succAbove ⁻¹' A)).ι ≫ δ') ≤
          splitShape (a.succAbove p) A := by
        rintro d _ ⟨y, rfl⟩
        exact (comp_δ_mem_splitShape_iff p ha y.1).2 y.2
      have sq := shapeSpace.isPullback_of_glued (H := Y) (Subfunctor.lift _ hα)
        (splitShape p (a.succAbove ⁻¹' A)).ι (Subfunctor.homOfLe hle) (Subfunctor.lift δ' hδ) rfl
        (by
          rintro d ⟨x, h | h | ⟨b, rfl | hb, h⟩⟩
          · exact Or.inl ⟨⟨x, Or.inl h⟩, rfl⟩
          · exact Or.inl ⟨⟨x, Or.inr (Or.inl h)⟩, rfl⟩
          · exact Or.inr ⟨ULift.up (SimplexCategory.factor_δ x.down.unop b).op, Subtype.ext
              (ULift.ext _ _ (Quiver.Hom.unop_inj (SimplexCategory.factor_δ_spec _ b h)))⟩
          · exact Or.inl ⟨⟨x, Or.inr (Or.inr ⟨b, hb, h⟩)⟩, rfl⟩)
        (fun d x y h => Subtype.ext (congrArg Subtype.val h :))
        (fun d x y h => injective_corepresented_map (SimplexCategory.δ a).op d
          (congrArg Subtype.val h))
        (fun d x y h => by
          have e : x.1 = δ'.app d y := congrArg Subtype.val h
          exact ⟨⟨y, (comp_δ_mem_splitShape_iff p ha y).1 (e ▸ x.2)⟩, Subtype.ext e.symm, rfl⟩)
      have h₂ := MorphismProperty.of_isPullback sq.flip h₁
      have := hY _ (splitShape (a.succAbove p) (insert a A))
      refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
        ((isWeakEquivalence_of_rlp_monomorphisms h₂).of_comp_right ?_)
      rw [← shapeSpace.res_comp]
      exact isWeakEquivalence_of_rlp_monomorphisms (ihA hpA)

/-- **Inner anodyne maps.** Restriction along an inner anodyne map is a trivial fibration into a
Segal space with fibrant restrictions. -/
theorem rlp_res_of_innerAnodyne {S T : SSet.{u}} (α : S ⟶ T)
    (hα : SSet.innerAnodyneExtensions α) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (shapeSpace.res α Y) := by
  intro K L j hj
  refine (hasLiftingProperty_res_iff α j).2 (hα _ ?_)
  rintro _ _ _ ⟨i, h₀, hn⟩
  obtain ⟨e⟩ := nonempty_horn_iso_splitShape h₀ hn
  have := (hasLiftingProperty_res_iff _ j).1 (rlp_res_splitShape hY hS i (A := {i}ᶜ)
    (fun h => h rfl) j hj)
  exact HasLiftingProperty.of_arrow_iso_left e.symm _

end Segal

end Checks.FunctorSpace
