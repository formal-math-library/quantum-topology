/-
Morphisms that select members of a family of surfaces, and of a family of categories.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.PrTensor.OperadPairs
import Canon.Lemmas.PrOperad.Morphisms

/-!
# Selections of members

* `selectHom`: the morphism of families of surfaces along a partial map of indices that sends
  members to equal members.
* `inertHom_eq_pickHom`: the projection to a member is a selection.
* `selectCats`: the morphism of families of categories selecting and reordering members.
-/

universe w

open CategoryTheory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

/-- Equal morphisms give equal components. -/
theorem sigmaComponent_congr {X Y : SurfFam.{w}} {i : Fin X.1} {j : Fin Y.1} {f g : X.2 i ⟶ Y.2 j}
    (h : f = g) : (Sum.inr ⟨j, f⟩ : Fam.Component X Y i) = Sum.inr ⟨j, g⟩ :=
  h ▸ rfl

/-- The component of a selection. -/
def selectComponent {X Y : SurfFam.{w}} (i : Fin X.1) :
    ∀ o : Option (Fin Y.1), (∀ j, o = some j → X.2 i = Y.2 j) → Fam.Component X Y i
  | none, _ => Sum.inl PUnit.unit
  | some j, h => Sum.inr ⟨j, eqToHom (h j rfl)⟩

theorem eq_some_of_selectComponent {X Y : SurfFam.{w}} {i : Fin X.1} {j : Fin Y.1}
    {g : X.2 i ⟶ Y.2 j} : ∀ {o : Option (Fin Y.1)} {h : ∀ l, o = some l → X.2 i = Y.2 l},
      selectComponent i o h = Sum.inr ⟨j, g⟩ → o = some j
  | none, _, e => absurd e Sum.inl_ne_inr
  | some _, _, e => congrArg some (congrArg Sigma.fst (Sum.inr.inj e))

theorem selectComponent_eq_some {X Y : SurfFam.{w}} {i : Fin X.1} {j : Fin Y.1} :
    ∀ {o : Option (Fin Y.1)} (h : ∀ l, o = some l → X.2 i = Y.2 l) (e : o = some j),
      selectComponent i o h = Sum.inr ⟨j, eqToHom (h j e)⟩
  | _, _, rfl => rfl

theorem selectComponent_eq_none {X Y : SurfFam.{w}} {i : Fin X.1} :
    ∀ {o : Option (Fin Y.1)} (h : ∀ l, o = some l → X.2 i = Y.2 l) (_ : o = none),
      selectComponent i o h = Sum.inl PUnit.unit
  | _, _, rfl => rfl

/-- The morphism of families of surfaces that sends members to equal members. -/
def selectHom {X Y : SurfFam.{w}} (α : Fin X.1 → Option (Fin Y.1))
    (h : ∀ i j, α i = some j → X.2 i = Y.2 j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') : X ⟶ Y :=
  ⟨fun i => selectComponent i (α i) (h i),
    fun _ _ g _ => Surface.Hom.injective g,
    fun i i' j _ _ hne e e' =>
      absurd (hinj i i' j (eq_some_of_selectComponent e) (eq_some_of_selectComponent e')) hne⟩

/-- The index map of a selection. -/
theorem index_selectHom {X Y : SurfFam.{w}} (α : Fin X.1 → Option (Fin Y.1)) (h hinj) :
    Fam.Hom.index (selectHom α h hinj) = α := by
  funext i
  cases hi : α i with
  | none => exact Fam.Hom.index_of_eq_inl _ (selectComponent_eq_none (h i) hi)
  | some j => exact Fam.Hom.index_of_eq_inr _ (selectComponent_eq_some (h i) hi)

/-- A selection keeps the member. -/
theorem slot_selectHom {X Y : SurfFam.{w}} (α : Fin X.1 → Option (Fin Y.1)) (h hinj) {i : Fin X.1}
    {j : Fin Y.1} (hi : Fam.Hom.index (selectHom α h hinj) i = some j) :
    slot (selectHom α h hinj) hi =
      eqToHom (h i j (
        (congrFun (index_selectHom α h hinj) i).symm.trans hi)) := by
  exact slot_eq _ _ (selectComponent_eq_some (h i)
    ((congrFun (index_selectHom α h hinj) i).symm.trans hi))

/-- The selection of one member. -/
def pickHom (X : SurfFam.{w}) (j : Fin X.1) : X ⟶ surfSingle (X.2 j) :=
  selectHom (fun i => if i = j then some 0 else none)
    (fun i _ h => congrArg X.2 (by
      by_contra hne
      rw [if_neg hne] at h
      exact Option.some_ne_none _ h.symm))
    fun i i' _ h h' => by
      by_contra hne
      by_cases hi : i = j
      · rw [if_neg fun e => hne (hi.trans e.symm)] at h'
        exact Option.some_ne_none _ h'.symm
      · rw [if_neg hi] at h
        exact Option.some_ne_none _ h.symm

/-- The projection to a member is its selection. -/
theorem inertHom_eq_pickHom (X : SurfFam.{w}) (j : Fin X.1) : inertHom X j = pickHom X j :=
  hom_ext_slots ((index_inertHom X j).trans (index_selectHom _ _ _).symm) fun i l hF hG => by
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : i = j := by
      by_contra hne
      rw [congrFun (index_inertHom X j) i, if_neg hne] at hF
      exact Option.some_ne_none _ hF.symm
    rw [slot_inertHom X i hF]
    exact ((slot_selectHom _ _ _ hG).trans (eqToHom_refl _ _)).symm

variable {k : Type w} [CommRing k]

/-- A functor between equal categories. -/
def castCat {C D : Pr.{w, w, w+1} k} (h : C = D) : C.carrier ⥤ D.carrier :=
  match h with
  | rfl => 𝟭 _

theorem castCat_mem {C D : Pr.{w, w, w+1} k} (h : C = D) :
    (castCat h).Additive ∧ (castCat h).Linear k ∧
      Limits.PreservesColimitsOfSize.{w, w} (castCat h) := by
  subst h
  exact id_additive_linear_preservesColimits C

/-- The functor of a selection. -/
def selectFunctor {X Y : PrOp.Fam.{w} k} (σ : Fin Y.1 → Fin X.1)
    (h : ∀ j, X.2 (σ j) = Y.2 j) : X.total ⥤ Y.total :=
  Functor.pi' fun j => Pi.eval (fun i => X.cat i) (σ j) ⋙ castCat (h j)

/-- The morphism of families of categories that selects and reorders members. -/
def selectCats {X Y : PrOp.Fam.{w} k} (α : Fin X.1 → Option (Fin Y.1)) (σ : Fin Y.1 → Fin X.1)
    (hσ : ∀ j, α (σ j) = some j) (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i')
    (h : ∀ j, X.2 (σ j) = Y.2 j) : X ⟶ Y :=
  ⟨(fun o => o.bind α, selectFunctor σ h), rfl, fun j =>
    exists_multilinear_of_eval (X := X) (Y := Y) (fun o => o.bind α) _ j (σ j) (hσ j)
      (fun i hi => hinj i (σ j) j hi (hσ j)) (castCat (h j)) (castCat_mem (h j)) rfl⟩

/-- A selection followed by a projection has the index map of a projection. -/
theorem bind_index_proj {X Y : PrOp.Fam.{w} k} {α : Fin X.1 → Option (Fin Y.1)}
    {σ : Fin Y.1 → Fin X.1} (hσ : ∀ j, α (σ j) = some j)
    (hinj : ∀ i i' j, α i = some j → α i' = some j → i = i') (i : Fin X.1) (j : Fin Y.1) :
    (α i).bind (PrOp.Fam.Hom.index (Hom.proj Y j)) =
      PrOp.Fam.Hom.index (Hom.proj X (σ j)) i := by
  rw [Hom.index_proj X (σ j) i]
  by_cases h : i = σ j
  · rw [if_pos h, h, hσ j]
    exact Hom.index_proj_self Y j
  · rw [if_neg h]
    cases hi : α i with
    | none => rfl
    | some l =>
      refine Hom.index_proj_of_ne Y fun hl => h (hinj i (σ j) j ?_ (hσ j))
      rw [hi, hl]

/-- A selection followed by a projection is a projection with the index map. -/
theorem index_selectCats_comp_proj {X Y : PrOp.Fam.{w} k} (α : Fin X.1 → Option (Fin Y.1))
    (σ : Fin Y.1 → Fin X.1) (hσ hinj h) (i : Fin X.1) (j : Fin Y.1) :
    PrOp.Fam.Hom.index (selectCats (X := X) (Y := Y) α σ hσ hinj h ≫ Hom.proj Y j) i =
      PrOp.Fam.Hom.index (Hom.proj X (σ j)) i :=
  (PrOp.Fam.Hom.index_comp _ _ i).trans (bind_index_proj hσ hinj i j)

/-- The index map of a morphism followed by a projection. -/
theorem index_comp_proj {X Y : PrOp.Fam.{w} k} (f : X ⟶ Y) (j : Fin Y.1) (i : Fin X.1) :
    PrOp.Fam.Hom.index (f ≫ Hom.proj Y j) i =
      if PrOp.Fam.Hom.index f i = some j then some 0 else none := by
  rw [PrOp.Fam.Hom.index_comp]
  cases PrOp.Fam.Hom.index f i with
  | none => exact (if_neg fun h => nomatch h).symm
  | some l =>
    refine (Hom.index_proj Y j l).trans ?_
    by_cases h : l = j
    · rw [if_pos h, if_pos (congrArg some h)]
    · rw [if_neg h, if_neg fun e => h (Option.some_injective _ e)]

end FactorizationHomology.Bridge

end
