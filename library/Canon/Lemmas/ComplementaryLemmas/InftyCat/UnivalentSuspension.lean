import Canon.CategoryTheory.Omega.Basic.InftyCat
import Canon.Lemmas.HigherCat.LoopingHybrid
import Canon.Lemmas.HigherCat.SuspensionComplete
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Suspensions of univalent ∞-categories

A space is a univalent ∞-category, and the categorical suspension of a univalent ∞-category is
univalent: its only invertible arrows are the identities of the two objects.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas.InftyCat

/-- The cells of a complete n-fold Segal space are univalent. -/
theorem hasUnivalentCells_of_complete : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n},
    IsCompleteNFoldSegal X → HasUnivalentCells X
  | 0, _, _ => trivial
  | n + 1, X, h => by
    refine ⟨?_, fun x y => hasUnivalentCells_of_complete ?_⟩
    · have e : zeroAfter 0 (zeroIndex (n + 1)) = zeroIndex (n + 1) :=
        funext fun j => by simp [zeroAfter, zeroIndex]
      have := h.2.2 0 (zeroIndex (n + 1))
      rwa [e] at this
    · have h' := IsHybrid.homSpace (m := 0) (X := X)
        ⟨h.1, h.2.1, fun i _ => h.2.2 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ x y
      exact ⟨h'.1, h'.2.1, fun i => h'.2.2.1 i (Nat.zero_le _)⟩

/-- Maps induced on spaces of arrows by isomorphisms. -/
noncomputable def homSpaceIsoOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (e : X ≅ Y)
    (x y : Y.Obj) : X.homSpace (objMap e.inv x) (objMap e.inv y) ≅ Y.homSpace x y :=
  have key {X : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ X} (hf : f = 𝟙 X) (x : X.Obj) :
      objMap f x = x := by rw [hf]; rfl
  have key' {X : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ X} (hf : f = 𝟙 X) {x y : X.Obj}
      (hx : objMap f x = x) (hy : objMap f y = y) :
      homSpaceMapOfEq f hx hy = 𝟙 (X.homSpace x y) := by
    subst hf
    exact homSpaceMapOfEq_id _ _ _ _
  { hom := homSpaceMapOfEq e.hom (key e.inv_hom_id x) (key e.inv_hom_id y)
    inv := homSpaceMapOfEq e.inv rfl rfl
    hom_inv_id := (homSpaceMapOfEq_comp _ _ _ _ _ _ (key e.hom_inv_id _)
      (key e.hom_inv_id _)).symm.trans (key' e.hom_inv_id _ _)
    inv_hom_id := (homSpaceMapOfEq_comp _ _ _ _ _ _ (key e.inv_hom_id _)
      (key e.inv_hom_id _)).symm.trans (key' e.inv_hom_id _ _) }

/-- Univalence of the cells is invariant under isomorphisms. -/
theorem hasUnivalentCells_of_iso : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n},
    (X ≅ Y) → HasUnivalentCells X → HasUnivalentCells Y
  | 0, _, _, _, _ => trivial
  | n + 1, _, _, e, h =>
    ⟨h.1.of_iso (Functor.isoWhiskerLeft (sliceFunctor 0 (zeroIndex (n + 1))).op e),
      fun x y => hasUnivalentCells_of_iso (homSpaceIsoOfEq e x y) (h.2 _ _)⟩

/-- An n-uple simplicial space without vertices has univalent cells. -/
theorem hasUnivalentCells_of_isEmpty : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n},
    (∀ k, IsEmpty ((X.obj k) _⦋0⦌)) → HasUnivalentCells X
  | 0, _, _ => trivial
  | n + 1, X, h => by
    refine ⟨⟨isSegalSpace_of_forall_isEmpty _ fun m => h _, ?_⟩, fun x => ((h _).false x).elim⟩
    have : IsEmpty ((invSpace (X.slice 0 (zeroIndex (n + 1))) : SSet.{u}) _⦋0⦌) :=
      ⟨fun x => (h _).false x.1⟩
    have := isIso_of_isEmpty_vertices (toInvSpace (X.slice 0 (zeroIndex (n + 1))))
    exact isWeakEquivalence_of_isIso _

/-- The suspension of an n-uple simplicial space with univalent cells has univalent cells. -/
theorem hasUnivalentCells_suspension {n : ℕ} {Z : NUpleSimplicialSpace.{u} n}
    [SSet.KanComplex (Z.obj (op (zeroIndex n)))] (hZ : HasUnivalentCells Z) :
    HasUnivalentCells (suspension.obj Z) := by
  refine ⟨?_, fun x y => ?_⟩
  · have h := isCompleteSegalSpace_suspension_curry_comp_evaluation Z (op (zeroIndex n))
    rw [curry_comp_evaluation (suspension.obj Z) (zeroIndex n) ⦋0⦌] at h
    have e : (consAt n ⦋0⦌).obj (zeroIndex n) = zeroIndex (n + 1) :=
      funext (Fin.cases rfl fun _ => rfl)
    rwa [e] at h
  · obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z x
    obtain ⟨j, rfl⟩ := exists_eq_suspensionPt Z y
    have := kanComplex_stdSimplex_zero.{u}
    have hp : HasUnivalentCells
        ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})) :=
      hasUnivalentCells_of_complete (isCompleteNFoldSegal_const_of_kanComplex n Δ[0])
    fin_cases i <;> fin_cases j
    · have := isIso_idHomMap_suspension Z 0
      exact hasUnivalentCells_of_iso (asIso (idHomMap (suspension.obj Z) (suspensionPt Z 0))) hp
    · have := isIso_suspensionToHom Z
      exact hasUnivalentCells_of_iso (asIso (suspensionToHom Z)) hZ
    · exact hasUnivalentCells_of_isEmpty (isEmpty_homSpace_suspension_one_zero Z)
    · have := isIso_idHomMap_suspension Z 1
      exact hasUnivalentCells_of_iso (asIso (idHomMap (suspension.obj Z) (suspensionPt Z 1))) hp

/-- A space is a univalent ∞-category. -/
theorem isUnivalent_ofSpace (K : SSet.{u}) [SSet.KanComplex K] :
    (ofSpace K).IsUnivalent :=
  fun n _ => hasUnivalentCells_of_complete (isCompleteNFoldSegal_const_of_kanComplex n K)

/-- **The suspension of a univalent ∞-category is univalent.** -/
theorem isUnivalent_susp {A : InftyCat.{u}} (hA : A.IsUnivalent) :
    A.susp.IsUnivalent
  | 0, h => absurd h Nat.zero_lt_one.not_ge
  | 1, _ => by
    have := A.kanComplex_stage_obj 0
    exact hasUnivalentCells_suspension (Z := A.stage 0) trivial
  | n + 2, _ => by
    have := A.kanComplex_stage_obj (n + 1)
    exact hasUnivalentCells_suspension (hA (n + 1) (Nat.succ_pos n))

end ComplementaryLemmas.InftyCat
