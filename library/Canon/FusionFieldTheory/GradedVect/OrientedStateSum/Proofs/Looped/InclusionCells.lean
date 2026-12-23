/-
Closed cells of component inclusions, and of truncations.
-/
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.FusionFieldTheory.ClosedCells.StrictModels
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubPins

/-!
# Closed cells of component inclusions

A map which is levelwise a component inclusion is one on closed cells, so after it and a weak
equivalence homotopy classes of closed cells are cancelled.  The closed cells of dimension two of
a truncation are isomorphic to those of the diagram.

## Main results

* `FusionFieldTheory.isComponentInclusion_relLoopingMap_app`: the inclusion on closed cells.
* `FusionFieldTheory.eq_of_comp_closedCellsMap`: **cancelling it.**
* `FusionFieldTheory.isIso_truncationCells`: the closed cells of a truncation.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory

/-- Component inclusions induce component inclusions of closed cells. -/
theorem isComponentInclusion_relLoopingMap_app :
    ∀ (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{u} (n + k)} {v : U ⟶ X}
      {v' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v'),
      (∀ M, IsComponentInclusion (a.app M)) → (∀ M, IsComponentInclusion (b.app M)) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ, IsComponentInclusion ((relLoopingMap k a b h).app K) := by
  intro k
  induction k with
  | zero => intro n U X U' X' v v' a b h ha hb K; exact hb K
  | succ k ih =>
    intro n U X U' X' v v' a b h ha hb K
    exact ih ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h) (relUnit_comp_relHomMap a b h)
      (fun _ => ha _) (fun M => by
        dsimp only [relHomMap, hoPullbackFunctor.map]
        exact IsComponentInclusion.hoPullback_map (hb _)
          ((ha _).tensorHom (ha _)) ((hb _).tensorHom (hb _)) _ _) K

variable {n k : ℕ} {D A R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}

/-- **Homotopy classes of closed cells are cancelled after a component inclusion and a weak
equivalence.** -/
theorem eq_of_comp_closedCellsMap (ι : D ⟶ A) (η : A ⟶ R)
    (hι : ∀ m M, IsComponentInclusion ((ι.app m).app M))
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (kR : ∀ (m : SegalGamma) M, SSet.KanComplex ((R.obj m).obj M))
    (hη : ∀ (m : SegalGamma) M, IsWeakEquivalence ((η.app m).app M))
    {K : (Fin n → SimplexCategory)ᵒᵖ} {W : SSet.{u}} {a b : W ⟶ (closedCells k D).obj K}
    (h : HomotopyClass.mk (a ≫ (closedCellsMap k (ι ≫ η)).app K) =
      HomotopyClass.mk (b ≫ (closedCellsMap k (ι ≫ η)).app K)) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  have := kanComplex_closedCells_obj k A kA K
  have := kanComplex_closedCells_obj k R kR K
  rw [closedCellsMap_comp, NatTrans.comp_app, ← Category.assoc, ← Category.assoc] at h
  have hi : IsComponentInclusion ((closedCellsMap k ι).app K) :=
    isComponentInclusion_relLoopingMap_app k _ _ _ (hι _) (hι _) K
  exact hi.homotopyClass_eq
    (eq_of_comp_isWeakEquivalence (isWeakEquivalence_closedCellsMap_app k η kA kR hη K) h)

section Truncation

variable {n n' : ℕ} (F : (Fin n' → SimplexCategory) ⥤ (Fin n → SimplexCategory))

/-- An isomorphism stays one between equalities of objects. -/
theorem isIso_eqToHom_comp {C : Type*} [Category C] {a b c d : C} (p : a = b) (q : c = d)
    {f : b ⟶ c} (h : IsIso f) : IsIso (eqToHom p ≫ f ≫ eqToHom q) := by
  subst p q
  simpa using h

/-- Isomorphisms induce isomorphisms of closed cells. -/
theorem isIso_relLoopingMap_app (k : ℕ) {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{0} (n + k)}
    {v : U ⟶ X} {v' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : v ≫ b = a ≫ v') [IsIso a]
    [IsIso b] (K : (Fin n → SimplexCategory)ᵒᵖ) : IsIso ((relLoopingMap k a b h).app K) :=
  haveI : IsIso (Arrow.homMk (f := Arrow.mk v) (g := Arrow.mk v') a b h.symm) :=
    (Arrow.isoMk (f := Arrow.mk v) (g := Arrow.mk v') (asIso a) (asIso b) h.symm).isIso_hom
  haveI : IsIso (relLoopingMap k a b h) := Functor.map_isIso _ _
  NatIso.isIso_app_of_isIso _ K

/-- Restriction of closed cells is invertible. -/
theorem isIso_restrictCells : ∀ (k : ℕ) {U X : NUpleSimplicialSpace.{0} (n + k)} (v : U ⟶ X)
    (K : Fin n' → SimplexCategory), IsIso (restrictCells F k v K) := by
  intro k
  induction k with
  | zero => intro U X v K; exact IsIso.id _
  | succ k ih =>
    intro U X v K
    have : ∀ L, IsIso ((frontArrows F k v).app L) := fun L ↦ by
      unfold frontArrows
      dsimp only
      refine @CosliceTwo.isIso_hoPullback_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ <;>
        exact IsIso.id _
    have : IsIso (frontArrows F k v) := NatIso.isIso_of_isIso_app _
    have h := isIso_relLoopingMap_app k (𝟙 _) (frontArrows F k v) (relUnit_comp_frontArrows F k v)
      (op K)
    have := ih (relUnit (n := n + k) v) K
    unfold restrictCells
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h this

/-- Restriction along an equal functor is invertible. -/
theorem isIso_restrictCellsOfEq {k : ℕ}
    {G : (Fin (n' + k) → SimplexCategory) ⥤ (Fin (n + k) → SimplexCategory)}
    (e : frontIndex F k = G) {U X : NUpleSimplicialSpace.{0} (n + k)} (v : U ⟶ X)
    (K : Fin n' → SimplexCategory) : IsIso (restrictCellsOfEq F e v K) := by
  subst e
  have := isIso_restrictCells F k v K
  unfold restrictCellsOfEq
  infer_instance

/-- **The closed cells of dimension two of a truncation are those of the diagram.** -/
theorem isIso_truncationCells (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)) :
    IsIso (truncationCells A rfl) := by
  unfold truncationCells restrictClosedCells
  exact isIso_eqToHom_comp _ _ (isIso_restrictCellsOfEq
    ((Functor.const (Fin 0 → SimplexCategory)).obj (zeroIndex 1))
    frontIndex_appendZero (A.map (SegalGamma.unitHom (1 : ℕ))) (zeroIndex 0))

end Truncation

end FusionFieldTheory
