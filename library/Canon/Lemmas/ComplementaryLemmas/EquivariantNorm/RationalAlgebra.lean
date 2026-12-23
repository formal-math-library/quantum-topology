import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.AlgebraFamily
import Canon.Lemmas.ComplementaryLemmas.EquivariantNorm.VectorSpaces
import Canon.Lemmas.FurtherTheory.InfinityCat.RationalAlgebra
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Commutative algebras over the rational numbers with an action of a group

## Main definitions

* `ComplementaryLemmas.EquivariantNorm.actionAlgebra`: such an algebra as a functor from the group to the
  commutative algebras in the symmetric monoidal ∞-category of vector spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open SSet hiding Fam
open InfinityCat FoundationalLemmas.TensorPresentable RatVect
open InfinityCat.FurtherTheory.RationalAlgebra

noncomputable section

namespace ComplementaryLemmas.EquivariantNorm

variable (G : Type 1) [Group G] (R : Type) [CommRing R] [Algebra ℚ R] [MulSemiringAction G R]

variable {G} in
/-- The action of an element of the group as a linear map. -/
def act (g : G) : R →ₗ[ℚ] R :=
  (MulSemiringAction.toRingHom G R g).toRatAlgHom.toLinearMap

/-- The powers of a commutative algebra with an action. A map of pointed finite sets multiplies over
its fibres, and the group acts on the products. -/
def actionPowers : FinPtd.{1} × SingleObj G ⥤ Fam where
  obj p := power R p.1.card
  map f := ⟨f.1, fun j => (act R f.2).compMultilinearMap
    (MultilinearMap.mkPiAlgebra ℚ (Over f.1 j) R)⟩
  map_id p := hom_ext rfl fun j x => by
    refine (one_smul G _).trans (Finset.prod_eq_single (⟨j, rfl⟩ : Over some j)
      (fun i _ h => absurd (Subtype.ext (Option.some.inj i.2)) h)
      fun h => absurd (Finset.mem_univ _) h)
  map_comp f g := hom_ext rfl fun k x => by
    refine (mul_smul g.2 f.2 _).trans (congrArg (g.2 • ·) ?_)
    exact (congrArg (f.2 • ·) (prod_comp (R := R) f.1 g.1 k x)).trans Finset.smul_prod'

/-- The powers of a commutative algebra with an action, as a family over the finite pointed sets. -/
def actionFamily : finPointedNerve.{1} ⊗ nerve (SingleObj G) ⟶ nerve Fam :=
  { app _ := ↾fun s => (s.1.down ⋙ FinPtd.ofFinPointed.{1}).prod' s.2 } ≫
    nerveMapLift (actionPowers G R)

theorem actionFamily_comp : actionFamily G R ≫ vectorSpaces = fst _ _ := by
  have h : actionFamily G R ≫ vectorSpaces = fst _ _ ≫ nfinIso.inv ≫ nfinIso.hom := rfl
  rw [h, Iso.inv_hom_id, Category.comp_id]

theorem isCocartesianEdge_actionFamily (b : (nerve (SingleObj G)) _⦋0⦌)
    (f : finPointedNerve.{1} _⦋1⦌) (hf : FinPointed.inert f.down.hom) :
    IsCocartesianEdge vectorSpaces ((actionFamily G R).app _ (f, (nerve (SingleObj G)).σ 0 b)) := by
  have h : (actionFamily G R).app _ (f, (nerve (SingleObj G)).σ 0 b) =
      (nerveMap (powers R)).app _ (nfinIso.inv.app _ f) := by
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective b
    exact RatVect.hom_ext rfl fun j x => one_smul G (_ : R)
  rw [h]
  refine isCocartesianEdge_of_iso (Iso.refl _) nfinIso (Category.id_comp _)
    ((isOperadMap R).2 _ ⟨?_, isCoCartesianEdge_id _⟩).2
  exact (inert_nfinIso_hom_iff _).1 ((congrArg (fun s : finPointedNerve.{1} _⦋1⦌ =>
    FinPointed.inert s.down.hom) (hom_inv_app nfinIso f)).mpr hf)

/-- A commutative algebra over the rational numbers with an action, as a functor to the commutative
algebras. -/
def actionAlgebra :
    nerve (SingleObj G) ⟶ (operadAlgebras (𝟙 finPointedNerve.{1}) vectorSpaces : SSet.{1}) :=
  ofFamily (actionFamily G R) (actionFamily_comp G R) (isCocartesianEdge_actionFamily G R)

end ComplementaryLemmas.EquivariantNorm
