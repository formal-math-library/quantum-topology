import Canon.AlgebraicGeometry.Group.Affine.Basic
import Canon.Lemmas.AlgebraicGroup.MuTwo
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RootsOfUnity.Basic

universe u

namespace SmoothAdditiveExample

open CategoryTheory Polynomial AlgebraicGeometry.FunctorOfPoints
  AlgebraicGeometry.AffineGroupScheme

section Additive

variable (K : Type u) [Field K]

/-- The additive group `𝔾_a` over a field `K`: the functor `R ↦ (R, +)` on `K`-algebras, written
multiplicatively so that it lands in groups. -/
def additive : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of (Multiplicative R)
  map φ := GrpCat.ofHom (AddMonoidHom.toMultiplicative φ.hom.toRingHom.toAddMonoidHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The polynomial ring `K[X]` corepresents `𝔾_a`: a `K`-algebra map `K[X] → R` is the same as
its value at `X`, an element of `R`. -/
noncomputable def additiveCorep :
    (additive K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K K[X]) where
  homEquiv {Y} :=
    { toFun := fun f => (Multiplicative.ofAdd (f.hom X) : Multiplicative Y)
      invFun := fun y => CommAlgCat.ofHom (aeval (Multiplicative.toAdd (y : Multiplicative Y)))
      left_inv := fun f => CommAlgCat.hom_ext (algHom_ext (by simp))
      right_inv := fun y => by simp; rfl }
  homEquiv_comp _ _ := rfl

/-- The additive group is an affine group scheme: `K[X]` corepresents it. -/
instance : (additive K ⋙ forget GrpCat).IsCorepresentable :=
  (additiveCorep K).isCorepresentable

/-- The ring of functions of `𝔾_a` is isomorphic to the polynomial ring `K[X]`. -/
noncomputable def additiveRingEquiv :
    K[X] ≃ₐ[K] ringOfFunctions (C := CommAlgCat.{u} K) (additive K ⋙ forget GrpCat) :=
  CommAlgCat.algEquivOfIso (additiveCorep K).isoCoreprX

/-- The additive group over a field is smooth: its ring of functions `K[X]` is finitely
generated, and its base change to an algebraic closure, a polynomial ring over that closure, is
a domain, hence reduced. -/
theorem isSmooth_additive : IsSmooth (additive K) := by
  refine ⟨Algebra.FiniteType.equiv (inferInstanceAs (Algebra.FiniteType K K[X]))
    (additiveRingEquiv K), ?_⟩
  have : Algebra.IsGeometricallyReduced K K[X] := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    let e := polyEquivTensor K (AlgebraicClosure K)
    exact isReduced_of_injective e.symm e.symm.injective
  exact Algebra.IsGeometricallyReduced.of_injective (additiveRingEquiv K).symm.toAlgHom
    (additiveRingEquiv K).symm.injective

/-- The additive group is not the trivial group scheme `Spec K`: the structure map from `K` to
its ring of functions is not surjective (the coordinate `X` is not a constant). -/
theorem not_surjective_algebraMap_additive :
    ¬ Function.Surjective
      (algebraMap K (ringOfFunctions (C := CommAlgCat.{u} K) (additive K ⋙ forget GrpCat))) := by
  intro hs
  obtain ⟨a, ha⟩ := hs (additiveRingEquiv K X)
  have h := congrArg (additiveRingEquiv K).symm ha
  rw [AlgEquiv.commutes, AlgEquiv.symm_apply_apply, ← C_eq_algebraMap] at h
  exact X_ne_C a h.symm

/-- The group of `K`-points of the additive group, `(K, +)`, has at least two elements. -/
theorem nontrivial_additive_points : Nontrivial ((additive K).obj (CommAlgCat.of K K)) :=
  inferInstanceAs (Nontrivial (Multiplicative K))

end Additive

end SmoothAdditiveExample
