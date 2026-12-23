/-
Kuperberg's invariant of framed 3-manifolds: statement.
-/
import Canon.Kuperberg.FramedObject
import Canon.Kuperberg.Invariant
import Canon.Hopf.FGObject
import Canon.Manifold.Framing
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LensSpace
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Trace

/-!
# Kuperberg's invariant of framed 3-manifolds

Kuperberg's Theorem 4.1: the scalar which his rule attaches to a framed Heegaard diagram, for a
Hopf object with integrals and cointegrals in a symmetric monoidal category, depends only on
the 3-manifold and its framing.
-/

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff MonObj ComonObj

universe v₁ u₁ u

namespace Kuperberg

/-- **Kuperberg's invariant of framed 3-manifolds.** Let `k` be a field and `C` a `k`-linear
symmetric monoidal category with duals and a pivotal structure whose unit object has the
endomorphisms `k`. Let `H` be a Hopf object of `C` with a system `P` of integrals of some type `L`,
an invertible object of `C`: a right and a left integral `H ⟶ L` and a right and a left cointegral
`L ⟶ H`, normalised as in `Kuperberg.TypedIntegrals`. For the unit object `L = 𝟙_ C` these are the
integrals of a Hopf algebra (`Kuperberg.Integrals.typed_bijective`). The integrals of a Hopf
superalgebra may be odd, as those of the exterior algebra of a line are
(`Kuperberg.ExteriorLine.isEmpty_integrals`); then `L` is the odd line. A *value* of `(M, o, F)` is
a scalar `z` such that Kuperberg's rule gives `z` times the identity on some minimal framed Heegaard
diagram which presents a framing homotopic to `F`, when the circles stand in their canonical
sign-ordering (`Kuperberg.TypedIntegrals.IsFramedValue`). With any other constant in the exponent of
the antipode part 1 is false, by
`FurtherProofs.KuperbergExponent.existsUnique_isShiftedValue_iff`. With the printed exponent, and
no half turn counted at the base points, the theorem, as we read and formalise it, fails in Lean:
`FurtherProofs.KuperbergExponent.not_isFramedValue_invariant_as_printed`. The 3-sphere then has
the two values `1` and `-1` (`FurtherProofs.KuperbergExponent.isShiftedValue_one_and_neg_one`). A
half turn `-1/2` counted at the base points of the upper circles raises the printed exponent by one,
and with this exponent the values are those here
(`FurtherProofs.KuperbergExponent.isShiftedValue_one_iff`).

1. Every closed connected 3-manifold `M` with an orientation `o` and a framing `F` has exactly
   one value: all minimal framed Heegaard diagrams of `(M, o, F)` give the same scalar.
2. The values are invariant: if a diffeomorphism `φ` from `M` onto `M'` preserves orientation
   and carries the framing `F` of `M` to a framing `G` of `M'` which is homotopic to `F'`, then
   `(M, o, F)` and `(M', o', F')` have the same values.
3. Let `A` be a finite-dimensional Hopf algebra over `k`, a Hopf object of the category of
   finite-dimensional vector spaces (`Hopf.fgObject`), with a system `Q` of integrals and
   cointegrals. The 3-sphere has a framing with the value `1`. Real projective 3-space, the lens
   space `L(2, 1)` (`Manifold3.nonempty_lensSpace_homeomorph_projectiveSpace`), has a framing with
   the value `Tr(S)`, the trace of the antipode. If `A` is involutory and its dimension is not zero
   in `k`, then for every closed connected oriented 3-manifold the values do not depend on the
   framing: they are the values of Kuperberg's invariant for involutory Hopf algebras
   (`Kuperberg.IsValue`).

Catalogue: qt-thm-newst-060
Convention: Sources differ: exponent 2(θl−θu)+1/2 as the proof on pp.31–32 has; with the printed −1/2 part 1 fails as we read it (S³ gets 1, −1). S³: unit sphere of ℝ⁴; RP³: any closed connected smooth 3-manifold homeomorphic to L(2,1), either orientation; φ carries F to G when G (φ p) = dφ_p ∘ F p. The printed exponent gives the same powers when θu counts the half turn −1/2 of b₁ at its base point, on which the source is silent.
First proved or stated (we believe): Kuperberg (1996), Non-involutory Hopf algebras and 3-manifold invariants. -/
theorem Integrals.isFramedValue_invariant {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (hk : Function.Bijective fun a : k => a • 𝟙 (𝟙_ C))
    (H : C) [HopfObj H] {L : C} (P : TypedIntegrals H L) :
    (∀ {B : Type} [TopologicalSpace B] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
        (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace B M] [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
        [ConnectedSpace M] (o : Manifold.Orientation I M)
        (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
        Manifold.IsFraming o F →
        ∃! z : k, P.IsFramedValue k o F z) ∧
      (∀ {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
        (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B)
        (I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B')
        (M M' : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
        [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
        (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M')
        (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
        (G F' : (p : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' p)
        (φ : M ≃ₘ^∞⟮I, I'⟯ M'),
        o.Preserves o' φ → (∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) →
        Manifold.FramingHomotopic o' G F' →
        ∀ z : k, P.IsFramedValue k o F z ↔ P.IsFramedValue k o' F' z) ∧
      ∀ (A : Type u) [Ring A] [HopfAlgebra k A] [Module.Finite k A]
        (Q : Integrals (Hopf.fgObject k A).X),
        (∃ F : (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
            EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
          Manifold.IsFraming (Manifold.sphereOrientation 3) F ∧
            Q.IsFramedValue k (Manifold.sphereOrientation 3) F 1) ∧
        (∀ {B : Type} [TopologicalSpace B]
            (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
            [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
            [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
            (o : Manifold.Orientation I M), Nonempty (M ≃ₜ Manifold3.LensSpace 2 1) →
            ∃ F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p,
              Manifold.IsFraming o F ∧
                Q.IsFramedValue k o F (LinearMap.trace k A (HopfAlgebra.antipode k))) ∧
        (Hopf.IsInvolutory k A → (Module.finrank k A : k) ≠ 0 →
          ∀ {B : Type} [TopologicalSpace B]
            (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B) (M : Type)
            [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace B M]
            [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
            (o : Manifold.Orientation I M)
            (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p),
            Manifold.IsFraming o F →
            ∀ z : k, Q.IsFramedValue k o F z ↔ IsValue k A o z) :=
  sorry

end Kuperberg
