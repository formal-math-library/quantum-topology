import Canon.AlgebraicTopology.KTheory.Global.Connective
import Canon.Lemmas.FurtherNotions.GradedCommutativity
import Canon.Lemmas.FurtherNotions.JointlyContinuousRing
import Canon.Lemmas.FurtherNotions.RingSpectrumUnit
import Canon.Lemmas.FurtherNotions.SphericalMonoidRing
import Canon.FurtherNotions.CommutativeRingSpectrum
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Quaternion

/-!
# Tests for commutative ring spectra

The sphere is the initial commutative ring spectrum, and the connective K-theory spectrum `ku` is
another one. The homotopy groups of a commutative ring spectrum are graded commutative. The
spherical monoid ring of a compact monoid is a commutative ring spectrum if and only if the monoid
is commutative; commutativity up to homotopy is not enough.
-/

namespace FurtherNotions

open CategoryTheory FurtherTheory GlobalKTheory
open scoped Quaternion

namespace CommutativeRingSpectrum

/-- The sphere, whose product concatenates vectors, is the initial commutative ring spectrum. -/
theorem exists_sphere : ∃ S : CommutativeRingSpectrum, S.obj = sphereOrthogonalRing ∧
    ∀ A : CommutativeRingSpectrum, Nonempty (Unique (S ⟶ A)) :=
  ⟨⟨sphereOrthogonalRing, sphereOrthogonalRing_comm⟩, rfl, fun A =>
    ⟨⟨⟨ObjectProperty.homMk (ringSpectrumUnit A.obj)⟩, fun φ =>
      ObjectProperty.hom_ext _ (eq_ringSpectrumUnit φ.hom)⟩⟩⟩

/-- A ring spectrum with jointly continuous products is a commutative ring spectrum if and only if
it is an ultra-commutative one. -/
theorem exists_ofJointlyContinuous_iff (R : OrthogonalRingSpectrum.{0}) :
    (∃ A : CommutativeRingSpectrum, A.obj = ofJointlyContinuous.obj R) ↔ R.IsUltraCommutative :=
  ⟨fun ⟨A, h⟩ => (congrArg IsCommutativeRing h).mp A.property,
    fun h => ⟨⟨ofJointlyContinuous.obj R, h⟩, rfl⟩⟩

/-- Example: the connective K-theory spectrum. -/
theorem exists_ku : ∃ A : CommutativeRingSpectrum, A.obj = ofJointlyContinuous.obj kuRing :=
  (exists_ofJointlyContinuous_iff kuRing).2 ku.property

/-- The spherical monoid ring `S[M]` of a compact Hausdorff monoid `M` is a commutative ring
spectrum if and only if `M` is commutative. -/
theorem exists_sphericalMonoidRing_iff (M : Type) [Monoid M] [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [ContinuousMul M] :
    (∃ A : CommutativeRingSpectrum, A.obj = sphericalMonoidRing M) ↔ ∀ a b : M, a * b = b * a :=
  Iff.trans ⟨fun ⟨A, h⟩ => (congrArg IsCommutativeRing h).mp A.property,
    fun h => ⟨⟨_, h⟩, rfl⟩⟩ (sphericalMonoidRing_comm_iff M)

/-- Commutativity up to homotopy is not enough. There is a contractible monoid `M` for which `S[M]`
is not a commutative ring spectrum, such as the unit ball of the quaternions. -/
theorem exists_contractible_monoid : ∃ (M : Type) (_ : Monoid M) (_ : TopologicalSpace M)
    (_ : CompactSpace M) (_ : T2Space M) (_ : ContinuousMul M), ContractibleSpace M ∧
      ¬ ∃ A : CommutativeRingSpectrum, A.obj = sphericalMonoidRing M := by
  refine ⟨Metric.closedBall (0 : ℍ[ℝ]) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (convex_closedBall (0 : ℍ[ℝ]) 1).contractibleSpace
      (Metric.nonempty_closedBall.2 zero_le_one), ?_⟩
  rw [exists_sphericalMonoidRing_iff]
  have key (q : ℍ[ℝ]) (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
      q ∈ Metric.closedBall (0 : ℍ[ℝ]) 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self] at h
    exact mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg q])
  intro h
  have h1 := congrArg (fun a => a.1.imK) (h ⟨⟨0, 1, 0, 0⟩, key _ (by norm_num)⟩
    ⟨⟨0, 0, 1, 0⟩, key _ (by norm_num)⟩)
  have h2 := (Quaternion.imK_mul _ _).symm.trans (h1.trans (Quaternion.imK_mul _ _))
  norm_num at h2

/-- The homotopy groups of a commutative ring spectrum are graded commutative: `x y = (-1)^(kl) y x`
for `x ∈ π_k A` and `y ∈ π_l A`. Here `x` and `y` are the classes of loops `p : Iᵏ⁺ⁿ → A_n` and
`q : Iˡ⁺ᵐ → A_m`, and `x y` is the class of `(s, t) ↦ p(s) q(t)` up to the sign `(-1)^(nl)`. -/
theorem naiveClass_mulLoop_comm (A : CommutativeRingSpectrum) {d e n m : ℕ} {k l : ℤ}
    (hk : (d : ℤ) = k + n) (hl : (e : ℤ) = l + m) (he : (-(k + l)).toNat + 2 ≤ n + m)
    (p : GenLoop (Fin d) (A.obj.X n) (A.obj.base n))
    (q : GenLoop (Fin e) (A.obj.X m) (A.obj.base m)) :
    (n * l).negOnePow • OrthogonalSpectrum.naiveClass A.obj.toMatrixGroupSpectrum (k + l)
        (by omega) he ⟦A.obj.mulLoop p q⟧ =
      (k * l).negOnePow • (m * k).negOnePow •
        OrthogonalSpectrum.naiveClass A.obj.toMatrixGroupSpectrum (k + l) (by omega) (by omega)
          ⟦A.obj.mulLoop q p⟧ :=
  FurtherNotions.naiveClass_mulLoop_comm A.property hk hl he p q

end CommutativeRingSpectrum

end FurtherNotions
