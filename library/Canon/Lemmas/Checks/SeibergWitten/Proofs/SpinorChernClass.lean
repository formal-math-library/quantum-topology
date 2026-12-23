/-
The first Chern class of the spinor bundle of a spin-c structure.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ChernRecursion
import Canon.Lemmas.ComparisonTheorems.FramingNumber.SplitLine
import Canon.Lemmas.Checks.SeibergWitten.Proofs.SpincFields
import Canon.Lemmas.FurtherNotions.DirectionClass.Basic
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.SeibergWitten.PlaneField.FirstChernClass
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# The first Chern class of a spin-c structure

The first Chern class of a spin-c structure of a closed oriented three-manifold is that of its
Hermitian bundle of rank two.  For a vector field `u` that belongs to the structure it is the first
Chern class of the planes complementary to `u`.

## Main results

* `Checks.SeibergWitten.SpincStructure.isChernClass_iff`: the two classes agree.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Bundle Module FurtherNotions.DirectionClass Quaternion
  SeibergWitten SeibergWitten.PlaneField Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.PlaneField

/-- Multiplication by `i` turns the planes by a right angle about `y`, and they are orthogonal
to `y`. -/
theorem frame_I_mul (j : Bool) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : ℂ) :
    frame j y (Complex.I * v) =
      !₂[y.1 1 * frame j y v 2 - y.1 2 * frame j y v 1,
        y.1 2 * frame j y v 0 - y.1 0 * frame j y v 2,
        y.1 0 * frame j y v 1 - y.1 1 * frame j y v 0] ∧
      y.1 0 * frame j y v 0 + y.1 1 * frame j y v 1 + y.1 2 * frame j y v 2 = 0 := by
  have h := sum_sq y
  constructor
  · ext k
    cases j <;> fin_cases k
    · simp [frame]
      linear_combination v.im * h
    · simp [frame]
      linear_combination -v.re * h
    · simp [frame]
      ring
    · simp [frame]
      linear_combination v.im * h
    · simp [frame]
      linear_combination v.re * h
    · simp [frame]
      ring
  · cases j
    · simp [frame]
      linear_combination -(y.1 0 * v.re + y.1 1 * v.im) * h
    · simp [frame]
      linear_combination -(y.1 0 * v.re - y.1 1 * v.im) * h

/-- The vectors of the planes orthogonal to `n`, as imaginary quaternions, are a complex line in the
spinors with the complex structure of `n`. -/
theorem imQ_orthogonalMap_smul {B : Type} [TopologicalSpace B]
    (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (x : B) (z : ℂ)
    (v : (orthogonalCore n).Fiber x) : imQ (orthogonalMap n ⟨x, z • v⟩).ofLp =
      spinorSMul (n x).1.ofLp z (imQ (orthogonalMap n ⟨x, v⟩).ofLp) := by
  obtain ⟨h, h0⟩ := frame_I_mul ((orthogonalCore n).indexAt x) (n x) v
  have hz : orthogonalMap n ⟨x, z • v⟩ =
      z.re • orthogonalMap n ⟨x, v⟩ + z.im • orthogonalMap n ⟨x, Complex.I • v⟩ := by
    rw [← (isLinearMap_orthogonalMap n x).map_smul, ← (isLinearMap_orthogonalMap n x).map_smul,
      ← (isLinearMap_orthogonalMap n x).map_add]
    congr 2
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
  have hI : orthogonalMap n ⟨x, Complex.I • v⟩ = frame ((orthogonalCore n).indexAt x) (n x)
    (Complex.I * show ℂ from v) := rfl
  have hv : orthogonalMap n ⟨x, v⟩ = frame ((orthogonalCore n).indexAt x) (n x) v := rfl
  rw [hz, hI, h, hv]
  generalize frame ((orthogonalCore n).indexAt x) (n x) v = f at h0 ⊢
  ext
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, Matrix.vecHead, Matrix.vecTail]
    linear_combination -z.im * h0
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, Matrix.vecHead, Matrix.vecTail]
    ring
  · simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, spinorSMul, Matrix.vecHead, Matrix.vecTail]
    ring

end SeibergWitten.PlaneField

namespace Checks.SeibergWitten.SpincStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The first Chern class of a spin-c structure.**  Let the smooth vector field `u` without zeros
belong to the spin-c structure `S`.  The first Chern class of the Hermitian bundle of `S` is that of
the planes complementary to `u`. -/
theorem isChernClass_iff (S : SpincStructure g o) {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hS : S.HasField u) {c : singularCohomologyB ℤ M ℤ 2} :
    IsChernClass (EuclideanSpace ℂ (Fin 2)) S.Spinor 1 c ↔ IsFirstChernClass o u c := by
  obtain ⟨e, he, hg, ho⟩ := exists_frame g o
  obtain ⟨Φ, hΦ⟩ := (S.hasField_iff he hg ho hu hu0).1 hS
  obtain ⟨μ, hμ⟩ := exists_isSphereGenerator
  let n := directionMap he hu.continuous hu0
  have hc' (c) := isFirstChernClass_iff he ho (n := n) (u := u)
    (fun x => exists_eq_smul_direction he (hu0 x)) hμ (c := c)
  have key {c} (hc : IsChernClass (EuclideanSpace ℂ (Fin 2)) S.Spinor 1 c) :
      IsFirstChernClass o u c := by
    refine (hc' c).2 (hc.eq_of_section (F' := ℂ) (L := (orthogonalCore n).Fiber)
      (s := fun x => Φ x 1) ?_ (fun x => ?_) (Λ := fun x =>
        { toFun := fun v => Φ x (imQ (orthogonalMap n ⟨x, v⟩).ofLp)
          map_add' := fun v w => ?_
          map_smul' := fun z v => ?_ }) ?_ (fun x v a h => ?_) ?_ ?_
            (isChernClass_one_orthogonal n fun m z hm hz => ?_))
    · exact ((hΦ.contMDiff_iff fun _ => 1).2 contMDiff_const).continuous
    · simp
    · rw [← map_add, (isLinearMap_orthogonalMap n x).map_add, WithLp.ofLp_add]
      congr 1
      ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · rw [imQ_orthogonalMap_smul]
      exact hΦ.map_spinorSMul x z _
    · have h := continuous_totalSpace_sum_smul (F := EuclideanSpace ℂ (Fin 2)) (E := S.Spinor)
        (Finset.univ : Finset (Fin 3)) (FiberBundle.continuous_proj ℂ (orthogonalCore n).Fiber)
        (c := fun i v => orthogonalMap n v i) (v := fun i v => Φ v.1 (imQ (Pi.single i 1)))
        (fun i _ => by fun_prop) fun i _ => ((hΦ.contMDiff_iff fun _ =>
          imQ (Pi.single i 1)).2 contMDiff_const).continuous.comp (FiberBundle.continuous_proj ℂ _)
      refine h.congr fun v => congrArg (TotalSpace.mk v.1) ?_
      simp only [← map_smul, ← map_sum]
      refine congrArg (Φ v.1) ?_
      ext <;> simp [Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    · have h1 : imQ (frame ((orthogonalCore n).indexAt x) (n x) v).ofLp =
          spinorSMul (n x).1.ofLp a 1 :=
        (Φ x).injective (h.trans (hΦ.map_spinorSMul x a 1).symm)
      have h2 := (frame_I_mul ((orthogonalCore n).indexAt x) (n x) v).2
      have h3 := sum_sq (n x)
      have hI := congrArg QuaternionAlgebra.imI h1
      have hJ := congrArg QuaternionAlgebra.imJ h1
      have hK := congrArg QuaternionAlgebra.imK h1
      simp [imQ_imI, imQ_imJ, imQ_imK, spinorSMul] at hI hJ hK
      have ha : a.im = 0 := by
        rw [hI, hJ, hK] at h2
        linear_combination -h2 - a.im * h3
      refine injective_frame ((orthogonalCore n).mem_baseSet_at x)
        (.trans (b := 0) (PiLp.ext fun k => ?_) (isLinearMap_frame _ _).map_zero.symm)
      fin_cases k
      · simp [hI, ha]
      · simp [hJ, ha]
      · simp [hK, ha]
    · simp
    · simp
    · subst hm
      exact hμ.linearCombination_eq_one hz
  refine ⟨key, fun hc => ?_⟩
  obtain ⟨d, hd, -⟩ := existsUnique_isChernClass (F := EuclideanSpace ℂ (Fin 2)) (V := S.Spinor)
    HasCountableCover.of_compactSpace 1
  rwa [(hc' c).1 hc, ← (hc' d).1 (key hd)]

end Checks.SeibergWitten.SpincStructure
