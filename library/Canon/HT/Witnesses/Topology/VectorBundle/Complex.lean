import Canon.Topology.VectorBundle.Complex
import Mathlib.Analysis.InnerProductSpace.PiL2

open Bundle Complex

noncomputable section

namespace HT.Witnesses.Topology.VectorBundle.Complex

/-- The complex structure on the trivial real plane bundle `ℝ × ℂ ≅ ℝ × ℝ²` given fibrewise by
multiplication by `i`, i.e. the rotation `J(x, y) = (-y, x)`. -/
def rotationJ : ComplexStructure ℂ (Bundle.Trivial ℝ ℂ) where
  toFun _ := LinearMap.mulLeft ℝ I
  toFun_toFun b v := by simp [← mul_assoc]
  continuous_totalSpace := by
    have hR : Continuous (LinearMap.mulLeft ℝ I : ℂ → ℂ) :=
      LinearMap.continuous_of_finiteDimensional _
    have hP : Continuous fun p : ℝ × ℂ => (p.1, LinearMap.mulLeft ℝ I p.2) :=
      continuous_fst.prodMk (hR.comp continuous_snd)
    exact (Trivial.homeomorphProd ℝ ℂ).isInducing.continuous_iff.2
      ((hP.comp (Trivial.homeomorphProd ℝ ℂ).continuous).congr fun _ => rfl)

/-- `rotationJ` is the rotation `J(x, y) = (-y, x)` of the plane `ℂ = ℝ²`. -/
theorem rotationJ_apply (b x y : ℝ) :
    rotationJ.toFun b ⟨x, y⟩ = ⟨-y, x⟩ :=
  Complex.ext (by simp [rotationJ]) (by simp [rotationJ])

/-- The fibrewise inner product of the trivial Riemannian bundle `ℝ × ℂ²`, with its continuity
and agreement with `inner ℝ`. -/
private theorem exists_inner_trivial :
    ∃ g : (Π x, Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) x →L[ℝ]
        Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)) x →L[ℝ] ℝ),
      Continuous (fun x : ℝ ↦ TotalSpace.mk'
        (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ) x (g x)) ∧
      ∀ (x : ℝ) (v w : EuclideanSpace ℂ (Fin 2)), inner ℝ v w = g x v w :=
  IsContinuousRiemannianBundle.exists_continuous (F := EuclideanSpace ℂ (Fin 2))
    (E := Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2)))

/-- The standard Hermitian metric on the trivial complex plane bundle `ℝ × ℂ²`: its Euclidean
metric is `v · w = re ⟨v, w⟩`, the real part of the standard inner product of `ℂ²`. -/
def stdMetric :
    HermitianMetric (EuclideanSpace ℂ (Fin 2)) (Bundle.Trivial ℝ (EuclideanSpace ℂ (Fin 2))) where
  inner := exists_inner_trivial.choose
  symm b v w := by
    rw [← exists_inner_trivial.choose_spec.2, ← exists_inner_trivial.choose_spec.2,
      real_inner_comm]
  pos b v hv := by
    rw [← exists_inner_trivial.choose_spec.2]
    exact real_inner_self_pos.2 hv
  isVonNBounded b := by
    refine Bornology.IsVonNBounded.subset (fun v hv => ?_)
      (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℂ (Fin 2)) 1)
    have hv' : exists_inner_trivial.choose b v v < 1 := hv
    rw [← exists_inner_trivial.choose_spec.2, real_inner_self_eq_norm_sq] at hv'
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg v]
  continuous := exists_inner_trivial.choose_spec.1
  inner_I_smul_self b v := by
    rw [← exists_inner_trivial.choose_spec.2, ← exists_inner_trivial.choose_spec.2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, norm_I, one_mul]

/-- The Euclidean metric of `stdMetric` is the real inner product of `ℂ²`. -/
theorem stdMetric_inner (b : ℝ) (v w : EuclideanSpace ℂ (Fin 2)) :
    stdMetric.inner b v w = inner ℝ v w :=
  (exists_inner_trivial.choose_spec.2 b v w).symm

end HT.Witnesses.Topology.VectorBundle.Complex
