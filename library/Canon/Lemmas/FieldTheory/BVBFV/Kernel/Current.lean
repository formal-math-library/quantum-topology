/-
The kernel theorem on a closed manifold.
-/
import Canon.Lemmas.Analysis.KernelTheorem.WaveFunctional
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.PowerEmpty
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.PowerPullback
import Canon.Lemmas.Manifold.SmoothFormTopology.FormFrame

/-!
# The kernel theorem on a closed manifold

A multilinear functional of smooth forms on a closed manifold that is continuous in each form is
given by a current on a power of the manifold: it is the value of a continuous linear functional on
smooth forms at the product of the forms.  This is the kernel theorem of Schwartz.

## Main results

* `BVBFV.Kernel.exists_current`: the theorem.
-/

open scoped ContDiff Topology Manifold
open Filter Set Manifold MeasureTheory EllipticTorus KernelTheorem

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.Kernel

variable {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- The point of number `k` of a tuple of points, linearly. -/
private def point (m D : ℕ) (k : Fin m) : (Fin m × Fin D → ℝ) →L[ℝ] Fin D → ℝ :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (k, j)

omit [IsManifold (𝓡 n) ∞ X] in
/-- A cut-off function at each of the points makes a function on the power of the tube a smooth
function supported in the unit cube. -/
theorem contDiff_prod_cut_mul (R : CubeRetract n X) {g : (Fin m × Fin R.dim → ℝ) → ℝ}
    (hg : ContDiffOn ℝ ∞ g {z | ∀ k, (fun j => z (k, j)) ∈ R.tube}) :
    ContDiff ℝ ∞ (fun z => (∏ k, R.cut fun j => z (k, j)) * g z) ∧
      tsupport (fun z => (∏ k, R.cut fun j => z (k, j)) * g z) ⊆ openCube (Fin m × Fin R.dim) := by
  have hs : tsupport (fun z => (∏ k, R.cut fun j => z (k, j)) * g z) ⊆
      {z | ∀ k, point m R.dim k z ∈ tsupport R.cut} := by
    refine closure_minimal (fun z hz k => subset_tsupport _ ?_) ?_
    · exact (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hz)) k (Finset.mem_univ k)
    · rw [ofPred_forall]
      exact isClosed_iInter fun k => (isClosed_tsupport _).preimage (point m R.dim k).continuous
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z hz p _ =>
    (R.tsupport_cut (hs hz p.1)).2 p.2 (mem_univ _)⟩
  by_cases hz : z ∈ tsupport fun z => (∏ k, R.cut fun j => z (k, j)) * g z
  · have ho : IsOpen {z : Fin m × Fin R.dim → ℝ | ∀ k, point m R.dim k z ∈ R.tube} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => R.isOpen_tube.preimage (point m R.dim k).continuous
    exact (contDiff_prod fun k _ => R.contDiff_cut.comp (point m R.dim k).contDiff).contDiffAt.mul
      (hg.contDiffAt (ho.mem_nhds fun k => (R.tsupport_cut (hs hz k)).1))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hz)

/-- **The kernel theorem** on a nonempty closed manifold. -/
theorem exists_kernel_of_nonempty [T2Space X] [CompactSpace X] [Nonempty X] {d : Fin m → ℕ}
    (B : MultilinearMap ℝ (fun k => FormSpace (𝓡 n) X (d k)) ℂ)
    (hB : ∀ β k, Continuous fun α => B (Function.update β k α)) :
    ∃ T : FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) (∑ k, d k) →ₗ[ℝ] ℂ,
      Continuous T ∧ ∀ β : ∀ k, FormSpace (𝓡 n) X (d k),
        T ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ = B β := by
  obtain ⟨R⟩ := CubeRetract.nonempty (n := n) (X := X)
  choose G hGc hGd hG using fun J : ∀ k, Fin (d k) → Fin R.dim => exists_powerPullback
    R.isOpen_tube R.contMDiffOn_proj fun k i => (Pi.single (J k i) 1 : Fin R.dim → ℝ)
  let g := fun (J : ∀ k, Fin (d k) → Fin R.dim) (z : Fin m × Fin R.dim → ℝ) =>
    (∏ k, R.cut fun j => z (k, j)) • G J z
  have hg := fun J η => contDiff_prod_cut_mul R (hGd J η)
  choose C hCc hC using fun J => exists_waveFunctional (g := g J)
    (fun z => (hGc J z).const_smul _) (fun η => (hg J η).2) fun η => (hg J η).1
  have hw : ∀ (k : Fin m) (l : R.Index (d k)), 0 < R.indexWeight (d k) l := fun k l =>
    two_pos.trans_le (CubeRetract.two_le_indexWeight l)
  refine exists_kernel B hB hw (d := 2 * R.dim) (fun k => ?_) (fun k => CubeRetract.tendsto_frame)
    (fun k => CubeRetract.hasSum_frame) (C := fun l => C (fun k => (l k).1) fun k => (l k).2)
    (fun l => hCc _ _) (fun η r => ?_) (e := fun β => ⟨productForm fun k => (β k).1,
      isSmoothForm_productForm fun k => (β k).2⟩) fun β l => ?_
  · simp only [CubeRetract.indexWeight, mul_pow, mul_inv]
    exact (CubeRetract.summable_inv_weight R (d k)).mul_left _
  · choose A hA using fun J => exists_abs_integral_prod_wave_le (hg J η).2 (hg J η).1 r
    refine ⟨(∑ J, |A J|) * (2 ^ r) ^ m, fun l => ?_⟩
    have h2 : ∏ k, (R.indexWeight (d k) (l k) ^ r)⁻¹ =
        ((2 ^ r) ^ m)⁻¹ * ∏ k, (weight (l k).2.1 ^ r)⁻¹ := by
      simp only [CubeRetract.indexWeight, mul_pow, mul_inv, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    rw [hC, h2, mul_assoc, mul_inv_cancel_left₀ (by positivity)]
    refine (hA (fun k => (l k).1) fun k => (l k).2).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun J => |A J|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) ?_)
    exact Finset.prod_nonneg fun k _ => inv_nonneg.2 (pow_nonneg (weight_pos _).le r)
  · refine (hC _ _ _).trans (Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
      (integral_prod_curry fun k y => R.cut y *
        R.value (β k).1 (fun i => Pi.single ((l k).1 i) 1) y * wave (l k).2 y))
    refine (congrArg (fun a => (∏ k, R.cut fun j => z (k, j)) * a *
      ∏ k, wave (l k).2 fun j => z (k, j)) (hG (fun k => (l k).1) z β)).trans ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    rfl

/-- **The kernel theorem** on a closed manifold: a multilinear functional of smooth forms that is
continuous in each form is the value of a current on a power of the manifold at the product of the
forms. -/
theorem exists_current [T2Space X] [CompactSpace X] {d : Fin m → ℕ}
    (B : MultilinearMap ℝ (fun k => smoothForms (𝓡 n) X (d k)) ℂ)
    (hB : ∀ (k : Fin m) (β : ∀ k, smoothForms (𝓡 n) X (d k)) (a : ℕ → smoothForms (𝓡 n) X (d k)),
      Tendsto (fun j => (a j).1) atTop (@nhds _ (smoothFormTopology (𝓡 n) X ℝ (d k)) 0) →
        Tendsto (fun j => B (Function.update β k (a j))) atTop (𝓝 0)) :
    ∃ γ : smoothForms (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) (∑ k, d k) →ₗ[ℝ] ℂ,
      Continuous[(smoothFormTopology (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → X) ℝ
        (∑ k, d k)).induced Subtype.val, _] γ ∧
      ∀ β, γ ⟨productForm fun k => (β k).1, isSmoothForm_productForm fun k => (β k).2⟩ = B β := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact exists_current_of_isEmpty B
  · exact exists_kernel_of_nonempty B fun β k => continuous_of_tendsto_zero (B.toLinearMap β k)
      fun a ha => hB k β a (FormSpace.tendsto_iff.1 ha)

end BVBFV.Kernel
