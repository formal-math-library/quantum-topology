/-
Squeezed coordinates in a coordinate copy of space.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingSqueeze
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.PlanarComponent

/-!
# Coordinates squeezed into a cube

A coordinate copy of space squeezed, coordinate by coordinate, into a bounded cube keeps a given
cube, the plane of height zero and the upward vector on it, so what is flat in the coordinates
stays flat in the squeezed ones.

## Main results

* `Canon.Skein.BoxAlgebra.contMDiffAt_invFun`: the inverse of coordinates is smooth;
* `Canon.Skein.BoxAlgebra.exists_cubeSqueeze`: the squeeze.
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

open LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}

/-- The inverse of the coordinates is smooth over their image. -/
lemma contMDiffAt_invFun (hφ : IsPositiveEmbedding o φ) (q : Space) :
    ContMDiffAt I (𝓡 3) ∞ (invFun φ) (φ q) := by
  have h : IsLocalDiffeomorphAt (𝓡 3) I ∞ φ q :=
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hφ.2.1.contMDiffAt)
      (hφ.bijective_mfderiv q)
  refine h.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with y hy
  conv_lhs => rw [← h.localInverse_right_inv hy]
  exact leftInverse_invFun hφ.1.injective _

/-- Coordinates squeezed, coordinate by coordinate, into a ball, keeping a cube pointwise, the
plane of height zero and the upward vector on it. -/
theorem exists_cubeSqueeze (hφ : IsPositiveEmbedding o φ) {R : ℝ} (hR : 0 < R) :
    ∃ (h : ℝ → ℝ) (ι : Space → Space), (∀ x, |x| ≤ R → h x = x) ∧ StrictMono h ∧
      (∀ x, |h x| < R + 1) ∧ (∀ q k, ι q k = h (q k)) ∧ ContDiff ℝ ∞ ι ∧
      IsPositiveEmbedding o (φ ∘ ι) ∧
      range ι ⊆ closedBall 0 (2 * (R + 1)) ∧ (∀ q, ι q 2 = 0 ↔ q 2 = 0) ∧
      ∀ q, q 2 = 0 → fderiv ℝ ι q vertical = vertical := by
  obtain ⟨f, hf, hfd, hfl, hfu⟩ := exists_bounded_squeeze (show R < R + 1 by linarith)
  have hfm : StrictMono f := strictMono_of_deriv_pos hfd
  let h : ℝ → ℝ := fun x => -f (-f x)
  have hh : ContDiff ℝ ∞ h := (hf.comp hf.neg).neg
  have hd : ∀ x, HasDerivAt h (deriv f (-f x) * deriv f x) x := fun x =>
    ((hf.differentiable (by simp) (-f x)).hasDerivAt.comp x
      (hf.differentiable (by simp) x).hasDerivAt.neg).neg.congr_deriv (by ring)
  have hm : StrictMono h := fun x y hxy => neg_lt_neg (hfm (neg_lt_neg (hfm hxy)))
  have hid : ∀ x, |x| ≤ R → h x = x := fun x hx => by
    obtain ⟨h1, h2⟩ := abs_le.1 hx
    simp [h, hfl x h2, hfl (-x) (by linarith)]
  have hb : ∀ x, |h x| < R + 1 := fun x => by
    rw [abs_lt]
    refine ⟨neg_lt_neg (hfu _), show -f (-f x) < _ from ?_⟩
    rcases le_or_gt (-f x) R with hc | hc
    · rw [hfl _ hc]; linarith [hfu x]
    · have := hfm hc
      rw [hfl R le_rfl] at this
      linarith
  let ι : Space → Space := fun q => WithLp.toLp 2 fun k => h (q k)
  have hι : ContDiff ℝ ∞ ι := contDiff_piLp' 2 fun k =>
    hh.comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ).contDiff
  have hD : ∀ q v k, fderiv ℝ ι q v k = deriv h (q k) * v k := fun q v k => by
    have hA := (hd (q k)).hasFDerivAt.comp q (f := fun p : Space => p k)
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt
    have hB : HasFDerivAt (h ∘ fun p : Space => p k)
        ((EuclideanSpace.proj k : Space →L[ℝ] ℝ).comp (fderiv ℝ ι q)) q :=
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ).hasFDerivAt.comp q (f := ι)
        (hι.differentiable (by simp) q).hasFDerivAt
    refine (DFunLike.congr_fun (hB.unique hA) v).trans ?_
    simp [(hd (q k)).deriv, mul_comm]
  have h0 : h 0 = 0 := hid 0 (by simp [hR.le])
  refine ⟨h, ι, hid, hm, hb, fun q k => rfl, hι,
    hφ.comp_of_det_pos hι (fun p q hpq => ?_) fun q => ?_,
    ?_, fun q => ?_, fun q hq => ?_⟩
  · ext k
    exact hm.injective (congrArg (fun z : Space => z k) hpq)
  · rw [show (Matrix.of fun i j => fderiv ℝ ι q (EuclideanSpace.single j 1) i) =
        Matrix.diagonal fun i => deriv h (q i) by
      ext i j
      rw [Matrix.of_apply, hD]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij], Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => (hd (q i)).deriv ▸ mul_pos (hfd _) (hfd _)
  · rintro _ ⟨q, rfl⟩
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have := fun k => sq_lt_sq' (abs_lt.1 (hb (q k))).1 (abs_lt.1 (hb (q k))).2
    nlinarith [this 0, this 1, this 2, show ∀ k, ι q k = h (q k) from fun k => rfl]
  · exact ⟨fun e => hm.injective (e.trans h0.symm), fun e => (congrArg h e).trans h0⟩
  · ext k
    rw [hD]
    by_cases hk : k = 2
    · subst hk
      have e : h =ᶠ[𝓝 (0 : ℝ)] id := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 hR) hR] with x hx
        exact hid x (abs_le.2 ⟨hx.1.le, hx.2.le⟩)
      rw [hq, e.deriv_eq, deriv_id, one_mul]
    · simp [vertical, hk]

end Canon.Skein.BoxAlgebra
