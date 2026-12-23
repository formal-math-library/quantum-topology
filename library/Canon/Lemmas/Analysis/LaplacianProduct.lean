/-
The Laplacian on a product of Euclidean spaces.
-/
import Canon.Lemmas.Analysis.LaplacianGradient
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The Laplacian on products

The Laplacian of a function on a product of Euclidean spaces is the sum of the Laplacians along the
factors. The derivatives of the latter are bounded by those of the function.

## Main results

* `LaplacianDecay.laplacian_prod`: the Laplacian of a product.
* `LaplacianDecay.norm_iteratedFDeriv_laplacian_fst_le`,
  `LaplacianDecay.norm_iteratedFDeriv_laplacian_snd_le`: the Laplacians along the factors.
-/

open InnerProductSpace Laplacian Module WithLp
open scoped ContDiff Topology

noncomputable section

namespace LaplacianDecay

section

variable {H H' G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup H']
  [NormedSpace ℝ H'] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Second derivatives after an affine map. -/
private theorem fderiv_fderiv_comp {f : H' → G} (L : H →L[ℝ] H') (a : H') {y : H}
    (hf : ContDiffAt ℝ 2 f (L y + a)) (v : H) : fderiv ℝ (fderiv ℝ fun y => f (L y + a)) y v v =
      fderiv ℝ (fderiv ℝ f) (L y + a) (L v) (L v) := by
  have h1 (y : H) : HasFDerivAt (fun y => L y + a) L y := L.hasFDerivAt.add_const a
  have h2 : fderiv ℝ (fun y => f (L y + a)) =ᶠ[𝓝 y] fun y => (fderiv ℝ f (L y + a)).comp L := by
    filter_upwards [(h1 y).continuousAt.eventually (hf.eventually (by simp))] with z hz
    exact ((hz.differentiableAt two_ne_zero).hasFDerivAt.comp z (h1 z)).fderiv
  have h3 := (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp y (h1 y)).clm_comp (hasFDerivAt_const L y)
  rw [h2.fderiv_eq]
  refine (congrArg (fun A => A v v) h3.fderiv).trans ?_
  simp

/-- The derivatives of sums of second derivatives. -/
private theorem norm_iteratedFDeriv_sum_le {ι : Type*} [Fintype ι] {f : H → G}
    (hf : ContDiff ℝ ∞ f) {v : ι → H} (hv : ∀ i, ‖v i‖ ≤ 1) (n : ℕ) (x : H) :
    ContDiff ℝ ∞ (fun y => ∑ i, fderiv ℝ (fderiv ℝ f) y (v i) (v i)) ∧
      ‖iteratedFDeriv ℝ n (fun y => ∑ i, fderiv ℝ (fderiv ℝ f) y (v i) (v i)) x‖ ≤
        Fintype.card ι * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by simp)
  have h3 (i : ι) : ContDiff ℝ ∞ fun y => fderiv ℝ (fderiv ℝ f) y (v i) :=
    h2.clm_apply contDiff_const
  have h4 (i : ι) : ContDiff ℝ ∞ fun y => fderiv ℝ (fderiv ℝ f) y (v i) (v i) :=
    (h3 i).clm_apply contDiff_const
  refine ⟨.sum fun i _ => h4 i, ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i _ => (contDiff_infty.1 (h4 i) n).contDiffAt]
  refine (norm_sum_le_of_le _ fun i _ => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  refine (norm_iteratedFDeriv_clm_apply_const (h3 i).contDiffAt (mod_cast le_top)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans ?_)
  refine (norm_iteratedFDeriv_clm_apply_const h2.contDiffAt (mod_cast le_top)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hv i)).trans_eq ?_)
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

end

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E × F → G}

/-- The Laplacian along the first factor. -/
private theorem laplacian_fst_eq_sum [FiniteDimensional ℝ E] {x : E × F}
    (hf : ContDiffAt ℝ 2 f x) : Δ (fun y => f (y, x.2)) x.1 = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (stdOrthonormalBasis ℝ E i, 0) (stdOrthonormalBasis ℝ E i, 0) := by
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using fderiv_fderiv_comp (.inl ℝ E F) (0, x.2) (y := x.1) (by simpa using hf)
    (stdOrthonormalBasis ℝ E i)

/-- The Laplacian along the second factor. -/
private theorem laplacian_snd_eq_sum [FiniteDimensional ℝ F] {x : E × F}
    (hf : ContDiffAt ℝ 2 f x) : Δ (fun z => f (x.1, z)) x.2 = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (0, stdOrthonormalBasis ℝ F i) (0, stdOrthonormalBasis ℝ F i) := by
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ F)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa using fderiv_fderiv_comp (.inr ℝ E F) (x.1, 0) (y := x.2) (by simpa using hf)
    (stdOrthonormalBasis ℝ F i)

/-- **The Laplacian of a product** is the sum of those of the factors. -/
theorem _root_.ContDiffAt.laplacian_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : WithLp 2 (E × F)} (hf : ContDiffAt ℝ 2 f (ofLp x)) :
    Δ (fun x : WithLp 2 (E × F) => f (ofLp x)) x =
      Δ (fun y => f (y, x.snd)) x.fst + Δ (fun z => f (x.fst, z)) x.snd := by
  have h1 (v : WithLp 2 (E × F)) :
      fderiv ℝ (fderiv ℝ fun x : WithLp 2 (E × F) => f (ofLp x)) x v v =
        fderiv ℝ (fderiv ℝ f) (ofLp x) (ofLp v) (ofLp v) := by
    simpa using fderiv_fderiv_comp
      (prodContinuousLinearEquiv 2 ℝ E F : WithLp 2 (E × F) →L[ℝ] E × F) 0 (y := x)
      (by simpa using hf) v
  refine ((laplacian_eq_sum ((stdOrthonormalBasis ℝ E).prod (stdOrthonormalBasis ℝ F)) _ x).trans
    ?_).trans (congrArg₂ _ (laplacian_fst_eq_sum hf) (laplacian_snd_eq_sum hf)).symm
  simp only [h1, OrthonormalBasis.prod_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

theorem laplacian_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hf : ContDiff ℝ 2 f)
    (x : WithLp 2 (E × F)) :
    Δ (fun x : WithLp 2 (E × F) => f (ofLp x)) x =
      Δ (fun y => f (y, x.snd)) x.fst + Δ (fun z => f (x.fst, z)) x.snd :=
  hf.contDiffAt.laplacian_prod

/-- The Laplacian after a multiplication. -/
theorem _root_.ContDiffAt.laplacian_comp_smul [FiniteDimensional ℝ E] {f : E → G} {t : ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f (t • x)) : Δ (fun y => f (t • y)) x = t ^ 2 • Δ f (t • x) := by
  rw [laplacian_eq_sum (stdOrthonormalBasis ℝ E), laplacian_eq_sum (stdOrthonormalBasis ℝ E),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := fderiv_fderiv_comp (t • ContinuousLinearMap.id ℝ E) 0 (y := x) (by simpa using hf)
    (stdOrthonormalBasis ℝ E i)
  simpa [sq, mul_smul] using h1

/-- **The derivatives of the Laplacian along the first factor**. -/
theorem norm_iteratedFDeriv_laplacian_fst_le [FiniteDimensional ℝ E] (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (x : E × F) :
    ContDiff ℝ ∞ (fun x : E × F => Δ (fun y => f (y, x.2)) x.1) ∧
      ‖iteratedFDeriv ℝ n (fun x : E × F => Δ (fun y => f (y, x.2)) x.1) x‖ ≤
        finrank ℝ E * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  have h := norm_iteratedFDeriv_sum_le hf (v := fun i => (stdOrthonormalBasis ℝ E i, (0 : F)))
    (fun i => by simp [Prod.norm_def]) n x
  rwa [Fintype.card_fin, ← funext fun _ =>
    laplacian_fst_eq_sum (contDiff_infty.1 hf 2).contDiffAt] at h

/-- **The derivatives of the Laplacian along the second factor**. -/
theorem norm_iteratedFDeriv_laplacian_snd_le [FiniteDimensional ℝ F] (hf : ContDiff ℝ ∞ f) (n : ℕ)
    (x : E × F) :
    ContDiff ℝ ∞ (fun x : E × F => Δ (fun z => f (x.1, z)) x.2) ∧
      ‖iteratedFDeriv ℝ n (fun x : E × F => Δ (fun z => f (x.1, z)) x.2) x‖ ≤
        finrank ℝ F * ‖iteratedFDeriv ℝ (n + 2) f x‖ := by
  have h := norm_iteratedFDeriv_sum_le hf (v := fun i => ((0 : E), stdOrthonormalBasis ℝ F i))
    (fun i => by simp [Prod.norm_def]) n x
  rwa [Fintype.card_fin, ← funext fun _ =>
    laplacian_snd_eq_sum (contDiff_infty.1 hf 2).contDiffAt] at h

end LaplacianDecay
