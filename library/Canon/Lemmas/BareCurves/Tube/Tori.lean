/-
The two solid tori in the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# The two solid tori in the standard tube

The two solid tori are closed Lagrangian submanifolds of the standard tube.

## Main definition

* `BareCurves.tubeInverse`: the inverse of the embedding.

## Main results

* `BareCurves.mem_range_tubeBrane`: the equations of the two solid tori.
* `BareCurves.mfderiv_tubeBrane`: their tangent spaces.
* `BareCurves.isLagrangianEmbedding_tubeBrane`: the solid tori are closed and Lagrangian.
-/

open Manifold OpenPartialHomeomorph Set SkeinCount TopologicalSpace
open Homfly hiding thickening
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The inverse of the embedding `tubeBrane` of the two solid tori. -/
def tubeInverse (z : Fin 3 → ℂ) : R3 :=
  if ‖z 0‖ < 3 / 2 then
    !₂[(3 + (z 2).re) / 8 * (z 0).re, -((3 + (z 2).re) / 8 * (z 0).im), univUnitBall.symm (z 1).re]
  else
    !₂[(3 - (z 2).im) / 4 * (z 0).re, (3 - (z 2).im) / 4 * (z 0).im, univUnitBall.symm (-(z 1).im)]

theorem div_sqrt_eq (x : ℝ) : x / √(1 + x ^ 2) = univUnitBall x := by
  simp [univUnitBall_apply, div_eq_inv_mul]

/-- The two formulas for the embedding. -/
theorem tubeBrane_apply (m : thickening tubeRegion) :
    (‖shadow m.1‖ ∈ Ioo (1 / 4) (1 / 2) ∧ (tubeBrane m).1 =
      ![conj (shadow m.1) / ‖shadow m.1‖, (univUnitBall (m.1 2) : ℝ), (8 * ‖shadow m.1‖ - 3 : ℝ)]) ∨
    (‖shadow m.1‖ ∈ Ioo 1 2 ∧ (tubeBrane m).1 = ![2 * shadow m.1 / ‖shadow m.1‖,
      -Complex.I * (univUnitBall (m.1 2) : ℝ), -Complex.I * (2 * ‖shadow m.1‖ - 3 : ℝ)]) := by
  have h : shadow m.1 ∈ tubeRegion := interior_subset m.2
  rcases h with h | h
  · refine .inl ⟨h, ?_⟩
    rw [← div_sqrt_eq]
    exact if_pos (h.2.trans (by norm_num))
  · refine .inr ⟨h, ?_⟩
    rw [← div_sqrt_eq]
    exact if_neg (by linarith [h.1])

theorem tube_apply_zero_ne_zero (z : tube) : z.1 0 ≠ 0 := fun h => by
  have h1 := z.2.1.1
  rw [h, norm_zero] at h1
  norm_num at h1

theorem isOpen_tubeRegion : IsOpen tubeRegion :=
  (isOpen_Ioo.union isOpen_Ioo).preimage continuous_norm

/-- The two solid tori. -/
theorem mem_range_tubeBrane {z : tube} : z ∈ range tubeBrane ↔
    (‖z.1 0‖ = 1 ∧ (z.1 1).im = 0 ∧ (z.1 2).im = 0) ∨
      (‖z.1 0‖ = 2 ∧ (z.1 1).re = 0 ∧ (z.1 2).re = 0) := by
  constructor
  · rintro ⟨m, rfl⟩
    rcases tubeBrane_apply m with ⟨h, h1⟩ | ⟨h, h1⟩ <;>
      have h0 : ‖shadow m.1‖ ≠ 0 := by linarith [h.1]
    · left
      rw [h1]
      simp [h0]
    · right
      rw [h1]
      simp [h0]
  · have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt z.2.2.1)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt z.2.2.1)
    have h3 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt z.2.2.2)
    have h4 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt z.2.2.2)
    have h (p : R3) (hp : shadow p ∈ tubeRegion) :
        ∃ m : thickening tubeRegion, m.1 = p :=
      ⟨⟨p, isOpen_tubeRegion.interior_eq.symm.subset hp⟩, rfl⟩
    have hb {x : ℝ} (hx : -1 < x ∧ x < 1) : univUnitBall (univUnitBall.symm x) = x :=
      univUnitBall.right_inv (mem_ball_zero_iff.2 (abs_lt.2 hx))
    rintro (⟨h5, h6, h7⟩ | ⟨h5, h6, h7⟩)
    · have h8 : ‖z.1 0‖ < 3 / 2 := by rw [h5]; norm_num
      have h9 : conj (shadow (tubeInverse z)) = ((3 + (z.1 2).re) / 8 : ℝ) * z.1 0 := by
        rw [tubeInverse, if_pos h8]
        refine Complex.ext ?_ ?_ <;> simp [shadow]
      have h10 : ‖shadow (tubeInverse z)‖ = (3 + (z.1 2).re) / 8 := by
        rw [← RCLike.norm_conj, h9, norm_mul, h5, Complex.norm_real, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have h11 : tubeInverse z.1 2 = univUnitBall.symm (z.1 1).re := by
        rw [tubeInverse, if_pos h8]
        simp
      obtain ⟨m, hm⟩ := h (tubeInverse z) (.inl (by rw [h10]; constructor <;> linarith))
      obtain ⟨-, h⟩ := (tubeBrane_apply m).resolve_right fun h => by
        rw [hm, h10] at h
        linarith [h.1.1]
      refine ⟨m, Subtype.ext ?_⟩
      rw [h, hm, h9, h10, h11, hb h1]
      ext k
      fin_cases k
      · exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith))
      · exact Complex.ext rfl h6.symm
      · refine Complex.ext ?_ h7.symm
        simp
        ring
    · have h8 : ¬‖z.1 0‖ < 3 / 2 := by rw [h5]; norm_num
      have h9 : shadow (tubeInverse z) = ((3 - (z.1 2).im) / 4 : ℝ) * z.1 0 := by
        rw [tubeInverse, if_neg h8]
        refine Complex.ext ?_ ?_ <;> simp [shadow]
      have h10 : ‖shadow (tubeInverse z)‖ = (3 - (z.1 2).im) / 2 := by
        rw [h9, norm_mul, h5, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        ring
      have h11 : tubeInverse z.1 2 = univUnitBall.symm (-(z.1 1).im) := by
        rw [tubeInverse, if_neg h8]
        simp
      obtain ⟨m, hm⟩ := h (tubeInverse z) (.inr (by rw [h10]; constructor <;> linarith))
      obtain ⟨-, h⟩ := (tubeBrane_apply m).resolve_left fun h => by
        rw [hm, h10] at h
        linarith [h.1.2]
      refine ⟨m, Subtype.ext ?_⟩
      rw [h, hm, h10, h9, h11, hb ⟨by linarith, by linarith⟩]
      ext k
      fin_cases k
      · refine (div_eq_iff (Complex.ofReal_ne_zero.2 (by linarith))).2 ?_
        simp
        ring
      · refine Complex.ext ?_ ?_ <;> simp [h6]
      · refine Complex.ext ?_ ?_ <;> simp [h7]
        ring

theorem contDiffAt_tubeInverse {z : tube} (hz : z ∈ range tubeBrane) :
    ContDiffAt ℝ ∞ tubeInverse z := by
  have h (k : Fin 3) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => (z k).re) z.1 :=
    Complex.reCLM.contDiff.contDiffAt.comp z.1 (contDiff_apply ℝ ℂ k).contDiffAt
  have h' (k : Fin 3) : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => (z k).im) z.1 :=
    Complex.imCLM.contDiff.contDiffAt.comp z.1 (contDiff_apply ℝ ℂ k).contDiffAt
  have hb {x : ℝ} (hx : |x| ≤ ‖z.1 1‖) : ContDiffAt ℝ ∞ univUnitBall.symm x :=
    contDiffOn_univUnitBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hx.trans_lt z.2.2.1)))
  have hn : Continuous fun z : Fin 3 → ℂ => ‖z 0‖ := (continuous_apply 0).norm
  rcases mem_range_tubeBrane.1 hz with ⟨h0, -⟩ | ⟨h0, -⟩
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun k => ?_)
      ((hn.continuousAt.eventually_lt continuousAt_const (h0.trans_lt (by norm_num))).mono
        fun y hy => if_pos hy)
    fin_cases k
    · exact ((contDiffAt_const.add (h 2)).div_const 8).mul (h 0)
    · exact (((contDiffAt_const.add (h 2)).div_const 8).mul (h' 0)).neg
    · exact (hb (Complex.abs_re_le_norm _)).comp z.1 (h 1)
  · refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_euclidean.2 fun k => ?_)
      ((continuousAt_const.eventually_lt hn.continuousAt
        (by rw [h0]; norm_num : (3 / 2 : ℝ) < ‖z.1 0‖)).mono
        fun y hy => if_neg hy.not_gt)
    fin_cases k
    · exact ((contDiffAt_const.sub (h' 2)).div_const 4).mul (h 0)
    · exact ((contDiffAt_const.sub (h' 2)).div_const 4).mul (h' 0)
    · exact (hb ((abs_neg _).trans_le (Complex.abs_im_le_norm _))).comp z.1 (h' 1).neg

theorem contMDiff_tubeBrane : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ tubeBrane := by
  refine contMDiff_opens_iff.2 fun m => ?_
  have hs : ContDiff ℝ ∞ shadow := Complex.equivRealProdCLM.symm.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun p : R3 => (p 0, p 1))
  have h (f : ℂ → ℂ) (hf : ContDiff ℝ ∞ f) (a b : ℂ) (c : ℝ) (h0 : 0 < ‖shadow m.1‖) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) ∞ (fun m : thickening tubeRegion =>
        ![f (shadow m.1) / ‖shadow m.1‖, a * (univUnitBall (m.1 2) : ℝ),
          a * (c * ‖shadow m.1‖ - 3 : ℝ)]) m := by
    have hn := hs.contDiffAt.norm ℝ (norm_pos_iff.1 h0)
    refine ContMDiffAt.comp (g := fun p : R3 => ![f (shadow p) / ‖shadow p‖,
        a * (univUnitBall (p 2) : ℝ), a * (c * ‖shadow p‖ - 3 : ℝ)]) m
      (ContDiffAt.contMDiffAt (contDiffAt_pi.2 fun k => ?_)) (contMDiff_subtype_val m)
    have hr {g : R3 → ℝ} (hg : ContDiffAt ℝ ∞ g m.1) :
        ContDiffAt ℝ ∞ (fun p => (g p : ℂ)) m.1 := Complex.ofRealCLM.contDiff.contDiffAt.comp m.1 hg
    fin_cases k
    · exact (hf.contDiffAt.comp m.1 hs.contDiffAt).mul
        ((hr hn).inv (Complex.ofReal_ne_zero.2 h0.ne'))
    · exact contDiffAt_const.mul (hr (contDiff_univUnitBall.contDiffAt.comp m.1 (by fun_prop)))
    · exact contDiffAt_const.mul (hr ((contDiffAt_const.mul hn).sub contDiffAt_const))
  have hc : Continuous fun m : thickening tubeRegion => ‖shadow m.1‖ :=
    (hs.continuous.comp continuous_subtype_val).norm
  rcases tubeBrane_apply m with ⟨h0, -⟩ | ⟨h0, -⟩
  · refine (h conj Complex.conjCLE.contDiff 1 1 8 (by linarith [h0.1])).congr_of_eventuallyEq
      ((hc.continuousAt.eventually_lt continuousAt_const h0.2).mono fun m' hm => ?_)
    refine ((tubeBrane_apply m').resolve_right fun h => by linarith [h.1.1]).2.trans ?_
    simp
  · refine (h (2 * ·) (contDiff_const.mul contDiff_id) (-Complex.I) 1 2
      (by linarith [h0.1])).congr_of_eventuallyEq
      ((continuousAt_const.eventually_lt hc.continuousAt h0.1).mono fun m' hm => ?_)
    exact ((tubeBrane_apply m').resolve_left fun h => by linarith [h.1.2]).2

theorem tubeInverse_tubeBrane (m : thickening tubeRegion) : tubeInverse (tubeBrane m) = m := by
  have hb : univUnitBall.symm (univUnitBall (m.1 2)) = m.1 2 := univUnitBall.left_inv (mem_univ _)
  rcases tubeBrane_apply m with ⟨h, h1⟩ | ⟨h, h1⟩ <;>
    have h0 : ‖shadow m.1‖ ≠ 0 := by linarith [h.1]
  · have h2 : ‖(tubeBrane m).1 0‖ < 3 / 2 := by
      rw [h1]
      simp [h0]
      norm_num
    rw [tubeInverse, if_pos h2, h1]
    ext k
    fin_cases k
    · suffices ‖shadow m.1‖ * ((shadow m.1).re / ‖shadow m.1‖) = (shadow m.1).re by simpa
      field_simp
    · suffices ‖shadow m.1‖ * ((shadow m.1).im / ‖shadow m.1‖) = (shadow m.1).im by simpa [neg_div]
      field_simp
    · exact hb
  · have h2 : ¬‖(tubeBrane m).1 0‖ < 3 / 2 := by
      rw [h1]
      simp [h0]
      norm_num
    rw [tubeInverse, if_neg h2, h1]
    ext k
    fin_cases k
    · suffices 2 * ‖shadow m.1‖ / 4 * (2 * (shadow m.1).re / ‖shadow m.1‖) = (shadow m.1).re by
        simpa
      field_simp
      norm_num
    · suffices 2 * ‖shadow m.1‖ / 4 * (2 * (shadow m.1).im / ‖shadow m.1‖) = (shadow m.1).im by
        simpa
      field_simp
      norm_num
    · simpa using hb

/-- The derivative of a function of a map to an open part of a vector space. -/
theorem hasMFDerivAt_comp_val {E F V H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [TopologicalSpace S] [ChartedSpace H S]
    {U : Opens E} {u : S → U} {p : S} {A : E → F} (hA : DifferentiableAt ℝ A (u p))
    (hu : MDifferentiableAt I 𝓘(ℝ, E) u p) : HasMFDerivAt I 𝓘(ℝ, F) (fun q => A (u q)) p
      ((fderiv ℝ A (u p)).comp (mfderiv I 𝓘(ℝ, E) u p)) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) (u p) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h2 := (hA.hasFDerivAt.hasMFDerivAt.comp (u p) h1.hasMFDerivAt).comp p hu.hasMFDerivAt
  rw [mfderiv_opens_subtype_val] at h2
  exact h2

/-- A smooth map between open subsets of vector spaces is an embedding if it has a smooth left
inverse. -/
theorem isEmbeddedSubmanifold_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Opens E} {V : Opens F} {i : V → U}
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i) {g : E → F} (hg : ∀ m, ContDiffAt ℝ ∞ g (i m))
    (h : ∀ m, g (i m) = m) : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i := by
  refine ⟨⟨Topology.isInducing_iff_nhds.2 fun m => ?_, fun m m' h1 =>
    Subtype.ext (by rw [← h, h1, h])⟩, hi, fun m => ?_⟩
  · refine le_antisymm hi.continuous.continuousAt.le_comap ?_
    have h1 := (hg m).continuousAt.tendsto.comp (continuous_subtype_val.continuousAt.tendsto.comp
      (Filter.tendsto_comap (f := i) (x := 𝓝 (i m))))
    simp only [Function.comp_def, h] at h1
    exact Filter.tendsto_id'.1 (tendsto_subtype_rng.2 h1)
  · have h1 := ((hasMFDerivAt_comp_val ((hg m).differentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (.of_forall fun m => (h m).symm)).mfderiv
    rw [mfderiv_opens_subtype_val] at h1
    exact Function.LeftInverse.injective (g := fderiv ℝ g (i m)) fun v =>
      (DFunLike.congr_fun h1 v).symm

/-- **The derivatives along the two solid tori**, by their equations. -/
theorem mfderiv_tubeBrane (m : thickening tubeRegion) :
    let D : R3 →L[ℝ] Fin 3 → ℂ := mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m
    (∀ v, (conj ((tubeBrane m).1 0) * D v 0).re = 0) ∧
      ((∀ v, (D v 1).im = 0 ∧ (D v 2).im = 0) ∨ ∀ v, (D v 1).re = 0 ∧ (D v 2).re = 0) := by
  intro D
  set z := (tubeBrane m).1 with hz
  have h {A : (Fin 3 → ℂ) → ℝ} {A' : (Fin 3 → ℂ) →L[ℝ] ℝ} (hA : HasFDerivAt A A' z) {r : ℝ}
      (h : (fun m => A (tubeBrane m)) =ᶠ[𝓝 m] fun _ => r) (v) : A' (D v) = 0 := by
    have h1 := (hasMFDerivAt_comp_val hA.differentiableAt
      (contMDiff_tubeBrane.mdifferentiableAt (by simp))).mfderiv
    rw [h.mfderiv_eq, mfderiv_const, ← hz, hA.fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hp (k) : HasFDerivAt (fun z : Fin 3 → ℂ => z k) (.proj k : (Fin 3 → ℂ) →L[ℝ] ℂ) z :=
    hasFDerivAt_apply k z
  have hr (k) := Complex.reCLM.hasFDerivAt.comp z (hp k)
  have hi (k) := Complex.imCLM.hasFDerivAt.comp z (hp k)
  have hc : Continuous fun m => ‖(tubeBrane m).1 0‖ :=
    ((continuous_apply 0).comp (continuous_subtype_val.comp contMDiff_tubeBrane.continuous)).norm
  have h0 {r : ℝ} (h1 : ∀ᶠ m in 𝓝 m, ‖(tubeBrane m).1 0‖ = r) (v) :
      (conj (z 0) * D v 0).re = 0 := by
    have h3 := h ((hasStrictFDerivAt_norm_sq (z 0)).hasFDerivAt.comp z (hp 0))
      (h1.mono fun m h => congrArg (· ^ 2) h) v
    simp at h3
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  rcases mem_range_tubeBrane.1 (mem_range_self m) with ⟨h1, -⟩ | ⟨h1, -⟩
  · have h2 := (hc.continuousAt.eventually_lt continuousAt_const
      (h1.trans_lt (by norm_num : 1 < (3 / 2 : ℝ)))).mono fun m' hm =>
        (mem_range_tubeBrane.1 (mem_range_self m')).resolve_right fun h => by linarith
    exact ⟨h0 (h2.mono fun m h => h.1), .inl fun v =>
      ⟨h (hi 1) (r := 0) (h2.mono fun m' h => h.2.1) v,
        h (hi 2) (r := 0) (h2.mono fun m' h => h.2.2) v⟩⟩
  · have h2 := (continuousAt_const.eventually_lt hc.continuousAt
      (by rw [h1]; norm_num : (3 / 2 : ℝ) < ‖z 0‖)).mono fun m' hm =>
        (mem_range_tubeBrane.1 (mem_range_self m')).resolve_left fun h => by linarith
    exact ⟨h0 (h2.mono fun m h => h.1), .inr fun v =>
      ⟨h (hr 1) (r := 0) (h2.mono fun m' h => h.2.1) v,
        h (hr 2) (r := 0) (h2.mono fun m' h => h.2.2) v⟩⟩

/-- The form vanishes on the two solid tori. -/
theorem form_mfderiv_tubeBrane {c c' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm c c' σ) (m : thickening tubeRegion) (v w : R3) :
    σ.toFun (tubeBrane m) ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m v,
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m w] = 0 := by
  let D : R3 →L[ℝ] Fin 3 → ℂ := mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) tubeBrane m
  obtain ⟨h, h1⟩ := mfderiv_tubeBrane m
  have h0 : (conj (D v 0) * D w 0).im = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left
      (Complex.normSq_eq_zero.not.2 (tube_apply_zero_ne_zero (tubeBrane m)))
    have hv := h v
    have hw := h w
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hv hw
    rw [Complex.normSq_apply, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (((tubeBrane m).1 0).re * (D w 0).im - ((tubeBrane m).1 0).im * (D w 0).re) *
      hv - (((tubeBrane m).1 0).re * (D v 0).im - ((tubeBrane m).1 0).im * (D v 0).re) * hw
  refine (hσ.2.2 (tubeBrane m) (D v) (D w)).trans ?_
  rw [h0]
  rcases h1 with h1 | h1 <;> simp [D, h1]

/-- The equations of the two solid tori. -/
theorem isClosed_setOf_tori : IsClosed {z : Fin 3 → ℂ |
    (‖z 0‖ = 1 ∧ (z 1).im = 0 ∧ (z 2).im = 0) ∨ (‖z 0‖ = 2 ∧ (z 1).re = 0 ∧ (z 2).re = 0)} := by
  have h0 : Continuous fun z : Fin 3 → ℂ => ‖z 0‖ := (continuous_apply 0).norm
  have h1 (k) : Continuous fun z : Fin 3 → ℂ => (z k).re :=
    Complex.continuous_re.comp (continuous_apply k)
  have h2 (k) : Continuous fun z : Fin 3 → ℂ => (z k).im :=
    Complex.continuous_im.comp (continuous_apply k)
  exact ((isClosed_eq h0 continuous_const).inter ((isClosed_eq (h2 1) continuous_const).inter
    (isClosed_eq (h2 2) continuous_const))).union ((isClosed_eq h0 continuous_const).inter
      ((isClosed_eq (h1 1) continuous_const).inter (isClosed_eq (h1 2) continuous_const)))

/-- The two solid tori are closed and Lagrangian. -/
theorem isLagrangianEmbedding_tubeBrane {c c' : ℝ}
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hσ : IsProductForm c c' σ) :
    IsClosed (range tubeBrane) ∧ σ.IsLagrangianEmbedding (𝓡 3) tubeBrane := by
  refine ⟨?_, isEmbeddedSubmanifold_of_leftInverse contMDiff_tubeBrane
    (fun m => contDiffAt_tubeInverse (mem_range_self m)) tubeInverse_tubeBrane, ?_,
      fun m v w => form_mfderiv_tubeBrane hσ m v w⟩
  · rw [Set.ext fun z => mem_range_tubeBrane (z := z)]
    exact isClosed_setOf_tori.preimage continuous_subtype_val
  · rw [finrank_real_of_complex, Module.finrank_fin_fun, finrank_euclideanSpace_fin]

end BareCurves

end
