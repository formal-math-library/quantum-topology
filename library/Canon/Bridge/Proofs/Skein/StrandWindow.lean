/-
The parameter of a link along a strand seen in a chart.
-/
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Skein.FramedLink
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The parameter of a link along a strand in a chart

When, near one point of a chart, the curves of a link run along one straightened strand, the
strand is run through by one component, at a parameter depending smoothly on the coordinate
along it, and nothing else of the link is near the point.  A function with compact support in a
chart extends by zero to a smooth function on the manifold.

## Main results

* `Skein.OtherBridge.exists_strand_parameter`: the parameter along the strand.
* `Skein.OtherBridge.contMDiff_extend_zero_of_embedding`: extension by zero.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A smooth function of compact support on space, also depending on a parameter, extends by zero
to a smooth function on the manifold. -/
theorem contMDiff_extend_zero_of_embedding [T2Space M] {P V : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q))
    {f : EuclideanSpace ℝ (Fin 3) × P → V} (hf : ContDiff ℝ ∞ f)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hfC : ∀ q a, q ∉ C → f (q, a) = 0) :
    ContMDiff (I.prod 𝓘(ℝ, P)) 𝓘(ℝ, V) ∞
      fun y : M × P => extend φ (fun q => f (q, y.2)) 0 y.1 := by
  rintro ⟨y, a⟩
  by_cases hy : y ∈ range φ
  · obtain ⟨q, rfl⟩ := hy
    have hinv := Canon.contMDiffAt_invFun hφ hemb (hbij q)
    have hg : ContMDiffAt (I.prod 𝓘(ℝ, P)) 𝓘(ℝ, V) ∞
        (fun z : M × P => f (invFun φ z.1, z.2)) (φ q, a) :=
      hf.contMDiff.contMDiffAt.comp (f := fun z : M × P => (invFun φ z.1, z.2)) (φ q, a)
        ((hinv.comp (φ q, a) contMDiffAt_fst).prodMk_space contMDiffAt_snd)
    refine hg.congr_of_eventuallyEq ?_
    filter_upwards [(hemb.isOpen_range.preimage continuous_fst).mem_nhds
      (show ((φ q, a) : M × P).1 ∈ range φ from ⟨q, rfl⟩)] with z hz
    obtain ⟨p, hp⟩ := hz
    rw [← hp, hemb.injective.extend_apply, leftInverse_invFun hemb.injective p]
  · have hclosed : IsClosed (φ '' C) := (hC.image hφ.continuous).isClosed
    refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(hclosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show ((y, a) : M × P).1 ∈ (φ '' C)ᶜ from fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩)] with z hz
    by_cases hzr : z.1 ∈ range φ
    · obtain ⟨p, hp⟩ := hzr
      rw [← hp, hemb.injective.extend_apply, hfC p z.2 fun hpC => hz ⟨p, hpC, hp⟩]
    · exact extend_apply' _ _ _ hzr

variable [IsManifold I ∞ M]

/-- **The parameter along a strand.**  Let the curves of a link, near the point `l 0` of a chart,
run along the line `l`, which has the coordinate `a` as its parameter.  Then one component runs
through `l` at a parameter depending smoothly on it, and no other point of the link is near. -/
theorem exists_strand_parameter [FiniteDimensional ℝ E] (L : Canon.FramedLink I M)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hemb : Topology.IsOpenEmbedding φ)
    (hbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q))
    {l : ℝ → EuclideanSpace ℝ (Fin 3)} (hl : ContDiff ℝ ∞ l) {a : Fin 3} (ha : ∀ x, l x a = x)
    {δ : ℝ} (hδ : 0 < δ) (hmem : φ (l 0) ∈ L.image)
    (hline : ∀ i t q, ‖q - l 0‖ < δ → L.curve i t = φ q → ∃ x, q = l x) :
    ∃ (i : Fin L.numComponents) (T : ℝ → ℝ) (ρ : ℝ), 0 < ρ ∧ ρ ≤ δ ∧ ContDiff ℝ ∞ T ∧
      (∀ x ∈ Icc (-ρ) ρ, L.curve i (T x) = φ (l x) ∧ deriv T x ≠ 0 ∧ |T x - T 0| < 1 / 8) ∧
      ∀ j t q, ‖q - l 0‖ < ρ → L.curve j t = φ q →
        ∃ (x : ℝ) (m : ℤ), x ∈ Icc (-ρ) ρ ∧ q = l x ∧ j = i ∧ t = T x + m := by
  obtain ⟨i, t₀, hit⟩ := Canon.FramedLink.mem_image.1 hmem
  set γ : ℝ → M := L.curve i with hγdef
  have hγ₀ : γ t₀ = φ (l 0) := hit
  have hγs : ContMDiff 𝓘(ℝ) I ∞ γ := L.contMDiff_curve i
  -- the curve in the chart
  let O : Set ℝ := γ ⁻¹' range φ
  have hO : IsOpen O := hemb.isOpen_range.preimage hγs.continuous
  have ht₀O : t₀ ∈ O := ⟨l 0, hγ₀.symm⟩
  let u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => invFun φ (γ t)
  have hu : ∀ t ∈ O, ContDiffAt ℝ ∞ u t := fun t ⟨q, hq⟩ => by
    have h := Canon.contMDiffAt_invFun hφ hemb (hbij q)
    rw [hq] at h
    exact (h.comp t (hγs t)).contDiffAt
  have hu₀ : u t₀ = l 0 := by
    show invFun φ (γ t₀) = l 0
    rw [hγ₀, leftInverse_invFun hemb.injective]
  have hφu : ∀ t ∈ O, φ (u t) = γ t := fun t ht => invFun_eq ht
  -- near the time it follows the line
  have hnear : ∀ᶠ t in 𝓝 t₀, t ∈ O ∧ u t = l (u t a) := by
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖u t - l 0‖ < δ :=
      (((hu t₀ ht₀O).continuousAt.sub continuousAt_const).norm).eventually_lt continuousAt_const
        (by simpa [hu₀] using hδ)
    filter_upwards [h1, hO.mem_nhds ht₀O] with t ht htO
    obtain ⟨x, hx⟩ := hline i t (u t) ht (hφu t htO).symm
    exact ⟨htO, by rw [hx, ha]⟩
  let c : ℝ → ℝ := fun t => u t a
  have hc : ∀ t ∈ O, ContDiffAt ℝ ∞ c t := fun t ht =>
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp t (hu t ht)
  have hc₀ : c t₀ = 0 := by
    show u t₀ a = 0
    rw [hu₀, ha]
  have hcd : HasDerivAt c (deriv c t₀) t₀ :=
    ((hc t₀ ht₀O).differentiableAt (by simp)).hasDerivAt
  have hc' : deriv c t₀ ≠ 0 := by
    intro h0
    have hlc : HasDerivAt (fun t => l (c t)) (0 : EuclideanSpace ℝ (Fin 3)) t₀ := by
      have h := ((hl.differentiable (by simp)) (c t₀)).hasDerivAt.scomp t₀ (h0 ▸ hcd)
      rwa [zero_smul] at h
    have hu' : HasFDerivAt (𝕜 := ℝ) u (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) t₀ := by
      have h : HasDerivAt u 0 t₀ :=
        hlc.congr_of_eventuallyEq (hnear.mono fun t ht => ht.2)
      simpa using h.hasFDerivAt
    have hγ' : HasMFDerivAt 𝓘(ℝ) I (φ ∘ u) t₀
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (u t₀)).comp
          (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) :=
      (hφ.mdifferentiableAt (by simp)).hasMFDerivAt.comp t₀ hu'.hasMFDerivAt
    have hγ'' : mfderiv 𝓘(ℝ) I γ t₀ = _ :=
      (hγ'.congr_of_eventuallyEq ((hnear.mono fun t ht => (hφu t ht.1).symm))).mfderiv
    refine L.curveVelocity_ne_zero i t₀ ?_
    show mfderiv 𝓘(ℝ) I γ t₀ (1 : ℝ) = 0
    rw [hγ'']
    exact map_zero (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (u t₀))
  -- its inverse
  have hf' := hcd.hasFDerivAt_equiv hc'
  set e := (hc t₀ ht₀O).toOpenPartialHomeomorph c hf' (by simp) with he
  have hes : t₀ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have he0 : e.symm 0 = t₀ := by
    rw [← hc₀]
    exact e.left_inv hes
  have h0t : (0 : ℝ) ∈ e.target := hc₀ ▸ e.map_source hes
  have hgood : ∀ᶠ t in 𝓝 t₀, (t ∈ O ∧ u t = l (c t)) ∧ deriv c t ≠ 0 ∧ |t - t₀| < 1 / 16 := by
    have hcd' : ContinuousAt (deriv c) t₀ := by
      obtain ⟨U, hU, hUc⟩ := (hc t₀ ht₀O).contDiffOn (m := 2) (WithTop.coe_le_coe.2 le_top)
        (by simp)
      obtain ⟨W, hWU, hW, htW⟩ := mem_nhds_iff.1 hU
      exact ((hUc.mono hWU).continuousOn_deriv_of_isOpen hW (by norm_num)).continuousAt
        (hW.mem_nhds htW)
    exact hnear.and ((hcd'.eventually_ne hc').and
      (((continuous_id.sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const
        (by norm_num)))
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ), x ∈ e.target ∧ ((e.symm x ∈ O ∧ u (e.symm x) = l (c (e.symm x))) ∧
      deriv c (e.symm x) ≠ 0 ∧ |e.symm x - t₀| < 1 / 16) := by
    refine (e.open_target.eventually_mem h0t).and ?_
    have ht : Tendsto e.symm (𝓝 0) (𝓝 t₀) := he0 ▸ e.continuousAt_symm h0t
    exact ht.eventually hgood
  obtain ⟨r, hr, hrev⟩ := Metric.eventually_nhds_iff.1 hev
  have hsymm : ∀ x, dist x 0 < r → ContDiffAt ℝ ∞ e.symm x := fun x hx => by
    obtain ⟨hxt, ⟨hxO, -⟩, hxd, -⟩ := hrev hx
    refine e.contDiffAt_symm hxt
      (((hc _ hxO).differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hxd) ?_
    exact hc _ hxO
  let η : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let T : ℝ → ℝ := fun x => t₀ + η x * (e.symm x - t₀)
  have hT : ContDiff ℝ ∞ T := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : dist x 0 < r
    · exact contDiffAt_const.add (η.contDiffAt.mul ((hsymm x hx).sub contDiffAt_const))
    · refine (contDiffAt_const (c := t₀)).congr_of_eventuallyEq ?_
      have hx' : x ∈ (Metric.closedBall (0 : ℝ) (r / 2))ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
        linarith
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      have : η y = 0 := η.zero_of_le_dist (le_of_lt (by simpa using hy))
      simp [T, this]
  have hTe : ∀ x, dist x 0 ≤ r / 4 → T x = e.symm x := fun x hx => by
    simp [T, η.one_of_mem_closedBall (Metric.mem_closedBall.2 hx)]
  have hTy : ∀ x, dist x 0 ≤ r / 5 → ∀ᶠ y in 𝓝 x, T y = e.symm y := fun x hx =>
    (((continuous_id.dist continuous_const).continuousAt (x := x)).eventually_lt continuousAt_const
      (lt_of_le_of_lt hx (show r / 5 < r / 4 by linarith))).mono fun y hy => hTe y hy.le
  have hrun : ∀ x, dist x 0 ≤ r / 5 → γ (T x) = φ (l x) ∧ deriv T x ≠ 0 ∧
      |T x - t₀| < 1 / 16 := fun x hx => by
    obtain ⟨hxt, ⟨hxO, hxl⟩, -, hxa⟩ := hrev (lt_of_le_of_lt hx (by linarith))
    rw [hTe x (hx.trans (by linarith))]
    have hcx : c (e.symm x) = x := e.right_inv hxt
    refine ⟨by rw [← hφu _ hxO, hxl, hcx], ?_, hxa⟩
    intro hd
    have h1 : HasDerivAt (c ∘ T) (deriv c (T x) * deriv T x) x := by
      rw [hTe x (hx.trans (by linarith))]
      exact (((hc _ hxO).differentiableAt (by simp)).hasDerivAt.comp_of_eq x
        ((hT.differentiable (by simp) x).hasDerivAt) (hTe x (hx.trans (by linarith))).symm)
    have h2 : HasDerivAt (c ∘ T) 1 x := by
      refine (hasDerivAt_id x).congr_of_eventuallyEq ?_
      have hev' : ∀ᶠ y in 𝓝 x, dist y 0 < r / 2 ∧ y ∈ e.target :=
        (((continuous_id.dist continuous_const).continuousAt (x := x)).eventually_lt
          continuousAt_const (lt_of_le_of_lt hx (by linarith))).and (e.open_target.eventually_mem hxt)
      filter_upwards [hTy x hx, hev'] with y hy hy'
      show c (T y) = y
      rw [hy]
      exact e.right_inv hy'.2
    rw [hd, mul_zero] at h1
    exact zero_ne_one (h1.unique h2)
  refine ⟨i, T, min (r / 5) δ, lt_min (by positivity) hδ, min_le_right _ _, hT, fun x hx => ?_,
    fun j t q hq hjt => ?_⟩
  · have hx' : dist x 0 ≤ r / 5 := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_le.2 hx).trans (min_le_left _ _)
    obtain ⟨h1, h2, h3⟩ := hrun x hx'
    have h30 := (hrun 0 (by simp; positivity)).2.2
    refine ⟨h1, h2, ?_⟩
    rw [abs_lt] at h3 h30 ⊢
    constructor <;> linarith
  · obtain ⟨x, hx⟩ := hline j t q (hq.trans_le (min_le_right _ _)) hjt
    have hxa : |x| ≤ ‖q - l 0‖ := by
      have h := PiLp.norm_apply_le (q - l 0) a
      simpa [hx, ha] using h
    have hxρ : x ∈ Icc (-min (r / 5) δ) (min (r / 5) δ) := abs_le.1 (hxa.trans hq.le)
    have hrunx := (hrun x (by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (hxa.trans hq.le).trans (min_le_left _ _))).1
    obtain ⟨hij, m, hm⟩ := L.isFramedLinkBand.injective i j (T x) t
      (hrunx.trans ((congrArg φ hx).symm.trans hjt.symm))
    exact ⟨x, m, hxρ, hx, hij.symm, hm⟩

end Skein.OtherBridge
