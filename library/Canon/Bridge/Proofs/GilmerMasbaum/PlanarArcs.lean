/-
Smooth arcs in links that are flat in a coordinate copy of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMove
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam

/-!
# The pieces of a planar link over a disc

Where a link is planar over coordinates of space, its shadow in the plane is a smooth regular
curve. A connected piece of the shadow inside a disc that reaches the circle along vertical
tails is a smooth arc across the disc.

## Main results

* `Canon.Skein.BoxAlgebra.IsPlanarOver.exists_discArc`
-/

noncomputable section

open Set Function Filter Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling
open Complex (normSq equivRealProdCLM)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L : FramedLink I M} {P : Set (ℝ × ℝ)}

/-- The shadow in the plane, as a complex number, of a component in the coordinates `φ`. -/
def shadow (φ : Space → M) (L : FramedLink I M) (i : Fin L.numComponents) (t : ℝ) : ℂ :=
  ⟨invFun φ (L.curve i t) 0, invFun φ (L.curve i t) 1⟩

omit [FiniteDimensional ℝ E] in
lemma periodic_shadow (i : Fin L.numComponents) : Periodic (shadow φ L i) 1 := fun t => by
  simp [shadow, L.periodic_curve i t]

namespace IsPlanarOver

variable (h : IsPlanarOver φ L P) (hφ : IsPositiveEmbedding o φ)
include h hφ

/-- A point of a component over the range of the coordinates is the flat point over its shadow,
which lies in the set of the plane. -/
lemma curve_eq {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∈ range φ) :
    φ (flatPt (equivRealProdCLM (shadow φ L i t))) = L.curve i t ∧
      equivRealProdCLM (shadow φ L i t) ∈ P := by
  obtain ⟨q, hq, e⟩ := h.subset
    (show L.band i t ∈ {z ∈ L.support | z.proj ∈ range φ} from
      ⟨mem_iUnion.2 ⟨i, mem_range_self t⟩, ht⟩)
  obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
  have e' : φ (flatPt w) = L.curve i t := congrArg TotalSpace.proj e
  have hs : equivRealProdCLM (shadow φ L i t) = w := by
    rw [shadow, ← e', leftInverse_invFun hφ.1.injective]
    simp [flatPt, graphPt]
  exact ⟨by rw [hs, e'], hs ▸ hw⟩

omit hφ [FiniteDimensional ℝ E] in
/-- Over a point of the set of the plane there is a point of the link. -/
lemma exists_curve_eq {w : ℝ × ℝ} (hw : w ∈ P) :
    ∃ i t, L.curve i t = φ (flatPt w) := by
  obtain ⟨hz, -⟩ := h.superset
    (show framed I φ (flatPt w, vertical) ∈ framed I φ '' planarLift P from
      mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))
  obtain ⟨i, t, e⟩ := mem_iUnion.1 hz
  exact ⟨i, t, (congrArg TotalSpace.proj e : _)⟩

omit h in
/-- Where a component runs over the coordinates its shadow is smooth. -/
lemma contDiffAt_shadow {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∈ range φ) :
    ContDiffAt ℝ ∞ (shadow φ L i) t := by
  have h1 := contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv (invFun φ (L.curve i t)))
  rw [invFun_eq (mem_range.1 ht)] at h1
  have h2 : ContDiffAt ℝ ∞ (fun u => invFun φ (L.curve i u)) t :=
    contMDiffAt_iff_contDiffAt.1 (h1.comp t ((L.contMDiff_curve i) t))
  have hc : ∀ k : Fin 3, ContDiffAt ℝ ∞ (fun u => invFun φ (L.curve i u) k) t := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffAt.comp t h2
  exact equivRealProdCLM.symm.contDiff.contDiffAt.comp t ((hc 0).prodMk (hc 1))

/-- Where a component runs over the coordinates its shadow is regular. -/
lemma deriv_shadow_ne {i : Fin L.numComponents} {t : ℝ} (ht : L.curve i t ∈ range φ) :
    deriv (shadow φ L i) t ≠ 0 := by
  intro h0
  have hev : L.curve i =ᶠ[𝓝 t] φ ∘ fun u => flatPt (equivRealProdCLM (shadow φ L i u)) := by
    filter_upwards [(L.continuous_curve i).continuousAt.eventually_mem
      (hφ.1.isOpen_range.mem_nhds ht)] with u hu
    exact (h.curve_eq hφ hu).1.symm
  have hflat : ContDiff ℝ ∞ flatPt := contDiff_piLp' 2 fun k => by
    fin_cases k
    exacts [contDiff_fst, contDiff_snd, contDiff_const]
  have hd : HasDerivAt (fun u => flatPt (equivRealProdCLM (shadow φ L i u))) (0 : Space) t := by
    have h1 := ((contDiffAt_shadow hφ ht).differentiableAt (by simp)).hasDerivAt
    rw [h0] at h1
    have h2 := ((hflat.comp equivRealProdCLM.contDiff).differentiable (by simp)
      (shadow φ L i t)).hasFDerivAt.comp_hasDerivAt t h1
    exact h2.congr_deriv (map_zero _)
  refine (L.isFramedLinkBand.independent i t).ne_zero (0 : Fin 2) ?_
  show curveVelocity I (L.curve i) t = 0
  rw [curveVelocity, hev.mfderiv_eq, mfderiv_comp t (hφ.2.1.mdifferentiable (by simp) _)
    hd.differentiableAt.mdifferentiableAt]
  have := hd.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [this]
  refine (congrArg (mfderiv (𝓡 3) I φ _) ?_).trans (map_zero (mfderiv (𝓡 3) I φ _))
  exact smul_zero (A := Space) (1 : ℝ)

variable [T2Space M]

/-- **A piece over a disc is an arc.** A compact connected set of the shadow inside a disc, open
in the shadow inside it, that reaches the circle and meets it in vertical tails only, is the
image of a smooth arc across the disc. -/
theorem exists_discArc {Q : Set (ℝ × ℝ)} {r : ℝ} (hr : 0 < r) (hQP : Q ⊆ P)
    (hQ : IsCompact Q) (hQc : IsPreconnected Q) (hdisc : ∀ w ∈ Q, w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2)
    (hopen : ∀ w ∈ Q, ∀ᶠ v in 𝓝 w, v ∈ P → v.1 ^ 2 + v.2 ^ 2 ≤ r ^ 2 → v ∈ Q)
    (htail : ∀ w ∈ Q, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 →
      w.2 ≠ 0 ∧ ∀ᶠ v in 𝓝 w, v ∈ P → v.1 = w.1)
    {a : ℝ × ℝ} (ha : a ∈ Q) (har : a.1 ^ 2 + a.2 ^ 2 = r ^ 2) :
    ∃ u : ℝ → ℂ, PlaneCurves.IsSmoothDiscArc u ∧ (r : ℂ) * u 0 = equivRealProdCLM.symm a ∧
      equivRealProdCLM '' ((fun z => (r : ℂ) * z) '' (u '' Icc 0 1)) = Q := by
  set e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM with he
  have hns : ∀ z : ℂ, normSq z = (e z).1 ^ 2 + (e z).2 ^ 2 := fun z => by
    simp [he, Complex.normSq_apply, sq]
  obtain ⟨i, t₀, et₀⟩ := h.exists_curve_eq (hQP ha)
  have hg₀ : e (shadow φ L i t₀) = a := by
    rw [shadow, et₀, leftInverse_invFun hφ.1.injective]
    simp [he, flatPt, graphPt]
  have hr₀ : L.curve i t₀ ∈ range φ := ⟨_, et₀.symm⟩
  set g := shadow φ L i with hgdef
  -- the crossing of the circle at a tail
  have hcross : ∀ t, L.curve i t ∈ range φ → e (g t) ∈ Q → normSq (g t) = r ^ 2 →
      deriv (fun v => normSq (g v)) t ≠ 0 := by
    intro t ht hQt hn
    obtain ⟨h2, hvert⟩ := htail _ hQt (by rw [← hns]; exact hn)
    have hd := ((contDiffAt_shadow hφ ht).differentiableAt (by simp)).hasDerivAt
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
    have hconst : (fun v => (g v).re) =ᶠ[𝓝 t] fun _ => (g t).re := by
      filter_upwards [(L.continuous_curve i).continuousAt.eventually_mem
        (hφ.1.isOpen_range.mem_nhds ht), (e.continuous.continuousAt.comp
          (contDiffAt_shadow hφ ht).continuousAt).eventually hvert] with v hv hv'
      simpa [he] using hv' (h.curve_eq hφ hv).2
    have hre0 : (deriv g t).re = 0 :=
      hre.unique ((hasDerivAt_const t (g t).re).congr_of_eventuallyEq hconst)
    have him0 : (deriv g t).im ≠ 0 := fun h0 =>
      deriv_shadow_ne h hφ ht (Complex.ext hre0 h0)
    have hsq : HasDerivAt (fun v => normSq (g v))
        ((deriv g t).re * (g t).re + (g t).re * (deriv g t).re +
          ((deriv g t).im * (g t).im + (g t).im * (deriv g t).im)) t :=
      (hre.mul hre).add (him.mul him) |>.congr_of_eventuallyEq
        (.of_forall fun v => Complex.normSq_apply _)
    rw [hsq.deriv, hre0]
    have h2' : (g t).im ≠ 0 := by simpa [he] using h2
    simpa [← two_mul, mul_comm] using mul_ne_zero h2' him0
  have hn₀ : normSq (g t₀) = r ^ 2 := by rw [hns, hg₀]; exact har
  -- the direction in which the link enters
  obtain ⟨σ, hσ, hσd⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      σ * deriv (fun v => normSq (g v)) t₀ < 0 := by
    rcases lt_or_gt_of_ne (hcross t₀ hr₀ (hg₀.symm ▸ ha) hn₀) with h' | h'
    · exact ⟨1, .inl rfl, by simpa using h'⟩
    · exact ⟨-1, .inr rfl, by simpa using h'⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  set γ : ℝ → M := fun u => L.curve i (t₀ + σ * u) with hγdef
  set G : ℝ → ℂ := fun u => g (t₀ + σ * u) with hGdef
  have hγc : Continuous γ := (L.continuous_curve i).comp (by fun_prop)
  have hγR : IsOpen {u | γ u ∈ range φ} := hφ.1.isOpen_range.preimage hγc
  have hGd : ∀ u, γ u ∈ range φ → ContDiffAt ℝ ∞ G u := fun u hu =>
    (contDiffAt_shadow hφ hu).comp u (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))
  have hG' : ∀ u, γ u ∈ range φ → HasDerivAt (fun v => normSq (G v))
      (σ * deriv (fun v => normSq (g v)) (t₀ + σ * u)) u := fun u hu => by
    have hc := contDiffAt_shadow hφ hu
    have hd : DifferentiableAt ℝ (fun v => normSq (g v)) (t₀ + σ * u) := by
      simp only [Complex.normSq_apply]
      have h1 := (Complex.reCLM.contDiff.contDiffAt.comp _ hc).differentiableAt (by simp)
      have h2 := (Complex.imCLM.contDiff.contDiffAt.comp _ hc).differentiableAt (by simp)
      exact (h1.mul h1).add (h2.mul h2)
    have := hd.hasDerivAt.comp u (((hasDerivAt_id u).const_mul σ).const_add t₀)
    simpa [comp_def, mul_comm] using this
  have hγ0 : γ 0 ∈ range φ := by simpa [hγdef] using hr₀
  have hG0 : G 0 = g t₀ := by simp [hGdef]
  have hper : ∀ u, γ (u + 1) = γ u ∧ G (u + 1) = G u := fun u => by
    have h1 : ∀ (f : ℝ → M), Periodic f 1 → f (t₀ + σ * (u + 1)) = f (t₀ + σ * u) := by
      intro f hf
      rcases hσ with rfl | rfl
      · rw [← hf (t₀ + 1 * u)]; ring_nf
      · rw [← hf (t₀ + -1 * (u + 1))]; ring_nf
    have h2 : L.curve i (t₀ + σ * (u + 1)) = L.curve i (t₀ + σ * u) := h1 _ (L.periodic_curve i)
    exact ⟨h2, by simp only [hGdef, hgdef, shadow, h2]⟩
  -- leaving the open disc
  set S : Set ℝ := {u | 0 < u ∧ ¬(γ u ∈ range φ ∧ normSq (G u) < r ^ 2)}
  have hS1 : (1 : ℝ) ∈ S := ⟨one_pos, fun hh => by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, (hper 0).1, (hper 0).2, hG0, hn₀] at hh
    exact lt_irrefl _ hh.2⟩
  have hSbd : BddBelow S := ⟨0, fun u hu => hu.1.le⟩
  set u₁ := sInf S
  have hslope : ∀ u, γ u ∈ range φ → ∀ s : ℝ,
      0 < s * (σ * deriv (fun v => normSq (g v)) (t₀ + σ * u)) →
      ∀ᶠ d in 𝓝[>] (0 : ℝ), normSq (G u) < normSq (G (u + s * d)) ∧
        normSq (G (u - s * d)) < normSq (G u) := by
    intro u hu s hpos
    have hline : HasDerivAt (fun d : ℝ => u + s * d) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add u
    have hd := (hG' u hu).comp_of_eq (0 : ℝ) hline (by simp)
    have hlt := (hasDerivAt_iff_tendsto_slope.1 hd).eventually
      (eventually_gt_nhds (show (0 : ℝ) < _ by linarith))
    have hright := hlt.filter_mono (nhdsWithin_mono (0 : ℝ) fun d (hd : 0 < d) => hd.ne')
    have hleft : Tendsto (fun d : ℝ => -d) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
        eventually_nhdsWithin_of_forall fun d (hd : 0 < d) => neg_ne_zero.2 hd.ne'⟩
    filter_upwards [hright, hleft.eventually hlt, self_mem_nhdsWithin] with d h1 h2 (hd : 0 < d)
    simp only [slope_def_field, comp_apply, mul_zero, add_zero, sub_zero] at h1 h2
    rw [lt_div_iff₀ hd, zero_mul] at h1
    rw [lt_div_iff_of_neg (neg_neg_of_pos hd), zero_mul, mul_neg, ← sub_eq_add_neg] at h2
    constructor <;> linarith
  have henter : ∀ᶠ d in 𝓝[>] (0 : ℝ), (γ d ∈ range φ ∧ normSq (G d) < r ^ 2) ∧
      r ^ 2 < normSq (G (-d)) := by
    have h1 := hslope 0 hγ0 (-1) (by simp only [mul_zero, add_zero]; linarith)
    filter_upwards [h1, mem_nhdsWithin_of_mem_nhds (hγR.mem_nhds hγ0)] with d hd hd'
    rw [hG0, hn₀] at hd
    simp only [zero_add, neg_mul, one_mul, zero_sub, neg_neg] at hd
    exact ⟨⟨hd', hd.2⟩, hd.1⟩
  obtain ⟨ε, hε, hεin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 henter
  have hu₁pos : 0 < u₁ := lt_of_lt_of_le hε (le_csInf ⟨1, hS1⟩ fun u hu => by
    by_contra hlt
    exact hu.2 (hεin ⟨hu.1, not_le.1 hlt⟩).1)
  have hu₁le : u₁ ≤ 1 := csInf_le hSbd hS1
  have hin : ∀ u ∈ Ioo 0 u₁, γ u ∈ range φ ∧ normSq (G u) < r ^ 2 := fun u hu => by
    by_contra hn
    exact (csInf_le hSbd ⟨hu.1, hn⟩).not_gt hu.2
  have hclosed : IsClosed (φ '' (flatPt '' (e '' Metric.closedBall 0 r))) :=
    ((((isCompact_closedBall (0 : ℂ) r).image e.continuous).image continuous_flatPt).image
      hφ.2.1.continuous).isClosed
  have hball : ∀ z : ℂ, z ∈ Metric.closedBall (0 : ℂ) r ↔ normSq z ≤ r ^ 2 := fun z => by
    rw [mem_closedBall_zero_iff, Complex.normSq_eq_norm_sq,
      pow_le_pow_iff_left₀ (norm_nonneg _) hr.le two_ne_zero]
  have hu₁mem : γ u₁ ∈ φ '' (flatPt '' (e '' Metric.closedBall 0 r)) := by
    refine (hclosed.preimage hγc).closure_subset_iff.2 (fun u hu => ?_)
      (show u₁ ∈ closure (Ioo 0 u₁) by rw [closure_Ioo hu₁pos.ne]; exact ⟨hu₁pos.le, le_rfl⟩)
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ ((hball _).2 (hin u hu).2.le)),
      (h.curve_eq hφ (hin u hu).1).1⟩
  have hu₁R : γ u₁ ∈ range φ := image_subset_range _ _ hu₁mem
  have hu₁n : normSq (G u₁) = r ^ 2 := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
    · obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, e'⟩ := hu₁mem
      have : G u₁ = z := by
        simp only [hGdef, hgdef, shadow]
        rw [show L.curve i (t₀ + σ * u₁) = φ (flatPt (e z)) from e'.symm,
          leftInverse_invFun hφ.1.injective]
        apply Complex.ext <;> simp [he, flatPt, graphPt]
      rw [this]; exact (hball z).1 hz
    · obtain ⟨δ, hδ, hδin⟩ := Metric.mem_nhds_iff.1 (inter_mem (hγR.mem_nhds hu₁R)
        ((Complex.continuous_normSq.continuousAt.comp (hGd u₁ hu₁R).continuousAt).preimage_mem_nhds
          (Iio_mem_nhds hlt)))
      have : u₁ + δ ≤ u₁ := le_csInf ⟨1, hS1⟩ fun u hu => by
        by_contra hlt'
        exact hu.2 (hδin (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [csInf_le hSbd hu], by linarith⟩))
      linarith
  -- the path stays in the piece
  have hinI : ∀ u ∈ Icc 0 u₁, γ u ∈ range φ ∧ normSq (G u) ≤ r ^ 2 := fun u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h0
    · exact ⟨hγ0, by rw [hG0, hn₀]⟩
    rcases eq_or_lt_of_le hu.2 with rfl | h1
    exacts [⟨hu₁R, hu₁n.le⟩, ⟨(hin u ⟨h0, h1⟩).1, (hin u ⟨h0, h1⟩).2.le⟩]
  have hGc : ContinuousOn G (Icc 0 u₁) := fun u hu =>
    (hGd u (hinI u hu).1).continuousAt.continuousWithinAt
  have heG : ContinuousOn (fun u => e (G u)) (Icc 0 u₁) := e.continuous.comp_continuousOn hGc
  choose V hVsub hVo hVmem using fun w (hw : w ∈ Q) => mem_nhds_iff.1 (hopen w hw)
  have hsubQ : ∀ u ∈ Icc 0 u₁, e (G u) ∈ Q := by
    intro u hu
    by_contra hn
    obtain ⟨_, ⟨v, hv, rfl⟩, hvV, hvQ⟩ := (isPreconnected_Icc.image _ heG)
      (⋃ w, ⋃ hw : w ∈ Q, V w hw) Qᶜ (isOpen_iUnion fun w => isOpen_iUnion fun hw => hVo w hw)
      hQ.isClosed.isOpen_compl
      (fun x _ => (em (x ∈ Q)).imp (fun hx => mem_iUnion₂.2 ⟨x, hx, hVmem x hx⟩) id)
      ⟨_, mem_image_of_mem _ (left_mem_Icc.2 hu₁pos.le),
        mem_iUnion₂.2 ⟨a, ha, by simpa [hG0, hg₀] using hVmem a ha⟩⟩
      ⟨_, mem_image_of_mem _ hu, hn⟩
    obtain ⟨w, hw, hvw⟩ := mem_iUnion₂.1 hvV
    exact hvQ (hVsub w hw hvw (h.curve_eq hφ (hinI v hv).1).2
      (by rw [← hns]; exact (hinI v hv).2))
  have hd₁ : 0 < σ * deriv (fun v => normSq (g v)) (t₀ + σ * u₁) := by
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (mul_ne_zero hσ0
      (hcross _ hu₁R (hsubQ u₁ (right_mem_Icc.2 hu₁pos.le)) hu₁n)).symm
    obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (hslope u₁ hu₁R (-1) (by linarith))
    have hmin : 0 < min δ u₁ := lt_min hδ hu₁pos
    have h1 := (hδs (show min δ u₁ / 2 ∈ Ioo 0 δ from ⟨by linarith,
      by linarith [min_le_left δ u₁]⟩)).1
    rw [hu₁n, neg_one_mul, ← sub_eq_add_neg] at h1
    linarith [(hin (u₁ - min δ u₁ / 2)
      ⟨by linarith [min_le_right δ u₁], by linarith⟩).2]
  have hu₁lt : u₁ < 1 := by
    refine lt_of_le_of_ne hu₁le fun e1 => ?_
    have hp : Periodic (deriv fun v => normSq (g v)) 1 := fun x => by
      rw [← deriv_comp_add_const]
      exact congrArg (deriv · x) (funext fun v => congrArg normSq (periodic_shadow i v))
    rw [e1, mul_one] at hd₁
    rcases hσ with rfl | rfl
    · rw [hp t₀] at hd₁; linarith
    · have := hp (t₀ + -1)
      rw [neg_add_cancel_right] at this
      rw [← this] at hd₁
      linarith
  have hexit : ∀ᶠ d in 𝓝[>] (0 : ℝ), r ^ 2 < normSq (G (u₁ + d)) := by
    filter_upwards [hslope u₁ hu₁R 1 (by linarith)] with d hd
    rw [hu₁n, one_mul] at hd; exact hd.1
  have hinj : InjOn G (Icc 0 u₁) := fun u hu v hv huv => by
    have eγ : γ u = γ v := by
      exact (h.curve_eq hφ (hinI u hu).1).1.symm.trans
        ((congrArg (fun z => φ (flatPt (e z))) huv).trans (h.curve_eq hφ (hinI v hv).1).1)
    obtain ⟨-, k, hk⟩ := L.isFramedLinkBand.injective i i _ _ eγ
    have hk1 : |(k : ℝ)| < 1 := by
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;>
        linarith [hu.1, hu.2, hv.1, hv.2]
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk1
      simpa [Int.abs_lt_one_iff] using this
    rcases hσ with rfl | rfl <;> simp at hk <;> linarith
  -- it is all of the piece
  have himg : (fun u => e (G u)) '' Icc 0 u₁ = Q := by
    refine Subset.antisymm (image_subset_iff.2 hsubQ) fun z hz => ?_
    by_contra hzC
    have hloc : ∀ u ∈ Icc 0 u₁, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ e (G u) ∈ O ∧
        O ∩ Q ⊆ (fun u => e (G u)) '' Icc 0 u₁ := by
      intro u hu
      have hev : ∀ᶠ v in 𝓝 u, γ v ∈ range φ → normSq (G v) ≤ r ^ 2 → v ∈ Icc 0 u₁ := by
        rcases eq_or_lt_of_le hu.1 with rfl | h0
        · rw [← nhdsLE_sup_nhdsGE, eventually_sup]
          constructor
          · filter_upwards [Ioc_mem_nhdsLE (neg_neg_of_pos hε)] with v hv _ hle
            rcases eq_or_lt_of_le hv.2 with rfl | hneg
            · exact ⟨le_rfl, hu₁pos.le⟩
            · have := (hεin (show -v ∈ Ioo 0 ε from ⟨by linarith, by linarith [hv.1]⟩)).2
              rw [neg_neg] at this; linarith
          · filter_upwards [Ico_mem_nhdsGE hu₁pos] with v hv _ _ using ⟨hv.1, hv.2.le⟩
        rcases eq_or_lt_of_le hu.2 with rfl | h1
        · rw [← nhdsLE_sup_nhdsGE, eventually_sup]
          constructor
          · filter_upwards [Ioc_mem_nhdsLE h0] with v hv _ _ using ⟨hv.1.le, hv.2⟩
          · obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hexit
            filter_upwards [Ico_mem_nhdsGE (lt_add_of_pos_right u₁ hδ)] with v hv _ hle
            rcases eq_or_lt_of_le hv.1 with rfl | hgt
            · exact ⟨hu₁pos.le, le_rfl⟩
            · have : r ^ 2 < normSq (G (u₁ + (v - u₁))) :=
                hδs ⟨by linarith, by linarith [hv.2]⟩
              rw [add_sub_cancel] at this; linarith
        exact Filter.Eventually.mono (Ioo_mem_nhds h0 h1) fun v hv _ _ => ⟨hv.1.le, hv.2.le⟩
      obtain ⟨δ, hδ, hball'⟩ := Metric.eventually_nhds_iff.1 hev
      obtain ⟨R, hR, hRu, hRnear⟩ := L.exists_isClosed_remote i (t₀ + σ * u) hδ
      refine ⟨(fun w => φ (flatPt w)) ⁻¹' Rᶜ,
        hR.isOpen_compl.preimage (hφ.2.1.continuous.comp continuous_flatPt), ?_, ?_⟩
      · show φ (flatPt (e (G u))) ∉ R
        rw [(h.curve_eq hφ (hinI u hu).1).1]; exact hRu
      rintro x ⟨hxR, hxQ⟩
      obtain ⟨l, t, et⟩ := h.exists_curve_eq (hQP hxQ)
      obtain ⟨rfl, k, hk⟩ := hRnear l t (by rw [et]; exact hxR)
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hw : γ (σ * (t + k - t₀)) = φ (flatPt x) := by
        simp only [hγdef, ← mul_assoc, hσ2, one_mul, add_sub_cancel]
        rw [← et]; simpa using (L.periodic_curve l).int_mul k t
      have hx : e (G (σ * (t + k - t₀))) = x := by
        simp only [hGdef, hgdef, shadow]
        rw [show L.curve l (t₀ + σ * (σ * (t + k - t₀))) = φ (flatPt x) from hw,
          leftInverse_invFun hφ.1.injective]
        simp [he, flatPt, graphPt]
      refine ⟨σ * (t + k - t₀), hball' ?_ ⟨_, hw.symm⟩ ?_, hx⟩
      · rw [Real.dist_eq, show σ * (t + k - t₀) - u = σ * (t + k - (t₀ + σ * u)) by
          linear_combination u * hσ2, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
        exact hk
      · rw [hns, hx]; exact hdisc x hxQ
    choose O hOo hOmem hOsub using hloc
    have hCcl : IsClosed ((fun u => e (G u)) '' Icc 0 u₁) :=
      (isCompact_Icc.image_of_continuousOn heG).isClosed
    obtain ⟨x, hxQ, hxO, hxC⟩ := hQc (⋃ u, ⋃ hu : u ∈ Icc 0 u₁, O u hu) _
      (isOpen_iUnion fun u => isOpen_iUnion fun hu => hOo u hu) hCcl.isOpen_compl
      (fun x _ => (em (x ∈ (fun u => e (G u)) '' Icc 0 u₁)).imp
        (fun ⟨u, hu, ex⟩ => ex ▸ mem_iUnion₂.2 ⟨u, hu, hOmem u hu⟩) id)
      ⟨a, ha, mem_iUnion₂.2 ⟨0, left_mem_Icc.2 hu₁pos.le,
        by simpa [hG0, hg₀] using hOmem 0 (left_mem_Icc.2 hu₁pos.le)⟩⟩ ⟨z, hz, hzC⟩
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 hxO
    exact hxC (hOsub u hu ⟨hxu, hxQ⟩)
  -- the arc, scaled to the unit disc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hIcc : ∀ s ∈ Icc (0 : ℝ) 1, u₁ * s ∈ Icc 0 u₁ := fun s hs =>
    ⟨mul_nonneg hu₁pos.le hs.1, mul_le_of_le_one_right hu₁pos.le hs.2⟩
  have hGs : ∀ s : ℝ, γ (u₁ * s) ∈ range φ →
      HasDerivAt (fun x => G (u₁ * x) / (r : ℂ)) ((u₁ • deriv G (u₁ * s)) / (r : ℂ)) s :=
    fun s hs => by
      have h1 := ((hGd _ hs).differentiableAt (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => u₁ * x) u₁ s := by
        simpa using (hasDerivAt_id s).const_mul u₁
      exact (h1.scomp s h2).div_const _
  have hGne : ∀ v, γ v ∈ range φ → deriv G v ≠ 0 := fun v hv => by
    have h1 := ((contDiffAt_shadow hφ (i := i) (t := t₀ + σ * v) hv).differentiableAt
      (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => t₀ + σ * x) σ v := by
      simpa using ((hasDerivAt_id v).const_mul σ).const_add t₀
    have h3 : HasDerivAt G (σ • deriv (shadow φ L i) (t₀ + σ * v)) v :=
      HasDerivAt.scomp (g₁ := shadow φ L i) v h1 h2
    rw [h3.deriv]
    exact smul_ne_zero hσ0 (deriv_shadow_ne h hφ hv)
  have hn1 : ∀ z : ℂ, normSq z = r ^ 2 → ‖z / (r : ℂ)‖ = 1 := fun z hz => by
    rw [Complex.normSq_eq_norm_sq, pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero] at hz
    rw [norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hr.le, div_self hr.ne']
  refine ⟨fun s => G (u₁ * s) / r, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun s hs => (hGs s (hinI _ (hIcc s hs)).1).continuousAt.continuousWithinAt
  · intro s hs s' hs' hss
    exact mul_left_cancel₀ hu₁pos.ne' (hinj (hIcc s hs) (hIcc s' hs') (by
      simpa [div_left_inj' hrC] using hss))
  · simpa [hG0] using hn1 _ hn₀
  · simpa using hn1 _ hu₁n
  · intro s hs
    have h1 := (hin (u₁ * s) ⟨mul_pos hu₁pos hs.1, mul_lt_of_lt_one_right hu₁pos hs.2⟩).2
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    rw [Complex.normSq_eq_norm_sq] at h1
    exact lt_of_pow_lt_pow_left₀ 2 hr.le h1
  · refine ⟨{s | γ (u₁ * s) ∈ range φ}, hγR.preimage (by fun_prop),
      fun s hs => (hinI _ (hIcc s hs)).1, fun s hs => ?_⟩
    exact (((hGd _ hs).comp s (contDiffAt_const.mul contDiffAt_id)).div_const _).contDiffWithinAt
  · intro s hs
    have := (hinI _ (hIcc s hs)).1
    rw [(hGs s this).deriv]
    exact div_ne_zero (smul_ne_zero hu₁pos.ne' (hGne _ this)) hrC
  · intro s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
    obtain ⟨hR, -⟩ := hinI _ (hIcc s hs')
    have h1 : HasDerivAt (fun x => normSq (G (u₁ * x)) / r ^ 2)
        (σ * deriv (fun v => normSq (g v)) (t₀ + σ * (u₁ * s)) * u₁ / r ^ 2) s := by
      simpa [comp_def] using ((hG' _ hR).comp s ((hasDerivAt_id s).const_mul u₁)).div_const (r ^ 2)
    have h2 : (fun x => normSq (G (u₁ * x) / (r : ℂ))) = fun x => normSq (G (u₁ * x)) / r ^ 2 := by
      funext x
      simp [Complex.normSq_ofReal, sq]
    rw [h2, h1.deriv]
    refine div_ne_zero (mul_ne_zero ?_ hu₁pos.ne') (by positivity)
    rcases hs with rfl | rfl
    · simpa using hσd.ne
    · simpa using hd₁.ne'
  · have : g t₀ = e.symm a := by rw [← hg₀, e.symm_apply_apply]
    simp [hG0, mul_div_cancel₀ _ hrC, this]
  · rw [image_image, image_image]
    simp only [mul_div_cancel₀ _ hrC]
    rw [← himg]
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨_, hIcc s hs, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u / u₁, ⟨div_nonneg hu.1 hu₁pos.le, (div_le_one hu₁pos).2 hu.2⟩, ?_⟩
      simp only [mul_div_cancel₀ _ hu₁pos.ne']

end IsPlanarOver

end Canon.Skein.BoxAlgebra

end
