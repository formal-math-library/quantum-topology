import Canon.Geometry.Manifold.MorseTheory.Fiberwise
import Canon.Geometry.Manifold.MorseTheory.Fiberwise.Sanity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition


open Set Filter Bundle Manifold FiberwiseMorseSanity
open scoped Manifold ContDiff Topology

noncomputable section

namespace HT.Witnesses.Geometry.Manifold.MorseTheory.Fiberwise

def cut (w : ℝ) : ℝ := Real.smoothTransition (2 - 2 * w ^ 2)

def gStd (w : ℝ) : ℝ := w + cut w * (w ^ 3 / 3 - w ^ 2 / 4 - w)

def gDeriv (w : ℝ) : ℝ :=
  1 + deriv Real.smoothTransition (2 - 2 * w ^ 2) * -(2 * (2 * w)) * (w ^ 3 / 3 - w ^ 2 / 4 - w) +
    cut w * (w ^ 2 - w / 2 - 1)

def fStd : T → ℝ := fun x ↦ gStd x.2

def ξStd : T → ℝ := fun x ↦ gDeriv x.2

lemma contDiff_st : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff

lemma hasDerivAt_st (x : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
  ((contDiff_st.differentiable (by simp)) x).hasDerivAt

lemma deriv_st_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

lemma deriv_st_of_nonpos {x : ℝ} (hx : x ≤ 0) : deriv Real.smoothTransition x = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y ↦ by
    rw [Real.smoothTransition.zero_of_nonpos hx]
    exact Real.smoothTransition.nonneg y)

lemma deriv_st_of_one_le {x : ℝ} (hx : 1 ≤ x) : deriv Real.smoothTransition x = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y ↦ by
    rw [Real.smoothTransition.one_of_one_le hx]
    exact Real.smoothTransition.le_one y)

lemma cut_nonneg (w : ℝ) : 0 ≤ cut w := Real.smoothTransition.nonneg _

lemma cut_le_one (w : ℝ) : cut w ≤ 1 := Real.smoothTransition.le_one _

lemma hasDerivAt_cut (w : ℝ) :
    HasDerivAt cut (deriv Real.smoothTransition (2 - 2 * w ^ 2) * -(2 * (2 * w))) w :=
  (hasDerivAt_st _).comp w (((hasDerivAt_sq w).const_mul 2).const_sub 2)

lemma hasDerivAt_poly (w : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w ^ 3 / 3 - w ^ 2 / 4 - w) (w ^ 2 - w / 2 - 1) w :=
  ((((hasDerivAt_cube w).div_const 3).sub ((hasDerivAt_sq w).div_const 4)).sub
    (hasDerivAt_id' w)).congr_deriv (by ring)

lemma hasDerivAt_gStd (w : ℝ) : HasDerivAt gStd (gDeriv w) w :=
  ((hasDerivAt_id' w).add ((hasDerivAt_cut w).mul (hasDerivAt_poly w))).congr_deriv
    (by simp only [gDeriv]; ring)

lemma contDiff_gStd : ContDiff ℝ ∞ gStd :=
  contDiff_id.add ((contDiff_st.comp (contDiff_const.sub (contDiff_const.mul
    (contDiff_id.pow 2)))).mul ((((contDiff_id.pow 3).div_const 3).sub
      ((contDiff_id.pow 2).div_const 4)).sub contDiff_id))

lemma contDiff_gDeriv : ContDiff ℝ ∞ gDeriv := by
  have h : deriv gStd = gDeriv := funext fun w ↦ (hasDerivAt_gStd w).deriv
  rw [← h]
  exact (contDiff_infty_iff_deriv.1 contDiff_gStd).2

lemma hasDerivAt_gDeriv (w : ℝ) : HasDerivAt gDeriv (deriv gDeriv w) w :=
  ((contDiff_gDeriv.differentiable (by simp)) w).hasDerivAt

lemma gDeriv_plateau {w : ℝ} (hw : w ^ 2 ≤ 1 / 2) : gDeriv w = w ^ 2 - w / 2 := by
  have h1 : 1 ≤ 2 - 2 * w ^ 2 := by linarith
  simp only [gDeriv, cut, deriv_st_of_one_le h1, Real.smoothTransition.one_of_one_le h1]
  ring

lemma gDeriv_outside {w : ℝ} (hw : 1 ≤ w ^ 2) : gDeriv w = 1 := by
  have h1 : 2 - 2 * w ^ 2 ≤ 0 := by linarith
  simp only [gDeriv, cut, deriv_st_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h1]
  ring

lemma gStd_outside {w : ℝ} (hw : 1 ≤ w ^ 2) : gStd w = w := by
  have h1 : 2 - 2 * w ^ 2 ≤ 0 := by linarith
  simp only [gStd, cut, Real.smoothTransition.zero_of_nonpos h1]
  ring

lemma cutTerm_nonneg (w : ℝ) :
    0 ≤ deriv Real.smoothTransition (2 - 2 * w ^ 2) * -(2 * (2 * w)) *
      (w ^ 3 / 3 - w ^ 2 / 4 - w) := by
  rcases le_or_gt 1 (w ^ 2) with h | h
  · rw [deriv_st_of_nonpos (by linarith)]
    simp
  · have hw : w ^ 2 / 3 - w / 4 - 1 < 0 := by nlinarith [sq_nonneg (w - 1), sq_nonneg (w + 1)]
    have : 0 ≤ -(2 * (2 * w)) * (w ^ 3 / 3 - w ^ 2 / 4 - w) := by
      have e : -(2 * (2 * w)) * (w ^ 3 / 3 - w ^ 2 / 4 - w) =
        4 * w ^ 2 * -(w ^ 2 / 3 - w / 4 - 1) := by ring
      rw [e]
      exact mul_nonneg (by positivity) (by linarith)
    rw [mul_assoc]
    exact mul_nonneg (deriv_st_nonneg _) this

lemma gDeriv_pos {w : ℝ} (hw : 0 < w ^ 2 - w / 2) : 0 < gDeriv w := by
  have h := cutTerm_nonneg w
  have h0 := cut_nonneg w
  have h1 := cut_le_one w
  have e : gDeriv w = (1 - cut w) + cut w * (w ^ 2 - w / 2) +
      deriv Real.smoothTransition (2 - 2 * w ^ 2) * -(2 * (2 * w)) *
        (w ^ 3 / 3 - w ^ 2 / 4 - w) := by
    simp only [gDeriv]; ring
  rw [e]
  rcases le_or_gt 1 (w ^ 2 - w / 2) with hq | hq
  · nlinarith
  · nlinarith [mul_nonneg h0 (sub_nonneg.2 hq.le)]

lemma gDeriv_pos_of_neg {w : ℝ} (hw : w < 0) : 0 < gDeriv w := gDeriv_pos (by nlinarith)

lemma gDeriv_pos_of_gt {w : ℝ} (hw : 1 / 2 < w) : 0 < gDeriv w := gDeriv_pos (by nlinarith)

lemma gDeriv_neg {w : ℝ} (h0 : 0 < w) (h1 : w < 1 / 2) : gDeriv w < 0 := by
  rw [gDeriv_plateau (by nlinarith)]
  nlinarith

lemma gDeriv_zero : gDeriv 0 = 0 := by rw [gDeriv_plateau (by norm_num)]; norm_num

lemma gDeriv_half : gDeriv (1 / 2) = 0 := by rw [gDeriv_plateau (by norm_num)]; norm_num

lemma gDeriv_eq_zero_iff (w : ℝ) : gDeriv w = 0 ↔ w = 0 ∨ w = 1 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · linarith [gDeriv_pos_of_neg hw]
    · exact Or.inl rfl
    rcases lt_trichotomy w (1 / 2) with hw' | rfl | hw'
    · linarith [gDeriv_neg hw hw']
    · exact Or.inr rfl
    · linarith [gDeriv_pos_of_gt hw']
  · rintro (rfl | rfl)
    · exact gDeriv_zero
    · exact gDeriv_half

lemma deriv_gDeriv_plateau {y : ℝ} (hy : y ^ 2 < 1 / 2) : deriv gDeriv y = 2 * y - 1 / 2 := by
  have hev : gDeriv =ᶠ[𝓝 y] fun w ↦ w ^ 2 - w / 2 := by
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hy] with w hw
    exact gDeriv_plateau (le_of_lt hw)
  rw [hev.deriv_eq]
  exact ((hasDerivAt_sq y).sub ((hasDerivAt_id y).div_const 2)).deriv.trans (by simp)


abbrev L (c : ℝ) : Set T := {x : T | x.2 = c}

lemma fiberwiseCriticalSet_std : fiberwiseCriticalSet fStd = {x | x.2 = 0 ∨ x.2 = 1 / 2} := by
  ext x
  show fderiv ℝ gStd x.2 = 0 ↔ _
  rw [fderiv_eq_smul hasDerivAt_gStd]
  constructor
  · intro h
    have h' : gDeriv x.2 = 0 := by simpa using congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) h
    exact (gDeriv_eq_zero_iff _).1 h'
  · intro h
    simp [(gDeriv_eq_zero_iff _).2 h]

lemma snd_eq_of_mem_cc {x y : T} (hx : x ∈ fiberwiseCriticalSet fStd)
    (hy : y ∈ connectedComponentIn (fiberwiseCriticalSet fStd) x) : y.2 = x.2 := by
  set C := connectedComponentIn (fiberwiseCriticalSet fStd) x
  have himg : IsPreconnected ((fun z : T ↦ z.2) '' C) :=
    isPreconnected_connectedComponentIn.image _ continuous_snd'.continuousOn
  have hxm : x.2 ∈ (fun z : T ↦ z.2) '' C := ⟨x, mem_connectedComponentIn hx, rfl⟩
  have hym : y.2 ∈ (fun z : T ↦ z.2) '' C := ⟨y, hy, rfl⟩
  have key : ∀ z ∈ (fun z : T ↦ z.2) '' C, z = 0 ∨ z = 1 / 2 := by
    rintro _ ⟨z, hz, rfl⟩
    have := connectedComponentIn_subset _ _ hz
    rwa [fiberwiseCriticalSet_std] at this
  by_contra hne
  have h01 : (0 : ℝ) ∈ (fun z : T ↦ z.2) '' C ∧ (1 / 2 : ℝ) ∈ (fun z : T ↦ z.2) '' C := by
    rcases key _ hxm with h1 | h1 <;> rcases key _ hym with h2 | h2
    · exact absurd (h2.trans h1.symm) hne
    · exact ⟨by rw [← h1]; exact hxm, by rw [← h2]; exact hym⟩
    · exact ⟨by rw [← h2]; exact hym, by rw [← h1]; exact hxm⟩
    · exact absurd (h2.trans h1.symm) hne
  obtain ⟨z, hz, hz'⟩ := himg.Icc_subset h01.1 h01.2
    (show (1 / 4 : ℝ) ∈ Icc 0 (1 / 2) by constructor <;> norm_num)
  rcases key z.2 ⟨z, hz, rfl⟩ with h | h <;> linarith [show z.2 = 1 / 4 from hz']

lemma cc_std {x : T} (hx : x ∈ fiberwiseCriticalSet fStd) :
    connectedComponentIn (fiberwiseCriticalSet fStd) x = L x.2 := by
  refine subset_antisymm (fun y hy ↦ snd_eq_of_mem_cc hx hy) ?_
  refine (isPreconnected_level x.2).subset_connectedComponentIn rfl fun y hy ↦ ?_
  have hx' := hx
  rw [fiberwiseCriticalSet_std] at hx' ⊢
  show y.2 = 0 ∨ y.2 = 1 / 2
  rw [show y.2 = x.2 from hy]
  exact hx'

lemma locus_cases {p : Set T} (hp : IsCriticalLocus fStd p) : p = L 0 ∨ p = L (1 / 2) := by
  obtain ⟨x, hx, rfl⟩ := hp
  rw [cc_std hx]
  have hx' := hx
  rw [fiberwiseCriticalSet_std] at hx'
  rcases hx' with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h])

lemma isCriticalLocus_L (c : ℝ) (hc : c = 0 ∨ c = 1 / 2) : IsCriticalLocus fStd (L c) := by
  have hx : (⟨0, c⟩ : T) ∈ fiberwiseCriticalSet fStd := by
    rw [fiberwiseCriticalSet_std]; exact hc
  exact ⟨⟨0, c⟩, hx, (cc_std hx).symm⟩

lemma index_L0 {x : T} (hx : x ∈ L 0) :
    morseIndex 𝓘(ℝ) (fiberRep fStd x.proj) (trivializationCoord x) = 1 := by
  change morseIndex 𝓘(ℝ) gStd x.2 = 1
  rw [show x.2 = 0 from hx]
  exact morseIndex_real_neg hasDerivAt_gStd hasDerivAt_gDeriv
    (by rw [deriv_gDeriv_plateau (by norm_num)]; norm_num)

lemma index_Lhalf {x : T} (hx : x ∈ L (1 / 2)) :
    morseIndex 𝓘(ℝ) (fiberRep fStd x.proj) (trivializationCoord x) = 0 := by
  change morseIndex 𝓘(ℝ) gStd x.2 = 0
  rw [show x.2 = 1 / 2 from hx]
  exact morseIndex_real_pos hasDerivAt_gStd hasDerivAt_gDeriv
    (by rw [deriv_gDeriv_plateau (by norm_num)]; norm_num)


lemma traj_const {γ : ℝ → ℝ} (hγ : ∀ t, HasDerivAt γ (-gDeriv (γ t)) t) {c t₀ : ℝ}
    (hc : gDeriv c = 0) (h : γ t₀ = c) (t : ℝ) : γ t = c := by
  have hL : LocallyLipschitz fun w ↦ -gDeriv w :=
    (contDiff_gDeriv.neg.of_le (by simp)).locallyLipschitz
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  have hS : IsClopen {t | γ t = c} := by
    refine ⟨isClosed_eq hcont continuous_const, isOpen_iff_mem_nhds.2 fun t₁ ht₁ ↦ ?_⟩
    have ht₁' : γ t₁ = c := ht₁
    obtain ⟨K, U, hU, hK⟩ := hL c
    exact ODE_solution_unique_of_eventually (v := fun _ w ↦ -gDeriv w) (s := fun _ ↦ U)
      (K := K) (t₀ := t₁) (f := γ) (g := fun _ ↦ c) (Eventually.of_forall fun _ ↦ hK)
      ((Eventually.of_forall hγ).and (hcont.continuousAt.preimage_mem_nhds (ht₁' ▸ hU)))
      (Eventually.of_forall fun s ↦ ⟨by simpa [hc] using hasDerivAt_const s c,
        mem_of_mem_nhds hU⟩) ht₁'
  have ht : t ∈ {t | γ t = c} := by
    rw [hS.eq_univ ⟨t₀, h⟩]
    trivial
  exact ht

lemma never_cross {γ : ℝ → ℝ} (hc : Continuous γ) {a : ℝ} (hne : ∀ t, γ t ≠ a) (t s : ℝ) :
    (γ t < a → γ s < a) ∧ (a < γ t → a < γ s) := by
  constructor
  · intro ht
    by_contra hs
    obtain ⟨r, hr⟩ := intermediate_value_univ t s hc ⟨ht.le, not_lt.1 hs⟩
    exact hne r hr
  · intro ht
    by_contra hs
    obtain ⟨r, hr⟩ := intermediate_value_univ s t hc ⟨not_lt.1 hs, ht.le⟩
    exact hne r hr

lemma regime {γ : ℝ → ℝ} (hγ : ∀ t, HasDerivAt γ (-gDeriv (γ t)) t) :
    (∀ t, γ t = 0) ∨ (∀ t, γ t = 1 / 2) ∨ ((∀ t, γ t < 0) ∧ Antitone γ) ∨
      ((∀ t, 0 < γ t ∧ γ t < 1 / 2) ∧ Monotone γ) ∨ ((∀ t, 1 / 2 < γ t) ∧ Antitone γ) := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun t ↦ (hγ t).continuousAt
  by_cases h0 : ∃ t, γ t = 0
  · obtain ⟨t₀, ht₀⟩ := h0
    exact Or.inl (traj_const hγ gDeriv_zero ht₀)
  by_cases h1 : ∃ t, γ t = 1 / 2
  · obtain ⟨t₀, ht₀⟩ := h1
    exact Or.inr (Or.inl (traj_const hγ gDeriv_half ht₀))
  push Not at h0 h1
  have c0 := never_cross hcont h0
  have c1 := never_cross hcont h1
  right; right
  rcases lt_or_gt_of_ne (h0 0) with hn | hp
  · have hall : ∀ t, γ t < 0 := fun t ↦ (c0 0 t).1 hn
    exact Or.inl ⟨hall, antitone_of_hasDerivAt_nonpos hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [gDeriv_pos_of_neg (hall t)]⟩
  rcases lt_or_gt_of_ne (h1 0) with hn' | hp'
  · have hall : ∀ t, 0 < γ t ∧ γ t < 1 / 2 := fun t ↦ ⟨(c0 0 t).2 hp, (c1 0 t).1 hn'⟩
    exact Or.inr (Or.inl ⟨hall, monotone_of_hasDerivAt_nonneg hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [gDeriv_neg (hall t).1 (hall t).2]⟩)
  · have hall : ∀ t, 1 / 2 < γ t := fun t ↦ (c1 0 t).2 hp'
    exact Or.inr (Or.inr ⟨hall, antitone_of_hasDerivAt_nonpos hγ fun t ↦ by
      simp only [Pi.zero_apply]; linarith [gDeriv_pos_of_gt (hall t)]⟩)

lemma lim_snd {x : T} {γ : ℝ → ℝ} {l : Filter ℝ} {c : ℝ} {y : T} (hy : y ∈ L c)
    (hlim : Tendsto (fun t ↦ (fiberPoint x.proj (γ t) : T)) l (𝓝 y)) : Tendsto γ l (𝓝 c) := by
  have := (continuous_snd'.tendsto y).comp hlim
  rwa [show y.2 = c from hy] at this

lemma mem_A0 {x : T} (h : x ∈ ascendingManifold ξStd (L 0)) : x.2 = 0 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, -⟩
  · rw [← h0', h]
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · have := le_of_tendsto hl (eventually_ge_atTop 0 |>.mono fun t ht ↦ hm ht)
    linarith [h 0]
  · have := ge_of_tendsto hl (eventually_ge_atTop 0 |>.mono fun t ht ↦ hm ht)
    linarith [(h 0).1]
  · have := ge_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith

lemma mem_Dhalf {x : T} (h : x ∈ descendingManifold ξStd (L (1 / 2))) : x.2 = 1 / 2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0', h]
  · have := le_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith
  · have := le_of_tendsto hl (eventually_le_atBot 0 |>.mono fun t ht ↦ hm ht)
    linarith [(h 0).2]
  · have := ge_of_tendsto hl (eventually_le_atBot 0 |>.mono fun t ht ↦ hm ht)
    linarith [h 0]

lemma mem_D0 {x : T} (h : x ∈ descendingManifold ξStd (L 0)) : x.2 < 1 / 2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [← h0', h]; norm_num
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0']; linarith [h 0]
  · rw [← h0']; exact (h 0).2
  · have := ge_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith

lemma mem_Ahalf {x : T} (h : x ∈ ascendingManifold ξStd (L (1 / 2))) : 0 < x.2 := by
  obtain ⟨γ, hγ, h0, y, hy, hlim⟩ := h
  have hl := lim_snd hy hlim
  have h0' : γ 0 = x.2 := h0
  rcases regime hγ with h | h | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · have := tendsto_nhds_unique hl (tendsto_const_nhds.congr fun t ↦ (h t).symm)
    norm_num at this
  · rw [← h0', h]; norm_num
  · have := le_of_tendsto hl (Eventually.of_forall fun t ↦ (h t).le)
    linarith
  · rw [← h0']; exact (h 0).1
  · rw [← h0']; linarith [h 0]

lemma trajectory_sigmoid (b s : ℝ) :
    IsVerticalTrajectory ξStd b fun t ↦ Real.sigmoid (t / 2 + s) / 2 := by
  intro t
  have hσ0 := Real.sigmoid_pos (t / 2 + s)
  have hσ1 := Real.sigmoid_lt_one (t / 2 + s)
  refine ((((Real.hasDerivAt_sigmoid (t / 2 + s)).comp t
    (((hasDerivAt_id t).div_const 2).add_const s)).div_const 2)).congr_deriv ?_
  show Real.sigmoid (t / 2 + s) * (1 - Real.sigmoid (t / 2 + s)) * (1 / 2) / 2 =
    -gDeriv (Real.sigmoid (t / 2 + s) / 2)
  rw [gDeriv_plateau (by nlinarith)]
  ring

lemma mem_D0_of {b w : ℝ} (hw : w ∈ Ico (0 : ℝ) (1 / 2)) :
    (⟨b, w⟩ : T) ∈ descendingManifold ξStd (L 0) := by
  rcases hw.1.eq_or_lt with rfl | hpos
  · refine ⟨fun _ ↦ 0, fun t ↦ ?_, rfl, ⟨b, 0⟩, rfl, tendsto_const_nhds⟩
    show HasDerivAt (fun _ ↦ (0 : ℝ)) (-gDeriv 0) t
    simpa [gDeriv_zero] using hasDerivAt_const t (0 : ℝ)
  · obtain ⟨s, hs⟩ : 2 * w ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by linarith, by linarith [hw.2]⟩
    refine ⟨fun t ↦ Real.sigmoid (t / 2 + s) / 2, trajectory_sigmoid b s, ?_, ⟨b, 0⟩, rfl, ?_⟩
    · show Real.sigmoid (0 / 2 + s) / 2 = w
      rw [zero_div, zero_add, hs]
      ring
    · have : Tendsto (fun t : ℝ ↦ Real.sigmoid (t / 2 + s) / 2) atBot (𝓝 (0 / 2)) :=
        (Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ s
          (tendsto_id.atBot_div_const (by norm_num)))).div_const 2
      rw [zero_div] at this
      exact ((continuous_mk b).tendsto 0).comp this

lemma mem_Ahalf_of {b w : ℝ} (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) :
    (⟨b, w⟩ : T) ∈ ascendingManifold ξStd (L (1 / 2)) := by
  rcases hw.2.eq_or_lt with rfl | hlt
  · refine ⟨fun _ ↦ 1 / 2, fun t ↦ ?_, rfl, ⟨b, 1 / 2⟩, rfl, tendsto_const_nhds⟩
    show HasDerivAt (fun _ ↦ (1 / 2 : ℝ)) (-gDeriv (1 / 2)) t
    rw [gDeriv_half, neg_zero]
    exact hasDerivAt_const t (1 / 2 : ℝ)
  · obtain ⟨s, hs⟩ : 2 * w ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨by linarith [hw.1], by linarith⟩
    refine ⟨fun t ↦ Real.sigmoid (t / 2 + s) / 2, trajectory_sigmoid b s, ?_, ⟨b, 1 / 2⟩,
      rfl, ?_⟩
    · show Real.sigmoid (0 / 2 + s) / 2 = w
      rw [zero_div, zero_add, hs]
      ring
    · have : Tendsto (fun t : ℝ ↦ Real.sigmoid (t / 2 + s) / 2) atTop (𝓝 (1 / 2)) :=
        (Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ s
          (tendsto_id.atTop_div_const (by norm_num)))).div_const 2
      exact ((continuous_mk b).tendsto (1 / 2)).comp this


lemma span_top_of_strip {S : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S) :
    let φ := extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) (⟨b, w⟩ : T)
    Submodule.span ℝ (tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩)) = ⊤ := by
  intro φ
  have hx : φ ⟨b, w⟩ = (b, w) := extChartAt_triv _ _
  have hU : ∀ y : T, y ∈ φ.source := fun y ↦ by
    show y ∈ (extChartAt (𝓘(ℝ).prod 𝓘(ℝ, ℝ)) _).source
    rw [extChartAt_triv_source]
    exact mem_univ _
  have hφ : ∀ y : T, φ y = (y.proj, y.2) := extChartAt_triv _
  have hmem : ∀ z : ℝ × ℝ, z.2 ∈ segment ℝ w w' → z ∈ φ '' (S ∩ φ.source) := fun z hz ↦
    ⟨⟨z.1, z.2⟩, ⟨hS _ _ hz, hU _⟩, by rw [hφ]⟩
  have h1 : ((1 : ℝ), (0 : ℝ)) ∈ tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' (S ∩ φ.source))
      (x := (b, w)) (y := (b + 1, w)) ?_
    · simpa using this
    rintro z ⟨p, q, -, -, hpq, rfl⟩
    refine hmem _ ?_
    show p * w + q * w ∈ segment ℝ w w'
    rw [← add_mul, hpq, one_mul]
    exact left_mem_segment ℝ w w'
  have h2 : ((0 : ℝ), w' - w) ∈ tangentConeAt ℝ (φ '' (S ∩ φ.source)) (φ ⟨b, w⟩) := by
    rw [hx]
    have := mem_tangentConeAt_of_segment_subset (s := φ '' (S ∩ φ.source))
      (x := (b, w)) (y := (b, w')) ?_
    · simpa using this
    rintro z ⟨p, q, hp, hq, hpq, rfl⟩
    exact hmem _ ⟨p, q, hp, hq, hpq, rfl⟩
  rw [eq_top_iff]
  rintro ⟨a, c⟩ -
  have hd : w' - w ≠ 0 := sub_ne_zero.2 hne.symm
  have : ((a, c) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + (c / (w' - w)) • ((0 : ℝ), w' - w) := by
    ext
    · simp
    · simp [div_mul_cancel₀ c hd]
  rw [this]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span h1))
    (Submodule.smul_mem _ _ (Submodule.subset_span h2))

lemma transverse_left {S S' : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S) :
    IsTransverseAt 𝓘(ℝ) S S' ⟨b, w⟩ := by
  unfold IsTransverseAt
  intro φ
  rw [span_top_of_strip hne hS, top_sup_eq]

lemma transverse_right {S S' : Set T} {b w w' : ℝ} (hne : w ≠ w')
    (hS : ∀ b' u, u ∈ segment ℝ w w' → (⟨b', u⟩ : T) ∈ S') :
    IsTransverseAt 𝓘(ℝ) S S' ⟨b, w⟩ := by
  unfold IsTransverseAt
  intro φ
  rw [span_top_of_strip hne hS, sup_top_eq]

lemma eq_zero_of_mem_tangentConeAt_singleton {c v : ℝ}
    (hv : v ∈ tangentConeAt ℝ ({c} : Set ℝ) c) : v = 0 := by
  obtain ⟨α, l, hl, a, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hv
  have h : ∀ᶠ n in l, a n • d n = 0 := by
    filter_upwards [hds] with n hn
    have h' : d n = 0 := by simpa using hn
    simp [h']
  exact tendsto_nhds_unique hcd (tendsto_const_nhds.congr' (h.mono fun _ h ↦ h.symm))

lemma orientable_L0 : IsFiberwiseOrientableAlong (descendingManifold ξStd (L 0)) (L 0) := by
  unfold IsFiberwiseOrientableAlong
  intro V τ
  refine ⟨1, fun _ ↦ AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, fun x hx ↦ ?_⟩
  have hV : V x = ⊤ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)} x.2) = ⊤
    rw [show x.2 = 0 from hx]
    have h1 : (1 / 4 : ℝ) ∈ tangentConeAt ℝ
        {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)} 0 := by
      have := mem_tangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1 / 4)
        (s := {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L 0)})
        (by
          rw [segment_eq_Icc (by norm_num)]
          exact fun w hw ↦ mem_D0_of ⟨hw.1, by linarith [hw.2]⟩)
      simpa using this
    refine eq_top_iff.2 fun v _ ↦ ?_
    have := Submodule.smul_mem _ (4 * v) (Submodule.subset_span h1)
    convert this using 1
    simp only [smul_eq_mul]
    ring
  refine ⟨by rw [hV]; simp, ⟨fun _ ↦ 1, fun _ ↦ by rw [hV]; trivial, by simp⟩,
    AlternatingMap.ofSubsingleton ℝ ℝ ℝ 0 LinearMap.id, Eventually.of_forall fun y v _ ↦ ?_⟩
  show 0 < v 0 ↔ 0 < fderiv ℝ (fun w : ℝ ↦ w) y.2 (v 0)
  simp [fderiv_fun_id]

lemma orientable_Lhalf :
    IsFiberwiseOrientableAlong (descendingManifold ξStd (L (1 / 2))) (L (1 / 2)) := by
  unfold IsFiberwiseOrientableAlong
  intro V τ
  refine ⟨0, fun _ ↦ AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ), fun x hx ↦ ?_⟩
  have hV : V x = ⊥ := by
    show Submodule.span ℝ (tangentConeAt ℝ
      {w : ℝ | (⟨x.proj, w⟩ : T) ∈ descendingManifold ξStd (L (1 / 2))} x.2) = ⊥
    rw [show x.2 = 1 / 2 from hx, Submodule.span_eq_bot]
    intro v hv
    refine eq_zero_of_mem_tangentConeAt_singleton (c := 1 / 2) (tangentConeAt_mono ?_ hv)
    intro w hw
    exact mem_Dhalf hw
  refine ⟨by rw [hV]; simp, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩,
    AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (1 : ℝ), Eventually.of_forall fun y v _ ↦ ?_⟩
  simp

/-- The conclusion of an implication. We use it to name the single conditions of
`IsFiberwiseMorseSmale`. -/
abbrev ConclusionOf {A P : Prop} (_ : A → P) : Prop := P

/-- The conditions of `IsFiberwiseMorseSmale` on `fStd` and `ξStd`, except that `ξStd` be a
v-gradient of `fStd`. -/
structure IsMorseSmaleApartFromGradientStd : Prop where
  isFiberwiseMorse :
    ConclusionOf fun h : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd ↦ h.isFiberwiseMorse
  morseSmale : ConclusionOf fun h : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd ↦ h.morseSmale
  orientable : ConclusionOf fun h : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd ↦ h.orientable
  noIndexIntersection :
    ConclusionOf fun h : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd ↦ h.noIndexIntersection
  standard : ConclusionOf fun h : IsFiberwiseMorseSmale 𝓘(ℝ) fStd ξStd ↦ h.standard

/-- The function `fStd` and the field `ξStd` satisfy the standing assumptions other than that on the
gradient. That one fails: `ξStd` has slope `-1/2` and `1/2` at the critical points `0` and `1/2`,
which is not the slope of the linear field in Milnor's normal form. -/
theorem isFiberwiseMorseSmale_std : IsMorseSmaleApartFromGradientStd where
  isFiberwiseMorse := ⟨contDiff_gStd.contMDiff.comp contMDiff_snd_triv, fun _ ↦
    isMorseFunction_real contDiff_gStd hasDerivAt_gStd hasDerivAt_gDeriv fun y hy ↦ by
      rcases (gDeriv_eq_zero_iff y).1 hy with rfl | rfl <;>
        rw [deriv_gDeriv_plateau (by norm_num)] <;> norm_num⟩
  morseSmale := by
    rintro p q hp hq ⟨b, w⟩ ⟨hD, hA⟩
    rcases locus_cases hp with rfl | rfl <;> rcases locus_cases hq with rfl | rfl
    · have hw : w = 0 := mem_A0 hA
      subst hw
      refine transverse_left (w' := 1 / 4) (by norm_num) fun b' u hu ↦ mem_D0_of ?_
      rw [segment_eq_Icc (by norm_num)] at hu
      exact ⟨hu.1, by linarith [hu.2]⟩
    · have h1 : w < 1 / 2 := mem_D0 hD
      have h0 : 0 < w := mem_Ahalf hA
      refine transverse_left (w' := (w + 1 / 2) / 2) (by intro h; linarith) fun b' u hu ↦
        mem_D0_of ?_
      rw [segment_eq_Icc (by linarith)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · have h1 : w = 1 / 2 := mem_Dhalf hD
      have h0 : w = 0 := mem_A0 hA
      rw [h0] at h1
      norm_num at h1
    · have hw : w = 1 / 2 := mem_Dhalf hD
      subst hw
      refine transverse_right (w' := 1 / 4) (by norm_num) fun b' u hu ↦ mem_Ahalf_of ?_
      rw [segment_symm, segment_eq_Icc (by norm_num)] at hu
      exact ⟨by linarith [hu.1], hu.2⟩
  orientable := by
    intro p hp
    rcases locus_cases hp with rfl | rfl
    · exact orientable_L0
    · exact orientable_Lhalf
  noIndexIntersection := by
    rintro i l S hl ⟨p, q, hp, hq, hpi, hqi, rfl⟩
    rcases locus_cases hp with rfl | rfl <;> rcases locus_cases hq with rfl | rfl
    · have h1 := hpi ⟨0, 0⟩ rfl
      have h2 := hqi ⟨0, 0⟩ rfl
      rw [index_L0 rfl] at h1 h2
      omega
    · have h1 := hpi ⟨0, 0⟩ rfl
      have h2 := hqi ⟨0, 1 / 2⟩ rfl
      rw [index_L0 rfl] at h1
      rw [index_Lhalf rfl] at h2
      omega
    · refine eq_empty_of_forall_notMem fun x ⟨hD, hA⟩ ↦ ?_
      have h1 := mem_Dhalf hD
      rw [mem_A0 hA] at h1
      norm_num at h1
    · have h1 := hpi ⟨0, 1 / 2⟩ rfl
      have h2 := hqi ⟨0, 1 / 2⟩ rfl
      rw [index_Lhalf rfl] at h1 h2
      omega
  standard := ⟨ContinuousLinearMap.id ℝ ℝ, 1, fun b w hw ↦ by
    have hw' : 1 ≤ w ^ 2 := by
      have : 1 < |w| := hw
      nlinarith [sq_abs w, abs_nonneg w]
    exact ⟨gStd_outside hw', gDeriv_outside hw'⟩⟩

end HT.Witnesses.Geometry.Manifold.MorseTheory.Fiberwise
