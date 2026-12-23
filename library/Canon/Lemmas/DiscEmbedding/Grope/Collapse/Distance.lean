/-
Squeezing along the trajectories of a field, governed by a distance still to go.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.DiscEmbedding.Grope.Collapse.Squeeze
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Squeezing along trajectories

Let `P r z` be the trajectories of a smooth field `v` on a vector space and `d` a continuous
function, the distance still to go: from each point `z` of a compact set `S` the trajectory stays
in `S` for time `d z` while `d` decreases at unit rate. Slowing the field down near `d ≤ 0` gives
an isotopy which stops every point just short of it. If an increasing sequence of such functions
`d n` is given, `S` squeezes onto the set where all of them are nonpositive.

## Main results

* `DiscEmbedding.squeezesOnto_of_distance`: the squeeze.
-/

open Set Function Filter LipschitzFlow
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : ℝ → E → E} {v : E → E} {S : Set E} {d : E → ℝ}

/-- A slowed down flow which moves every point of `S` along its trajectory until it has less than
`η` to go, and stops short of `η / 2`. -/
theorem exists_isotopy_of_distance (hv : ContDiff ℝ ∞ v) (hP0 : ∀ z, P 0 z = z)
    (hPs : ∀ z, ContDiff ℝ ∞ fun r => P r z)
    (hP : ∀ r z, HasDerivAt (fun s => P s z) (v (P r z)) r) (hS : IsCompact S) (hd : Continuous d)
    (hstay : ∀ z ∈ S, ∀ r ∈ Icc (0 : ℝ) (d z), P r z ∈ S ∧ d (P r z) = d z - r)
    {η : ℝ} (hη : 0 < η) {O : Set E} (hO : IsOpen O) (hSO : {z ∈ S | η ≤ d z} ⊆ O) :
    ∃ (C : Set E) (Θ : ℝ → E → E), IsCompact C ∧ C ⊆ O ∧ (∀ z ∈ C, η / 2 ≤ d z) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      ∀ z ∈ S, Θ 1 z ∈ S ∧ d (Θ 1 z) < η := by
  set K := {z ∈ S | η ≤ d z}
  have hK : IsCompact K := hS.inter_right (isClosed_le continuous_const hd)
  obtain ⟨O₁, hO₁, hKO₁, hO₁O, hO₁c⟩ := exists_open_between_and_isCompact_closure hK
    (hO.inter (isOpen_lt (continuous_const (y := η / 2)) hd)) fun z hz =>
      ⟨hSO hz, show η / 2 < d z by linarith [hz.2]⟩
  obtain ⟨χ₀, hχ₀, hχ1, hχ0⟩ := RibbonGraphB.exists_contDiff_cutoff hK hO₁.isClosed_compl
    (disjoint_compl_right_iff_subset.2 hKO₁)
  set χ : E → ℝ := fun x => χ₀ x * χ₀ x with hχdef
  have hχ : ContDiff ℝ ∞ χ := hχ₀.mul hχ₀
  have hχnn : ∀ x, 0 ≤ χ x := fun x => mul_self_nonneg _
  obtain ⟨B, hB⟩ := hS.bddAbove_image hd.continuousOn
  set T := max B 0 + 1 with hT
  have hTS : ∀ z ∈ S, d z < T := fun z hz => by
    linarith [hB (mem_image_of_mem d hz), le_max_left B 0]
  have hT0 : 0 < T := by positivity
  have hχ0' : ∀ x ∉ O₁, χ x = 0 := fun x hx => by simp [hχdef, (hχ0 x hx).self_of_nhds]
  obtain ⟨φ, hφ, hφ1, hφ0⟩ := RibbonGraphB.exists_contDiff_cutoff (isCompact_Icc (a := (0 : ℝ))
    (b := T)) (isClosed_compl_iff.2 (isOpen_Ioo (a := (-1 : ℝ)) (b := T + 1)))
    (disjoint_compl_right_iff_subset.2 fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  set w : E → E := fun x => (T * χ x) • v x with hw
  have hws : ContDiff ℝ ∞ w := (contDiff_const.mul hχ).smul hv
  have hwO : ∀ x ∉ O₁, w x = 0 := fun x hx => by simp [hw, hχ0' x hx]
  have hwc : HasCompactSupport w :=
    HasCompactSupport.intro hO₁c fun x hx => hwO x fun h => hx (subset_closure h)
  obtain ⟨Θ, hΘ, h0, hΘd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hws hwc
  obtain ⟨L, B', hL, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hws.of_le (by simp)) hwc
  refine ⟨closure O₁, Θ, hO₁c, fun z hz => (hO₁O hz).1, fun z hz => (hO₁O hz).2.le, hΘ, h0,
    hadd, fun t x hx => hfix t x (hwO x fun h => hx (subset_closure h)), fun z hz => ?_⟩
  have hkill : ∀ x, d x ≤ η / 2 → χ x = 0 := fun x hx =>
    hχ0' x fun h => absurd (hO₁O (subset_closure h)).2 (not_lt.2 hx)
  by_cases hdz : d z ≤ η / 2
  · rw [hfix 1 z (by simp [hw, hkill z hdz])]
    exact ⟨hz, by linarith⟩
  push Not at hdz
  set r₀ := d z - η / 2 with hr₀
  have hr₀0 : 0 < r₀ := by linarith
  have hr₀T : r₀ < T := by linarith [hTS z hz]
  -- the time spent along the trajectory solves a scalar equation
  set a : ℝ → ℝ := fun r => φ r * φ r * (T * χ (P r z)) with ha
  have has : ContDiff ℝ ∞ a := (hφ.mul hφ).mul (contDiff_const.mul (hχ.comp (hPs z)))
  have hac : HasCompactSupport a := HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ))
    (b := T + 1)) fun r hr => by
      simp [ha, (hφ0 r fun h : r ∈ Ioo (-1 : ℝ) (T + 1) => hr (Ioo_subset_Icc_self h)).self_of_nhds]
  obtain ⟨τ, hτ, hτ0, hτd, hτadd, hτfix⟩ := SmoothFlow.exists_contDiff_flow has hac
  have har₀ : a r₀ = 0 := by
    have : d (P r₀ z) = η / 2 := by
      rw [(hstay z hz r₀ ⟨hr₀0.le, by linarith⟩).2, hr₀]; ring
    simp [ha, hkill _ this.le]
  have hτc : Continuous fun t => τ t 0 :=
    hτ.continuous.comp (continuous_id.prodMk continuous_const)
  have hφI : ∀ {r : ℝ}, r ∈ Icc 0 T → φ r = 1 := fun hr => (hφ1 _ hr).self_of_nhds
  have hle : ∀ t, τ t 0 < r₀ := fun t => by
    by_contra! hge
    obtain ⟨t₁, -, ht₁⟩ : r₀ ∈ (fun s => τ s 0) '' uIcc 0 t :=
      intermediate_value_uIcc hτc.continuousOn (by
        simp only [hτ0]; exact mem_uIcc_of_le hr₀0.le hge)
    have : τ (-t₁) (τ t₁ 0) = 0 := by rw [← hτadd, neg_add_cancel, hτ0]
    rw [show τ t₁ 0 = r₀ from ht₁, hτfix _ r₀ har₀] at this
    exact hr₀0.ne' this
  have hmono : Monotone fun t => τ t 0 := monotone_of_deriv_nonneg
    (fun t => (hτd t 0).differentiableAt) fun t => by
      rw [(hτd t 0).deriv]
      exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hT0.le (hχnn _))
  have hmem : ∀ t, 0 ≤ t → τ t 0 ∈ Icc 0 (d z) ∧ τ t 0 ∈ Icc 0 T := fun t ht => by
    have h1 := hmono ht
    simp only [hτ0] at h1
    have h2 := hle t
    exact ⟨⟨h1, by linarith⟩, ⟨h1, by linarith⟩⟩
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, Θ t z = P (τ t 0) z := by
    have hsol : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun t => P (τ t 0) z) (w (P (τ t 0) z)) t := fun t ht => by
      have h := (hP (τ t 0) z).scomp t (hτd t 0)
      simpa [ha, hw, hφI (hmem t ht.1).2, Function.comp_def] using h
    exact ODE_solution_unique (v := fun _ => w) (fun _ => hL)
      (f := fun t => Θ t z) (g := fun t => P (τ t 0) z)
      (fun t _ => (hΘd t z).continuousAt.continuousWithinAt)
      (fun t _ => (hΘd t z).hasDerivWithinAt)
      (fun t ht => (hsol t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hsol t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by simp [h0, hτ0, hP0])
  obtain ⟨hS1, hd1⟩ := hstay z hz _ (hmem 1 zero_le_one).1
  rw [hrun 1 (right_mem_Icc.2 zero_le_one)]
  refine ⟨hS1, ?_⟩
  by_contra! hfar
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, a (τ t 0) = T := fun t ht => by
    obtain ⟨hmS, hmd⟩ := hstay z hz _ (hmem t ht.1).1
    have hKt : P (τ t 0) z ∈ K := ⟨hmS, by
      rw [hd1] at hfar
      have : τ t 0 ≤ τ 1 0 := hmono ht.2
      rw [hmd]
      linarith⟩
    simp [ha, hφI (hmem t ht.1).2, hχdef, (hχ1 _ hKt).self_of_nhds]
  have hlin : τ 1 0 - T * 1 = τ 0 0 - T * 0 := constant_of_has_deriv_right_zero
    (f := fun t => τ t 0 - T * t) (hτc.sub (continuous_const.mul continuous_id)).continuousOn
    (fun t ht => by
      have h := (hτd t 0).sub ((hasDerivAt_id t).const_mul T)
      rw [hone t (Ico_subset_Icc_self ht), mul_one, sub_self] at h
      exact h.hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  rw [hτ0] at hlin
  linarith [hle 1]

/-- A set squeezes onto the part where all functions of an increasing sequence of distances to go
are nonpositive. -/
theorem squeezesOnto_of_distance (hv : ContDiff ℝ ∞ v) (hP0 : ∀ z, P 0 z = z)
    (hPs : ∀ z, ContDiff ℝ ∞ fun r => P r z)
    (hP : ∀ r z, HasDerivAt (fun s => P s z) (v (P r z)) r) (hS : IsCompact S)
    {dn : ℕ → E → ℝ} (hd : ∀ n, Continuous (dn n)) (hmono : ∀ m n, m ≤ n → ∀ z, dn m z ≤ dn n z)
    (hstay : ∀ n, ∀ z ∈ S, ∀ r ∈ Icc (0 : ℝ) (dn n z), P r z ∈ S ∧ dn n (P r z) = dn n z - r) :
    SqueezesOnto 𝓘(ℝ, E) S {z ∈ S | ∀ n, dn n z ≤ 0} := by
  set L := {z ∈ S | ∀ n, dn n z ≤ 0} with hL
  intro U hU hLU V hV hSV
  -- some distance to go is already uniformly positive off `U`
  obtain ⟨n, hn⟩ : ∃ n, ∀ z ∈ S \ U, 0 < dn n z := by
    have hcov : S \ U ⊆ ⋃ n, {z | 0 < dn n z} := fun z hz => by
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at h
      exact hz.2 (hLU ⟨hz.1, h⟩)
    obtain ⟨t, ht⟩ := (hS.diff hU).elim_finite_subcover _
      (fun n => isOpen_lt continuous_const (hd n)) hcov
    refine ⟨t.sup id, fun z hz => ?_⟩
    obtain ⟨m, hm, hmz⟩ := mem_iUnion₂.1 (ht hz)
    exact lt_of_lt_of_le hmz (hmono m _ (Finset.le_sup (f := id) hm) z)
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ z ∈ S, dn n z < η → z ∈ U := by
    rcases (S \ U).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz _ => by_contra fun h => he.subset ⟨hz, h⟩⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := (hS.diff hU).exists_isMinOn hne (hd n).continuousOn
      exact ⟨dn n z₀, hn z₀ hz₀, fun z hz hlt => by_contra fun h =>
        absurd (isMinOn_iff.1 hmin z ⟨hz, h⟩) (not_le.2 hlt)⟩
  have hLc : IsClosed L := by
    rw [hL, ofPred_and]
    exact hS.isClosed.inter (by
      simpa only [ofPred_forall] using isClosed_iInter fun n => isClosed_le (hd n) continuous_const)
  obtain ⟨C, Θ, hC, hCO, hCd, hΘ, h0, hadd, hfix, hmove⟩ := exists_isotopy_of_distance hv hP0 hPs
    hP hS (hd n) (hstay n) hη (hV.sdiff hLc) fun z hz =>
      ⟨hSV ⟨hz.1, fun h => by linarith [h.2 n, hz.2]⟩, fun h => by linarith [h.2 n, hz.2]⟩
  let ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
      contMDiff_toFun := (hΘ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hΘ.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  refine ⟨ψ, ?_, h0, ⟨C, hC, hCO, hfix⟩, fun z hz => hηU _ (hmove z hz).1 (hmove z hz).2⟩
  have h := hΘ.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h

end DiscEmbedding
