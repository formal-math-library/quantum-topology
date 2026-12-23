/-
The two sides of a smooth curve, and checkerboard shadings.
-/
import Canon.Lemmas.AnnularIsotopy.LocalEquation
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# The two sides of a curve and checkerboard shadings

Near each of its points a smooth curve has two connected sides.  So a function that is locally
constant off the curve, and that takes both truth values near every point of the curve, is
determined by one of its values.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_sides`: the two sides of a curve near a point.
* `ComparisonTheorems.AnnularIsotopy.eq_or_ne_of_shadings`: two shadings of a connected region agree
  everywhere or nowhere.
* `ComparisonTheorems.AnnularIsotopy.exists_isPreconnected_annulus`: the inner part of an annulus between
  two rectangles is connected.
-/

open Set Filter Metric Topology PlanarAlgebra
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- Near a regular point of a smooth function the points where the function is positive, and those
where it is negative, form connected sets. -/
theorem exists_sides {g : ℂ → ℝ} {p : ℂ} (hg : ContDiff ℝ ∞ g) (hd : fderiv ℝ g p ≠ 0) {U : Set ℂ}
    (hU : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ IsPreconnected {q ∈ V | 0 < g q} ∧
      IsPreconnected {q ∈ V | g q < 0} := by
  have hf : HasStrictFDerivAt g (fderiv ℝ g p) p :=
    hg.contDiffAt.hasStrictFDerivAt (by simp)
  have hf' : (fderiv ℝ g p).range = ⊤ := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g p v ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (ContinuousLinearMap.ext h)
    refine LinearMap.range_eq_top.2 fun y => ⟨(y / fderiv ℝ g p v) • v, ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let φ := hf.implicitToOpenPartialHomeomorph g (fderiv ℝ g p) hf'
  have hp : p ∈ φ.source := hf.mem_implicitToOpenPartialHomeomorph_source hf'
  have hfst : ∀ x, (φ x).1 = g x := hf.implicitToOpenPartialHomeomorph_fst hf'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ.open_target.mem_nhds (φ.map_source hp)) ((φ.tendsto_symm hp) hU))
  have key : ∀ P : ℝ → Prop, Convex ℝ {y | P y} →
      IsPreconnected {q ∈ φ.source ∩ φ ⁻¹' ball (φ p) ε | P (g q)} := fun P hP => by
    have h1 : {q ∈ φ.source ∩ φ ⁻¹' ball (φ p) ε | P (g q)} =
        φ.symm '' (ball (φ p) ε ∩ Prod.fst ⁻¹' {y | P y}) := by
      ext q
      constructor
      · rintro ⟨⟨hq, hq'⟩, hP'⟩
        exact ⟨φ q, ⟨hq', by rwa [mem_preimage, mem_ofPred_eq, hfst]⟩, φ.left_inv hq⟩
      · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
        have h2 := φ.right_inv (hball hx).1
        refine ⟨⟨φ.map_target (hball hx).1, by rwa [mem_preimage, h2]⟩, ?_⟩
        rw [← hfst, h2]
        exact hx'
    rw [h1]
    refine (((convex_ball _ _).inter
      (hP.linear_preimage (LinearMap.fst ℝ ℝ _))).isPreconnected).image _ ?_
    exact φ.continuousOn_symm.mono fun x hx => (hball hx.1).1
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ε, ?_, φ.isOpen_inter_preimage isOpen_ball,
    ⟨hp, mem_ball_self hε⟩, key _ (convex_Ioi 0), key _ (convex_Iio 0)⟩
  rintro q ⟨hq, hq'⟩
  have := (hball hq').2
  rwa [mem_preimage, φ.left_inv hq] at this

/-- On the two sides of a curve near one of its points a shading is constant, with different
values. -/
theorem exists_nhds_shading {A T : Set ℂ} {p : ℂ} (hA : A ∈ 𝓝 p) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hd : fderiv ℝ g p ≠ 0) (hT : ∀ᶠ z in 𝓝 p, z ∈ T ↔ g z = 0) :
    ∃ V ∈ 𝓝 p, ∀ s : ℂ → Bool, ContinuousOn s (A \ T) →
      (∀ c, p ∈ closure {q ∈ A \ T | s q = c}) →
        ∃ c, ∀ q ∈ V \ T, g q ≠ 0 ∧ s q = (c ^^ decide (0 < g q)) := by
  obtain ⟨V, hVU, hVo, hpV, h1, h2⟩ := exists_sides hg hd (inter_mem hA hT)
  refine ⟨V, hVo.mem_nhds hpV, fun s hs hcl => ?_⟩
  have hVT : ∀ q ∈ V \ T, g q ≠ 0 := fun q hq h0 => hq.2 ((hVU hq.1).2.2 h0)
  have hsub : ∀ P : ℝ → Prop, ¬P 0 → {q ∈ V | P (g q)} ⊆ A \ T := fun P hP q hq =>
    ⟨(hVU hq.1).1, fun hqT => hP ((hVU hq.1).2.1 hqT ▸ hq.2)⟩
  have hpos : ∀ q ∈ V, ∀ r ∈ V, 0 < g q → 0 < g r → s q = s r := fun q hq r hr hgq hgr =>
    h1.constant (hs.mono (hsub (0 < ·) (lt_irrefl 0))) ⟨hq, hgq⟩ ⟨hr, hgr⟩
  have hneg : ∀ q ∈ V, ∀ r ∈ V, g q < 0 → g r < 0 → s q = s r := fun q hq r hr hgq hgr =>
    h2.constant (hs.mono (hsub (· < 0) (lt_irrefl 0))) ⟨hq, hgq⟩ ⟨hr, hgr⟩
  have hex : ∀ c, ∃ q ∈ V \ T, s q = c := fun c => by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff.1 (hcl c) V hVo hpV
    exact ⟨q, ⟨hq, hq'.1.2⟩, hq'.2⟩
  obtain ⟨x, hx, hxt⟩ := hex true
  obtain ⟨y, hy, hyf⟩ := hex false
  rcases (hVT x hx).lt_or_gt with hx0 | hx0 <;> rcases (hVT y hy).lt_or_gt with hy0 | hy0
  · exact absurd (hneg x hx.1 y hy.1 hx0 hy0) (by simp [hxt, hyf])
  · refine ⟨true, fun q hq => ⟨hVT q hq, ?_⟩⟩
    rcases (hVT q hq).lt_or_gt with hq0 | hq0
    · rw [hneg q hq.1 x hx.1 hq0 hx0, hxt]
      simp [hq0.not_gt]
    · rw [hpos q hq.1 y hy.1 hq0 hy0, hyf]
      simp [hq0]
  · refine ⟨false, fun q hq => ⟨hVT q hq, ?_⟩⟩
    rcases (hVT q hq).lt_or_gt with hq0 | hq0
    · rw [hneg q hq.1 y hy.1 hq0 hy0, hyf]
      simp [hq0.not_gt]
    · rw [hpos q hq.1 x hx.1 hq0 hx0, hxt]
      simp [hq0]
  · exact absurd (hpos x hx.1 y hy.1 hx0 hy0) (by simp [hxt, hyf])

/-- Let `O` be a connected open set that is dense in the region `A`.  Two checkerboard shadings of
what a closed curve `T` leaves of `A` agree everywhere or nowhere. -/
theorem eq_or_ne_of_shadings {A O T : Set ℂ} (hO : IsOpen O) (hOc : IsPreconnected O) (hOA : O ⊆ A)
    (hAO : A ⊆ closure O) (hT : IsClosed T)
    (hTO : ∀ p ∈ T ∩ O, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ z in 𝓝 p, z ∈ T ↔ g z = 0)
    {s s' : ℂ → Bool} (hs : ContinuousOn s (A \ T)) (hs' : ContinuousOn s' (A \ T))
    (hcl : ∀ p ∈ T, ∀ c, p ∈ closure {q ∈ A \ T | s q = c})
    (hcl' : ∀ p ∈ T, ∀ c, p ∈ closure {q ∈ A \ T | s' q = c}) :
    (∀ z ∈ A \ T, s z = s' z) ∨ ∀ z ∈ A \ T, s z ≠ s' z := by
  have hcont : ∀ {s : ℂ → Bool}, ContinuousOn s (A \ T) → ∀ z ∈ A \ T,
      ∀ᶠ q in 𝓝 z, q ∈ A \ T → s q = s z := fun hs z hz =>
    eventually_nhdsWithin_iff.1 ((hs z hz).eventually
      (by simp [nhds_discrete] : ∀ᶠ b in 𝓝 _, b = _))
  let E : Bool → Set ℂ := fun c => {z | ∀ᶠ q in 𝓝 z, q ∈ A \ T → (s q ^^ s' q) = c}
  have hE : ∀ c, IsOpen (E c) := fun c => isOpen_setOfPred_eventually_nhds
  have hcov : O ⊆ E true ∪ E false := fun z hz => by
    suffices h : ∃ c, z ∈ E c by
      obtain ⟨c, hc⟩ := h
      cases c
      exacts [Or.inr hc, Or.inl hc]
    by_cases hzT : z ∈ T
    · obtain ⟨g, hg, hd, hTg⟩ := hTO z ⟨hzT, hz⟩
      obtain ⟨V, hV, h⟩ := exists_nhds_shading (mem_of_superset (hO.mem_nhds hz) hOA) hg hd hTg
      obtain ⟨c, hc⟩ := h s hs (hcl z hzT)
      obtain ⟨c', hc'⟩ := h s' hs' (hcl' z hzT)
      refine ⟨c ^^ c', ?_⟩
      filter_upwards [hV] with q hqV hq
      rw [(hc q ⟨hqV, hq.2⟩).2, (hc' q ⟨hqV, hq.2⟩).2]
      cases c <;> cases c' <;> simp
    · refine ⟨s z ^^ s' z, ?_⟩
      filter_upwards [hcont hs z ⟨hOA hz, hzT⟩, hcont hs' z ⟨hOA hz, hzT⟩] with q h1 h2 hq
      rw [h1 hq, h2 hq]
  have hdisj : O ∩ (E true ∩ E false) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨hz, h1, h2⟩ => ?_
    have h3 : ∀ᶠ q in 𝓝 z, q ∉ A \ T := by
      filter_upwards [h1, h2] with q h1 h2 hq
      exact absurd ((h1 hq).symm.trans (h2 hq)) (by simp)
    by_cases hzT : z ∈ T
    · obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 (hcl z hzT true) _ h3
      exact hq hq'.1
    · exact h3.self_of_nhds ⟨hOA hz, hzT⟩
  have hfin : ∀ c, O ⊆ E c → ∀ z ∈ A \ T, (s z ^^ s' z) = c := fun c hc z hz => by
    obtain ⟨q, ⟨h1, h2, h3⟩, hq⟩ := mem_closure_iff_nhds.1 (hAO hz.1) _
      (inter_mem (hcont hs z hz) (inter_mem (hcont hs' z hz) (hT.isOpen_compl.mem_nhds hz.2)))
    have h4 : q ∈ A \ T := ⟨hOA hq, h3⟩
    rw [← h1 h4, ← h2 h4]
    exact (hc hq).self_of_nhds h4
  rcases isPreconnected_iff_subset_of_disjoint.1 hOc _ _ (hE true) (hE false) hcov hdisj with h | h
  · exact Or.inr fun z hz => by simpa using hfin true h z hz
  · exact Or.inl fun z hz => by simpa using hfin false h z hz

/-- The annulus between two rectangles has a connected open part that is dense in it. -/
theorem exists_isPreconnected_annulus (j k : ℕ) :
    ∃ O ⊆ annulus j k, IsOpen O ∧ IsPreconnected O ∧ annulus j k ⊆ closure O := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((j : ℝ) + 2) * ((k : ℝ) + 1) - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (j : ℝ) + 3 / 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (j : ℝ) + 1 := ⟨_, rfl⟩
  have hda : d < a := by nlinarith
  have h0d : 0 < d := by linarith
  have h1b : 1 < b := by linarith
  let L := Ioo (-(1 / 2) : ℝ) 0 ×ℂ Ioo (-(1 / 2) : ℝ) b
  let U := Ioo (-(1 / 2) : ℝ) a ×ℂ Ioo 1 b
  let R := Ioo d a ×ℂ Ioo (-(1 / 2) : ℝ) b
  let D := Ioo (-(1 / 2) : ℝ) a ×ℂ Ioo (-(1 / 2) : ℝ) 0
  have hconv : ∀ x y z w : ℝ, IsPreconnected (Ioo x y ×ℂ Ioo z w) := fun x y z w =>
    (((convex_Ioo x y).linear_preimage Complex.reLm).inter
      ((convex_Ioo z w).linear_preimage Complex.imLm)).isPreconnected
  have hopen : ∀ x y z w : ℝ, IsOpen (Ioo x y ×ℂ Ioo z w) := fun x y z w =>
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hcl : ∀ {x y z w : ℝ}, x < y → z < w → closure (Ioo x y ×ℂ Ioo z w) = Icc x y ×ℂ Icc z w :=
    fun hxy hzw => by rw [Complex.closure_reProdIm, closure_Ioo hxy.ne, closure_Ioo hzw.ne]
  refine ⟨L ∪ U ∪ R ∪ D, ?_, (((hopen _ _ _ _).union (hopen _ _ _ _)).union (hopen _ _ _ _)).union
    (hopen _ _ _ _), ?_, ?_⟩
  · intro z hz
    rw [mem_annulus' ha hb hd]
    rcases hz with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨⟨⟨h1.1.le, by linarith [h1.2]⟩, h2.1.le, h2.2.le⟩, fun h => h.1.1.not_gt h1.2⟩
    · exact ⟨⟨⟨h1.1.le, h1.2.le⟩, by linarith [h2.1], h2.2.le⟩, fun h => h.2.2.not_gt h2.1⟩
    · exact ⟨⟨⟨by linarith [h1.1], h1.2.le⟩, h2.1.le, h2.2.le⟩, fun h => h.1.2.not_gt h1.1⟩
    · exact ⟨⟨⟨h1.1.le, h1.2.le⟩, h2.1.le, by linarith [h2.2]⟩, fun h => h.2.1.not_gt h2.2⟩
  · have h1 : IsPreconnected (L ∪ U) := by
      refine (hconv _ _ _ _).union ⟨-(1 / 4), (1 + b) / 2⟩ ?_ ?_ (hconv _ _ _ _) <;>
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩
    have h2 : IsPreconnected (L ∪ U ∪ R) := by
      refine h1.union ⟨(d + a) / 2, (1 + b) / 2⟩ (Or.inr ?_) ?_ (hconv _ _ _ _) <;>
      exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
        by simp only; linarith⟩
    refine h2.union ⟨-(1 / 4), -(1 / 4)⟩ (Or.inl (Or.inl ?_)) ?_ (hconv _ _ _ _) <;>
    exact ⟨⟨by simp only; linarith, by simp only; linarith⟩, by simp only; linarith,
      by simp only; linarith⟩
  · intro z hz
    rw [mem_annulus' ha hb hd] at hz
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    rw [closure_union, closure_union, closure_union, hcl (by norm_num) (by linarith),
      hcl (by linarith) h1b, hcl hda (by linarith), hcl (by linarith) (by norm_num)]
    by_cases h4 : z.re ≤ 0
    · exact Or.inl (Or.inl (Or.inl ⟨⟨h1.1, h4⟩, h2⟩))
    by_cases h5 : d ≤ z.re
    · exact Or.inl (Or.inr ⟨⟨h5, h1.2⟩, h2⟩)
    by_cases h6 : z.im ≤ 0
    · exact Or.inr ⟨h1, h2.1, h6⟩
    by_cases h7 : 1 ≤ z.im
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h7, h2.2⟩))
    · exact absurd ⟨⟨not_le.1 h4, not_le.1 h5⟩, not_le.1 h6, not_le.1 h7⟩ h3

end ComparisonTheorems.AnnularIsotopy
