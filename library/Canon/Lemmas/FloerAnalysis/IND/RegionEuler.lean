/-
The Euler characteristic of an open region of a surface from a proper Morse function.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerFlow
import Canon.Lemmas.FloerAnalysis.IND.RegionEulerModel
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Counting critical points

Let `R` be an open subset of a surface and `f` a smooth function, positive on `R`, whose
superlevel sets at positive values in `R` are compact and whose critical points in `R` are
finitely many minima, maxima and saddles, exactly quadratic in charts.  Then the homology of `R`
is of finite type and its Euler characteristic is the number of minima and maxima minus the
number of saddles.

Going down past a critical value, lower the function by small bumps at its critical points of that
value: this leaves the superlevel set above the value unchanged up to homotopy, and the part
below is obtained by gluing star-shaped boxes whose overlaps are annuli, empty, or two half discs.

## Main results

* `FloerAnalysis.MorseCount.exists_euler_eq_sum`: the count.
-/

open Set Filter Function AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

namespace MorseCount

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- A chart in which `f` is a quadratic model near `p`, with `s` the product of the two signs. -/
def IsQuadraticAt (f : S → ℝ) (p : S) (s : ℤ) : Prop :=
  ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S, p ∈ ψ.source ∧ ψ p = 0 ∧
    ∃ a b : ℝ, IsModel a b ∧ (s : ℝ) = a * b ∧ ∀ᶠ x in 𝓝 p, f x = f p + quad a b (ψ x)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- A function equal near `x` to a function of a chart is regular at `x` when the latter is. -/
theorem mfderiv_ne_zero_of_chart {g : S → ℝ}
    {ψ : OpenPartialHomeomorph S ℂ} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {x : S}
    (hx : x ∈ ψ.source) (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x) {G : ℂ → ℝ}
    (hG : fderiv ℝ G (ψ x) ≠ 0) (he : ∀ᶠ y in 𝓝 x, g y = G (ψ y)) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x ≠ 0 := fun h0 => by
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ x) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hψ (ψ.map_source hx)).mdifferentiableAt (by simp)
  have hxe : ψ.symm (ψ x) = x := ψ.left_inv hx
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (g ∘ ψ.symm) (ψ x)
      ((0 : ℂ →L[ℝ] ℝ).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ.symm (ψ x))) := by
    refine HasMFDerivAt.comp (ψ x) ?_ hs.hasMFDerivAt
    have h := hg.hasMFDerivAt
    rw [h0] at h
    rw [hxe]
    exact h
  have h1' : HasFDerivAt (g ∘ ψ.symm) (0 : ℂ →L[ℝ] ℝ) (ψ x) := by
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h1).congr_fderiv ?_
    ext v
    rfl
  refine hG ((h1'.congr_of_eventuallyEq ?_).fderiv)
  have ht : Tendsto ψ.symm (𝓝 (ψ x)) (𝓝 x) := by
    simpa [hxe] using (ψ.continuousAt_symm (ψ.map_source hx)).tendsto
  filter_upwards [ht.eventually he, ψ.open_target.mem_nhds (ψ.map_source hx)] with z hz hzt
  show G z = g (ψ.symm z)
  rw [hz, ψ.right_inv hzt]

/-- The closed disc of radius `r` in the chart `ψ`. -/
def disc (ψ : OpenPartialHomeomorph S ℂ) (r : ℝ) : Set S :=
  ψ.symm '' Metric.closedBall 0 r

variable [T2Space S]

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
theorem isClosed_disc {ψ : OpenPartialHomeomorph S ℂ} {r : ℝ}
    (h : Metric.closedBall 0 r ⊆ ψ.target) : IsClosed (disc ψ r) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h)).isClosed

/-- The bump in the chart `ψ`, extended by zero. -/
def chartBump (ψ : OpenPartialHomeomorph S ℂ) (r h : ℝ) : S → ℝ :=
  fun x => open Classical in if x ∈ ψ.source then bump r h (ψ x) else 0

omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S] in
theorem chartBump_eq_zero {ψ : OpenPartialHomeomorph S ℂ} {r h : ℝ} (hr : 0 < r) {x : S}
    (hx : x ∉ disc ψ r) : chartBump ψ r h x = 0 := by
  unfold chartBump
  split_ifs with hs
  · refine bump_eq_zero hr ?_
    have : r < ‖ψ x‖ := by
      by_contra hle
      exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (not_lt.1 hle), ψ.left_inv hs⟩
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  · rfl

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
theorem contMDiff_chartBump {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {r h : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall 0 r ⊆ ψ.target) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (chartBump ψ r h) := fun x => by
  by_cases hx : x ∈ ψ.source
  · refine (((contDiff_bump r h).contMDiff.contMDiffAt).comp x
      (contMDiffAt_of_mem_maximalAtlas hψ hx)).congr_of_eventuallyEq ?_
    filter_upwards [ψ.open_source.mem_nhds hx] with y hy
    simp [chartBump, hy]
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_disc hball).isOpen_compl.mem_nhds fun hm => hx (by
      obtain ⟨z, hz, rfl⟩ := hm
      exact ψ.map_target (hball hz))] with y hy
    exact chartBump_eq_zero hr hy

variable [SigmaCompactSpace S]

/-- Crossing the value `c`: its critical points change the Euler characteristic by their signs,
provided the critical values other than `c` are far from it. -/
theorem euler_cross {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ f x})
    {C : Finset S} (hCR : ∀ p ∈ C, p ∈ R)
    (hcrit : ∀ x ∈ R, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x = 0 → x ∈ C) {sgn : S → ℤ}
    (hq : ∀ p ∈ C, IsQuadraticAt f p (sgn p)) {c : ℝ} (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ p ∈ C, |f p - c| ≤ δ → f p = c) :
    ∃ a₁ b₁ : ℝ, c - δ < a₁ ∧ a₁ < c ∧ c < b₁ ∧ b₁ < c + δ ∧ 0 < a₁ ∧
      ∀ N, 3 ≤ N → IsHomologyFinite (above R f b₁) N → ∃ N', IsHomologyFinite (above R f a₁) N' ∧
        eulerCharacteristic (above R f a₁) =
          eulerCharacteristic (above R f b₁) + ∑ p ∈ C with f p = c, sgn p := by
  classical
  set L := C.filter fun p => f p = c
  have hmem : ∀ p ∈ L, p ∈ C ∧ f p = c := fun p hp => Finset.mem_filter.1 hp
  have htot : ∀ p : S, ∃ (φ : OpenPartialHomeomorph S ℂ) (u v : ℝ), p ∈ L →
      φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S ∧ p ∈ φ.source ∧ φ p = 0 ∧ IsModel u v ∧
        (sgn p : ℝ) = u * v ∧ ∀ᶠ x in 𝓝 p, f x = f p + quad u v (φ x) := fun p => by
    by_cases hp : p ∈ L
    · obtain ⟨φ, h1, h2, h3, u, v, h4⟩ := hq p (hmem p hp).1
      exact ⟨φ, u, v, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨chartAt ℂ p, 0, 0, fun h => absurd h hp⟩
  choose ψ A B hψ hpψ hψ0 hAB hsgn hloc using htot
  -- disjoint neighbourhoods
  obtain ⟨O, hO, hOd⟩ := L.finite_toSet.t2_separation
  set W : S → Set S := fun p =>
    interior {x | f x = f p + quad (A p) (B p) (ψ p x)} ∩ (ψ p).source ∩ R ∩ O p
  have hWo : ∀ p, IsOpen (W p) := fun p =>
    ((isOpen_interior.inter (ψ p).open_source).inter hR).inter (hO p).2
  have hpW : ∀ p ∈ L, p ∈ W p := fun p hp =>
    ⟨⟨⟨mem_interior_iff_mem_nhds.2 (hloc p hp), hpψ p hp⟩, hCR p (hmem p hp).1⟩, (hO p).1⟩
  have hWd : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → Disjoint (W p) (W q) := fun p hp q hq hne =>
    (hOd hp hq hne).mono inter_subset_right inter_subset_right
  obtain ⟨κ, hκ, hreg⟩ := exists_fderiv_ne_zero
  -- the radius
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 4 * r ^ 2 < δ ∧ 4 * r ^ 2 < c ∧
      ∀ p ∈ L, Metric.closedBall 0 r ⊆ (ψ p).target ∧ disc (ψ p) r ⊆ W p := by
    have hsmall : ∀ {e : ℝ}, 0 < e → ∀ᶠ r : ℝ in 𝓝[>] 0, 4 * r ^ 2 < e := fun {e} he =>
      eventually_nhdsWithin_of_eventually_nhds (Tendsto.eventually_lt_const he
        (by simpa using ((continuous_pow 2).const_mul (4 : ℝ)).tendsto (0 : ℝ)))
    refine eventually_mem_nhdsWithin.and ((hsmall hδ).and ((hsmall hc).and ?_))
    refine (eventually_all_finset L).2 fun p hp => ?_
    have ht : (0 : ℂ) ∈ (ψ p).target := hψ0 p hp ▸ (ψ p).map_source (hpψ p hp)
    have hs : (ψ p).symm 0 = p := by rw [← hψ0 p hp, (ψ p).left_inv (hpψ p hp)]
    have hn : (ψ p).target ∩ (ψ p).symm ⁻¹' W p ∈ 𝓝 (0 : ℂ) :=
      inter_mem ((ψ p).open_target.mem_nhds ht) (((ψ p).continuousAt_symm ht).preimage_mem_nhds
        (by rw [hs]; exact (hWo p).mem_nhds (hpW p hp)))
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hn
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hε)] with r hr
    have h' := (Metric.closedBall_subset_closedBall (le_of_lt hr)).trans hsub
    exact ⟨fun z hz => (h' hz).1, image_subset_iff.2 fun z hz => (h' hz).2⟩
  obtain ⟨r, hr, hrδ, hrc, hrL⟩ := hev.exists
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  set h := min κ (1 / 4) * r ^ 2
  have hh : 0 < h := mul_pos (lt_min hκ (by norm_num)) hr2
  have hhκ : h ≤ κ * r ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) hr2.le
  have hhr : h ≤ r ^ 2 / 4 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hr2.le).trans_eq (by ring)
  set η := h / 2 with hη
  -- the lowered function
  set Bp : S → S → ℝ := fun p => chartBump (ψ p) r h
  set g : S → ℝ := fun x => f x - ∑ p ∈ L, Bp p x with hgdef
  have hB0 : ∀ p x, 0 ≤ Bp p x := fun p x => by
    simp only [Bp, chartBump]
    split_ifs
    · exact bump_nonneg hh.le _
    · exact le_rfl
  have hgs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g :=
    hf.sub (contMDiff_finsetSum fun p hp => contMDiff_chartBump (hψ p hp) hr (hrL p hp).1)
  have hgle : ∀ x, g x ≤ f x := fun x => sub_le_self _ (Finset.sum_nonneg fun p _ => hB0 p x)
  have hgoff : ∀ x, (∀ p ∈ L, x ∉ disc (ψ p) r) → g x = f x := fun x hx => by
    rw [hgdef]
    simp only
    rw [Finset.sum_eq_zero fun p hp => chartBump_eq_zero hr (hx p hp), sub_zero]
  have hgW : ∀ p ∈ L, ∀ x ∈ W p, f x = c + quad (A p) (B p) (ψ p x) ∧
      g x = c + (quad (A p) (B p) (ψ p x) - bump r h (ψ p x)) := fun p hp x hx => by
    have h1 : f x = c + quad (A p) (B p) (ψ p x) := by
      rw [← (hmem p hp).2]
      exact interior_subset (s := {x | f x = f p + quad (A p) (B p) (ψ p x)}) hx.1.1.1
    refine ⟨h1, ?_⟩
    rw [hgdef]
    simp only
    rw [Finset.sum_eq_single p (fun q hq hqp => chartBump_eq_zero hr fun hm =>
        Set.disjoint_left.1 (hWd p hp q hq (Ne.symm hqp)) hx ((hrL q hq).2 hm))
      (fun hn => absurd hp hn)]
    simp only [chartBump, if_pos hx.1.1.2]
    rw [h1]
    ring
  have hquad : ∀ p ∈ L, ∀ z : ℂ, |quad (A p) (B p) z| ≤ Complex.normSq z := fun p hp z => by
    rcases hAB p hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      (rw [abs_le, Complex.normSq_apply, quad, h1, h2]; constructor <;> nlinarith)
  have hdiscn : ∀ p ∈ L, ∀ x ∈ disc (ψ p) r, Complex.normSq (ψ p x) ≤ r ^ 2 := by
    rintro p hp x ⟨z, hz, rfl⟩
    rw [(ψ p).right_inv ((hrL p hp).1 hz), Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_closedBall_zero_iff.1 hz) 2
  have hdiscle : ∀ p ∈ L, ∀ x ∈ disc (ψ p) r, f x ≤ c + r ^ 2 := fun p hp x hx => by
    rw [(hgW p hp x ((hrL p hp).2 hx)).1]
    linarith [(abs_le.1 (hquad p hp (ψ p x))).2, hdiscn p hp x hx]
  refine ⟨c - η, c + 2 * r ^ 2, by linarith, by linarith, by linarith, by linarith, by linarith,
    fun N hN fU => ?_⟩
  -- above the upper value nothing changes
  have hsame : above R g (c + 2 * r ^ 2) = above R f (c + 2 * r ^ 2) := by
    ext x
    refine ⟨fun hx => ⟨hx.1, hx.2.trans_le (hgle x)⟩, fun hx => ⟨hx.1, ?_⟩⟩
    show c + 2 * r ^ 2 < g x
    rw [hgoff x fun p hp hm => by linarith [hdiscle p hp x hm, show c + 2 * r ^ 2 < f x from hx.2]]
    exact hx.2
  -- the band of the lowered function is regular
  have hgK : IsCompact {x | x ∈ R ∧ g x ∈ Icc (c - 3 / 2 * η) (c + 3 * r ^ 2)} := by
    refine IsCompact.of_isClosed_subset (hK (c - 3 / 2 * η) (by linarith)) ?_
      fun x hx => ⟨hx.1, hx.2.1.trans (hgle x)⟩
    have e : {x | x ∈ R ∧ g x ∈ Icc (c - 3 / 2 * η) (c + 3 * r ^ 2)} =
        {x | x ∈ R ∧ c - 3 / 2 * η ≤ f x} ∩ g ⁻¹' Icc (c - 3 / 2 * η) (c + 3 * r ^ 2) := by
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, hx.2.1.trans (hgle x)⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
    rw [e]
    exact (hK _ (by linarith)).isClosed.inter (isClosed_Icc.preimage hgs.continuous)
  have hgreg : ∀ x ∈ R, g x ∈ Icc (c - 3 / 2 * η) (c + 3 * r ^ 2) →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g x ≠ 0 := by
    intro x hxR hx
    by_cases hW : ∃ p ∈ L, x ∈ W p
    · obtain ⟨p, hp, hxW⟩ := hW
      refine mfderiv_ne_zero_of_chart (hψ p hp) hxW.1.1.2 ((hgs x).mdifferentiableAt (by simp))
        (G := fun w => c + (quad (A p) (B p) w - bump r h w)) ?_
        (Filter.eventually_of_mem ((hWo p).mem_nhds hxW) fun y hy => (hgW p hp y hy).2)
      rw [fderiv_const_add]
      refine hreg _ _ r h (hAB p hp) hr hh.le hhκ _ fun h0 => ?_
      have := (hgW p hp x hxW).2
      rw [h0, bump_eq_one hr (by simpa using by positivity)] at this
      simp [quad] at this
      linarith [hx.1]
    · push Not at hW
      have hoff : ∀ p ∈ L, x ∉ disc (ψ p) r := fun p hp hm => hW p hp ((hrL p hp).2 hm)
      have heq : g =ᶠ[𝓝 x] f := by
        filter_upwards [(eventually_all_finset L).2 fun p hp =>
          (isClosed_disc (hrL p hp).1).isOpen_compl.mem_nhds (hoff p hp)] with y hy
        exact hgoff y hy
      rw [heq.mfderiv_eq]
      intro h0
      rw [hgoff x hoff] at hx
      have hxC := hcrit x hxR h0
      have hfc := hgap x hxC (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hxL : x ∈ L := Finset.mem_filter.2 ⟨hxC, hfc⟩
      exact hW x hxL (hpW x hxL)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_above hR hgs
    (show c - 3 / 2 * η < c - η by linarith) (show c - η ≤ c + 2 * r ^ 2 by linarith)
    (show c + 2 * r ^ 2 < c + 3 * r ^ 2 by linarith) hgK hgreg
  rw [hsame] at e
  set U := above R g (c - η)
  have fG : IsHomologyFinite U N := fU.of_homotopyEquiv e.symm
  have eG : eulerCharacteristic U = eulerCharacteristic (above R f (c + 2 * r ^ 2)) :=
    eulerCharacteristic_eq_of_homotopyEquiv e.symm
  -- the boxes
  set D : S → Set S := fun p => (ψ p).symm '' box (A p) (B p) r η
  have hball : ∀ {p : S} {z : ℂ}, Complex.normSq z < r ^ 2 → z ∈ Metric.closedBall (0 : ℂ) r :=
    fun {p z} hz => by
      rw [mem_closedBall_zero_iff]
      rw [Complex.normSq_eq_norm_sq] at hz
      exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hr.le hz)
  have hDW : ∀ p ∈ L, D p ⊆ W p := fun p hp =>
    image_subset_iff.2 fun z hz => (hrL p hp).2 ⟨z, hball (p := p) hz.1, rfl⟩
  have hboxt : ∀ p ∈ L, box (A p) (B p) r η ⊆ (ψ p).target := fun p hp z hz =>
    (hrL p hp).1 (hball (p := p) hz.1)
  have hDo : ∀ p ∈ L, IsOpen (D p) := fun p hp =>
    (ψ p).symm.isOpen_image_of_subset_source (isOpen_box _ _ _ _) (hboxt p hp)
  have hDeuler : ∀ p ∈ L, IsHomologyFinite (D p) N ∧ eulerCharacteristic (D p) = 1 := fun p hp => by
    obtain ⟨h1, h2⟩ := euler_box (a := A p) (b := B p) hr (show 0 < η by linarith)
    let φ := (ψ p).symm.homeomorphOfImageSubsetSource (hboxt p hp) (rfl : _ = D p)
    exact ⟨(h1.of_homeomorph φ).mono (by omega),
      (eulerCharacteristic_eq_of_homeomorph φ).symm.trans h2⟩
  have hDI : ∀ p ∈ L, IsHomologyFinite ↥(D p ∩ U) N ∧
      eulerCharacteristic ↥(D p ∩ U) = 1 - sgn p := fun p hp => by
    obtain ⟨h1, h2⟩ := euler_boxInter (hAB p hp) hr (show 0 < η by linarith)
      (show η < h by linarith) (show η ≤ r ^ 2 / 4 by linarith)
    have hsub : boxInter (A p) (B p) r η h ⊆ box (A p) (B p) r η := fun z hz =>
      ⟨hz.1, by linarith [hz.2, bump_nonneg (r := r) hh.le z]⟩
    have himg : (ψ p).symm '' boxInter (A p) (B p) r η h = D p ∩ U := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hm : (ψ p).symm z ∈ D p := ⟨z, hsub hz, rfl⟩
        refine ⟨hm, (hDW p hp hm).1.2, ?_⟩
        show c - η < g _
        rw [(hgW p hp _ (hDW p hp hm)).2, (ψ p).right_inv (hboxt p hp (hsub hz))]
        linarith [hz.2]
      · rintro ⟨⟨z, hz, rfl⟩, hU⟩
        refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
        have : c - η < g ((ψ p).symm z) := hU.2
        rw [(hgW p hp _ (hDW p hp ⟨z, hz, rfl⟩)).2, (ψ p).right_inv (hboxt p hp hz)] at this
        linarith
    let φ := (ψ p).symm.homeomorphOfImageSubsetSource (hsub.trans (hboxt p hp)) himg
    refine ⟨(h1.of_homeomorph φ).mono hN, (eulerCharacteristic_eq_of_homeomorph φ).symm.trans ?_⟩
    rw [← hsgn p hp] at h2
    exact_mod_cast h2
  -- glue them one by one
  have hind : ∀ F ⊆ L, ∃ N', N ≤ N' ∧ IsHomologyFinite ↥(U ∪ ⋃ p ∈ F, D p) N' ∧
      eulerCharacteristic ↥(U ∪ ⋃ p ∈ F, D p) = eulerCharacteristic U + ∑ p ∈ F, sgn p := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      have : U ∪ ⋃ p ∈ (∅ : Finset S), D p = U := by simp
      rw [this]
      exact ⟨N, le_rfl, fG, by simp⟩
    | insert q F hq ih =>
      intro hsubL
      obtain ⟨hqL, hFL⟩ := Finset.insert_subset_iff.1 hsubL
      obtain ⟨N', hN', f1, e1⟩ := ih hFL
      have hU : U ∪ ⋃ p ∈ insert q F, D p = (U ∪ ⋃ p ∈ F, D p) ∪ D q := by
        rw [Finset.set_biUnion_insert, union_comm (D q), union_assoc]
      have hI : (U ∪ ⋃ p ∈ F, D p) ∩ D q = D q ∩ U := by
        rw [union_inter_distrib_right, inter_comm U, union_eq_left]
        rintro x ⟨hx, hxq⟩
        obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
        exact absurd (hDW q hqL hxq) (Set.disjoint_left.1
          (hWd p (hFL hp) q hqL fun h => hq (h ▸ hp)) (hDW p (hFL hp) hxp))
      obtain ⟨g1, g2⟩ := IsHomologyFinite.union_of_isOpen
        (A := U ∪ ⋃ p ∈ F, D p) (B := D q)
        ((isOpen_above hR hgs.continuous _).union
          (isOpen_biUnion fun p hp => hDo p (hFL hp))) (hDo q hqL) f1
        ((hDeuler q hqL).1.mono hN') (by rw [hI]; exact (hDI q hqL).1.mono hN')
      rw [hU]
      refine ⟨N' + 1, by omega, g1, ?_⟩
      rw [g2, e1, (hDeuler q hqL).2, hI, (hDI q hqL).2, Finset.sum_insert hq]
      ring
  obtain ⟨N', -, f1, e1⟩ := hind L subset_rfl
  have hlow : U ∪ ⋃ p ∈ L, D p = above R f (c - η) := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, hx.2.trans_le (hgle x)⟩
      · obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.1 hx
        have hxW := hDW p hp ⟨z, hz, rfl⟩
        refine ⟨hxW.1.2, ?_⟩
        show c - η < f _
        rw [(hgW p hp _ hxW).1, (ψ p).right_inv (hboxt p hp hz)]
        linarith [hz.2]
    · intro hx
      have hfx : c - η < f x := hx.2
      by_cases hB : ∃ p ∈ L, x ∈ W p ∧ Complex.normSq (ψ p x) < r ^ 2
      · obtain ⟨p, hp, hxW, hn⟩ := hB
        refine Or.inr (mem_iUnion₂.2 ⟨p, hp, ψ p x, ⟨hn, ?_⟩, (ψ p).left_inv hxW.1.1.2⟩)
        rw [(hgW p hp x hxW).1] at hfx
        linarith
      · refine Or.inl ⟨hx.1, ?_⟩
        show c - η < g x
        by_cases hW : ∃ p ∈ L, x ∈ W p
        · obtain ⟨p, hp, hxW⟩ := hW
          have hn : r ^ 2 ≤ Complex.normSq (ψ p x) := not_lt.1 fun hlt => hB ⟨p, hp, hxW, hlt⟩
          rw [(hgW p hp x hxW).2, bump_eq_zero hr (by linarith), sub_zero, ← (hgW p hp x hxW).1]
          exact hfx
        · rw [hgoff x fun p hp hm => hW ⟨p, hp, (hrL p hp).2 hm⟩]
          exact hfx
  rw [hlow] at f1 e1
  exact ⟨N', f1, by rw [e1, eG]⟩

/-- Above a regular value the Euler characteristic counts the critical points. -/
theorem euler_above {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ f x})
    {C : Finset S} (hCR : ∀ p ∈ C, p ∈ R)
    (hcrit : ∀ x ∈ R, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x = 0 → x ∈ C) {sgn : S → ℤ}
    (hq : ∀ p ∈ C, IsQuadraticAt f p (sgn p)) :
    ∀ (n : ℕ) (a : ℝ), (C.filter fun p => a < f p).card = n → 0 < a → (∀ p ∈ C, f p ≠ a) →
      ∃ N, IsHomologyFinite (above R f a) N ∧
        eulerCharacteristic (above R f a) = ∑ p ∈ C with a < f p, sgn p := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hcard ha hne
  -- an interval below `a` free of critical values
  obtain ⟨a', ⟨ha', ha'a⟩, hfree⟩ : ∃ a', (0 < a' ∧ a' < a) ∧ ∀ p ∈ C, f p < a → f p < a' := by
    have h1 : ∀ᶠ t in 𝓝[<] a, (0 < t ∧ t < a) ∧ ∀ p ∈ C, f p < a → f p < t := by
      refine ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds ha)).and
        eventually_mem_nhdsWithin).and ((eventually_all_finset C).2 fun p _ => ?_)
      by_cases hp : f p < a
      · filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds hp)] with t ht _
        exact ht
      · exact Eventually.of_forall fun t h => absurd h hp
    exact h1.exists
  have hband : ∀ u : ℝ, (∀ p ∈ C, a < f p → u < f p) → ∀ x ∈ R, f x ∈ Icc a' u →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x ≠ 0 := fun u hu x hxR hx h0 => by
    have hxC := hcrit x hxR h0
    rcases lt_trichotomy (f x) a with h | h | h
    · linarith [hfree x hxC h, hx.1]
    · exact hne x hxC h
    · linarith [hu x hxC h, hx.2]
  by_cases hemp : (C.filter fun p => a < f p) = ∅
  · -- nothing is left
    obtain ⟨M, hM⟩ := (hK a ha).bddAbove_image hf.continuous.continuousOn
    have hnoC : ∀ p ∈ C, ¬ a < f p := fun p hp h =>
      (Finset.eq_empty_iff_forall_notMem.1 hemp) p (Finset.mem_filter.2 ⟨hp, h⟩)
    obtain ⟨e⟩ := nonempty_homotopyEquiv_above hR hf ha'a (le_max_left a M)
      (lt_add_one (max a M)) (isCompact_band hf.continuous (hK a' ha'))
      (hband _ fun p hp h => absurd h (hnoC p hp))
    have : IsEmpty (above R f (max a M)) := ⟨fun ⟨x, hxR, hx⟩ => by
      have hx' : max a M < f x := hx
      have := hM ⟨x, ⟨hxR, ((le_max_left a M).trans_lt hx').le⟩, rfl⟩
      linarith [le_max_right a M]⟩
    refine ⟨0, isHomologyFinite_of_isEmpty.of_homotopyEquiv e.symm, ?_⟩
    rw [eulerCharacteristic_eq_of_homotopyEquiv e.symm, eulerCharacteristic_of_isEmpty, hemp]
    simp
  · -- the least value above `a`
    set V := (C.filter fun p => a < f p).image f
    have hV : V.Nonempty := (Finset.nonempty_iff_ne_empty.2 hemp).image f
    set c := V.min' hV
    have hcle : ∀ p ∈ C, a < f p → c ≤ f p := fun p hp h =>
      V.min'_le _ (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hp, h⟩))
    have hca : a < c := by
      obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 (V.min'_mem hV)
      exact (Finset.mem_filter.1 hp).2.trans_eq hpc
    obtain ⟨δ, ⟨hδ, hδca⟩, hgap⟩ : ∃ δ, (0 < δ ∧ δ < c - a) ∧
        ∀ p ∈ C, |f p - c| ≤ δ → f p = c := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, (0 < t ∧ t < c - a) ∧
          ∀ p ∈ C, |f p - c| ≤ t → f p = c := by
        refine (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
          (Iio_mem_nhds (sub_pos.2 hca)))).and ((eventually_all_finset C).2 fun p _ => ?_)
        by_cases hp : f p = c
        · exact Eventually.of_forall fun t _ => hp
        · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
            (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hp)))] with t ht h
          exact absurd h (not_le.2 ht)
      exact h1.exists
    obtain ⟨a₁, b₁, h1, h2, h3, h4, h5, hcross⟩ :=
      euler_cross hR hf hK hCR hcrit hq (ha.trans hca) hδ hgap
    have hb₁ : ∀ p ∈ C, f p ≠ b₁ := fun p hp h => by
      have := hgap p hp (abs_le.2 ⟨by linarith, by linarith⟩)
      linarith
    have hsplit : ∀ p ∈ C, a < f p → f p = c ∨ b₁ < f p := fun p hp h => by
      rcases lt_trichotomy (f p) b₁ with h' | h' | h'
      · exact Or.inl (hgap p hp (abs_le.2 ⟨by linarith [hcle p hp h], by linarith⟩))
      · exact absurd h' (hb₁ p hp)
      · exact Or.inr h'
    have hlt : (C.filter fun p => b₁ < f p).card < n := by
      rw [← hcard]
      obtain ⟨p, hp, hpc⟩ := Finset.mem_image.1 (V.min'_mem hV)
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun q hq => ?_).2
        ⟨p, hp, fun h => ?_⟩)
      · have := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨this.1, by linarith [this.2]⟩
      · have h' := (Finset.mem_filter.1 h).2
        rw [hpc] at h'
        linarith
    obtain ⟨N, fN, eN⟩ := ih _ hlt b₁ rfl (by linarith) hb₁
    obtain ⟨N', f', e'⟩ := hcross (max N 3) (le_max_right _ _) (fN.mono (le_max_left _ _))
    obtain ⟨e⟩ := nonempty_homotopyEquiv_above hR hf ha'a (show a ≤ a₁ by linarith)
      (show a₁ < (a₁ + c) / 2 by linarith) (isCompact_band hf.continuous (hK a' ha'))
      (hband _ fun p hp h => by linarith [hcle p hp h])
    refine ⟨N', f'.of_homotopyEquiv e.symm, ?_⟩
    rw [eulerCharacteristic_eq_of_homotopyEquiv e.symm, e', eN]
    rw [← Finset.sum_union (Finset.disjoint_filter.2 fun p _ h h' => by linarith)]
    refine Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨?_, fun ⟨hp, h⟩ => (hsplit p hp h).elim (fun h' => Or.inr ⟨hp, h'⟩)
      fun h' => Or.inl ⟨hp, h'⟩⟩
    rintro (⟨hp, h⟩ | ⟨hp, h⟩) <;> exact ⟨hp, by linarith⟩

/-- **The Euler characteristic of an open region from a proper Morse function.** -/
theorem exists_euler_eq_sum {R : Set S} (hR : IsOpen R) {f : S → ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f) (hpos : ∀ x ∈ R, 0 < f x)
    (hK : ∀ a, 0 < a → IsCompact {x | x ∈ R ∧ a ≤ f x}) {C : Finset S} (hCR : ∀ p ∈ C, p ∈ R)
    (hcrit : ∀ x ∈ R, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f x = 0 → x ∈ C) {sgn : S → ℤ}
    (hq : ∀ p ∈ C, IsQuadraticAt f p (sgn p)) :
    ∃ N, IsHomologyFinite R N ∧ eulerCharacteristic R = ∑ p ∈ C, sgn p := by
  classical
  obtain ⟨e, he, hlow⟩ : ∃ e > (0 : ℝ), ∀ p ∈ C, 2 * e < f p := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ p ∈ C, 2 * t < f p := by
      refine eventually_mem_nhdsWithin.and ((eventually_all_finset C).2 fun p hp => ?_)
      exact eventually_nhdsWithin_of_eventually_nhds (Tendsto.eventually_lt_const
        (hpos p (hCR p hp)) (by simpa using (continuous_const_mul (2 : ℝ)).tendsto 0))
    obtain ⟨t, ht, h⟩ := h1.exists
    exact ⟨t, ht, h⟩
  obtain ⟨N, fN, eN⟩ := euler_above hR hf hK hCR hcrit hq _ e rfl he
    fun p hp h => by linarith [hlow p hp]
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_region hR hf hpos hK he fun x hx hle h0 => by
    linarith [hlow x (hcrit x hx h0)]
  refine ⟨N, fN.of_homotopyEquiv φ.symm, ?_⟩
  rw [eulerCharacteristic_eq_of_homotopyEquiv φ.symm, eN,
    Finset.filter_true_of_mem fun p hp => by linarith [hlow p hp]]

end MorseCount

end FloerAnalysis
