/-
A section of the fourth power of the tangent lines whose zeros count the Euler measure.
-/
import Canon.Lemmas.FloerAnalysis.IND.RegionCentres
import Canon.Lemmas.FloerAnalysis.IND.RegionCount
import Canon.Lemmas.FloerAnalysis.IND.RegionCrossing
import Canon.Lemmas.FloerAnalysis.IND.SectionUnit

/-!
# The quartic section of two crossing families of circles

The height is a Morse function off the curves that near them is the product of the squares of
the two defining functions.  The fourth power of its gradient over the square of the height
extends over the curves and is repaired at the crossings and at the critical points.  The result
has four simple zeros about each of these centres, of index `-1` at a crossing, one in each
quarter, and of the index of the critical point at the others.  So in each region the indices sum
to four times the Euler characteristic less the number of corners.

## Main results

* `FloerAnalysis.RegionIndex.exists_quarticSection`: the section.
-/

noncomputable section

namespace FloerAnalysis

namespace RegionIndex

open Set Filter Metric Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology ComplexConjugate Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

omit [ChartedSpace ℂ S] in
/-- The zeros at a centre lie in its disc. -/
theorem zeroPoint_mem {w : OpenPartialHomeomorph S ℂ} {r : ℝ} (hr : 0 < r)
    (h : closedBall 0 r ⊆ w.target) (j : ZMod 4) :
    zeroPoint w r j ∈ chartDisc w r ∧
      w (zeroPoint w r j) = ((r / 8 : ℝ) : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val) := by
  have hn := norm_quarter (δ := r / 8) (by linarith) j
  have ht := h (mem_closedBall_zero_iff.2 (hn.trans (by linarith)))
  refine ⟨⟨w.map_target ht, ?_⟩, w.right_inv ht⟩
  rw [mem_preimage, zeroPoint, w.right_inv ht, mem_ball_zero_iff]
  linarith

omit [ChartedSpace ℂ S] in
/-- The four zeros at a centre differ. -/
theorem zeroPoint_injective {w : OpenPartialHomeomorph S ℂ} {r : ℝ} (hr : 0 < r)
    (h : closedBall 0 r ⊆ w.target) : Injective (zeroPoint w r) := by
  intro i j hij
  have h1 := congrArg w hij
  rw [(zeroPoint_mem hr h i).2, (zeroPoint_mem hr h j).2] at h1
  have hne : ((r / 8 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have h2 := mul_left_cancel₀ hne h1
  have h3 : (1 + Complex.I) / 2 ≠ 0 := fun h0 => by simpa using congrArg Complex.re h0
  have h4 := mul_left_cancel₀ h3 h2
  have hcases : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  have hval : ((0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1) ∧
      (2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3 := by decide
  obtain ⟨⟨v0, v1⟩, v2, v3⟩ := hval
  rcases hcases i with rfl | rfl | rfl | rfl <;> rcases hcases j with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; simp [v0, v1, v2, v3, pow_succ, Complex.ext_iff] at h4; done)
    | (exfalso; simp [v0, v1, v2, v3, pow_succ, Complex.ext_iff] at h4; linarith)

omit [ChartedSpace ℂ S] in
/-- The exchange of coordinates reverses the numbering of the four zeros. -/
theorem zeroPoint_swapChart (w : OpenPartialHomeomorph S ℂ) (r : ℝ) (j : ZMod 4) :
    zeroPoint (swapChart w) r (-j) =
      w.symm (((r / 8 : ℝ) : ℂ) * ((1 + Complex.I) / 2 * Complex.I ^ j.val)) := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  have hval : ((0 : ZMod 4).val = 0 ∧ (1 : ZMod 4).val = 1) ∧
      ((2 : ZMod 4).val = 2 ∧ (3 : ZMod 4).val = 3) ∧
      (-0 : ZMod 4) = 0 ∧ (-1 : ZMod 4) = 3 ∧ (-2 : ZMod 4) = 2 ∧ (-3 : ZMod 4) = 1 := by decide
  obtain ⟨⟨v0, v1⟩, ⟨v2, v3⟩, n0, n1, n2, n3⟩ := hval
  show w.symm (swapEquiv.symm _) = _
  congr 1
  rw [swapEquiv_symm_apply]
  rcases hcases with rfl | rfl | rfl | rfl <;> apply Complex.ext <;>
    simp [v0, v1, v2, v3, n0, n1, n2, n3, pow_succ]

variable [RiemannSurface S]

omit [RiemannSurface S] in
/-- The gradient of a function orthogonal to a vector is a non-zero multiple of its turn. -/
theorem exists_gradient_eq {k T : S → ℝ} (hk : IsConformalFactor k) {p : S} {v : ℂ} (hv : v ≠ 0)
    (hg : chartGradient T p ≠ 0) (h : (conj (chartGradient T p) * v).re = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ gradient k T p = c * (Complex.I * v) := by
  obtain ⟨c, hc⟩ := exists_eq_mul_I hv h
  refine ⟨k p * c, mul_ne_zero (hk.1 p).ne' fun h0 => hg (by simp [hc, h0]), ?_⟩
  rw [gradient, hc]
  push_cast
  ring

section Regions

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

open scoped Classical in
/-- **The quartic section.** -/
theorem exists_quarticSection {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b)
    (hsa : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    (hsb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b i (Circle.exp θ)) :
    ∃ (σ : S → ℂ) (Z : Finset S) (sgn : S → ℤ) (ψ : S → ℝ),
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (IND.quarticComponent σ φ) φ.source) ∧
      (∀ p, σ p = 0 ↔ p ∈ Z) ∧
      (∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sgn q * L.det) ∧
      (∀ i t, ∃ r : ℝ, 0 < r ∧ σ (a i t) = r * velocity (a i) t ^ 4) ∧
      Continuous ψ ∧
      (∀ i t, ∃ r : ℝ, 0 < r ∧
        σ (b i t) = r * velocity (b i) t ^ 4 * Complex.exp (ψ (b i t) * Complex.I)) ∧
      (∀ i j s t, a i s = b j t →
        ψ (b j t) = 2 * π - 4 * lineAngle (velocity (a i) s) (velocity (b j) t)) ∧
      ∀ R ∈ regions (range ∘ a) (range ∘ b),
        ∑ q ∈ Z with q ∈ R, sgn q = 4 * AlgebraicTopology.eulerCharacteristic ↥R -
          cornerCount (range ∘ a) (range ∘ b) R := by
  obtain ⟨k, hk⟩ := exists_conformalFactor (S := S)
  obtain ⟨Ua, Ta, Ha, hUa, haU, hTa, hzTa, hgTa, hvTa, hHa, hHa0, hzHa, hHTa⟩ :=
    exists_defining ha hsa
  obtain ⟨Ub, Tb, Hb, hUb, hbU, hTb, hzTb, hgTb, hvTb, hHb, hHb0, hzHb, hHTb⟩ :=
    exists_defining hb hsb
  obtain ⟨X, w₀, r₀, hXmem, -, hw₀, -, hcorner⟩ := exists_crossingCharts ha hb hab hUa hUb haU hbU
    hTa hTb hzTa hzTb hgTa hgTb hvTa hvTb
  set Ka : Set S := ⋃ i, range (a i) with hKa
  set Kb : Set S := ⋃ i, range (b i) with hKb
  have hKac : IsClosed Ka :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (ha.continuous i)).isClosed
  have hKbc : IsClosed Kb :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (hb.continuous i)).isClosed
  have hTa1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 Ta Ua := hTa.of_le (by simp)
  have hTb1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 Tb Ub := hTb.of_le (by simp)
  have hHa1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 Ha := hHa.of_le (by simp)
  have hHb1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 Hb := hHb.of_le (by simp)
  have hcoord : ∀ c ∈ X, ∀ x ∈ (swapChart (w₀ c)).source,
      ((swapChart (w₀ c) x).re = Ta x ∧ (swapChart (w₀ c) x).im = Tb x) ∧ x ∈ Ua ∧ x ∈ Ub := by
    intro c hc x hx
    obtain ⟨-, -, -, hsub, heq, -⟩ := hw₀ c hc
    have hxs : x ∈ (w₀ c).source := hx
    have h : swapChart (w₀ c) x = swapEquiv (w₀ c x) := rfl
    rw [h, swapEquiv_apply, heq x hxs]
    exact ⟨⟨by simp, by simp⟩, (hsub hxs).1, (hsub hxs).2⟩
  -- the height
  set g : S → ℝ := fun x => Ha x * Hb x with hg
  have hgK : ∀ x, g x = 0 ↔ x ∈ Ka ∪ Kb := fun x => by
    simp only [hg, mul_eq_zero, hzHa, hzHb, mem_union]
  set N : Set S := interior {x | x ∈ Ka ∪ Kb ∨ chartGradient g x ≠ 0} with hN
  have hKN : Ka ∪ Kb ⊆ N := by
    intro p hp
    rw [hN, mem_interior_iff_mem_nhds]
    show ∀ᶠ q in 𝓝 p, q ∈ Ka ∪ Kb ∨ chartGradient g q ≠ 0
    by_cases hpa : p ∈ Ka <;> by_cases hpb : p ∈ Kb
    · have hpX := (hXmem p).2 ⟨hpa, hpb⟩
      obtain ⟨hwm, hps, -, -, -, -⟩ := hw₀ p hpX
      have hev : ∀ᶠ q in 𝓝 p, q ∈ (swapChart (w₀ p)).source :=
        (swapChart (w₀ p)).open_source.mem_nhds hps
      filter_upwards [hev] with q hq
      obtain ⟨-, hqa, hqb⟩ := hcoord p hpX q hq
      have hgev : ∀ᶠ x in 𝓝 q, g x = Ta x ^ 2 * Tb x ^ 2 := by
        filter_upwards [hUa.mem_nhds hqa, hUb.mem_nhds hqb] with x hxa hxb
        simp only [hg, hHTa x hxa, hHTb x hxb]
      by_cases h : q ∈ Ka ∪ Kb
      · exact Or.inl h
      · rw [mem_union, not_or] at h
        exact Or.inr ((gradient_crossing hk (swapChart_mem hwm) (fun x hx => (hcoord p hpX x hx).1)
          hq hgev).2.2 (fun h0 => h.1 ((hzTa q hqa).1 h0)) fun h0 => h.2 ((hzTb q hqb).1 h0))
    · have hV : IsOpen (Ua ∩ Kbᶜ) := hUa.inter hKbc.isOpen_compl
      filter_upwards [eventually_gradient_edge (h := g) hk hV (hTa1.mono inter_subset_left)
        hHb1.contMDiffOn (fun q hq => by simp only [hg, hHTa q hq.1]) ⟨haU hpa, hpb⟩
        ((hzTa p (haU hpa)).2 hpa) (fun h => hpb ((hzHb p).1 h)) (hgTa p (haU hpa)),
        hV.mem_nhds ⟨haU hpa, hpb⟩] with q hq hqV
      by_cases h : q ∈ Ka
      · exact Or.inl (Or.inl h)
      · exact Or.inr (hq fun h0 => h ((hzTa q hqV.1).1 h0))
    · have hV : IsOpen (Ub ∩ Kaᶜ) := hUb.inter hKac.isOpen_compl
      filter_upwards [eventually_gradient_edge (h := g) hk hV (hTb1.mono inter_subset_left)
        hHa1.contMDiffOn (fun q hq => by simp only [hg, hHTb q hq.1]; ring) ⟨hbU hpb, hpa⟩
        ((hzTb p (hbU hpb)).2 hpb) (fun h => hpa ((hzHa p).1 h)) (hgTb p (hbU hpb)),
        hV.mem_nhds ⟨hbU hpb, hpa⟩] with q hq hqV
      by_cases h : q ∈ Kb
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hq fun h0 => h ((hzTb q hqV.1).1 h0))
    · exact absurd hp (by simp [hpa, hpb])
  obtain ⟨W, h, C, ψC, ε₁, ε₂, hW, hKW, hh, hhg, hh0, hhK, hCK, hcrit, hquad⟩ :=
    exists_height (g := g) (hHa.mul hHb) (fun x => mul_nonneg (hHa0 x) (hHb0 x)) hgK
      isOpen_interior hKN fun x hx hxK => (interior_subset hx).resolve_left hxK
  have hhg' : ∀ x ∈ W, h x = Ha x * Hb x := hhg
  -- the centres
  set n : S → ℤ := fun p => if ε₁ p * ε₂ p = 1 then 1 else -1 with hn
  have hn1 : ∀ p, n p = 1 ∨ n p = -1 := fun p => by
    simp only [hn]
    split_ifs <;> simp
  have hnε : ∀ p ∈ C, (n p : ℝ) = ε₁ p * ε₂ p := by
    intro p hp
    rcases (hquad p hp).2.2.2.1 with e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e <;>
      simp only [hn, e1, e2] <;> norm_num
  have hCX : ∀ c ∈ C, c ∉ X := fun c hc hcX => hCK c hc (Or.inl ((hXmem c).1 hcX).1)
  set ι : Finset S := X ∪ C with hι
  obtain ⟨O, hO, hOdisj⟩ := Set.Finite.t2_separation ι.finite_toSet
  set Wc : S → OpenPartialHomeomorph S ℂ := fun c => if c ∈ X then swapChart (w₀ c) else ψC c
    with hWc
  set Ω : S → Set S := fun c => if c ∈ X then O c ∩ W else O c ∩ (Ka ∪ Kb)ᶜ with hΩ
  have hWcmem : ∀ c ∈ ι, c ∈ (Wc c).source ∧ Wc c c = 0 ∧ Ω c ∈ 𝓝 c := by
    intro c hc
    rcases Finset.mem_union.1 hc with hcX | hcC
    · obtain ⟨-, hcs, hc0, -, -, -⟩ := hw₀ c hcX
      simp only [hWc, hΩ, if_pos hcX]
      refine ⟨hcs, ?_, ((hO c).2.inter hW).mem_nhds ⟨(hO c).1, hKW (Or.inl ((hXmem c).1 hcX).1)⟩⟩
      show swapEquiv (w₀ c c) = 0
      rw [hc0, map_zero]
    · simp only [hWc, hΩ, if_neg (hCX c hcC)]
      exact ⟨(hquad c hcC).2.1, (hquad c hcC).2.2.1,
        ((hO c).2.inter (hKac.union hKbc).isOpen_compl).mem_nhds ⟨(hO c).1, hCK c hcC⟩⟩
  have hevr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧
      (∀ c ∈ ι, closedBall 0 r ⊆ (Wc c).target ∧ chartDisc (Wc c) r ⊆ Ω c) ∧
      ∀ c ∈ X, r < r₀ c := by
    refine eventually_mem_nhdsWithin.and ((ι.eventually_all.2 fun c hc =>
      eventually_chartDisc_subset (hWcmem c hc).1 (hWcmem c hc).2.1 (hWcmem c hc).2.2).and
      (X.eventually_all.2 fun c hc => ?_))
    obtain ⟨-, -, -, -, -, hr, -⟩ := hw₀ c hc
    exact mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)
  obtain ⟨ρ, hρ, hball, hρX⟩ := hevr.exists
  set D : S → Set S := fun c => chartDisc (Wc c) ρ with hD
  have hcD : ∀ c ∈ ι, c ∈ D c := fun c hc =>
    ⟨(hWcmem c hc).1, by simp [(hWcmem c hc).2.1, hρ]⟩
  have hDO : ∀ c ∈ ι, D c ⊆ O c := fun c hc x hx => by
    have := (hball c hc).2 hx
    simp only [hΩ] at this
    split_ifs at this <;> exact this.1
  have hd : ∀ c ∈ ι, ∀ c' ∈ ι, c ≠ c' → Disjoint (D c) (D c') := fun c hc c' hc' hne =>
    (hOdisj hc hc' hne).mono (hDO c hc) (hDO c' hc')
  have hDX : ∀ c ∈ X, ∀ x ∈ D c, x ∈ (swapChart (w₀ c)).source ∧ x ∈ W := by
    intro c hc x hx
    have h1 := (hball c (Finset.mem_union_left _ hc)).2 hx
    simp only [hΩ, if_pos hc] at h1
    simp only [hD, chartDisc, hWc, if_pos hc] at hx
    exact ⟨hx.1, h1.2⟩
  have hDC : ∀ c ∈ C, ∀ x ∈ D c, x ∉ Ka ∪ Kb := by
    intro c hc x hx
    have h1 := (hball c (Finset.mem_union_right _ hc)).2 hx
    simp only [hΩ, if_neg (hCX c hc)] at h1
    exact h1.2
  -- the section of the height
  set P : S → ℂ := heightSection k h Ta Tb Ha Hb Ka Kb with hP
  have hPa : ∀ x ∈ Ka, P x = ((16 * Hb x ^ 2 : ℝ) : ℂ) * gradient k Ta x ^ 4 := fun x hx => by
    simp [hP, heightSection, hx]
  have hPb : ∀ x ∉ Ka, x ∈ Kb → P x = ((16 * Ha x ^ 2 : ℝ) : ℂ) * gradient k Tb x ^ 4 :=
    fun x hx hx' => by simp [hP, heightSection, hx, hx']
  have hP0 : ∀ x ∉ Ka, x ∉ Kb → P x = (((h x ^ 2)⁻¹ : ℝ) : ℂ) * gradient k h x ^ 4 :=
    fun x hx hx' => by simp [hP, heightSection, hx, hx']
  have hpos : ∀ x ∉ Ka ∪ Kb, 0 < h x := fun x hx =>
    (hh0 x).lt_of_ne fun h0 => hx ((hhK x).1 h0.symm)
  set sW : S → ℤ := fun c => if c ∈ X then -1 else n c with hsW
  set mW : S → S → ℝ := fun c => if c ∈ X then fun _ => 16 else fun q => (h q ^ 2)⁻¹ with hmW
  set AW : S → S → ℂ := fun c => if c ∈ X then gradient k Tb else
    fun q => ((2 * ε₁ c : ℝ) : ℂ) * gradient k (fun x => (ψC c x).re) q with hAW
  set BW : S → S → ℂ := fun c => if c ∈ X then gradient k Ta else
    fun q => ((2 * ε₂ c : ℝ) : ℂ) * gradient k (fun x => (ψC c x).im) q with hBW
  have hcentre : ∀ c, ∃ e : ℝ, c ∈ ι →
      IsLinearCentre P c (Wc c) ρ e (sW c) (mW c) (AW c) (BW c) := by
    intro c
    by_cases hc : c ∈ ι
    swap
    · exact ⟨0, fun h' => absurd h' hc⟩
    rcases Finset.mem_union.1 hc with hcX | hcC
    · obtain ⟨hwm, hcs, -, -, -, -⟩ := hw₀ c hcX
      have hb0 := (hball c hc).1
      have hc0 := (hWcmem c hc).2.1
      have hDq := hDX c hcX
      simp only [hD, hWc, if_pos hcX] at hb0 hc0 hDq
      have hsub : ∀ q ∈ chartDisc (swapChart (w₀ c)) ρ, q ∈ Ua ∧ q ∈ Ub ∧ q ∈ W := fun q hq =>
        ⟨(hcoord c hcX q hq.1).2.1, (hcoord c hcX q hq.1).2.2, (hDq q hq).2⟩
      obtain ⟨e, he⟩ := exists_centre_crossing (k := k) (h := h) (P := P) (c := c) hk
        (swapChart_mem hwm) hcs hc0 hρ hb0 (fun x hx => (hcoord c hcX x hx).1)
        (fun q hq => by
          obtain ⟨hqa, hqb, hqW⟩ := hsub q hq
          rw [hhg' q hqW, hHTa q hqa, hHTb q hqb])
        (fun q hq h1 _ => by
          obtain ⟨hqa, hqb, -⟩ := hsub q hq
          rw [hPa q ((hzTa q hqa).1 h1), hHTb q hqb])
        (fun q hq h1 h2 => by
          obtain ⟨hqa, hqb, -⟩ := hsub q hq
          rw [hPb q (fun hK => h2 ((hzTa q hqa).2 hK)) ((hzTb q hqb).1 h1), hHTa q hqa])
        (fun q hq h1 h2 => by
          obtain ⟨hqa, hqb, -⟩ := hsub q hq
          rw [hP0 q (fun hK => h1 ((hzTa q hqa).2 hK)) fun hK => h2 ((hzTb q hqb).2 hK)])
      exact ⟨e, fun _ => by simpa only [hWc, hsW, hmW, hAW, hBW, if_pos hcX] using he⟩
    · have hb0 := (hball c hc).1
      have hDq := hDC c hcC
      simp only [hD, hWc, if_neg (hCX c hcC)] at hb0 hDq
      obtain ⟨e, he⟩ := exists_centre_critical (k := k) (P := P) hk (hquad c hcC) (hnε c hcC) hρ
        hb0 hh.continuous.continuousOn (fun q hq => hpos q (hDq q hq)) fun q hq =>
          hP0 q (fun hK => hDq q hq (Or.inl hK)) fun hK => hDq q hq (Or.inr hK)
      exact ⟨e, fun _ => by simpa only [hWc, hsW, hmW, hAW, hBW, if_neg (hCX c hcC)] using he⟩
  choose e he using hcentre
  have hιK : ∀ x, x ∈ Ka → x ∈ Kb → x ∈ ι := fun x h1 h2 =>
    Finset.mem_union_left _ ((hXmem x).2 ⟨h1, h2⟩)
  have hPq : IsQuartic P (↑ι)ᶜ := isQuartic_of_forall_exists fun x hx => by
    by_cases hxa : x ∈ Ka
    · have hV : IsOpen (W ∩ Ua ∩ Kbᶜ) := (hW.inter hUa).inter hKbc.isOpen_compl
      refine ⟨_, hV, ⟨⟨hKW (Or.inl hxa), haU hxa⟩, fun hxb => hx (hιK x hxa hxb)⟩,
        isQuartic_edge (h := h) hk hV (hTa1.mono fun q hq => hq.1.2) hHb1.contMDiffOn
          (fun q hq => by rw [hhg' q hq.1.1, hHTa q hq.1.2]) (fun q hq h0 => hq.2 ((hzHb q).1 h0))
          (fun q hq h0 => hPa q ((hzTa q hq.1.2).1 h0))
          fun q hq h0 => hP0 q (fun hK => h0 ((hzTa q hq.1.2).2 hK)) hq.2⟩
    · by_cases hxb : x ∈ Kb
      · have hV : IsOpen (W ∩ Ub ∩ Kaᶜ) := (hW.inter hUb).inter hKac.isOpen_compl
        refine ⟨_, hV, ⟨⟨hKW (Or.inr hxb), hbU hxb⟩, hxa⟩,
          isQuartic_edge (h := h) hk hV (hTb1.mono fun q hq => hq.1.2) hHa1.contMDiffOn
            (fun q hq => by rw [hhg' q hq.1.1, hHTb q hq.1.2]; ring)
            (fun q hq h0 => hq.2 ((hzHa q).1 h0))
            (fun q hq h0 => hPb q hq.2 ((hzTb q hq.1.2).1 h0))
            fun q hq h0 => hP0 q hq.2 fun hK => h0 ((hzTb q hq.1.2).2 hK)⟩
      · have hV : IsOpen (Ka ∪ Kb)ᶜ := (hKac.union hKbc).isOpen_compl
        have hinv : ContinuousOn (fun q => (h q ^ 2)⁻¹) (Ka ∪ Kb)ᶜ :=
          (hh.continuous.continuousOn.pow 2).inv₀ fun q hq => pow_ne_zero 2 (hpos q hq).ne'
        refine ⟨_, hV, fun hx' => hx'.elim hxa hxb, IsQuartic.congr
          ((isField_gradient hk hV ((hh.of_le (by simp)).contMDiffOn)).quartic hinv) fun q hq =>
            hP0 q (fun hK => hq (Or.inl hK)) fun hK => hq (Or.inr hK)⟩
  have hgrad0 : ∀ {T : S → ℝ} {p : S}, chartGradient T p ≠ 0 → gradient k T p ≠ 0 :=
    fun {T} {p} h' => mul_ne_zero (Complex.ofReal_ne_zero.2 (hk.1 p).ne') h'
  have hPne : ∀ x ∉ ι, P x ≠ 0 := by
    intro x hx
    by_cases hxa : x ∈ Ka
    · have : Hb x ≠ 0 := fun h0 => hx (hιK x hxa ((hzHb x).1 h0))
      rw [hPa x hxa]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
        (pow_ne_zero 4 (hgrad0 (hgTa x (haU hxa))))
    by_cases hxb : x ∈ Kb
    · have : Ha x ≠ 0 := fun h0 => hxa ((hzHa x).1 h0)
      rw [hPb x hxa hxb]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity))
        (pow_ne_zero 4 (hgrad0 (hgTb x (hbU hxb))))
    have hxK : x ∉ Ka ∪ Kb := fun h' => h'.elim hxa hxb
    have := hpos x hxK
    rw [hP0 x hxa hxb]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (pow_ne_zero 4
      (hgrad0 fun h0 => hx (Finset.mem_union_right _ ((hcrit x hxK).1 h0))))
  obtain ⟨σ, hσc, hσin, hσout, hσ0, hσd⟩ := exists_repair hPq hPne (w := Wc) (r := fun _ => ρ)
    (e := e) (s := sW) (m := mW) (A := AW) (B := BW) (fun c hc => he c hc) hd
  obtain ⟨ψ, hψc, hψin, hψout⟩ := exists_phase (P := P) (X := X) (w := Wc) (r := fun _ => ρ)
    (e := e) (s := sW) (m := mW) (A := AW) (B := BW)
    (fun c hc => he c (Finset.mem_union_left _ hc))
    (fun c hc c' hc' => hd c (Finset.mem_union_left _ hc) c' (Finset.mem_union_left _ hc'))
  -- the zeros and their signs
  set zp : S × ZMod 4 → S := fun x => zeroPoint (Wc x.1) ρ x.2 with hzp
  have hzmem : ∀ c ∈ ι, ∀ j, zp (c, j) ∈ D c := fun c hc j =>
    (zeroPoint_mem hρ (hball c hc).1 j).1
  set Z : Finset S := (ι ×ˢ (Finset.univ : Finset (ZMod 4))).image zp with hZ
  set sgn : S → ℤ := fun q => if h : ∃ c ∈ ι, q ∈ D c then sW h.choose else 0 with hsgn
  have hsgnz : ∀ c ∈ ι, ∀ j, sgn (zp (c, j)) = sW c := by
    intro c hc j
    have h' : ∃ c' ∈ ι, zp (c, j) ∈ D c' := ⟨c, hc, hzmem c hc j⟩
    simp only [hsgn, dif_pos h']
    congr 1
    by_contra hne
    exact disjoint_left.1 (hd _ h'.choose_spec.1 c hc hne) h'.choose_spec.2 (hzmem c hc j)
  have hzinj : ∀ x ∈ ι ×ˢ (Finset.univ : Finset (ZMod 4)),
      ∀ y ∈ ι ×ˢ (Finset.univ : Finset (ZMod 4)), zp x = zp y → x = y := by
    rintro ⟨c, j⟩ hx ⟨c', j'⟩ hy hxy
    obtain rfl : c = c' := by
      by_contra hne
      exact disjoint_left.1 (hd c (Finset.mem_product.1 hx).1 c' (Finset.mem_product.1 hy).1 hne)
        (hzmem c (Finset.mem_product.1 hx).1 j) (hxy ▸ hzmem c' (Finset.mem_product.1 hy).1 j')
    exact Prod.ext rfl
      (zeroPoint_injective hρ (hball c (Finset.mem_product.1 hx).1).1 hxy)
  have hXsw : ∀ c ∈ X, ∀ x ∈ D c, (Wc c x).re = Ta x ∧ (Wc c x).im = Tb x ∧ x ∈ Ua ∧ x ∈ Ub := by
    intro c hc x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcoord c hc x (hDX c hc x hx).1
    simp only [hWc, if_pos hc]
    exact ⟨h1, h2, h3⟩
  have hcut : ∀ c ∈ ι, cutOff ρ (Wc c c) = 1 := fun c hc =>
    cutOff_eq_one hρ (by simp [(hWcmem c hc).2.1]; linarith)
  refine ⟨σ, Z, sgn, ψ, ?_, fun p => ?_, fun q hq => ?_, fun i t => ?_, hψc, fun i t => ?_,
    fun i j s t hst => ?_, fun R hR => ?_⟩
  · exact fun φ hφ => (hσc φ hφ).mono fun x hx => ⟨hx, mem_univ x⟩
  · rw [hσ0 p, hZ, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, j, rfl⟩
      exact ⟨(c, j), Finset.mem_product.2 ⟨hc, Finset.mem_univ j⟩, rfl⟩
    · rintro ⟨⟨c, j⟩, hcj, rfl⟩
      exact ⟨c, (Finset.mem_product.1 hcj).1, j, rfl⟩
  · obtain ⟨⟨c, j⟩, hcj, rfl⟩ := Finset.mem_image.1 hq
    have hc := (Finset.mem_product.1 hcj).1
    rw [hsgnz c hc j]
    refine ⟨?_, hσd c hc j _ rfl⟩
    simp only [hsW]
    split_ifs
    exacts [Or.inr rfl, hn1 c]
  · -- along the first family
    set p := a i t with hp
    have hpa : p ∈ Ka := mem_iUnion.2 ⟨i, mem_range_self t⟩
    obtain ⟨c', hc'0, hc'⟩ := exists_gradient_eq hk (ha.velocity_ne_zero i t) (hgTa p (haU hpa))
      (hvTa i t)
    by_cases hpD : ∃ c ∈ ι, p ∈ D c
    · obtain ⟨c, hc, hpc⟩ := hpD
      have hcX : c ∈ X := by
        rcases Finset.mem_union.1 hc with h' | h'
        exacts [h', absurd (Or.inl hpa) (hDC c h' p hpc)]
      obtain ⟨hre, -, hpUa, -⟩ := hXsw c hcX p hpc
      obtain ⟨l, hl, hloc⟩ := exists_localForm_of_re_eq_zero (e := e c) (r := ρ) (δ := ρ / 8)
        (z := Wc c p) (A := AW c p) (B := BW c p) hρ (by linarith)
        (hre.trans ((hzTa p hpUa).2 hpa))
      refine ⟨16 * l * c' ^ 4, by positivity, ?_⟩
      rw [hσin c hc p hpc, hloc]
      simp only [hmW, hBW, if_pos hcX, hc']
      push_cast
      rw [mul_pow, mul_pow, Complex.I_pow_four]
      ring
    · push Not at hpD
      have hpb : p ∉ Kb := fun hb' => hpD p (hιK p hpa hb') (hcD p (hιK p hpa hb'))
      have : Hb p ≠ 0 := fun h0 => hpb ((hzHb p).1 h0)
      refine ⟨16 * Hb p ^ 2 * c' ^ 4, by positivity, ?_⟩
      rw [hσout p hpD, hPa p hpa, hc']
      push_cast
      rw [mul_pow, mul_pow, Complex.I_pow_four]
      ring
  · -- along the second family
    set p := b i t with hp
    have hpb : p ∈ Kb := mem_iUnion.2 ⟨i, mem_range_self t⟩
    obtain ⟨c', hc'0, hc'⟩ := exists_gradient_eq hk (hb.velocity_ne_zero i t) (hgTb p (hbU hpb))
      (hvTb i t)
    by_cases hpD : ∃ c ∈ ι, p ∈ D c
    · obtain ⟨c, hc, hpc⟩ := hpD
      have hcX : c ∈ X := by
        rcases Finset.mem_union.1 hc with h' | h'
        exacts [h', absurd (Or.inr hpb) (hDC c h' p hpc)]
      obtain ⟨-, him, -, hpUb⟩ := hXsw c hcX p hpc
      have hE := (he c hc).sign
      obtain ⟨l, hl, hloc⟩ := exists_localForm_of_im_eq_zero (e := e c) (r := ρ) (δ := ρ / 8)
        (z := Wc c p) (A := AW c p) (B := BW c p) hE hρ (by linarith)
        (him.trans ((hzTb p hpUb).2 hpb))
      obtain ⟨hzre, hψp⟩ := hψin c hcX p hpc
      set z := turned (e c) (cutOff ρ (Wc c p)) (AW c p) (BW c p) / AW c p with hz
      have hz0 : z ≠ 0 := fun h0 => by simp [h0] at hzre
      have hA : AW c p ≠ 0 := fun h0 => hz0 (by simp [hz, h0])
      have hz4 : z ^ 4 = ((‖z‖ ^ 4 : ℝ) : ℂ) * Complex.exp (ψ p * Complex.I) := by
        conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
        rw [hψp]
        push_cast
        congr 2
        ring
      refine ⟨16 * l * ‖z‖ ^ 4 * c' ^ 4, ?_, ?_⟩
      · have := norm_pos_iff.2 hz0
        positivity
      · rw [hσin c hc p hpc, hloc]
        rw [show turned (e c) (cutOff ρ (Wc c p)) (AW c p) (BW c p) = z * AW c p by
          rw [hz, div_mul_cancel₀ _ hA], mul_pow z, hz4]
        simp only [hmW, hAW, if_pos hcX, hc']
        push_cast
        rw [mul_pow, mul_pow, Complex.I_pow_four]
        ring
    · push Not at hpD
      have hpa : p ∉ Ka := fun ha' => hpD p (hιK p ha' hpb) (hcD p (hιK p ha' hpb))
      have : Ha p ≠ 0 := fun h0 => hpa ((hzHa p).1 h0)
      refine ⟨16 * Ha p ^ 2 * c' ^ 4, by positivity, ?_⟩
      rw [hψout p fun c hc => hpD c (Finset.mem_union_left _ hc), hσout p hpD, hPb p hpa hpb, hc']
      simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      push_cast
      rw [mul_pow, mul_pow, Complex.I_pow_four]
      ring
  · -- at a crossing
    set p := b j t with hp
    have hpb : p ∈ Kb := mem_iUnion.2 ⟨j, mem_range_self t⟩
    have hpa : p ∈ Ka := mem_iUnion.2 ⟨i, hst ▸ mem_range_self s⟩
    have hpX : p ∈ X := (hXmem p).2 ⟨hpa, hpb⟩
    have hpι : p ∈ ι := Finset.mem_union_left _ hpX
    have hva : (conj (chartGradient Ta p) * velocity (a i) s).re = 0 := hst ▸ hvTa i s
    obtain ⟨ca, hca0, hca⟩ := exists_gradient_eq hk (ha.velocity_ne_zero i s) (hgTa p (haU hpa)) hva
    obtain ⟨cb, hcb0, hcb⟩ := exists_gradient_eq hk (hb.velocity_ne_zero j t) (hgTb p (hbU hpb))
      (hvTb j t)
    obtain ⟨hzre, hψp⟩ := hψin p hpX p (hcD p hpι)
    rw [hψp]
    refine four_mul_arg (c := e p * ca / cb) (hab i j s t hst) ?_ hzre
    simp only [hcut p hpι, turned, hAW, hBW, if_pos hpX, hca, hcb]
    have h1 : velocity (b j) t ≠ 0 := hb.velocity_ne_zero j t
    have h2 : (cb : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcb0
    push_cast
    field_simp
    ring
  · -- in a region
    have hreg := fun {q : S} (hq : q ∈ offCurves (range ∘ a) (range ∘ b)) =>
      IND.mem_region_iff hR hq
    have hoff : ∀ c ∈ C, ∀ q ∈ D c, q ∈ offCurves (range ∘ a) (range ∘ b) := fun c hc q hq =>
      hDC c hc q hq
    have hCR : ∀ c ∈ C, ∀ j, zp (c, j) ∈ R ↔ c ∈ R := by
      intro c hc j
      have hcι : c ∈ ι := Finset.mem_union_right _ hc
      have hpre : IsPreconnected (D c) :=
        isPreconnected_chartDisc (ball_subset_closedBall.trans (hball c hcι).1)
      rw [hreg (hoff c hc _ (hzmem c hcι j)), hreg (hoff c hc _ (hcD c hcι))]
      exact Eq.congr_left (connectedComponentIn_eq
        (hpre.subset_connectedComponentIn (hzmem c hcι j) (hoff c hc) (hcD c hcι)))
    have hcount := eulerCharacteristic_region (A := range ∘ a) (B := range ∘ b) hh hh0 hhK hcrit
      hquad hnε hR
    have hcor : cornerCount (range ∘ a) (range ∘ b) R =
        ((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x => zp x ∈ R).card := by
      rw [hcorner R hR (ρ / 8) (by linarith) fun c hc => by linarith [hρX c hc]]
      refine Finset.card_nbij' (fun x => (x.1, -x.2)) (fun x => (x.1, -x.2)) (fun x hx => ?_)
        (fun x hx => ?_) (fun x _ => by simp) (fun x _ => by simp)
      all_goals
        simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_product, Finset.mem_univ,
          and_true] at hx ⊢
        simp only [hzp, hWc, if_pos hx.1, zeroPoint_swapChart] at hx ⊢
        first
        | exact hx
        | (rw [← zeroPoint_swapChart, neg_neg]; exact hx)
    have hdis : Disjoint (X ×ˢ (Finset.univ : Finset (ZMod 4))) (C ×ˢ Finset.univ) :=
      Finset.disjoint_left.2 fun x hx hx' =>
        hCX x.1 (Finset.mem_product.1 hx').1 (Finset.mem_product.1 hx).1
    have hsumX : ∑ x ∈ X ×ˢ (Finset.univ : Finset (ZMod 4)) with zp x ∈ R, sgn (zp x) =
        -(((X ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x => zp x ∈ R).card : ℤ) := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun x hx => ?_]
      · simp
      · have := (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1
        rw [hsgnz x.1 (Finset.mem_union_left _ this)]
        simp [hsW, this]
    have hsumC : ∑ x ∈ C ×ˢ (Finset.univ : Finset (ZMod 4)) with zp x ∈ R, sgn (zp x) =
        4 * ∑ c ∈ C with c ∈ R, n c := by
      rw [show ((C ×ˢ (Finset.univ : Finset (ZMod 4))).filter fun x => zp x ∈ R) =
        (C.filter (· ∈ R)) ×ˢ Finset.univ from Finset.ext fun x => ?_, Finset.sum_product,
        Finset.mul_sum]
      · refine Finset.sum_congr rfl fun c hc => ?_
        have hcC := (Finset.mem_filter.1 hc).1
        simp [hsgnz c (Finset.mem_union_right _ hcC), hsW, hCX c hcC]
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
        exact ⟨fun h' => ⟨h'.1, (hCR x.1 h'.1 x.2).1 h'.2⟩,
          fun h' => ⟨h'.1, (hCR x.1 h'.1 x.2).2 h'.2⟩⟩
    rw [hZ, Finset.filter_image, Finset.sum_image fun x hx y hy =>
        hzinj x (Finset.mem_filter.1 hx).1 y (Finset.mem_filter.1 hy).1,
      hι, Finset.union_product, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdis), hsumX, hsumC, hcount, hcor]
    ring

end Regions

end RegionIndex

end FloerAnalysis

end
