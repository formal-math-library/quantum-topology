/-
The index formula for domains from a quartic section.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.IND.FieldWinding
import Canon.Lemmas.FloerAnalysis.IND.MaslovSplit
import Canon.Lemmas.FloerAnalysis.IND.PairDegree
import Canon.Lemmas.FloerAnalysis.IND.Quarters

/-!
# The index formula

For two crossing families of smooth circles on a Riemann surface, the Maslov index of a
class of Whitney discs is the Euler measure plus the two point measures of its domain.  The
Maslov index of a disc is the winding of the self-incidence plus that of a transverse field, with
the turns at the ends; the self-incidence winds the domain at the pushed points of the ends, the
field winds a quarter of the signed zeros of a quartic section, which are the Euler measure, and
the turns cancel in the sum.

## Main results

* `FloerAnalysis.IND.pointMeasure_mk`: the point measure at a tuple.
* `FloerAnalysis.IND.index_eq_sum_of_section`: the index from the zeros of any such section.
* `FloerAnalysis.IND.index_formula_of_section`: the formula, given the quartic section.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology Real ComplexConjugate

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The point measure at the tuple of the points `p k` is the sum of those at the points. -/
theorem pointMeasure_mk (a b : Fin d → Set S) (f : S → ℤ) (p : Fin d → S) :
    pointMeasure a b f (mk p) = ∑ k, pointMeasureAt a b f (p k) := by
  rw [pointMeasure, points_mk]
  simp [Finset.sum, Function.comp_def]

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- The zeros of a section that is a multiple of the velocities along the curves lie off them. -/
theorem zeros_subset_offCurves (ha : IsCurveFamily a) (hb : IsCurveFamily b) {σ : S → ℂ}
    {Z : Finset S} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (a k t) = r * velocity (a k) t ^ 4) {ψ : S → ℝ}
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (b k t) = r * velocity (b k) t ^ 4 * Complex.exp (ψ (b k t) * Complex.I)) :
    ↑Z ⊆ offCurves (range ∘ a) (range ∘ b) := by
  rintro q hq (h | h)
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨r, hr, e⟩ := hσa k t
    rw [(hzero _).2 hq] at e
    exact mul_ne_zero (by exact_mod_cast hr.ne') (pow_ne_zero _ (ha.velocity_ne_zero k t)) e.symm
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 h
    obtain ⟨r, hr, e⟩ := hσb k t
    rw [(hzero _).2 hq] at e
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hr.ne')
      (pow_ne_zero _ (hb.velocity_ne_zero k t))) (Complex.exp_ne_zero _) e.symm

/-- For any section of the fourth power of the tangent lines with simple zeros off the curves,
along the first family positive on the tangent lines and along the second turned by a phase that
is fixed at the crossings, the index of a class is a quarter of the signed sum of its domain over
the zeros, plus the two point measures. -/
theorem index_eq_sum_of_section (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (a k t) = r * velocity (a k) t ^ 4)
    {ψ : S → ℝ} (hψ : ∀ k, Continuous fun t => ψ (b k t))
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (b k t) = r * velocity (b k) t ^ 4 * Complex.exp (ψ (b k t) * Complex.I))
    (hψX : ∀ i j s t, a i s = b j t →
      ψ (b j t) = 2 * π - 4 * lineAngle (velocity (a i) s) (velocity (b j) t))
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    (μ : ℚ) = ((∑ q ∈ Z, sgn q * f q : ℤ) : ℚ) / 4 + pointMeasure (range ∘ a) (range ∘ b) f x +
      pointMeasure (range ∘ a) (range ∘ b) f y := by
  obtain ⟨u, hu, rfl, hμu⟩ := hμ
  obtain ⟨⟨px, hpxa, rfl⟩, hxb⟩ := hx
  obtain ⟨⟨py, hpya, rfl⟩, hyb⟩ := hy
  have hwind : ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → HasWindingAt w u (f w) :=
    fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb
  obtain ⟨V, hV, hVK, hVa, hVb⟩ := exists_transverse_hasCompactSupport ha hb hab
    (sa := fun _ => 1) (sb := fun _ => 1) (fun _ => one_ne_zero) fun _ => one_ne_zero
  have hVa' : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0 := fun k t => by
    have := hVa k t; simp only [one_mul] at this; exact this.ne'
  have hVb' : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0 := fun k t => by
    have := hVb k t; simp only [one_mul] at this; exact this.ne'
  obtain ⟨Φ, hΦ⟩ := exists_push_of_hasCompactSupport hV hVK
  obtain ⟨FR, FH, sR, sH, nR, nH, ⟨hR, hRg, hFR, hnR⟩, hH, hHg, hFH, hnH⟩ :=
    exists_windings ha hb hV (fun k t => hVa.ne_zero k t) (fun k t => hVb.ne_zero k t) hu
  have hμeq : μ = nR + nH + ∑ k, Index.turnTerm a b V (py k) - ∑ k, Index.turnTerm a b V (px k) :=
    maslovIndex_eq ha hb hab hV hVa' hVb' hu hμu rfl rfl hR hRg hFR hH hHg hFH hnR hnH
  have hZ := zeros_subset_offCurves ha hb hzero hσa hσb
  have hfZ : ∀ q ∈ Z, HasWindingAt q u (f q) := fun q hq => by
    have h := hZ hq
    simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists] at h
    exact hwind q h.1 h.2
  have hN := congrArg (Int.cast : ℤ → ℚ) (four_mul_winding_field ha hb hab hV hVa' hVb' hu rfl rfl
    hH hHg hFH hnH hσ hzero hsgn hσa hψ hσb hψX hfZ)
  rw [Int.cast_sub] at hN
  have hglue : IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
      (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR :=
    ⟨sR, fun φ c hc h => hR φ c hc h.1, fun φ ψ c hc h h' => hRg φ ψ c hc h.1 h'.1,
      fun φ c hc h => hFR φ c hc h.1⟩
  obtain ⟨ε, hε, hD⟩ := exists_hasWinding_selfIncidence hΦ ha hb hVa hVb hu rfl rfl
    (fun w hwa hwb => hwind w (fun k ⟨t, ht⟩ => hwa k t ht) fun k ⟨t, ht⟩ => hwb k t ht) hglue
  have hD' : ∀ s : ℝ, 0 < |s| → |s| < ε →
      nR = ∑ k, f (Φ s (px k)) + ∑ k, f (Φ (-s) (py k)) := fun s hs hs' =>
    hnR.unique (hD s (abs_pos.1 hs) hs')
  obtain ⟨ε', hε', hQ⟩ := Metric.mem_nhdsWithin_iff.1
    (Index.eventually_sum_push_average ha hb hab ⟨⟨px, hpxa, rfl⟩, hxb⟩ ⟨⟨py, hpya, rfl⟩, hyb⟩ hf
      hVa' hVb' hΦ (px := px) (py := py) rfl rfl)
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s < min ε ε' := exists_between (lt_min hε hε')
  have habs : |s| = s := abs_of_pos hs0
  have h₁ := hD' s (habs.symm ▸ hs0) (habs.symm ▸ hs.trans_le (min_le_left _ _))
  have h₂ := hD' (-s) (by rwa [abs_neg, habs])
    (by rw [abs_neg, habs]; exact hs.trans_le (min_le_left _ _))
  have h₃ := hQ ⟨show s ∈ Metric.ball 0 ε' from mem_ball_zero_iff.2
    (((Real.norm_eq_abs s).trans habs).trans_lt (hs.trans_le (min_le_right _ _))), hs0⟩
  simp only [mem_ofPred_eq] at h₃
  rw [neg_neg] at h₂
  simp only [Finset.sum_add_distrib] at h₃
  have h₄ : (μ : ℚ) = (nR : ℚ) + nH + ((∑ k, Index.turnTerm a b V (py k) : ℤ) : ℚ) -
      ((∑ k, Index.turnTerm a b V (px k) : ℤ) : ℚ) := by exact_mod_cast hμeq
  have h₅ := congrArg (Int.cast : ℤ → ℚ) (show 2 * nR =
    ∑ k, f (Φ s (px k)) + ∑ k, f (Φ (-s) (px k)) +
      (∑ k, f (Φ s (py k)) + ∑ k, f (Φ (-s) (py k))) by omega)
  push_cast at h₃ h₄ h₅ hN ⊢
  linarith

open scoped Classical in
/-- **The index formula** for crossing families of circles, given a section of the fourth power of
the tangent lines with simple zeros off the curves that sum on every region to four times its
Euler characteristic less its corners, along the first family positive on the tangent lines and
along the second turned by a phase that is fixed at the crossings. -/
theorem index_formula_of_section (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (a k t) = r * velocity (a k) t ^ 4)
    {ψ : S → ℝ} (hψ : ∀ k, Continuous fun t => ψ (b k t))
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧
      σ (b k t) = r * velocity (b k) t ^ 4 * Complex.exp (ψ (b k t) * Complex.I))
    (hψX : ∀ i j s t, a i s = b j t →
      ψ (b j t) = 2 * π - 4 * lineAngle (velocity (a i) s) (velocity (b j) t))
    (hsum : ∀ R ∈ regions (range ∘ a) (range ∘ b),
      ∑ q ∈ Z with q ∈ R, sgn q = 4 * AlgebraicTopology.eulerCharacteristic ↥R -
        cornerCount (range ∘ a) (range ∘ b) R)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) :
    (μ : ℚ) = eulerMeasure (range ∘ a) (range ∘ b) f + pointMeasure (range ∘ a) (range ∘ b) f x +
      pointMeasure (range ∘ a) (range ∘ b) f y := by
  have hZ := zeros_subset_offCurves ha hb hzero hσa hσb
  have hreg : ∀ R ∈ regions (range ∘ a) (range ∘ b), ∀ s ∈ R,
      f s = regionValue f R := fun R hR s hs => hf.eqOn_region
    (fun k => (isCompact_range (ha.continuous k)).isClosed)
    (fun k => (isCompact_range (hb.continuous k)).isClosed) hR hs
  rw [index_eq_sum_of_section ha hb hab hσ hzero hsgn hσa hψ hσb hψX hx hy hμ hf,
    sum_mul_eq_four_mul_eulerMeasure hreg hZ hsum]
  ring

end IND

end FloerAnalysis
