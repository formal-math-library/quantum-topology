/-
Flow lines of a disjoint union of bordisms, and the feet of the saddle of the pair of pants.
-/
import Canon.Lemmas.Bordism.FlowLine
import Canon.Lemmas.Bordism.MorseFeet
import Canon.Bordism.TwoDim
import Canon.Bordism.DisjointUnion

/-!
# Flow lines in a disjoint union and the feet of the saddle of the pair of pants

A flow line of a gradient-like field on a disjoint union of two bordisms stays in one summand,
and so does the domain of a Morse chart.  For the disjoint union of a bordism with the pair of
pants, carrying an adapted Morse function whose only critical point on the pants is a saddle,
the flow lines that end on the two arcs of the bottom edge of the slab of the saddle start on
the two different incoming circles of the pants.

## Main results

* `BordismB.FlowsTo.mem_range_inr_iff`: a flow line of a disjoint union stays in one summand.
* `BordismB.IsMorseChart.source_subset_range_inr`: the domain of a Morse chart around a point of
  the second summand lies in the second summand.
* `BordismB.IsMorseChart.exists_eq_inr_of_flowsTo`: a flow line from the incoming end to the
  domain of such a chart starts on the incoming end of the second summand.
* `BordismB.IsMorseChart.exists_feet_pants`: the feet of the two arcs of the bottom edge of the
  saddle of the pair of pants lie one on each incoming circle.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 1}

/-- A flow line of a disjoint union of two bordisms stays in one summand: it starts in the
second summand exactly when it ends there. -/
theorem FlowsTo.mem_range_inr_iff {A : BordismB M N} {P : BordismB M' N'}
    {F : (A.sum P).carrier → ℝ} {X : (x : (A.sum P).carrier) → TangentSpace (𝓡∂ 2) x} {τ : ℝ}
    {x z : (A.sum P).carrier} (h : FlowsTo (A.sum P) F X τ x z) :
    x ∈ range (Sum.inr : P.carrier → (A.sum P).carrier) ↔
      z ∈ range (Sum.inr : P.carrier → (A.sum P).carrier) := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, -⟩ := h
  have hpre : IsPreconnected (γ '' Icc 0 τ) := isPreconnected_Icc.image γ hγ.continuousOn
  have hclopen : IsClopen (range (Sum.inr : P.carrier → (A.sum P).carrier)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  have h0 : γ 0 ∈ γ '' Icc 0 τ := mem_image_of_mem γ (left_mem_Icc.2 hτ)
  have h1 : γ τ ∈ γ '' Icc 0 τ := mem_image_of_mem γ (right_mem_Icc.2 hτ)
  constructor
  · intro hx
    exact hpre.subset_isClopen hclopen ⟨γ 0, h0, hx⟩ h1
  · intro hz
    exact hpre.subset_isClopen hclopen ⟨γ τ, h1, hz⟩ h0

/-- The domain of a Morse chart of a disjoint union of two bordisms around a point of the
second summand lies in the second summand. -/
theorem IsMorseChart.source_subset_range_inr {A : BordismB M N} {P : BordismB M' N'}
    {F : (A.sum P).carrier → ℝ} {X : (x : (A.sum P).carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph (A.sum P).carrier ℂ} {p : P.carrier} {r ε₁ ε₂ : ℝ}
    (hχ : IsMorseChart (A.sum P) F X χ (Sum.inr p) r ε₁ ε₂) :
    χ.source ⊆ range (Sum.inr : P.carrier → (A.sum P).carrier) := by
  have hpre : IsPreconnected χ.source := by
    rw [← χ.symm_image_target_eq_source, hχ.target_eq]
    refine ((convex_ball (0 : ℂ) r).isPreconnected).image _ ?_
    rw [← hχ.target_eq]
    exact χ.continuousOn_symm
  have hclopen : IsClopen (range (Sum.inr : P.carrier → (A.sum P).carrier)) :=
    ⟨isClosed_range_inr, isOpen_range_inr⟩
  exact hpre.subset_isClopen hclopen ⟨Sum.inr p, hχ.mem_source, mem_range_self p⟩

/-- A flow line of a disjoint union of two bordisms that starts on the incoming end and ends in
the domain of a Morse chart around a point of the second summand starts on the incoming end of
the second summand. -/
theorem IsMorseChart.exists_eq_inr_of_flowsTo {A : BordismB M N} {P : BordismB M' N'}
    {F : (A.sum P).carrier → ℝ} {X : (x : (A.sum P).carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph (A.sum P).carrier ℂ} {p : P.carrier} {r ε₁ ε₂ τ : ℝ}
    (hχ : IsMorseChart (A.sum P) F X χ (Sum.inr p) r ε₁ ε₂) {q : ℂ} (hq : q ∈ χ.target)
    {y : (M.sum M').carrier}
    (h : FlowsTo (A.sum P) F X τ ((A.sum P).inCollar (halfLineMk 0, y)) (χ.symm q)) :
    ∃ w : M'.carrier, y = Sum.inr w := by
  have hz : χ.symm q ∈ range (Sum.inr : P.carrier → (A.sum P).carrier) :=
    hχ.source_subset_range_inr (χ.map_target hq)
  have hx := h.mem_range_inr_iff.2 hz
  rcases y with m | w
  · obtain ⟨u, hu⟩ := hx
    exact absurd hu Sum.inr_ne_inl
  · exact ⟨w, rfl⟩


/-- A continuous real function without zeros on a preconnected set has a constant sign. -/
theorem forall_pos_or_forall_neg_of_isPreconnected {α : Type*} [TopologicalSpace α] {S : Set α}
    (hS : IsPreconnected S) {g : α → ℝ} (hg : ContinuousOn g S) (h0 : ∀ x ∈ S, g x ≠ 0) :
    (∀ x ∈ S, 0 < g x) ∨ ∀ x ∈ S, g x < 0 := by
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hcon
  rw [Classical.not_imp, not_lt] at hx hy
  obtain ⟨z, hz, hgz⟩ := hS.intermediate_value hx.1 hy.1 hg ⟨hx.2, hy.2⟩
  exact h0 z hz hgz

/-- The open sector of the plane around the positive (`s = 1`) or negative (`s = -1`) real
half-axis, bounded by the two diagonals, is convex. -/
theorem convex_setOf_abs_im_lt (s : ℝ) : Convex ℝ {z : ℂ | |z.im| < s * z.re} := by
  have h1 : Convex ℝ {z : ℂ | (Complex.imLm - s • Complex.reLm) z < 0} :=
    convex_halfSpace_lt (LinearMap.isLinear _) 0
  have h2 : Convex ℝ {z : ℂ | (-Complex.imLm - s • Complex.reLm) z < 0} :=
    convex_halfSpace_lt (LinearMap.isLinear _) 0
  convert h1.inter h2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_inter_iff, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, Complex.imLm_coe, Complex.reLm_coe, smul_eq_mul, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- **The two feet of the saddle of the pair of pants lie on different circles.**  Take the
disjoint union of a bordism `A` and the pair of pants, with a function which on the pants is an
adapted Morse function `FP`, and a continuous function `σ` on the pants which is negative on the
collar of the first incoming circle, positive on the collar of the second, vanishes only at or
above the level `c` of the point `pP`, and takes both signs below that level arbitrarily near
`pP`.  For any gradient-like field and any Morse chart of saddle type around `pP`, the flow
lines from the incoming end to the two arcs of the bottom edge of the slab start on the two
different incoming circles of the pants: those ending on the arc on which `s` times the first
coordinate is positive start on the second circle, the others on the first, for a sign `s`. -/
theorem IsMorseChart.exists_feet_pants {A : BordismB M N} {FA : A.carrier → ℝ}
    {FP : pants.carrier → ℝ} {pP : pants.carrier} {σ : pants.carrier → ℝ} {a c t r η ζ : ℝ}
    {X : (x : (A.sum pants).carrier) → TangentSpace (𝓡∂ 2) x}
    {χ : OpenPartialHomeomorph (A.sum pants).carrier ℂ}
    (hA : IsMorseOn A FA a t) (hP : IsMorseOn pants FP a t) (hcP : FP pP = c)
    (hσ : Continuous σ) (hσ0 : ∀ x, σ x = 0 → c ≤ FP x)
    (hσl : ∀ q : EuclideanHalfSpace 1 × Circle, σ (pants.inCollar (q.1, Sum.inl q.2)) < 0)
    (hσr : ∀ q : EuclideanHalfSpace 1 × Circle, 0 < σ (pants.inCollar (q.1, Sum.inr q.2)))
    (hσp : ∀ U ∈ 𝓝 pP, (∃ x ∈ U, FP x < c ∧ σ x < 0) ∧ ∃ x ∈ U, FP x < c ∧ 0 < σ x)
    (hX : IsGradientLike (A.sum pants) (Sum.elim FA FP) X)
    (hχ : IsMorseChart (A.sum pants) (Sum.elim FA FP) X χ (Sum.inr pP) r (-1) 1)
    (hη : 0 < η) (hζ : 0 < ζ)
    (hH : ∀ z : ℂ, |(-1 : ℝ) * z.re ^ 2 + 1 * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ (q : ℂ) (y : (M.sum (circle.sum circle)).carrier),
      q ∈ bottomEdge (-1) 1 η ζ →
      FlowsTo (A.sum pants) (Sum.elim FA FP) X (c - η - a)
        ((A.sum pants).inCollar (halfLineMk 0, y)) (χ.symm q) →
      (0 < s * q.re → ∃ w : Circle, y = Sum.inr (Sum.inr w)) ∧
        (s * q.re < 0 → ∃ w : Circle, y = Sum.inr (Sum.inl w)) := by
  have _ := hA
  have _ := hζ
  -- the separating function on the disjoint union
  set Sg : (A.sum pants).carrier → ℝ := Sum.elim (fun _ : A.carrier => (0 : ℝ)) σ with hSg
  have hSgc : Continuous Sg := continuous_const.sumElim hσ
  -- it does not vanish at points of the pants below the critical level
  have hK1 : ∀ x : (A.sum pants).carrier, x ∈ range (Sum.inr : pants.carrier → _) →
      Sum.elim FA FP x < c → Sg x ≠ 0 := by
    rintro _ ⟨u, rfl⟩ hlt h0
    exact absurd (hσ0 u h0) (not_le.2 hlt)
  -- the function in the chart
  have hFchart : ∀ z ∈ χ.target, Sum.elim FA FP (χ.symm z) = c - z.re ^ 2 + z.im ^ 2 := by
    intro z hz
    have h := hχ.apply_symm z hz
    rw [h]
    change FP pP + -1 * z.re ^ 2 + 1 * z.im ^ 2 = _
    rw [hcP]
    ring
  have hsrc : ∀ z ∈ χ.target, χ.symm z ∈ range (Sum.inr : pants.carrier → _) := fun z hz =>
    hχ.source_subset_range_inr (χ.map_target hz)
  -- constant sign on the two sectors
  have hsector : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re}, 0 < Sg (χ.symm z)) ∨
      ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re}, Sg (χ.symm z) < 0 := by
    intro s hs
    have hpre : IsPreconnected (Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re}) :=
      ((convex_ball (0 : ℂ) r).inter (convex_setOf_abs_im_lt s)).isPreconnected
    refine forall_pos_or_forall_neg_of_isPreconnected hpre ?_ ?_
    · refine (hSgc.comp_continuousOn χ.continuousOn_symm).mono ?_
      rw [hχ.target_eq]
      exact inter_subset_left
    · rintro z ⟨hz, hzs⟩
      have hz' : z ∈ χ.target := hχ.target_eq ▸ hz
      refine hK1 _ (hsrc z hz') ?_
      rw [hFchart z hz']
      have h1 : z.im ^ 2 < z.re ^ 2 := by
        have h2 : |z.im| < |z.re| := by
          rcases hs with rfl | rfl
          · exact lt_of_lt_of_le hzs (by rw [one_mul]; exact le_abs_self _)
          · exact lt_of_lt_of_le hzs (by rw [neg_one_mul]; exact neg_le_abs _)
        exact sq_lt_sq.2 h2
      linarith
  -- both signs occur below the critical level near the critical point
  have hU : {x : pants.carrier | (Sum.inr x : (A.sum pants).carrier) ∈ χ.source} ∈ 𝓝 pP :=
    (χ.open_source.preimage continuous_inr).mem_nhds hχ.mem_source
  obtain ⟨⟨x₁, hx₁U, hx₁c, hx₁σ⟩, ⟨x₂, hx₂U, hx₂c, hx₂σ⟩⟩ := hσp _ hU
  -- a point of the pants in the chart below the critical level lies in a sector
  have hpt : ∀ x : pants.carrier, (Sum.inr x : (A.sum pants).carrier) ∈ χ.source → FP x < c →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        χ (Sum.inr x) ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re} ∧
        Sg (χ.symm (χ (Sum.inr x))) = σ x := by
    intro x hx hxc
    have hz : χ (Sum.inr x) ∈ χ.target := χ.map_source hx
    have hval : Sg (χ.symm (χ (Sum.inr x))) = σ x := by
      rw [χ.left_inv hx]
      rfl
    have hF := hFchart _ hz
    rw [χ.left_inv hx] at hF
    have hF' : FP x = c - (χ (Sum.inr x)).re ^ 2 + (χ (Sum.inr x)).im ^ 2 := hF
    have hlt : |(χ (Sum.inr x)).im| < |(χ (Sum.inr x)).re| := sq_lt_sq.1 (by linarith)
    have hball : χ (Sum.inr x) ∈ Metric.ball (0 : ℂ) r := hχ.target_eq ▸ hz
    rcases le_or_gt 0 (χ (Sum.inr x)).re with hre | hre
    · exact ⟨1, Or.inl rfl, ⟨hball, by rw [mem_ofPred_eq, one_mul]; rwa [abs_of_nonneg hre] at hlt⟩,
        hval⟩
    · exact ⟨-1, Or.inr rfl, ⟨hball, by
        rw [mem_ofPred_eq, neg_one_mul]; rwa [abs_of_neg hre] at hlt⟩, hval⟩
  obtain ⟨s₁, hs₁, hz₁, hv₁⟩ := hpt x₁ hx₁U hx₁c
  obtain ⟨s₂, hs₂, hz₂, hv₂⟩ := hpt x₂ hx₂U hx₂c
  -- the sign `s` of the sector on which the separating function is positive
  have hsign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re}, 0 < Sg (χ.symm z)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < -s * z.re}, Sg (χ.symm z) < 0 := by
    have hs₁₂ : s₁ ≠ s₂ := by
      rintro rfl
      rcases hsector s₁ hs₁ with h | h
      · have := h _ hz₁
        rw [hv₁] at this
        exact lt_asymm this hx₁σ
      · have := h _ hz₂
        rw [hv₂] at this
        exact lt_asymm this hx₂σ
    have hneg : ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s₁ * z.re}, Sg (χ.symm z) < 0 := by
      rcases hsector s₁ hs₁ with h | h
      · have := h _ hz₁
        rw [hv₁] at this
        exact absurd this (lt_asymm hx₁σ)
      · exact h
    have hpos : ∀ z ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s₂ * z.re}, 0 < Sg (χ.symm z) := by
      rcases hsector s₂ hs₂ with h | h
      · exact h
      · have := h _ hz₂
        rw [hv₂] at this
        exact absurd this (lt_asymm hx₂σ)
    have hs : s₁ = -s₂ := by
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · exact absurd rfl hs₁₂
      · rw [neg_neg]
      · rfl
      · exact absurd rfl hs₁₂
    refine ⟨s₂, hs₂, hpos, ?_⟩
    rw [← hs]
    exact hneg
  obtain ⟨s, hs, hpos, hneg⟩ := hsign
  refine ⟨s, hs, fun q y hq hflow => ?_⟩
  obtain ⟨hq1, hq2⟩ := hq
  have hqball : q ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    exact hH q (by rw [hq1, abs_neg, abs_of_pos hη]) hq2.le
  have hqt : q ∈ χ.target := hχ.target_eq ▸ hqball
  have hqlt : |q.im| < |q.re| := sq_lt_sq.1 (by linarith)
  -- the foot lies on the incoming end of the pants
  obtain ⟨w, rfl⟩ := hχ.exists_eq_inr_of_flowsTo hqt hflow
  -- the flow line and its initial segments
  obtain ⟨hT, γ, hγ0, hγT, hγ, hcrit⟩ := hflow
  have hfl : ∀ u ∈ Icc 0 (c - η - a),
      FlowsTo (A.sum pants) (Sum.elim FA FP) X u (γ 0) (γ u) := fun u hu =>
    ⟨hu.1, γ, rfl, rfl, hγ.mono (Icc_subset_Icc_right hu.2),
      fun v hv => hcrit v ⟨hv.1, hv.2.trans hu.2⟩⟩
  have hγ0' : γ 0 = Sum.inr (pants.inCollar (halfLineMk 0, w)) := hγ0
  -- the level of the function along the flow line
  have hstart : Sum.elim FA FP (γ 0) = a := by
    rw [hγ0']
    obtain ⟨ε, hε, hin⟩ := hP.inCollar
    have h0 : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
    have h := hin (halfLineMk 0, w) (by rw [h0]; exact hε)
    rw [h0, add_zero] at h
    exact h
  have hlevel : ∀ u ∈ Icc 0 (c - η - a), Sum.elim FA FP (γ u) = a + u := fun u hu => by
    rw [FlowsTo.apply_eq hX (hfl u hu), hstart]
  have hmem : ∀ u ∈ Icc 0 (c - η - a), γ u ∈ range (Sum.inr : pants.carrier → _) :=
    fun u hu => (hfl u hu).mem_range_inr_iff.1 (hγ0' ▸ mem_range_self _)
  -- the separating function keeps its sign along the flow line
  have hne : ∀ u ∈ Icc 0 (c - η - a), Sg (γ u) ≠ 0 := fun u hu =>
    hK1 _ (hmem u hu) (by rw [hlevel u hu]; linarith [hu.2])
  have hconst := forall_pos_or_forall_neg_of_isPreconnected isPreconnected_Icc
    (hSgc.comp_continuousOn hγ.continuousOn) hne
  have h0mem : (0 : ℝ) ∈ Icc 0 (c - η - a) := left_mem_Icc.2 hT
  have hTmem : c - η - a ∈ Icc 0 (c - η - a) := right_mem_Icc.2 hT
  have hS0 : Sg (γ 0) = σ (pants.inCollar (halfLineMk 0, w)) := by
    rw [hγ0']
    rfl
  constructor
  · intro hsq
    have hqsec : q ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < s * z.re} := by
      refine ⟨hqball, ?_⟩
      rw [mem_ofPred_eq]
      rcases hs with rfl | rfl
      · rw [one_mul] at hsq ⊢
        rwa [abs_of_pos hsq] at hqlt
      · rw [neg_one_mul] at hsq ⊢
        rwa [abs_of_neg (neg_pos.1 hsq)] at hqlt
    have hp : 0 < Sg (γ (c - η - a)) := by
      rw [hγT]
      exact hpos q hqsec
    have h0 : 0 < Sg (γ 0) := by
      rcases hconst with h | h
      · exact h 0 h0mem
      · exact absurd (h _ hTmem) (lt_asymm hp)
    rw [hS0] at h0
    rcases w with w₁ | w₂
    · exact absurd (hσl (halfLineMk 0, w₁)) (lt_asymm h0)
    · exact ⟨w₂, rfl⟩
  · intro hsq
    have hqsec : q ∈ Metric.ball (0 : ℂ) r ∩ {z : ℂ | |z.im| < -s * z.re} := by
      refine ⟨hqball, ?_⟩
      rw [mem_ofPred_eq]
      rcases hs with rfl | rfl
      · rw [one_mul] at hsq
        rw [neg_one_mul]
        rwa [abs_of_neg hsq] at hqlt
      · rw [neg_one_mul] at hsq
        rw [neg_neg, one_mul]
        rwa [abs_of_pos (neg_neg_iff_pos.1 hsq)] at hqlt
    have hp : Sg (γ (c - η - a)) < 0 := by
      rw [hγT]
      exact hneg q hqsec
    have h0 : Sg (γ 0) < 0 := by
      rcases hconst with h | h
      · exact absurd (h _ hTmem) (lt_asymm hp)
      · exact h 0 h0mem
    rw [hS0] at h0
    rcases w with w₁ | w₂
    · exact ⟨w₁, rfl⟩
    · exact absurd (hσr (halfLineMk 0, w₂)) (lt_asymm h0)

end BordismB
