import Canon.Lemmas.Analysis.MorseReparam

/-!
# The left-to-right order of two branches of a plane diagram on their common levels

A branch is a pair of functions `(ζ, ξ)` of a parameter: the height and the abscissa of a point of
a curve.  If two branches never meet on a common level, their left-to-right order is the same on
all common levels; if they cross once, transversally, the order changes at the crossing; and the
two branches that leave a nondegenerate maximum of the height are ordered by the direction in
which the curve passes the maximum.
-/

open Set Filter
open scoped ContDiff Topology

namespace MorseReparam

/-! ### Signs of functions of one variable -/

/-- A continuous function without zero between `a` and `b` that is positive at `a` is positive
at `b`. -/
private theorem pos_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hne : ∀ x ∈ uIcc a b, f x ≠ 0) (ha : 0 < f a) : 0 < f b := by
  by_contra hb
  have h0 : (0 : ℝ) ∈ uIcc (f a) (f b) := mem_uIcc.2 (Or.inr ⟨not_lt.1 hb, ha.le⟩)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc hf.continuousOn h0
  exact hne x hx hx0

/-- A continuous function without zero between `a` and `b` that is negative at `a` is negative
at `b`. -/
private theorem neg_of_forall_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hne : ∀ x ∈ uIcc a b, f x ≠ 0) (ha : f a < 0) : f b < 0 := by
  have h := pos_of_forall_ne_zero (f := fun x => -f x) hf.neg
    (fun x hx => neg_ne_zero.2 (hne x hx)) (neg_pos.2 ha)
  exact neg_pos.1 h

/-- A function that vanishes at `x` with positive derivative is positive at some point of every
interval `(x, b)`. -/
private theorem exists_pos_right {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hd : 0 < d)
    (hx : f x = 0) {b : ℝ} (hb : x < b) : ∃ y ∈ Ioo x b, 0 < f y := by
  have h1 : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ y in 𝓝[>] x, 0 < slope f x y :=
    h1.filter_mono (nhdsWithin_mono x fun y hy => ne_of_gt hy)
  obtain ⟨y, hy, hyb⟩ := (h2.and (Ioo_mem_nhdsGT hb)).exists
  refine ⟨y, hyb, ?_⟩
  rw [slope_def_field, hx, sub_zero] at hy
  exact (div_pos_iff_of_pos_right (sub_pos.2 hyb.1)).1 hy

/-- A function that vanishes at `x` with positive derivative is negative at some point of every
interval `(a, x)`. -/
private theorem exists_neg_left {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) (hd : 0 < d)
    (hx : f x = 0) {a : ℝ} (ha : a < x) : ∃ y ∈ Ioo a x, f y < 0 := by
  have h1 : ∀ᶠ y in 𝓝[≠] x, 0 < slope f x y :=
    (hasDerivAt_iff_tendsto_slope.1 h).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ y in 𝓝[<] x, 0 < slope f x y :=
    h1.filter_mono (nhdsWithin_mono x fun y hy => ne_of_lt hy)
  obtain ⟨y, hy, hyb⟩ := (h2.and (Ioo_mem_nhdsLT ha)).exists
  refine ⟨y, hyb, ?_⟩
  rw [slope_def_field, hx, sub_zero] at hy
  rcases div_pos_iff.1 hy with ⟨-, h'⟩ | ⟨h', -⟩
  · exact absurd h' (not_lt.2 (sub_nonpos.2 hyb.2.le))
  · exact h'

/-! ### The parameter as a function of the height -/

/-- The inverse of an increasing diffeomorphism `Z` of the line has derivative `1 / Z' τ` at
`Z τ`. -/
private theorem hasDerivAt_invFun {Z : ℝ → ℝ} (hZ : TangleB.IsIncrDiffeo Z) (τ : ℝ) :
    HasDerivAt (Function.invFun Z) (deriv Z τ)⁻¹ (Z τ) := by
  have hg := hZ.invFun.hasDerivAt (Z τ)
  have hcomp : HasDerivAt (fun s => Z (Function.invFun Z s))
      (deriv Z τ * deriv (Function.invFun Z) (Z τ)) (Z τ) :=
    (hZ.hasDerivAt τ).comp_of_eq (Z τ) hg (hZ.invFun_apply τ).symm
  have hid : HasDerivAt (fun s => Z (Function.invFun Z s)) 1 (Z τ) := by
    have e : (fun s => Z (Function.invFun Z s)) = fun s => s :=
      funext fun s => hZ.apply_invFun s
    rw [e]
    exact hasDerivAt_id' _
  have hmul : deriv Z τ * deriv (Function.invFun Z) (Z τ) = 1 := hcomp.unique hid
  rw [← eq_inv_of_mul_eq_one_right hmul]
  exact hg

/-- For a height `ζ` with positive derivative on `[0, 1]`, the parameter is a continuous function
`r` of the height: `r (ζ t) = t` on `[0, 1]`, a height between `ζ a` and `ζ b` is the height of the
parameter `r y` between `a` and `b`, and `r` has derivative `1 / ζ'` at the heights of the
interior parameters. -/
private theorem exists_param_of_deriv_pos {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ζ t) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ t ∈ Icc (0 : ℝ) 1, r (ζ t) = t) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ y ∈ uIcc (ζ a) (ζ b),
        r y ∈ uIcc a b ∧ ζ (r y) = y) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt r (deriv ζ τ)⁻¹ (ζ τ) := by
  obtain ⟨Z, hZ, hZζ⟩ := TangleB.IsIncrDiffeo.exists_extension zero_le_one isOpen_univ
    (subset_univ _) hζ.contDiffOn hpos
  have hr : TangleB.IsIncrDiffeo (Function.invFun Z) := hZ.invFun
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, Function.invFun Z (ζ t) = t := fun t ht => by
    rw [← hZζ ht, hZ.invFun_apply]
  refine ⟨Function.invFun Z, hr.contDiff.continuous, h1, fun a ha b hb y hy => ?_, fun τ hτ => ?_⟩
  · have hmem : Function.invFun Z y ∈ uIcc a b := by
      have h := hr.strictMono.monotone.mapsTo_uIcc hy
      rwa [h1 a ha, h1 b hb] at h
    exact ⟨hmem, by rw [← hZζ (uIcc_subset_Icc ha hb hmem), hZ.apply_invFun]⟩
  · have hev : Z =ᶠ[𝓝 τ] ζ := by
      filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with t ht using hZζ ht
    have h := hasDerivAt_invFun hZ τ
    rwa [hev.deriv_eq, hZζ ⟨hτ.1.le, hτ.2.le⟩] at h

/-- For a height `ζ` whose derivative has a constant sign on `[0, 1]`, the parameter is a
continuous function `r` of the height: `r (ζ t) = t` on `[0, 1]`, a height between `ζ a` and
`ζ b` is the height of the parameter `r y` between `a` and `b`, and `r` has derivative `1 / ζ'`
at the heights of the interior parameters. -/
private theorem exists_param {ζ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ)
    (hmono : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ζ t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, deriv ζ t < 0) :
    ∃ r : ℝ → ℝ, Continuous r ∧ (∀ t ∈ Icc (0 : ℝ) 1, r (ζ t) = t) ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ y ∈ uIcc (ζ a) (ζ b),
        r y ∈ uIcc a b ∧ ζ (r y) = y) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt r (deriv ζ τ)⁻¹ (ζ τ) := by
  rcases hmono with hpos | hneg
  · exact exists_param_of_deriv_pos hζ hpos
  · have hd : deriv (fun t => -ζ t) = fun t => -deriv ζ t := funext fun t => deriv.neg
    obtain ⟨r, hr, h1, h2, h3⟩ := exists_param_of_deriv_pos (ζ := fun t => -ζ t) hζ.neg
      (fun t ht => by rw [hd]; exact neg_pos.2 (hneg t ht))
    refine ⟨fun y => r (-y), hr.comp continuous_neg, h1, fun a ha b hb y hy => ?_, fun τ hτ => ?_⟩
    · have hy' : -y ∈ uIcc (-ζ a) (-ζ b) := by
        rcases mem_uIcc.1 hy with h | h
        · exact mem_uIcc.2 (Or.inr ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
        · exact mem_uIcc.2 (Or.inl ⟨neg_le_neg h.2, neg_le_neg h.1⟩)
      obtain ⟨hm, he⟩ := h2 a ha b hb (-y) hy'
      exact ⟨hm, neg_injective he⟩
    · have h := h3 τ hτ
      rw [hd] at h
      have hneg' : HasDerivAt (fun y : ℝ => -y) (-1) (ζ τ) := (hasDerivAt_id' (ζ τ)).neg
      have hc := HasDerivAt.comp (ζ τ) h hneg'
      have e : (-deriv ζ τ)⁻¹ * -1 = (deriv ζ τ)⁻¹ := by
        rw [inv_neg, neg_mul_neg, mul_one]
      rw [e] at hc
      exact hc

/-! ### The order of two branches -/

/-- **The order of two branches that never meet.**  The height `ζ₁` is strictly monotone on
`[0, 1]` (nonvanishing derivative of constant sign) and the height `ζ₂` is monotone on `[p, q]`.
If the two branches never have the same abscissa at parameters of the same height, and the
first is on the left of the second at one pair of parameters of the same height, then it is on
the left at every such pair. -/
theorem lt_of_level_eq {ζ₁ ξ₁ ζ₂ ξ₂ : ℝ → ℝ} (hζ₁ : ContDiff ℝ ∞ ζ₁) (hξ₁ : Continuous ξ₁)
    (hζ₂ : Continuous ζ₂) (hξ₂ : Continuous ξ₂)
    (hmono₁ : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ζ₁ t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, deriv ζ₁ t < 0)
    {p q : ℝ} (hmono₂ : MonotoneOn ζ₂ (Icc p q) ∨ AntitoneOn ζ₂ (Icc p q))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc p q, ζ₁ t = ζ₂ u → ξ₁ t ≠ ξ₂ u)
    {t₀ u₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hu₀ : u₀ ∈ Icc p q) (h0 : ζ₁ t₀ = ζ₂ u₀)
    (hlt : ξ₁ t₀ < ξ₂ u₀) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc p q, ζ₁ t = ζ₂ u → ξ₁ t < ξ₂ u := by
  obtain ⟨r, hr, h1, h2, -⟩ := exists_param hζ₁ hmono₁
  intro t ht u hu heq
  have hsub : uIcc u₀ u ⊆ Icc p q := uIcc_subset_Icc hu₀ hu
  -- the height of a parameter between `u₀` and `u` is a height of the first branch
  have hmem : ∀ v ∈ uIcc u₀ u, ζ₂ v ∈ uIcc (ζ₁ t₀) (ζ₁ t) := by
    intro v hv
    rw [h0, heq]
    rcases hmono₂ with hm | hm
    · exact (hm.mono hsub).mapsTo_uIcc hv
    · exact (hm.mono hsub).mapsTo_uIcc hv
  have hD : Continuous fun v => ξ₁ (r (ζ₂ v)) - ξ₂ v :=
    (hξ₁.comp (hr.comp hζ₂)).sub hξ₂
  have hD0 : ξ₁ (r (ζ₂ u₀)) - ξ₂ u₀ < 0 := by
    rw [← h0, h1 t₀ ht₀]
    exact sub_neg.2 hlt
  have hDne : ∀ v ∈ uIcc u₀ u, ξ₁ (r (ζ₂ v)) - ξ₂ v ≠ 0 := by
    intro v hv
    obtain ⟨hm, he⟩ := h2 t₀ ht₀ t ht (ζ₂ v) (hmem v hv)
    exact sub_ne_zero.2 (hne _ (uIcc_subset_Icc ht₀ ht hm) v (hsub hv) he)
  have hDu := neg_of_forall_ne_zero hD hDne hD0
  rw [← heq, h1 t ht] at hDu
  exact sub_neg.1 hDu

/-- **The order of two branches that cross once.**  Both heights are strictly monotone on
`[0, 1]`.  The branches meet at the parameters `τ₁`, `τ₂`, where the slope `dξ/dζ` of the first
is larger than that of the second, and at no other pair of parameters of the same height.  Then
the first branch is on the left of the second below the height of the crossing and on its right
above it. -/
theorem cross_of_level_eq {ζ₁ ξ₁ ζ₂ ξ₂ : ℝ → ℝ} (hζ₁ : ContDiff ℝ ∞ ζ₁) (hξ₁ : ContDiff ℝ ∞ ξ₁)
    (hζ₂ : ContDiff ℝ ∞ ζ₂) (hξ₂ : ContDiff ℝ ∞ ξ₂)
    (hmono₁ : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ζ₁ t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, deriv ζ₁ t < 0)
    (hmono₂ : (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv ζ₂ t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, deriv ζ₂ t < 0)
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₁ ∈ Ioo (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Ioo (0 : ℝ) 1) (hz : ζ₁ τ₁ = ζ₂ τ₂)
    (hx : ξ₁ τ₁ = ξ₂ τ₂)
    (hslope : deriv ξ₂ τ₂ / deriv ζ₂ τ₂ < deriv ξ₁ τ₁ / deriv ζ₁ τ₁)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ζ₁ t = ζ₂ u → ζ₁ t ≠ ζ₁ τ₁ → ξ₁ t ≠ ξ₂ u) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ζ₁ t = ζ₂ u →
      (ζ₁ t < ζ₁ τ₁ → ξ₁ t < ξ₂ u) ∧ (ζ₁ τ₁ < ζ₁ t → ξ₂ u < ξ₁ t) := by
  obtain ⟨r₁, hr₁, h11, h12, h13⟩ := exists_param hζ₁ hmono₁
  obtain ⟨r₂, hr₂, h21, h22, h23⟩ := exists_param hζ₂ hmono₂
  have hτ₁' : τ₁ ∈ Icc (0 : ℝ) 1 := ⟨hτ₁.1.le, hτ₁.2.le⟩
  have hτ₂' : τ₂ ∈ Icc (0 : ℝ) 1 := ⟨hτ₂.1.le, hτ₂.2.le⟩
  -- the difference of the abscissas as a function of the height
  have hE : Continuous fun y => ξ₁ (r₁ y) - ξ₂ (r₂ y) :=
    (hξ₁.continuous.comp hr₁).sub (hξ₂.continuous.comp hr₂)
  have hE0 : ξ₁ (r₁ (ζ₁ τ₁)) - ξ₂ (r₂ (ζ₁ τ₁)) = 0 := by
    rw [h11 τ₁ hτ₁', hz, h21 τ₂ hτ₂', hx, sub_self]
  have hEd : HasDerivAt (fun y => ξ₁ (r₁ y) - ξ₂ (r₂ y))
      (deriv ξ₁ τ₁ * (deriv ζ₁ τ₁)⁻¹ - deriv ξ₂ τ₂ * (deriv ζ₂ τ₂)⁻¹) (ζ₁ τ₁) := by
    have d1 : HasDerivAt ξ₁ (deriv ξ₁ τ₁) τ₁ :=
      (hξ₁.differentiable (by simp) τ₁).hasDerivAt
    have d2 : HasDerivAt ξ₂ (deriv ξ₂ τ₂) τ₂ :=
      (hξ₂.differentiable (by simp) τ₂).hasDerivAt
    have e2 := h23 τ₂ hτ₂
    rw [← hz] at e2
    exact (d1.comp_of_eq (ζ₁ τ₁) (h13 τ₁ hτ₁) (h11 τ₁ hτ₁').symm).sub
      (d2.comp_of_eq (ζ₁ τ₁) e2 (by rw [hz, h21 τ₂ hτ₂']))
  have hdpos : 0 < deriv ξ₁ τ₁ * (deriv ζ₁ τ₁)⁻¹ - deriv ξ₂ τ₂ * (deriv ζ₂ τ₂)⁻¹ := by
    rw [← div_eq_mul_inv, ← div_eq_mul_inv]
    exact sub_pos.2 hslope
  intro t ht u hu heq
  have hEt : ξ₁ (r₁ (ζ₁ t)) - ξ₂ (r₂ (ζ₁ t)) = ξ₁ t - ξ₂ u := by
    rw [h11 t ht, heq, h21 u hu]
  -- between the level of the crossing and that of the pair, the abscissas differ
  have hEne : ∀ y ∈ uIcc (ζ₁ τ₁) (ζ₁ t), y ≠ ζ₁ τ₁ → ξ₁ (r₁ y) - ξ₂ (r₂ y) ≠ 0 := by
    intro y hy hyne
    obtain ⟨hm₁, he₁⟩ := h12 τ₁ hτ₁' t ht y hy
    obtain ⟨hm₂, he₂⟩ := h22 τ₂ hτ₂' u hu y (by rwa [← hz, ← heq])
    refine sub_ne_zero.2 (hne _ (uIcc_subset_Icc hτ₁' ht hm₁) _ (uIcc_subset_Icc hτ₂' hu hm₂)
      (by rw [he₁, he₂]) (by rwa [he₁]))
  constructor
  · intro hlt
    obtain ⟨y₁, hy₁, hy₁neg⟩ := exists_neg_left hEd hdpos hE0 hlt
    have h := neg_of_forall_ne_zero hE (a := y₁) (b := ζ₁ t) (fun y hy => ?_) hy₁neg
    · rw [hEt] at h
      exact sub_neg.1 h
    · have hy' : ζ₁ t ≤ y ∧ y ≤ y₁ := by
        rcases mem_uIcc.1 hy with h' | h'
        · exact ⟨by linarith [hy₁.1], by linarith [hy₁.1]⟩
        · exact h'
      exact hEne y (mem_uIcc.2 (Or.inr ⟨hy'.1, by linarith [hy₁.2]⟩))
        (by linarith [hy₁.2] : y < ζ₁ τ₁).ne
  · intro hlt
    obtain ⟨y₁, hy₁, hy₁pos⟩ := exists_pos_right hEd hdpos hE0 hlt
    have h := pos_of_forall_ne_zero hE (a := y₁) (b := ζ₁ t) (fun y hy => ?_) hy₁pos
    · rw [hEt] at h
      exact sub_pos.1 h
    · have hy' : y₁ ≤ y ∧ y ≤ ζ₁ t := by
        rcases mem_uIcc.1 hy with h' | h'
        · exact h'
        · exact ⟨by linarith [hy₁.2], by linarith [hy₁.2]⟩
      exact hEne y (mem_uIcc.2 (Or.inl ⟨by linarith [hy₁.1], hy'.2⟩))
        (by linarith [hy₁.1] : ζ₁ τ₁ < y).ne'

/-- **The order of the two branches at a maximum.**  The height `ζ` increases on `[0, τ)`,
decreases on `(τ, 1]` and has a nondegenerate maximum at `τ`, where the abscissa `ξ` has
positive derivative.  If two distinct parameters of the same height never have the same
abscissa, then of two parameters of the same height the smaller one has the smaller abscissa. -/
theorem lt_of_level_eq_of_max {ζ ξ : ℝ → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hξ : ContDiff ℝ ∞ ξ) {τ : ℝ}
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hc : deriv ζ τ = 0) (h2 : deriv (deriv ζ) τ < 0)
    (hl : ∀ t ∈ Ico (0 : ℝ) τ, 0 < deriv ζ t) (hr : ∀ t ∈ Ioc τ (1 : ℝ), deriv ζ t < 0)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t ≠ t' → ζ t = ζ t' → ξ t ≠ ξ t')
    (hpos : 0 < deriv ξ τ) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < t' → ζ t = ζ t' → ξ t < ξ t' := by
  obtain ⟨a, ha, haτ, hζa⟩ := exists_isIncrDiffeo_sq_of_max hζ hτ.1 hτ.2 hc h2 hl hr
  have hg : TangleB.IsIncrDiffeo (Function.invFun a) := ha.invFun
  have hg0 : Function.invFun a 0 = τ := by rw [← haτ, ha.invFun_apply]
  -- the partner of a parameter: the parameter of the same height on the other side
  have haσ : ∀ u, a (Function.invFun a (-a u)) = -a u := fun u => ha.apply_invFun _
  have hστ : Function.invFun a (-a τ) = τ := by rw [haτ, neg_zero, hg0]
  have hD : Continuous fun u => ξ (Function.invFun a (-a u)) - ξ u :=
    (hξ.continuous.comp (hg.contDiff.continuous.comp ha.contDiff.continuous.neg)).sub
      hξ.continuous
  have hDτ : ξ (Function.invFun a (-a τ)) - ξ τ = 0 := by rw [hστ, sub_self]
  have hσd : HasDerivAt (fun u => Function.invFun a (-a u)) (-1) τ := by
    have h1 : HasDerivAt (Function.invFun a) (deriv a τ)⁻¹ 0 := by
      have h := hasDerivAt_invFun ha τ
      rwa [haτ] at h
    have h3 : HasDerivAt (fun u => -a u) (-deriv a τ) τ := (ha.hasDerivAt τ).neg
    have h4 := h1.comp_of_eq τ h3 (by rw [haτ, neg_zero])
    have e : (deriv a τ)⁻¹ * -deriv a τ = -1 := by
      rw [mul_neg, inv_mul_cancel₀ (ha.deriv_pos τ).ne']
    rw [e] at h4
    exact h4
  have hDd : HasDerivAt (fun u => -(ξ (Function.invFun a (-a u)) - ξ u))
      (-(deriv ξ τ * -1 - deriv ξ τ)) τ := by
    have d1 : HasDerivAt ξ (deriv ξ τ) τ := (hξ.differentiable (by simp) τ).hasDerivAt
    exact ((d1.comp_of_eq τ hσd hστ.symm).sub d1).neg
  have hdpos : 0 < -(deriv ξ τ * -1 - deriv ξ τ) := by linarith
  intro t ht t' ht' hlt heq
  -- the two parameters lie on the two sides of the maximum and are partners
  have hsq : a t' * a t' = a t * a t := by
    have h1 := hζa t ht
    have h1' := hζa t' ht'
    nlinarith
  have hat : a t < a t' := ha.strictMono hlt
  have hpartner : a t' = -a t := by
    rcases mul_self_eq_mul_self_iff.1 hsq with h | h
    · exact absurd h hat.ne'
    · exact h
  have hat0 : a t < 0 := by linarith
  have htτ : t < τ := ha.strictMono.lt_iff_lt.1 (by rw [haτ]; exact hat0)
  have hσt : Function.invFun a (-a t) = t' := by rw [← hpartner, ha.invFun_apply]
  -- just before the maximum the partner has the larger abscissa
  obtain ⟨u₁, hu₁, hu₁neg⟩ := exists_neg_left hDd hdpos (by rw [hDτ, neg_zero]) htτ
  have hu₁pos : 0 < ξ (Function.invFun a (-a u₁)) - ξ u₁ := neg_neg_iff_pos.1 hu₁neg
  have h := pos_of_forall_ne_zero hD (a := u₁) (b := t) (fun u hu => ?_) hu₁pos
  · rw [hσt] at h
    exact sub_pos.1 h
  · have hu' : t ≤ u ∧ u ≤ u₁ := by
      rcases mem_uIcc.1 hu with h' | h'
      · exact ⟨by linarith [hu₁.1], by linarith [hu₁.1]⟩
      · exact h'
    have huτ : u < τ := lt_of_le_of_lt hu'.2 hu₁.2
    have hau : a u < 0 := by
      rw [← haτ]
      exact ha.strictMono huτ
    have hτσ : τ < Function.invFun a (-a u) :=
      ha.strictMono.lt_iff_lt.1 (by rw [haσ, haτ]; linarith)
    have hσle : Function.invFun a (-a u) ≤ t' :=
      ha.strictMono.le_iff_le.1 (by
        rw [haσ, hpartner]
        exact neg_le_neg (ha.strictMono.monotone hu'.1))
    have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu'.1, by linarith [hτ.2]⟩
    have hσ01 : Function.invFun a (-a u) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hτ.1], hσle.trans ht'.2⟩
    have hζeq : ζ u = ζ (Function.invFun a (-a u)) := by
      rw [hζa u hu01, hζa _ hσ01, haσ, neg_sq]
    exact sub_ne_zero.2 (hne u hu01 _ hσ01 (huτ.trans hτσ).ne hζeq).symm

end MorseReparam
