/-
The sides of a finger with one transversal double point.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sides of a finger with one transversal double point

A plane curve `(X, Y)` whose first coordinate decreases up to a parameter `σ`, the tip, and
increases afterwards is a finger: its two sides, before and after the tip, are graphs over the
first coordinate.  Two parameters on the two sides with the same first coordinate are mirror
to each other.  If the curve has exactly one double point, and this double point is
transversal, then the difference of the second coordinates of mirror parameters keeps its sign
between the tip and the double point, where it is the sign of the velocity at the tip, and it
has the opposite sign beyond the double point.

## Main results

* `Diagram.exists_mirror_eq_of_le_of_le`: between two pairs of mirror parameters at which the
  differences of the second coordinates have opposite signs there is a double point.
* `Diagram.exists_local_mirror`: the mirror parameter near a pair of mirror parameters, as a
  differentiable function.
* `Diagram.eventually_sign_of_hasDerivAt`: the signs of a function on the two sides of a simple
  zero.
* `Diagram.kink_pattern`: the pattern of the signs for a finger with one transversal double
  point.
-/

open Set Filter
open scoped Topology ContDiff

namespace Diagram

/-- If `x` and `z` both have the sign of `y`, then `z` has the sign of `x`. -/
theorem pos_mul_of_mul_pos_of_mul_pos {x y z : ℝ} (h₁ : 0 < x * y) (h₂ : 0 < z * y) :
    0 < z * x := by
  have hy : 0 < y * y := mul_self_pos.2 fun h => by simp [h] at h₁
  have h : 0 < z * x * (y * y) := by
    have h' := mul_pos h₁ h₂
    have he : z * x * (y * y) = x * y * (z * y) := by ring
    rw [he]
    exact h'
  exact pos_of_mul_pos_left h hy.le

/-- **Mirror pairs and the intermediate value theorem.**  Let `X` be continuous and decreasing
between `s₁` and `s₂` and continuous and injective between `s₁'` and `s₂'`, with the same
values at `s₁` and `s₁'` and at `s₂` and `s₂'`, and let `Y` be continuous on both intervals.
If `Y s₁ ≤ Y s₁'` and `Y s₂' ≤ Y s₂`, then the curve `(X, Y)` takes the same value at a
parameter between `s₁` and `s₂` and at a parameter between `s₁'` and `s₂'`. -/
theorem exists_mirror_eq_of_le_of_le {X Y : ℝ → ℝ} {s₁ s₂ s₁' s₂' : ℝ}
    (hX : ContinuousOn X (uIcc s₁ s₂)) (hY : ContinuousOn Y (uIcc s₁ s₂))
    (hX' : ContinuousOn X (uIcc s₁' s₂')) (hY' : ContinuousOn Y (uIcc s₁' s₂'))
    (hanti : AntitoneOn X (uIcc s₁ s₂)) (hinj : InjOn X (uIcc s₁' s₂'))
    (h₁ : X s₁ = X s₁') (h₂ : X s₂ = X s₂') (hD₁ : Y s₁ ≤ Y s₁') (hD₂ : Y s₂' ≤ Y s₂) :
    ∃ s ∈ uIcc s₁ s₂, ∃ s' ∈ uIcc s₁' s₂', X s = X s' ∧ Y s = Y s' := by
  have hK : IsCompact (uIcc s₁ s₂ ×ˢ uIcc s₁' s₂') := isCompact_uIcc.prod isCompact_uIcc
  have hX1 : ContinuousOn (fun z : ℝ × ℝ => X z.1) (uIcc s₁ s₂ ×ˢ uIcc s₁' s₂') :=
    hX.comp continuousOn_fst fun z hz => hz.1
  have hX2 : ContinuousOn (fun z : ℝ × ℝ => X z.2) (uIcc s₁ s₂ ×ˢ uIcc s₁' s₂') :=
    hX'.comp continuousOn_snd fun z hz => hz.2
  have hY1 : ContinuousOn (fun z : ℝ × ℝ => Y z.1) (uIcc s₁ s₂ ×ˢ uIcc s₁' s₂') :=
    hY.comp continuousOn_fst fun z hz => hz.1
  have hY2 : ContinuousOn (fun z : ℝ × ℝ => Y z.2) (uIcc s₁ s₂ ×ˢ uIcc s₁' s₂') :=
    hY'.comp continuousOn_snd fun z hz => hz.2
  -- the pairs of mirror parameters form a closed set
  have hE : IsClosed {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} :=
    hK.isClosed.isClosed_eq hX1 hX2
  have hEs : {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} ⊆
      uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' := fun z hz => hz.1
  have hP : IsCompact
      {z ∈ {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} | Y z.1 ≤ Y z.2} :=
    hK.of_isClosed_subset (hE.isClosed_le (hY1.mono hEs) (hY2.mono hEs)) fun z hz => hz.1.1
  have hN : IsCompact
      {z ∈ {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} | Y z.2 ≤ Y z.1} :=
    hK.of_isClosed_subset (hE.isClosed_le (hY2.mono hEs) (hY1.mono hEs)) fun z hz => hz.1.1
  -- every parameter of the first interval has a mirror parameter
  have hcov : uIcc s₁ s₂ ⊆
      Prod.fst '' {z ∈ {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} | Y z.1 ≤ Y z.2} ∪
      Prod.fst '' {z ∈ {z ∈ uIcc s₁ s₂ ×ˢ uIcc s₁' s₂' | X z.1 = X z.2} | Y z.2 ≤ Y z.1} := by
    intro s hs
    have hs' : X s ∈ uIcc (X s₁') (X s₂') := by
      rw [← h₁, ← h₂]
      exact hanti.mapsTo_uIcc hs
    obtain ⟨s', hs'm, hs'e⟩ := intermediate_value_uIcc hX' hs'
    rcases le_total (Y s) (Y s') with h | h
    · exact Or.inl ⟨(s, s'), ⟨⟨⟨hs, hs'm⟩, hs'e.symm⟩, h⟩, rfl⟩
    · exact Or.inr ⟨(s, s'), ⟨⟨⟨hs, hs'm⟩, hs'e.symm⟩, h⟩, rfl⟩
  -- the first interval is connected
  obtain ⟨s, hs, ⟨z, hz, hzs⟩, ⟨w, hw, hws⟩⟩ := isPreconnected_closed_iff.1 isPreconnected_uIcc
    _ _ (hP.image continuous_fst).isClosed (hN.image continuous_fst).isClosed hcov
    ⟨s₁, left_mem_uIcc, (s₁, s₁'), ⟨⟨⟨left_mem_uIcc, left_mem_uIcc⟩, h₁⟩, hD₁⟩, rfl⟩
    ⟨s₂, right_mem_uIcc, (s₂, s₂'), ⟨⟨⟨right_mem_uIcc, right_mem_uIcc⟩, h₂⟩, hD₂⟩, rfl⟩
  have hzw : z.2 = w.2 := hinj hz.1.1.2 hw.1.1.2 (by rw [← hz.1.2, ← hw.1.2, hzs, hws])
  refine ⟨s, hs, z.2, hz.1.1.2, ?_, ?_⟩
  · rw [← hzs]
    exact hz.1.2
  · rw [← hzs]
    refine le_antisymm hz.2 ?_
    have h := hw.2
    rw [← hzw, hws, ← hzs] at h
    exact h

/-- **The mirror parameter near a pair of mirror parameters.**  Let `X a = X b`, where `X` is
differentiable at `a` and continuously differentiable at `b` with nonzero derivative.  Then
there is a function `m` with `m a = b`, differentiable at `a` with derivative
`deriv X a / deriv X b`, such that `X (m s) = X s` for all `s` near `a`. -/
theorem exists_local_mirror {X : ℝ → ℝ} {a b : ℝ} (hXa : DifferentiableAt ℝ X a)
    (hXb : HasStrictDerivAt X (deriv X b) b) (hb : deriv X b ≠ 0) (hab : X a = X b) :
    ∃ m : ℝ → ℝ, m a = b ∧ HasDerivAt m (deriv X a / deriv X b) a ∧
      ∀ᶠ s in 𝓝 a, X (m s) = X s := by
  have hg : HasDerivAt (hXb.localInverse X (deriv X b) b hb) (deriv X b)⁻¹ (X a) := by
    rw [hab]
    exact (hXb.to_localInverse hb).hasDerivAt
  refine ⟨fun s => hXb.localInverse X (deriv X b) b hb (X s), ?_, ?_, ?_⟩
  · change hXb.localInverse X (deriv X b) b hb (X a) = b
    rw [hab]
    exact (hXb.eventually_left_inverse hb).self_of_nhds
  · rw [div_eq_inv_mul]
    exact hg.comp a hXa.hasDerivAt
  · have h := hXb.eventually_right_inverse hb
    rw [← hab] at h
    exact hXa.continuousAt.eventually h

/-- A function with a simple zero at `a`, with derivative `d ≠ 0`, has the sign of `d` just
after `a` and the opposite sign just before `a`. -/
theorem eventually_sign_of_hasDerivAt {D : ℝ → ℝ} {d a : ℝ} (hD : HasDerivAt D d a)
    (h0 : D a = 0) (hd : d ≠ 0) :
    (∀ᶠ s in 𝓝[>] a, 0 < d * D s) ∧ ∀ᶠ s in 𝓝[<] a, d * D s < 0 := by
  have hsl : ∀ᶠ s in 𝓝[≠] a, 0 < d * slope D a s :=
    (hD.tendsto_slope.const_mul d).eventually (lt_mem_nhds (mul_self_pos.2 hd))
  have hform : ∀ s, s ≠ a → d * D s = d * slope D a s * (s - a) := by
    intro s hs
    have hsa : s - a ≠ 0 := sub_ne_zero.2 hs
    rw [slope_def_field, h0, sub_zero]
    field_simp
  constructor
  · filter_upwards [hsl.filter_mono (nhdsGT_le_nhdsNE a), self_mem_nhdsWithin] with s hs hsa
    rw [hform s (ne_of_gt hsa)]
    exact mul_pos hs (sub_pos.2 hsa)
  · filter_upwards [hsl.filter_mono (nhdsLT_le_nhdsNE a), self_mem_nhdsWithin] with s hs hsa
    rw [hform s (ne_of_lt hsa)]
    exact mul_neg_of_pos_of_neg hs (sub_neg.2 hsa)

/-- **The sides of a finger with one transversal double point.**  On the window `(α, β)` let
`X` decrease before `σ` and increase after it, and let the curve `(X, Y)` have a nonzero
velocity at the tip `σ` and exactly one double point, at the parameters `a < b`, which is
transversal.  Then `a` lies before the tip and `b` after it; for two parameters `s`, `s'` on
the two sides of the tip with the same first coordinate, the difference `Y s' - Y s` has the
sign of the velocity `deriv Y σ` of the tip between the tip and the double point and the
opposite sign beyond the double point; and the determinant of the velocities at `a` and at `b`
has the sign of `deriv Y σ`. -/
theorem kink_pattern {X Y : ℝ → ℝ} {α β σ a b : ℝ}
    (hX : ContDiffOn ℝ ∞ X (Set.Ioo α β)) (hY : ContDiffOn ℝ ∞ Y (Set.Ioo α β))
    (hσ : σ ∈ Set.Ioo α β) (hXl : ∀ s ∈ Set.Ioo α σ, deriv X s < 0)
    (hXr : ∀ s ∈ Set.Ioo σ β, 0 < deriv X s) (hYσ : deriv Y σ ≠ 0)
    (ha : a ∈ Set.Ioo α β) (hb : b ∈ Set.Ioo α β) (hab : a < b) (hXab : X a = X b)
    (hYab : Y a = Y b)
    (huniq : ∀ s ∈ Set.Ioo α β, ∀ s' ∈ Set.Ioo α β, s < s' → X s = X s' → Y s = Y s' →
      s = a ∧ s' = b)
    (hdet : deriv X a * deriv Y b - deriv X b * deriv Y a ≠ 0) :
    a ∈ Set.Ioo α σ ∧ b ∈ Set.Ioo σ β ∧
      (∀ s ∈ Set.Ioo α σ, ∀ s' ∈ Set.Ioo σ β, X s = X s' → X s < X a →
        0 < deriv Y σ * (Y s' - Y s)) ∧
      (∀ s ∈ Set.Ioo α σ, ∀ s' ∈ Set.Ioo σ β, X s = X s' → X a < X s →
        deriv Y σ * (Y s' - Y s) < 0) ∧
      0 < deriv Y σ * (deriv X a * deriv Y b - deriv X b * deriv Y a) := by
  have hXc : ContinuousOn X (Ioo α β) := hX.continuousOn
  have hYc : ContinuousOn Y (Ioo α β) := hY.continuousOn
  have hIl : Ioo α σ ⊆ Ioo α β := fun u hu => ⟨hu.1, hu.2.trans hσ.2⟩
  have hIr : Ioo σ β ⊆ Ioo α β := fun u hu => ⟨hσ.1.trans hu.1, hu.2⟩
  -- the first coordinate is strictly monotone on each side of the tip
  have hanti : StrictAntiOn X (Ioc α σ) :=
    strictAntiOn_of_deriv_neg (convex_Ioc α σ)
      (hXc.mono fun s hs => ⟨hs.1, hs.2.trans_lt hσ.2⟩) (by rwa [interior_Ioc])
  have hmono : StrictMonoOn X (Ico σ β) :=
    strictMonoOn_of_deriv_pos (convex_Ico σ β)
      (hXc.mono fun s hs => ⟨hσ.1.trans_le hs.1, hs.2⟩) (by rwa [interior_Ico])
  -- the two parameters of the double point lie on the two sides of the tip
  have haσ : a < σ := by
    by_contra h
    have h' : σ ≤ a := not_lt.1 h
    exact (hmono ⟨h', ha.2⟩ ⟨h'.trans hab.le, hb.2⟩ hab).ne hXab
  have hσb : σ < b := by
    by_contra h
    have h' : b ≤ σ := not_lt.1 h
    exact (hanti ⟨ha.1, hab.le.trans h'⟩ ⟨hb.1, h'⟩ hab).ne' hXab
  have haI : a ∈ Ioo α σ := ⟨ha.1, haσ⟩
  have hbI : b ∈ Ioo σ β := ⟨hσb, hb.2⟩
  -- two pairs of mirror parameters on the same side of the double point have the same sign
  have key : ∀ s ∈ Ioo α σ, ∀ s' ∈ Ioo σ β, X s = X s' → ∀ t ∈ Ioo α σ, ∀ t' ∈ Ioo σ β,
      X t = X t' → (X s < X a ∧ X t < X a) ∨ (X a < X s ∧ X a < X t) →
      0 < (Y s' - Y s) * (Y t' - Y t) := by
    intro s hs s' hs' hss t ht t' ht' htt hside
    by_contra hneg
    have hsub : uIcc s t ⊆ Ioo α σ := ordConnected_Ioo.uIcc_subset hs ht
    have hsub' : uIcc s' t' ⊆ Ioo σ β := ordConnected_Ioo.uIcc_subset hs' ht'
    have hex : ∃ u ∈ uIcc s t, ∃ u' ∈ uIcc s' t', X u = X u' ∧ Y u = Y u' := by
      rcases mul_nonpos_iff.1 (not_lt.1 hneg) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact exists_mirror_eq_of_le_of_le (hXc.mono (hsub.trans hIl))
          (hYc.mono (hsub.trans hIl)) (hXc.mono (hsub'.trans hIr)) (hYc.mono (hsub'.trans hIr))
          (hanti.antitoneOn.mono (hsub.trans Ioo_subset_Ioc_self))
          (hmono.injOn.mono (hsub'.trans Ioo_subset_Ico_self)) hss htt (sub_nonneg.1 h1)
          (sub_nonpos.1 h2)
      · rw [uIcc_comm s t] at hsub ⊢
        rw [uIcc_comm s' t'] at hsub' ⊢
        exact exists_mirror_eq_of_le_of_le (hXc.mono (hsub.trans hIl))
          (hYc.mono (hsub.trans hIl)) (hXc.mono (hsub'.trans hIr)) (hYc.mono (hsub'.trans hIr))
          (hanti.antitoneOn.mono (hsub.trans Ioo_subset_Ioc_self))
          (hmono.injOn.mono (hsub'.trans Ioo_subset_Ico_self)) htt hss (sub_nonneg.1 h2)
          (sub_nonpos.1 h1)
    obtain ⟨u, hu, u', hu', hXu, hYu⟩ := hex
    have hua : u = a := (huniq u (hIl (hsub hu)) u' (hIr (hsub' hu'))
      ((hsub hu).2.trans (hsub' hu').1) hXu hYu).1
    have hXa : X a ∈ uIcc (X s) (X t) :=
      hua ▸ (hanti.antitoneOn.mono (hsub.trans Ioo_subset_Ioc_self)).mapsTo_uIcc hu
    rcases hside with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd hXa.2 (not_le.2 (sup_lt_iff.2 ⟨h1, h2⟩))
    · exact absurd hXa.1 (not_le.2 (lt_inf_iff.2 ⟨h1, h2⟩))
  -- a pair of mirror parameters near the tip, where the sign is that of the velocity
  have hYd : ContinuousOn (deriv Y) (Ioo α β) :=
    hY.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hev : ∀ᶠ ζ in 𝓝 σ, ζ ∈ Ioo α β ∧ 0 < deriv Y σ * deriv Y ζ :=
    (isOpen_Ioo.eventually_mem hσ).and
      ((continuousAt_const.mul (hYd.continuousAt (isOpen_Ioo.mem_nhds hσ))).eventually
        (lt_mem_nhds (mul_self_pos.2 hYσ)))
  obtain ⟨l, u, hlu, hsubU⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
  have hsl : (l + σ) / 2 ∈ Ioo l σ := ⟨by linarith [hlu.1], by linarith [hlu.1]⟩
  have hsu : (σ + u) / 2 ∈ Ioo σ u := ⟨by linarith [hlu.2], by linarith [hlu.2]⟩
  have hslα : α < (l + σ) / 2 := (hsubU ⟨hsl.1, hsl.2.trans hlu.2⟩).1.1
  have hsuβ : (σ + u) / 2 < β := (hsubU ⟨hlu.1.trans hsu.1, hsu.2⟩).1.2
  have hσl : σ ∈ Ioc α σ := ⟨hσ.1, le_rfl⟩
  have hσr : σ ∈ Ico σ β := ⟨le_rfl, hσ.2⟩
  have h1 : X σ < X ((l + σ) / 2) := hanti ⟨hslα, hsl.2.le⟩ hσl hsl.2
  have h2 : X σ < X ((σ + u) / 2) := hmono hσr ⟨hsu.1.le, hsuβ⟩ hsu.1
  have h3 : X σ < X a := hanti ⟨haI.1, haI.2.le⟩ hσl haσ
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_between (lt_min h1 (lt_min h2 h3))
  obtain ⟨s₀, hs₀, hs₀x⟩ := intermediate_value_Ioo' hsl.2.le
    (hXc.mono fun z hz => ⟨hslα.trans_le hz.1, hz.2.trans_lt hσ.2⟩)
    ⟨hx₀, hx₀'.trans_le (min_le_left _ _)⟩
  obtain ⟨s₀', hs₀', hs₀'x⟩ := intermediate_value_Ioo hsu.1.le
    (hXc.mono fun z hz => ⟨hσ.1.trans_le hz.1, hz.2.trans_lt hsuβ⟩)
    ⟨hx₀, hx₀'.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hlt : s₀ < s₀' := hs₀.2.trans hs₀'.1
  have hIcc : Icc s₀ s₀' ⊆ Ioo l u := fun ζ hζ =>
    ⟨hsl.1.trans (hs₀.1.trans_le hζ.1), (hζ.2.trans_lt hs₀'.2).trans hsu.2⟩
  obtain ⟨ζ, hζ, hζe⟩ := exists_deriv_eq_slope Y hlt
    (hYc.mono fun z hz => (hsubU (hIcc hz)).1)
    ((hY.differentiableOn (by simp)).mono fun z hz => (hsubU (hIcc (Ioo_subset_Icc_self hz))).1)
  have href : 0 < deriv Y σ * (Y s₀' - Y s₀) := by
    have h4 : Y s₀' - Y s₀ = deriv Y ζ * (s₀' - s₀) := by
      have h5 : s₀' - s₀ ≠ 0 := (sub_pos.2 hlt).ne'
      rw [hζe]
      field_simp
    rw [h4, ← mul_assoc]
    exact mul_pos (hsubU (hIcc (Ioo_subset_Icc_self hζ))).2 (sub_pos.2 hlt)
  have hs₀I : s₀ ∈ Ioo α σ := ⟨hslα.trans hs₀.1, hs₀.2⟩
  have hs₀'I : s₀' ∈ Ioo σ β := ⟨hs₀'.1, hs₀'.2.trans hsuβ⟩
  have hs₀a : X s₀ < X a := by
    rw [hs₀x]
    exact hx₀'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- between the tip and the double point
  have hin : ∀ s ∈ Ioo α σ, ∀ s' ∈ Ioo σ β, X s = X s' → X s < X a →
      0 < deriv Y σ * (Y s' - Y s) := fun s hs s' hs' hss hsa =>
    pos_mul_of_mul_pos_of_mul_pos
      (key s hs s' hs' hss s₀ hs₀I s₀' hs₀'I (hs₀x.trans hs₀'x.symm) (Or.inl ⟨hsa, hs₀a⟩)) href
  -- the mirror parameter near the double point
  have hXb0 : 0 < deriv X b := hXr b hbI
  obtain ⟨m, hma, hmd, hmX⟩ := exists_local_mirror
    ((hX.contDiffAt (isOpen_Ioo.mem_nhds ha)).differentiableAt (by simp))
    ((hX.contDiffAt (isOpen_Ioo.mem_nhds hb)).hasStrictDerivAt (by simp)) hXb0.ne' hXab
  have hYa : HasDerivAt Y (deriv Y a) a :=
    ((hY.contDiffAt (isOpen_Ioo.mem_nhds ha)).differentiableAt (by simp)).hasDerivAt
  have hYb : HasDerivAt Y (deriv Y b) (m a) := by
    rw [hma]
    exact ((hY.contDiffAt (isOpen_Ioo.mem_nhds hb)).differentiableAt (by simp)).hasDerivAt
  have hD : HasDerivAt (fun s => Y (m s) - Y s)
      (deriv Y b * (deriv X a / deriv X b) - deriv Y a) a := (hYb.comp a hmd).sub hYa
  have hdX : (deriv Y b * (deriv X a / deriv X b) - deriv Y a) * deriv X b =
      deriv X a * deriv Y b - deriv X b * deriv Y a := by
    have h5 := hXb0.ne'
    field_simp
  have hd0 : deriv Y b * (deriv X a / deriv X b) - deriv Y a ≠ 0 := fun h =>
    hdet (by rw [← hdX, h, zero_mul])
  obtain ⟨hpos, hneg⟩ := eventually_sign_of_hasDerivAt hD
    (by rw [hma, hYab, sub_self]) hd0
  have hmc : ∀ᶠ s in 𝓝 a, m s ∈ Ioo σ β :=
    hmd.continuousAt.eventually (hma ▸ isOpen_Ioo.mem_nhds hbI)
  -- a pair of mirror parameters just inside the double point
  obtain ⟨sI, hsId, hsIX, hsIm, hsII⟩ := (hpos.and ((hmX.filter_mono nhdsWithin_le_nhds).and
    ((hmc.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT haσ)))).exists
  have hsII' : sI ∈ Ioo α σ := ⟨haI.1.trans hsII.1, hsII.2⟩
  have hsIa : X sI < X a := hanti ⟨haI.1, haI.2.le⟩ ⟨hsII'.1, hsII'.2.le⟩ hsII.1
  have hεd : 0 < deriv Y σ * (deriv Y b * (deriv X a / deriv X b) - deriv Y a) :=
    pos_mul_of_mul_pos_of_mul_pos hsId (hin sI hsII' (m sI) hsIm hsIX.symm hsIa)
  -- a pair of mirror parameters just outside the double point
  obtain ⟨sO, hsOd, hsOX, hsOm, hsOI⟩ := (hneg.and ((hmX.filter_mono nhdsWithin_le_nhds).and
    ((hmc.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT haI.1)))).exists
  have hsOI' : sO ∈ Ioo α σ := ⟨hsOI.1, hsOI.2.trans haσ⟩
  have hsOa : X a < X sO := hanti ⟨hsOI'.1, hsOI'.2.le⟩ ⟨haI.1, haI.2.le⟩ hsOI.2
  refine ⟨haI, hbI, hin, fun s hs s' hs' hss hsa => ?_, ?_⟩
  · have hk := key s hs s' hs' hss sO hsOI' (m sO) hsOm hsOX.symm (Or.inr ⟨hsa, hsOa⟩)
    have h6 : 0 < -(deriv Y b * (deriv X a / deriv X b) - deriv Y a) * (Y (m sO) - Y sO) := by
      rw [neg_mul]
      exact neg_pos.2 hsOd
    have h7 : 0 < -(Y s' - Y s) * (deriv Y b * (deriv X a / deriv X b) - deriv Y a) := by
      have h8 := pos_mul_of_mul_pos_of_mul_pos h6 hk
      rw [mul_neg] at h8
      rw [neg_mul]
      exact h8
    have h9 := pos_mul_of_mul_pos_of_mul_pos h7 hεd
    rw [mul_neg] at h9
    exact neg_pos.1 h9
  · rw [← hdX, ← mul_assoc]
    exact mul_pos hεd hXb0

end Diagram
