/-
Flows whose orbits are trapped on one side of a level, by the sign of a second function.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Convergence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# Trapped orbits

Let a level `h = 0` be crossed downwards where a function `s` is positive and upwards where it is
negative, and let `s` increase where it vanishes below the level.  Then below the level an orbit
with `0 ≤ s` stays so forwards, one with `s ≤ 0` backwards.  With Lyapunov functions on the two
halves below the level and one above it, every orbit converges in both directions.

## Main definitions and results

* `Canon.Sutured.IsTrapping`: the hypotheses; `IsTrapping.reverse`: they survive reversal.
* `Canon.Sutured.IsTrapping.mapsTo_forward`, `mapsTo_backward`: the trapping.
* `Canon.Sutured.IsTrapping.exists_tendsto_atTop`, `exists_tendsto_atBot`: the limits.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → M → M}

/-- Reversing the field reverses the rates. -/
theorem rateAlong_neg_field (u : M → ℝ) (x : M) :
    rateAlong (fun y => -X y) u x = -rateAlong X u x := map_neg _ _

/-- The negative of a function has the negative rate. -/
theorem rateAlong_neg_fun (u : M → ℝ) (x : M) :
    rateAlong X (fun y => -u y) x = -rateAlong X u x := by
  rw [rateAlong, rateAlong, show (fun y => -u y) = -u from rfl, mfderiv_neg]
  rfl

/-- The rate of a combination of two functions. -/
theorem rateAlong_mul_add {v w : M → ℝ} (hv : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) v)
    (hw : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) w) (κ : ℝ) (x : M) :
    rateAlong X (fun y => κ * v y + w y) x = κ * rateAlong X v x + rateAlong X w x := by
  rw [rateAlong, rateAlong, rateAlong, show (fun y => κ * v y + w y) = κ • v + w from rfl,
    (((hv x).hasMFDerivAt.const_smul κ).add (hw x).hasMFDerivAt).mfderiv]
  rfl

/-- Where a function has positive derivative it is smaller just before and larger just after. -/
theorem eventually_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (hd : 0 < d) : (∀ᶠ t in 𝓝[<] a, f t < f a) ∧ ∀ᶠ t in 𝓝[>] a, f a < f t := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hf).eventually (lt_mem_nhds hd)
  refine ⟨?_, ?_⟩
  · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t (ht : t < a) => ht.ne),
      self_mem_nhdsWithin] with t ht (hta : t < a)
    rw [slope_def_field, div_pos_iff] at ht
    rcases ht with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith
  · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun t (ht : a < t) => ht.ne'),
      self_mem_nhdsWithin] with t ht (hta : a < t)
    rw [slope_def_field, div_pos_iff] at ht
    rcases ht with ⟨h', _⟩ | ⟨_, h'⟩ <;> linarith

/-- A field with two halves below the level `h = 0`, on which orbits are trapped forwards and
backwards, and with Lyapunov functions on these halves and above the level. -/
structure IsTrapping (X : M → EuclideanSpace ℝ (Fin 3)) (h s u : M → ℝ) (κ : ℝ) : Prop where
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s
  contMDiff_level : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u
  rate_edge : ∀ x, h x = 0 →
    (0 < s x → rateAlong X h x < 0) ∧ (s x < 0 → 0 < rateAlong X h x)
  rate_sign : ∀ x, h x ≤ 0 → s x = 0 → 0 < rateAlong X s x
  rate_forward : ∀ x, h x ≤ 0 → 0 ≤ s x → 0 ≤ κ * rateAlong X s x - rateAlong X h x
  rate_backward : ∀ x, h x ≤ 0 → s x ≤ 0 → 0 ≤ κ * rateAlong X s x + rateAlong X h x
  finite_forward :
    {x | h x ≤ 0 ∧ 0 ≤ s x ∧ κ * rateAlong X s x - rateAlong X h x = 0}.Finite
  finite_backward :
    {x | h x ≤ 0 ∧ s x ≤ 0 ∧ κ * rateAlong X s x + rateAlong X h x = 0}.Finite
  rate_level : ∀ x, 0 ≤ h x → 0 ≤ rateAlong X u x
  finite_level : {x | 0 ≤ h x ∧ rateAlong X u x = 0}.Finite
  dense_forward : {x | h x ≤ 0 ∧ 0 ≤ s x} ⊆ closure {x | h x < 0 ∧ 0 < s x}
  dense_backward : {x | h x ≤ 0 ∧ s x ≤ 0} ⊆ closure {x | h x < 0 ∧ s x < 0}

namespace IsTrapping

variable {h s u : M → ℝ} {κ : ℝ} (hT : IsTrapping X h s u κ)
include hT

/-- The reversed field is trapped, with the signs exchanged. -/
theorem reverse : IsTrapping (fun x => -X x) h (fun x => -s x) (fun x => -u x) κ where
  contMDiff_height := hT.contMDiff_height
  contMDiff_sign := hT.contMDiff_sign.neg
  contMDiff_level := hT.contMDiff_level.neg
  rate_edge x hx := by
    simp only [rateAlong_neg_field, Left.neg_pos_iff, neg_lt_zero]
    exact ⟨(hT.rate_edge x hx).2, (hT.rate_edge x hx).1⟩
  rate_sign x hx hs := by
    simp only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg]
    exact hT.rate_sign x hx (neg_eq_zero.1 hs)
  rate_forward x hx hs := by
    simp only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg, sub_neg_eq_add]
    exact hT.rate_backward x hx (neg_nonneg.1 hs)
  rate_backward x hx hs := by
    simp only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg, ← sub_eq_add_neg]
    exact hT.rate_forward x hx (neg_nonpos.1 hs)
  finite_forward := by
    simpa only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg, sub_neg_eq_add, neg_nonneg]
      using hT.finite_backward
  finite_backward := by
    simpa only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg, ← sub_eq_add_neg, neg_nonpos]
      using hT.finite_forward
  rate_level x hx := by
    simpa only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg] using hT.rate_level x hx
  finite_level := by
    simpa only [rateAlong_neg_field, rateAlong_neg_fun, neg_neg] using hT.finite_level
  dense_forward := by simpa only [neg_nonneg, neg_pos, Left.neg_pos_iff] using hT.dense_backward
  dense_backward := by simpa only [neg_nonpos, neg_lt_zero] using hT.dense_forward

variable [IsManifold (𝓡 3) ∞ M] (hφ : IsFlowOf φ X)
include hφ

/-- Strictly below the level and with positive sign an orbit stays so. -/
theorem mapsTo_interior {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (φ t) {x | h x < 0 ∧ 0 < s x} {x | h x < 0 ∧ 0 < s x} := by
  intro x hx
  by_contra hbad
  set f := fun τ => h (φ τ x) with hf
  set g := fun τ => s (φ τ x) with hg
  have hdf : ∀ τ, HasDerivAt f (rateAlong X h (φ τ x)) τ :=
    hasDerivAt_flow hφ hT.contMDiff_height x
  have hdg : ∀ τ, HasDerivAt g (rateAlong X s (φ τ x)) τ :=
    hasDerivAt_flow hφ hT.contMDiff_sign x
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun τ => (hdf τ).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun τ => (hdg τ).continuousAt
  set A := Icc 0 t ∩ ({τ | 0 ≤ f τ} ∪ {τ | g τ ≤ 0})
  have hA : IsClosed A := isClosed_Icc.inter
    ((isClosed_le continuous_const hfc).union (isClosed_le hgc continuous_const))
  have hne : A.Nonempty := ⟨t, right_mem_Icc.2 ht, by
    by_contra! hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
    exact hbad hno⟩
  obtain ⟨⟨h0, -⟩, hτ⟩ := hA.csInf_mem hne ⟨0, fun τ hτ => hτ.1.1⟩
  set τ₀ := sInf A
  have hpos : 0 < τ₀ := by
    refine h0.lt_of_ne fun e => ?_
    rw [← e] at hτ
    simp only [mem_union, mem_ofPred_eq, hf, hg, hφ.map_zero] at hτ
    rcases hτ with h' | h' <;> linarith [hx.1, hx.2]
  have hbefore : ∀ᶠ τ in 𝓝[<] τ₀, f τ < 0 ∧ 0 < g τ := by
    filter_upwards [Ioo_mem_nhdsLT hpos] with τ hτ'
    by_contra hno
    have hτA : τ ∈ A := ⟨⟨hτ'.1.le, hτ'.2.le.trans ((csInf_le ⟨0, fun τ hτ => hτ.1.1⟩
      hne.some_mem).trans hne.some_mem.1.2)⟩, by
        simp only [not_and_or, not_lt] at hno
        exact hno⟩
    linarith [csInf_le (⟨0, fun τ hτ => hτ.1.1⟩ : BddBelow A) hτA, hτ'.2]
  have hfle : f τ₀ ≤ 0 := le_of_tendsto (hfc.continuousWithinAt (s := Iio τ₀) (x := τ₀))
    (hbefore.mono fun τ hτ => hτ.1.le)
  have hgle : 0 ≤ g τ₀ := ge_of_tendsto (hgc.continuousWithinAt (s := Iio τ₀) (x := τ₀))
    (hbefore.mono fun τ hτ => hτ.2.le)
  rcases hgle.eq_or_lt with e | e
  · obtain ⟨τ, h1, h2⟩ :=
      ((eventually_lt_of_hasDerivAt_pos (hdg τ₀) (hT.rate_sign _ hfle e.symm)).1.and hbefore).exists
    linarith [h2.2]
  · have ef : f τ₀ = 0 := by
      rcases hτ with h' | h'
      · exact le_antisymm hfle h'
      · exact absurd h' (not_le.2 e)
    have hd : 0 < -rateAlong X h (φ τ₀ x) := neg_pos.2 ((hT.rate_edge _ ef).1 e)
    obtain ⟨τ, h1, h2⟩ :=
      ((eventually_lt_of_hasDerivAt_pos ((hdf τ₀).neg) hd).1.and hbefore).exists
    simp only [Pi.neg_apply] at h1
    linarith [h2.1]

/-- Below the level and with non-negative sign an orbit stays so. -/
theorem mapsTo_forward {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (φ t) {x | h x ≤ 0 ∧ 0 ≤ s x} {x | h x ≤ 0 ∧ 0 ≤ s x} := by
  intro x hx
  have hc : Continuous (φ t) := hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 := ((hT.mapsTo_interior hφ ht).closure hc) (hT.dense_forward hx)
  exact closure_minimal (fun y (hy : h y < 0 ∧ 0 < s y) =>
      (⟨hy.1.le, hy.2.le⟩ : y ∈ {x | h x ≤ 0 ∧ 0 ≤ s x}))
    ((isClosed_le hT.contMDiff_height.continuous continuous_const).inter
      (isClosed_le continuous_const hT.contMDiff_sign.continuous)) h1

/-- Below the level and with non-positive sign an orbit stays so backwards. -/
theorem mapsTo_backward {t : ℝ} (ht : t ≤ 0) :
    MapsTo (φ t) {x | h x ≤ 0 ∧ s x ≤ 0} {x | h x ≤ 0 ∧ s x ≤ 0} := fun x hx => by
  simpa [neg_nonneg] using
    (hT.reverse.mapsTo_forward hφ.reverse (t := -t) (by linarith)) (x := x)
      (by simpa [neg_nonneg] using hx)

variable [CompactSpace M] [T2Space M]

/-- An orbit which gets below the level with non-negative sign converges to a zero of the field
there. -/
theorem exists_tendsto_forward {x : M} {t₀ : ℝ} (hx : h (φ t₀ x) ≤ 0) (hs : 0 ≤ s (φ t₀ x)) :
    ∃ p, (h p ≤ 0 ∧ 0 ≤ s p) ∧ X p = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  have hv := hT.contMDiff_sign.mdifferentiable (by simp)
  have hw := hT.contMDiff_height.neg.mdifferentiable (by simp)
  have hrate : ∀ y, rateAlong X (fun y => κ * s y + -h y) y =
      κ * rateAlong X s y - rateAlong X h y := fun y => by
    rw [rateAlong_mul_add hv hw, rateAlong_neg_fun, ← sub_eq_add_neg]
  obtain ⟨p, hp, hp0, -, hlim⟩ := exists_tendsto_of_rateAlong_nonneg hφ (T₀ := t₀)
    (C := {x | h x ≤ 0 ∧ 0 ≤ s x})
    ((isClosed_le hT.contMDiff_height.continuous continuous_const).inter
      (isClosed_le continuous_const hT.contMDiff_sign.continuous))
    (x := x) (fun t ht => by
      have := hT.mapsTo_forward hφ (t := t - t₀) (by linarith) (x := φ t₀ x) ⟨hx, hs⟩
      rwa [← hφ.map_add, sub_add_cancel] at this)
    (u := fun y => κ * s y + -h y)
    ((contMDiff_const.mul hT.contMDiff_sign).add hT.contMDiff_height.neg)
    (fun y hy => by rw [hrate]; exact hT.rate_forward y hy.1 hy.2)
    (hT.finite_forward.subset fun y hy => ⟨hy.1.1, hy.1.2, by rw [← hrate]; exact hy.2⟩)
  exact ⟨p, hp, hp0, hlim⟩

/-- An orbit which gets below the level with non-positive sign converges backwards to a zero of
the field there. -/
theorem exists_tendsto_backward {x : M} {t₀ : ℝ} (hx : h (φ t₀ x) ≤ 0) (hs : s (φ t₀ x) ≤ 0) :
    ∃ p, (h p ≤ 0 ∧ s p ≤ 0) ∧ X p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hp0, hlim⟩ := hT.reverse.exists_tendsto_forward hφ.reverse (x := x) (t₀ := -t₀)
    (by simpa using hx) (by simpa using hs)
  exact ⟨p, by simpa [neg_nonneg] using hp, neg_eq_zero.1 hp0,
    by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

omit [CompactSpace M] [T2Space M] in
/-- An orbit which is never below the level with non-negative sign and is somewhere above the level
stays above from then on. -/
theorem nonneg_of_forall {x : M} (hno : ∀ t, h (φ t x) ≤ 0 → s (φ t x) < 0) {t₀ : ℝ}
    (h0 : 0 < h (φ t₀ x)) {t : ℝ} (ht : t₀ ≤ t) : 0 ≤ h (φ t x) := by
  by_contra! hlt
  have := hT.mapsTo_backward hφ (t := t₀ - t) (by linarith) (x := φ t x)
    ⟨hlt.le, (hno t hlt.le).le⟩
  rw [← hφ.map_add, sub_add_cancel] at this
  linarith [this.1]

/-- Every orbit converges forwards to a zero of the field. -/
theorem exists_tendsto_atTop (x : M) :
    ∃ p, X p = 0 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  by_cases hin : ∃ t, h (φ t x) ≤ 0 ∧ 0 ≤ s (φ t x)
  · obtain ⟨t₀, h1, h2⟩ := hin
    obtain ⟨p, -, hp⟩ := hT.exists_tendsto_forward hφ h1 h2
    exact ⟨p, hp⟩
  push Not at hin
  by_cases hup : ∃ t, 0 < h (φ t x)
  · obtain ⟨t₀, h0⟩ := hup
    obtain ⟨p, -, hp0, -, hlim⟩ := exists_tendsto_of_rateAlong_nonneg hφ (C := {y | 0 ≤ h y})
      (isClosed_le continuous_const hT.contMDiff_height.continuous) (T₀ := t₀) (x := x)
      (fun t ht => hT.nonneg_of_forall hφ hin h0 ht) hT.contMDiff_level hT.rate_level
      hT.finite_level
    exact ⟨p, hp0, hlim⟩
  push Not at hup
  have hv := hT.contMDiff_sign.mdifferentiable (by simp)
  have hw := hT.contMDiff_height.mdifferentiable (by simp)
  obtain ⟨p, -, hp0, -, hlim⟩ := exists_tendsto_of_rateAlong_nonneg hφ
    (C := {y | h y ≤ 0 ∧ s y ≤ 0})
    ((isClosed_le hT.contMDiff_height.continuous continuous_const).inter
      (isClosed_le hT.contMDiff_sign.continuous continuous_const))
    (T₀ := 0) (x := x) (fun t _ => ⟨hup t, (hin t (hup t)).le⟩)
    (u := fun y => κ * s y + h y)
    ((contMDiff_const.mul hT.contMDiff_sign).add hT.contMDiff_height)
    (fun y hy => by rw [rateAlong_mul_add hv hw]; exact hT.rate_backward y hy.1 hy.2)
    (hT.finite_backward.subset fun y hy =>
      ⟨hy.1.1, hy.1.2, by rw [← rateAlong_mul_add hv hw]; exact hy.2⟩)
  exact ⟨p, hp0, hlim⟩

/-- Every orbit converges backwards to a zero of the field. -/
theorem exists_tendsto_atBot (x : M) :
    ∃ p, X p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  obtain ⟨p, hp, hlim⟩ := hT.reverse.exists_tendsto_atTop hφ.reverse x
  exact ⟨p, neg_eq_zero.1 hp, by simpa [Function.comp_def] using hlim.comp tendsto_neg_atBot_atTop⟩

end IsTrapping

end Canon.Sutured

end
