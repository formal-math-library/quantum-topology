/-
Values of Morse functions which differ in a band of values.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.PartReparam
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.ValueUnique
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Values and bands

When two Morse functions agree outside a band of values, between two regular levels, and their
values on the band agree, their values agree: the cuts of the one function at the two levels are
cuts of the other.  Shifting and stretching the interval of values keeps the value.

## Main results

* `BordismPresentation.IsPart.congr_of_band`: parts outside a band.
* `BordismPresentation.Surgery.IsCut.congr_of_band`: cuts outside a band.
* `BordismPresentation.Surgery.Rules.HasValue.band`: values which differ in a band.
* `BordismPresentation.Surgery.Rules.HasValue.add_const`: shifted values.
* `BordismPresentation.Surgery.Rules.HasValue.exists_stretch`: stretched intervals.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter CategoryTheory BordismB

noncomputable section

namespace BordismPresentation

section Parts

variable {m : ℕ} {M N A B : ClosedOrientedManifold m} {W : BordismB M N} {g g' : W.carrier → ℝ}
  {c d α β : ℝ} {V : BordismB A B} {j : V.carrier → W.carrier}

/-- When two functions agree outside a band of values, the parts of the one between levels
outside the band are parts of the other. -/
theorem IsPart.congr_of_band (h : IsPart W g c d V j) (hc : c ∉ Ioo α β) (hd : d ∉ Ioo α β)
    (heq : ∀ x, g x ∉ Ioo α β ∨ g' x ∉ Ioo α β → g' =ᶠ[𝓝 x] g) : IsPart W g' c d V j := by
  have hval : ∀ x, g' x ≠ g x → g x ∈ Ioo α β ∧ g' x ∈ Ioo α β := fun x hne =>
    ⟨by_contra fun h' => hne (heq x (Or.inl h')).self_of_nhds,
      by_contra fun h' => hne (heq x (Or.inr h')).self_of_nhds⟩
  have hiff : ∀ (I : Set ℝ), (∀ s t, s ∈ Ioo α β → t ∈ Ioo α β → s ∈ I → t ∈ I) → ∀ x,
      g' x ∈ I ↔ g x ∈ I := fun I hI x => by
    by_cases hne : g' x = g x
    · rw [hne]
    · obtain ⟨h1, h2⟩ := hval x hne
      exact ⟨hI _ _ h2 h1, hI _ _ h1 h2⟩
  have hpos : ∀ s t, s ∈ Ioo α β → t ∈ Ioo α β → ∀ e, e ∉ Ioo α β → (e < s → e < t) ∧
      (s < e → t < e) := fun s t hs ht e he =>
    ⟨fun h1 => (not_lt.1 fun h2 => he ⟨h2, h1.trans hs.2⟩).trans_lt ht.1,
      fun h1 => ht.2.trans_le (not_lt.1 fun h2 => he ⟨hs.1.trans h1, h2⟩)⟩
  refine h.congr (Set.ext (hiff (Icc c d) fun s t hs ht hm => ?_))
    (fun x hx => (hiff (Ioo c d) (fun s t hs ht hm => ?_) x).2 hx)
    fun x hx => heq x (Or.inl (hx.elim (fun e => e ▸ hc) fun e => e ▸ hd))
  · exact ⟨((hpos s t hs ht c hc).1 (hm.1.lt_of_ne fun e => hc (e ▸ hs))).le,
      ((hpos s t hs ht d hd).2 (hm.2.lt_of_ne fun e => hd (e ▸ hs))).le⟩
  · exact ⟨(hpos s t hs ht c hc).1 hm.1, (hpos s t hs ht d hd).2 hm.2⟩

end Parts

namespace Surgery

universe v u

variable {L M K : ClosedOrientedManifold 2} {W : BordismB L M} {a b c : ℝ}
  {W₁ : BordismB L K} {W₂ : BordismB K M} {j₁ : W₁.carrier → W.carrier}
  {j₂ : W₂.carrier → W.carrier}

/-- When two functions agree outside a band of values, the cuts of the one at levels outside the
band are cuts of the other. -/
theorem IsCut.congr_of_band {g g' : W.carrier → ℝ} {α β : ℝ}
    (h : IsCut W g a c b W₁ W₂ j₁ j₂) (ha : a ∉ Ioo α β) (hc : c ∉ Ioo α β) (hb : b ∉ Ioo α β)
    (heq : ∀ x, g x ∉ Ioo α β ∨ g' x ∉ Ioo α β → g' =ᶠ[𝓝 x] g) :
    IsCut W g' a c b W₁ W₂ j₁ j₂ :=
  ⟨h.isPart_left.congr_of_band ha hc heq, h.isPart_right.congr_of_band hc hb heq, h.apply_inEnd,
    h.apply_outEnd, h.seam, h.mk_comp_mk⟩

/-- An increasing reparametrisation of the values which is a translation near the three levels
carries a cut to a cut. -/
theorem IsCut.reparam {f : W.carrier → ℝ} {φ : ℝ → ℝ} (h : IsCut W f a c b W₁ W₂ j₁ j₂)
    (hmono : StrictMono φ) (ha : φ =ᶠ[𝓝 a] fun t => t + (φ a - a))
    (hc : φ =ᶠ[𝓝 c] fun t => t + (φ c - c)) (hb : φ =ᶠ[𝓝 b] fun t => t + (φ b - b)) :
    IsCut W (φ ∘ f) (φ a) (φ c) (φ b) W₁ W₂ j₁ j₂ :=
  ⟨h.isPart_left.reparam hmono ha hc, h.isPart_right.reparam hmono hc hb, h.apply_inEnd,
    h.apply_outEnd, h.seam, h.mk_comp_mk⟩

namespace Rules.HasValue

variable {D : Type u} [Category.{v} D] {R : Rules D}

/-- **Values which differ in a band.**  Two Morse functions which agree outside a band of values
between regular levels have the same value, when their parts in the band have the same value. -/
theorem band {g g' : W.carrier → ℝ} {α β : ℝ} {v : R.obj L ⟶ R.obj M}
    (hg : IsMorseFunctionOn W g a b) (hg' : IsMorseFunctionOn W g' a b) (haα : a < α)
    (hαβ : α < β) (hβb : β < b)
    (heq : ∀ x, g x ∉ Ioo α β ∨ g' x ∉ Ioo α β → g' =ᶠ[𝓝 x] g)
    (hα : ∀ x, g x = α → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x)
    (hβ : ∀ x, g x = β → ¬ Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g x)
    (hmid : ∀ (A B : ClosedOrientedManifold 2) (V : BordismB A B) (j : V.carrier → W.carrier),
      IsPart W g α β V j → IsPart W g' α β V j → ∀ w w' : R.obj A ⟶ R.obj B,
      R.HasValue V (g ∘ j) α β w → R.HasValue V (g' ∘ j) α β w' → w = w')
    (h : R.HasValue W g a b v)
    (hinj' : InjOn g' {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) g' x}) :
    R.HasValue W g' a b v := by
  have hinj := h.injOn
  have ha : a ∉ Ioo α β := fun h1 => lt_asymm haα h1.1
  have hb : b ∉ Ioo α β := fun h1 => lt_asymm hβb h1.2
  have hα' : α ∉ Ioo α β := fun h1 => lt_irrefl _ h1.1
  have hβ' : β ∉ Ioo α β := fun h1 => lt_irrefl _ h1.2
  obtain ⟨K, W₁, W₂, j₁, j₂, hcut⟩ := hg.exists_isCut haα (hαβ.trans hβb) hα
  have hcut' := hcut.congr_of_band ha hα' hb heq
  obtain ⟨hM₁, hcr₁⟩ := hcut.isPart_left.isMorseFunctionOn hg
  obtain ⟨hM₂, hcr₂⟩ := hcut.isPart_right.isMorseFunctionOn hg
  obtain ⟨hM₂', hcr₂'⟩ := hcut'.isPart_right.isMorseFunctionOn hg'
  have hi₁ : InjOn (g ∘ j₁) {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (g ∘ j₁) x} :=
    hcr₁ ▸ hinj.comp hcut.isPart_left.injective.injOn (mapsTo_preimage _ _)
  have hi₂ : InjOn (g ∘ j₂) {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (g ∘ j₂) x} :=
    hcr₂ ▸ hinj.comp hcut.isPart_right.injective.injOn (mapsTo_preimage _ _)
  have hi₂' : InjOn (g' ∘ j₂) {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (g' ∘ j₂) x} :=
    hcr₂' ▸ hinj'.comp hcut.isPart_right.injective.injOn (mapsTo_preimage _ _)
  have heq₁ : g' ∘ j₁ = g ∘ j₁ := funext fun x => (heq _ (Or.inl fun h1 =>
    not_lt.2 (hcut.isPart_left.apply_mem_Icc x).2 h1.1)).self_of_nhds
  have heq₂ : ∀ x, (g ∘ j₂) x ∉ Ioo α β ∨ (g' ∘ j₂) x ∉ Ioo α β →
      g' ∘ j₂ =ᶠ[𝓝 x] g ∘ j₂ := fun x hx =>
    hcut.isPart_right.contMDiff.continuous.continuousAt.eventually (heq (j₂ x) hx)
  obtain ⟨K', U₁, U₂, k₁, k₂, hcut₂⟩ := hM₂.exists_isCut hαβ hβb
    fun x hx hx' => hβ (j₂ x) hx (hcr₂.le hx' :)
  have hcut₂' := hcut₂.congr_of_band (g' := g' ∘ j₂) hα' hβ' hb heq₂
  obtain ⟨hN₁, hd₁⟩ := hcut₂.isPart_left.isMorseFunctionOn hM₂
  obtain ⟨hN₂, hd₂⟩ := hcut₂.isPart_right.isMorseFunctionOn hM₂
  obtain ⟨hN₁', hd₁'⟩ := hcut₂'.isPart_left.isMorseFunctionOn hM₂'
  obtain ⟨v₁, hv₁⟩ := exists_hasValue (R := R) hM₁ hi₁
  obtain ⟨w, hw⟩ := exists_hasValue (R := R) hN₁
    (hd₁ ▸ hi₂.comp hcut₂.isPart_left.injective.injOn (mapsTo_preimage _ _))
  obtain ⟨w', hw'⟩ := exists_hasValue (R := R) hN₁'
    (hd₁' ▸ hi₂'.comp hcut₂.isPart_left.injective.injOn (mapsTo_preimage _ _))
  obtain ⟨u, hu⟩ := exists_hasValue (R := R) hN₂
    (hd₂ ▸ hi₂.comp hcut₂.isPart_right.injective.injOn (mapsTo_preimage _ _))
  obtain rfl : w = w' := hmid K K' U₁ (j₂ ∘ k₁)
    (hcut.isPart_right.comp hcut₂.isPart_left le_rfl hβb.le)
    (hcut'.isPart_right.comp hcut₂'.isPart_left le_rfl hβb.le) w w' hw hw'
  have heq₃ : (g' ∘ j₂) ∘ k₂ = (g ∘ j₂) ∘ k₂ := funext fun x => (heq _ (Or.inl fun h1 =>
    not_lt.2 (hcut₂.isPart_right.apply_mem_Icc x).1 h1.2)).self_of_nhds
  obtain rfl : v = v₁ ≫ (w ≫ u) :=
    h.unique (HasValue.comp hg hinj hcut hv₁ (HasValue.comp hM₂ hi₂ hcut₂ hw hu))
  exact HasValue.comp hg' hinj' hcut' (by rw [heq₁]; exact hv₁)
    (HasValue.comp hM₂' hi₂' hcut₂' hw' (by rw [heq₃]; exact hu))

/-- **Shifting the values** by a constant keeps the value. -/
theorem add_const {f : W.carrier → ℝ} {v : R.obj L ⟶ R.obj M} (h : R.HasValue W f a b v)
    (s : ℝ) : R.HasValue W (fun x => f x + s) (a + s) (b + s) v := by
  have hev : ∀ t : ℝ, (· + s) =ᶠ[𝓝 t] fun u => u + ((t + s) - t) := fun t =>
    Eventually.of_forall fun u => by simp
  have hd : ∀ t : ℝ, deriv (fun u : ℝ => u + s) t ≠ 0 := fun t => by
    rw [deriv_add_const, deriv_id'']
    exact one_ne_zero
  have hmor : ∀ {L M : ClosedOrientedManifold 2} {W : BordismB L M} {f : W.carrier → ℝ} {a b : ℝ},
      IsMorseFunctionOn W f a b → IsMorseFunctionOn W (fun x => f x + s) (a + s) (b + s) ∧
        {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (fun x => f x + s) x} =
          {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x} :=
    fun hf => hf.reparam (φ := (· + s)) (contDiff_id.add contDiff_const)
      (strictMono_id.add_const s) hd (hev _) (hev _) fun _ _ => hev _
  induction h with
  | regular h hC hx => exact .regular (hmor h).1 ((hmor h).2.trans hC) hx
  | single h hC hP => exact .single (hmor h).1 ((hmor h).2.trans hC) (hP.add_const s)
  | cut h hcut hne₁ hne₂ _ _ ih₁ ih₂ =>
    refine .cut (hmor h).1 (hcut.reparam (φ := (· + s)) (strictMono_id.add_const s) (hev _)
      (hev _) (hev _)) ?_ ?_ ih₁ ih₂
    · exact (hmor (hcut.isPart_left.isMorseFunctionOn h).1).2.symm ▸ hne₁
    · exact (hmor (hcut.isPart_right.isMorseFunctionOn h).1).2.symm ▸ hne₂

/-- **Stretching the interval of values**: on a longer interval some function has the same
value. -/
theorem exists_stretch {f : W.carrier → ℝ} {v : R.obj L ⟶ R.obj M} {a' b' : ℝ}
    (h : R.HasValue W f a b v) (hlen : b - a ≤ b' - a') :
    ∃ g : W.carrier → ℝ, R.HasValue W g a' b' v := by
  have hf := h.isMorseFunctionOn
  have hinj := h.injOn
  obtain ⟨l, ⟨hlb, hlC⟩, hal⟩ : ∃ l, (l < b ∧
      ∀ x ∈ {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) f x}, l < f x) ∧ a < l :=
    ((((eventually_lt_nhds hf.lt).and ((hf.finite_criticalPoints).eventually_all.2 fun x hx =>
      eventually_lt_nhds (hf.apply_mem_Ioo_of_isCriticalPoint hx).1)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi a))).exists
  obtain ⟨l₀, hal₀, hl₀l⟩ := exists_between hal
  obtain ⟨l₁, hl₀l₁, hl₁l⟩ := exists_between hl₀l
  let τ : ℝ → ℝ := fun t => Real.smoothTransition ((t - l₀) / (l₁ - l₀))
  let φ : ℝ → ℝ := fun t => t + (b' - a' - (b - a)) * τ t + (a' - a)
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hτm : Monotone τ := fun s t hst => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hl₀l₁).le)
  have hτ0 : ∀ t ≤ l₀, τ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 hl₀l₁).le)
  have hτ1 : ∀ t, l₁ ≤ t → τ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hl₀l₁)).2 (by linarith))
  have hmono : StrictMono φ := fun s t hst => by
    have := mul_le_mul_of_nonneg_left (hτm hst.le) (sub_nonneg.2 hlen)
    simp only [φ]
    linarith
  have hd : ∀ t, deriv φ t ≠ 0 := fun t => by
    have h1 : HasDerivAt φ (1 + (b' - a' - (b - a)) * deriv τ t) t :=
      ((hasDerivAt_id t).add (((hτs.differentiable (by simp)) t).hasDerivAt.const_mul _)).add_const
        _
    rw [h1.deriv]
    linarith [mul_nonneg (sub_nonneg.2 hlen) (hτm.deriv_nonneg (x := t))]
  have hev1 : ∀ t, l₁ < t → φ =ᶠ[𝓝 t] fun u => u + (φ t - t) := fun t ht => by
    filter_upwards [eventually_gt_nhds ht] with u hu
    simp only [φ, hτ1 t ht.le, hτ1 u hu.le]
    ring
  have hev0 : φ =ᶠ[𝓝 a] fun u => u + (φ a - a) := by
    filter_upwards [eventually_lt_nhds hal₀] with u hu
    simp only [φ, hτ0 a hal₀.le, hτ0 u hu.le]
    ring
  have hφa : φ a = a' := by simp only [φ, hτ0 a hal₀.le]; ring
  have hφb : φ b = b' := by simp only [φ, hτ1 b (by linarith)]; ring
  obtain ⟨hg, hgC⟩ := hf.reparam (φ := φ)
    ((contDiff_id.add (contDiff_const.mul hτs)).add contDiff_const) hmono hd hev0
    (hev1 b (by linarith)) fun x hx => hev1 _ (hl₁l.trans (hlC x hx))
  obtain ⟨K, W₁, W₂, j₁, j₂, hcut⟩ := hf.exists_isCut hal hlb fun x hx hx' =>
    (hlC x hx').ne' hx
  have hcut' := hcut.reparam hmono hev0 (hev1 l hl₁l) (hev1 b (by linarith))
  obtain ⟨hM₁, hcr₁⟩ := hcut.isPart_left.isMorseFunctionOn hf
  obtain ⟨hM₁', hcr₁'⟩ := hcut'.isPart_left.isMorseFunctionOn hg
  obtain ⟨hM₂, hcr₂⟩ := hcut.isPart_right.isMorseFunctionOn hf
  have hC₁ : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (f ∘ j₁) x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx =>
      not_lt.2 (hcut.isPart_left.apply_mem_Icc x).2 (hlC _ (hcr₁.le hx))
  have hC₁' : {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) ((φ ∘ f) ∘ j₁) x} = ∅ := by
    rw [hcr₁', hgC, ← hcr₁, hC₁]
  obtain ⟨v₂, hv₂⟩ := exists_hasValue (R := R) hM₂
    (hcr₂ ▸ hinj.comp hcut.isPart_right.injective.injOn (mapsTo_preimage _ _))
  obtain rfl := h.unique (HasValue.comp hf hinj hcut
    (.regular hM₁ hC₁ (hM₁.diffeoClasses_mk (eq_empty_iff_forall_notMem.1 hC₁))) hv₂)
  have hginj : InjOn (φ ∘ f) {x | Manifold.IsCriticalPoint (𝓡∂ (2 + 1)) (φ ∘ f) x} := by
    rw [hgC]
    exact hmono.injective.comp_injOn hinj
  refine ⟨φ ∘ f, ?_⟩
  rw [← hφa, ← hφb]
  refine HasValue.comp hg hginj hcut' (.regular hM₁' hC₁' _) ?_
  have hfun : (φ ∘ f) ∘ j₂ = fun x => (f ∘ j₂) x + (φ l - l) := funext fun x => by
    have hx := (hcut.isPart_right.apply_mem_Icc x).1
    simp only [comp_apply, φ, hτ1 (f (j₂ x)) (hl₁l.le.trans hx), hτ1 l hl₁l.le]
    ring
  have hb' : φ b = b + (φ l - l) := by
    simp only [φ, hτ1 b (by linarith), hτ1 l hl₁l.le]
    ring
  rw [hfun, hb', show φ l = l + (φ l - l) by ring]
  simpa using hv₂.add_const (φ l - l)

end Rules.HasValue

end Surgery

end BordismPresentation
