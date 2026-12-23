/-
Transport of products of framings along a pair of families of linear maps.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Borders
import Canon.Lemmas.InstantonFloer.FramingChain

/-!
# Transported signs of products

Two families of linear maps carry products of framings with the product of the signs, up to
moving added places of the first past the second.  The two families need not have framings on the
same intervals: their chains are cut where they meet.

## Main results

* `FarFloer.Signs.framingChain_productBorder`: chains of products.
* `FarFloer.Signs.transportSign_productBorder`: transported signs multiply.
-/

open Set SingularInstanton

noncomputable section

namespace FarFloer.Signs

variable {U T U' T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']
  {D : ℝ → U → T} {D' : ℝ → U' → T'} {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
  {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0 : Set (U → ℝ)} {Q0' : Set (U' → ℝ)}
  {a b : ℝ}

/-- Signs of moves compose when the places moved past have one parity. -/
theorem neg_one_pow_move {k l m e e' : ℕ} (h : Even (e + e')) :
    (-1 : ℤ) ^ ((k + l) * e) * (-1) ^ ((l + m) * e') = (-1) ^ ((k + m) * e) := by
  have h1 : Even ((k + l) * e + (l + m) * e' + (k + m) * e) := by
    rw [show (k + l) * e + (l + m) * e' + (k + m) * e = 2 * (k * e) + (l + m) * (e + e') by ring]
    exact (even_two_mul _).add (h.mul_left _)
  have h2 := h1.neg_one_pow (α := ℤ)
  rw [pow_add, pow_add] at h2
  rcases neg_one_pow_eq_or ℤ ((k + m) * e) with h | h <;> rw [h] at h2 ⊢ <;> linarith

/-- Products of framings of an interval frame the pairs of maps there. -/
theorem framesOn_productBorder {g : Border U T} {g' : Border U' T'}
    (hg : FramesOn D (U0 : Set U) T0 Q0 a b g) (hg' : FramesOn D' (U0' : Set U') T0' Q0' a b g') :
    FramesOn (fun t => Prod.map (D t) (D' t)) (U0.prod U0' : Submodule ℝ (U × U'))
      (T0.prod T0' : Submodule ℝ (T × T')) (productForms Q0 Q0') a b (productBorder g g') := by
  refine ⟨fun t ht => isFraming_productBorder T0.zero_mem T0'.zero_mem (hg.1 t ht) (hg'.1 t ht),
    fun w hw y => ?_⟩
  change Fin (g.n + g'.n) → ℝ at y
  obtain ⟨h1, h2⟩ := hg.2 w.1 hw.1 fun k => y (Fin.castAdd _ k)
  obtain ⟨h1', h2'⟩ := hg'.2 w.2 hw.2 fun k => y (Fin.natAdd _ k)
  have hs := fun t (ht : t ∈ Icc a b) => solve_productBorder (hg.1 t ht) (hg'.1 t ht) hw y
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.congr (continuousOn_pi.2 fun k => ?_) fun t ht =>
      (congrArg Prod.snd (hs t ht) :)
    change Fin (g.m + g'.m) at k
    induction k using Fin.addCases with
    | left k => simpa only [Fin.append_left] using continuousOn_pi.1 h1 k
    | right k => simpa only [Fin.append_right] using continuousOn_pi.1 h1' k
  · rintro q (⟨l, hl, rfl⟩ | ⟨l, hl, rfl⟩)
    · exact (h2 l hl).congr fun t ht => congrArg (fun x => l x.1.1) (hs t ht)
    · exact (h2' l hl).congr fun t ht => congrArg (fun x => l x.1.2) (hs t ht)

/-- The places of two framings of one map have one parity. -/
theorem even_level_add {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    Even (f.m + f.n + (g.m + g.n)) :=
  ⟨f.m + g.n, by have := hf.index_eq hD hg; omega⟩

/-- So have those of the two framings that a chain joins. -/
theorem even_level_add_of_framingChain (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
    {f g : Border U T} {s : ℤ} (h : FramingChain D (U0 : Set U) T0 Q0 a b f g s)
    (hf : f.IsFraming (D a) U0 T0 Q0) (hg : g.IsFraming (D b) U0 T0 Q0) :
    Even (f.m + f.n + (g.m + g.n)) := by
  induction h with
  | single hab hk =>
    have h1 := even_level_add (hD _ ⟨le_rfl, hab.le⟩) hf (hk.1 _ ⟨le_rfl, hab.le⟩)
    have h2 := even_level_add (hD _ ⟨hab.le, le_rfl⟩) (hk.1 _ ⟨hab.le, le_rfl⟩) hg
    rw [Nat.even_iff] at *
    omega
  | cons hab hk h ih =>
    have h1 := even_level_add (hD _ ⟨le_rfl, (hab.trans h.lt).le⟩) hf (hk.1 _ ⟨le_rfl, hab.le⟩)
    have h2 := ih (fun t ht => hD t ⟨hab.le.trans ht.1, ht.2⟩) (hk.1 _ ⟨hab.le, le_rfl⟩) hg
    rw [Nat.even_iff] at *
    omega

section

variable (hD : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0 => D t u)
  (hD' : ∀ t ∈ Icc a b, IsLinearMap ℝ fun u : U0' => D' t u)

include hD hD'

/-- The product of one framing of an interval with a chain. -/
theorem framingChain_productBorder_left {f₀ f₁ g : Border U T} {f₀' f₁' : Border U' T'} {s' : ℤ}
    (hg : FramesOn D (U0 : Set U) T0 Q0 a b g)
    (h' : FramingChain D' (U0' : Set U') T0' Q0' a b f₀' f₁' s')
    (hf₀ : f₀.IsFraming (D a) U0 T0 Q0) (hf₁ : f₁.IsFraming (D b) U0 T0 Q0)
    (hf₀' : f₀'.IsFraming (D' a) U0' T0' Q0') (hf₁' : f₁'.IsFraming (D' b) U0' T0' Q0') :
    FramingChain (fun t => Prod.map (D t) (D' t)) (U0.prod U0' : Submodule ℝ (U × U'))
      (T0.prod T0' : Submodule ℝ (T × T')) (productForms Q0 Q0') a b (productBorder f₀ f₀')
      (productBorder f₁ f₁') ((-1) ^ ((f₀.m + f₁.m) * (f₀'.m + f₀'.n)) *
        (relSign (D a) (U0 : Set U) T0 Q0 f₀ g * relSign (D b) (U0 : Set U) T0 Q0 g f₁) * s') := by
  induction h' generalizing f₀ with
  | @single a b f₀' f₁' g' hab hg' =>
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have h := FramingChain.single (f₀ := productBorder f₀ f₀') (f₁ := productBorder f₁ f₁') hab
      (framesOn_productBorder hg hg')
    rw [relSign_productBorder (hD a ha) (hD' a ha) hf₀ (hg.1 a ha) hf₀' (hg'.1 a ha),
      relSign_productBorder (hD b hb) (hD' b hb) (hg.1 b hb) hf₁ (hg'.1 b hb) hf₁'] at h
    rw [← neg_one_pow_move (l := g.m) (even_level_add (hD' a ha) hf₀' (hg'.1 a ha))]
    convert h using 1
    ring
  | @cons a c b f₀' f₁' g' s' hac hg' h' ih =>
    have hcb := h'.lt
    have ha : a ∈ Icc a b := ⟨le_rfl, (hac.trans hcb).le⟩
    have hc : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
    have h := FramingChain.cons (f₀ := productBorder f₀ f₀') hac
      (framesOn_productBorder (hg.mono le_rfl hcb.le) hg')
      (ih (f₀ := g) (fun t ht => hD t ⟨hac.le.trans ht.1, ht.2⟩)
        (fun t ht => hD' t ⟨hac.le.trans ht.1, ht.2⟩) (hg.mono hac.le le_rfl)
        (hg.1 c hc) hf₁ (hg'.1 c ⟨hac.le, le_rfl⟩) hf₁')
    rw [relSign_productBorder (hD a ha) (hD' a ha) hf₀ (hg.1 a ha) hf₀' (hg'.1 a ⟨le_rfl, hac.le⟩),
      relSign_self (hg.1 c hc) U0.zero_mem T0.zero_mem (hD c hc).map_zero] at h
    rw [← neg_one_pow_move (l := g.m) (even_level_add (hD' a ha) hf₀' (hg'.1 a ⟨le_rfl, hac.le⟩))]
    convert h using 1
    ring

/-- **Chains multiply.** -/
theorem framingChain_productBorder {f₀ f₁ : Border U T} {f₀' f₁' : Border U' T'} {s s' : ℤ}
    (h : FramingChain D (U0 : Set U) T0 Q0 a b f₀ f₁ s)
    (h' : FramingChain D' (U0' : Set U') T0' Q0' a b f₀' f₁' s')
    (hf₀ : f₀.IsFraming (D a) U0 T0 Q0) (hf₁ : f₁.IsFraming (D b) U0 T0 Q0)
    (hf₀' : f₀'.IsFraming (D' a) U0' T0' Q0') (hf₁' : f₁'.IsFraming (D' b) U0' T0' Q0') :
    FramingChain (fun t => Prod.map (D t) (D' t)) (U0.prod U0' : Submodule ℝ (U × U'))
      (T0.prod T0' : Submodule ℝ (T × T')) (productForms Q0 Q0') a b (productBorder f₀ f₀')
      (productBorder f₁ f₁') ((-1) ^ ((f₀.m + f₁.m) * (f₀'.m + f₀'.n)) * s * s') := by
  induction h generalizing f₀' s' with
  | single hab hg => exact framingChain_productBorder_left hD hD' hg h' hf₀ hf₁ hf₀' hf₁'
  | @cons a c b f₀ f₁ g s hac hg h ih =>
    have hcb := h.lt
    have ha : a ∈ Icc a b := ⟨le_rfl, (hac.trans hcb).le⟩
    have hc : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
    obtain ⟨g', s₁, s₂, hg', h₁, h₂, rfl⟩ := h'.split hD' hac hcb
    have hgc := hg.1 c ⟨hac.le, le_rfl⟩
    have k₁ := framingChain_productBorder_left (f₀ := f₀) (f₁ := g)
      (fun t ht => hD t ⟨ht.1, ht.2.trans hcb.le⟩) (fun t ht => hD' t ⟨ht.1, ht.2.trans hcb.le⟩)
      hg h₁ hf₀ hgc hf₀' hg'
    have k₂ := ih (fun t ht => hD t ⟨hac.le.trans ht.1, ht.2⟩)
      (fun t ht => hD' t ⟨hac.le.trans ht.1, ht.2⟩) h₂ hgc hf₁ hg' hf₁'
    have k := k₁.trans (fun t ht => isLinearMap_prodMap (hD t ht) (hD' t ht)) k₂
      (isFraming_productBorder T0.zero_mem T0'.zero_mem hgc hg')
    rw [relSign_self hgc U0.zero_mem T0.zero_mem (hD c hc).map_zero] at k
    rw [← neg_one_pow_move (l := g.m) (even_level_add_of_framingChain
      (fun t ht => hD' t ⟨ht.1, ht.2.trans hcb.le⟩) h₁ hf₀' hg')]
    convert k using 1
    ring

end

/-- **Transported signs multiply**, up to moving places that are added to the first borders past
the second ones. -/
theorem transportSign_productBorder {U0 : Set U} {T0 : Set T} {U0' : Set U'} {T0' : Set T'}
    {f₀ f₁ : Border U T} {f₀' f₁' : Border U' T'} {s s' : ℤ} (h : TransportSign D U0 T0 Q0 f₀ f₁ s)
    (h' : TransportSign D' U0' T0' Q0' f₀' f₁' s') (hs : s ≠ 0) (hs' : s' ≠ 0) :
    TransportSign (fun t => Prod.map (D t) (D' t)) (U0 ×ˢ U0') (T0 ×ˢ T0') (productForms Q0 Q0')
      (productBorder f₀ f₀') (productBorder f₁ f₁')
      ((-1) ^ ((f₀.m + f₁.m) * (f₀'.m + f₀'.n)) * s * s') := by
  obtain ⟨h₀, h₁⟩ := h.isFraming hs
  obtain ⟨h₀', h₁'⟩ := h'.isFraming hs'
  obtain ⟨hl, hc⟩ := transportSign_iff_framingChain.1 h
  obtain ⟨hl', hc'⟩ := transportSign_iff_framingChain.1 h'
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := hl 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨⟨E', rfl, -⟩, F', rfl⟩ := hl' 0 ⟨le_rfl, zero_le_one⟩
  exact transportSign_iff_framingChain.2 ⟨fun t ht => IsLinearOn.of_isLinearMap
    (T0 := F.prod F') (isLinearMap_prodMap (hl t ht).isLinearMap (hl' t ht).isLinearMap),
    framingChain_productBorder (fun t ht => (hl t ht).isLinearMap)
      (fun t ht => (hl' t ht).isLinearMap) hc hc' h₀ h₁ h₀' h₁'⟩

end FarFloer.Signs

end
