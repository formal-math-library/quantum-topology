/-
Isotopies of a pared manifold from isotopies of its boundary.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.Jordan.CutHomeomorph

/-!
# Pushes in the boundary

An isotopy of the boundary that keeps `P` extends over a collar to an isotopy of the manifold
that keeps `P`.  Isotopies of the plane with compact support extend by the identity along an open
embedding of the plane, so a push in a disc of the boundary is a move of a family of bands.

## Main results

* `SkeinStructure.Guts.exists_keepsSet_of_boundary_isotopy`: the extension over the collar.
* `SkeinStructure.Guts.exists_family_openEmbedding`: the extension along an open embedding.
* `SkeinStructure.Guts.exists_push_rect`: a push across the middle of a rectangle in a chart.
-/

open Set Topology Function Complex
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A family of homeomorphisms of an open piece that fix all points outside a compact set extends
by the identity to the whole space. -/
theorem exists_family_openEmbedding {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {Ψ : E → Y} (hΨ : IsOpenEmbedding Ψ) (F : I → E ≃ₜ E)
    (hF : Continuous fun p : I × E => F p.1 p.2) (hF0 : F 0 = Homeomorph.refl E) {K : Set E}
    (hK : IsCompact K) (hFK : ∀ t, ∀ x ∉ K, F t x = x) :
    ∃ b : I → Y ≃ₜ Y, Continuous (fun p : I × Y => b p.1 p.2) ∧ b 0 = Homeomorph.refl Y ∧
      (∀ t x, b t (Ψ x) = Ψ (F t x)) ∧ ∀ t y, y ∉ Ψ '' K → b t y = y := by
  let g : (E → E) → Y → Y := fun f => extend Ψ (Ψ ∘ f) id
  have hgΨ : ∀ f x, g f (Ψ x) = Ψ (f x) := fun f x => hΨ.injective.extend_apply _ _ x
  have hgfix : ∀ f, (∀ x ∉ K, f x = x) → ∀ y ∉ Ψ '' K, g f y = y := fun f hf y hy => by
    by_cases h : ∃ x, Ψ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hgΨ, hf x fun hx => hy (mem_image_of_mem _ hx)]
    · exact extend_apply' _ _ _ h
  have hcont : Continuous fun p : I × Y => g (F p.1) p.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t, y⟩
    by_cases hy : y ∈ range Ψ
    · obtain ⟨x, rfl⟩ := hy
      have ho : IsOpenEmbedding fun p : I × E => (p.1, Ψ p.2) := IsOpenEmbedding.id.prodMap hΨ
      refine (ho.continuousAt_iff (x := (t, x))).1 ?_
      exact ((hΨ.continuous.comp hF).congr fun p => (hgΨ (F p.1) p.2).symm).continuousAt
    · have hy' : y ∉ Ψ '' K := fun h => hy (image_subset_range _ _ h)
      refine continuousAt_snd.congr ?_
      filter_upwards [((hK.image hΨ.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds (show (t, y) ∈ Prod.snd ⁻¹' (Ψ '' K)ᶜ from hy')] with p hp
      exact (hgfix (F p.1) (hFK p.1) _ hp).symm
  have hinv : ∀ f f' : E → E, (∀ x, f (f' x) = x) → ∀ y, g f (g f' y) = y := fun f f' h y => by
    by_cases hy : ∃ x, Ψ x = y
    · obtain ⟨x, rfl⟩ := hy
      rw [hgΨ, hgΨ, h]
    · rw [show g f' y = y from extend_apply' _ _ _ hy]
      exact extend_apply' _ _ _ hy
  let b : I → Y ≃ₜ Y := fun t => Continuous.homeoOfEquivCompactToT2
    (f := ⟨g (F t), g (F t).symm, hinv _ _ (F t).symm_apply_apply,
      hinv _ _ (F t).apply_symm_apply⟩)
    (hcont.comp (continuous_const.prodMk continuous_id))
  have hb : ∀ t y, b t y = g (F t) y := fun t y => rfl
  refine ⟨b, hcont, Homeomorph.ext fun y => ?_, fun t x => hgΨ (F t) x,
    fun t => hgfix (F t) (hFK t)⟩
  rw [hb, hF0]
  show extend Ψ (Ψ ∘ id) id y = y
  by_cases hy : ∃ x, Ψ x = y
  · obtain ⟨x, rfl⟩ := hy
    exact hgΨ id x
  · exact extend_apply' _ _ _ hy

/-- The graph of a linear hat: `1` at `p`, `0` outside `(a, b)`. -/
private def hat (a p b x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (p - a)) ((b - x) / (b - p)))

/-- A hat is `1` between its slopes when these overlap. -/
private def plateau (a a' b' b x : ℝ) : ℝ :=
  max 0 (min 1 (min ((x - a) / (a' - a)) ((b - x) / (b - b'))))

/-- An isotopy of the plane with support in a rectangle lowers an inner rectangle below the
middle. -/
theorem exists_family_lower {a a' b' b c d' d : ℝ} (ha : a < a') (hb : b' < b) (hc : c < 0)
    (hd' : 0 ≤ d') (hd : d' < d) :
    ∃ F : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => F p.1 p.2) ∧ F 0 = Homeomorph.refl ℂ ∧
      (∀ t, ∀ w ∉ Icc a b ×ℂ Icc c d, F t w = w) ∧ (∀ t w, (F t w).im ≤ w.im) ∧
      ∀ w ∈ Icc a' b' ×ℂ Icc c d', (F 1 w).im < 0 := by
  set e : ℝ := c / 2 - d' with he
  have he0 : e ≤ 0 := by rw [he]; linarith
  set φ : ℝ → ℝ := plateau a a' b' b with hφ
  set k : ℝ → ℝ := hat c d' d with hk
  have hφ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hk0 : ∀ y, 0 ≤ k y := fun y => le_max_left _ _
  let G : I → ℂ → ℂ := fun t w => ⟨w.re, w.im + (t : ℝ) * φ w.re * e * k w.im⟩
  have hGc : Continuous fun p : I × ℂ => G p.1 p.2 := by
    show Continuous fun p : I × ℂ =>
      Complex.equivRealProdCLM.symm (p.2.re, p.2.im + (p.1 : ℝ) * φ p.2.re * e * k p.2.im)
    simp only [hφ, hk, plateau, hat]
    fun_prop
  have hmono : ∀ (t : I) x, StrictMono fun y => y + (t : ℝ) * φ x * e * k y := by
    intro t x y y' hyy
    have hs : 0 ≤ (t : ℝ) * φ x ∧ (t : ℝ) * φ x ≤ 1 :=
      ⟨mul_nonneg t.2.1 (hφ01 x).1, mul_le_one₀ t.2.2 (hφ01 x).1 (hφ01 x).2⟩
    have hdc : 0 < d' - c := by linarith
    have hlip : k y' - k y ≤ (y' - y) / (d' - c) := by
      have h1 : ∀ z, k z = max 0 (min ((z - c) / (d' - c)) ((d - z) / (d - d'))) := fun z => rfl
      rw [h1 y, h1 y']
      have hpos : 0 ≤ (y' - y) / (d' - c) := div_nonneg (by linarith) hdc.le
      have hsplit : (y' - c) / (d' - c) = (y - c) / (d' - c) + (y' - y) / (d' - c) := by
        rw [← add_div]; congr 1; ring
      have hdec : (d - y') / (d - d') ≤ (d - y) / (d - d') :=
        div_le_div_of_nonneg_right (by linarith) (by linarith)
      rw [sub_le_iff_le_add']
      refine max_le (add_nonneg (le_max_left _ _) hpos) ?_
      refine le_trans ?_ (add_le_add_left (le_max_right _ _) _)
      rw [← min_add_add_right, ← hsplit]
      exact min_le_min le_rfl (by linarith)
    set s : ℝ := (t : ℝ) * φ x
    have hse : s * e * (k y' - k y) ≥ s * e * ((y' - y) / (d' - c)) :=
      mul_le_mul_of_nonpos_left hlip (mul_nonpos_of_nonneg_of_nonpos hs.1 he0)
    have hkey : 0 < (y' - y) + s * e * ((y' - y) / (d' - c)) := by
      have : (y' - y) + s * e * ((y' - y) / (d' - c)) =
          (y' - y) / (d' - c) * ((d' - c) + s * e) := by field_simp
      rw [this]
      refine mul_pos (div_pos (by linarith) hdc) ?_
      have : e ≤ s * e := by nlinarith
      rw [he] at this ⊢
      linarith
    show y + s * e * k y < y' + s * e * k y'
    nlinarith
  have hkout : ∀ y, y ≤ c ∨ d ≤ y → k y = 0 := by
    rintro y (h | h) <;> refine max_eq_left ?_
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hφout : ∀ x, x ≤ a ∨ b ≤ x → φ x = 0 := by
    rintro x (h | h) <;> refine max_eq_left ((min_le_right _ _).trans ?_)
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hfix : ∀ t, ∀ w ∉ Icc a b ×ℂ Icc c d, G t w = w := by
    intro t w hw
    have h : φ w.re = 0 ∨ k w.im = 0 := by
      by_contra! h
      exact hw ⟨⟨le_of_not_ge fun h' => h.1 (hφout _ (.inl h')),
        le_of_not_ge fun h' => h.1 (hφout _ (.inr h'))⟩,
        ⟨le_of_not_ge fun h' => h.2 (hkout _ (.inl h')),
          le_of_not_ge fun h' => h.2 (hkout _ (.inr h'))⟩⟩
    rcases h with h | h <;> exact Complex.ext rfl (by simp [G, h])
  have hbij : ∀ t, Bijective (G t) := by
    refine fun t => ⟨fun w w' h => ?_, fun v => ?_⟩
    · have hre : w.re = w'.re := (congrArg Complex.re h :)
      refine Complex.ext hre ((hmono t w.re).injective ?_)
      have him : w.im + (t : ℝ) * φ w.re * e * k w.im =
          w'.im + (t : ℝ) * φ w'.re * e * k w'.im := (congrArg Complex.im h :)
      rwa [← hre] at him
    · by_cases hv : v.im < c ∨ d < v.im
      · refine ⟨v, hfix t v fun h => ?_⟩
        rcases hv with hv | hv <;> linarith [h.2.1, h.2.2]
      push Not at hv
      have hcy : Continuous fun y => y + (t : ℝ) * φ v.re * e * k y := by
        simp only [hk, hat]; fun_prop
      obtain ⟨y, -, hy⟩ := intermediate_value_Icc (a := c) (b := d) (by linarith)
        hcy.continuousOn (show v.im ∈ Icc (c + (t : ℝ) * φ v.re * e * k c)
          (d + (t : ℝ) * φ v.re * e * k d) by
          rw [hkout c (.inl le_rfl), hkout d (.inr le_rfl)]; simpa using hv)
      exact ⟨⟨v.re, y⟩, Complex.ext rfl hy⟩
  choose F hF using fun t => Jordan.exists_homeomorph_of_bijective
    (hGc.comp (continuous_const.prodMk continuous_id)) (hbij t)
  have hF' : ∀ t w, F t w = G t w := fun t w => hF t w
  refine ⟨F, hGc.congr fun p => (hF' p.1 p.2).symm, Homeomorph.ext fun w => ?_,
    fun t w hw => (hF' t w).trans (hfix t w hw), fun t w => ?_, fun w hw => ?_⟩
  · rw [hF']
    exact Complex.ext rfl (by simp [G])
  · rw [hF']
    show w.im + (t : ℝ) * φ w.re * e * k w.im ≤ w.im
    nlinarith [mul_nonneg (mul_nonneg t.2.1 (hφ01 w.re).1) (hk0 w.im)]
  · have hφ1 : φ w.re = 1 := by
      have h1 : 1 ≤ (w.re - a) / (a' - a) := (one_le_div (by linarith)).2 (by linarith [hw.1.1])
      have h2 : 1 ≤ (b - w.re) / (b - b') := (one_le_div (by linarith)).2 (by linarith [hw.1.2])
      show max 0 (min 1 (min _ _)) = 1
      rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
    have hle : w.im ≤ d' := hw.2.2
    have h := (hmono 1 w.re).monotone hle
    have hkd : k d' = 1 := by
      show max 0 (min ((d' - c) / (d' - c)) ((d - d') / (d - d'))) = 1
      rw [div_self (by linarith), div_self (by linarith), min_self, max_eq_right zero_le_one]
    simp only [hkd, hφ1, Icc.coe_one, one_mul, mul_one] at h
    rw [hF']
    show w.im + ((1 : I) : ℝ) * φ w.re * e * k w.im < 0
    simp only [hφ1, Icc.coe_one, one_mul]
    rw [he] at h ⊢
    linarith

/-- **A push across the middle of a rectangle in a chart.**  If a set `M` meets the rectangle in
its middle only, and on the upper half a closed set `K` avoids the two sides and the top, an
isotopy fixed outside the rectangle moves `K` off the middle there. -/
theorem exists_push_rect {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {Φ : ℂ → Y} (hΦ : IsOpenEmbedding Φ) {d : ℝ} (hd : 0 < d) {M K : Set Y} (hK : IsClosed K)
    (hM : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) d, Φ w ∈ M → w.im = 0)
    (hKR : ∀ w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) d, 0 ≤ w.im → Φ w ∈ K →
      w.re ∈ Ioo 0 1 ∧ w.im < d) :
    ∃ b : I → Y ≃ₜ Y, Continuous (fun p : I × Y => b p.1 p.2) ∧ b 0 = Homeomorph.refl Y ∧
      (∀ t y, y ∉ Φ '' (Icc (0 : ℝ) 1 ×ℂ Icc (-1) d) → b t y = y) ∧
      b 1 '' K ∩ M = (K ∩ M) \ Φ '' (Icc (0 : ℝ) 1 ×ℂ Icc (-1) d) := by
  set R : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-1) d with hR
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  set U : Set ℂ := R ∩ {w | 0 ≤ w.im} ∩ Φ ⁻¹' K with hU
  have hUc : IsCompact U := (hRc.inter_right (isClosed_le continuous_const Complex.continuous_im))
    |>.inter_right (hK.preimage hΦ.continuous)
  obtain ⟨a', b', d', ha', hb', hd'0, hd', hin⟩ : ∃ a' b' d' : ℝ, 0 < a' ∧ b' < 1 ∧ 0 ≤ d' ∧
      d' < d ∧ U ⊆ Icc a' b' ×ℂ Icc (-1) d' := by
    rcases U.eq_empty_or_nonempty with he | hne
    · exact ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, hd, by simp [he]⟩
    obtain ⟨w₀, hw₀, hmin⟩ := hUc.exists_isMinOn hne Complex.continuous_re.continuousOn
    obtain ⟨w₁, hw₁, hmax⟩ := hUc.exists_isMaxOn hne Complex.continuous_re.continuousOn
    obtain ⟨w₂, hw₂, htop⟩ := hUc.exists_isMaxOn hne Complex.continuous_im.continuousOn
    exact ⟨w₀.re, w₁.re, w₂.im, (hKR _ hw₀.1.1 hw₀.1.2 hw₀.2).1.1,
      (hKR _ hw₁.1.1 hw₁.1.2 hw₁.2).1.2, hw₂.1.2, (hKR _ hw₂.1.1 hw₂.1.2 hw₂.2).2,
      fun w hw => ⟨⟨hmin hw, hmax hw⟩, hw.1.1.2.1, htop hw⟩⟩
  obtain ⟨F, hF, hF0, hfix, hle, hlow⟩ :=
    exists_family_lower ha' hb' (show (-1 : ℝ) < 0 by norm_num) hd'0 hd'
  obtain ⟨b, hb, hb0, hbΦ, hbfix⟩ := exists_family_openEmbedding hΦ F hF hF0 hRc hfix
  refine ⟨b, hb, hb0, hbfix, ?_⟩
  have hmap : ∀ w ∈ R, F 1 w ∈ R := fun w hw => by_contra fun h =>
    h ((F 1).injective (hfix 1 (F 1 w) h) |>.symm ▸ hw)
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    by_cases hxR : x ∈ Φ '' R
    · obtain ⟨w, hw, rfl⟩ := hxR
      rw [hbΦ] at hy
      have h0 := hM _ (hmap w hw) hy
      have hwU : w ∈ U := ⟨⟨hw, h0.symm.le.trans (hle 1 w)⟩, hx⟩
      exact absurd h0 (hlow w (hin hwU)).ne
    · rw [hbfix 1 x hxR] at hy ⊢
      exact ⟨⟨hx, hy⟩, hxR⟩
  · rintro ⟨⟨hy, hyM⟩, hyR⟩
    exact ⟨⟨y, hy, hbfix 1 y hyR⟩, hyM⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {P : Set X}

/-- **An isotopy of the boundary that keeps `P` is the end of one of the manifold that keeps
`P`.** -/
theorem exists_keepsSet_of_boundary_isotopy (hX : TopManifold.IsTopologicalManifold 3 X)
    (hP : P ⊆ TopManifold.boundary 3 X)
    (b : I → TopManifold.boundary 3 X ≃ₜ TopManifold.boundary 3 X)
    (hb : Continuous fun p : I × TopManifold.boundary 3 X => b p.1 p.2)
    (hb0 : b 0 = Homeomorph.refl _)
    (hbP : ∀ t, b t '' (Subtype.val ⁻¹' P) = Subtype.val ⁻¹' P) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧
      ∀ t (y : TopManifold.boundary 3 X), h t y = b t y := by
  have : T2Space X := hX.2.1
  obtain ⟨k, hk, hk0, hkY, hko⟩ := TopManifold.exists_boundaryCollar hX
  let τ : I → I → I := fun t s => projIcc 0 1 zero_le_one ((t : ℝ) * (1 - 2 * (s : ℝ)))
  have hτc : Continuous fun p : I × I => τ p.1 p.2 := continuous_projIcc.comp (by fun_prop)
  have hτ0 : ∀ t, τ t 0 = t := fun t => by
    show projIcc 0 1 zero_le_one ((t : ℝ) * (1 - 2 * ((0 : I) : ℝ))) = t
    simp [projIcc_val]
  have hτ1 : ∀ t (s : I), 1 / 2 ≤ (s : ℝ) → τ t s = 0 := fun t s hs =>
    projIcc_of_le_left zero_le_one
      (mul_nonpos_of_nonneg_of_nonpos t.2.1 (by linarith))
  have hτ00 : ∀ s, τ 0 s = 0 := fun s =>
    projIcc_of_le_left zero_le_one (by simp)
  let g : (I → ↥(TopManifold.boundary 3 X) → ↥(TopManifold.boundary 3 X)) → I → X → X := fun f t =>
    extend k (fun p => k (f (τ t p.2) p.1, p.2)) id
  have hgk : ∀ f t p, g f t (k p) = k (f (τ t p.2) p.1, p.2) := fun f t p =>
    hk.injective.extend_apply _ _ p
  have hcont : Continuous fun p : I × X => g (fun u y => b u y) p.1 p.2 := by
    have hcl : IsClosed (k '' {p | (p.2 : ℝ) < 1})ᶜ := hko.isClosed_compl
    have h1 : ContinuousOn (fun p : I × X => g (fun u y => b u y) p.1 p.2)
        (univ ×ˢ range k) := by
      let e := hk.isEmbedding.toHomeomorph
      rw [continuousOn_iff_continuous_domRestrict]
      have hq : Continuous fun p : ↥((univ : Set I) ×ˢ range k) =>
          e.symm ⟨p.1.2, p.2.2⟩ :=
        e.symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      refine (k.continuous.comp (((hb.comp ((hτc.comp ((continuous_fst.comp
        continuous_subtype_val).prodMk (continuous_snd.comp hq))).prodMk
          (continuous_fst.comp hq)))).prodMk (continuous_snd.comp hq))).congr fun p => ?_
      have he : k (e.symm ⟨p.1.2, p.2.2⟩) = p.1.2 :=
        congrArg Subtype.val (e.apply_symm_apply ⟨p.1.2, p.2.2⟩)
      exact ((congrArg (g (fun u y => b u y) p.1.1) he).symm.trans
        (hgk (fun u y => b u y) p.1.1 (e.symm ⟨p.1.2, p.2.2⟩))).symm
    have h2 : ContinuousOn (fun p : I × X => g (fun u y => b u y) p.1 p.2)
        (univ ×ˢ (k '' {p | (p.2 : ℝ) < 1})ᶜ) := by
      refine continuousOn_snd.congr fun p hp => ?_
      by_cases hpk : ∃ q, k q = p.2
      · obtain ⟨q, hq⟩ := hpk
        have hq1 : 1 ≤ (q.2 : ℝ) := not_lt.1 fun h => hp.2 ⟨q, h, hq⟩
        rw [← hq]
        refine (hgk (fun u y => b u y) p.1 q).trans ?_
        rw [hτ1 _ _ (by linarith), hb0]
        rfl
      · exact extend_apply' _ _ _ hpk
    refine continuousOn_univ.1 ((h1.union_of_isClosed h2 (isClosed_univ.prod hk.isClosed_range)
      (isClosed_univ.prod hcl)).mono fun p _ => ?_)
    exact (em (p.2 ∈ range k)).imp (fun h => ⟨mem_univ _, h⟩)
      fun h => ⟨mem_univ _, fun h' => h (image_subset_range _ _ h')⟩
  have hinv : ∀ f f' : I → ↥(TopManifold.boundary 3 X) → ↥(TopManifold.boundary 3 X), (∀ u y, f u (f' u y) = y) → ∀ t x, g f t (g f' t x) = x :=
    fun f f' h t x => by
      by_cases hx : ∃ p, k p = x
      · obtain ⟨p, rfl⟩ := hx
        rw [hgk, hgk, h]
      · rw [show g f' t x = x from extend_apply' _ _ _ hx]
        exact extend_apply' _ _ _ hx
  let h : I → X ≃ₜ X := fun t => Continuous.homeoOfEquivCompactToT2
    (f := ⟨g (fun u y => b u y) t, g (fun u y => (b u).symm y) t,
      hinv _ _ (fun u => (b u).symm_apply_apply) t, hinv _ _ (fun u => (b u).apply_symm_apply) t⟩)
    (hcont.comp (continuous_const.prodMk continuous_id))
  have hh : ∀ t x, h t x = g (fun u y => b u y) t x := fun t x => rfl
  have hval : ∀ t (y : ↥(TopManifold.boundary 3 X)), h t y = b t y := fun t y => by
    rw [hh, ← hk0 y]
    refine (hgk (fun u y => b u y) t (y, 0)).trans ?_
    rw [hτ0, hk0]
  refine ⟨h, ⟨hcont, Homeomorph.ext fun x => ?_, fun t => ?_⟩, hval⟩
  · rw [hh]
    by_cases hx : ∃ p, k p = x
    · obtain ⟨p, rfl⟩ := hx
      refine (hgk (fun u y => b u y) 0 p).trans ?_
      rw [hτ00, hb0]
      rfl
    · exact extend_apply' _ _ _ hx
  · calc h t '' P = h t '' (Subtype.val '' (Subtype.val ⁻¹' P : Set (TopManifold.boundary 3 X))) := by
          rw [Subtype.image_preimage_coe, inter_eq_right.2 hP]
      _ = Subtype.val '' (b t '' (Subtype.val ⁻¹' P)) := by
          rw [image_image, image_image]
          exact image_congr fun y _ => hval t y
      _ = P := by rw [hbP, Subtype.image_preimage_coe, inter_eq_right.2 hP]

end SkeinStructure.Guts

end
