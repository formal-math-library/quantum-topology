import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.ShearedSlide
import Canon.Lemmas.CobordismLow.VerticalComp

/-!
# Exchange of a left and a right whiskering

For 2-bordisms `S` from `f` to `g` and `T` from `h` to `i` the composite of `f` followed by `T`
with `S` followed by `i` is equivalent to that of `S` followed by `h` with `g` followed by `T`:
behind the profile of `S`, the surface `T` slides in height from below the box of `S` to above it.

## Main results

* `CobordismLow.FramedTwoBordism.exists_slide_translate`: a 2-bordism is carried rigidly to its
  translate in height by a compactly supported slide.
* `CobordismLow.FramedTwoBordism.isEquivalent_translate`: translates in height are equivalent.
* `CobordismLow.FramedTwoBordism.isEquivalent_exchange_of_profile`: exchange, for two right
  whiskerings along one profile.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

/-- Surfaces that agree below some height, above some height, before some time and after some
time agree outside a compact part of the plane. -/
theorem FramedSurface.exists_agreeOn_compl_of_four {A B : FramedSurface} {a b δ R : ℝ}
    (ha : AgreeOn (belowHeight a) A B) (hb : AgreeOn (aboveHeight b) A B)
    (hδ : AgreeOn (beforeTime δ) A B) (hR : AgreeOn (afterTime R) A B) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ AgreeOn (heightTime ⁻¹' Kᶜ) A B := by
  refine ⟨Icc a b ×ˢ Icc δ R, isCompact_Icc.prod isCompact_Icc, fun q hq ↦ ?_⟩
  simp only [mem_preimage, mem_compl_iff, heightTime, mem_prod, mem_Icc, not_and_or, not_le] at hq
  rcases hq with (h | h) | h | h
  · exact ha q h
  · exact hb q h
  · exact hδ q h
  · exact hR q h

namespace FramedTwoBordism

variable {X Y Z : FramedPoints}

/-- A 2-bordism is carried rigidly to its translate up by `d ≥ 0` by a slide of the plane in
height that fixes the times before some positive one and the outside of a compact set. -/
theorem exists_slide_translate {M N : FramedBordism X Y} (T : FramedTwoBordism M N) {d : ℝ}
    (hd : 0 ≤ d) :
    ∃ (θ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (K : Set (ℝ × ℝ)), ∃ η > 0,
      (ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ θ.symm) ∧
      (∀ x, (θ x).2 = x.2) ∧ (∀ x, 0 < (fderiv ℝ θ.symm x (1, 0)).1) ∧
      (∀ x, x.2 < η → θ x = x) ∧ IsCompact K ∧ (∀ x ∉ K, θ x = x) ∧
      ∀ q, (heightMap θ q ∈ (T.toSurface.translate d 0).carrier ↔ q ∈ T.toSurface.carrier) ∧
        (T.toSurface.translate d 0).frame (heightMap θ q) = T.toSurface.frame q := by
  obtain ⟨a, ha⟩ := T.exists_bottom
  obtain ⟨b, hb⟩ := T.exists_top
  obtain ⟨δ, hδ, hl⟩ := T.exists_left
  obtain ⟨R, hr⟩ := T.exists_right
  obtain ⟨χ, hχ, hχ1, hχl, hχr, hχb⟩ :=
    exists_bump (show δ / 2 < δ by linarith) (lt_add_one R)
  obtain ⟨θ, R', hθ, hθ', hsnd, hfix, hlow, hmove, hhigh, hpos, hbd⟩ :=
    exists_heightSlide (δ := fun t ↦ d * χ t) (a := fun _ ↦ a - 1) (D := d) (w := 1)
      (R := max (b + d) a) (contDiff_const.mul hχ) contDiff_const
      (fun t ↦ mul_nonneg hd (hχb t).1) (fun t ↦ mul_le_of_le_one_right hd (hχb t).2) one_pos
      fun _ ↦ by linarith [le_max_right (b + d) a]
  refine ⟨θ, Icc (a - 1) R' ×ˢ Icc (δ / 2) (R + 1), δ / 2, half_pos hδ, ⟨hθ, hθ'⟩, hsnd, hpos,
    fun x hx ↦ hfix x (by simp [hχl _ hx.le]), isCompact_Icc.prod isCompact_Icc,
    fun x hx ↦ ?_, fun q ↦ ?_⟩
  · simp only [mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with (h | h) | h | h
    · exact hlow x h.le
    · exact hhigh x h.le
    · exact hfix x (by simp [hχl _ h.le])
    · exact hfix x (by simp [hχr _ h.le])
  set p : SurfaceSpace := ((heightMap θ q).1 - d, q.2)
  have hp : (heightMap θ q ∈ (T.toSurface.translate d 0).carrier ↔ p ∈ T.toSurface.carrier) ∧
      (T.toSurface.translate d 0).frame (heightMap θ q) = T.toSurface.frame p := by
    simp [mem_translate, frame_translate, p, heightMap]
  suffices h : (p ∈ T.toSurface.carrier ↔ q ∈ T.toSurface.carrier) ∧
      T.toSurface.frame p = T.toSurface.frame q from ⟨hp.1.trans h.1, hp.2.trans h.2⟩
  have hbdq : q.1 ≤ (heightMap θ q).1 ∧ (heightMap θ q).1 ≤ q.1 + d * χ q.2.1 :=
    hbd (q.1, q.2.1)
  have hinv : ∀ A : FramedSurface, A.IsHeightInvariant →
      (p ∈ A.carrier ↔ q ∈ A.carrier) ∧ A.frame p = A.frame q := fun A hA ↦
    ⟨(hA.mem_iff q.1 p).trans Iff.rfl, hA.frame_eq q.1 p⟩
  have hcase : ∀ {U : Set SurfaceSpace} {A : FramedSurface}, AgreeOn U T.toSurface A →
      A.IsHeightInvariant → p ∈ U → q ∈ U →
      (p ∈ T.toSurface.carrier ↔ q ∈ T.toSurface.carrier) ∧
        T.toSurface.frame p = T.toSurface.frame q := fun {U A} hA hinvA hpU hqU ↦
    ⟨(hA p hpU).1.trans ((hinv A hinvA).1.trans (hA q hqU).1.symm),
      (hA p hpU).2.trans ((hinv A hinvA).2.trans (hA q hqU).2.symm)⟩
  rcases lt_or_ge q.2.1 δ with ht | ht
  · exact hcase hl (fun c ↦ X.translate_sheet c 0) ht ht
  rcases lt_or_ge R q.2.1 with ht' | ht'
  · exact hcase hr (fun c ↦ Y.translate_sheet c 0) ht' ht'
  have hχq : χ q.2.1 = 1 := hχ1 _ ⟨ht, ht'⟩
  rw [hχq, mul_one] at hbdq
  rcases lt_or_ge q.1 a with hs | hs
  · exact hcase ha M.isHeightInvariant (show (heightMap θ q).1 - d < a by linarith [hbdq.2]) hs
  rcases lt_or_ge (max (b + d) a) q.1 with hs' | hs'
  · have := (le_max_left (b + d) a).trans_lt hs'
    exact hcase hb N.isHeightInvariant (show b < (heightMap θ q).1 - d by linarith [hbdq.1])
      (show b < q.1 by linarith)
  · have hm := hmove (q.1, q.2.1) (show a - 1 + 1 ≤ q.1 by linarith) hs'
    have hpq : p = q := Prod.ext (by
      change (θ (q.1, q.2.1)).1 - d = q.1
      rw [hm]
      simp [hχq]) rfl
    rw [hpq]
    exact ⟨Iff.rfl, rfl⟩

/-- A 2-bordism is equivalent to its translates in height. -/
theorem isEquivalent_translate {M N : FramedBordism X Y} (T : FramedTwoBordism M N) {d : ℝ}
    (hd : 0 ≤ d) : T.toSurface.IsEquivalent (T.toSurface.translate d 0) := by
  obtain ⟨θ, K, -, -, ⟨hθ, hθ'⟩, hsnd, hpos, -, hK, hfix, h⟩ := T.exists_slide_translate hd
  exact isEquivalent_of_heightHomeomorph θ hθ hθ' hsnd hpos hK hfix (fun q ↦ (h q).1)
    fun q _ ↦ (h q).2

/-- A 2-bordism is equivalent to all its translates in height. -/
theorem isEquivalent_translate' {M N : FramedBordism X Y} (T : FramedTwoBordism M N)
    (d : ℝ) : T.toSurface.IsEquivalent (T.toSurface.translate d 0) := by
  rcases le_total 0 d with hd | hd
  · exact T.isEquivalent_translate hd
  · have := (T.isEquivalent_translate (neg_nonneg.2 hd)).translate d 0
    rw [translate_translate, neg_add_cancel, add_zero, translate_zero] at this
    exact this.symm

/-- Two 2-bordisms with the same ends, one of them translated in height, agree outside a compact
part of the plane. -/
theorem exists_agreeOn_compl_translate {M N : FramedBordism X Y} (U₁ U₂ : FramedTwoBordism M N)
    (a : ℝ) : ∃ K : Set (ℝ × ℝ), IsCompact K ∧
      AgreeOn (heightTime ⁻¹' Kᶜ) U₁.toSurface (U₂.toSurface.translate a 0) := by
  obtain ⟨a₁, ha₁⟩ := U₁.exists_bottom
  obtain ⟨a₂, ha₂⟩ := U₂.exists_bottom
  obtain ⟨b₁, hb₁⟩ := U₁.exists_top
  obtain ⟨b₂, hb₂⟩ := U₂.exists_top
  obtain ⟨δ₁, -, hl₁⟩ := U₁.exists_left
  obtain ⟨δ₂, -, hl₂⟩ := U₂.exists_left
  obtain ⟨R₁, hr₁⟩ := U₁.exists_right
  obtain ⟨R₂, hr₂⟩ := U₂.exists_right
  refine exists_agreeOn_compl_of_four (a := min a₁ (a₂ + a)) (b := max b₁ (b₂ + a))
    (δ := min δ₁ δ₂) (R := max R₁ R₂) (fun q (hq : q.1 < min a₁ (a₂ + a)) ↦ ?_)
    (fun q (hq : max b₁ (b₂ + a) < q.1) ↦ ?_) (fun q (hq : q.2.1 < min δ₁ δ₂) ↦ ?_)
    (fun q (hq : max R₁ R₂ < q.2.1) ↦ ?_)
  · have e := ha₁ q (hq.trans_le (min_le_left _ _))
    have e' := agreeOn_translate_below ha₂ a q (hq.trans_le (min_le_right _ _))
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · have e := hb₁ q ((le_max_left _ _).trans_lt hq)
    have e' := agreeOn_translate_above hb₂ a q ((le_max_right _ _).trans_lt hq)
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · have e := hl₁ q (hq.trans_le (min_le_left _ _))
    have e' := agreeOn_translate_sheet (W := {r | r.1 < δ₂}) hl₂ a q
      (hq.trans_le (min_le_right _ _))
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩
  · have e := hr₁ q ((le_max_left _ _).trans_lt hq)
    have e' := agreeOn_translate_sheet (W := {r | R₂ < r.1}) hr₂ a q
      ((le_max_right _ _).trans_lt hq)
    exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

/-- A composite with the upper 2-bordism moved up by `a`. -/
theorem exists_isVertComp_translate {M N P : FramedBordism X Y} (A : FramedTwoBordism M N)
    (B : FramedTwoBordism N P) {bA aB k a : ℝ}
    (hA : AgreeOn (aboveHeight bA) A.toSurface N.toSurface)
    (hB : AgreeOn (belowHeight aB) B.toSurface N.toSurface) (hk : bA ≤ k) (ha : k + 1 ≤ aB + a) :
    ∃ U : FramedTwoBordism M P, IsVertComp A B U ∧
      AgreeOn (belowHeight (k + 1)) U.toSurface A.toSurface ∧
      AgreeOn (aboveHeight k) U.toSurface (B.toSurface.translate a 0) := by
  have hA' := hA.mono fun q (hq : k < q.1) ↦ hk.trans_lt hq
  have hB' := (agreeOn_translate_below hB a).mono fun q (hq : q.1 < k + 1) ↦ hq.trans_le ha
  obtain ⟨U, hUA, hUB⟩ := exists_glue_heights A B (lt_add_one k) hA' hB'
  exact ⟨U, ⟨a, k, k + 1, lt_add_one k, hA', hB', hUA, hUB⟩, hUA, hUB⟩

variable {f g : FramedBordism X Y} {h i : FramedBordism Y Z} {S : FramedTwoBordism f g}
  {T : FramedTwoBordism h i} {A : FramedTwoBordism (f.comp h) (f.comp i)}
  {B : FramedTwoBordism (f.comp i) (g.comp i)} {C : FramedTwoBordism (f.comp h) (g.comp h)}
  {D : FramedTwoBordism (g.comp h) (g.comp i)} {U U' : FramedTwoBordism (f.comp h) (g.comp i)}

/-- Before the profile a composite of `C` with a translate of `D` above it is `S`. -/
theorem agreeOn_upper_before_profile {K₁ bS b m ζ η ηD : ℝ} {c : ℝ → ℝ}
    {U : FramedTwoBordism (f.comp h) (g.comp i)}
    (hcr : ∀ s, K₁ ≤ s → c s = g.length) (hbS : AgreeOn (aboveHeight bS) S.toSurface g.toSurface)
    (hC : AgreeOn (leftOfCurve fun s ↦ c s + η) C.toSurface S.toSurface)
    (hD : AgreeOn (beforeTime (g.length + ηD)) D.toSurface g.toSurface)
    (hUC : AgreeOn (belowHeight (m + 1)) U.toSurface C.toSurface)
    (hUD : AgreeOn (aboveHeight m) U.toSurface (D.toSurface.translate b 0))
    (hK : K₁ ≤ m) (hbm : bS ≤ m) (hη : ζ ≤ η) (hηD : ζ ≤ ηD) :
    AgreeOn (leftOfCurve fun s ↦ c s + ζ) U.toSurface S.toSurface := by
  intro p (hp : p.2.1 < c p.1 + ζ)
  rcases lt_or_ge p.1 (m + 1) with hs | hs
  · have e := hUC p hs
    have e' := hC p (show p.2.1 < c p.1 + η by linarith [hη])
    exact ⟨e.1.trans e'.1, e.2.trans e'.2⟩
  · have hs' : m < p.1 := by linarith
    have hcp : c p.1 = g.length := hcr _ (by linarith [hK])
    have e := hUD p hs'
    have e₁ := hD (p.1 - b, p.2) (show p.2.1 < g.length + ηD by linarith [hηD])
    have e₂ := hbS p (show bS < p.1 by linarith [hbm])
    simp only [mem_translate, frame_translate, sub_zero] at e
    exact ⟨e.1.trans (e₁.1.trans (((g.isHeightInvariant.mem_iff p.1 (p.1 - b, p.2)).trans
        Iff.rfl).trans e₂.1.symm)),
      e.2.trans (e₁.2.trans ((g.isHeightInvariant.frame_eq p.1 (p.1 - b, p.2)).trans
        e₂.2.symm))⟩

/-- Before the profile a composite of `A` with a translate of `B` above it is the translate of
`S`. -/
theorem agreeOn_lower_before_profile {K₁ aS a k ζ η ηA : ℝ} {c : ℝ → ℝ}
    {U : FramedTwoBordism (f.comp h) (g.comp i)}
    (hcl : ∀ s, s ≤ -K₁ → c s = f.length) (haS : AgreeOn (belowHeight aS) S.toSurface f.toSurface)
    (hA : AgreeOn (beforeTime (f.length + ηA)) A.toSurface f.toSurface)
    (hB : AgreeOn (leftOfCurve fun s ↦ c s + η) B.toSurface S.toSurface)
    (hUA : AgreeOn (belowHeight (k + 1)) U.toSurface A.toSurface)
    (hUB : AgreeOn (aboveHeight k) U.toSurface (B.toSurface.translate a 0))
    (hK : k + 1 - a ≤ -K₁) (hka : k + 1 - a ≤ aS) (hη : ζ ≤ η) (hηA : ζ ≤ ηA) :
    AgreeOn (leftOfCurve fun s ↦ c (s - a) + ζ) U.toSurface (S.toSurface.translate a 0) := by
  intro q (hq' : q.2.1 < c (q.1 - a) + ζ)
  rcases lt_or_ge q.1 (k + 1) with hs | hs
  · have hcq : c (q.1 - a) = f.length := hcl _ (by linarith)
    have e := hUA q hs
    have e₁ := hA q (show q.2.1 < f.length + ηA by linarith [hηA])
    have e₂ := agreeOn_translate_below haS a q (show q.1 < aS + a by linarith [hka])
    exact ⟨e.1.trans (e₁.1.trans e₂.1.symm), e.2.trans (e₁.2.trans e₂.2.symm)⟩
  · have e := hUB q (show k < q.1 by linarith)
    simp only [mem_translate, frame_translate, sub_zero] at e ⊢
    have e' := hB (q.1 - a, q.2.1, q.2.2) (show q.2.1 < c (q.1 - a) + η by linarith [hη])
    exact ⟨e.1.trans e'.1, e.2.trans e'.2⟩

/-- Behind the profile a composite of `A` with a translate of `B` above it is `T` slid by the
profile. -/
theorem agreeOn_lower_behind_profile {K₁ bT a k ζ η ηA : ℝ} {c μ : ℝ → ℝ}
    {U : FramedTwoBordism (f.comp h) (g.comp i)} (hcl : ∀ s, s ≤ -K₁ → c s = f.length)
    (hdl : ∀ s, s < -K₁ → deriv c s = 0) (hbT : AgreeOn (aboveHeight bT) T.toSurface i.toSurface)
    (hA : AgreeOn (afterTime (f.length - ηA)) A.toSurface (T.toSurface.translate 0 f.length))
    (hB : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ B.toSurface.carrier ↔ unshear c q ∈ i.toSurface.carrier) ∧
        B.toSurface.frame q = i.toSurface.shearFrame c μ q)
    (hUA : AgreeOn (belowHeight (k + 1)) U.toSurface A.toSurface)
    (hUB : AgreeOn (aboveHeight k) U.toSurface (B.toSurface.translate a 0))
    (hK : k + 1 - a ≤ -K₁) (hbk : bT ≤ k) (hη : ζ ≤ η) (hηA : ζ ≤ ηA) :
    ∀ q ∈ rightOfCurve (fun s ↦ c (s - a) - ζ),
      (q ∈ U.toSurface.carrier ↔ unshear (fun s ↦ c (s - a)) q ∈ T.toSurface.carrier) ∧
        U.toSurface.frame q = T.toSurface.shearFrame (fun s ↦ c (s - a)) μ q := by
  intro q (hq' : c (q.1 - a) - ζ < q.2.1)
  set ca : ℝ → ℝ := fun s ↦ c (s - a)
  have hcad : ∀ s, deriv ca s = deriv c (s - a) := fun s ↦ deriv_comp_sub_const ..
  rcases lt_or_ge q.1 (k + 1) with hs | hs
  · have hcq : ca q.1 = f.length := hcl _ (by linarith)
    have hd0 : deriv ca q.1 = 0 := (hcad _).trans (hdl _ (by linarith))
    have e := hUA q hs
    have e' := hA q (show f.length - ηA < q.2.1 by
      linarith [hηA, show c (q.1 - a) = f.length from hcq])
    refine ⟨e.1.trans (e'.1.trans ?_), e.2.trans (e'.2.trans ?_)⟩
    · simp [mem_translate, unshear, hcq]
    · funext j
      simp [frame_translate, shearFrame, unshear, hcq, hd0]
  · have hk : k < q.1 := by linarith
    have e := hUB q hk
    simp only [mem_translate, frame_translate, sub_zero] at e
    set p : SurfaceSpace := (q.1 - a, q.2.1, q.2.2)
    have e' := hB p (show c p.1 - η < p.2.1 by linarith [hη])
    have hx := hbT (unshear ca q) (show bT < q.1 from hbk.trans_lt hk)
    have hinv : (unshear c p ∈ i.toSurface.carrier ↔ unshear ca q ∈ i.toSurface.carrier) ∧
        i.toSurface.frame (unshear c p) = i.toSurface.frame (unshear ca q) :=
      ⟨(i.isHeightInvariant.mem_iff q.1 _).trans Iff.rfl, i.isHeightInvariant.frame_eq q.1 _⟩
    refine ⟨e.1.trans (e'.1.trans (hinv.1.trans hx.1.symm)), e.2.trans (e'.2.trans ?_)⟩
    funext j
    simp only [shearFrame, hinv.2, hx.2, hcad]
    rfl

/-- Behind the profile the translate of a composite of `C` with a translate of `D` above it is the
translate of `T` slid by the profile. -/
theorem agreeOn_upper_behind_profile {K₁ aT a b m ζ η ηD : ℝ} {c μ' : ℝ → ℝ}
    {U : FramedTwoBordism (f.comp h) (g.comp i)} (hcr : ∀ s, K₁ ≤ s → c s = g.length)
    (hdr : ∀ s, K₁ < s → deriv c s = 0) (haT : AgreeOn (belowHeight aT) T.toSurface h.toSurface)
    (hD : AgreeOn (afterTime (g.length - ηD)) D.toSurface (T.toSurface.translate 0 g.length))
    (hC : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ C.toSurface.carrier ↔ unshear c q ∈ h.toSurface.carrier) ∧
        C.toSurface.frame q = h.toSurface.shearFrame c μ' q)
    (hUC : AgreeOn (belowHeight (m + 1)) U.toSurface C.toSurface)
    (hUD : AgreeOn (aboveHeight m) U.toSurface (D.toSurface.translate b 0))
    (hK : K₁ ≤ m) (hmb : m + 1 ≤ aT + b) (hη : ζ ≤ η) (hηD : ζ ≤ ηD) :
    ∀ q ∈ rightOfCurve (fun s ↦ c (s - a) - ζ),
      (q ∈ (U.toSurface.translate a 0).carrier ↔
          unshear (fun s ↦ c (s - a)) q ∈ (T.toSurface.translate (a + b) 0).carrier) ∧
        (U.toSurface.translate a 0).frame q =
          (T.toSurface.translate (a + b) 0).shearFrame (fun s ↦ c (s - a)) μ' q := by
  intro q (hq' : c (q.1 - a) - ζ < q.2.1)
  set ca : ℝ → ℝ := fun s ↦ c (s - a)
  have hcad : ∀ s, deriv ca s = deriv c (s - a) := fun s ↦ deriv_comp_sub_const ..
  simp only [mem_translate, frame_translate, sub_zero]
  set p : SurfaceSpace := (q.1 - a, q.2.1, q.2.2)
  rcases lt_or_ge p.1 (m + 1) with hs | hs
  · have e := hUC p hs
    have e' := hC p (show c p.1 - η < p.2.1 by linarith [hη])
    set x : SurfaceSpace :=
      ((unshear ca q).1 - (a + b), (unshear ca q).2.1, (unshear ca q).2.2) with hx_def
    have hx := haT x (show q.1 - (a + b) < aT by
      linarith [hmb, show q.1 - a < m + 1 from hs])
    have hinv : (unshear c p ∈ h.toSurface.carrier ↔ x ∈ h.toSurface.carrier) ∧
        h.toSurface.frame (unshear c p) = h.toSurface.frame x :=
      ⟨(h.isHeightInvariant.mem_iff x.1 _).trans Iff.rfl, h.isHeightInvariant.frame_eq x.1 _⟩
    refine ⟨e.1.trans (e'.1.trans (hinv.1.trans hx.1.symm)), e.2.trans (e'.2.trans ?_)⟩
    funext j
    simp only [shearFrame, frame_translate, sub_zero, ← hx_def, hinv.2, hx.2, hcad]
    rfl
  · have hs' : m < p.1 := by linarith
    have hcp : c p.1 = g.length := hcr _ (by linarith)
    have hc₁ : ca q.1 = g.length := hcp
    have hc₂ : deriv ca q.1 = 0 := (hcad _).trans (hdr _ (hK.trans_lt hs'))
    have e := hUD p hs'
    simp only [mem_translate, frame_translate, sub_zero] at e
    have e' := hD (p.1 - b, p.2) (show g.length - ηD < p.2.1 by linarith [hηD])
    refine ⟨e.1.trans (e'.1.trans ?_), e.2.trans (e'.2.trans ?_)⟩
    · simp [mem_translate, unshear, hc₁, p, sub_sub]
    · funext j
      simp [frame_translate, shearFrame, unshear, hc₁, hc₂, p, sub_sub]

/-- Exchange for right whiskerings along one profile: `f` followed by `T`, then `S` followed by
`i`, is equivalent to `S` followed by `h`, then `g` followed by `T`. -/
theorem isEquivalent_exchange_of_profile {c μ μ' : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hc : IsProfile f.length g.length c) (hμ : ContDiff ℝ ∞ μ) (hμ0 : ∀ r < η, μ r = 0)
    (hμ' : ContDiff ℝ ∞ μ') (hμ'0 : ∀ r < η, μ' r = 0) (hA : IsWhiskerLeft f T A)
    (hBl : AgreeOn (leftOfCurve fun s ↦ c s + η) B.toSurface S.toSurface)
    (hBr : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ B.toSurface.carrier ↔ unshear c q ∈ i.toSurface.carrier) ∧
        B.toSurface.frame q = i.toSurface.shearFrame c μ q)
    (hCl : AgreeOn (leftOfCurve fun s ↦ c s + η) C.toSurface S.toSurface)
    (hCr : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ C.toSurface.carrier ↔ unshear c q ∈ h.toSurface.carrier) ∧
        C.toSurface.frame q = h.toSurface.shearFrame c μ' q)
    (hD : IsWhiskerLeft g T D) (hU : IsVertComp A B U) (hU' : IsVertComp C D U') :
    U.IsEquivalent U' := by
  obtain ⟨ηA, hηA, hAl, hAr⟩ := hA
  obtain ⟨ηD, hηD, hDl, hDr⟩ := hD
  obtain ⟨K₁, hcl, hcr⟩ := hc.exists_eq
  obtain ⟨hd0l, hd0r, -⟩ := exists_abs_deriv_le_of_eq_const hc.contDiff hcl hcr
  obtain ⟨aS, haS⟩ := S.exists_bottom
  obtain ⟨bS, hbS⟩ := S.exists_top
  obtain ⟨aT, haT⟩ := T.exists_bottom
  obtain ⟨bT, hbT⟩ := T.exists_top
  obtain ⟨bA, hbA⟩ := A.exists_top
  obtain ⟨aB, haB⟩ := B.exists_bottom
  obtain ⟨bC, hbC⟩ := C.exists_top
  obtain ⟨aD, haD⟩ := D.exists_bottom
  -- a composite of `A` and `B` with `B` high up, and one of `C` and `D` with `D` high up
  set k₁ := max bA bT
  set a := k₁ + 1 + max K₁ (max (-aS) (-aB))
  have hka : k₁ + 1 - a ≤ -K₁ ∧ k₁ + 1 - a ≤ aS ∧ k₁ + 1 ≤ aB + a := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [a] <;>
      linarith [le_max_left K₁ (max (-aS) (-aB)), le_max_right K₁ (max (-aS) (-aB)),
        le_max_left (-aS) (-aB), le_max_right (-aS) (-aB)]
  obtain ⟨U₁, hU₁, hU₁A, hU₁B⟩ :=
    exists_isVertComp_translate A B hbA haB (le_max_left bA bT) hka.2.2
  set m₁ := max (max K₁ 0) (max bS bC)
  have hm₁ : K₁ ≤ m₁ ∧ 0 ≤ m₁ ∧ bS ≤ m₁ ∧ bC ≤ m₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  set b := m₁ + 1 + max (max (-aD) (-aT)) (-a)
  have hmb : m₁ + 1 ≤ aD + b ∧ m₁ + 1 ≤ aT + b ∧ 0 ≤ a + b := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [b] <;>
      linarith [le_max_left (max (-aD) (-aT)) (-a), le_max_right (max (-aD) (-aT)) (-a),
        le_max_left (-aD) (-aT), le_max_right (-aD) (-aT), hm₁.2.1]
  obtain ⟨U₂, hU₂, hU₂C, hU₂D⟩ := exists_isVertComp_translate C D hbC haD hm₁.2.2.2 hmb.1
  -- `U₁` and the translate of `U₂` differ by a slide of `T` behind the profile of `S`
  suffices key : U₁.toSurface.IsEquivalent (U₂.toSurface.translate a 0) by
    have h₂ := U₂.isEquivalent_translate' a
    exact (hU.isEquivalent_of_same hU₁).trans
      ((key.trans h₂.symm).trans (hU₂.isEquivalent_of_same hU'))
  obtain ⟨θ, Kθ, ηθ, hηθ, ⟨hθ, hθ'⟩, hsnd, hpos, hθfix, hKθ, hKfix, hθT⟩ :=
    T.exists_slide_translate (d := a + b) hmb.2.2
  set ζ := min (min η ηθ) (min ηA ηD)
  have hζ : ζ ≤ η ∧ ζ ≤ ηθ ∧ ζ ≤ ηA ∧ ζ ≤ ηD :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hleft₂ := agreeOn_upper_before_profile hcr hbS hCl hDl hU₂C hU₂D hm₁.1 hm₁.2.2.1
    hζ.1 hζ.2.2.2
  have hleft₁ := agreeOn_lower_before_profile hcl haS hAl hBl hU₁A hU₁B hka.1 hka.2.1
    hζ.1 hζ.2.2.1
  obtain ⟨K₀, hK₀, hout⟩ := exists_agreeOn_compl_translate U₁ U₂ a
  refine isEquivalent_of_shearedSlide (A := T.toSurface) (A' := T.toSurface.translate (a + b) 0)
    (c := fun s ↦ c (s - a)) (μ := μ) (μ' := μ') (η := ζ) (lt_min (lt_min hη hηθ) (lt_min hηA hηD))
    θ hθ hθ' hsnd hpos (fun x hx ↦ hθfix x (hx.trans_le hζ.2.1)) hKθ hKfix (fun q _ ↦ hθT q)
    (hc.contDiff.comp (contDiff_id.sub contDiff_const)) hμ
    (fun r hr ↦ hμ0 r (hr.trans_le hζ.1)) hμ' (fun r hr ↦ hμ'0 r (hr.trans_le hζ.1))
    (fun q hq ↦ ?_)
    (agreeOn_lower_behind_profile hcl hd0l hbT hAr hBr hU₁A hU₁B hka.1 (le_max_right bA bT)
      hζ.1 hζ.2.2.1)
    (agreeOn_upper_behind_profile hcr hd0r haT hDr hCr hU₂C hU₂D hm₁.1 hmb.2.1
      hζ.1 hζ.2.2.2) hK₀ hout
  -- before the profile both are `S`, moved up by `a`
  have e := hleft₁ q hq
  have e' : (q ∈ (U₂.toSurface.translate a 0).carrier ↔
      q ∈ (S.toSurface.translate a 0).carrier) ∧
      (U₂.toSurface.translate a 0).frame q = (S.toSurface.translate a 0).frame q := by
    simp only [mem_translate, frame_translate, sub_zero]
    exact hleft₂ (q.1 - a, q.2.1, q.2.2) hq
  exact ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩

end FramedTwoBordism

end CobordismLow
