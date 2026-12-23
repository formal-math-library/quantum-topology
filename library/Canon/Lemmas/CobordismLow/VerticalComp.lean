import Canon.CobordismLow.Framed.VerticalComposite
import Canon.Lemmas.CobordismLow.FramedDiffeo
import Canon.Lemmas.CobordismLow.Glue
import Canon.Lemmas.CobordismLow.HeightShift

/-!
# Vertical composition of framed 2-bordisms

Vertical composites exist. Two composites of the same pair differ by a slide in height and so are
equivalent, composites of equivalent pairs are equivalent, the cylinders are two-sided units and
composition is associative up to equivalence.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X Y : FramedPoints} {M N P Q : FramedBordism X Y}

namespace FramedTwoBordism

/-- A translate in height of a 2-bordism is the cylinder on its source below some height. -/
theorem agreeOn_translate_below {T : FramedTwoBordism N P} {a : ℝ}
    (h : AgreeOn (belowHeight a) T.toSurface N.toSurface) (c : ℝ) :
    AgreeOn (belowHeight (a + c)) (T.toSurface.translate c 0) N.toSurface := by
  have := (h.translate c 0).mono (U' := belowHeight (a + c)) fun q hq ↦ by
    simp only [belowHeight, mem_ofPred_eq] at hq ⊢
    linarith
  rwa [N.isHeightInvariant c] at this

/-- A translate in height of a 2-bordism is the cylinder on its target above some height. -/
theorem agreeOn_translate_above {T : FramedTwoBordism N P} {b : ℝ}
    (h : AgreeOn (aboveHeight b) T.toSurface P.toSurface) (c : ℝ) :
    AgreeOn (aboveHeight (b + c)) (T.toSurface.translate c 0) P.toSurface := by
  have := (h.translate c 0).mono (U' := aboveHeight (b + c)) fun q hq ↦ by
    simp only [aboveHeight, mem_ofPred_eq] at hq ⊢
    linarith
  rwa [P.isHeightInvariant c] at this

/-- Agreement of a surface with a height-invariant one between two times passes to translates. -/
theorem agreeOn_translate_sheet {A : FramedSurface} {Z : FramedPoints} {W : Set (ℝ × Ambient)}
    (h : AgreeOn {q | q.2 ∈ W} A Z.sheet) (c : ℝ) :
    AgreeOn {q | q.2 ∈ W} (A.translate c 0) Z.sheet := by
  have := (h.translate c 0).mono (U' := {q | q.2 ∈ W}) fun q (hq : q.2 ∈ W) ↦ by simpa using hq
  rwa [Z.translate_sheet] at this

/-- Two 2-bordisms glued at given heights form a 2-bordism. -/
theorem exists_glue_heights (S : FramedTwoBordism M N) (T : FramedTwoBordism N P) {c k₁ k₂ : ℝ}
    (hk : k₁ < k₂) (hS : AgreeOn (aboveHeight k₁) S.toSurface N.toSurface)
    (hT : AgreeOn (belowHeight k₂) (T.toSurface.translate c 0) N.toSurface) :
    ∃ U : FramedTwoBordism M P, AgreeOn (belowHeight k₂) U.toSurface S.toSurface ∧
      AgreeOn (aboveHeight k₁) U.toSurface (T.toSurface.translate c 0) := by
  set A := S.toSurface
  set B := T.toSurface.translate c 0
  have hAB : AgreeOn (belowHeight k₂ ∩ aboveHeight k₁) A B :=
    (hS.mono inter_subset_right).trans (hT.mono inter_subset_left).symm
  set W := glue A B (isOpen_belowHeight k₂) (isOpen_aboveHeight k₁) hAB
  have hWA : AgreeOn (belowHeight k₂) W A := agreeOn_glue_left _ _ hAB
  have hWB : AgreeOn (aboveHeight k₁) W B := agreeOn_glue_right _ _ hAB
  have hcases : ∀ q : SurfaceSpace, q ∈ belowHeight k₂ ∨ q ∈ aboveHeight k₁ := fun q ↦
    (lt_or_ge q.1 k₂).imp id fun h ↦ show k₁ < q.1 from hk.trans_le h
  refine ⟨⟨W, fun K hK ↦ ?_, ?_, ?_, ?_, ?_⟩, hWA, hWB⟩
  · obtain ⟨m, hm₁, hm₂⟩ := exists_between hk
    have hBc : IsCompact (B.carrier ∩ heightTime ⁻¹' K) := by
      have he : B.carrier ∩ heightTime ⁻¹' K = (fun q : SurfaceSpace ↦ (q.1 + c, q.2)) ''
          (T.toSurface.carrier ∩
            heightTime ⁻¹' ((fun x : ℝ × ℝ ↦ (x.1 - c, x.2)) '' K)) := by
        ext q
        constructor
        · rintro ⟨hq, hqK⟩
          exact ⟨(q.1 - c, q.2), ⟨by simpa using mem_translate.1 hq, _, hqK, rfl⟩, by simp⟩
        · rintro ⟨r, ⟨hr, x, hx, hxr⟩, rfl⟩
          refine ⟨mem_translate.2 (by simpa using hr), ?_⟩
          have : heightTime (r.1 + c, r.2) = x := by
            simp only [heightTime, Prod.ext_iff] at hxr ⊢
            exact ⟨by linarith [hxr.1], hxr.2.symm⟩
          rwa [mem_preimage, this]
      rw [he]
      exact (T.isCompact_inter _ (hK.image (by fun_prop))).image (by fun_prop)
    have he : W.carrier ∩ heightTime ⁻¹' K =
        (A.carrier ∩ heightTime ⁻¹' K ∩ {q | q.1 ≤ m}) ∪
          (B.carrier ∩ heightTime ⁻¹' K ∩ {q | m ≤ q.1}) := by
      ext q
      constructor
      · rintro ⟨hq, hqK⟩
        rcases le_or_gt q.1 m with h | h
        · exact Or.inl ⟨⟨(hWA q (h.trans_lt hm₂)).1.1 hq, hqK⟩, h⟩
        · exact Or.inr ⟨⟨(hWB q (hm₁.trans h)).1.1 hq, hqK⟩, h.le⟩
      · rintro (⟨⟨hq, hqK⟩, h⟩ | ⟨⟨hq, hqK⟩, h⟩)
        · exact ⟨(hWA q (lt_of_le_of_lt h hm₂)).1.2 hq, hqK⟩
        · exact ⟨(hWB q (lt_of_lt_of_le hm₁ h)).1.2 hq, hqK⟩
    rw [he]
    exact ((S.isCompact_inter K hK).inter_right
      (isClosed_le continuous_fst continuous_const)).union
        (hBc.inter_right (isClosed_le continuous_const continuous_fst))
  · obtain ⟨a, ha⟩ := S.exists_bottom
    exact ⟨min a k₂, (hWA.mono fun q (hq : q.1 < min a k₂) ↦ hq.trans_le (min_le_right _ _)).trans
      (ha.mono fun q (hq : q.1 < min a k₂) ↦ hq.trans_le (min_le_left _ _))⟩
  · obtain ⟨b, hb⟩ := T.exists_top
    exact ⟨max (b + c) k₁,
      (hWB.mono fun q (hq : max (b + c) k₁ < q.1) ↦ (le_max_right _ _).trans_lt hq).trans
        ((agreeOn_translate_above hb c).mono
          fun q (hq : max (b + c) k₁ < q.1) ↦ (le_max_left _ _).trans_lt hq)⟩
  · obtain ⟨δ₁, hδ₁, h₁⟩ := S.exists_left
    obtain ⟨δ₂, hδ₂, h₂⟩ := T.exists_left
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q (hq : q.2.1 < min δ₁ δ₂) ↦ ?_⟩
    rcases hcases q with h | h
    · have e := h₁ q (hq.trans_le (min_le_left _ _))
      exact ⟨(hWA q h).1.trans e.1, (hWA q h).2.trans e.2⟩
    · have e := agreeOn_translate_sheet (W := {r | r.1 < δ₂}) h₂ c q
        (hq.trans_le (min_le_right _ _))
      exact ⟨(hWB q h).1.trans e.1, (hWB q h).2.trans e.2⟩
  · obtain ⟨R₁, h₁⟩ := S.exists_right
    obtain ⟨R₂, h₂⟩ := T.exists_right
    refine ⟨max R₁ R₂, fun q (hq : max R₁ R₂ < q.2.1) ↦ ?_⟩
    rcases hcases q with h | h
    · have e := h₁ q ((le_max_left _ _).trans_lt hq)
      exact ⟨(hWA q h).1.trans e.1, (hWA q h).2.trans e.2⟩
    · have e := agreeOn_translate_sheet (W := {r | R₂ < r.1}) h₂ c q
        ((le_max_right _ _).trans_lt hq)
      exact ⟨(hWB q h).1.trans e.1, (hWB q h).2.trans e.2⟩

/-- Vertical composites exist. -/
theorem exists_isVertComp (S : FramedTwoBordism M N) (T : FramedTwoBordism N P) :
    ∃ U, IsVertComp S T U := by
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨a, ha⟩ := T.exists_bottom
  have hT := agreeOn_translate_below ha (b + 1 - a)
  rw [add_sub_cancel] at hT
  obtain ⟨U, h₁, h₂⟩ := exists_glue_heights S T (lt_add_one b) hb hT
  exact ⟨U, _, b, b + 1, lt_add_one b, hb, hT, h₁, h₂⟩

/-- The cylinder is a right unit: a 2-bordism is a composite of itself and the cylinder on its
target. -/
theorem isVertComp_id (S : FramedTwoBordism M N) (I : FramedTwoBordism N N)
    (hI : I.toSurface = N.toSurface) : IsVertComp S I S := by
  obtain ⟨b, hb⟩ := S.exists_top
  refine ⟨0, b, b + 1, lt_add_one b, hb, ?_, .refl _ _, ?_⟩
  · rw [translate_zero, hI]
    exact .refl _ _
  · rwa [translate_zero, hI]

/-- The cylinder is a left unit: a 2-bordism is a composite of the cylinder on its source and
itself. -/
theorem id_isVertComp (I : FramedTwoBordism M M) (hI : I.toSurface = M.toSurface)
    (S : FramedTwoBordism M N) : IsVertComp I S S := by
  obtain ⟨a, ha⟩ := S.exists_bottom
  refine ⟨0, a - 1, a, sub_one_lt a, ?_, ?_, ?_, ?_⟩
  · rw [hI]
    exact .refl _ _
  · rwa [translate_zero]
  · rwa [hI]
  · rw [translate_zero]
    exact .refl _ _

variable {S S' : FramedTwoBordism M N} {T T' : FramedTwoBordism N P}
  {U U' : FramedTwoBordism M P}

/-- Composites of two shifts `c ≤ c + d` are equivalent, by a slide in height. -/
theorem isEquivalent_of_shift_add {c d k₁ k₂ k₁' k₂' : ℝ} (hd : 0 ≤ d) (hk : k₁ < k₂)
    (hk' : k₁' < k₂') (hS : AgreeOn (aboveHeight k₁) S.toSurface N.toSurface)
    (hS' : AgreeOn (aboveHeight k₁') S.toSurface N.toSurface)
    (hT : AgreeOn (belowHeight k₂) (T.toSurface.translate c 0) N.toSurface)
    (hT' : AgreeOn (belowHeight k₂') (T.toSurface.translate (c + d) 0) N.toSurface)
    (h₁ : AgreeOn (belowHeight k₂) U.toSurface S.toSurface)
    (h₂ : AgreeOn (aboveHeight k₁) U.toSurface (T.toSurface.translate c 0))
    (h₁' : AgreeOn (belowHeight k₂') U'.toSurface S.toSurface)
    (h₂' : AgreeOn (aboveHeight k₁') U'.toSurface (T.toSurface.translate (c + d) 0)) :
    U.IsEquivalent U' := by
  obtain ⟨bT, hbT⟩ := T.exists_top
  obtain ⟨δ, hδ, hleft⟩ := U.exists_left
  obtain ⟨δ', hδ', hleft'⟩ := U'.exists_left
  obtain ⟨R, hright⟩ := U.exists_right
  obtain ⟨R', hright'⟩ := U'.exists_right
  set B := max (max R R') 0
  obtain ⟨χ, hχ, hχl, hχr, hχm, -, -, hχb⟩ :=
    exists_profile (L := 0) (L' := 0) (a := 0) (b := B) (D := d) (le_max_right _ _) hd hd
  have hχ0 : ∀ t, 0 ≤ χ t := fun t ↦ by simpa using (hχb t).1
  set w := (k₂ - k₁) / 3
  have hw : 0 < w := div_pos (by linarith) three_pos
  have hw3 : w * 3 = k₂ - k₁ := div_mul_cancel₀ _ three_ne_zero
  set Z := max (bT + c + d) k₂
  obtain ⟨θ, Z', hθ, hθ', hsnd, hfix, hlow, hmove, hhigh, hpos, hbd⟩ :=
    exists_heightSlide (a := fun _ ↦ k₁ + w) (w := w) (R := Z) hχ contDiff_const hχ0
      (fun t ↦ (hχb t).2) hw fun _ ↦ by linarith [le_max_right (bT + c + d) k₂]
  -- the part above `k₁` of `U'` is the translate of `T`, the part below `k₂ + d` is `S`
  have hT'' : AgreeOn (belowHeight (k₂ + d)) (T.toSurface.translate (c + d) 0) N.toSurface := by
    have := (hT.translate d 0).mono (U' := belowHeight (k₂ + d)) fun r hr ↦ by
      simp only [belowHeight, mem_ofPred_eq] at hr ⊢
      linarith
    rwa [translate_translate, add_zero, N.isHeightInvariant d] at this
  have hU'up : AgreeOn (aboveHeight k₁) U'.toSurface (T.toSurface.translate (c + d) 0) := by
    intro r hr
    rcases lt_or_ge k₁' r.1 with h | h
    · exact h₂' r h
    · have hr' : r ∈ belowHeight k₂' := h.trans_lt hk'
      exact ((h₁'.mono inter_subset_left).trans ((hS.mono inter_subset_right).trans
        (hT'.mono inter_subset_left).symm)) r ⟨hr', hr⟩
  have hU'down : AgreeOn (belowHeight (k₂ + d)) U'.toSurface S.toSurface := by
    intro r hr
    rcases lt_or_ge r.1 k₂' with h | h
    · exact h₁' r h
    · have hr' : r ∈ aboveHeight k₁' := hk'.trans_le h
      exact ((h₂'.mono inter_subset_left).trans ((hT''.mono inter_subset_right).trans
        (hS'.mono inter_subset_left).symm)) r ⟨hr', hr⟩
  have key : ∀ q : SurfaceSpace,
      (((θ (heightTime q)).1, q.2) ∈ U'.toSurface.carrier ↔ q ∈ U.toSurface.carrier) ∧
        U'.toSurface.frame ((θ (heightTime q)).1, q.2) = U.toSurface.frame q := by
    intro q
    set r : SurfaceSpace := ((θ (heightTime q)).1, q.2) with hr
    have hqr : q.1 ≤ r.1 ∧ r.1 ≤ q.1 + χ q.2.1 := hbd (heightTime q)
    have hsheet : ∀ Z : FramedPoints, (r ∈ Z.sheet.carrier ↔ q ∈ Z.sheet.carrier) ∧
        Z.sheet.frame r = Z.sheet.frame q := fun Z ↦ ⟨Iff.rfl, rfl⟩
    rcases lt_or_ge q.2.1 (min δ δ') with ht | ht
    · have e := hleft q (ht.trans_le (min_le_left _ _))
      have e' := hleft' r (ht.trans_le (min_le_right _ _))
      exact ⟨e'.1.trans ((hsheet X).1.trans e.1.symm), e'.2.trans ((hsheet X).2.trans e.2.symm)⟩
    rcases lt_or_ge (max R R') q.2.1 with ht' | ht'
    · have e := hright q ((le_max_left _ _).trans_lt ht')
      have e' := hright' r ((le_max_right _ _).trans_lt ht')
      exact ⟨e'.1.trans ((hsheet Y).1.trans e.1.symm), e'.2.trans ((hsheet Y).2.trans e.2.symm)⟩
    have hχq : χ q.2.1 = d :=
      hχm _ ⟨le_trans (lt_min hδ hδ').le ht, ht'.trans (le_max_left _ _)⟩
    rcases le_or_gt q.1 (k₁ + w) with hlo | hlo
    · -- below the band nothing moves
      have hrq : r = q := Prod.ext (congrArg Prod.fst (hlow (heightTime q) hlo) :) rfl
      have hq2 : q.1 < k₂ := by linarith [hw3]
      have e := hU'down q (show q.1 < k₂ + d by linarith)
      rw [hrq]
      exact ⟨e.1.trans (h₁ q hq2).1.symm, e.2.trans (h₁ q hq2).2.symm⟩
    have hq1 : k₁ < q.1 := by linarith
    have e := h₂ q hq1
    have e' := hU'up r (hq1.trans_le hqr.1)
    -- it is enough to compare the translate of `T` at `q` and at the point below `r`
    set p : SurfaceSpace := (r.1 - d, q.2)
    have hp : (r ∈ (T.toSurface.translate (c + d) 0).carrier ↔
        p ∈ (T.toSurface.translate c 0).carrier) ∧
        (T.toSurface.translate (c + d) 0).frame r = (T.toSurface.translate c 0).frame p := by
      simp [mem_translate, frame_translate, p, r, sub_sub, add_comm c d]
    suffices h : (p ∈ (T.toSurface.translate c 0).carrier ↔
        q ∈ (T.toSurface.translate c 0).carrier) ∧
        (T.toSurface.translate c 0).frame p = (T.toSurface.translate c 0).frame q from
      ⟨e'.1.trans (hp.1.trans (h.1.trans e.1.symm)), e'.2.trans (hp.2.trans (h.2.trans e.2.symm))⟩
    have hinv : ∀ A : FramedBordism X Y,
        (p ∈ A.toSurface.carrier ↔ q ∈ A.toSurface.carrier) ∧
          A.toSurface.frame p = A.toSurface.frame q := fun A ↦
      ⟨(A.isHeightInvariant.mem_iff q.1 p).trans Iff.rfl,
        A.isHeightInvariant.frame_eq q.1 p⟩
    rcases lt_or_ge q.1 k₂ with hmid | hmid
    · have a₁ := hT p (show r.1 - d < k₂ by linarith [hqr.2])
      have a₂ := hT q hmid
      exact ⟨a₁.1.trans ((hinv N).1.trans a₂.1.symm), a₁.2.trans ((hinv N).2.trans a₂.2.symm)⟩
    rcases le_or_gt q.1 Z with hZ | hZ
    · have hm := hmove (heightTime q) (by
        change k₁ + w + w ≤ q.1
        linarith [hw3]) hZ
      have hpq : p = q := Prod.ext (by
        change (θ (heightTime q)).1 - d = q.1
        rw [hm]
        change q.1 + χ q.2.1 - d = q.1
        rw [hχq, add_sub_cancel_right]) rfl
      rw [hpq]
      exact ⟨Iff.rfl, rfl⟩
    · have hA := agreeOn_translate_above hbT c
      have hZ' : bT + c + d < q.1 := (le_max_left _ _).trans_lt hZ
      have a₁ := hA p (show bT + c < r.1 - d by linarith [hqr.1])
      have a₂ := hA q (show bT + c < q.1 by linarith)
      exact ⟨a₁.1.trans ((hinv P).1.trans a₂.1.symm), a₁.2.trans ((hinv P).2.trans a₂.2.symm)⟩
  refine isEquivalent_of_heightHomeomorph θ hθ hθ' hsnd hpos
    (isCompact_Icc (a := (k₁ + w, -1)) (b := (max Z' (k₁ + w), B + 1))) (fun x hx ↦ ?_)
    (fun q ↦ (key q).1) fun q _ ↦ (key q).2
  rw [← Icc_prod_Icc, mem_prod, not_and_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le,
    not_le, not_le, not_le] at hx
  rcases hx with (h | h) | (h | h)
  · exact hlow x h.le
  · exact hhigh x ((le_max_left _ _).trans h.le)
  · exact hfix x (hχl _ (by linarith))
  · exact hfix x (hχr _ h.le)

/-- Any two vertical composites of a pair are equivalent. -/
theorem IsVertComp.isEquivalent_of_same (h : IsVertComp S T U) (h' : IsVertComp S T U') :
    U.IsEquivalent U' := by
  obtain ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩ := h
  obtain ⟨c', k₁', k₂', hk', hS', hT', h₁', h₂'⟩ := h'
  rcases le_total c c' with hc | hc
  · obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ c' = c + d := ⟨c' - c, by linarith, by ring⟩
    exact isEquivalent_of_shift_add hd hk hk' hS hS' hT hT' h₁ h₂ h₁' h₂'
  · obtain ⟨d, hd, rfl⟩ : ∃ d, 0 ≤ d ∧ c = c' + d := ⟨c - c', by linarith, by ring⟩
    exact FramedSurface.IsEquivalent.symm
      (isEquivalent_of_shift_add hd hk' hk hS' hS hT' hT h₁' h₂' h₁ h₂)

/-- Vertical composites of equivalent pairs are equivalent. -/
theorem IsVertComp.isEquivalent (h : IsVertComp S T U) (h' : IsVertComp S' T' U')
    (hS : S.IsEquivalent S') (hT : T.IsEquivalent T') : U.IsEquivalent U' := by
  obtain ⟨K, hK, f, g, hSS⟩ := hS
  obtain ⟨K', hK', f', g', hTT⟩ := hT
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨b', hb'⟩ := S'.exists_top
  obtain ⟨a, ha⟩ := T.exists_bottom
  obtain ⟨a', ha'⟩ := T'.exists_bottom
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨R', hR'⟩ := (hK'.image continuous_fst).bddBelow
  set k₁ := max (max b b') R
  set c := k₁ + 1 - min (min a a') R'
  have hb₁ : b ≤ k₁ ∧ b' ≤ k₁ ∧ R ≤ k₁ :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hc : k₁ + 1 ≤ a + c ∧ k₁ + 1 ≤ a' + c ∧ k₁ + 1 ≤ R' + c := by
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [min_le_left (min a a') R', min_le_right (min a a') R', min_le_left a a',
        min_le_right a a']
  have hS₁ : AgreeOn (aboveHeight k₁) S.toSurface N.toSurface :=
    hb.mono fun q (hq : k₁ < q.1) ↦ hb₁.1.trans_lt hq
  have hS₁' : AgreeOn (aboveHeight k₁) S'.toSurface N.toSurface :=
    hb'.mono fun q (hq : k₁ < q.1) ↦ hb₁.2.1.trans_lt hq
  have hT₁ := (agreeOn_translate_below ha c).mono fun q (hq : q.1 < k₁ + 1) ↦ hq.trans_le hc.1
  have hT₁' := (agreeOn_translate_below ha' c).mono
    fun q (hq : q.1 < k₁ + 1) ↦ hq.trans_le hc.2.1
  obtain ⟨W, hW₁, hW₂⟩ := exists_glue_heights S T (lt_add_one k₁) hS₁ hT₁
  obtain ⟨W', hW₁', hW₂'⟩ := exists_glue_heights S' T' (lt_add_one k₁) hS₁' hT₁'
  have e₁ : U.IsEquivalent W :=
    h.isEquivalent_of_same ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS₁, hT₁, hW₁, hW₂⟩
  have e₂ : W'.IsEquivalent U' :=
    IsVertComp.isEquivalent_of_same ⟨c, k₁, k₁ + 1, lt_add_one k₁, hS₁', hT₁', hW₁', hW₂'⟩ h'
  refine FramedSurface.IsEquivalent.trans e₁ (FramedSurface.IsEquivalent.trans ?_ e₂)
  have hK'' : IsCompact {x : ℝ × ℝ | (x.1 - c, x.2 - 0) ∈ K'} := by
    rw [show {x : ℝ × ℝ | (x.1 - c, x.2 - 0) ∈ K'} = (· + (c, 0)) '' K' by
      rw [image_add_right]
      ext x
      simp [sub_eq_add_neg, Prod.add_def]]
    exact hK'.image (by fun_prop)
  obtain ⟨F, G, hFG⟩ := IsFramedDiffeo.exists_glue hSS (hTT.translate c 0)
    (W₁ := {x | x.1 < k₁ + 1}) (W₂ := {x | k₁ < x.1})
    (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
    (eq_univ_of_forall fun x ↦ (lt_or_ge x.1 (k₁ + 1)).imp id fun hx ↦
      show k₁ < x.1 by linarith)
    (Set.disjoint_left.2 fun x hx hx' ↦
      ((hR ⟨x, hx, rfl⟩).trans hb₁.2.2).not_gt hx')
    (Set.disjoint_left.2 fun x hx (hx' : x.1 < k₁ + 1) ↦ by
      have := hR' ⟨_, hx, rfl⟩
      linarith [hc.2.2])
    hW₁ hW₂ hW₁' hW₂'
  exact ⟨_, hK.union hK'', F, G, hFG⟩

/-- Vertical composition is associative up to equivalence. -/
theorem IsVertComp.assoc {R : FramedTwoBordism P Q} {A : FramedTwoBordism M P}
    {W : FramedTwoBordism M Q} {B : FramedTwoBordism N Q} {W' : FramedTwoBordism M Q}
    (hA : IsVertComp S T A) (hW : IsVertComp A R W) (hB : IsVertComp T R B)
    (hW' : IsVertComp S B W') : W.IsEquivalent W' := by
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨a₂, ha₂⟩ := T.exists_bottom
  obtain ⟨b₂, hb₂⟩ := T.exists_top
  obtain ⟨a₃, ha₃⟩ := R.exists_bottom
  set c := b + 1 - a₂
  set m := max b₂ a₂
  set c' := m + 1 - a₃
  have hS₁ : AgreeOn (aboveHeight b) S.toSurface N.toSurface := hb
  have hT₁ : AgreeOn (belowHeight (b + 1)) (T.toSurface.translate c 0) N.toSurface :=
    (agreeOn_translate_below ha₂ c).mono fun q (hq : q.1 < b + 1) ↦
      show q.1 < a₂ + c by linarith
  obtain ⟨A₀, hA₁, hA₂⟩ := exists_glue_heights S T (lt_add_one b) hS₁ hT₁
  have hT₂ : AgreeOn (aboveHeight m) T.toSurface P.toSurface :=
    hb₂.mono fun q (hq : m < q.1) ↦ (le_max_left _ _).trans_lt hq
  have hR₁ : AgreeOn (belowHeight (m + 1)) (R.toSurface.translate c' 0) P.toSurface :=
    (agreeOn_translate_below ha₃ c').mono fun q (hq : q.1 < m + 1) ↦
      show q.1 < a₃ + c' by linarith
  obtain ⟨B₀, hB₁, hB₂⟩ := exists_glue_heights T R (lt_add_one m) hT₂ hR₁
  have hm : b + 1 ≤ m + c := by linarith [le_max_right b₂ a₂]
  have hA₀P : AgreeOn (aboveHeight (m + c)) A₀.toSurface P.toSurface :=
    (hA₂.mono fun q (hq : m + c < q.1) ↦ show b < q.1 by linarith).trans
      ((agreeOn_translate_above hb₂ c).mono fun q (hq : m + c < q.1) ↦
        show b₂ + c < q.1 by linarith [le_max_left b₂ a₂])
  have hR₂ : AgreeOn (belowHeight (m + c + 1)) (R.toSurface.translate (c' + c) 0) P.toSurface :=
    (agreeOn_translate_below ha₃ (c' + c)).mono fun q (hq : q.1 < m + c + 1) ↦
      show q.1 < a₃ + (c' + c) by linarith
  obtain ⟨W₀, hW₁, hW₂⟩ := exists_glue_heights A₀ R (lt_add_one (m + c)) hA₀P hR₂
  have hB₀ : AgreeOn (belowHeight (b + 1)) (B₀.toSurface.translate c 0) N.toSurface := by
    have hlow : AgreeOn (belowHeight a₂) B₀.toSurface N.toSurface :=
      (hB₁.mono fun q (hq : q.1 < a₂) ↦
        show q.1 < m + 1 by linarith [le_max_right b₂ a₂]).trans ha₂
    exact (agreeOn_translate_below hlow c).mono fun q (hq : q.1 < b + 1) ↦
      show q.1 < a₂ + c by linarith
  have hWB : IsVertComp S B₀ W₀ := by
    refine ⟨c, b, b + 1, lt_add_one b, hS₁, hB₀, ?_, ?_⟩
    · exact (hW₁.mono fun q (hq : q.1 < b + 1) ↦ show q.1 < m + c + 1 by linarith).trans hA₁
    · intro q (hq : b < q.1)
      rcases lt_or_ge q.1 (m + c + 1) with h | h
      · have e₁ := (hB₁.translate c 0).mono (U' := belowHeight (m + c + 1))
          fun r (hr : r.1 < m + c + 1) ↦ show r.1 - c < m + 1 by linarith
        exact ⟨(hW₁ q h).1.trans ((hA₂ q hq).1.trans (e₁ q h).1.symm),
          (hW₁ q h).2.trans ((hA₂ q hq).2.trans (e₁ q h).2.symm)⟩
      · have e₁ := (hB₂.translate c 0).mono (U' := aboveHeight (m + c))
          fun r (hr : m + c < r.1) ↦ show m < r.1 - c by linarith
        rw [translate_translate, add_zero] at e₁
        have hq' : m + c < q.1 := by linarith
        exact ⟨(hW₂ q hq').1.trans (e₁ q hq').1.symm, (hW₂ q hq').2.trans (e₁ q hq').2.symm⟩
  have hA₀ : IsVertComp S T A₀ := ⟨c, b, b + 1, lt_add_one b, hS₁, hT₁, hA₁, hA₂⟩
  have hW₀ : IsVertComp A₀ R W₀ :=
    ⟨c' + c, m + c, m + c + 1, lt_add_one _, hA₀P, hR₂, hW₁, hW₂⟩
  have hB₀' : IsVertComp T R B₀ := ⟨c', m, m + 1, lt_add_one m, hT₂, hR₁, hB₁, hB₂⟩
  exact FramedSurface.IsEquivalent.trans
    (hW.isEquivalent hW₀ (hA.isEquivalent_of_same hA₀) (FramedSurface.IsEquivalent.refl _))
    (hWB.isEquivalent hW' (FramedSurface.IsEquivalent.refl _) (hB₀'.isEquivalent_of_same hB))

end FramedTwoBordism

end CobordismLow
