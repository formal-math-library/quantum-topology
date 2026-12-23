import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Shear
import Canon.Lemmas.CobordismLow.SumEquivalent
import Canon.Lemmas.CobordismLow.VerticalComp
import Canon.Lemmas.CobordismLow.WhiskerRightExists

/-!
# Disjoint union and composition of framed bordisms

Disjoint union takes identities to identities, commutes with composition of 1-bordisms when the
first factors have equal lengths, respects vertical composition, and respects the two whiskerings
when the lengths of the summands agree.

## Main statements

* `CobordismLow.FramedBordism.disjUnion_comp`: disjoint union commutes with composition.
* `CobordismLow.FramedTwoBordism.exists_isVertComp_disjUnion`: disjoint union respects vertical
  composition.
* `CobordismLow.FramedTwoBordism.IsWhiskerLeft.disjUnion`,
  `CobordismLow.FramedTwoBordism.exists_isWhiskerRight_disjUnion`: disjoint union respects the
  whiskerings.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {X X' Y Y' Z Z' : FramedPoints}

namespace FramedBordism

/-- The disjoint union of two identity bordisms is the identity of the union. -/
theorem id_disjUnion_id (X Y : FramedPoints) :
    (FramedBordism.id X).disjUnion (FramedBordism.id Y) = FramedBordism.id (X.disjUnion Y) :=
  FramedBordism.ext (max_self (0 : ℝ)) (FramedPoints.sheet_disjUnion X Y).symm

/-- A disjoint union of two bordisms of equal lengths has the same length. -/
theorem length_disjUnion_of_eq (M : FramedBordism X Y) (N : FramedBordism X' Y')
    (h : M.length = N.length) : (M.disjUnion N).length = M.length :=
  show max M.length N.length = M.length by rw [← h, max_self]

/-- Composition distributes over disjoint union where the first two summands have equal
lengths. -/
theorem disjUnion_comp (M : FramedBordism X Y) (N : FramedBordism X' Y') (M' : FramedBordism Y Z)
    (N' : FramedBordism Y' Z') (h : M.length = N.length) :
    (M.disjUnion N).comp (M'.disjUnion N') = (M.comp M').disjUnion (N.comp N') := by
  refine FramedBordism.ext ?_ (eq_of_agreeOn_univ fun q _ ↦ ?_)
  · change max M.length N.length + max M'.length N'.length =
      max (M.length + M'.length) (N.length + N'.length)
    rw [← h, max_self, max_add_add_left]
  rcases le_or_gt q.2.1 M.length with hq | hq
  · refine (((M.disjUnion N).agreeOn_comp_of_le (M'.disjUnion N')).mono
      (U' := {r | r.2.1 ≤ M.length}) ?_).trans ?_ q hq
    · intro r hr
      change r.2.1 ≤ (M.disjUnion N).length
      rw [M.length_disjUnion_of_eq N h]
      exact hr
    · have hN := N.agreeOn_comp_of_le N'
      rw [← h] at hN
      exact ((M.agreeOn_comp_of_le M').disjUnion hN).symm
  · refine (((M.disjUnion N).agreeOn_comp_of_gt (M'.disjUnion N')).mono
      (U' := afterTime M.length) ?_).trans ?_ q hq
    · intro r hr
      change (M.disjUnion N).length < r.2.1
      rw [M.length_disjUnion_of_eq N h]
      exact hr
    · have hN := N.agreeOn_comp_of_gt N'
      rw [← h] at hN
      have e := ((M.agreeOn_comp_of_gt M').disjUnion hN).symm
      rw [← translate_disjUnion] at e
      rw [M.length_disjUnion_of_eq N h]
      exact e

end FramedBordism

namespace FramedTwoBordism

/-- Vertical composites at a common shift exist for two pairs, and their disjoint union is a
vertical composite of the disjoint unions. -/
theorem exists_isVertComp_disjUnion {M N P : FramedBordism X Y} {M' N' P' : FramedBordism X' Y'}
    (S : FramedTwoBordism M N) (T : FramedTwoBordism N P) (S' : FramedTwoBordism M' N')
    (T' : FramedTwoBordism N' P') :
    ∃ U U', IsVertComp S T U ∧ IsVertComp S' T' U' ∧
      IsVertComp (S.disjUnion S') (T.disjUnion T') (U.disjUnion U') := by
  obtain ⟨b, hb⟩ := S.exists_top
  obtain ⟨b', hb'⟩ := S'.exists_top
  obtain ⟨a, ha⟩ := T.exists_bottom
  obtain ⟨a', ha'⟩ := T'.exists_bottom
  set k := max b b'
  set c := k + 1 - min a a'
  have hS : AgreeOn (aboveHeight k) S.toSurface N.toSurface :=
    hb.mono fun q (hq : k < q.1) ↦ (le_max_left b b').trans_lt hq
  have hS' : AgreeOn (aboveHeight k) S'.toSurface N'.toSurface :=
    hb'.mono fun q (hq : k < q.1) ↦ (le_max_right b b').trans_lt hq
  have hT : AgreeOn (belowHeight (k + 1)) (T.toSurface.translate c 0) N.toSurface :=
    (agreeOn_translate_below ha c).mono fun q (hq : q.1 < k + 1) ↦
      show q.1 < a + c by linarith [min_le_left a a']
  have hT' : AgreeOn (belowHeight (k + 1)) (T'.toSurface.translate c 0) N'.toSurface :=
    (agreeOn_translate_below ha' c).mono fun q (hq : q.1 < k + 1) ↦
      show q.1 < a' + c by linarith [min_le_right a a']
  obtain ⟨U, h₁, h₂⟩ := exists_glue_heights S T (lt_add_one k) hS hT
  obtain ⟨U', h₁', h₂'⟩ := exists_glue_heights S' T' (lt_add_one k) hS' hT'
  refine ⟨U, U', ⟨c, k, k + 1, lt_add_one k, hS, hT, h₁, h₂⟩,
    ⟨c, k, k + 1, lt_add_one k, hS', hT', h₁', h₂'⟩,
    ⟨c, k, k + 1, lt_add_one k, hS.disjUnion hS', ?_, h₁.disjUnion h₁', ?_⟩⟩
  · change AgreeOn _ ((T.toSurface.disjUnion T'.toSurface).translate c 0) _
    rw [translate_disjUnion]
    exact hT.disjUnion hT'
  · change AgreeOn _ _ ((T.toSurface.disjUnion T'.toSurface).translate c 0)
    rw [translate_disjUnion]
    exact h₂.disjUnion h₂'

/-- Whiskering on the left commutes with disjoint union where the two bordisms to whisker by
have equal lengths. -/
theorem IsWhiskerLeft.disjUnion {M : FramedBordism X Y} {A B : FramedBordism Y Z}
    {M' : FramedBordism X' Y'} {A' B' : FramedBordism Y' Z'} {S : FramedTwoBordism A B}
    {S' : FramedTwoBordism A' B'} {U : FramedTwoBordism (M.comp A) (M.comp B)}
    {U' : FramedTwoBordism (M'.comp A') (M'.comp B')} (hU : IsWhiskerLeft M S U)
    (hU' : IsWhiskerLeft M' S' U') (h : M.length = M'.length)
    {W : FramedTwoBordism ((M.disjUnion M').comp (A.disjUnion A'))
      ((M.disjUnion M').comp (B.disjUnion B'))}
    (hW : W.toSurface = U.toSurface.disjUnion U'.toSurface) :
    IsWhiskerLeft (M.disjUnion M') (S.disjUnion S') W := by
  obtain ⟨η, hη, h₁, h₂⟩ := hU
  obtain ⟨η', hη', h₁', h₂'⟩ := hU'
  rw [← h] at h₁' h₂'
  refine ⟨min η η', lt_min hη hη', ?_, ?_⟩ <;> rw [hW, M.length_disjUnion_of_eq M' h]
  · refine AgreeOn.disjUnion (U := beforeTime (M.length + min η η')) (h₁.mono ?_) (h₁'.mono ?_) <;>
      intro q (hq : q.2.1 < M.length + min η η')
    · change q.2.1 < M.length + η
      linarith [min_le_left η η']
    · change q.2.1 < M.length + η'
      linarith [min_le_right η η']
  · change AgreeOn _ _ ((S.toSurface.disjUnion S'.toSurface).translate 0 M.length)
    rw [translate_disjUnion]
    refine AgreeOn.disjUnion (U := afterTime (M.length - min η η')) (h₂.mono ?_) (h₂'.mono ?_) <;>
      intro q (hq : M.length - min η η' < q.2.1)
    · change M.length - η < q.2.1
      linarith [min_le_left η η']
    · change M.length - η' < q.2.1
      linarith [min_le_right η η']

end FramedTwoBordism

namespace FramedSurface

/-- Undoing a slide in time commutes with removing tags. -/
theorem unshear_surfaceUntag (c : ℝ → ℝ) (q : SurfaceSpace) :
    surfaceUntag (unshear c q) = unshear c (surfaceUntag q) :=
  rfl

/-- The linear part of the tags commutes with adding multiples of the time vector that depend on
the height component. -/
theorem surfaceShift_add_time (w : SurfaceSpace) (x y : ℝ) :
    surfaceShift w + (0, (x * (surfaceShift w).1 * y, 0)) =
      surfaceShift (w + (0, (x * w.1 * y, 0))) := by
  simp [surfaceShift_apply]

/-- Slid frames commute with disjoint union. -/
theorem shearFrame_disjUnion {A B U U' : FramedSurface} {c μ : ℝ → ℝ} {q : SurfaceSpace}
    (hA : U.frame (surfaceUntag q) = A.shearFrame c μ (surfaceUntag q))
    (hB : U'.frame (surfaceUntag q) = B.shearFrame c μ (surfaceUntag q)) :
    (U.disjUnion U').frame q = (A.disjUnion B).shearFrame c μ q := by
  have h : ∀ b : ℝ, surfaceTag b (surfaceUntag (unshear c q)) = unshear c q ↔
      surfaceTag b (surfaceUntag q) = q := fun b ↦ by
    simp [surfaceTag, surfaceUntag, unshear, Prod.ext_iff]
  funext i
  change disjUnionFrame U U' q i = _ + _
  rw [show (A.disjUnion B).frame = disjUnionFrame A B from rfl]
  simp only [disjUnionFrame, Pi.add_apply, extend_surfaceTag]
  rw [hA, hB]
  have hne : surfaceTag 0 (surfaceUntag q) = q → surfaceTag 1 (surfaceUntag q) ≠ q := fun e₀ e₁ ↦
    surfaceTag_one_ne_zero _ _ (e₁.trans e₀.symm)
  by_cases e₀ : surfaceTag 0 (surfaceUntag q) = q
  · simp only [if_pos e₀, if_neg (hne e₀), if_pos ((h 0).2 e₀), if_neg (mt (h 1).1 (hne e₀)),
      Pi.zero_apply, add_zero]
    exact (surfaceShift_add_time _ _ _).symm
  by_cases e₁ : surfaceTag 1 (surfaceUntag q) = q
  · simp only [if_pos e₁, if_neg e₀, if_pos ((h 1).2 e₁), if_neg (mt (h 0).1 e₀),
      Pi.zero_apply, zero_add]
    exact (surfaceShift_add_time _ _ _).symm
  · simp [if_neg e₀, if_neg e₁, if_neg (mt (h 0).1 e₀), if_neg (mt (h 1).1 e₁), Prod.ext_iff]

end FramedSurface

namespace FramedTwoBordism

/-- Two 2-bordisms with equal lengths of sources and of targets are the sheets of their right ends
beyond one profile, with any small enough margin. -/
theorem exists_common_profile {M M₁ : FramedBordism X Y} {M' M₁' : FramedBordism X' Y'}
    (S : FramedTwoBordism M M₁) (S' : FramedTwoBordism M' M₁') (h : M.length = M'.length)
    (h₁ : M₁.length = M₁'.length) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ c η, 0 < η ∧ η ≤ η₀ ∧ IsProfile M.length M₁.length c ∧
      AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet ∧
      AgreeOn (rightOfCurve fun s ↦ c s - η) S'.toSurface Y'.sheet := by
  obtain ⟨η, B, D, hη, hB, hL, hL₁, hp⟩ := S.exists_adapted_bound
  obtain ⟨η', B', D', hη', -, -, -, hp'⟩ := S'.exists_adapted_bound
  obtain ⟨k, hk, hkm, hkL, hkR⟩ := exists_plateau_profile (B := max B B') (D := max D D')
    M.length_nonneg M₁.length_nonneg (hB.trans (le_max_left _ _))
    (hL.trans (le_max_left _ _)) (hL₁.trans (le_max_left _ _))
  refine ⟨k, min η₀ (min η η'), lt_min hη₀ (lt_min hη hη'), min_le_left _ _, hk, ?_, ?_⟩
  · exact (hp _ (le_max_left _ _) k (fun s hs ↦ (le_max_left _ _).trans (hkm s hs).ge) hkL hkR).mono
      fun q (hq : k q.1 - min η₀ (min η η') < q.2.1) ↦ show k q.1 - η < q.2.1 by
        linarith [min_le_right η₀ (min η η'), min_le_left η η']
  · exact (hp' _ (le_max_right _ _) k (fun s hs ↦ (le_max_right _ _).trans (hkm s hs).ge)
      (h ▸ hkL) (h₁ ▸ hkR)).mono
        fun q (hq : k q.1 - min η₀ (min η η') < q.2.1) ↦ show k q.1 - η' < q.2.1 by
          linarith [min_le_right η₀ (min η η'), min_le_right η η']

/-- Whiskering on the right commutes with disjoint union: two whiskerings along one profile, one
cut-off and one margin combine to one of the disjoint unions. -/
theorem isWhiskerRight_disjUnion {M M₁ : FramedBordism X Y} {N : FramedBordism Y Z}
    {M' M₁' : FramedBordism X' Y'} {N' : FramedBordism Y' Z'} {S : FramedTwoBordism M M₁}
    {S' : FramedTwoBordism M' M₁'} {c μ : ℝ → ℝ} {η : ℝ} (hη : 0 < η)
    (hc : IsProfile M.length M₁.length c) (h : M.length = M'.length)
    (h₁ : M₁.length = M₁'.length) (hμ : ContDiff ℝ ∞ μ) (hμ₀ : ∀ r < η, μ r = 0)
    (hS : AgreeOn (rightOfCurve fun s ↦ c s - η) S.toSurface Y.sheet)
    (hS' : AgreeOn (rightOfCurve fun s ↦ c s - η) S'.toSurface Y'.sheet)
    {U : FramedTwoBordism (M.comp N) (M₁.comp N)}
    (hUl : AgreeOn (leftOfCurve fun s ↦ c s + η) U.toSurface S.toSurface)
    (hUr : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U.toSurface.carrier ↔ unshear c q ∈ N.toSurface.carrier) ∧
        U.toSurface.frame q = N.toSurface.shearFrame c μ q)
    {U' : FramedTwoBordism (M'.comp N') (M₁'.comp N')}
    (hUl' : AgreeOn (leftOfCurve fun s ↦ c s + η) U'.toSurface S'.toSurface)
    (hUr' : ∀ q ∈ rightOfCurve (fun s ↦ c s - η),
      (q ∈ U'.toSurface.carrier ↔ unshear c q ∈ N'.toSurface.carrier) ∧
        U'.toSurface.frame q = N'.toSurface.shearFrame c μ q)
    {W : FramedTwoBordism ((M.disjUnion M').comp (N.disjUnion N'))
      ((M₁.disjUnion M₁').comp (N.disjUnion N'))}
    (hW : W.toSurface = U.toSurface.disjUnion U'.toSurface) :
    IsWhiskerRight (S.disjUnion S') (N.disjUnion N') W := by
  refine ⟨c, μ, η, hη, ?_, hμ, hμ₀, ?_, ?_, fun q hq ↦ ?_⟩
  · rwa [M.length_disjUnion_of_eq M' h, M₁.length_disjUnion_of_eq M₁' h₁]
  · rw [FramedPoints.sheet_disjUnion]
    exact hS.disjUnion hS'
  · rw [hW]
    exact hUl.disjUnion hUl'
  · obtain ⟨m, f⟩ := hUr (surfaceUntag q) hq
    obtain ⟨m', f'⟩ := hUr' (surfaceUntag q) hq
    rw [hW]
    refine ⟨?_, shearFrame_disjUnion f f'⟩
    change q ∈ (U.toSurface.disjUnion U'.toSurface).carrier ↔
      unshear c q ∈ (N.toSurface.disjUnion N'.toSurface).carrier
    simp only [mem_disjUnion_iff, unshear_surfaceUntag, m, m']
    simp [surfaceTag, surfaceUntag, unshear, Prod.ext_iff]

/-- Whiskerings on the right along one profile exist for two 2-bordisms with equal lengths of
sources and of targets, and their disjoint union is a whiskering of the disjoint unions. -/
theorem exists_isWhiskerRight_disjUnion {M M₁ : FramedBordism X Y} {M' M₁' : FramedBordism X' Y'}
    (S : FramedTwoBordism M M₁) (S' : FramedTwoBordism M' M₁') (N : FramedBordism Y Z)
    (N' : FramedBordism Y' Z') (h : M.length = M'.length) (h₁ : M₁.length = M₁'.length) :
    ∃ (U : FramedTwoBordism (M.comp N) (M₁.comp N))
      (U' : FramedTwoBordism (M'.comp N') (M₁'.comp N'))
      (W : FramedTwoBordism ((M.disjUnion M').comp (N.disjUnion N'))
        ((M₁.disjUnion M₁').comp (N.disjUnion N'))),
      IsWhiskerRight S N U ∧ IsWhiskerRight S' N' U' ∧
        IsWhiskerRight (S.disjUnion S') (N.disjUnion N') W ∧
          W.toSurface = U.toSurface.disjUnion U'.toSurface := by
  obtain ⟨δ₁, hδ₁, hl, hr⟩ := N.exists_collar
  obtain ⟨δ₂, hδ₂, hl', hr'⟩ := N'.exists_collar
  set δ := min δ₁ δ₂ with hδ_def
  set L := max N.length N'.length with hL_def
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  -- one cut-off for both bordisms to whisker by
  obtain ⟨μ, hμ, hμ₁, hμl, hμr, -⟩ := exists_bump (a' := δ / 3) (a := δ / 2)
    (b := L - δ / 2) (b' := L - δ / 3) (by linarith) (by linarith)
  have htan : ∀ {A B : FramedPoints} (P : FramedBordism A B) (d : ℝ),
      AgreeOn (beforeTime d) P.toSurface A.sheet →
      AgreeOn (afterTime (P.length - d)) P.toSurface B.sheet → δ ≤ d → P.length ≤ L →
      ∀ p ∈ P.toSurface.carrier, μ p.2.1 ≠ 1 →
        timeVec ∈ Submodule.span ℝ (tangentConeAt ℝ P.toSurface.carrier p) := by
    intro A B P d hA hB hd hP p hp hne
    rcases lt_or_ge p.2.1 d with ht | ht
    · exact timeVec_mem_span_of_agreeOn_sheet (isOpen_beforeTime d) hA hp ht
    rcases lt_or_ge (P.length - d) p.2.1 with ht' | ht'
    · exact timeVec_mem_span_of_agreeOn_sheet (isOpen_afterTime _) hB hp ht'
    exact absurd (hμ₁ _ ⟨by linarith, by linarith⟩) hne
  obtain ⟨c, η, hη, hηδ, hc, hS, hS'⟩ :=
    exists_common_profile S S' h h₁ (show 0 < δ / 3 by positivity)
  have hμ₀ : ∀ r < η, μ r = 0 := fun r hr ↦ hμl r (hr.le.trans hηδ)
  have hμR : ∃ R, ∀ r, R < r → μ r = 0 := ⟨_, fun r hr ↦ hμr r hr.le⟩
  have hN : AgreeOn (beforeTime η) N.toSurface Y.sheet := hl.mono fun q (hq : q.2.1 < η) ↦
    show q.2.1 < δ₁ by linarith [min_le_left δ₁ δ₂]
  have hN' : AgreeOn (beforeTime η) N'.toSurface Y'.sheet := hl'.mono fun q (hq : q.2.1 < η) ↦
    show q.2.1 < δ₂ by linarith [min_le_right δ₁ δ₂]
  have hc' : IsProfile M'.length M₁'.length c := h ▸ h₁ ▸ hc
  obtain ⟨U, hUl, hUr⟩ := exists_isWhiskerRight_of_profile S N hη hc hμ hμ₀ hμR
    (htan N δ₁ hl hr (min_le_left _ _) (le_max_left _ _)) hS hN
  obtain ⟨U', hUl', hUr'⟩ := exists_isWhiskerRight_of_profile S' N' hη hc' hμ hμ₀ hμR
    (htan N' δ₂ hl' hr' (min_le_right _ _) (le_max_right _ _)) hS' hN'
  obtain ⟨W, hW⟩ := exists_copy (U.disjUnion U') (M.disjUnion_comp M' N N' h).symm
    (M₁.disjUnion_comp M₁' N N' h₁).symm
  exact ⟨U, U', W, ⟨c, μ, η, hη, hc, hμ, hμ₀, hS, hUl, hUr⟩,
    ⟨c, μ, η, hη, hc', hμ, hμ₀, hS', hUl', hUr'⟩,
    isWhiskerRight_disjUnion hη hc h h₁ hμ hμ₀ hS hS' hUl hUr hUl' hUr' hW, hW⟩

end FramedTwoBordism

end CobordismLow
