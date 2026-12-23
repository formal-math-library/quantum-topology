/-
Intertwiners of sectors between defects are the maps of their bimodules.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.IntervalMaps
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Intertwiners from the two halves

The circle is covered by the upper and the lower half. For defects between conformal nets strong
additivity therefore makes a bounded map of sectors that commutes with the two halves commute with
all intervals: the maps of bimodules are the intertwiners.

## Main results

* `ConformalNet.Sector.exists_hom_of_halves`: the intertwiner of an operator commuting with the
  halves.
* `ConformalNet.Sector.exists_hom`: the intertwiner of a map of bimodules.
-/

open VonNeumannAlgebra Set CategoryTheory

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval (standard isUpper_standard isLower_standard_reverse)

variable {A B : Net} {D E : BicolouredNet A B} {H K : Sector D E}

/-- Two normal representations are intertwined on an algebra when they are on the images of two
star preserving maps that generate it. -/
theorem comp_eq_of_generated {M M₁ M₂ : VonNeumannAlgCat.{0}} {f₁ : M₁.Elements → M.Elements}
    {f₂ : M₂.Elements → M.Elements} {X Y : Type} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [CompleteSpace Y] {π : M.Elements →⋆ₐ[ℂ] (X →L[ℂ] X)}
    {π' : M.Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)} (hπ : IsNormalMap fun x => π x)
    (hπ' : IsNormalMap fun x => π' x) (hs₁ : ∀ x, f₁ (star x) = star (f₁ x))
    (hs₂ : ∀ x, f₂ (star x) = star (f₂ x))
    (hgen : M.alg.IsGeneratedBy
      (Set.range (fun x => (f₁ x).1) ∪ Set.range fun y => (f₂ y).1))
    (T : X →L[ℂ] Y) (h₁ : ∀ x, T ∘L π (f₁ x) = π' (f₁ x) ∘L T)
    (h₂ : ∀ y, T ∘L π (f₂ y) = π' (f₂ y) ∘L T) (z : M.Elements) :
    T ∘L π z = π' z ∘L T := by
  refine IsNormalMap.comp_eq_comp_of_generators (hgen.2 (subset_generated _)) π π' hπ hπ' T ?_ z
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · exact ⟨f₁ x, rfl, h₁ x, hs₁ x ▸ h₁ (star x)⟩
  · exact ⟨f₂ y, rfl, h₂ y, hs₂ y ▸ h₂ (star y)⟩

section Halves

variable (T : H.space →L[ℂ] K.space)
  (hu : ∀ x, T ∘L H.upper _ isUpper_standard x = K.upper _ isUpper_standard x ∘L T)
  (hl : ∀ x, T ∘L H.lower _ isLower_standard_reverse x =
    K.lower _ isLower_standard_reverse x ∘L T)

include hu hl

/-- White intervals follow the halves. -/
theorem comp_white_of_halves (hA : A.IsConformal) (J : Interval) (h : J.IsWhite)
    (z : (A.alg J).Elements) : T ∘L H.white J h z = K.white J h z ∘L T := by
  have right : ∀ (P : Interval) (hP : P.IsWhite), -1 ≤ P.lo →
      ∀ x, T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hlo x => by
    rw [← H.upper_white hP isUpper_standard hlo, ← K.upper_white hP isUpper_standard hlo]
    exact hu _
  have left : ∀ (P : Interval) (hP : P.IsWhite), P.hi ≤ -1 →
      ∀ x, T ∘L H.white P hP x = K.white P hP x ∘L T := fun P hP hhi x => by
    have hlo : standard.reverse.lo ≤ -2 - P.hi := by
      show (-1 : ℝ) ≤ _
      linarith
    rw [← H.lower_white hP isLower_standard_reverse hlo,
      ← K.lower_white hP isLower_standard_reverse hlo]
    exact hl _
  by_cases hlo : -1 ≤ J.lo
  · exact right J h hlo z
  by_cases hhi : J.hi ≤ -1
  · exact left J h hhi z
  push Not at hlo hhi
  let P : Interval := ⟨J.lo, -1, hlo⟩
  let Q : Interval := ⟨-1, J.hi, hhi⟩
  have hP : P.IsWhite := ⟨h.1, show (-1 : ℝ) < 0 by norm_num⟩
  have hQ : Q.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num, h.2⟩
  refine comp_eq_of_generated (H.white_normal J h) (K.white_normal J h) (A.map_star _)
    (A.map_star _) (hA.strongAdditivity
      (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
      (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) ?_) T (fun x => ?_)
    (fun x => ?_) z
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc hlo.le hhi.le
  · rw [H.white_incl hP, K.white_incl hP]
    exact left P hP le_rfl x
  · rw [H.white_incl hQ, K.white_incl hQ]
    exact right Q hQ le_rfl x

/-- Black intervals follow the halves. -/
theorem comp_black_of_halves (hB : B.IsConformal) (J : Interval) (h : J.IsBlack)
    (z : (B.alg J).Elements) : T ∘L H.black J h z = K.black J h z ∘L T := by
  have left : ∀ (P : Interval) (hP : P.IsBlack), P.hi ≤ 1 →
      ∀ x, T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hhi x => by
    rw [← H.upper_black hP isUpper_standard hhi, ← K.upper_black hP isUpper_standard hhi]
    exact hu _
  have right : ∀ (P : Interval) (hP : P.IsBlack), 1 ≤ P.lo →
      ∀ x, T ∘L H.black P hP x = K.black P hP x ∘L T := fun P hP hlo x => by
    have hhi : 2 - P.lo ≤ standard.reverse.hi := by
      show _ ≤ (1 : ℝ)
      linarith
    rw [← H.lower_black hP isLower_standard_reverse hhi,
      ← K.lower_black hP isLower_standard_reverse hhi]
    exact hl _
  by_cases hhi : J.hi ≤ 1
  · exact left J h hhi z
  by_cases hlo : 1 ≤ J.lo
  · exact right J h hlo z
  push Not at hlo hhi
  let P : Interval := ⟨J.lo, 1, hlo⟩
  let Q : Interval := ⟨1, J.hi, hhi⟩
  have hP : P.IsBlack := ⟨h.1, show (1 : ℝ) < 2 by norm_num⟩
  have hQ : Q.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, h.2⟩
  refine comp_eq_of_generated (H.black_normal J h) (K.black_normal J h) (B.map_star _)
    (B.map_star _) (hB.strongAdditivity
      (Interval.Emb.incl (I := P) (J := J) (le_refl J.lo) hhi.le)
      (Interval.Emb.incl (I := Q) (J := J) hlo.le (le_refl J.hi)) ?_) T (fun x => ?_)
    (fun x => ?_) z
  · rw [Interval.Emb.range_incl, Interval.Emb.range_incl]
    exact Icc_union_Icc_eq_Icc hlo.le hhi.le
  · rw [H.black_incl hP, K.black_incl hP]
    exact left P hP le_rfl x
  · rw [H.black_incl hQ, K.black_incl hQ]
    exact right Q hQ le_rfl x

/-- Intervals around the upper defect point follow the halves. -/
theorem comp_upper_of_halves (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (I : BiInterval) (h : I.IsUpper) (z : (D.alg I).Elements) :
    T ∘L H.upper I h z = K.upper I h z ∘L T := by
  -- inside the upper half
  have inner : ∀ (P : BiInterval) (hP : P.IsUpper), -1 ≤ P.lo → P.hi ≤ 1 →
      ∀ x, T ∘L H.upper P hP x = K.upper P hP x ∘L T := fun P hP h₁ h₂ x => by
    rw [← H.upper_incl hP isUpper_standard h₁ h₂, ← K.upper_incl hP isUpper_standard h₁ h₂]
    exact hu _
  -- continued by a white interval
  have white : ∀ (P : BiInterval) (hP : P.IsUpper), P.hi ≤ 1 →
      ∀ x, T ∘L H.upper P hP x = K.upper P hP x ∘L T := fun P hP h₂ x => by
    by_cases h₁ : -1 ≤ P.lo
    · exact inner P hP h₁ h₂ x
    push Not at h₁
    let M : BiInterval := ⟨⟨-1, P.hi, (show (-1 : ℝ) < 0 by norm_num).trans P.hi_pos⟩,
      show (-1 : ℝ) < 0 by norm_num, P.hi_pos, P.positive⟩
    let L : Interval := ⟨P.lo, -1, h₁⟩
    have hM : M.IsUpper := ⟨hP.1, show (-2 : ℝ) < -1 by norm_num, hP.2.2⟩
    have hL : L.IsWhite := ⟨hP.2.1, show (-1 : ℝ) < 0 by norm_num⟩
    refine comp_eq_of_generated (H.upper_normal P hP) (K.upper_normal P hP)
      (D.map_oriented _).map_star (D.white_oriented _).map_star (hD.additivity_white
        (BiInterval.Emb.incl (I := M) (J := P) h₁.le (le_refl P.hi))
        (BiInterval.WhiteEmb.incl (J := L) (I := P) (le_refl P.lo) hL.2) ?_) T (fun w => ?_)
      (fun w => ?_) x
    · refine Eq.trans (congrArg₂ (· ∪ ·)
        (Interval.Emb.range_incl (I := M.toInterval) (J := P.toInterval) h₁.le (le_refl P.hi))
        (Interval.Emb.range_incl (I := L) (J := P.toInterval) (le_refl P.lo)
          (hL.2.le.trans P.hi_pos.le))) ((union_comm _ _).trans ?_)
      exact Icc_union_Icc_eq_Icc h₁.le M.lt.le
    · rw [H.upper_incl hM, K.upper_incl hM]
      exact inner M hM le_rfl h₂ w
    · rw [H.upper_white hL, K.upper_white hL]
      exact comp_white_of_halves T hu hl hA L hL w
  by_cases h₂ : I.hi ≤ 1
  · exact white I h h₂ z
  push Not at h₂
  let M : BiInterval := ⟨⟨I.lo, 1, I.lo_neg.trans one_pos⟩, I.lo_neg, one_pos, I.positive⟩
  let L : Interval := ⟨1, I.hi, h₂⟩
  have hM : M.IsUpper := ⟨h.1, h.2.1, show (1 : ℝ) < 2 by norm_num⟩
  have hL : L.IsBlack := ⟨show (0 : ℝ) < 1 by norm_num, h.2.2⟩
  refine comp_eq_of_generated (H.upper_normal I h) (K.upper_normal I h)
    (D.map_oriented _).map_star (D.black_oriented _).map_star (hD.additivity_black
      (BiInterval.Emb.incl (I := M) (J := I) (le_refl I.lo) h₂.le)
      (BiInterval.BlackEmb.incl (J := L) (I := I) hL.1 (le_refl I.hi)) ?_) T (fun w => ?_)
    (fun w => ?_) z
  · refine Eq.trans (congrArg₂ (· ∪ ·)
      (Interval.Emb.range_incl (I := M.toInterval) (J := I.toInterval) (le_refl I.lo) h₂.le)
      (Interval.Emb.range_incl (I := L) (J := I.toInterval) (I.lo_neg.le.trans hL.1.le)
        (le_refl I.hi))) ?_
    exact Icc_union_Icc_eq_Icc M.lt.le h₂.le
  · rw [H.upper_incl hM, K.upper_incl hM]
    exact white M hM le_rfl w
  · rw [H.upper_black hL, K.upper_black hL]
    exact comp_black_of_halves T hu hl hB L hL w

/-- Intervals around the lower defect point follow the halves. -/
theorem comp_lower_of_halves (hA : A.IsConformal) (hB : B.IsConformal) (hE : E.IsDefect)
    (I : BiInterval) (h : I.IsLower) (z : (E.alg I).Elements) :
    T ∘L H.lower I h z = K.lower I h z ∘L T := by
  -- inside the lower half
  have inner : ∀ (P : BiInterval) (hP : P.IsLower), -1 ≤ P.lo → P.hi ≤ 1 →
      ∀ x, T ∘L H.lower P hP x = K.lower P hP x ∘L T := fun P hP h₁ h₂ x => by
    rw [← H.lower_incl hP isLower_standard_reverse h₁ h₂,
      ← K.lower_incl hP isLower_standard_reverse h₁ h₂]
    exact hl _
  -- continued by a white interval, which is reflected about `-1`
  have white : ∀ (P : BiInterval) (hP : P.IsLower), P.hi ≤ 1 →
      ∀ x, T ∘L H.lower P hP x = K.lower P hP x ∘L T := fun P hP h₂ x => by
    by_cases h₁ : -1 ≤ P.lo
    · exact inner P hP h₁ h₂ x
    push Not at h₁
    let M : BiInterval := ⟨⟨-1, P.hi, (show (-1 : ℝ) < 0 by norm_num).trans P.hi_pos⟩,
      show (-1 : ℝ) < 0 by norm_num, P.hi_pos, P.positive⟩
    let L : Interval := ⟨-1, -2 - P.lo, by linarith⟩
    have hM : M.IsLower := ⟨hP.1, show (-2 : ℝ) < -1 by norm_num, hP.2.2⟩
    have hL : L.IsWhite := ⟨show (-2 : ℝ) < -1 by norm_num,
      show -2 - P.lo < 0 by linarith [hP.2.1]⟩
    have hb : P.lo ≤ -2 - L.hi := le_of_eq (show P.lo = -2 - (-2 - P.lo) by ring)
    refine comp_eq_of_generated (H.lower_normal P hP) (K.lower_normal P hP)
      (E.map_oriented _).map_star (E.white_oriented _).map_star (hE.additivity_white
        (BiInterval.Emb.incl (I := M) (J := P) h₁.le (le_refl P.hi))
        (BiInterval.WhiteEmb.below (J := L) (I := P) hL.1 hb) ?_) T (fun w => ?_)
      (fun w => ?_) x
    · have hr : (BiInterval.WhiteEmb.below (J := L) (I := P) hL.1 hb).toEmb.range =
          Icc P.lo (-1) := by
        ext t
        constructor
        · rintro ⟨u, rfl⟩
          have h₁' : (-1 : ℝ) ≤ u := u.2.1
          have h₂' : (u : ℝ) ≤ -2 - P.lo := u.2.2
          exact ⟨show P.lo ≤ -2 - (u : ℝ) by linarith, show -2 - (u : ℝ) ≤ -1 by linarith⟩
        · rintro ⟨ht₁, ht₂⟩
          exact ⟨⟨-2 - t, show (-1 : ℝ) ≤ -2 - t by linarith,
            show -2 - t ≤ -2 - P.lo by linarith⟩, show -2 - (-2 - t) = t by ring⟩
      rw [hr]
      refine Eq.trans (congrArg (· ∪ _) (Interval.Emb.range_incl (I := M.toInterval)
        (J := P.toInterval) h₁.le (le_refl P.hi))) ((union_comm _ _).trans ?_)
      exact Icc_union_Icc_eq_Icc h₁.le M.lt.le
    · rw [H.lower_incl hM, K.lower_incl hM]
      exact inner M hM le_rfl h₂ w
    · rw [H.lower_white hL, K.lower_white hL]
      exact comp_white_of_halves T hu hl hA L hL w
  by_cases h₂ : I.hi ≤ 1
  · exact white I h h₂ z
  push Not at h₂
  let M : BiInterval := ⟨⟨I.lo, 1, I.lo_neg.trans one_pos⟩, I.lo_neg, one_pos, I.positive⟩
  let L : Interval := ⟨2 - I.hi, 1, by linarith⟩
  have hM : M.IsLower := ⟨h.1, h.2.1, show (1 : ℝ) < 2 by norm_num⟩
  have hL : L.IsBlack := ⟨show 0 < 2 - I.hi by linarith [h.2.2], show (1 : ℝ) < 2 by norm_num⟩
  have hb : 2 - L.lo ≤ I.hi := le_of_eq (show 2 - (2 - I.hi) = I.hi by ring)
  refine comp_eq_of_generated (H.lower_normal I h) (K.lower_normal I h)
    (E.map_oriented _).map_star (E.black_oriented _).map_star (hE.additivity_black
      (BiInterval.Emb.incl (I := M) (J := I) (le_refl I.lo) h₂.le)
      (BiInterval.BlackEmb.below (J := L) (I := I) hL.2 hb) ?_) T (fun w => ?_)
    (fun w => ?_) z
  · have hr : (BiInterval.BlackEmb.below (J := L) (I := I) hL.2 hb).toEmb.range =
        Icc 1 I.hi := by
      ext t
      constructor
      · rintro ⟨u, rfl⟩
        have h₁' : 2 - I.hi ≤ (u : ℝ) := u.2.1
        have h₂' : (u : ℝ) ≤ 1 := u.2.2
        exact ⟨show (1 : ℝ) ≤ 2 - (u : ℝ) by linarith, show 2 - (u : ℝ) ≤ I.hi by linarith⟩
      · rintro ⟨ht₁, ht₂⟩
        exact ⟨⟨2 - t, show 2 - I.hi ≤ 2 - t by linarith, show 2 - t ≤ (1 : ℝ) by linarith⟩,
          show 2 - (2 - t) = t by ring⟩
    rw [hr]
    refine Eq.trans (congrArg (· ∪ _) (Interval.Emb.range_incl (I := M.toInterval)
      (J := I.toInterval) (le_refl I.lo) h₂.le)) ?_
    exact Icc_union_Icc_eq_Icc M.lt.le h₂.le
  · rw [H.lower_incl hM, K.lower_incl hM]
    exact white M hM le_rfl w
  · rw [H.lower_black hL, K.lower_black hL]
    exact comp_black_of_halves T hu hl hB L hL w

end Halves

/-- **An operator that commutes with the two halves is an intertwiner.** -/
theorem exists_hom_of_halves (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (hE : E.IsDefect) (T : H.space →L[ℂ] K.space)
    (hu : ∀ x, T ∘L H.upper _ isUpper_standard x = K.upper _ isUpper_standard x ∘L T)
    (hl : ∀ x, T ∘L H.lower _ isLower_standard_reverse x =
      K.lower _ isLower_standard_reverse x ∘L T) : ∃ g : Hom H K, g.toCLM = T :=
  ⟨⟨T, comp_white_of_halves T hu hl hA, comp_black_of_halves T hu hl hB,
    comp_upper_of_halves T hu hl hA hB hD, comp_lower_of_halves T hu hl hA hB hE⟩, rfl⟩

/-- **Maps of bimodules are intertwiners.** -/
theorem exists_hom (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (f : H.toBimodule ⟶ K.toBimodule) : ∃ g : Hom H K, g.toCLM = f.toCLM := by
  refine exists_hom_of_halves hA hB hD hE f.toCLM (fun x => f.comp_left x) fun x => ?_
  let back : BiInterval.Emb standard.reverse standard :=
    ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
  have hx : E.map standard.flip (E.map back x) = x :=
    (E.map_comp _ _ x).symm.trans (E.map_id _ x)
  rw [← hx]
  exact f.comp_right (E.map back x)

end ConformalNet.Sector
