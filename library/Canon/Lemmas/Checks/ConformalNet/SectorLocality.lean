/-
A sector between defects is a pair of commuting actions.
-/
import Canon.ConformalNet.Sector

/-!
# The laws of a sector that follow from the others

The algebras of white and of black intervals act through those of the intervals around the two
defect points.  So an intertwiner need only commute with the latter, and a sector between two
defects is given by an action of each defect, when the two agree on intervals of one colour and
commute on bicoloured intervals with disjoint interiors: all other laws of locality are those of the
defects.

## Main statements

* `Checks.SectorLocality.exists_hom_iff`: intertwiners.
* `Checks.SectorLocality.exists_sector`: sectors between defects.
-/

open ConformalNet VonNeumannAlgebra

noncomputable section

namespace Checks.SectorLocality

variable {A B : Net} {D E : BicolouredNet A B}

/-- The bicoloured interval around the upper defect point with a given white end. -/
def fromWhite (J : Interval) (hJ : J.IsWhite) : BiInterval :=
  ⟨⟨J.lo, 1, (J.lt.trans hJ.2).trans one_pos⟩, J.lt.trans hJ.2, one_pos, true⟩

/-- The bicoloured interval around the upper defect point with a given black end. -/
def fromBlack (J : Interval) (hJ : J.IsBlack) : BiInterval :=
  ⟨⟨-1, J.hi, by linarith [J.lt, hJ.1]⟩, by norm_num, hJ.1.trans J.lt, true⟩

theorem isUpper_fromWhite (J : Interval) (hJ : J.IsWhite) : (fromWhite J hJ).IsUpper :=
  ⟨rfl, hJ.1, one_lt_two⟩

theorem isUpper_fromBlack (J : Interval) (hJ : J.IsBlack) : (fromBlack J hJ).IsUpper :=
  ⟨rfl, by norm_num [fromBlack], hJ.2⟩

/-- A bounded linear map is an intertwiner as soon as it commutes with the intervals around the two
defect points. -/
theorem exists_hom_iff {H K : Sector D E} (T : H.space →L[ℂ] K.space) :
    (∃ f : Sector.Hom H K, f.toCLM = T) ↔
      (∀ I h x, T ∘L H.upper I h x = K.upper I h x ∘L T) ∧
        ∀ I h x, T ∘L H.lower I h x = K.lower I h x ∘L T := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ => ⟨⟨T, fun J h x => ?_, fun J h x => ?_, h₁, h₂⟩, rfl⟩⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f.comm_upper, f.comm_lower⟩
  · rw [← H.upper_white h (isUpper_fromWhite J h) le_rfl,
      ← K.upper_white h (isUpper_fromWhite J h) le_rfl]
    exact h₁ _ _ _
  · rw [← H.upper_black h (isUpper_fromBlack J h) le_rfl,
      ← K.upper_black h (isUpper_fromBlack J h) le_rfl]
    exact h₁ _ _ _

section Exists

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {upper : ∀ I : BiInterval, I.IsUpper → ((D.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V))}
  {J : Interval} {I K : BiInterval}

theorem disjoint_interior {s t : Set ℝ} {a b c d : ℝ} (hs : s ⊆ Set.Icc a b) (ht : t ⊆ Set.Icc c d)
    (h : b ≤ c) : Disjoint (interior s) (interior t) := by
  refine Disjoint.mono (interior_mono hs) (interior_mono ht) ?_
  rw [interior_Icc, interior_Icc, Set.disjoint_left]
  exact fun x hx hx' => (hx.2.trans_le h).not_gt hx'.1

theorem range_subset {J K : Interval} {f : Interval.Emb J K} (h : ∀ x, (f x : ℝ) = x) :
    f.range ⊆ Set.Icc J.lo J.hi := by
  rintro _ ⟨x, rfl⟩
  change (f x : ℝ) ∈ _
  rw [h]
  exact x.2

theorem range_subset_reflect {J K : Interval} {f : Interval.Emb J K} {c : ℝ}
    (h : ∀ x, (f x : ℝ) = c - x) : f.range ⊆ Set.Icc (c - J.hi) (c - J.lo) := by
  rintro _ ⟨x, rfl⟩
  change (f x : ℝ) ∈ _
  rw [h]
  exact ⟨sub_le_sub_left x.2.2 c, sub_le_sub_left x.2.1 c⟩

/-- The actions of an interval around the upper defect point restrict to one another. -/
def IsIsotonic (upper : ∀ I : BiInterval, I.IsUpper → ((D.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V))) :
    Prop :=
  ∀ {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsUpper) (h₁ : K.lo ≤ I.lo) (h₂ : I.hi ≤ K.hi) x,
    upper K hK (D.map (BiInterval.Emb.incl h₁ h₂) x) = upper I hI x

theorem upper_white_eq (incl : IsIsotonic upper)
    (hJ : J.IsWhite) (hI : I.IsUpper) (hK : K.IsUpper) (h : I.lo ≤ J.lo) (h' : K.lo ≤ J.lo) (x) :
    upper I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) =
      upper K hK (D.white (BiInterval.WhiteEmb.incl h' hJ.2) x) := by
  let L : BiInterval := ⟨⟨J.lo, min I.hi K.hi, (J.lt.trans hJ.2).trans (lt_min I.hi_pos K.hi_pos)⟩,
    J.lt.trans hJ.2, lt_min I.hi_pos K.hi_pos, true⟩
  have hL : L.IsUpper := ⟨rfl, hJ.1, (min_le_left _ _).trans_lt hI.2.2⟩
  have e₁ := D.map_white (BiInterval.Emb.incl (I := L) (J := I) h (min_le_left _ _))
    (BiInterval.WhiteEmb.incl (J := J) (I := L) le_rfl hJ.2) x
  have e₂ := D.map_white (BiInterval.Emb.incl (I := L) (J := K) h' (min_le_right _ _))
    (BiInterval.WhiteEmb.incl (J := J) (I := L) le_rfl hJ.2) x
  exact ((congrArg (upper I hI) e₁).trans (incl hL hI _ _ _)).trans
    ((congrArg (upper K hK) e₂).trans (incl hL hK _ _ _)).symm

theorem upper_black_eq (incl : IsIsotonic upper)
    (hJ : J.IsBlack) (hI : I.IsUpper) (hK : K.IsUpper) (h : J.hi ≤ I.hi) (h' : J.hi ≤ K.hi) (x) :
    upper I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) =
      upper K hK (D.black (BiInterval.BlackEmb.incl hJ.1 h') x) := by
  let L : BiInterval := ⟨⟨max I.lo K.lo, J.hi, (max_lt I.lo_neg K.lo_neg).trans (hJ.1.trans J.lt)⟩,
    max_lt I.lo_neg K.lo_neg, hJ.1.trans J.lt, true⟩
  have hL : L.IsUpper := ⟨rfl, hI.2.1.trans_le (le_max_left _ _), hJ.2⟩
  have e₁ := D.map_black (BiInterval.Emb.incl (I := L) (J := I) (le_max_left _ _) h)
    (BiInterval.BlackEmb.incl (J := J) (I := L) hJ.1 le_rfl) x
  have e₂ := D.map_black (BiInterval.Emb.incl (I := L) (J := K) (le_max_right _ _) h')
    (BiInterval.BlackEmb.incl (J := J) (I := L) hJ.1 le_rfl) x
  exact ((congrArg (upper I hI) e₁).trans (incl hL hI _ _ _)).trans
    ((congrArg (upper K hK) e₂).trans (incl hL hK _ _ _)).symm

theorem isPreserving_white (hJ : J.IsWhite) :
    (BiInterval.WhiteEmb.incl (J := J) (I := fromWhite J hJ) le_rfl hJ.2).IsPreserving :=
  iff_of_true (fun _ _ h => h) rfl

theorem isPreserving_black (hJ : J.IsBlack) :
    (BiInterval.BlackEmb.incl (J := J) (I := fromBlack J hJ) hJ.1 le_rfl).IsPreserving :=
  iff_of_true (fun _ _ h => h) rfl

/-- The action of a white interval through an interval around the upper defect point. -/
def whiteAction (upper : ∀ I : BiInterval, I.IsUpper → ((D.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)))
    (J : Interval) (hJ : J.IsWhite) : (A.alg J).Elements →⋆ₐ[ℂ] (V →L[ℂ] V) :=
  compHom (upper _ (isUpper_fromWhite J hJ)) (D.white (BiInterval.WhiteEmb.incl le_rfl hJ.2))
    (D.white_oriented _) (isPreserving_white hJ)

/-- The action of a black interval through an interval around the upper defect point. -/
def blackAction (upper : ∀ I : BiInterval, I.IsUpper → ((D.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V)))
    (J : Interval) (hJ : J.IsBlack) : (B.alg J).Elements →⋆ₐ[ℂ] (V →L[ℂ] V) :=
  compHom (upper _ (isUpper_fromBlack J hJ)) (D.black (BiInterval.BlackEmb.incl hJ.1 le_rfl))
    (D.black_oriented _) (isPreserving_black hJ)

theorem upper_white (incl : IsIsotonic upper) (hJ : J.IsWhite) (hI : I.IsUpper) (h : I.lo ≤ J.lo)
    (x) : upper I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) = whiteAction upper J hJ x :=
  upper_white_eq incl hJ hI _ h _ x

theorem upper_black (incl : IsIsotonic upper) (hJ : J.IsBlack) (hI : I.IsUpper) (h : J.hi ≤ I.hi)
    (x) : upper I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) = blackAction upper J hJ x :=
  upper_black_eq incl hJ hI _ h _ x

theorem commute_map {M : VonNeumannAlgCat.{0}} (π : M.Elements →⋆ₐ[ℂ] (V →L[ℂ] V))
    {x y : M.Elements} (h : x * y = y * x) : π x * π y = π y * π x := by
  rw [← map_mul, h, map_mul]

variable {lower : ∀ I : BiInterval, I.IsLower → ((E.alg I).Elements →⋆ₐ[ℂ] (V →L[ℂ] V))}

/-- **Sectors between defects.** Let two defects act normally on a Hilbert space, one around each
defect point, such that the actions restrict to one another along inclusions, agree on the intervals
of one colour and commute on bicoloured intervals with disjoint interiors. Then they are those of a
sector, as all other laws follow from those of the defects. By `exists_hom_iff` it is unique up to
isomorphism. -/
theorem exists_sector (hD : D.IsDefect) (hE : E.IsDefect)
    (upper_normal : ∀ I h, IsNormalMap fun x => upper I h x)
    (lower_normal : ∀ I h, IsNormalMap fun x => lower I h x)
    (upper_incl : IsIsotonic upper)
    (lower_incl : ∀ {I K : BiInterval} (hI : I.IsLower) (hK : K.IsLower) (h₁ : K.lo ≤ I.lo)
      (h₂ : I.hi ≤ K.hi) x, lower K hK (E.map (BiInterval.Emb.incl h₁ h₂) x) = lower I hI x)
    (white : ∀ {J : Interval} {I K : BiInterval} (hJ : J.IsWhite) (hI : I.IsUpper) (hK : K.IsLower)
      (h : I.lo ≤ J.lo) (h' : K.lo ≤ -2 - J.hi) x,
        upper I hI (D.white (BiInterval.WhiteEmb.incl h hJ.2) x) =
          lower K hK (E.white (BiInterval.WhiteEmb.below hJ.1 h') x))
    (black : ∀ {J : Interval} {I K : BiInterval} (hJ : J.IsBlack) (hI : I.IsUpper) (hK : K.IsLower)
      (h : J.hi ≤ I.hi) (h' : 2 - J.lo ≤ K.hi) x,
        upper I hI (D.black (BiInterval.BlackEmb.incl hJ.1 h) x) =
          lower K hK (E.black (BiInterval.BlackEmb.below hJ.2 h') x))
    (comm : ∀ {I K : BiInterval} (hI : I.IsUpper) (hK : K.IsLower), I.hi + K.hi ≤ 2 →
      -2 ≤ I.lo + K.lo → ∀ x y, upper I hI x * lower K hK y = lower K hK y * upper I hI x) :
    ∃ (S : Sector D E) (e : S.space ≃ₗᵢ[ℂ] V),
      (∀ I h x v, e (S.upper I h x v) = upper I h x (e v)) ∧
        ∀ I h x v, e (S.lower I h x v) = lower I h x (e v) := by
  let S : Sector D E := {
    space := V
    white := whiteAction upper
    black := blackAction upper
    upper := upper
    lower := lower
    white_normal J hJ := isNormalMap_comp
      (φ := fun x =>
        D.white (BiInterval.WhiteEmb.incl (J := J) (I := fromWhite J hJ) le_rfl hJ.2) x)
      (π := fun x => upper _ (isUpper_fromWhite J hJ) x)
      (D.white_oriented
        (BiInterval.WhiteEmb.incl (J := J) (I := fromWhite J hJ) le_rfl hJ.2)).normal
      (upper_normal _ (isUpper_fromWhite J hJ))
    black_normal J hJ := isNormalMap_comp
      (φ := fun x =>
        D.black (BiInterval.BlackEmb.incl (J := J) (I := fromBlack J hJ) hJ.1 le_rfl) x)
      (π := fun x => upper _ (isUpper_fromBlack J hJ) x)
      (D.black_oriented
        (BiInterval.BlackEmb.incl (J := J) (I := fromBlack J hJ) hJ.1 le_rfl)).normal
      (upper_normal _ (isUpper_fromBlack J hJ))
    upper_normal := upper_normal
    lower_normal := lower_normal
    white_incl {J K} hJ hK h₁ h₂ x := (congrArg (upper _ _) (D.white_comp
      (BiInterval.WhiteEmb.incl (J := K) (I := fromWhite K hK) le_rfl hK.2)
        (Interval.Emb.incl h₁ h₂) x)).symm.trans
        (upper_white upper_incl hJ (isUpper_fromWhite K hK) h₁ x)
    black_incl {J K} hJ hK h₁ h₂ x := (congrArg (upper _ _) (D.black_comp
      (BiInterval.BlackEmb.incl (J := K) (I := fromBlack K hK) hK.1 le_rfl)
        (Interval.Emb.incl h₁ h₂) x)).symm.trans
        (upper_black upper_incl hJ (isUpper_fromBlack K hK) h₂ x)
    upper_incl := upper_incl
    lower_incl := lower_incl
    upper_white := upper_white upper_incl
    upper_black := upper_black upper_incl
    lower_white hJ hI h x := (white hJ (isUpper_fromWhite _ hJ) hI le_rfl h x).symm
    lower_black hJ hI h x := (black hJ (isUpper_fromBlack _ hJ) hI le_rfl h x).symm
    white_white_comm {J K} hJ hK h x y := by
      have hI := isUpper_fromWhite J hJ
      rw [← upper_white upper_incl hJ hI le_rfl, ← upper_white upper_incl hK hI (J.lt.le.trans h)]
      exact commute_map _ (hD.locality_white_white _ _ (disjoint_interior
        (range_subset fun _ => rfl) (range_subset fun _ => rfl) h) x y)
    black_black_comm {J K} hJ hK h x y := by
      have hI := isUpper_fromBlack K hK
      rw [← upper_black upper_incl hJ hI (h.trans K.lt.le), ← upper_black upper_incl hK hI le_rfl]
      exact commute_map _ (hD.locality_black_black _ _ (disjoint_interior
        (range_subset fun _ => rfl) (range_subset fun _ => rfl) h) x y)
    white_black_comm {J K} hJ hK x y := by
      let I : BiInterval := ⟨⟨J.lo, K.hi, (J.lt.trans hJ.2).trans (hK.1.trans K.lt)⟩,
        J.lt.trans hJ.2, hK.1.trans K.lt, true⟩
      have hI : I.IsUpper := ⟨rfl, hJ.1, hK.2⟩
      rw [← upper_white upper_incl hJ hI le_rfl, ← upper_black upper_incl hK hI le_rfl]
      exact commute_map _ (hD.locality_white_black _ _ x y)
    white_upper_comm {J I} hJ hI h x y := by
      let K : BiInterval := ⟨⟨J.lo, I.hi, (J.lt.trans hJ.2).trans I.hi_pos⟩, J.lt.trans hJ.2,
        I.hi_pos, true⟩
      have hK : K.IsUpper := ⟨rfl, hJ.1, hI.2.2⟩
      rw [← upper_white upper_incl hJ hK le_rfl, ← upper_incl hI hK (J.lt.le.trans h) le_rfl]
      exact commute_map _ (hD.locality_white _ _ (disjoint_interior
        (range_subset fun _ => rfl) (range_subset fun _ => rfl) h).symm y x).symm
    black_upper_comm {J I} hJ hI h x y := by
      let K : BiInterval := ⟨⟨I.lo, J.hi, I.lo_neg.trans (hJ.1.trans J.lt)⟩, I.lo_neg,
        hJ.1.trans J.lt, true⟩
      have hK : K.IsUpper := ⟨rfl, hI.2.1, hJ.2⟩
      rw [← upper_black upper_incl hJ hK le_rfl, ← upper_incl hI hK le_rfl (h.trans J.lt.le)]
      exact commute_map _ (hD.locality_black _ _ (disjoint_interior
        (range_subset fun _ => rfl) (range_subset fun _ => rfl) h) y x).symm
    white_lower_comm {J I} hJ hI h x y := by
      let K : BiInterval := ⟨⟨-2 - J.hi, I.hi, by linarith [hJ.1, J.lt, I.hi_pos]⟩,
        by linarith [hJ.1, J.lt], I.hi_pos, false⟩
      have hK : K.IsLower := ⟨rfl, by simp only [K]; linarith [hJ.2], hI.2.2⟩
      rw [show whiteAction upper J hJ x = _ from
          white hJ (isUpper_fromWhite J hJ) hK le_rfl le_rfl x,
        ← lower_incl hI hK (by simp only [K]; linarith [J.lt]) le_rfl]
      exact commute_map _ (hE.locality_white _ _ (disjoint_interior
        (range_subset_reflect fun _ => rfl) (range_subset fun _ => rfl) h).symm y x).symm
    black_lower_comm {J I} hJ hI h x y := by
      let K : BiInterval := ⟨⟨I.lo, 2 - J.lo, by linarith [hJ.2, J.lt, I.lo_neg]⟩, I.lo_neg,
        by linarith [hJ.2, J.lt], false⟩
      have hK : K.IsLower := ⟨rfl, hI.2.1, by simp only [K]; linarith [hJ.1]⟩
      rw [show blackAction upper J hJ x = _ from
          black hJ (isUpper_fromBlack J hJ) hK le_rfl le_rfl x,
        ← lower_incl hI hK le_rfl (by simp only [K]; linarith [J.lt])]
      exact commute_map _ (hE.locality_black _ _ (disjoint_interior
        (range_subset fun _ => rfl) (range_subset_reflect fun _ => rfl) h) y x).symm
    upper_lower_comm := comm }
  exact ⟨S, .refl ℂ V, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end Exists

end Checks.SectorLocality
