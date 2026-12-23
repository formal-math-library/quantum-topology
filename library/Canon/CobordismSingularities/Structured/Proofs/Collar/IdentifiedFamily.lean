import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedContinuity

/-!
# The family given by an identification

An identification over a class configuration gives a family with recorded classes: the points with
stand-ins over the strata, each with its value and class.  Its strata are the given ones.

## Main definitions

* `CobordismSingularities.Collar.identifiedFamily hk hσ hω hX hL`: the family.

## Main results

* `CobordismSingularities.Collar.isIdentifiedValue_value`: its values and classes.
* `CobordismSingularities.Collar.strata_identifiedFamily`: its strata.
-/

open Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (IsStandIn coordPart fold placePoint coordPart_placeCoord
  isStandIn_placeCoord)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep TopDatum Walls
  IsLinkData IsLinkFamily collarType forgetCollar productSet foldedPoint foldedCoord codim strata)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {ω : Point n a.len → X.Frame (Fin.last k).succ → Walls n}
  (hk : k < n) (hσ : IsClassConfig σ) (hω : IsIdentification σ ω) (hX : IsLinkData X)
  (hL : IsLinkFamily X)

omit hX hL in
/-- Every point of the family has a value. -/
theorem exists_value_of_mem_total (p : (identifiedBordism hω hk hσ).total) :
    ∃ x, IsIdentifiedValue σ ω p.1 x :=
  (mem_iUnion.1 p.2).elim fun _ hβ ↦ exists_isIdentifiedValue hβ

/-- **The family given by an identification**, with its values and recorded classes. -/
def identifiedFamily : StructuredFamily (fieldStructure (collarType X)) m K a :=
  ⟨identifiedBordism hω hk hσ, ({
    value := fun p ↦ (exists_value_of_mem_total hk hσ hω p).choose
    continuous_value :=
      (IsIdentifiedValue.continuous_value hk hσ hω hX hL
        fun p ↦ (exists_value_of_mem_total hk hσ hω p).choose_spec).prodMk continuous_top
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (collarType X) (identifiedBordism hω hk hσ).total)⟩

/-- The values and classes of the family. -/
theorem isIdentifiedValue_value (p : (identifiedFamily hk hσ hω hX hL).family.total) :
    IsIdentifiedValue σ ω p.1 (value (identifiedFamily hk hσ hω hX hL) p) :=
  (exists_value_of_mem_total hk hσ hω p).choose_spec

/-- A value at a point of the family is its value. -/
theorem value_identifiedFamily (p : (identifiedFamily hk hσ hω hX hL).family.total)
    {x : ConfigValue X × TopDatum X} (h : IsIdentifiedValue σ ω p.1 x) :
    value (identifiedFamily hk hσ hω hX hL) p = x :=
  (isIdentifiedValue_value hk hσ hω hX hL p).eq hk hσ hω hX h

omit hX hL in
include hk hσ hω in
/-- The radial coordinates of the strata are not negative. -/
theorem nonneg_of_mem_identifiedStrata {β : Fin m} {z : Point n a.len × ConfigValue X}
    (hz : z ∈ identifiedStrata σ ω β) {q : ℕ} (hq : q < k + 1 - codim z.2) :
    0 ≤ z.1.1.1 q := by
  rcases mem_identifiedStrata_codim hz with ⟨hc, -⟩ | ⟨-, w, hw, j, e, r, -, pt, r', hover, h₁, h₂⟩
  · omega
  · have hj : codim z.2 = j := by rw [h₂]; rfl
    rw [h₁]
    refine add_nonneg (hω.nonneg β k w hw j _ hover.offset q (hj ▸ hq)) ?_
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · exact (hσ β).nonneg_of_mem_identifiedReps hk hw
    · refine (apply_eq_zero_of_mem_identifiedReps hw fun h ↦ ?_).ge
      rcases h with h | h
      · omega
      · rcases h with h | ⟨h, -⟩ <;> omega

/-- Every folded point of the strata is one of the family. -/
theorem exists_foldedPoint_eq {β : Fin m} {z : Point n a.len × ConfigValue X}
    (hz : z ∈ identifiedStrata σ ω β) :
    ∃ p : (identifiedFamily hk hσ hω hX hL).family.total,
      p.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β ∧
        foldedPoint p.1 (value (identifiedFamily hk hσ hω hX hL) p).1 = z := by
  have hc : codim z.2 ≤ n := by
    have : codim z.2 ≤ k + 1 := Nat.lt_succ_iff.1 z.2.1.isLt
    omega
  have he : foldedPoint (placePoint (codim z.2) z.1) z.2 = z := by
    refine Prod.ext (Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl) rfl
    show fold (k + 1 - codim z.2) (coordPart n (Excision.placeCoord n (codim z.2) z.1.1.1)) q = _
    rw [coordPart_placeCoord]
    show (if q < k + 1 - codim z.2 then |z.1.1.1 q| else z.1.1.1 q) = _
    split_ifs with hq
    · exact abs_of_nonneg (nonneg_of_mem_identifiedStrata hk hσ hω hz hq)
    · rfl
  have hs : IsStandIn n (codim z.2) (placePoint (codim z.2) z.1).1.1 :=
    isStandIn_placeCoord hc _
  have hp : placePoint (codim z.2) z.1 ∈ (identifiedFamily hk hσ hω hX hL).family.part β :=
    ⟨z.2, hs, he.symm ▸ hz⟩
  obtain ⟨x, hx₁, hx⟩ : ∃ x : ConfigValue X × TopDatum X,
      x.1 = z.2 ∧ IsIdentifiedValue σ ω (placePoint (codim z.2) z.1) x := by
    rcases hz with ⟨w, hw, h₁, h₂⟩ | ⟨w, hw, h⟩
    · exact ⟨(z.2, ⟨none⟩), rfl, hs, β, Or.inl ⟨w, hw, he.trans (Prod.ext h₁ h₂), rfl⟩⟩
    · exact ⟨(z.2, ⟨some (Quotient.mk _ w.2)⟩), rfl, hs, β,
        Or.inr ⟨w, hw, he.symm ▸ ⟨w, rfl, h⟩, rfl⟩⟩
  refine ⟨⟨_, (identifiedFamily hk hσ hω hX hL).family.mem_total_of_mem_part hp⟩, hp, ?_⟩
  rw [value_identifiedFamily hk hσ hω hX hL _ hx, hx₁]
  exact he

/-- **The strata of the family.** -/
theorem strata_identifiedFamily (β : Fin m) :
    strata (forgetCollar (identifiedFamily hk hσ hω hX hL)) β = identifiedStrata σ ω β := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (isIdentifiedValue_value hk hσ hω hX hL _).mem_strata hk hσ hω hp
  · intro hz
    obtain ⟨p, hp, he⟩ := exists_foldedPoint_eq hk hσ hω hX hL hz
    exact ⟨p.1, hp, he.symm⟩

end CobordismSingularities.Collar
