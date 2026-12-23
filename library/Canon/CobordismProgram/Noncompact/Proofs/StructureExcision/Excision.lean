import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Excision inside a class of bordisms given at points

Let two open properties of values cover all values at the points of a class of bordisms with
fields cut out by an open condition at points. Then the members of the class with all values in
one of the two properties include locally in the class: this is the Gamma step and the tower over
small boxes, with "one of the two properties on the whole part" as allowed parts.

## Main definitions

* `CobordismProgram.valueProperty U`: a property of values as a condition at points.

## Main results

* `CobordismProgram.isLocal_union_valueSub_pointSub`: the excision.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismLow.Opens (fieldBord valueSub value)

noncomputable section

namespace CobordismProgram

variable {n : ℕ} {D : FieldType n}

/-- A property of values, as a condition at the points of families. -/
def valueProperty (U : D.Value → Prop) : Tower.PointProperty D :=
  fun _ _ _ σ p ↦ U (value σ p)

/-- An open property of values is an open condition at points. -/
theorem isPointProperty_valueProperty {U : D.Value → Prop} (hU : IsOpen {x | U x}) :
    Tower.IsPointProperty (valueProperty U) where
  congr {m m' k k' a b σ τ p q} h := by
    obtain ⟨⟨e, s⟩, hp⟩ := p
    obtain ⟨⟨e', s'⟩, hq⟩ := q
    obtain rfl : e' = e := h.fst_eq
    exact Iff.of_eq (congrArg U (h.value_eq e' hq hp))
  isOpen σ := hU.preimage (σ.str : TangentField D σ.family.total).continuous_value

/-- Two open conditions at points hold together openly. -/
theorem isPointProperty_and {P P' : Tower.PointProperty D} (hP : Tower.IsPointProperty P)
    (hP' : Tower.IsPointProperty P') :
    Tower.IsPointProperty (fun _ _ _ σ p ↦ P σ p ∧ P' σ p : Tower.PointProperty D) where
  congr h := and_congr (hP.congr h) (hP'.congr h)
  isOpen σ := (hP.isOpen σ).inter (hP'.isOpen σ)

/-- **Excision inside a class given at points.** When two open properties of values cover the
values at the points of such a class, its members with one of the properties at all points include
locally in it. -/
theorem isLocal_union_valueSub_pointSub {P : Tower.PointProperty D}
    (hP : Tower.IsPointProperty P) {U V : D.Value → Prop} (hU : IsOpen {x | U x})
    (hV : IsOpen {x | V x})
    (hcov : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total),
      P σ p → U (value σ p) ∨ V (value σ p))
    (hle : Sub.union (Sub.inter (Tower.pointSub hP) (valueSub D U))
      (Sub.inter (Tower.pointSub hP) (valueSub D V)) ≤ Tower.pointSub hP) :
    IsLocal (Sub.homOfLE hle) := by
  let PU : Tower.PointProperty D := fun _ _ _ σ p ↦ P σ p ∧ valueProperty U σ p
  let PV : Tower.PointProperty D := fun _ _ _ σ p ↦ P σ p ∧ valueProperty V σ p
  have hPU : Tower.IsPointProperty PU :=
    isPointProperty_and hP (isPointProperty_valueProperty hU)
  have hPV : Tower.IsPointProperty PV :=
    isPointProperty_and hP (isPointProperty_valueProperty hV)
  let G : Tower.PartProperty D :=
    fun _ _ _ σ W ↦ Tower.pointParts PU σ W ∨ Tower.pointParts PV σ W
  have hG : Tower.IsPartProperty G := hPU.isPartProperty.or hPV.isPartProperty
  have hGP : ∀ {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure D) m k a) (W : Set (Point n a.len)), IsOpen W →
      G σ W → ∀ p : σ.family.total, p.1 ∈ W → P σ p :=
    fun σ W _ h p hp ↦ h.elim (fun h ↦ (h p hp).1) fun h ↦ (h p hp).1
  have hnarrow := Tower.isLocal_narrowSub_pointSub hG hP hGP fun y hy e he ↦ by
    have key : ∀ {W : D.Value → Prop}, IsOpen {x | W x} → W (value y ⟨_, he⟩) →
        ∃ O : Set (Point n 0), IsOpen O ∧ (e, stdSimplex.vertex 0) ∈ O ∧
          Tower.pointParts (fun _ _ _ σ p ↦ P σ p ∧ valueProperty W σ p) y O := fun {W} hW h ↦ by
      obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 ((isPointProperty_valueProperty hW).isOpen y)
      exact ⟨O, hO, (Set.ext_iff.1 hOW ⟨_, he⟩).2 h, fun p hp ↦
        ⟨hy p, (Set.ext_iff.1 hOW p).1 hp⟩⟩
    rcases hcov y ⟨_, he⟩ (hy _) with h | h
    · obtain ⟨O, hO, hmem, hOP⟩ := key hU h
      exact ⟨O, hO, hmem, Or.inl hOP⟩
    · obtain ⟨O, hO, hmem, hOP⟩ := key hV h
      exact ⟨O, hO, hmem, Or.inr hOP⟩
  have e : Sub.union (Sub.inter (Tower.pointSub hP) (valueSub D U))
      (Sub.inter (Tower.pointSub hP) (valueSub D V)) = Tower.singleSub hG := by
    refine Sub.ext fun z ↦ ⟨fun hz ↦ ?_, fun ⟨_, W, _, hW⟩ ↦ ?_⟩
    · refine ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun p ↦
        ⟨mem_univ _, ?_⟩⟩
      exact hz.imp (fun h q _ ↦ ⟨h.1 q, h.2 q⟩) fun h q _ ↦ ⟨h.1 q, h.2 q⟩
    · by_cases hne : Nonempty (StructuredFamily.family
          (z : StructuredFamily (fieldStructure D) _ _ _)).total
      · obtain ⟨p₀⟩ := hne
        exact (hW p₀).2.imp (fun h ↦ ⟨fun q ↦ (h q (hW q).1).1, fun q ↦ (h q (hW q).1).2⟩)
          fun h ↦ ⟨fun q ↦ (h q (hW q).1).1, fun q ↦ (h q (hW q).1).2⟩
      · exact Or.inl ⟨fun q ↦ (hne ⟨q⟩).elim, fun q ↦ (hne ⟨q⟩).elim⟩
  revert hle
  rw [e]
  intro _
  exact Sub.homOfLE_comp _ _ ▸
    IsLocal.comp (Tower.isLocal_singleSub_le_narrowSub hG) hnarrow

end CobordismProgram
