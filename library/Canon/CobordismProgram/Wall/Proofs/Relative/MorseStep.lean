import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseLocal
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseStep
import Canon.CobordismProgram.Wall.Proofs.Relative.AtWall
import Canon.CobordismProgram.Wall.Proofs.Relative.CentredStep

/-!
# The steps of Morse points on the wall

At a step of index `k` along the wall the data at the points of the wall are those of the step and
a part is allowed when its data on the wall are old or it has the Morse form of index `k`.  In a
class in which centres keep to the wall the bordisms which are one allowed part have one new point
in each member, on the wall, and each point of a bordism with the data of the step on the wall
has an allowed neighbourhood.

## Main definitions

* `CobordismProgram.Relative.wallCriticalSub hQ`: the data at the points of the wall are in `Q`.
* `CobordismProgram.Relative.wallMorsePart n k`, `wallMorseSub n k`: the allowed parts of the step
  and the bordisms which are one of them.
* `CobordismProgram.Relative.wallMorseStep n k C`: those in the class.

## Main results

* `CobordismProgram.Relative.isCentredStepIn_wallMorseStep`.
* `CobordismProgram.Relative.exists_wallMorsePart_nhds`: each point has an allowed
  neighbourhood.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord)
open CobordismLow.Local (Sub IsLocal)
open CobordismLow.Tower (IsPartProperty)
open CobordismGeneral (CriticalData labelType IsCriticalIn IsOpenCondition
  isPointProperty_isCriticalIn)
open CobordismGeneral.Generation (IsMorseStepData isOpenCondition_morseStep
  isOpenCondition_isInFiltration morseFormPart
  isPartProperty_morseFormPart morseFormPart_mono morseFormPart_univ)

noncomputable section

namespace CobordismProgram.Relative

open CobordismLow

variable {n k : ℕ}

/-- The labelled bordisms whose data at the critical points on the wall are in `Q`. -/
def wallCriticalSub {Q : CriticalData (n + 1) → Prop} (hQ : IsOpenCondition Q) :
    Sub (Opens.fieldBord (labelType (n + 1))) :=
  Tower.pointSub (isPointProperty_atWall (isPointProperty_isCriticalIn hQ))

/-- More data on the wall allow more bordisms. -/
theorem wallCriticalSub_mono {Q Q' : CriticalData (n + 1) → Prop} (hQ : IsOpenCondition Q)
    (hQ' : IsOpenCondition Q') (h : ∀ J, Q J → Q' J) :
    wallCriticalSub hQ ≤ wallCriticalSub hQ' :=
  pointSub_atWall_mono fun _ _ hσ c hc hcrit ↦ h _ (hσ c hc hcrit)

/-- The parts allowed at the step of index `k` along the wall. -/
abbrev wallMorsePart (n k : ℕ) : Tower.PartProperty (labelType (n + 1)) :=
  Tower.siteParts (atWall (IsCriticalIn (IsMorseStepData k)))
    (atWall (IsCriticalIn (CriticalData.IsInFiltration k))) (morseFormPart n k)

/-- They form a property of parts. -/
theorem isPartProperty_wallMorsePart (n k : ℕ) : IsPartProperty (wallMorsePart n k) :=
  Tower.IsPartProperty.siteParts
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_morseStep k)))
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration k)))
    isPartProperty_morseFormPart morseFormPart_mono

/-- The bordisms which are one allowed part of the step. -/
abbrev wallMorseSub (n k : ℕ) : Sub (Opens.fieldBord (labelType (n + 1))) :=
  Tower.singleSub (isPartProperty_wallMorsePart n k)

/-- Their data on the wall are those of the step. -/
theorem wallMorseSub_le : wallMorseSub n k ≤ wallCriticalSub (isOpenCondition_morseStep k) := by
  rintro _ _ σ ⟨-, W, -, hW⟩ p
  exact (hW p).2.1 p (hW p).1

/-- The old bordisms are among them. -/
theorem wallCriticalSub_le_wallMorseSub :
    wallCriticalSub (isOpenCondition_isInFiltration (n := n) k) ≤ wallMorseSub n k :=
  fun _ _ _ h ↦ ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦
    ⟨mem_univ _, fun p _ h0 c hc hcrit ↦
      CobordismGeneral.Generation.isMorseStepData_of_isInFiltration
        (CobordismGeneral.Generation.isRegular_criticalData hc.contDiffAt_snd _)
        (h p h0 c hc hcrit),
      Or.inl fun p _ ↦ h p⟩⟩

/-- **A point with the data of the step on the wall has an allowed neighbourhood.** -/
theorem exists_wallMorsePart_nhds {m : ℕ} {r : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m r ⦋0⦌)
    (hy : ∀ p, atWall (IsCriticalIn (IsMorseStepData k)) y p) (e : Bordism.Ambient (n + 1))
    (he : (e, stdSimplex.vertex 0) ∈ y.family.total) :
    ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
      wallMorsePart n k y W := by
  refine Tower.exists_siteParts_nhds
    (isPointProperty_atWall (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration k)))
    y hy e he fun h₀ ↦ ?_
  obtain ⟨h0, h₀⟩ := not_forall.1 h₀
  obtain ⟨hcrit, hdata⟩ :=
    CobordismGeneral.Generation.exists_critical_and_isSignedData (k := k) (σ := y) (p := ⟨_, he⟩)
      (fun c hc hc' ↦ ⟨(hy _ h0 c hc hc').1, Or.inr (hy _ h0 c hc hc').2⟩) h₀
  obtain ⟨W, hW, hmem, -, hform⟩ := CobordismGeneral.Generation.exists_isMorseForm_nhds y
    ⟨_, he⟩ hcrit hdata isOpen_univ (mem_univ _)
  exact ⟨W, hW, hmem, hform⟩

/-- The bordisms of the class which are one allowed part of the step. -/
abbrev wallMorseStep (n k : ℕ) (C : Sub (Opens.fieldBord (labelType (n + 1)))) :
    Sub (Opens.fieldBord (labelType (n + 1))) :=
  Sub.inter (wallMorseSub n k) C

variable {C : Sub (Opens.fieldBord (labelType (n + 1)))}

/-- **The step along the wall has one new point in each member** in a class in which centres keep
to the wall. -/
theorem isCentredStepIn_wallMorseStep (hk : k ≤ n + 1) (hC : KeepsCentresOnWall C) :
    IsCentredStepIn (isPointProperty_atWall
      (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))) C
      (wallMorseStep n k C) := by
  have hcentre : ∀ {m : ℕ} {r : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m r a) (p : σ.family.total),
      ¬ atWall (IsCriticalIn (CriticalData.IsInFiltration k)) σ p →
        CobordismGeneral.Generation.IsCentre σ p.1.1 p.1.2 := fun σ p h ↦
    CobordismGeneral.Generation.isCentre_of_not_isCriticalIn (not_forall.1 h).2
  refine IsCentredStepIn.of_newPoints (Sub.inter_le_right _ _)
    (fun _ _ z h ↦ ⟨wallCriticalSub_le_wallMorseSub z h.1, h.2⟩)
    (fun {_ _ _ p} _ ⟨hmem, hne⟩ ↦ ⟨hmem, fun i ↦ (hcentre _ ⟨p, hmem⟩ hne).isBetween i⟩)
    fun {d L z p} hz ⟨hmem, hne⟩ ↦ ?_
  obtain ⟨-, hor⟩ := (CobordismGeneral.Generation.mem_singleSub_siteParts_iff _
    fun σ W hW ↦ morseFormPart_univ σ W hW).1 hz.1
  have hF := hor.resolve_left fun h ↦ hne (h ⟨p, hmem⟩ trivial)
  obtain ⟨c, hc, hiff⟩ := CobordismGeneral.Generation.exists_centre_morseFormPart
    (hk := hk) hF p.1 p.2 (hcentre _ ⟨p, hmem⟩ hne)
  have h0 : ∀ s, (c s).1 0 = 0 := hC.forall_fst_eq_zero hz.2 hc (fun s ↦ (hiff (c s, s)).2 rfl)
    (s₀ := p.2) (by
      rw [← (hiff p).1 (hcentre _ ⟨p, hmem⟩ hne)]
      exact (not_forall.1 hne).1)
  refine ⟨c, hc, fun q ↦ ⟨fun ⟨hq, hq'⟩ ↦ (hiff q).1 (hcentre _ ⟨q, hq⟩ hq'), fun hq ↦ ?_⟩⟩
  have hqc := (hiff q).2 hq
  refine ⟨hqc.1, fun hold ↦ ?_⟩
  obtain ⟨c', hc', hcrit'⟩ :=
    (CobordismGeneral.Generation.isCentre_iff_exists_frameChart _ ⟨q, hqc.1⟩).1 hqc
  exact CobordismGeneral.Generation.not_isInFiltration_morseFormPart hk hF ⟨q, hqc.1⟩ c' hc' hcrit'
    (hold (by rw [hq]; exact h0 q.2) c' hc' hcrit')

end CobordismProgram.Relative
