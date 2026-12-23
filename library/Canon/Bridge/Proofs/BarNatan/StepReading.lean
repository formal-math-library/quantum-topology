/-
Readings of the steps of movies of records as dressed steps between codes.
-/
import Canon.Bridge.Proofs.BarNatan.IsotopyValue
import Canon.Bridge.Proofs.BarNatan.RecordColour
import Canon.Bridge.Proofs.BarNatan.StepEntry
import Canon.BarNatan.MovieCode

/-!
# Readings of steps

A step of a movie of records is read on the codes by a dressed step that underlies it, keeps the
colours on the left and has its chain map.

## Main definitions and results

* `BarNatan.MovieStep.HasReading`: such a dressed step exists;
* `BarNatan.MovieStep.HasReading.of_step`: a single step between the codes is enough.
-/

namespace Canon.LinkHomology.DressedStep

open CategoryTheory Canon.BarNatan

variable {D D' : LinkDiagram}

/-- A step between identity relabellings. -/
def plain (step : MovieStep D D') : DressedStep D D' :=
  ⟨D, D', identityRelabelling D, step, identityRelabelling D'⟩

theorem compat_plain {step : MovieStep D D'} {c : MarkedPoint D.toUnorientedDiagram → Bool}
    {c' : MarkedPoint D'.toUnorientedDiagram → Bool} (h : step.Compat c c') :
    (plain step).Compat c c' := by
  refine ⟨c, c', fun p => ?_, h, fun p => ?_⟩ <;> rcases p with x | k <;> rfl

/-- A step with the kind and relations of a step between codes underlies it between identity
relabellings. -/
theorem underlies_plain {P Q : Σ P : Diagram.PD, P.Orientation}
    {step : MovieStep (P.1.toLinkDiagram P.2) (Q.1.toLinkDiagram Q.2)} {s : Knot.MovieStep P Q}
    (hk : step.codeKind = s.kind)
    (hd : ∀ x y, s.dart (P.1.slotDart P.2 x) (Q.1.slotDart Q.2 y) ↔
      step.stepRel.crossing x.1 y.1 ∧ y.2 = x.2)
    (hl : ∀ k l, s.loop k l ↔ step.stepRel.circle k l)
    (hld : ∀ k y, s.loopDart k (Q.1.slotDart Q.2 y) ↔ step.stepRel.circleSlot k y)
    (hdl : ∀ x l, s.dartLoop (P.1.slotDart P.2 x) l ↔ step.stepRel.slotCircle x l) :
    (plain step).Underlies s := by
  unfold Underlies
  rw [plain, stepRel_of_refl]
  exact ⟨hk, hd, hl, hld, hdl⟩

/-- The map of a step is the map of the step between identity relabellings. -/
theorem isKobMap_plain {step : MovieStep D D'}
    {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
    {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar} {χ : _}
    (hχ : step.IsFormalStepMap ℤ hD hD' χ) :
    (plain step).IsKobMap hD hD' ((toKobUpToSign ℤ).map χ) := by
  obtain ⟨φ, hφ⟩ := exists_isFormalStepMap_relabel ℤ hD hD (identityRelabelling D)
  obtain ⟨ψ, hψ⟩ := exists_isFormalStepMap_relabel ℤ hD' hD' (identityRelabelling D')
  refine ⟨hD, hD', φ, χ, ψ, hφ, hχ, hψ, ?_⟩
  rw [eq_id_of_isFormalStepMap_relabel _ rfl rfl hφ,
    eq_id_of_isFormalStepMap_relabel _ rfl rfl hψ]
  exact congrArg _ ((Category.id_comp (χ ≫ 𝟙 _)).trans (Category.comp_id χ)).symm

end Canon.LinkHomology.DressedStep

namespace BarNatan.MovieStep

open Canon.BarNatan (toKobUpToSign)
open OrientedTangleDiagram (codeMap)

/-- Some dressed step between the codes underlies the step, keeps the colours on the left and has
the chain map of the step. -/
def HasReading {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) : Prop :=
  ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State),
    ∃ μ : Canon.LinkHomology.DressedStep X.linkCode Y.linkCode,
      μ.Underlies σ.toKnot ∧ μ.Compat X.leftColour Y.leftColour ∧
        μ.IsKobMap hX hY ((toKobUpToSign ℤ).map (codeMap hX hY so so' (σ.map so so')))

theorem HasReading.of_step {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (step : Canon.LinkHomology.MovieStep X.linkCode Y.linkCode)
    (hu : (Canon.LinkHomology.DressedStep.plain step).Underlies σ.toKnot)
    (hc : step.Compat X.leftColour Y.leftColour)
    (hφ : ∀ (hX : X.linkTangle.IsPlanar) (hY : Y.linkTangle.IsPlanar)
      (so : LinearOrder X.State) (so' : LinearOrder Y.State),
      step.IsFormalStepMap ℤ hX hY (codeMap hX hY so so' (σ.map so so'))) : σ.HasReading :=
  fun hX hY so so' => ⟨_, hu, Canon.LinkHomology.DressedStep.compat_plain hc,
    Canon.LinkHomology.DressedStep.isKobMap_plain (hφ hX hY so so')⟩

end BarNatan.MovieStep
