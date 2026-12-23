/-
Functoriality up to sign from the readings of steps.
-/
import Canon.BarNatan.GradedHomology.Proofs.Assembly
import Canon.BarNatan.MovieMap.Proofs.StepValues
import Canon.Bridge.Proofs.BarNatan.RealizedValue
import Canon.Bridge.Proofs.BarNatan.SaddleValue
import Canon.Bridge.Proofs.BarNatan.StepReading
import Canon.Bridge.Proofs.BarNatan.SweptReading

/-!
# Functoriality up to sign from the readings of steps

The steps between records are read as dressed steps, a Reidemeister step is swept out by one of
its readings, and the others differ from that one by twists at most; every reading of a Morse step
has the value as its map.  This gives every movie the value of the cobordism that it presents,
hence functoriality up to sign.

## Main results

* `BarNatan.stepValues_of_readings`;
* `BarNatan.functorialClauses_of_readings`: the clauses on isotopy, identities and composites.
-/

open CategoryTheory
open Canon.BarNatan (toKobUpToSign)
open Canon.LinkHomology (DressedStep)

noncomputable section

namespace BarNatan

/-- Every step between records has a reading with its points off the bigon. -/
def HasReadings : Prop :=
  ∀ {X Y : OrientedTangleDiagram []} (σ : MovieStep X Y) (hX : X.linkTangle.IsPlanar)
    (hY : Y.linkTangle.IsPlanar) (so : LinearOrder X.State) (so' : LinearOrder Y.State),
    ∃ μ : DressedStep X.linkCode Y.linkCode,
      μ.Underlies σ.toKnot ∧ μ.HasOuterPoints ∧ μ.Compat X.leftColour Y.leftColour ∧
        μ.IsKobMap hX hY ((toKobUpToSign ℤ).map
          (OrientedTangleDiagram.codeMap hX hY so so' (σ.map so so')))

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}

/-- An elementary cobordism has the twisted value of its step. -/
theorem hasTwistedValue_of_isRealizedBy
    {X Y : Σ P : Diagram.PD, P.Orientation} (s : Knot.MovieStep X Y) (F : Knot.Frame X)
    (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link) (h : s.IsRealizedBy F G E) :
    s.HasTwistedValue F G E := by
  unfold Knot.MovieStep.IsRealizedBy at h
  split at h <;> rename_i hk
  · exact Knot.MovieStep.hasTwistedValue_of_isStepValue fun μ hμ => h.isStepValue hk hμ
  · exact h.hasTwistedValue hk
  · exact Knot.MovieStep.hasTwistedValue_of_isStepValue fun μ hμ => h.isStepValue hk hμ
  · exact Knot.MovieStep.hasTwistedValue_of_isStepValue fun μ hμ => h.isStepValue hk hμ
  · exact Knot.MovieStep.hasTwistedValue_of_isStepValue fun μ hμ => h.isStepValue hk hμ

/-- Steps have their values. -/
def stepValues_of_readings (hread : HasReadings) : StepValues so :=
  stepValues_of_twistedValues
    (fun {X Y} σ hX hY => by
      obtain ⟨μ, hu, ho, hc, hg⟩ := hread σ hX hY (so X) (so Y)
      refine ⟨μ, _, hu, ho, hc, hg, ?_⟩
      rw [← Functor.map_comp, ← Functor.map_comp]
      refine congrArg _ ?_
      simp [OrientedTangleDiagram.codeMap])
    fun σ F G E h => Knot.MovieStep.HasTwistedValue.of_isShownBy
      (fun F G E => hasTwistedValue_of_isRealizedBy σ.toKnot F G E) h

variable (hread : HasReadings)
include hread

/-- Movies of isotopic cobordisms have one class, products give identities and stacks composites. -/
theorem functorialClauses_of_readings
    (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)) :
    let Kh := fun {X Y : OrientedTangleDiagram []} (m : Movie X Y) =>
      (Projectivization.functor (KomH (Mat_ (Cob3l 0)))).map
        ((Quotient.functor (Kom.homotopic (Mat_ (Cob3l 0)))).map (m.map so))
    (∀ (X Y : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (S S' : Knot.LinkCobordism F₀.link F₁.link) (m m' : Movie X Y)
        (J J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      S.IsotopicB S' → m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₀ J' F₁ S' →
        Kh m = Kh m') ∧
    (∀ (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
        (S : Knot.LinkCobordism F.link F.link) (m : Movie X X)
        (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F J F S →
        Quot.mk _ S = @CategoryStruct.id Knot.LinkCob _ ⟨F.n, F.link⟩ → Kh m = 𝟙 _) ∧
    ∀ (X Y Z : OrientedTangleDiagram []) (F₀ : Knot.Frame X.toCode) (F₁ : Knot.Frame Y.toCode)
        (F₂ : Knot.Frame Z.toCode) (S : Knot.LinkCobordism F₀.link F₁.link)
        (S' : Knot.LinkCobordism F₁.link F₂.link) (S'' : Knot.LinkCobordism F₀.link F₂.link)
        (m : Movie X Y) (m' : Movie Y Z) (m'' : Movie X Z)
        (J J' J'' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      m.toKnot.Represents F₀ J F₁ S → m'.toKnot.Represents F₁ J' F₂ S' →
        m''.toKnot.Represents F₀ J'' F₂ S'' →
        Quot.mk _ S'' = @CategoryStruct.comp Knot.LinkCob _ ⟨F₀.n, F₀.link⟩ ⟨F₁.n, F₁.link⟩
          ⟨F₂.n, F₂.link⟩ (Quot.mk _ S) (Quot.mk _ S') →
        Kh m'' = Kh m ≫ Kh m' := by
  let V : StepValues so := stepValues_of_readings hread
  exact ⟨V.isFunctorialUpToSign, V.map_eq_id, V.map_eq_comp⟩

/-- The movie maps depend on isotopy classes only, whatever the orders of the states. -/
theorem isFunctorialUpToSign_of_readings :
    ∀ so, IsFunctorialUpToSign so :=
  fun so => (stepValues_of_readings (so := so) hread).isFunctorialUpToSign

end BarNatan

end
