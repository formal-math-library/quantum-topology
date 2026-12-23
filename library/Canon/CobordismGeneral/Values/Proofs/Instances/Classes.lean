import Canon.CobordismGeneral.Values.Proofs.Classes.Families
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Values.Proofs.FrameChange.Reduction

/-!
# Chosen components on the families of a step

Over the parameters of a step of index below the dimension a condition holds of all members of a
family when it holds of the standard one, and in the top index as soon as, besides, the member
with one reversed vector is the standard one followed by an endomorphism of the bordisms. On
regular old data a unit is the universal cap of the corner.

## Main results

* `CobordismGeneral.Values.classesOver_pointClasses_framing_eq_univ_of_lt`, and `_of_reflection`.
* `CobordismGeneral.Values.classesOver_unitClasses_eq_univ_of_corner`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow
open CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open CobordismGeneral.Generation (framingSimplices)

noncomputable section

namespace CobordismGeneral.Values

section

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {X Y : Local.Diagram N}

variable {k n : ℕ} (T : Set (SSet.π₀ (mapSpace X (Local.model C))))

/-- **Below the top index the standard member decides.** -/
theorem classesOver_pointClasses_framing_eq_univ_of_lt (hk : k < n)
    (w : X ⋙ tensorRight (framingSimplices k n) ⟶ Y)
    (h₀ : Local.classesOver (Local.insertParam X (coordinateFraming hk.le) ≫ w) T = Set.univ) :
    Local.classesOver w (Local.pointClasses T (framingSimplices k n)) = Set.univ :=
  classesOver_pointClasses_eq_univ_of_symmetries w T _
    (fun t ↦ ⟨_, 𝟙 _, π₀_mk_framing_of_lt hk t, (Category.comp_id _).symm⟩) h₀

/-- **In the top index the standard member and one symmetry decide.** -/
theorem classesOver_pointClasses_framing_eq_univ_of_reflection (i₀ : Fin n)
    (w : X ⋙ tensorRight (framingSimplices n n) ⟶ Y) (φ : Y ⟶ Y)
    (hφ : Local.insertParam X (reflectedFraming i₀) ≫ w =
      (Local.insertParam X (coordinateFraming le_rfl) ≫ w) ≫ φ)
    (h₀ : Local.classesOver (Local.insertParam X (coordinateFraming le_rfl) ≫ w) T = Set.univ) :
    Local.classesOver w (Local.pointClasses T (framingSimplices n n)) = Set.univ :=
  classesOver_pointClasses_eq_univ_of_symmetries w T _ (fun t ↦ by
    obtain ⟨b, hb⟩ := exists_π₀_mk_framing i₀ t
    cases b
    · exact ⟨_, φ, hb, hφ⟩
    · exact ⟨_, 𝟙 _, hb, (Category.comp_id _).symm⟩) h₀

end

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)} {R Y : Local.Diagram (j + 2)}

/-- **On old data with regular boxes a universal cap in the corner is a unit.** -/
theorem classesOver_unitClasses_eq_univ_of_corner (hC : IsSymmetricMonoidalComplete C)
    {v : cubePart j Local.pairOld ⟶ Y} {g : R ⟶ Y} (hR : IsConstantLast R)
    (h : HasRegularBoxes (toLastTwo j v) (Functor.whiskerLeft (lastTwo j) g))
    (hcap : Local.classesOver (cubePartMap j Local.pairCorner_le_old ≫ v) (capClasses hC) =
      Set.univ) :
    Local.classesOver v (unitClasses hC) = Set.univ := by
  have e := congrArg (Local.classesOver v) (unitClasses_inter_regularClasses hC)
  have hi : ∀ A B : Set (SSet.π₀ (mapSpace (cubePart j Local.pairOld) (Local.model C))),
      Local.classesOver v (A ∩ B) = Local.classesOver v A ∩ Local.classesOver v B :=
    fun _ _ ↦ rfl
  rwa [hi, hi, classesOver_regularClasses_eq_univ hC hR h, Set.inter_univ, Set.inter_univ,
    ← Local.classesOver_comp, hcap] at e

end CobordismGeneral.Values
