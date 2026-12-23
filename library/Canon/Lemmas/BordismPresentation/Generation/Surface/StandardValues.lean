/-
The values of the standard closed sentences reach every closed surface exactly once.
-/
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Generation.Surface.ClosedClasses
import Canon.Lemmas.BordismPresentation.Surfaces.Classes

/-!
# The values of the standard closed sentences

For values of the four generating 1-morphisms with the classes of the pair of pants, the reversed
pair of pants, the disc and the cap, the class of the value of the standard closed sentence of a
list of numbers is the class of the closed surface with these genera.  So every closed surface is
diffeomorphic, preserving orientations, to such a value.

## Main results

* `BordismPresentation.Generation.classOf_closedStandard`: the classes of the values.
* `BordismPresentation.Generation.exists_collarDiffeo_closedStandard`: every closed surface is
  diffeomorphic to a value.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB
open BordismPresentation.Surfaces

noncomputable section

namespace BordismPresentation.Generation

variable (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, RibbonGen₁.{0} a b →
  ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
    (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))
  (hpants : classOf (m .pants) = BordismB.Hom.mk BordismB.pants)
  (hcopants : classOf (m .copants) = BordismB.Hom.mk BordismB.copants)
  (hcup : classOf (m .cup) = BordismB.Hom.mk BordismB.disc)
  (hcap : classOf (m .cap) = BordismB.Hom.mk BordismB.cap)

/-- A handle applied first is a handle applied last. -/
theorem handle_comp_handlePow : ∀ h : ℕ, handle ≫ handlePow h = handlePow h ≫ handle
  | 0 => (Category.comp_id _).trans (Category.id_comp _).symm
  | h + 1 => by
    rw [handlePow_succ, ← Category.assoc, handle_comp_handlePow h]

include hpants hcopants in
/-- The value of `h` handles on the circle has the class of the composite of `h` handles. -/
theorem classOf_handles : ∀ h : ℕ,
    classOf ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m (handles h)) =
      handlePow h
  | 0 => rfl
  | h + 1 => by
    refine (classOf_comp _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) ((classOf_comp _ _).trans (congrArg₂ (· ≫ ·) hcopants hpants))
      (classOf_handles h)).trans ?_
    exact handle_comp_handlePow h

include hpants hcopants hcup hcap in
/-- The value of a standard closed component has the class of the closed connected surface. -/
theorem classOf_closedComponentSentence (h : ℕ) :
    classOf ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
      (closedComponentSentence h)) = closedSurface h := by
  refine (classOf_comp _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) hcup ((classOf_comp _ _).trans (congrArg₂ (· ≫ ·)
    (classOf_handles m hpants hcopants h) hcap))).trans ?_
  exact (Category.assoc _ _ _).symm

include hpants hcopants hcup hcap in
/-- **The value of a standard closed sentence has the class of the surface of its genera.** -/
theorem classOf_closedStandard : ∀ hs : List ℕ,
    classOf ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m (closedStandard hs)) =
      closedClass hs
  | [] => rfl
  | h :: hs => (classOf_comp _ _).trans (congrArg₂ (· ≫ ·)
      (classOf_closedComponentSentence m hpants hcopants hcup hcap h)
      (classOf_closedStandard hs))

include hpants hcopants hcup hcap in
/-- **Every closed surface is diffeomorphic to a standard value.**  Every bordism between empty
one-manifolds has a collar diffeomorphism, which preserves orientations, onto the value of a
standard closed sentence. -/
theorem exists_collarDiffeo_closedStandard
    (W : (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) .unit ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) .unit) :
    ∃ hs, Nonempty (CollarDiffeo W ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
      (closedStandard hs))) := by
  obtain ⟨hs, e⟩ := exists_eq_closedClass (classOf W)
  exact ⟨hs, CollarDiffeo.nonempty_iff_equiv.2
    (Quotient.exact (e.trans (classOf_closedStandard m hpants hcopants hcup hcap hs).symm))⟩

end BordismPresentation.Generation
