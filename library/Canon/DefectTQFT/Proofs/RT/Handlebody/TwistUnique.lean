/-
Two twists of the standard surface about one curve are one mapping class.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairBand
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Surface.Wajnryb.Proofs.Relations.LeftTwists

/-!
# The twist about a curve of the standard surface

A Dehn twist about a curve of the standard surface, for the orientation of the collar, is
determined by the curve up to isotopy.

## Main results

* `DefectTQFT.HandlebodyModel.isDehnTwist_left_eq_of_isotopic`,
  `DefectTQFT.HandlebodyModel.isDehnTwist_left_eq`: the uniqueness.
-/

open Set
open scoped Manifold ContDiff
open Canon Canon.HandlebodyProfile Canon.StandardSurface

noncomputable section

namespace DefectTQFT.HandlebodyModel

variable {n : ℕ}

/-- **Twists about isotopic curves are equal.** -/
theorem isDehnTwist_left_eq_of_isotopic {c c' : Set (Surface n)} {h : Surface n → Surface n}
    (hh : IsIsotopicToIdIn (𝓡 2) univ h) (hcc : h '' c = c')
    {s t : _root_.Surface.Mod (leftOrientation n) (∅ : Set (Surface n))}
    (hs : _root_.Surface.IsDehnTwist (leftOrientation n) ∅ c s)
    (ht : _root_.Surface.IsDehnTwist (leftOrientation n) ∅ c' t) : s = t := by
  obtain ⟨e, he, hp, -, -, hc, f, hf, rfl⟩ :=
    _root_.Surface.exists_band_of_isDehnTwist hs isOpen_univ (subset_univ _)
  obtain ⟨e', he', hp', -, -, hc', f', hf', rfl⟩ :=
    _root_.Surface.exists_band_of_isDehnTwist ht isOpen_univ (subset_univ _)
  rw [toOther_leftOrientation] at hp hp'
  have hcls : ∀ O : ManifoldOrientation (𝓡 2) (Surface n), O = StandardCollar.orientation n →
      Band.twistClass O he 1 = Band.twistClass O he' 1 := fun O hO => by
    subst hO
    exact _root_.Surface.Transversality.twistClass_eq_of_isIsotopicToIdIn _ hh he he' hp hp'
      ((congrArg (h '' ·) hc).trans (hcc.trans hc'.symm)) 1
  refine (_root_.Surface.modEquivOther (leftOrientation n)).injective ?_
  rw [_root_.Surface.modEquivOther_mk, _root_.Surface.modEquivOther_mk]
  refine Eq.trans ?_ ((hcls _ (toOther_leftOrientation n)).trans ?_)
  · exact congrArg (MappingClassGroup.mk _ ∅) (Subtype.ext (Homeomorph.ext hf))
  · exact congrArg (MappingClassGroup.mk _ ∅)
      (Subtype.ext (Homeomorph.ext fun p => (hf' p).symm))

/-- **The twist about a curve is unique.** -/
theorem isDehnTwist_left_eq {c : Set (Surface n)}
    {s t : _root_.Surface.Mod (leftOrientation n) (∅ : Set (Surface n))}
    (hs : _root_.Surface.IsDehnTwist (leftOrientation n) ∅ c s)
    (ht : _root_.Surface.IsDehnTwist (leftOrientation n) ∅ c t) : s = t :=
  isDehnTwist_left_eq_of_isotopic IsIsotopicToIdIn.id (image_id c) hs ht

end DefectTQFT.HandlebodyModel

end
