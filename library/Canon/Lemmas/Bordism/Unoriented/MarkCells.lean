/-
The comparisons of marked cylinders are classes of mapping cylinders.
-/
import Canon.Bordism.Unoriented.BordismBicat

/-!
# Comparisons of marks are mapping cylinders

A composite, disjoint union, whiskering or inverse of classes of mapping cylinders of
isomorphisms of bordisms is again one, so the comparisons of cylinders read through equal
diffeomorphisms, out of which the coherence 2-morphisms of the bordism bicategory are made, are
classes of mapping cylinders.

## Main statements

* `Unoriented.CobBicat.exists_ofDiffeo_compareMarks`: a comparison of two marks by classes of
  mapping cylinders is the class of a mapping cylinder.
* `Unoriented.CobBicat.compareMarks_hom_comp`: a comparison is the identity in the marks.
-/

open scoped ContDiff
open CategoryTheory Bicategory

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace CobBicat

variable {m : ℕ} {X Y Z X' Y' : CobBicat m}

/-- A 1-morphism identified with itself is marked by a mapping cylinder. -/
theorem exists_ofDiffeo_refl (f : X ⟶ Y) :
    ∃ p : CollarDiffeo f f, (Iso.refl f).hom = Class.ofDiffeo p :=
  ⟨CollarDiffeo.refl f, (Class.ofDiffeo_refl f).symm⟩

/-- A composite of two marks by mapping cylinders is a mark by a mapping cylinder. -/
theorem exists_ofDiffeo_markComp {f : X ⟶ Y} {g : Y ⟶ Z} {φ : Tight X Y} {ψ : Tight Y Z}
    {i : f ≅ companion φ} {j : g ≅ companion ψ}
    (hi : ∃ p : CollarDiffeo f (companion φ), i.hom = Class.ofDiffeo p)
    (hj : ∃ p : CollarDiffeo g (companion ψ), j.hom = Class.ofDiffeo p) :
    ∃ p : CollarDiffeo (f ≫ g) (companion (φ.trans ψ)),
      (markComp i j).hom = Class.ofDiffeo p := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  obtain ⟨r, hr⟩ : ∃ r : CollarDiffeo (companion φ ≫ companion ψ) (companion (φ.trans ψ)),
      (companionComp φ ψ).hom = Class.ofDiffeo r := ⟨_, rfl⟩
  refine ⟨((glueDiffeo p (CollarDiffeo.refl g)).trans
    (glueDiffeo (CollarDiffeo.refl (companion φ)) q)).trans r, ?_⟩
  have h₁ : i.hom ▷ g = Class.ofDiffeo (glueDiffeo p (CollarDiffeo.refl g)) := by
    rw [← Class.hglue_ofDiffeo, Class.ofDiffeo_refl]
    exact congrArg (· ▷ g) hp
  have h₂ : companion φ ◁ j.hom =
      Class.ofDiffeo (glueDiffeo (CollarDiffeo.refl (companion φ)) q) := by
    rw [← Class.hglue_ofDiffeo, Class.ofDiffeo_refl]
    exact congrArg (companion φ ◁ ·) hq
  simp only [markComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [h₁, h₂, hr]
  exact (Class.vcomp_assoc _ _ _).symm.trans <|
    (congrArg (Class.vcomp · _) (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)

/-- A disjoint union of two marks by mapping cylinders is a mark by a mapping cylinder. -/
theorem exists_ofDiffeo_markSum {f : X ⟶ Y} {g : X' ⟶ Y'} {φ : Tight X Y} {ψ : Tight X' Y'}
    {i : f ≅ companion φ} {j : g ≅ companion ψ}
    (hi : ∃ p : CollarDiffeo f (companion φ), i.hom = Class.ofDiffeo p)
    (hj : ∃ p : CollarDiffeo g (companion ψ), j.hom = Class.ofDiffeo p) :
    ∃ p : CollarDiffeo (homSum f g) (companion (φ.sum ψ)),
      (markSum i j).hom = Class.ofDiffeo p := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  exact ⟨(p.sum q).trans (companionSumDiffeo φ ψ), (congrArg (Class.vcomp _)
    (companionSum_hom φ ψ)).trans (sum_comp_ofDiffeo p q hp hq _)⟩

/-- A comparison of two marks by mapping cylinders is the class of a mapping cylinder. -/
theorem exists_ofDiffeo_compareMarks {f g : X ⟶ Y} {φ ψ : Tight X Y} {i : f ≅ companion φ}
    {j : g ≅ companion ψ} {h : φ = ψ}
    (hi : ∃ p : CollarDiffeo f (companion φ), i.hom = Class.ofDiffeo p)
    (hj : ∃ p : CollarDiffeo g (companion ψ), j.hom = Class.ofDiffeo p) :
    ∃ p : CollarDiffeo f g, (compareMarks i j h).hom = Class.ofDiffeo p := by
  obtain ⟨p, hp⟩ := hi
  obtain ⟨q, hq⟩ := hj
  subst h
  refine ⟨p.trans q.symm, ?_⟩
  have hinv : j.inv = Class.ofDiffeo q.symm := by
    rw [← cancel_epi j.hom, Iso.hom_inv_id, hq]
    exact (Class.vcomp_ofDiffeo_symm q).symm
  change i.hom ≫ 𝟙 _ ≫ j.inv = _
  rw [Category.id_comp, hp, hinv]
  exact Class.vcomp_ofDiffeo p q.symm

/-- A comparison, followed by the second mark, is the first mark followed by the class of the
mapping cylinder of the identity of points. -/
theorem compareMarks_hom_comp {f g : X ⟶ Y} {φ ψ : Tight X Y} {i : f ≅ companion φ}
    {j : g ≅ companion ψ} {h : φ = ψ} (p : CollarDiffeo (companion φ) (companion ψ))
    (hp : ∀ x, p.toDiffeomorph x = x) :
    (compareMarks i j h).hom ≫ j.hom = i.hom ≫ Class.ofDiffeo p := by
  subst h
  have e : Class.ofDiffeo p = 𝟙 (companion φ) :=
    (congrArg Class.ofDiffeo (CollarDiffeo.ext hp : p = CollarDiffeo.refl _)).trans
      (Class.ofDiffeo_refl _)
  refine Eq.trans ?_ (congrArg (i.hom ≫ ·) e.symm)
  simp [compareMarks]

end CobBicat

end

end Unoriented
