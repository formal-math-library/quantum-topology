import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothAffines.FullSubcomplex
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport

/-!
# Labelled tuples of a pullback

The tuples with given labels of the pullback of a labelled map are the pullback of its tuples with
these labels.

## Main results

* `DerivedGeometry.isIso_labelledPartBaseChange`: the isomorphism, over the new base.
* `DerivedGeometry.exists_isIso_pullback_labelledPart`: the same as a pullback.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MappingFamily (family toBase)

namespace DerivedGeometry

variable {U K K' : SSet.{u}} {I : Type u} [SmallCategory I] {e : I ⥤ SimplexCategory} {Λ : Type u}
  {c : ∀ n, U.obj n → Λ}
  (hc : ∀ {n m : SimplexCategoryᵒᵖ} (φ : n ⟶ m) (x : U.obj n), c m (U.map φ x) = c n x)
  (f : U ⟶ K) (g : K' ⟶ K) (j : LabelledIndex e Λ)

/-- The image of the tuples with given labels. -/
abbrev labelledPartImage :
    (labelledPart e f c hc j : SSet.{u}) ⟶ K :=
  (labelledPart e f c hc j).ι ≫ fibrePowerObj.image f (e.obj j.obj)

/-- A tuple with given labels and a simplex over its image, as a tuple of the pullback. -/
def labelledPartBaseChange :
    (family (labelledPartImage hc f j) g : SSet.{u}) ⟶
      (labelledPart e (toBase f g) (familyLabel c f g) (fun φ w => hc φ w.1.1) j : SSet.{u}) where
  app _ := ↾fun w => ⟨⟨(w.1.2, fun a => ⟨(w.1.1.1.1.2 a, w.1.2), (w.1.1.1.2 a).trans w.2⟩),
    fun _ => rfl⟩, w.1.1.2⟩
  naturality _ _ _ := rfl

/-- **The tuples with given labels of a pullback are the pullback of those tuples.** -/
theorem isIso_labelledPartBaseChange : IsIso (labelledPartBaseChange hc f g j) := by
  have : ∀ n, IsIso ((labelledPartBaseChange hc f g j).app n) := fun n =>
    (isIso_iff_bijective _).2
      ⟨fun (w w' : (family (labelledPartImage hc f j) g : SSet.{u}).obj n) h => ?_, fun p => ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · have h₁ : w.1.2 = w'.1.2 := congrArg (fun p => p.1.1.1) h
    have h₂ : w.1.1.1.1.1 = w'.1.1.1.1.1 :=
      (w.2 : _).trans ((congrArg (g.app n) h₁).trans w'.2.symm)
    have h₃ : w.1.1.1.1.2 = w'.1.1.1.1.2 :=
      funext fun a => congrArg (fun p => (p.1.1.2 a).1.1) h
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (Prod.ext h₂ h₃))) h₁)
  · have h : ∀ a, (p.1.1.2 a).1.2 = p.1.1.1 := fun a => p.1.2 a
    exact ⟨⟨(⟨⟨(g.app n p.1.1.1, fun a => (p.1.1.2 a).1.1),
      fun a => ((p.1.1.2 a).2 : _).trans (congrArg (g.app n) (h a))⟩, p.2⟩, p.1.1.1), rfl⟩,
      Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun a =>
        Subtype.ext (Prod.ext rfl (h a).symm))))⟩

open Limits in
/-- The tuples with given labels of a pullback, as a pullback over the new base. -/
theorem exists_isIso_pullback_labelledPart :
    ∃ ψ : (Limits.pullback (labelledPartImage hc f j) g : SSet.{u}) ⟶
        (labelledPart e (toBase f g) (familyLabel c f g) (fun φ w => hc φ w.1.1) j : SSet.{u}),
      IsIso ψ ∧ ψ ≫ labelledPartImage (c := familyLabel c f g) (fun φ w => hc φ w.1.1) (toBase f g) j =
        Limits.pullback.snd _ _ := by
  have := isIso_labelledPartBaseChange hc f g j
  let i := (MappingFamily.isPullback_toFamily_toBase (labelledPartImage hc f j) g).isoPullback
  refine ⟨i.inv ≫ labelledPartBaseChange hc f g j, inferInstance, ?_⟩
  rw [Category.assoc, show labelledPartBaseChange hc f g j ≫
    labelledPartImage (c := familyLabel c f g) (fun φ w => hc φ w.1.1) (toBase f g) j =
      toBase (labelledPartImage hc f j) g from rfl, IsPullback.isoPullback_inv_snd]

end DerivedGeometry
