/-
Functors on surfaces with values in sets, from properties of surfaces.
-/
import Canon.InfinityCat.Models.TruthValuesToTypes
import Canon.Lemmas.FactorizationHomology.SurfaceDisksOver
import Canon.Lemmas.FactorizationHomology.SurfaceSmall
import Canon.Lemmas.InfinityCat.NerveColimitUnique

/-!
# Functors on surfaces with values in sets

A property `P` of surfaces inherited along morphisms gives a functor from the ∞-category of
surfaces to sets, under disjoint union, a target that is not a poset: it sends a surface `M`
to the set of the booleans `x` with `x = true → P M`, which has the one point `false` and, when
`M` has the property, the second point `true`.  If no disjoint union of model disks has the
property and a surface `M` has it, this functor is constant on the disks over `M`, at a set
with one point, while its value at `M` has two points: it is not a left Kan extension of its
restriction to disks.

## Main definitions and results

* `FactorizationHomology.Mfld2Op.setOfInvariant P hP`: the functor.
* `FactorizationHomology.Mfld2Op.setOfInvariant_app_pt`: its value at a surface.
* `FactorizationHomology.Mfld2Op.underlyingMap_setOfInvariant`: between the underlying
  ∞-categories it is the functor of the property, with values in truth values, followed by the
  functor from truth values to sets.
* `FactorizationHomology.isLeftKanExtendedFromDisk2_setOfInvariant_const`,
  `FactorizationHomology.not_isLeftKanExtendedFromDisk2_setOfInvariant`: when it is, and when
  it is not, a left Kan extension of its restriction to disks.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {s : Bool}

section Sets

variable (P : Surface.{0} s → Prop) (hP : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → P M → P N)

/-- The functor from the ∞-category of surfaces to sets, under disjoint union, given by a
property `P` of surfaces that is inherited along morphisms: it sends a surface `M` to the set
of the booleans `x` with `x = true → P M`, which has the one point `false` and, when `M` has
the property, the second point `true`, and a morphism to the inclusion. -/
noncomputable def Mfld2Op.setOfInvariant : (Mfld2Op.{0} s).1 ⟶ nerve TypeFam :=
  Mfld2Op.ofInvariant P hP ≫ nerveMap PropFam.toTypeFam

/-- The functor with values in sets of a property lies over the nerve of pointed finite
sets. -/
theorem Mfld2Op.setOfInvariant_comp_proj :
    Mfld2Op.setOfInvariant P hP ≫ TypeFam.proj = (Mfld2Op s).2 :=
  rfl

/-- The functor with values in sets of a property `P` sends a surface `M` to the set of the
booleans `x` with `x = true → P M`. -/
theorem Mfld2Op.setOfInvariant_app_pt (M : Surface.{0} s) :
    (Mfld2Op.setOfInvariant P hP).app _ (Mfld2Op.pt M) =
      (nerveMap TypeFam.single).app (op ⦋0⦌) (nerveEquiv.symm {x : Bool // x = true → P M}) :=
  (congrArg ((nerveMap PropFam.toTypeFam).app _) (Mfld2Op.ofInvariant_app_pt P hP M)).trans
    (ComposableArrows.ext₀ rfl)

/-- The functor with values in sets of a property is, between the underlying ∞-categories, the
functor of the property followed by the functor from truth values to sets. -/
theorem Mfld2Op.underlyingMap_setOfInvariant :
    underlyingMap (Mfld2Op.setOfInvariant P hP) (Mfld2Op.setOfInvariant_comp_proj P hP) =
      Mfld2Op.underlyingOfInvariant P hP ≫
        underlyingMap (nerveMap PropFam.toTypeFam) PropFam.nerveMap_toTypeFam_comp_proj := by
  rw [← cancel_mono (underlying TypeFam.proj).ι, Category.assoc, underlyingMap_ι, underlyingMap_ι]
  unfold Mfld2Op.underlyingOfInvariant Mfld2Op.setOfInvariant
  rw [underlyingMap_ι_assoc]

/-- Example.  The functor with values in sets of a property that does not depend on the
surface, which is constant at a set with one point or at a set with two points, is a left Kan
extension of its restriction to disks. -/
theorem isLeftKanExtendedFromDisk2_setOfInvariant_const (b : Bool) (c : Prop) :
    IsLeftKanExtendedFromDisk2.{0, v} s b TypeFam.proj
      (Mfld2Op.setOfInvariant (fun _ : Surface.{0} s => c) fun _ _ _ h => h) := by
  refine isLeftKanExtendedFromDisk2_of_underlyingMap_eq_const TypeFam.underlyingIso b _
    (Mfld2Op.setOfInvariant_comp_proj _ _)
    ((underlyingMap (nerveMap PropFam.toTypeFam) PropFam.nerveMap_toTypeFam_comp_proj).app _
      ((Mfld2Op.underlyingOfInvariant (fun _ : Surface.{0} s => c) fun _ _ _ h => h).app _
        (Mfld2Op.vertex (Surface.plane.{0} s)))) ?_
  rw [Mfld2Op.underlyingMap_setOfInvariant, ← const_comp]
  congr 1
  refine PropFam.hom_ext fun v => ?_
  obtain ⟨N, hN⟩ := Mfld2Op.exists_eq_pt v
  rw [const_app_vertex, Mfld2Op.val_underlyingOfInvariant_app _ _ v N hN,
    Mfld2Op.val_underlyingOfInvariant_app _ _ _ (Surface.plane.{0} s) rfl]

/-- Non-example.  Let `P` be a property of surfaces, inherited along morphisms, that no
disjoint union of model disks of the kind `b` has and that a surface `M` with a small set of
points has.  Then the functor with values in sets of `P` is not a left Kan extension of its
restriction to disks: on the disks over `M` it is constant at a set with one point, so the
colimit over the disks over `M` has one point, while the value at `M` has two points. -/
theorem not_isLeftKanExtendedFromDisk2_setOfInvariant (b : Bool)
    (hd : ∀ N : Surface.{0} s, N.IsDiskUnion b → ¬ P N) (M : Surface.{0} s) [Small.{v} M]
    (hM : P M) :
    ¬ IsLeftKanExtendedFromDisk2.{0, v} s b TypeFam.proj (Mfld2Op.setOfInvariant P hP) := by
  intro H
  have hA : ∀ (Q : Surface.{0} s → Prop) (hQ : ∀ ⦃M N : Surface.{0} s⦄, (M ⟶ N) → Q M → Q N),
      (∀ N : Surface.{0} s, N.IsDiskUnion b → ¬ Q N) →
      ι₀ ≫ (subcomplexOverCocone (Mfld2Op.{0} s).2 (Disk2Op.{0} s b) (Mfld2Op.vertex M) ≫
          underlyingMap (Mfld2Op.setOfInvariant Q hQ) (Mfld2Op.setOfInvariant_comp_proj Q hQ)) ≫
            (underlying TypeFam.proj).ι =
        (Disk2Op.{0} s b).fromPreimage (altSliceOver.forget (yonedaEquiv.symm (Mfld2Op.vertex M)) ≫
          (underlying (Mfld2Op.{0} s).2).ι) ≫ ((Disk2Op s b).ι ≫
            Mfld2Op.setOfInvariant (fun _ : Surface.{0} s => False) fun _ _ _ h => h) := by
    intro Q hQ hQd
    refine ι₀_subcomplexOverCocone_comp _ ?_
    have e1 := preimage_ι_comp_underlyingOfInvariant (fun _ : Surface.{0} s => False)
      (fun _ _ _ h => h) b Q hQ (fun N hN => ⟨fun h => hQd N hN h, False.elim⟩)
    rw [Mfld2Op.underlyingMap_setOfInvariant, Category.assoc, underlyingMap_ι,
      ← Category.assoc (Mfld2Op.underlyingOfInvariant Q hQ), ← Category.assoc, e1]
    rfl
  have hp : ι₀ ≫ (subcomplexOverCocone (Mfld2Op.{0} s).2 (Disk2Op.{0} s b) (Mfld2Op.vertex M) ≫
        underlyingMap (Mfld2Op.setOfInvariant P hP) (Mfld2Op.setOfInvariant_comp_proj P hP)) ≫
          TypeFam.underlyingIso.inv =
      ι₀ ≫ (subcomplexOverCocone (Mfld2Op.{0} s).2 (Disk2Op.{0} s b) (Mfld2Op.vertex M) ≫
        underlyingMap (Mfld2Op.setOfInvariant (fun _ : Surface.{0} s => False) fun _ _ _ h => h)
          (Mfld2Op.setOfInvariant_comp_proj _ _)) ≫ TypeFam.underlyingIso.inv := by
    have h3 : (ι₀ ≫ subcomplexOverCocone (Mfld2Op.{0} s).2 (Disk2Op.{0} s b) (Mfld2Op.vertex M) ≫
          underlyingMap (Mfld2Op.setOfInvariant P hP) (Mfld2Op.setOfInvariant_comp_proj P hP)) ≫
            (underlying TypeFam.proj).ι =
        (ι₀ ≫ subcomplexOverCocone (Mfld2Op.{0} s).2 (Disk2Op.{0} s b) (Mfld2Op.vertex M) ≫
          underlyingMap (Mfld2Op.setOfInvariant (fun _ : Surface.{0} s => False)
            fun _ _ _ h => h) (Mfld2Op.setOfInvariant_comp_proj _ _)) ≫
              (underlying TypeFam.proj).ι :=
      (Category.assoc _ _ _).trans (((hA P hP hd).trans
        (hA (fun _ : Surface.{0} s => False) (fun _ _ _ h => h) fun _ _ h => h).symm).trans
          (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ TypeFam.underlyingIso.inv) ((cancel_mono _).1 h3)).trans
        (Category.assoc _ _ _))
  have h1 := (isColimitCocone_comp_iso_iff TypeFam.underlyingIso.inv _ _).2
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ _
      (Mfld2Op.setOfInvariant_comp_proj P hP)).2 (H M inferInstance))
  have h0 := (isColimitCocone_comp_iso_iff TypeFam.underlyingIso.inv _ _).2
    ((isColimitCocone_subcomplexOverCocone_underlyingMap_iff _ _
      (Mfld2Op.setOfInvariant_comp_proj _ _)).2
        (isLeftKanExtendedFromDisk2_setOfInvariant_const.{v} (s := s) b False M inferInstance))
  rw [TypeFam.underlyingIso_inv_app_eq (d := op ⦋0⦌) _
    (nerveEquiv.symm {x : Bool // x = true → P M} : (nerve Type) _⦋0⦌)
    (Mfld2Op.setOfInvariant_app_pt P hP M)] at h1
  rw [TypeFam.underlyingIso_inv_app_eq (d := op ⦋0⦌) _
    (nerveEquiv.symm {x : Bool // x = true → False} : (nerve Type) _⦋0⦌)
    (Mfld2Op.setOfInvariant_app_pt _ _ M)] at h0
  obtain ⟨i⟩ := IsColimitCocone.nonempty_iso_of_nerve.{0, 1} h0 h1 hp
  have hsub : ∀ z z' : {x : Bool // x = true → False}, z = z' := fun z z' =>
    Subtype.ext ((Bool.eq_false_iff.2 fun h => z.2 h).trans
      (Bool.eq_false_iff.2 fun h => z'.2 h).symm)
  have h2 : (⟨true, fun _ => hM⟩ : {x : Bool // x = true → P M}) =
      ⟨false, fun h => absurd h (by decide)⟩ := i.toEquiv.symm.injective (hsub _ _)
  exact Bool.noConfusion (congrArg Subtype.val h2)

end Sets

end FactorizationHomology
