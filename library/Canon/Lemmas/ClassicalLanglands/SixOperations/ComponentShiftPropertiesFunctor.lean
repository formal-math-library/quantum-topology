import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties

/-!
# Functors commuting with componentwise shifts

Let the parts `W i` of one space lie over parts `V (σ i)` of another, and let a functor between
their derived categories of modules commute with shifts and send an object living on `W i` to one
living on `V (σ i)`. Then it carries the componentwise shift by `d ∘ σ` to that by `d`; a
contravariant one carries it to that by `-d`.

## Main definitions

* `ClassicalLanglands.componentShiftCompIso`: for covariant functors, such as direct and inverse
  images.
* `ClassicalLanglands.componentShiftCompIsoOp`: for contravariant functors, such as duality.
-/

universe w w' w₂ w₂' u t t'

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X]
  {ι : Type t} {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥)
  (hcov : ⨆ i, W i = ⊤)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [∀ i, HasDerivedCategory.{w'} (SheafOfModules.{u} (restrictSheafRing (W i) R))]
  {Y : TopCat.{u}} {R' : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} [CompactSpace Y]
  {κ : Type t'} {V : κ → Opens Y} (hdisj' : Pairwise fun i j => V i ⊓ V j = ⊥)
  (hcov' : ⨆ i, V i = ⊤)
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} R')]
  [∀ i, HasDerivedCategory.{w₂'} (SheafOfModules.{u} (restrictSheafRing (V i) R'))]

/-- An object extended from one part vanishes on the others. -/
lemma isZero_restrict_partExtension (i j : {i // W i ≠ ⊥})
    (h : i ≠ j) (N : DerivedCategory (SheafOfModules.{u} (restrictSheafRing (W i.1) R))) :
    haveI := finite_nonempty_of_cover hdisj hcov
    IsZero ((restrictModules (W j.1) R).mapDerivedCategory.obj
      ((partExtension (W := fun i : {i // W i ≠ ⊥} => W i.1) (R := R)
        (fun _ _ h => hdisj fun e => h (Subtype.ext e)) (iSup_nonempty_parts hcov) i).obj N)) :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (nonemptyPartsSplitFamily (R := R) hdisj hcov).isZero i j h N

/-- An object extended from one part vanishes on every other part, empty or not. -/
lemma isZero_restrict_partExtension' (i : {i // W i ≠ ⊥}) (j : ι) (h : i.1 ≠ j)
    (N : DerivedCategory (SheafOfModules.{u} (restrictSheafRing (W i.1) R))) :
    haveI := finite_nonempty_of_cover hdisj hcov
    IsZero ((restrictModules (W j) R).mapDerivedCategory.obj
      ((partExtension (W := fun i : {i // W i ≠ ⊥} => W i.1) (R := R)
        (fun _ _ h => hdisj fun e => h (Subtype.ext e)) (iSup_nonempty_parts hcov) i).obj N)) := by
  by_cases hj : W j = ⊥
  · exact isZero_derived_restrictSheafRing_of_eq_bot hj _
  · exact isZero_restrict_partExtension hdisj hcov i ⟨j, hj⟩
      (fun e => h (congrArg Subtype.val e)) N

variable (σ : ι → κ) {d : ι → ℤ} {d' : κ → ℤ}

/-- **A functor respecting the parts commutes with componentwise shifts.** -/
def componentShiftCompIso
    (F : DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} R'))
    [F.Additive] [F.CommShift ℤ] (hd : ∀ i, W i ≠ ⊥ → d i = d' (σ i))
    (hF : ∀ (i : ι) (m : κ), σ i ≠ m → ∀ A : DerivedCategory (SheafOfModules.{u} R),
      (∀ j, i ≠ j → IsZero ((restrictModules (W j) R).mapDerivedCategory.obj A)) →
      IsZero ((restrictModules (V m) R').mapDerivedCategory.obj (F.obj A))) :
    componentShift R hdisj hcov d ⋙ F ≅ F ⋙ componentShift R' hdisj' hcov' d' :=
  haveI := finite_nonempty_of_cover hdisj hcov
  haveI := finite_nonempty_of_cover hdisj' hcov'
  (nonemptyPartsSplitFamily (R := R') hdisj' hcov').natIso fun m =>
    Functor.associator _ _ _ ≪≫
      (nonemptyPartsSplitFamily (R := R) hdisj hcov).whiskerIsoOfParts
        (F := F ⋙ (restrictModules (V m.1) R').mapDerivedCategory) (s := {i | σ i.1 = m.1})
        (fun i hi N => hF i.1 m.1 hi _ fun j hj => isZero_restrict_partExtension' hdisj hcov i j hj N)
        (Φ' := shiftFunctor _ (d' m.1))
        (fun i hi => componentShiftRestrictIso hdisj hcov d i.1 le_rfl ≪≫
          eqToIso (by rw [hd i.1 i.2, show σ i.1 = m.1 from hi]) ≪≫
          ((restrictModules (W i.1) R).mapDerivedCategory.commShiftIso (d' m.1)).symm) ≪≫
      (F ⋙ (restrictModules (V m.1) R').mapDerivedCategory).commShiftIso (d' m.1) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (componentShiftRestrictIso hdisj' hcov' d' m.1 le_rfl).symm ≪≫
      (Functor.associator _ _ _).symm

/-- **A contravariant functor respecting the parts turns componentwise shifts round.** -/
def componentShiftCompIsoOp
    (F : (DerivedCategory (SheafOfModules.{u} R))ᵒᵖ ⥤ DerivedCategory (SheafOfModules.{u} R'))
    [F.Additive]
    (hshift : ∀ c : ℤ, (shiftFunctor (DerivedCategory (SheafOfModules.{u} R)) c).op ⋙ F ≅
      F ⋙ shiftFunctor _ (-c))
    (hd : ∀ i, W i ≠ ⊥ → d i = d' (σ i))
    (hF : ∀ (i : ι) (m : κ), σ i ≠ m → ∀ A : DerivedCategory (SheafOfModules.{u} R),
      (∀ j, i ≠ j → IsZero ((restrictModules (W j) R).mapDerivedCategory.obj A)) →
      IsZero ((restrictModules (V m) R').mapDerivedCategory.obj (F.obj (op A)))) :
    (componentShift R hdisj hcov d).op ⋙ F ≅ F ⋙ componentShift R' hdisj' hcov' (-d') :=
  haveI := finite_nonempty_of_cover hdisj hcov
  haveI := finite_nonempty_of_cover hdisj' hcov'
  (nonemptyPartsSplitFamily (R := R') hdisj' hcov').natIso fun m =>
    Functor.associator _ _ _ ≪≫
      (nonemptyPartsSplitFamily (R := R) hdisj hcov).whiskerIsoOfPartsOp
        (F := F ⋙ (restrictModules (V m.1) R').mapDerivedCategory) (s := {i | σ i.1 = m.1})
        (fun i hi N => hF i.1 m.1 hi _ fun j hj => isZero_restrict_partExtension' hdisj hcov i j hj N)
        (Φ' := shiftFunctor _ (d' m.1))
        (fun i hi => componentShiftRestrictIso hdisj hcov d i.1 le_rfl ≪≫
          eqToIso (by rw [hd i.1 i.2, show σ i.1 = m.1 from hi]) ≪≫
          ((restrictModules (W i.1) R).mapDerivedCategory.commShiftIso (d' m.1)).symm) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (hshift (d' m.1)) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((restrictModules (V m.1) R').mapDerivedCategory.commShiftIso (-d' m.1) ≪≫
          (componentShiftRestrictIso hdisj' hcov' (-d') m.1 le_rfl).symm) ≪≫
      (Functor.associator _ _ _).symm

end ClassicalLanglands
