import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveAdjunction
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedExactSquare
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FlatAdjunction
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionComplex
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RestrictionHom
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftProperties
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageRestrictionKInjective

/-!
# Derived homomorphisms out of a bimodule of varying degree

Derived homomorphisms out of a bimodule commute with restriction to opens. So if on each part of
a disjoint cover `RHom(T, -)` shifted by the number of that part is a derived tensor product, the
componentwise shift of `RHom(T, -)` is that derived tensor product on the whole space. This
reduces duals of transfer bimodules to constant dimensions.

## Main definitions

* `ClassicalLanglands.RelativeBimodule.derivedSheafHomRestrictIso`: locality of `RHom(T, -)`.
* `ClassicalLanglands.RelativeBimodule.minusDerivedSheafHomIsoOfParts`: gluing over the parts.
-/

universe w w' w₁ w₂ u t

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Restriction to an open keeps the objects bounded above. -/
theorem minus_restrictModules (D : Opens X) [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing D R))]
    {A : DerivedCategory (SheafOfModules.{u} R)}
    (hA : DerivedCategory.TStructure.t.minus A) :
    DerivedCategory.TStructure.t.minus ((restrictModules D R).mapDerivedCategory.obj A) := by
  obtain ⟨b, hb⟩ := hA
  refine ⟨b, (DerivedCategory.isLE_iff _ _).2 fun n hn => ?_⟩
  exact ((restrictModules D R).map_isZero
    (DerivedCategory.isZero_of_isLE A b n hn (hX := hb))).of_iso
      (((restrictModules D R).mapDerivedHomologyIso n).app A)

/-- An isomorphism of functors out of a full subcategory, at a functor with values in it. -/
def restrictedWhiskerIso {A : Type*} [Category A] {B : Type*} [Category B] {C : Type*} [Category C]
    (Q : ObjectProperty B) (F : A ⥤ B) (hF : ∀ a, Q (F.obj a)) {G H : B ⥤ C}
    (e : Q.ι ⋙ G ≅ Q.ι ⋙ H) : F ⋙ G ≅ F ⋙ H :=
  Functor.isoWhiskerLeft (Q.lift F hF) e

namespace RelativeBimodule

section Restriction

variable {Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  (T : RelativeBimodule f R.obj S.obj) {U : Opens X} {V : Opens Y}
  {g : (Opens.toTopCat X).obj U ⟶ (Opens.toTopCat Y).obj V}
  (w : g ≫ V.inclusion' = U.inclusion' ≫ f) (hUV : (Opens.map f).obj V ≤ U)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} S)]
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing U R))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing V S))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (restrictSheafRing U R))).IsLeftAdjoint]

/-- **Locality of derived homomorphisms**: `RHom(T, M)|V` is `RHom(T|U, M|U)` for `U = f⁻¹V`. -/
def derivedSheafHomRestrictIso :
    DerivedCategory.kInjectiveDerived T.sheafHom ⋙ (restrictModules V S).mapDerivedCategory ≅
      (restrictModules U R).mapDerivedCategory ⋙
        DerivedCategory.kInjectiveDerived (T.restrictSheafOpen w).sheafHom :=
  DerivedCategory.rightDerivedExactSquareIso (restrictModules U R)
    (T.sheafHomRestrictIso w hUV)
    (fun K => by
      have := SheafOfModules.isGrothendieckAbelian R
      obtain ⟨I, η, h⟩ :=
        CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
      exact ⟨I.obj K, η.app K, (h K).2.2.1, (h K).2.1⟩)
    fun I _ => isKInjective_restrictModules _ R I

end Restriction

section Parts

variable {R' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) R.obj R'.obj) {k : Type u} [Field k]
  (α : constRing X k ⟶ R.obj) (T' : RelativeBimodule (𝟙 X) R'.obj R.obj)
  {ι : Type t} {W : ι → Opens X} [CompactSpace X]
  (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ)
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [∀ i, HasDerivedCategory.{w₁} (SheafOfModules.{u} (restrictSheafRing (W i) R))]
  [∀ i, HasDerivedCategory.{w₂} (SheafOfModules.{u} (restrictSheafRing (W i) R'))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} R)).IsLeftAdjoint]
  [∀ i, (DerivedCategory.Qh
    (C := SheafOfModules.{u} (restrictSheafRing (W i) R))).IsLeftAdjoint]

/-- **Gluing `RHom(T, -)[d] ≅ T' ⊗^L -` over parts of different `d`.** -/
def minusDerivedSheafHomIsoOfParts
    (e : ∀ i, W i ≠ ⊥ →
      ((DerivedCategory.TStructure.t (C := SheafOfModules.{u} (restrictSheafRing (W i) R))).minus.ι ⋙
          DerivedCategory.kInjectiveDerived
            (T.restrictSheafOpen (id_comp_inclusion' (W i))).sheafHom ⋙ shiftFunctor _ (d i) ≅
        (DerivedCategory.TStructure.t (C := SheafOfModules.{u} (restrictSheafRing (W i) R))).minus.ι ⋙
          derivedTensor (restrictSheafScalar (W i) α)
            (T'.restrictSheafOpen (id_comp_inclusion' (W i))))) :
    (DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
        DerivedCategory.kInjectiveDerived T.sheafHom ⋙ componentShift R' hdisj hcov d ≅
      (DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙ derivedTensor α T' :=
  haveI := finite_nonempty_of_cover hdisj hcov
  (nonemptyPartsSplitFamily (R := R') hdisj hcov).natIso fun i =>
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (componentShiftRestrictIso hdisj hcov d i.1 le_rfl) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (T.derivedSheafHomRestrictIso (id_comp_inclusion' (W i.1))
            fun _ hx => hx) _ ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      restrictedWhiskerIso _ ((DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι ⋙
          (restrictModules (W i.1) R).mapDerivedCategory)
        (fun A => minus_restrictModules (W i.1) A.property) (e i.1 i.2) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.TStructure.t (C := SheafOfModules.{u} R)).minus.ι
        (derivedTensorRestrictIso (W i.1) α T' (id_comp_inclusion' (W i.1))).symm ≪≫
      (Functor.associator _ _ _).symm

end Parts

end RelativeBimodule

end ClassicalLanglands
