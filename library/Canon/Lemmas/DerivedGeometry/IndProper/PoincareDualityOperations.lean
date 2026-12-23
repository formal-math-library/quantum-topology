import Canon.Lemmas.ClassicalLanglands.SixOperations.Assembly
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDual
import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityProjection
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicAssembly
import Canon.Lemmas.DerivedGeometry.IndProper.DeRhamSymmetry
import Canon.Lemmas.DerivedGeometry.IndProper.PoincareDuality
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Symmetry of de Rham cohomology from duality along closed immersions and smooth maps

Over an algebraically closed field of characteristic zero duality commuting with direct images
along closed immersions and with inverse images along smooth maps of pure relative dimension
gives all the operations on holonomic complexes, hence Poincaré duality. So it gives the symmetry
of de Rham cohomology of smooth proper schemes over any field of characteristic zero.

## Main results

* `LanglandsStatement.finrank_ext_symm_of_duality`
* `LanglandsStatement.finrank_ext_symm`: the symmetry itself.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands DerivedCategory
  ClassicalLanglands.ProperComparison Opposite

universe u w

namespace LanglandsStatement

attribute [local instance] hasExt_differentialOperatorSheaf

variable {k K : Type u} [Field k] [CharZero k] [Field K] [CharZero K] [IsAlgClosed K]
  [Algebra k K]
  [∀ X : Over (Spec (CommRingCat.of K)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **De Rham cohomology of a smooth proper scheme is symmetric about its dimension**, given over
an algebraically closed extension of the ground field that duality commutes with direct images
along closed immersions and with inverse images along smooth maps of pure relative dimension. -/
theorem finrank_ext_symm_of_duality
    (closedDual : ∀ (P : HolonomicPreservation.{w} K)
      {X Y : SmoothVariety K} (g : X ⟶ Y),
      IsClosedImmersion (toSchemeHom g) →
      Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y))
    (smoothDual : ∀ {U V : SmoothVariety K} (f : U ⟶ V) (d : ℕ),
      SmoothOfRelativeDimension d (toSchemeHom f) →
      Nonempty ((holonomicComplexes V.obj).ι.op ⋙ duality V.obj ⋙ derivedInverseImage f.hom ≅
        (holonomicComplexes V.obj).ι.op ⋙ (derivedInverseImage f.hom).op ⋙ duality U.obj))
    (X : Over (Spec (CommRingCat.of k))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsProper X.hom] {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) i) =
      Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) j) := by
  have P := holonomicPreservation.{w} (k := K)
  have hcomm := fun X Y => P.nonempty_projectionDual X Y smoothDual
  have graphComp := fun {X Y Z : SmoothVariety K}
      (g : X ⟶ pullbackVariety (toPoint Y) (toPoint Z)) (hg : IsClosedImmersion (toSchemeHom g)) =>
    haveI := hg
    P.nonempty_holPush_comp g (pullbackSnd (toPoint Y) (toPoint Z))
  obtain ⟨I⟩ := nonempty_holonomicInputs P.exists_closedAdjunction (closedDual P)
    (P.nonempty_starAdjunction smoothDual (closedDual P) graphComp) graphComp hcomm
  refine finrank_ext_symm_of_extension (K := K) d (fun Z _ _ a b hab => ?_) h
  let V : SmoothVariety K :=
    ⟨Z, SmoothOfRelativeDimension.smooth d _, inferInstance, inferInstance⟩
  obtain ⟨e⟩ := smoothDual (toPoint V) d (inferInstanceAs (SmoothOfRelativeDimension d Z.hom))
  -- transported along `V.obj = Z`: the kernel would otherwise unfold both structure sheaves
  have key : ∀ W : Over (Spec (CommRingCat.of K)), W = Z →
      Module.finrank K (Abelian.Ext (structureModule W) (structureModule W) a) =
        Module.finrank K (Abelian.Ext (structureModule W) (structureModule W) b) →
      Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) a) =
        Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) b) := by
    rintro W rfl hW
    exact hW
  exact key V.obj rfl
    (finrank_ext_symm_of_operations I V d (I.nonempty_bang_iso_push_line hcomm) e.symm hab)

omit [∀ X : Over (Spec (CommRingCat.of K)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Field K] [CharZero K] [IsAlgClosed K] [Algebra k K] in
/-- **De Rham cohomology of a smooth proper scheme over a field of characteristic zero is
symmetric about its dimension.** -/
theorem finrank_ext_symm (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) i) =
      Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) j) := by
  -- the extension stays a variable, so that all its structure is that of one `Field` instance
  suffices key : ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L],
      Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) i) =
        Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) j) from
    key (AlgebraicClosure k)
  intro L _ _ _ _
  have := fun Z : Over (Spec (CommRingCat.of L)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  exact finrank_ext_symm_of_duality (K := L)
    (fun P {_ _} g hg => P.nonempty_holDual_comp_holPush_iso g hg)
    (fun {U V} f d hf =>
      have := hf
      nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension f.hom d) X d h

end LanglandsStatement

end
