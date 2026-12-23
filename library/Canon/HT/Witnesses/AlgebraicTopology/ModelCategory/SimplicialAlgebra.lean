import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra
import Canon.AlgebraicTopology.ModelCategory.SimplicialAlgebra.Sanity
import Mathlib.AlgebraicTopology.ExtraDegeneracy

universe u

open CategoryTheory Opposite Simplicial HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.SimplicialAlgebra

/-- The map of an augmented simplicial object to its constant target, as a map of
augmented simplicial objects. -/
@[simps]
def toConst {C : Type*} [Category* C] (X : SimplicialObject.Augmented C) :
    X ⟶ SimplicialObject.Augmented.const.obj X.right where
  left := X.hom
  right := 𝟙 _

/-- If an augmented simplicial `A`-module has an extra degeneracy, its augmentation
`X• → X₋₁` (to the constant simplicial module) is a quasi-isomorphism of alternating face map
complexes. -/
theorem quasiIso_hom_of_extraDegeneracy {A : Type u} [CommRing A]
    (X : SimplicialObject.Augmented (ModuleCat.{u} A))
    (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map X.hom) := by
  let e := AlgebraicTopology.AlternatingFaceMapComplex.ε (C := ModuleCat.{u} A)
  have hX : QuasiIso (e.app X) := HomotopyEquiv.quasiIso_hom ed.homotopyEquiv
  have hc : QuasiIso (e.app (SimplicialObject.Augmented.const.obj X.right)) :=
    HomotopyEquiv.quasiIso_hom
      (SimplicialObject.Augmented.ExtraDegeneracy.const X.right).homotopyEquiv
  have hnat := e.naturality (toConst X)
  have hcomp : (AlgebraicTopology.alternatingFaceMapComplex _).map X.hom ≫
      e.app (SimplicialObject.Augmented.const.obj X.right) = e.app X := by
    refine hnat.trans ?_
    change e.app X ≫ (ChainComplex.single₀ _).map (𝟙 X.right) = _
    exact (congrArg (e.app X ≫ ·) ((ChainComplex.single₀ _).map_id X.right)).trans
      (Category.comp_id _)
  rw [← hcomp] at hX
  exact quasiIso_of_comp_right (hφ := hc) (hφφ' := hX) _ _

/-- The augmented simplicial `A`-algebra `A⟨Cₙ⟩ → A⟨X⟩`, the free algebras on the
augmented Čech nerve `Cₙ = Y ×_X ⋯ ×_X Y` (`n + 1` factors) of a map of types `p : Y → X`. -/
noncomputable def freeCech (A : Type u) [CommRing A] {Y X : Type u} (p : Y ⟶ X) :
    SimplicialObject.Augmented (AlgCat.{u} A) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj (AlgCat.free.{u} A)).obj
    (Arrow.mk p).augmentedCechNerve

open AlgCat.modelCategoryQuillen in
/-- For a split surjection of types `p : Y → X` (section `s`), the free algebras on the
Čech nerve of `p` form a cofibrant resolution `A → A⟨C•⟩ → A⟨X⟩` of the constant simplicial
algebra `A⟨X⟩`: `A⟨Cₙ⟩` is free over `A` on `Cₙ`, the degeneracies send generators to
generators, and the underlying augmented simplicial `A`-module has the extra degeneracy induced
by `s`, so the augmentation is a quasi-isomorphism. -/
noncomputable def freeCechResolution (A : Type u) [CommRing A] {Y X : Type u} (p : Y ⟶ X)
    (s : X ⟶ Y) (hs : s ≫ p = 𝟙 X) :
    AlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (AlgCat.of A (FreeAlgebra A X))) where
  P := (freeCech A p).left
  π := (freeCech A p).hom
  cofibration_unit := ⟨MorphismProperty.le_retracts _ _ ⟨fun _ => Set.range (FreeAlgebra.ι A),
    fun n i y hy => by
      obtain ⟨c, rfl⟩ := hy
      exact ⟨(Arrow.mk p).augmentedCechNerve.left.σ i c,
        by
          show _ = FreeAlgebra.lift A (FreeAlgebra.ι A ∘ _) (FreeAlgebra.ι A c)
          rw [FreeAlgebra.lift_ι_apply]
          rfl⟩,
    fun _ => SimplicialObject.isFreeOn_freeAlgebra A _⟩⟩
  weakEquivalence_π := ⟨by
    let F := AlgCat.free.{u} A ⋙ forget₂ (AlgCat.{u} A) (ModuleCat.{u} A)
    let Z := ((SimplicialObject.Augmented.whiskering _ _).obj F).obj
      (Arrow.mk p).augmentedCechNerve
    have ed : SimplicialObject.Augmented.ExtraDegeneracy Z :=
      (Arrow.AugmentedCechNerve.extraDegeneracy (Arrow.mk p) ⟨s, hs⟩).map F
    have h := quasiIso_hom_of_extraDegeneracy Z ed
    have key : ((SimplicialObject.whiskering _ _).obj
        (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).map (freeCech A p).hom =
          Z.hom ≫ (Functor.constComp SimplexCategoryᵒᵖ (freeCech A p).right
            (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).inv := by
      rfl
    show QuasiIso ((AlgebraicTopology.alternatingFaceMapComplex _).map
      (((SimplicialObject.whiskering _ _).obj
        (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).map (freeCech A p).hom))
    let K := AlgebraicTopology.alternatingFaceMapComplex (ModuleCat.{u} A)
    let ι := (Functor.constComp SimplexCategoryᵒᵖ (freeCech A p).right
      (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).inv
    have e2 : K.map (((SimplicialObject.whiskering _ _).obj
        (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).map (freeCech A p).hom) =
          K.map Z.hom ≫ K.map ι :=
      (congrArg K.map key).trans (K.map_comp _ _)
    have hiso : QuasiIso (K.map ι) := HomotopyEquiv.quasiIso_hom
      (HomotopyEquiv.ofIso (K.mapIso (Functor.constComp SimplexCategoryᵒᵖ (freeCech A p).right
        (forget₂ (AlgCat.{u} A) (ModuleCat.{u} A))).symm))
    rw [e2]
    exact quasiIso_comp (hφ := h) (hφ' := hiso) _ _⟩

/-- A cofibrant resolution `ℤ → P• → ℤ⟨x⟩` of the constant simplicial algebra `ℤ⟨x⟩ = ℤ[x]` that
is neither constant nor the identity: `Pₙ = ℤ⟨Boolⁿ⁺¹⟩` is the free algebra on the `n`-simplices of
the Čech nerve of `Bool → Unit` (the `2ⁿ⁺¹` maps `Fin (n + 1) → Bool`), faces and degeneracies
induced by those of the nerve, every generator sent to `x`. The extra degeneracy comes from the
section `() ↦ true`. -/
noncomputable def intPolynomialCechResolution :
    AlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (AlgCat.of ℤ (FreeAlgebra ℤ Unit))) :=
  freeCechResolution ℤ (TypeCat.ofHom fun _ : Bool => ()) (TypeCat.ofHom fun _ => true) rfl

end HT.Witnesses.AlgebraicTopology.ModelCategory.SimplicialAlgebra
