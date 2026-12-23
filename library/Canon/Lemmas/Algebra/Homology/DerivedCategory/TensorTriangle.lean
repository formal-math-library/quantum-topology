import Canon.Lemmas.Algebra.Homology.DerivedCategory.TensorDual
import Canon.Lemmas.CategoryTheory.Triangulated.Exact

/-!
# Tensor products of distinguished triangles

The tensor product of a distinguished triangle in the derived category of an abelian category with a
fixed object is distinguished, for some connecting morphism.

## Main results

* `DerivedTensor.isTriangleExact_tensorRight`: the tensor product with a fixed object is exact.
-/

universe w v u

open CategoryTheory Limits Pretriangulated MonoidalCategory DerivedCategory

namespace DerivedCategory

variable {C C' : Type*} [Category* C] [Category* C'] [Abelian C] [Abelian C']
  [HasDerivedCategory C] [HasDerivedCategory C']

/-- A functor of derived categories is exact if it comes from a functor of complexes which takes
degreewise split sequences to short exact ones. -/
theorem isTriangleExact_of_iso {H : CochainComplex C ℤ ⥤ CochainComplex C' ℤ}
    [H.PreservesZeroMorphisms] (hH : ∀ S : ShortComplex (CochainComplex C ℤ),
      (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.map H).ShortExact)
    (D : DerivedCategory C ⥤ DerivedCategory C') [D.Additive] (e : Q ⋙ D ≅ H ⋙ Q) :
    D.IsTriangleExact where
  exists_distinguished T hT := by
    obtain ⟨K, L, φ, ⟨ι⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
    let ε : T ≅ Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ).rotate :=
      ((invRotCompRot (C := DerivedCategory C)).app T).symm ≪≫
        (rotate (DerivedCategory C)).mapIso ι ≪≫ Q.mapTriangleRotateIso.app _
    let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
    have hS := hH S (CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ)
    let a {X : DerivedCategory C} {K : CochainComplex C ℤ} (u : X ≅ Q.obj K) :
        D.obj X ≅ Q.obj (H.obj K) := D.mapIso u ≪≫ e.app K
    have ha {X Y : DerivedCategory C} {K L : CochainComplex C ℤ} (u : X ≅ Q.obj K)
        (v : Y ≅ Q.obj L) (f : X ⟶ Y) (g : K ⟶ L) (h : f ≫ v.hom = u.hom ≫ Q.map g) :
        D.map f ≫ (a v).hom = (a u).hom ≫ Q.map (H.map g) := by
      change D.map f ≫ D.map v.hom ≫ e.hom.app L = (D.map u.hom ≫ e.hom.app K) ≫ Q.map (H.map g)
      rw [← D.map_comp_assoc, h, D.map_comp, Category.assoc, Category.assoc]
      exact congrArg _ (e.hom.naturality g)
    let a₁ := a (K := S.X₁) (Triangle.π₁.mapIso ε)
    let a₂ := a (K := S.X₂) (Triangle.π₂.mapIso ε)
    let a₃ := a (K := S.X₃) (Triangle.π₃.mapIso ε)
    exact ⟨a₃.hom ≫ triangleOfSESδ hS ≫ (shiftFunctor _ (1 : ℤ)).map a₁.inv,
      isomorphic_distinguished _ (triangleOfSES_distinguished hS) _ (Triangle.isoMk _ _ a₁ a₂ a₃
        (ha _ _ _ S.f ε.hom.comm₁) (ha _ _ _ S.g ε.hom.comm₂) ((Category.assoc _ _ _).trans
          (congrArg _ ((Category.assoc _ _ _).trans ((congrArg _
            ((shiftFunctor _ (1 : ℤ)).mapIso a₁).inv_hom_id).trans (Category.comp_id _))))))⟩

end DerivedCategory

namespace DerivedTensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [HasColimitsOfSize.{0, 0} C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} ((curriedTensor C).obj X)]
  [(HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsMonoidal] [HasDerivedCategory.{w} C]

attribute [local instance] complexMonoidal complexSymmetric monoidalCategory symmetricCategory
  braidedQ

/-- Tensor products with a fixed object are exact functors of derived categories. -/
theorem isTriangleExact_tensorRight (N : DerivedCategory C) : (tensorRight N).IsTriangleExact := by
  have (X : C) : PreservesColimitsOfSize.{0, 0} ((curriedTensor C).flip.obj X) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  have := monoidalPreadditive (C := C)
  exact isTriangleExact_of_iso
    (fun _ σ ↦ CochainComplex.shortExact_tensorRight σ (Q.objPreimage N)) _
    (Functor.isoWhiskerLeft Q ((tensoringRight _).mapIso (Q.objObjPreimageIso N).symm) ≪≫
      Functor.Monoidal.commTensorRight Q (Q.objPreimage N))

end DerivedTensor
