import Canon.CategoryTheory.Monoidal.AlgebraObject.Braided

universe v u w

open CategoryTheory MonoidalCategory

namespace CategoryTheory.BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of left duals is the mate of the braiding: on `(V ⊗ W) ⊗ (ᘁV ⊗ ᘁW)`, the
braiding `c_{ᘁV,ᘁW}` followed by the evaluation of `V ⊗ W` against `ᘁW ⊗ ᘁV` equals the braiding
`c_{V,W}` followed by the evaluation of `W ⊗ V` against `ᘁV ⊗ ᘁW`. In both composites the arc
of `V` passes on the same side of the arc of `W`. -/
theorem braiding_leftDual_mate (V W : C) [HasLeftDual V] [HasLeftDual W] :
    (V ⊗ W) ◁ (β_ (ᘁV) (ᘁW)).hom ≫ ε_ ((ᘁW) ⊗ (ᘁV)) (V ⊗ W) =
      (β_ V W).hom ▷ ((ᘁV) ⊗ (ᘁW)) ≫ ε_ ((ᘁV) ⊗ (ᘁW)) (W ⊗ V) := by
  have hL : (α_ V (ᘁV) (W ⊗ (ᘁW))).hom ≫ V ◁ (α_ (ᘁV) W (ᘁW)).inv ≫
      V ◁ (β_ (ᘁV) W).hom ▷ (ᘁW) ≫ V ◁ (α_ W (ᘁV) (ᘁW)).hom ≫ (α_ V W ((ᘁV) ⊗ (ᘁW))).inv ≫
      (V ⊗ W) ◁ (β_ (ᘁV) (ᘁW)).hom ≫ ε_ ((ᘁW) ⊗ (ᘁV)) (V ⊗ W) =
        (ε_ (ᘁV) V ⊗ₘ ε_ (ᘁW) W) ≫ (λ_ (𝟙_ C)).hom := by
    calc _ = 𝟙 _ ⊗≫ V ◁ ((β_ (ᘁV) (W ⊗ (ᘁW))).hom ≫ ε_ (ᘁW) W ▷ (ᘁV)) ⊗≫ ε_ (ᘁV) V := by
            rw [braiding_tensor_right_hom]; erw [ExactPairing.tensor_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ V ◁ ((ᘁV) ◁ ε_ (ᘁW) W ≫ (β_ (ᘁV) (𝟙_ C)).hom) ⊗≫ ε_ (ᘁV) V := by
            rw [braiding_naturality_right]
      _ = _ := by
            rw [braiding_tensorUnit_right, tensorHom_def']; monoidal
  have hR : (α_ V (ᘁV) (W ⊗ (ᘁW))).hom ≫ V ◁ (α_ (ᘁV) W (ᘁW)).inv ≫
      V ◁ (β_ (ᘁV) W).hom ▷ (ᘁW) ≫ V ◁ (α_ W (ᘁV) (ᘁW)).hom ≫ (α_ V W ((ᘁV) ⊗ (ᘁW))).inv ≫
      (β_ V W).hom ▷ ((ᘁV) ⊗ (ᘁW)) ≫ ε_ ((ᘁV) ⊗ (ᘁW)) (W ⊗ V) =
        (ε_ (ᘁV) V ⊗ₘ ε_ (ᘁW) W) ≫ (λ_ (𝟙_ C)).hom := by
    symm
    calc _ = 𝟙 _ ⊗≫ (ε_ (ᘁV : C) V ▷ W ≫ (β_ (𝟙_ C) W).hom) ▷ (ᘁW : C) ⊗≫ ε_ (ᘁW : C) W := by
            rw [braiding_tensorUnit_left, tensorHom_def]; monoidal
      _ = 𝟙 _ ⊗≫ ((β_ (V ⊗ (ᘁV : C)) W).hom ≫ W ◁ ε_ (ᘁV : C) V) ▷ (ᘁW : C) ⊗≫
            ε_ (ᘁW : C) W := by
            rw [braiding_naturality_left]
      _ = _ := by
            rw [braiding_tensor_left_hom]; erw [ExactPairing.tensor_evaluation]; monoidal
  rw [← cancel_epi ((α_ V (ᘁV) (W ⊗ (ᘁW))).hom ≫ V ◁ (α_ (ᘁV) W (ᘁW)).inv ≫
    V ◁ (β_ (ᘁV) W).hom ▷ (ᘁW) ≫ V ◁ (α_ W (ᘁV) (ᘁW)).hom ≫ (α_ V W ((ᘁV) ⊗ (ᘁW))).inv)]
  simp only [Category.assoc]
  rw [hL, hR]

section CoRMatrix

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {k : Type w} [CommRing k] (F : C ⥤ ModuleCat.{w} k) [F.Monoidal]

/-- The generator formula of the co-R-matrix with the braiding of the objects: `coRGen F V W` is
the composite that brings `F V` next to `F W` and `F ᘁV` next to `F ᘁW`, applies `F` to the
braiding `c_{V,W}` and then to the evaluation of `W ⊗ V` against `ᘁV ⊗ ᘁW`. This is a rewriting
of the definition by `braiding_leftDual_mate` and the naturality of `μ`; it assumes nothing of
`F` beyond being monoidal. -/
theorem LyubashenkoCoend.coRGen_eq_braiding_left (V W : C) [HasLeftDual V] [HasLeftDual W] :
    LyubashenkoCoend.coRGen F V W =
      (δ F V (ᘁV) ⊗ₘ δ F W (ᘁW)) ≫ tensorμ (F.obj V) (F.obj (ᘁV)) (F.obj W) (F.obj (ᘁW)) ≫
        (μ F V W ⊗ₘ μ F (ᘁV) (ᘁW)) ≫ μ F (V ⊗ W) ((ᘁV) ⊗ (ᘁW)) ≫
        F.map ((β_ V W).hom ▷ ((ᘁV) ⊗ (ᘁW)) ≫ ε_ ((ᘁV) ⊗ (ᘁW)) (W ⊗ V)) ≫ η F := by
  unfold LyubashenkoCoend.coRGen
  rw [← braiding_leftDual_mate, Functor.map_comp, μ_natural_right_assoc, Category.assoc]

end CoRMatrix

end CategoryTheory.BraidedCategory
