import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Canon.TensorCat.SymmetricFrobenius

/-!
# Tensor products of Δ-separable symmetric Frobenius algebras

In a braided category the tensor product of two Frobenius algebras is one: the product crosses
the middle strands by the braiding, the coproduct by its inverse.  For a twist the tensor product
of Δ-separable symmetric algebras is Δ-separable symmetric, and a braided functor that preserves
the twists carries such algebras to such algebras.

* `DefectTQFT.prodFrobenius`: a pair of Frobenius objects in a product category.
* `DefectTQFT.tensorFrobenius`: the tensor product of two Frobenius objects.
* `DefectTQFT.tensorFrobenius_comul_mul`, `DefectTQFT.tensorFrobenius_pairing_symm`: it keeps
  Δ-separability and twisted symmetry.
* `DefectTQFT.isDeltaSeparableSymmetric_tensor`, `DefectTQFT.isDeltaSeparableSymmetric_map`: the
  same two facts for `TensorCat.IsDeltaSeparableSymmetric` and the pivotal structure of a twist.
* `DefectTQFT.map_comul_mul`, `DefectTQFT.map_pairing_symm`: so does a braided functor.
-/

universe v v' u u'

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

namespace DefectTQFT

section Product

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D]

/-- A pair of Frobenius objects is a Frobenius object of the product category. -/
abbrev prodFrobenius (A : C) (B : D) [FrobeniusObj A] [FrobeniusObj B] :
    FrobeniusObj ((A, B) : C × D) where
  one := (η[A], η[B])
  mul := (μ[A], μ[B])
  one_mul := Prod.ext (MonObj.one_mul A) (MonObj.one_mul B)
  mul_one := Prod.ext (MonObj.mul_one A) (MonObj.mul_one B)
  mul_assoc := Prod.ext (MonObj.mul_assoc A) (MonObj.mul_assoc B)
  counit := (ε[A], ε[B])
  comul := (Δ[A], Δ[B])
  counit_comul := Prod.ext (ComonObj.counit_comul A) (ComonObj.counit_comul B)
  comul_counit := Prod.ext (ComonObj.comul_counit A) (ComonObj.comul_counit B)
  comul_assoc := Prod.ext (ComonObj.comul_assoc A) (ComonObj.comul_assoc B)
  mul_comul := Prod.ext (FrobeniusObj.mul_comul A) (FrobeniusObj.mul_comul B)
  mul_comul' := Prod.ext (FrobeniusObj.mul_comul' A) (FrobeniusObj.mul_comul' B)

end Product

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The tensor product of two Frobenius objects of a braided category, as the image of the pair
under the tensor product functor. -/
abbrev tensorFrobenius (A B : C) [FrobeniusObj A] [FrobeniusObj B] : FrobeniusObj (A ⊗ B) :=
  letI := prodFrobenius A B
  (FrobeniusObj.map (tensor C) (A, B) : FrobeniusObj ((tensor C).obj (A, B)))

variable (A B : C) [FrobeniusObj A] [FrobeniusObj B]

/-- The product of the tensor Frobenius object crosses by the braiding. -/
theorem tensorFrobenius_mul :
    (tensorFrobenius A B).mul = tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) :=
  rfl

/-- The unit of the tensor Frobenius object is the tensor product of the units. -/
theorem tensorFrobenius_one :
    (tensorFrobenius A B).one = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[B]) :=
  rfl

/-- The coproduct of the tensor Frobenius object crosses by the inverse braiding. -/
theorem tensorFrobenius_comul :
    (tensorFrobenius A B).comul = (Δ[A] ⊗ₘ Δ[B]) ≫ tensorδ A B A B :=
  rfl

/-- The counit of the tensor Frobenius object is the tensor product of the counits. -/
theorem tensorFrobenius_counit :
    (tensorFrobenius A B).counit = (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom :=
  rfl

/-- The tensor product of Δ-separable algebras is Δ-separable. -/
theorem tensorFrobenius_comul_mul (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B) :
    (tensorFrobenius A B).comul ≫ (tensorFrobenius A B).mul = 𝟙 (A ⊗ B) := by
  change ((Δ[A] ⊗ₘ Δ[B]) ≫ tensorδ A B A B) ≫ tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) = _
  rw [Category.assoc, tensorδ_tensorμ_assoc, tensorHom_comp_tensorHom, hA, hB, id_tensorHom_id]

/-- A morphism `p : X ⊗ Y ⟶ 𝟙` under a strand: crossing the strand over both factors. -/
theorem braiding_pairing_slide {B X Y : C} (p : X ⊗ Y ⟶ 𝟙_ C) :
    (β_ B X).hom ▷ Y ≫ (α_ X B Y).hom ≫ X ◁ (β_ B Y).hom ≫ (α_ X Y B).inv ≫ p ▷ B ≫
        (λ_ B).hom =
      (α_ B X Y).hom ≫ B ◁ p ≫ (ρ_ B).hom := by
  have h := BraidedCategory.braiding_naturality_right B p
  rw [braiding_tensor_right_hom, braiding_tensorUnit_right] at h
  rw [← cancel_mono (λ_ B).inv, ← cancel_epi (α_ B X Y).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at h ⊢
  exact h.symm

/-- A morphism `p : X ⊗ Y ⟶ 𝟙` over a strand: crossing both factors over the strand. -/
theorem braiding_pairing_slide' {B X Y : C} (p : X ⊗ Y ⟶ 𝟙_ C) :
    X ◁ (β_ Y B).hom ≫ (α_ X B Y).inv ≫ (β_ X B).hom ▷ Y ≫ (α_ B X Y).hom ≫ B ◁ p ≫
        (ρ_ B).hom =
      (α_ X Y B).inv ≫ p ▷ B ≫ (λ_ B).hom := by
  have h := BraidedCategory.braiding_naturality_left p B
  rw [braiding_tensor_left_hom, braiding_tensorUnit_left] at h
  rw [← cancel_mono (ρ_ B).inv, ← cancel_epi (α_ X Y B).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h ⊢
  exact h.symm

/-- Two pairings on crossed strands, after the double braiding of the first pair of factors: the
nested pairing after one braiding. -/
theorem monodromy_tensorμ_pairings {A₁ B₁ A₂ B₂ : C} (p : A₁ ⊗ A₂ ⟶ 𝟙_ C)
    (q : B₁ ⊗ B₂ ⟶ 𝟙_ C) :
    ((β_ A₁ B₁).hom ≫ (β_ B₁ A₁).hom) ▷ (A₂ ⊗ B₂) ≫ tensorμ A₁ B₁ A₂ B₂ ≫ (p ⊗ₘ q) ≫
        (λ_ (𝟙_ C)).hom =
      (β_ A₁ B₁).hom ▷ (A₂ ⊗ B₂) ⊗≫ B₁ ◁ p ▷ B₂ ⊗≫ q := by
  calc _ = (β_ A₁ B₁).hom ▷ (A₂ ⊗ B₂) ⊗≫ ((β_ B₁ A₁).hom ▷ A₂ ≫ (α_ A₁ B₁ A₂).hom ≫
        A₁ ◁ (β_ B₁ A₂).hom ≫ (α_ A₁ A₂ B₁).inv) ▷ B₂ ⊗≫
          ((A₁ ⊗ A₂) ◁ q ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by
        rw [tensorHom_def' p q, tensorμ]; monoidal
    _ = (β_ A₁ B₁).hom ▷ (A₂ ⊗ B₂) ⊗≫ ((β_ B₁ A₁).hom ▷ A₂ ≫ (α_ A₁ B₁ A₂).hom ≫
        A₁ ◁ (β_ B₁ A₂).hom ≫ (α_ A₁ A₂ B₁).inv ≫ p ▷ B₁ ≫ (λ_ B₁).hom) ▷ B₂ ⊗≫ q := by
        rw [whisker_exchange]; monoidal
    _ = _ := by rw [braiding_pairing_slide]; monoidal

/-- The braiding followed by two nested pairings: two crossed pairings, each after the
braiding. -/
theorem braiding_nested_pairings {A₁ B₁ A₂ B₂ : C} (p : A₁ ⊗ A₂ ⟶ 𝟙_ C)
    (q : B₁ ⊗ B₂ ⟶ 𝟙_ C) :
    (β_ (A₂ ⊗ B₂) (A₁ ⊗ B₁)).hom ≫ ((β_ A₁ B₁).hom ▷ (A₂ ⊗ B₂) ⊗≫ B₁ ◁ p ▷ B₂ ⊗≫ q) =
      tensorμ A₂ B₂ A₁ B₁ ≫ (((β_ A₂ A₁).hom ≫ p) ⊗ₘ ((β_ B₂ B₁).hom ≫ q)) ≫
        (λ_ (𝟙_ C)).hom := by
  have h := BraidedCategory.braiding_naturality_right (A₂ ⊗ B₂) (β_ A₁ B₁).hom
  have s := braiding_pairing_slide' (B := B₁) ((β_ A₂ A₁).hom ≫ p)
  calc _ = ((A₂ ⊗ B₂) ◁ (β_ A₁ B₁).hom ≫ (β_ (A₂ ⊗ B₂) (B₁ ⊗ A₁)).hom) ⊗≫ B₁ ◁ p ▷ B₂ ⊗≫ q := by
        rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ A₂ ◁ (B₂ ◁ (β_ A₁ B₁).hom ⊗≫ (β_ B₂ B₁).hom ▷ A₁ ⊗≫
          B₁ ◁ (β_ B₂ A₁).hom) ⊗≫
            ((β_ A₂ B₁).hom ▷ A₁ ⊗≫ B₁ ◁ ((β_ A₂ A₁).hom ≫ p)) ▷ B₂ ⊗≫ q := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ A₂ ◁ ((β_ B₂ A₁).hom ▷ B₁ ⊗≫ A₁ ◁ (β_ B₂ B₁).hom) ⊗≫
          (A₂ ◁ (β_ A₁ B₁).hom ≫ (α_ A₂ B₁ A₁).inv ≫ (β_ A₂ B₁).hom ▷ A₁ ≫
            (α_ B₁ A₂ A₁).hom ≫ B₁ ◁ ((β_ A₂ A₁).hom ≫ p) ≫ (ρ_ B₁).hom) ▷ B₂ ⊗≫ q := by
        have y' : B₂ ◁ (β_ A₁ B₁).hom ⊗≫ (β_ B₂ B₁).hom ▷ A₁ ⊗≫ B₁ ◁ (β_ B₂ A₁).hom =
            𝟙 _ ⊗≫ ((β_ B₂ A₁).hom ▷ B₁ ⊗≫ A₁ ◁ (β_ B₂ B₁).hom ⊗≫
              (β_ A₁ B₁).hom ▷ B₂) ⊗≫ 𝟙 _ := by
          rw [BraidedCategory.yang_baxter' B₂ A₁ B₁]; monoidal
        rw [y']; monoidal
    _ = 𝟙 _ ⊗≫ A₂ ◁ (β_ B₂ A₁).hom ▷ B₁ ⊗≫
          ((A₂ ⊗ A₁) ◁ (β_ B₂ B₁).hom ≫ ((β_ A₂ A₁).hom ≫ p) ▷ (B₁ ⊗ B₂)) ⊗≫ q := by
        rw [s]; monoidal
    _ = _ := by
        rw [whisker_exchange, tensorHom_def ((β_ A₂ A₁).hom ≫ p), tensorμ]; monoidal

/-- The tensor product of two forms that are symmetric for a twist is symmetric for it. -/
theorem tensor_pairing_symm {A B : C} (s : A ⟶ A) (t : B ⟶ B)
    (p : A ⊗ A ⟶ 𝟙_ C) (q : B ⊗ B ⟶ 𝟙_ C)
    (hp : (β_ A A).hom ≫ s ▷ A ≫ p = p) (hq : (β_ B B).hom ≫ t ▷ B ≫ q = q) :
    (β_ (A ⊗ B) (A ⊗ B)).hom ≫
        ((β_ A B).hom ≫ (β_ B A).hom ≫ (s ⊗ₘ t)) ▷ (A ⊗ B) ≫ tensorμ A B A B ≫ (p ⊗ₘ q) ≫
        (λ_ (𝟙_ C)).hom =
      tensorμ A B A B ≫ (p ⊗ₘ q) ≫ (λ_ (𝟙_ C)).hom := by
  simp only [comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc]
  rw [tensorHom_comp_tensorHom_assoc, ← comp_whiskerRight_assoc, monodromy_tensorμ_pairings,
    braiding_nested_pairings, hp, hq]

/-- The tensor product of algebras with twisted symmetric forms has a twisted symmetric form. -/
theorem tensorFrobenius_pairing_symm (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsTwist θ)
    (hA : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])
    (hB : (β_ B B).hom ≫ θ.hom.app B ▷ B ≫ μ[B] ≫ ε[B] = μ[B] ≫ ε[B]) :
    (β_ (A ⊗ B) (A ⊗ B)).hom ≫ θ.hom.app (A ⊗ B) ▷ (A ⊗ B) ≫
        (tensorFrobenius A B).mul ≫ (tensorFrobenius A B).counit =
      (tensorFrobenius A B).mul ≫ (tensorFrobenius A B).counit := by
  change (β_ (A ⊗ B) (A ⊗ B)).hom ≫ θ.hom.app (A ⊗ B) ▷ (A ⊗ B) ≫
      (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom =
    (tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B])) ≫ (ε[A] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]
  rw [hθ A B]
  exact tensor_pairing_symm (θ.hom.app A) (θ.hom.app B) _ _ hA hB

end Tensor

section Map

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided]
  (A : C) [FrobeniusObj A]

/-- A strong monoidal functor keeps Δ-separability. -/
theorem map_comul_mul (hA : Δ[A] ≫ μ[A] = 𝟙 A) : Δ[F.obj A] ≫ μ[F.obj A] = 𝟙 (F.obj A) := by
  simp only [Functor.obj.μ_def, Functor.obj.Δ_def, Category.assoc]
  rw [Functor.Monoidal.δ_μ_assoc, ← F.map_comp, hA, F.map_id]

/-- A braided functor that carries one twist to the other keeps twisted symmetry. -/
theorem map_pairing_symm (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D)
    (hF : θ'.hom.app (F.obj A) = F.map (θ.hom.app A))
    (hA : (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A]) :
    (β_ (F.obj A) (F.obj A)).hom ≫ θ'.hom.app (F.obj A) ▷ F.obj A ≫ μ[F.obj A] ≫ ε[F.obj A] =
      μ[F.obj A] ≫ ε[F.obj A] := by
  have hn : F.map (θ.hom.app A) ▷ F.obj A ≫ Functor.LaxMonoidal.μ F A A =
      Functor.LaxMonoidal.μ F A A ≫ F.map (θ.hom.app A ▷ A) :=
    Functor.LaxMonoidal.μ_natural_left F (X := A) (Y := A) (θ.hom.app A) A
  simp only [Functor.obj.μ_def, Functor.obj.ε_def, Category.assoc, hF]
  rw [reassoc_of% hn, ← Functor.LaxBraided.braided_assoc]
  simp only [← Functor.map_comp_assoc]
  rw [hA]

end Map

section Pivotal

open TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For the pivotal structure of a ribbon structure, a Frobenius algebra is Δ-separable symmetric
when `Δ ≫ μ = 𝟙` and its pairing is unchanged by the braiding followed by the twist. -/
theorem isDeltaSeparableSymmetric_iff (hθ : IsRibbon θ) (A : C) [FrobeniusObj A] :
    (letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) ↔
      Δ[A] ≫ μ[A] = 𝟙 A ∧ (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  let _ := twistPivotal θ hθ.1
  rw [← SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing θ A ε[A]]
  have hc : pairingMapPivotal A ε[A] = pairingMapLeft A θ ε[A] := by
    unfold pairingMapPivotal pairingMapLeft coevaluationPivotal
    rw [SymmetricFrobeniusModels.coevaluation_twistPivotal hθ A]
  exact ⟨fun h => ⟨h.1, h.2.trans hc⟩, fun h => ⟨h.1, h.2.trans hc.symm⟩⟩

/-- The tensor product of two Δ-separable symmetric Frobenius algebras of a ribbon category is
Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_tensor (hθ : IsRibbon θ) (A B : C) [FrobeniusObj A]
    [FrobeniusObj B] (hA : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A)
    (hB : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric B) :
    letI := twistPivotal θ hθ.1
    letI := tensorFrobenius A B
    IsDeltaSeparableSymmetric (A ⊗ B) := by
  rw [isDeltaSeparableSymmetric_iff hθ] at hA hB
  let _ := tensorFrobenius A B
  exact (isDeltaSeparableSymmetric_iff hθ (A ⊗ B)).2
    ⟨tensorFrobenius_comul_mul A B hA.1 hB.1,
      tensorFrobenius_pairing_symm A B θ hθ.1 hA.2 hB.2⟩

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}

/-- A braided functor that carries one ribbon structure to the other carries Δ-separable symmetric
Frobenius algebras to such algebras. -/
theorem isDeltaSeparableSymmetric_map (hθ : IsRibbon θ) (hθ' : IsRibbon θ') (F : C ⥤ D) [F.Braided]
    (A : C) [FrobeniusObj A] (hF : θ'.hom.app (F.obj A) = F.map (θ.hom.app A))
    (hA : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A) :
    letI := twistPivotal θ' hθ'.1
    IsDeltaSeparableSymmetric (F.obj A) := by
  rw [isDeltaSeparableSymmetric_iff hθ] at hA
  exact (isDeltaSeparableSymmetric_iff hθ' (F.obj A)).2
    ⟨map_comul_mul F A hA.1, map_pairing_symm F A θ θ' hF hA.2⟩

end Pivotal

end DefectTQFT
