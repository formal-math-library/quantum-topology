/-
Tests of the fragments of the ribbon graph of a world sheet.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.TensorCat.FRS.ColumnRow
import Canon.TensorCat.FRS.SpecialFrobenius.Sanity
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Tests of the fragments of the ribbon graph

Besides the zigzag and branching laws: the fragments written without duals give back the morphisms
`Φ₁` and `Δ ∘ Φ₁⁻¹` of Fuchs, Runkel and Schweigert after bending, and for a symmetric algebra
they do not change when they are turned, so that choices 2 and 3 of the prescription agree.  The
fusion and bubble moves, on which choice 1 rests, hold.  For the algebra of matrices, with the
columns as a module, all fragments are computed.
-/

namespace DefectTQFT.FRS.FragmentsSanity

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- A pair followed by an edge on its right leg is the identity ribbon. -/
theorem pairMorphism_zigzag :
    pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ edgeMorphism A = (λ_ A).hom ≫ (ρ_ A).inv := by
  have h : Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ edgeMorphism A = μ[A] ≫ (ρ_ A).inv := by
    rw [edgeMorphism, MonoidalCategory.whiskerLeft_comp,
      ← reassoc_of% (FrobeniusObj.mul_comul A), ComonObj.comul_counit]
  rw [pairMorphism, comp_whiskerRight, Category.assoc, h, MonObj.one_mul_assoc]

/-- A pair followed by an edge on its left leg is the identity ribbon. -/
theorem pairMorphism_zigzag_left :
    A ◁ pairMorphism A ≫ (α_ A A A).inv ≫ edgeMorphism A ▷ A = (ρ_ A).hom ≫ (λ_ A).inv := by
  have h : A ◁ Δ[A] ≫ (α_ A A A).inv ≫ edgeMorphism A ▷ A = μ[A] ≫ (λ_ A).inv := by
    rw [edgeMorphism, comp_whiskerRight, ← reassoc_of% (FrobeniusObj.mul_comul' A),
      ComonObj.counit_comul]
  rw [pairMorphism, MonoidalCategory.whiskerLeft_comp, Category.assoc, h, MonObj.mul_one_assoc]

/-- A ribbon joined by an edge to the first leg of a vertex branches by the comultiplication. -/
theorem vertexMorphism_branch :
    A ◁ vertexMorphism A ≫ (α_ A A (A ⊗ A)).inv ≫ edgeMorphism A ▷ (A ⊗ A) ≫ (λ_ (A ⊗ A)).hom =
      (ρ_ A).hom ≫ Δ[A] := by
  have h : A ◁ (A ◁ Δ[A]) ≫ (α_ A A (A ⊗ A)).inv ≫ edgeMorphism A ▷ (A ⊗ A) =
      (α_ A A A).inv ≫ edgeMorphism A ▷ A ≫ 𝟙_ C ◁ Δ[A] := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  rw [vertexMorphism, MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h,
    reassoc_of% (pairMorphism_zigzag_left A), leftUnitor_naturality, Iso.inv_hom_id_assoc]

attribute [local instance] ModObj.regular in
/-- On a boundary labelled by the algebra itself the vertex is the comultiplication. -/
theorem boundaryVertexMorphism_regular : boundaryVertexMorphism A A = Δ[A] := by
  have h : boundaryVertexMorphism A A =
      (λ_ A).inv ≫ pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := rfl
  rw [h, pairMorphism, comp_whiskerRight, Category.assoc, ← FrobeniusObj.mul_comul A,
    MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- A ribbon joined by an edge to the new leg of a boundary vertex acts on the module. -/
theorem boundaryVertexMorphism_branch (M : C) [ModObj A M] :
    A ◁ boundaryVertexMorphism A M ≫ (α_ A A M).inv ≫ edgeMorphism A ▷ M ≫ (λ_ M).hom =
      (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) := by
  let ρ : A ⊗ M ⟶ M := ModObj.smul (M := A) (X := M)
  have h : A ◁ (A ◁ ρ) ≫ (α_ A A M).inv ≫ edgeMorphism A ▷ M =
      (α_ A A (A ⊗ M)).inv ≫ edgeMorphism A ▷ (A ⊗ M) ≫ 𝟙_ C ◁ ρ := by
    rw [associator_inv_naturality_right_assoc, whisker_exchange]
  have hz := congrArg (fun f => (f ▷ M) ≫ (α_ (𝟙_ C) A M).hom ≫ (λ_ (A ⊗ M)).hom)
    (pairMorphism_zigzag_left A)
  simp only [comp_whiskerRight, Category.assoc] at hz
  simp only [boundaryVertexMorphism, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h, leftUnitor_naturality]
  have hc : A ◁ (λ_ M).inv ≫ A ◁ pairMorphism A ▷ M ≫ A ◁ (α_ A A M).hom ≫
        (α_ A A (A ⊗ M)).inv ≫ edgeMorphism A ▷ (A ⊗ M) ≫ (λ_ (A ⊗ M)).hom =
      A ◁ (λ_ M).inv ≫ (α_ A (𝟙_ C) M).inv ≫ (A ◁ pairMorphism A) ▷ M ≫ (α_ A A A).inv ▷ M ≫
        edgeMorphism A ▷ A ▷ M ≫ (α_ (𝟙_ C) A M).hom ≫ (λ_ (A ⊗ M)).hom := by
    monoidal
  rw [hz] at hc
  change _ = ρ
  rw [reassoc_of% hc]
  monoidal

/-- An edge coupon on the two right legs of a vertex leaves the unit, for a special algebra. -/
theorem vertexMorphism_edge (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    vertexMorphism A ≫ A ◁ edgeMorphism A ≫ (ρ_ A).hom = η[A] := by
  rw [vertexMorphism, edgeMorphism, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% hA, pairMorphism, Category.assoc, ComonObj.comul_counit_assoc]
  simp

/-- A boundary vertex followed by the action is the identity, for a special algebra. -/
theorem boundaryVertexMorphism_smul (hA : Δ[A] ≫ μ[A] = 𝟙 A) (M : C) [ModObj A M] :
    boundaryVertexMorphism A M ≫ (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) = 𝟙 M := by
  have hm : μ[A] ▷ M ≫ (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) =
      (α_ A A M).hom ≫ A ◁ (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) ≫
        (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) :=
    ModObj.mul_smul (M := A) M
  have hu : η[A] ▷ M ≫ (ModObj.smul (M := A) (X := M) : A ⊗ M ⟶ M) = (λ_ M).hom :=
    ModObj.one_smul (M := A) M
  simp only [boundaryVertexMorphism, pairMorphism, Category.assoc, comp_whiskerRight]
  rw [← hm, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hA,
    Category.comp_id, hu, Iso.inv_hom_id]

section Moves

/-- A ribbon joined by an edge to the first ribbon of a vertex. -/
def branch : A ⟶ A ⊗ A :=
  (ρ_ A).inv ≫ A ◁ vertexMorphism A ≫ (α_ A A (A ⊗ A)).inv ≫ edgeMorphism A ▷ (A ⊗ A) ≫
    (λ_ (A ⊗ A)).hom

/-- Such a ribbon branches by the comultiplication. -/
theorem branch_eq_comul : branch A = Δ[A] := by
  rw [branch, vertexMorphism_branch, Iso.inv_hom_id_assoc]

/-- The fusion move: two vertices joined by an edge may be regrouped, as the second may branch
off the last or off the middle ribbon of the first. -/
theorem fusion_move :
    vertexMorphism A ≫ A ◁ A ◁ branch A =
      vertexMorphism A ≫ A ◁ (branch A ▷ A ≫ (α_ A A A).hom) := by
  simp only [branch_eq_comul, vertexMorphism, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  rw [ComonObj.comul_assoc]

/-- The bubble move: two vertices joined by two edges are a single pair of ribbons, for a special
algebra. -/
theorem bubble_move (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    vertexMorphism A ≫ A ◁ A ◁ branch A ≫
        A ◁ ((α_ A A A).inv ≫ edgeMorphism A ▷ A ≫ (λ_ A).hom) = pairMorphism A := by
  simp only [branch_eq_comul, vertexMorphism, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
  have hz : Δ[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv = Δ[A] ≫ Δ[A] ▷ A := by
    rw [← cancel_mono (α_ A A A).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [ComonObj.comul_assoc]
  rw [reassoc_of% hz, edgeMorphism, ← comp_whiskerRight_assoc, reassoc_of% hA,
    ComonObj.counit_comul_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- The fusion move on the boundary: two boundary vertices in a row are one, followed by an inner
vertex on its ribbon. -/
theorem boundary_fusion_move (M : C) [ModObj A M] :
    boundaryVertexMorphism A M ≫ A ◁ boundaryVertexMorphism A M =
      boundaryVertexMorphism A M ≫ branch A ▷ M ≫ (α_ A A M).hom := by
  let ρ : A ⊗ M ⟶ M := ModObj.smul (M := A) (X := M)
  have hm : μ[A] ▷ M ≫ ρ = (α_ A A M).hom ≫ A ◁ ρ ≫ ρ := ModObj.mul_smul (M := A) M
  have hΔ : (λ_ A).inv ≫ pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A] := by
    rw [pairMorphism, comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  have hp : pairMorphism A ≫ A ◁ ((λ_ A).inv ≫ pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) =
      pairMorphism A ≫ Δ[A] ▷ A ≫ (α_ A A A).hom := by
    rw [hΔ]
    simp only [pairMorphism, Category.assoc, ComonObj.comul_assoc]
  change _ = _ ≫ branch A ▷ M ≫ _
  rw [branch_eq_comul]
  calc boundaryVertexMorphism A M ≫ A ◁ boundaryVertexMorphism A M
      = (λ_ M).inv ≫ pairMorphism A ▷ M ≫ (α_ A A M).hom ≫
          A ◁ ((λ_ (A ⊗ M)).inv ≫ pairMorphism A ▷ (A ⊗ M) ≫ (α_ A A (A ⊗ M)).hom ≫
            A ◁ (A ◁ ρ ≫ ρ)) := by
        have hn : ρ ≫ (λ_ M).inv ≫ pairMorphism A ▷ M ≫ (α_ A A M).hom =
            (λ_ (A ⊗ M)).inv ≫ pairMorphism A ▷ (A ⊗ M) ≫ (α_ A A (A ⊗ M)).hom ≫
              A ◁ (A ◁ ρ) := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            associator_naturality_right]
        simp only [boundaryVertexMorphism, Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        change _ ≫ _ ≫ _ ≫ A ◁ (ρ ≫ (λ_ M).inv ≫ pairMorphism A ▷ M ≫ (α_ A A M).hom ≫ A ◁ ρ) = _
        rw [reassoc_of% hn, MonoidalCategory.whiskerLeft_comp A (A ◁ ρ)]
    _ = (λ_ M).inv ≫ (pairMorphism A ≫
          A ◁ ((λ_ A).inv ≫ pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A])) ▷ M ≫
          (α_ A (A ⊗ A) M).hom ≫ A ◁ ((α_ A A M).hom ≫ A ◁ ρ) := by
        rw [show A ◁ ρ ≫ ρ = (α_ A A M).inv ≫ μ[A] ▷ M ≫ ρ by rw [hm, Iso.inv_hom_id_assoc]]
        monoidal
    _ = (λ_ M).inv ≫ (pairMorphism A ≫ Δ[A] ▷ A ≫ (α_ A A A).hom) ▷ M ≫
          (α_ A (A ⊗ A) M).hom ≫ A ◁ ((α_ A A M).hom ≫ A ◁ ρ) := by rw [hp]
    _ = _ := by
        simp only [boundaryVertexMorphism]
        change _ = ((λ_ M).inv ≫ pairMorphism A ▷ M ≫ (α_ A A M).hom ≫ A ◁ ρ) ≫ _
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
        monoidal

end Moves

section Duals

variable [RightRigidCategory C]

/-- The edge coupon is the map `Φ₁` to the dual with its outgoing end bent down. -/
theorem edgeMorphism_eq_pairingMapRight :
    edgeMorphism A = TensorCat.pairingMapRight A ε[A] ▷ A ≫ ε_ A (Aᘁ : C) :=
  (TensorCat.SpecialFrobeniusSanity.pairingMapRight_evaluation A).symm

/-- The vertex is the morphism `Δ ∘ Φ₁⁻¹` with its incoming end bent up. -/
theorem vertexMorphism_eq_inv_pairingMapRight [IsIso (TensorCat.pairingMapRight A ε[A])] :
    vertexMorphism A = η_ A (Aᘁ : C) ≫ A ◁ (inv (TensorCat.pairingMapRight A ε[A]) ≫ Δ[A]) := by
  rw [← TensorCat.SpecialFrobeniusSanity.unit_comul_pairingMapRight A]
  simp only [vertexMorphism, pairMorphism, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, IsIso.hom_inv_id_assoc]

/-- The inverse of `Φ₁` in the vertex exists for every Frobenius object. -/
theorem exists_iso_vertexMorphism :
    ∃ e : A ≅ (Aᘁ : C), e.hom = TensorCat.pairingMapRight A ε[A] ∧
      vertexMorphism A = η_ A (Aᘁ : C) ≫ A ◁ (e.inv ≫ Δ[A]) :=
  have := TensorCat.SpecialFrobeniusSanity.isIso_pairingMapRight A
  ⟨asIso (TensorCat.pairingMapRight A ε[A]), rfl, vertexMorphism_eq_inv_pairingMapRight A⟩

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- An algebra is symmetric exactly when the edge coupon is unchanged by turning it. -/
theorem isSymmetricAlgebra_iff_edgeMorphism :
    TensorCat.IsSymmetricAlgebra A θ ε[A] ↔
      (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ edgeMorphism A = edgeMorphism A :=
  TensorCat.SpecialFrobeniusSanity.isSymmetricAlgebra_iff θ A ε[A]

/-- For a symmetric algebra the edge coupon is also `Φ₂` with its outgoing end bent down. -/
theorem edgeMorphism_eq_pairingMapLeft (h : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    edgeMorphism A = TensorCat.pairingMapLeft A θ ε[A] ▷ A ≫ ε_ A (Aᘁ : C) := by
  rw [← show TensorCat.pairingMapRight A ε[A] = TensorCat.pairingMapLeft A θ ε[A] from h,
    edgeMorphism_eq_pairingMapRight]

/-- For a symmetric algebra a pair of outgoing ribbons is unchanged by turning it. -/
theorem pairMorphism_rotate (h : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    pairMorphism A ≫ (β_ A A).hom ≫ A ◁ θ.hom.app A = pairMorphism A := by
  have hb : TensorCat.coevaluationTwisted θ A =
      pairMorphism A ≫ TensorCat.pairingMapLeft A θ ε[A] ▷ A := by
    symm
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ pairMorphism A ≫ TensorCat.coevaluationTwisted θ A ▷ (A ⊗ A)) ⊗≫
          (Aᘁ : C) ◁ (μ[A] ≫ ε[A]) ▷ A ⊗≫ 𝟙 _ := by
            simp only [TensorCat.pairingMapLeft]; monoidal
      _ = TensorCat.coevaluationTwisted θ A ⊗≫
          (Aᘁ : C) ◁ (A ◁ pairMorphism A ≫ (α_ A A A).inv ≫ edgeMorphism A ▷ A) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange, edgeMorphism]; monoidal
      _ = _ := by rw [pairMorphism_zigzag_left]; monoidal
  have := TensorCat.SpecialFrobeniusSanity.isIso_pairingMapRight A
  rw [show TensorCat.pairingMapLeft A θ ε[A] = TensorCat.pairingMapRight A ε[A] from h.symm] at hb
  rw [← cancel_mono (TensorCat.pairingMapRight A ε[A] ▷ A), ← hb, TensorCat.coevaluationTwisted,
    ← TensorCat.SpecialFrobeniusSanity.unit_comul_pairingMapRight A]
  simp only [pairMorphism, Category.assoc, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_right_assoc, whisker_exchange]

/-- For a symmetric algebra the vertex is unchanged by carrying its first ribbon to the end: the
three ways of inserting it agree. -/
theorem vertexMorphism_rotate (h : TensorCat.IsSymmetricAlgebra A θ ε[A]) :
    vertexMorphism A ≫ (β_ A (A ⊗ A)).hom ≫ (A ⊗ A) ◁ θ.hom.app A ≫ (α_ A A A).hom =
      vertexMorphism A := by
  have hv : vertexMorphism A = pairMorphism A ≫ Δ[A] ▷ A ≫ (α_ A A A).hom := by
    simp only [vertexMorphism, pairMorphism, Category.assoc, ComonObj.comul_assoc]
  conv_rhs => rw [hv, ← pairMorphism_rotate A θ h]
  simp only [vertexMorphism, Category.assoc, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_right_assoc, ← whisker_exchange_assoc]

end Duals

section Matrices

open scoped TensorProduct

/-- A concrete instance: on the rational matrices with their trace the edge coupon is
`a ⊗ b ↦ tr (a b)`. -/
theorem matrix_edgeMorphism (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    letI := FGModuleCat.matrixFrobenius
    (edgeMorphism (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).hom.hom (a ⊗ₜ[ℚ] b) =
      Matrix.trace (a * b) :=
  rfl

/-- Without symmetry the turned edge is another coupon: with the sheared trace the ribbons may
not be exchanged. -/
theorem shear_edgeMorphism_turn :
    letI := FGModuleCat.shearFrobenius
    (edgeMorphism (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).hom.hom
        (Matrix.single 1 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)) ≠
      (edgeMorphism (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).hom.hom
        (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 1 0 (1 : ℚ)) := by
  let _ := FGModuleCat.shearFrobenius
  change Matrix.trace (Matrix.single (1 : Fin 2) 0 (1 : ℚ) * Matrix.single 0 0 (1 : ℚ) *
      (Frobenius.MatrixWitness.shear ℚ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ).val) ≠
    Matrix.trace (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 1 0 (1 : ℚ) *
      (Frobenius.MatrixWitness.shear ℚ : (Matrix (Fin 2) (Fin 2) ℚ)ˣ).val)
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_comm _ (Frobenius.MatrixWitness.shear ℚ).val,
    ← Frobenius.MatrixWitness.twistedTrace_apply, ← Frobenius.MatrixWitness.twistedTrace_apply,
    Frobenius.MatrixWitness.twistedTrace_shear_apply,
    Frobenius.MatrixWitness.twistedTrace_shear_apply]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

attribute [local instance] FGModuleCat.matrixFrobenius

/-- On the rational matrices with their trace the pair is `∑ E i j ⊗ E j i`. -/
theorem matrix_pairMorphism :
    (pairMorphism FGModuleCat.mat).hom.hom (1 : ℚ) =
      ∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ) := by
  refine (Frobenius.copairingComul_apply (R := ℚ) Finset.univ
    (fun p : Fin 2 × Fin 2 => Matrix.single p.1 p.2 1) (fun p => Matrix.single p.2 p.1 1)
    (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) 1)).trans ?_
  simp [Fintype.sum_prod_type]

/-- On the rational matrices with their trace the vertex is the sum of all triangles of matrix
units, `∑ E i j ⊗ E j k ⊗ E k i`. -/
theorem matrix_vertexMorphism :
    (vertexMorphism FGModuleCat.mat).hom.hom (1 : ℚ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ]
        (Matrix.single j k (1 : ℚ) ⊗ₜ[ℚ] Matrix.single k i (1 : ℚ)) := by
  refine (congrArg (LinearMap.lTensor (Matrix (Fin 2) (Fin 2) ℚ) (Frobenius.copairingComul ℚ
    Finset.univ (fun p : Fin 2 × Fin 2 => (Matrix.single p.1 p.2 1 : Matrix (Fin 2) (Fin 2) ℚ))
    fun p => Matrix.single p.2 p.1 1)) matrix_pairMorphism).trans ?_
  simp [Frobenius.copairingComul_apply, Fintype.sum_prod_type, TensorProduct.tmul_add]

/-- The columns are a module over the matrices. -/
local instance : ModObj FGModuleCat.mat FGModuleCat.pairs where
  smul := FGModuleCat.mulVecHom
  one_smul := FGModuleCat.columnBimodule.one_actLeft
  mul_smul := FGModuleCat.columnBimodule.mul_actLeft

/-- On a boundary labelled by the columns the vertex takes `v` to `∑ E i j ⊗ E j i v`. -/
theorem matrix_boundaryVertexMorphism (v : Fin 2 → ℚ) :
    (boundaryVertexMorphism FGModuleCat.mat FGModuleCat.pairs).hom.hom v =
      ∑ i : Fin 2, ∑ j : Fin 2,
        Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] (Pi.single j (v i) : Fin 2 → ℚ) := by
  refine (congrArg (fun x => LinearMap.lTensor (Matrix (Fin 2) (Fin 2) ℚ)
    (TensorProduct.lift (Matrix.mulVecBilin ℚ ℚ)) (TensorProduct.assoc ℚ _ _ (Fin 2 → ℚ)
      (x ⊗ₜ[ℚ] v))) matrix_pairMorphism).trans ?_
  simp [TensorProduct.add_tmul, Matrix.single_mulVec, Pi.single]

end Matrices

section Unit

attribute [local instance] FrobeniusObj.instTensorUnit

/-- For the trivial algebra the coupons are the unitors. -/
theorem tensorUnit_values :
    edgeMorphism (𝟙_ C) = (λ_ (𝟙_ C)).hom ∧ pairMorphism (𝟙_ C) = (λ_ (𝟙_ C)).inv ∧
      vertexMorphism (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).inv := by
  simp [edgeMorphism, vertexMorphism, pairMorphism, MonObj.mul_def, MonObj.one_def]

/-- In a ribbon category the trivial algebra is symmetric, so its vertex may be turned. -/
theorem tensorUnit_rotate [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) :
    vertexMorphism (𝟙_ C) ≫ (β_ (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫
        (𝟙_ C ⊗ 𝟙_ C) ◁ θ.hom.app (𝟙_ C) ≫ (α_ _ _ _).hom = vertexMorphism (𝟙_ C) :=
  vertexMorphism_rotate (𝟙_ C) θ
    ((TensorCat.SpecialFrobeniusSanity.unit_isSymmetricAlgebra_iff θ).2 hθ.1.app_unit)

end Unit

end DefectTQFT.FRS.FragmentsSanity
