import Canon.Lemmas.TensorCat.GCentre.Structure
import Canon.Lemmas.TensorCat.GCentre.CrossingExists
import Canon.Lemmas.TensorCat.GCentre.Setup
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.DefectTQFT.GCentre.CrossingData
import Canon.TensorCat.GCentre.Construction

/-!
# Crossings split the idempotents of the centre of a graded category

Given a crossing of every object of the centre in every degree, the morphisms
`Vᘁ ⊗ A ⊗ V ⟶ T_{g⁻¹} A` made of the crossing at `Vᘁ` and of the evaluation of `V` split the
idempotents of Turaev and Virelizier, so the braided crossed structure of the crossings is the
constructed one.

* `DefectTQFT.GCentre.crossOut`, `DefectTQFT.GCentre.crossIn`: the morphisms at `V` made of an
  isomorphism `Vᘁ ⊗ A ≅ P ⊗ Vᘁ`.
* `DefectTQFT.GCentre.key`: the half-braiding closed up by any morphism is the crossing closed up
  by that morphism.
* `DefectTQFT.GCentre.nonempty_crossingData`: the splittings.
* `DefectTQFT.GCentre.isGCentreConstruction`: the structure is the constructed one.
-/

universe w w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading
open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The right coevaluation followed by the evaluation is the left dimension. -/
theorem rcoev_lev (V : C) : rcoev V ≫ ε_ V (Vᘁ : C) = PivotalCategoryB.dim V := by
  simp [rcoev, PivotalCategoryB.dim, PivotalCategoryB.leftTrace]

/-- The zigzag of the right evaluation and coevaluation. -/
theorem rcoev_rev (V : C) :
    rcoev V ▷ (Vᘁ : C) ≫ (α_ (Vᘁ : C) V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ rev V =
      (λ_ (Vᘁ : C)).hom ≫ (ρ_ (Vᘁ : C)).inv := by
  let _ := PivotalCategoryB.leftDualPairing V
  exact ExactPairing.evaluation_coevaluation (Vᘁ : C) V

/-- An isomorphism `Vᘁ ⊗ A ≅ P ⊗ Vᘁ` followed by the evaluation of `V`. -/
def crossOut {V A P : C} (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C)) : (Vᘁ : C) ⊗ (A ⊗ V) ⟶ P :=
  (α_ _ _ _).inv ≫ e.hom ▷ V ≫ (α_ _ _ _).hom ≫ P ◁ ε_ V (Vᘁ : C) ≫ (ρ_ P).hom

/-- The right coevaluation of `V` followed by the inverse of `Vᘁ ⊗ A ≅ P ⊗ Vᘁ`. -/
def crossIn {V A P : C} (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C)) : P ⟶ (Vᘁ : C) ⊗ (A ⊗ V) :=
  (ρ_ P).inv ≫ P ◁ rcoev V ≫ (α_ _ _ _).inv ≫ e.inv ▷ V ≫ (α_ _ _ _).hom

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C]

/-- Entering and leaving at `V` is multiplying by the left dimension of `V`. -/
theorem crossIn_crossOut {V A P : C} {d : k} (hd : PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C))
    (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C)) : crossIn e ≫ crossOut e = d • 𝟙 P := by
  rw [← rcoev_lev] at hd
  simp [crossIn, crossOut, ← MonoidalCategory.whiskerLeft_comp_assoc, hd]

/-- Entering at `V`, applying `f` and leaving gives the morphism over `f`. -/
theorem crossIn_whisker_crossOut {V A B P P' : C} {d : k}
    (hd : PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C)) (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C))
    (e' : (Vᘁ : C) ⊗ B ≅ P' ⊗ (Vᘁ : C)) (f : A ⟶ B) (m : P ⟶ P')
    (h : e.hom ≫ m ▷ (Vᘁ : C) = (Vᘁ : C) ◁ f ≫ e'.hom) :
    crossIn e ≫ (Vᘁ : C) ◁ f ▷ V ≫ crossOut e' = d • m := by
  have h' : e.inv ≫ (Vᘁ : C) ◁ f ≫ e'.hom = m ▷ (Vᘁ : C) := by
    rw [← h, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ rcoev V ⊗≫ (e.inv ≫ (Vᘁ : C) ◁ f ≫ e'.hom) ▷ V ⊗≫
        P' ◁ ε_ V (Vᘁ : C) ⊗≫ 𝟙 _ := by
      simp only [crossIn, crossOut]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ rcoev V ⊗≫ (m ▷ ((Vᘁ : C) ⊗ V) ≫ P' ◁ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [h']; monoidal
    _ = (ρ_ P).inv ≫ P ◁ (rcoev V ≫ ε_ V (Vᘁ : C)) ≫ (ρ_ P).hom ≫ m := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [rcoev_lev, hd]; simp

end Linear

/-- The isomorphism at a tensor product, entered through the two factors. -/
theorem crossIn_tensor {V A B P Q R : C} (eA : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C))
    (eB : (Vᘁ : C) ⊗ B ≅ Q ⊗ (Vᘁ : C)) (eAB : (Vᘁ : C) ⊗ (A ⊗ B) ≅ R ⊗ (Vᘁ : C))
    (μ : P ⊗ Q ⟶ R) (h : (Crossing.tensorE eA eB).hom ≫ μ ▷ (Vᘁ : C) = eAB.hom) :
    (crossIn eA ⊗ₘ crossIn eB) ≫ tensorContraction V A B = μ ≫ crossIn eAB := by
  have h' : μ ▷ (Vᘁ : C) ≫ eAB.inv = (Crossing.tensorE eA eB).inv := by
    rw [Iso.comp_inv_eq, ← h, Iso.inv_hom_id_assoc]
  have hr : μ ≫ crossIn eAB = 𝟙 _ ⊗≫ (P ⊗ Q) ◁ rcoev V ⊗≫
      (μ ▷ (Vᘁ : C) ≫ eAB.inv) ▷ V ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (μ ▷ 𝟙_ C ≫ R ◁ rcoev V) ⊗≫ eAB.inv ▷ V ⊗≫ 𝟙 _ := by
        simp only [crossIn]; monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [hr, h', Crossing.tensorE, MonoidalCategory.tensorHom_def']
  simp only [Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv, whiskerLeftIso_inv]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ crossIn eB ⊗≫ P ◁ rcoev V ▷ ((Vᘁ : C) ⊗ (B ⊗ V)) ⊗≫
        (eA.inv ▷ ((V ⊗ (Vᘁ : C)) ⊗ (B ⊗ V)) ≫ ((Vᘁ : C) ⊗ A) ◁ rev V ▷ (B ⊗ V)) ⊗≫ 𝟙 _ := by
      simp only [crossIn, tensorContraction]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ crossIn eB ⊗≫
        P ◁ (rcoev V ▷ (Vᘁ : C) ≫ (α_ (Vᘁ : C) V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ rev V) ▷ (B ⊗ V) ⊗≫
          eA.inv ▷ (B ⊗ V) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [rcoev_rev]
      simp only [crossIn]
      monoidal

/-- The isomorphism at the unit object, entered at `V`. -/
theorem crossIn_unit {V P : C} (e : (Vᘁ : C) ⊗ 𝟙_ C ≅ P ⊗ (Vᘁ : C)) (ε : 𝟙_ C ⟶ P)
    (h : (Crossing.unitE (Vᘁ : C)).hom ≫ ε ▷ (Vᘁ : C) = e.hom) :
    ε ≫ crossIn e = rcoev V ≫ (Vᘁ : C) ◁ (λ_ V).inv := by
  have h' : ε ▷ (Vᘁ : C) ≫ e.inv = (Crossing.unitE (Vᘁ : C)).inv := by
    rw [Iso.comp_inv_eq, ← h, Iso.inv_hom_id_assoc]
  calc
    _ = 𝟙 _ ⊗≫ (ε ▷ 𝟙_ C ≫ P ◁ rcoev V) ⊗≫ e.inv ▷ V ⊗≫ 𝟙 _ := by
      simp only [crossIn]; monoidal
    _ = 𝟙 _ ⊗≫ rcoev V ⊗≫ (ε ▷ (Vᘁ : C) ≫ e.inv) ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [h', Crossing.unitE]
      simp only [Iso.trans_inv, Iso.symm_inv]
      monoidal

/-- The evaluations of `U` and `V`, nested. -/
def nestedEv (U V : C) : ((Uᘁ : C) ⊗ (Vᘁ : C)) ⊗ (V ⊗ U) ⟶ 𝟙_ C :=
  (α_ _ _ _).hom ≫ (Uᘁ : C) ◁ ((α_ _ _ _).inv ≫ ε_ V (Vᘁ : C) ▷ U ≫ (λ_ U).hom) ≫ ε_ U (Uᘁ : C)

/-- Two composable isomorphisms, entered at `U` and `V` and closed by the nested evaluations. -/
theorem crossIn_pair {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C] [Linear k C]
    [MonoidalLinear k C] {U V A P₁ P₂ Q T : C} {u v : k}
    (hu : PivotalCategoryB.dim U = u • 𝟙 (𝟙_ C)) (hv : PivotalCategoryB.dim V = v • 𝟙 (𝟙_ C))
    (e₁ : (Vᘁ : C) ⊗ A ≅ P₁ ⊗ (Vᘁ : C)) (e₂ : (Uᘁ : C) ⊗ P₁ ≅ P₂ ⊗ (Uᘁ : C))
    (J : P₂ ⟶ Q) (R : Q ⟶ T) :
    crossIn e₂ ≫ (Uᘁ : C) ◁ (crossIn e₁ ▷ U) ≫
        (Uᘁ : C) ◁ ((α_ _ _ _).hom ≫ (Vᘁ : C) ◁ (α_ A V U).hom) ≫ (α_ _ _ _).inv ≫
          (α_ _ A (V ⊗ U)).inv ≫
            (((α_ _ _ A).hom ≫ (Uᘁ : C) ◁ e₁.hom ≫ (α_ _ P₁ _).inv ≫ e₂.hom ▷ (Vᘁ : C) ≫
              (α_ P₂ _ _).hom) ≫ J ▷ ((Uᘁ : C) ⊗ (Vᘁ : C))) ▷ (V ⊗ U) ≫
              (α_ _ _ _).hom ≫ Q ◁ nestedEv U V ≫ (ρ_ Q).hom ≫ R =
      (u * v) • (J ≫ R) := by
  have h₁ := crossIn_crossOut hv e₁
  have h₂ := crossIn_crossOut hu e₂
  calc
    _ = 𝟙 _ ⊗≫ crossIn e₂ ⊗≫ (Uᘁ : C) ◁ crossIn e₁ ▷ U ⊗≫
        (Uᘁ : C) ◁ e₁.hom ▷ (V ⊗ U) ⊗≫ e₂.hom ▷ ((Vᘁ : C) ⊗ (V ⊗ U)) ⊗≫
          (J ▷ (((Uᘁ : C) ⊗ (Vᘁ : C)) ⊗ (V ⊗ U)) ≫ Q ◁ nestedEv U V) ⊗≫ R := by monoidal
    _ = 𝟙 _ ⊗≫ crossIn e₂ ⊗≫ (Uᘁ : C) ◁ crossIn e₁ ▷ U ⊗≫
        (Uᘁ : C) ◁ e₁.hom ▷ (V ⊗ U) ⊗≫
          (e₂.hom ▷ ((Vᘁ : C) ⊗ V) ≫ (P₂ ⊗ (Uᘁ : C)) ◁ ε_ V (Vᘁ : C)) ▷ U ⊗≫
            P₂ ◁ ε_ U (Uᘁ : C) ⊗≫ J ≫ R := by
      rw [← whisker_exchange]
      simp only [nestedEv]
      monoidal
    _ = crossIn e₂ ⊗≫ (Uᘁ : C) ◁ (crossIn e₁ ≫ crossOut e₁) ▷ U ⊗≫
        crossOut e₂ ⊗≫ J ≫ R := by
      rw [← whisker_exchange]
      simp only [crossOut]
      monoidal
    _ = v • ((crossIn e₂ ≫ crossOut e₂) ≫ J ≫ R) := by
      rw [h₁]
      simp [monoidalComp]
    _ = _ := by
      rw [h₂, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm]

/-- An isomorphism that becomes an inverse half-braiding, entered at `V`. -/
theorem crossIn_of_comp {V A P : C} (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C))
    (σ : A ⊗ (Vᘁ : C) ≅ (Vᘁ : C) ⊗ A) (J : P ⟶ A) (h : e.hom ≫ J ▷ (Vᘁ : C) = σ.inv) :
    crossIn e = J ≫ (ρ_ A).inv ≫ A ◁ rcoev V ≫ (α_ A (Vᘁ : C) V).inv ≫ σ.hom ▷ V ≫
      (α_ (Vᘁ : C) A V).hom := by
  have h' : J ▷ (Vᘁ : C) ≫ σ.hom = e.inv := by
    rw [← cancel_epi e.hom, reassoc_of% h, Iso.inv_hom_id, Iso.hom_inv_id]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (J ▷ 𝟙_ C ≫ A ◁ rcoev V) ⊗≫ σ.hom ▷ V ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ rcoev V ⊗≫ (J ▷ (Vᘁ : C) ≫ σ.hom) ▷ V ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [h']
      simp only [crossIn]
      monoidal

/-- The half-braiding with `B ⊗ Vᘁ`, left at `V`, is inverse to the isomorphisms whose composite
it inverts. -/
theorem preBraiding_crossOut {k : Type w} [Field k] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {V A B P Q : C} {d : k}
    (hd : PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C)) (e : (Vᘁ : C) ⊗ A ≅ P ⊗ (Vᘁ : C))
    (e' : B ⊗ P ≅ Q ⊗ B) (r : Q ⟶ A) (σ : A ⊗ (B ⊗ (Vᘁ : C)) ≅ (B ⊗ (Vᘁ : C)) ⊗ A)
    (h : ((α_ _ _ A).hom ≫ B ◁ e.hom ≫ (α_ B P _).inv ≫ e'.hom ▷ (Vᘁ : C) ≫ (α_ Q B _).hom) ≫
      r ▷ (B ⊗ (Vᘁ : C)) = σ.inv) :
    (A ◁ ((ρ_ B).inv ≫ B ◁ rcoev V ≫ (α_ B (Vᘁ : C) V).inv) ≫
        (α_ A (B ⊗ (Vᘁ : C)) V).inv ≫ σ.hom ▷ V ≫ (α_ (B ⊗ (Vᘁ : C)) A V).hom ≫
          (α_ B (Vᘁ : C) (A ⊗ V)).hom) ≫ B ◁ crossOut e ≫ e'.hom ≫ r ▷ B =
      d • 𝟙 (A ⊗ B) := by
  calc
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ rcoev V ⊗≫ σ.hom ▷ V ⊗≫ B ◁ e.hom ▷ V ⊗≫
        ((B ⊗ P) ◁ ε_ V (Vᘁ : C) ≫ (e'.hom ≫ r ▷ B) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      simp only [crossOut]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ rcoev V ⊗≫ (σ.hom ≫ (((α_ _ _ A).hom ≫ B ◁ e.hom ≫ (α_ B P _).inv ≫
        e'.hom ▷ (Vᘁ : C) ≫ (α_ Q B _).hom) ≫ r ▷ (B ⊗ (Vᘁ : C)))) ▷ V ⊗≫
          A ◁ B ◁ ε_ V (Vᘁ : C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ B ◁ (rcoev V ≫ ε_ V (Vᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [h, Iso.hom_inv_id]; monoidal
    _ = _ := by
      rw [rcoev_lev, hd]; simp [monoidalComp]

section Centre

variable [Preadditive C] [MonoidalPreadditive C] {G : Type w'} [Group G] {γ : Grading G C}

omit [PivotalCategoryB C] in
/-- The dual of an object of degree `g` has degree `g⁻¹`. -/
theorem dual_mem {g : G} {V : C} (hV : γ.component g V) : γ.component g⁻¹ (Vᘁ : C) :=
  γ.of_exactPairing_right V (Vᘁ : C) hV

section Crossing

variable {g : G} {A : γ.GCentre} (c : Crossing γ g⁻¹ A)

/-- A half-braiding with `X ⊗ Uᘁ` closed up by `κ : W ⊗ X ⟶ R` is the crossing at `W` closed up by
`κ`, the half-braiding of the crossed object with `R` and the inclusion at `U`. -/
theorem key {U X W R : C} (hU : γ.component g U) (hX : γ.component g X)
    (hW : γ.component g⁻¹ W) (hR : γ.component 1 R) (κ : W ⊗ X ⟶ R) :
    W ◁ preBraiding hU hX A ≫ (α_ W X _).inv ≫ κ ▷ ((Uᘁ : C) ⊗ (A.1 ⊗ U)) =
      (α_ W A.1 X).inv ≫ (c.e W hW).hom ▷ X ≫ (α_ c.pt.1 W X).hom ≫ c.pt.1 ◁ κ ≫
        (c.pt.2.β R hR).hom ≫ R ◁ crossIn (c.e (Uᘁ : C) (dual_mem hU)) := by
  have hY := tensor_dual_mem hU hX
  have h1 : γ.component g⁻¹ (W ⊗ (X ⊗ (Uᘁ : C))) := by simpa using γ.tensor_mem hW hY
  have h2 : γ.component g⁻¹ (R ⊗ (Uᘁ : C)) := by simpa using γ.tensor_mem hR (dual_mem hU)
  have n := c.natural h1 h2 ((α_ W X (Uᘁ : C)).inv ≫ κ ▷ (Uᘁ : C))
  rw [c.tensor_right W _ hW hY h1, c.tensor_left R _ hR (dual_mem hU) h2] at n
  have n' : W ◁ (A.2.β _ hY).hom ≫ (α_ W _ A.1).inv ≫
      ((α_ W X (Uᘁ : C)).inv ≫ κ ▷ (Uᘁ : C)) ▷ A.1 =
    (α_ W A.1 _).inv ≫ (c.e W hW).hom ▷ (X ⊗ (Uᘁ : C)) ≫ (α_ c.pt.1 W _).hom ≫
      c.pt.1 ◁ ((α_ W X (Uᘁ : C)).inv ≫ κ ▷ (Uᘁ : C)) ≫ (α_ c.pt.1 R (Uᘁ : C)).inv ≫
        (c.pt.2.β R hR).hom ▷ (Uᘁ : C) ≫ (α_ R c.pt.1 (Uᘁ : C)).hom ≫
          R ◁ (c.e (Uᘁ : C) (dual_mem hU)).inv ≫ (α_ R (Uᘁ : C) A.1).inv := by
    rw [← cancel_mono ((α_ R (Uᘁ : C) A.1).hom ≫ R ◁ (c.e (Uᘁ : C) (dual_mem hU)).hom ≫
      (α_ R c.pt.1 (Uᘁ : C)).inv ≫ (c.pt.2.β R hR).inv ▷ (Uᘁ : C) ≫
        (α_ c.pt.1 R (Uᘁ : C)).hom)]
    simp only [Category.assoc]
    simp only [Category.assoc] at n
    rw [n]
    simp
  have e : W ◁ (A.1 ◁ ((ρ_ X).inv ≫ X ◁ rcoev U ≫ (α_ X (Uᘁ : C) U).inv)) =
      𝟙 _ ⊗≫ ((W ⊗ A.1) ⊗ X) ◁ rcoev U ⊗≫ 𝟙 _ := by monoidal
  calc
    _ = W ◁ (A.1 ◁ ((ρ_ X).inv ≫ X ◁ rcoev U ≫ (α_ X (Uᘁ : C) U).inv)) ⊗≫
        (W ◁ (A.2.β _ hY).hom ≫ (α_ W _ A.1).inv ≫
          ((α_ W X (Uᘁ : C)).inv ≫ κ ▷ (Uᘁ : C)) ▷ A.1) ▷ U ⊗≫ 𝟙 _ := by
      simp only [preBraiding]
      monoidal
    _ = 𝟙 _ ⊗≫ (((W ⊗ A.1) ⊗ X) ◁ rcoev U ≫
          ((c.e W hW).hom ▷ X ≫ (α_ c.pt.1 W X).hom ≫ c.pt.1 ◁ κ ≫ (c.pt.2.β R hR).hom) ▷
            ((Uᘁ : C) ⊗ U)) ⊗≫
        R ◁ (c.e (Uᘁ : C) (dual_mem hU)).inv ▷ U ⊗≫ 𝟙 _ := by
      rw [n', e]; monoidal
    _ = _ := by
      rw [whisker_exchange]
      simp only [crossIn]
      monoidal

/-- The same with values in the unit object. -/
theorem key_unit {U X W : C} (hU : γ.component g U) (hX : γ.component g X)
    (hW : γ.component g⁻¹ W) (κ : W ⊗ X ⟶ 𝟙_ C) :
    W ◁ preBraiding hU hX A ≫ (α_ W X _).inv ≫ κ ▷ ((Uᘁ : C) ⊗ (A.1 ⊗ U)) ≫ (λ_ _).hom =
      (α_ W A.1 X).inv ≫ (c.e W hW).hom ▷ X ≫ (α_ c.pt.1 W X).hom ≫ c.pt.1 ◁ κ ≫
        (ρ_ c.pt.1).hom ≫ crossIn (c.e (Uᘁ : C) (dual_mem hU)) := by
  rw [reassoc_of% key c hU hX hW γ.unit_mem κ, RelativeHalfBraiding.β_unit]
  simp

/-- The transition from `V` to `U` factors through the crossed object. -/
theorem closeLeft_preBraiding {U V : C} (hU : γ.component g U) (hV : γ.component g V) :
    closeLeft V (preBraiding hU hV A) =
      crossOut (c.e (Vᘁ : C) (dual_mem hV)) ≫ crossIn (c.e (Uᘁ : C) (dual_mem hU)) := by
  simp only [closeLeft, crossOut, key_unit c hU hV (dual_mem hV) (ε_ V (Vᘁ : C)), Category.assoc]

/-- The half-braiding of the crossed object seen at `V`. -/
theorem closeLeft_preBraiding_tensor {U V X : C} (hU : γ.component g U) (hV : γ.component g V)
    (hX : γ.component 1 X) (hVX : γ.component g (V ⊗ X)) :
    (α_ (Vᘁ : C) (A.1 ⊗ V) X).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom ≫
        closeLeft V (preBraiding hU hVX A ≫ (α_ V X _).hom) =
      crossOut (c.e (Vᘁ : C) (dual_mem hV)) ▷ X ≫ (c.pt.2.β X hX).hom ≫
        X ◁ crossIn (c.e (Uᘁ : C) (dual_mem hU)) := by
  have h := key c hU hVX (dual_mem hV) hX
    ((α_ (Vᘁ : C) V X).inv ≫ ε_ V (Vᘁ : C) ▷ X ≫ (λ_ X).hom)
  calc
    _ = ((α_ (Vᘁ : C) (A.1 ⊗ V) X).hom ≫ (Vᘁ : C) ◁ (α_ A.1 V X).hom) ≫
        ((Vᘁ : C) ◁ preBraiding hU hVX A ≫ (α_ (Vᘁ : C) (V ⊗ X) _).inv ≫
          ((α_ (Vᘁ : C) V X).inv ≫ ε_ V (Vᘁ : C) ▷ X ≫ (λ_ X).hom) ▷ _) := by
      simp only [closeLeft]; monoidal
    _ = _ := by
      rw [h]
      simp only [crossOut]
      monoidal

end Crossing

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- When the endomorphisms of the unit object are scalars an invertible dimension is a non-zero
scalar. -/
theorem exists_dim_eq (hend : Function.Bijective (algebraMap k (End (𝟙_ C)))) (V : C)
    (hd : IsIso (PivotalCategoryB.dim V)) :
    ∃ d : k, d ≠ 0 ∧ PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C) := by
  obtain ⟨d, h⟩ := hend.2 (PivotalCategoryB.dim V)
  have hdim : PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C) :=
    h.symm.trans (Algebra.algebraMap_eq_smul_one d)
  refine ⟨d, fun h0 => ?_, hdim⟩
  subst h0
  have h1 : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) = 0 := by
    rw [← IsIso.hom_inv_id (PivotalCategoryB.dim V)]
    conv_lhs => arg 1; rw [hdim, zero_smul]
    exact Limits.zero_comp
  refine one_ne_zero (hend.1 ?_ : (1 : k) = 0)
  rw [map_one, map_zero]
  exact h1

/-- Dividing by a scalar dimension is scalar multiplication. -/
theorem divDim_eq {V : C} {d : k} (hd : IsIso (PivotalCategoryB.dim V)) (hd0 : d ≠ 0)
    (hdim : PivotalCategoryB.dim V = d • 𝟙 (𝟙_ C)) {X Y : C} (f : X ⟶ Y) :
    divDim V hd f = d⁻¹ • f := by
  have hinv : inv (PivotalCategoryB.dim V) = d⁻¹ • 𝟙 (𝟙_ C) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [hdim]
    simp [smul_smul, hd0]
  simp [divDim, hinv]

variable (a : ∀ g, Anchor k γ g) (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  (hend : Function.Bijective (algebraMap k (End (𝟙_ C))))

/-- The isomorphism `φ_g φ_h A ≅ φ_{hg} A` of the crossings, between underlying objects. -/
def compMap (g h : G) (A : γ.GCentre) :
    (cr g⁻¹ (cr h⁻¹ A).pt).pt.1 ⟶ (cr (h * g)⁻¹ A).pt.1 :=
  ((Crossing.compObjIso a cr g⁻¹ h⁻¹ A).hom ≫
    eqToHom (congrArg (fun m => (cr m A).pt) (mul_inv_rev h g).symm)).f

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The crossing at a tensor product is the pair of crossings followed by their composition. -/
theorem e_compMap {g h : G} {W₁ W₂ : C} (h₁ : γ.component g⁻¹ W₁) (h₂ : γ.component h⁻¹ W₂)
    (h12 : γ.component (g⁻¹ * h⁻¹) (W₁ ⊗ W₂)) (h12' : γ.component (h * g)⁻¹ (W₁ ⊗ W₂))
    (A : γ.GCentre) :
    ((cr (h * g)⁻¹ A).e (W₁ ⊗ W₂) h12').hom =
      (Crossing.pairE (cr h⁻¹ A) (cr g⁻¹ _) W₁ W₂ h₁ h₂).hom ≫
        compMap a cr g h A ▷ (W₁ ⊗ W₂) := by
  rw [← Crossing.comp_e_tensor (cr h⁻¹ A) (cr g⁻¹ _) (a g⁻¹) _ _ h₁ h₂ h12]
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) ((Crossing.isOver_compObjIso a cr g⁻¹ h⁻¹ A _ h12).trans
    (Crossing.whiskerLeft_id_f_comp _ A _))).symm
  exact ((Crossing.isOver_congr (mul_inv_rev h g).symm (fun m => cr m A) _ h12').trans
    (Crossing.whiskerLeft_id_f_comp _ A _)).symm

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The crossings of degrees `g⁻¹` and `g`, composed, give back the half-braiding. -/
theorem pairE_invCompIso {g : G} {W₁ W₂ : C} (h₁ : γ.component g W₁)
    (h₂ : γ.component g⁻¹ W₂) (h12 : γ.component 1 (W₁ ⊗ W₂)) (A : γ.GCentre) :
    (Crossing.pairE (cr g⁻¹ A) (cr g _) W₁ W₂ h₁ h₂).hom ≫
        ((Crossing.action a cr).invCompIso g |>.hom.app A).f ▷ (W₁ ⊗ W₂) =
      (A.2.β (W₁ ⊗ W₂) h12).inv := by
  have h12' : γ.component (g * g⁻¹) (W₁ ⊗ W₂) := by rwa [mul_inv_cancel]
  have key : (Crossing.comp (cr g⁻¹ A) (cr g _) (a g)).IsOver
      (Crossing.congr (mul_inv_cancel g).symm (Crossing.one A)) (𝟙 A)
      ((Crossing.compObjIso a cr g g⁻¹ A).hom ≫
        eqToHom (congrArg (fun m => (cr m A).pt) (mul_inv_cancel g)) ≫
          (Crossing.action a cr).unitIso.hom.app A) := by
    intro W hW
    have hW' : γ.component 1 W := by rwa [← mul_inv_cancel g]
    have e1 := (Crossing.isOver_compObjIso a cr g g⁻¹ A W hW).trans
      (Crossing.whiskerLeft_id_f_comp W A _)
    have e2 := (Crossing.isOver_congr (mul_inv_cancel g) (fun m => cr m A) W hW').trans
      (Crossing.whiskerLeft_id_f_comp W A _)
    have e3 := Crossing.isOver_unitIso a cr A W hW'
    refine Eq.trans (congrArg (_ ≫ ·) ((comp_whiskerRight _ _ _).trans
      (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)))) ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e2).trans ?_)
    exact e3
  have h := (key (W₁ ⊗ W₂) h12').trans (Crossing.whiskerLeft_id_f_comp _ A _)
  rw [← Crossing.comp_e_tensor (cr g⁻¹ A) (cr g _) (a g) _ _ h₁ h₂ h12']
  refine Eq.trans (congrArg (fun m : ((cr g (cr g⁻¹ A).pt).pt ⟶ A) => _ ≫ m.f ▷ (W₁ ⊗ W₂)) ?_) h
  rw [GroupAction.invCompIso, Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.comp_app, GroupAction.congrIso_hom_app]
  rfl

include hend in
/-- The splittings of the idempotents by the crossings. -/
theorem nonempty_crossingData [IsIdempotentComplete C] :
    Nonempty (CrossingData γ (Crossing.structure' a cr)) := by
  classical
  choose d hd0 hdim using exists_dim_eq (k := k) hend
  let out : ∀ g V (hV : γ.component g V) A, (Vᘁ : C) ⊗ (A.1 ⊗ V) ⟶ (cr g⁻¹ A).pt.1 :=
    fun g V hV A => crossOut ((cr g⁻¹ A).e (Vᘁ : C) (dual_mem hV))
  let into : ∀ g V (hV : γ.component g V) A, (cr g⁻¹ A).pt.1 ⟶ (Vᘁ : C) ⊗ (A.1 ⊗ V) :=
    fun g V hV A => crossIn ((cr g⁻¹ A).e (Vᘁ : C) (dual_mem hV))
  have hio : ∀ g V hV hV' A, into g V hV A ≫ ((d V hV')⁻¹ • out g V hV A) = 𝟙 _ :=
    fun g V hV hV' A => by
      rw [Linear.comp_smul, crossIn_crossOut (hdim V hV'), smul_smul,
        inv_mul_cancel₀ (hd0 V hV'), one_smul]
  refine ⟨{
    proj := fun g V hV h A => (d V h)⁻¹ • out g V hV A
    incl := fun g V hV _ A => into g V hV A
    incl_proj := hio
    proj_incl := fun g V hV h A => ?_
    incl_transition_proj := fun g U V hU hV hdU hdV A => ?_
    map_eq := fun g V hV h A B f => ?_
    halfBraiding_eq := fun g V hV h A X hX => ?_
    μ_eq := fun g V hV h A B => ?_
    ε_eq := fun g V hV h => ?_
    comp_eq := fun g h U V W hU hV hW hdU hdV hdW A => ?_
    unit_eq := fun U hU h A => ?_
    braiding_eq := fun g B hB hB' V hV h A => ?_ }⟩
  · change ((d V h)⁻¹ • out g V hV A) ≫ into g V hV A = _
    rw [transition, divDim_eq h (hd0 V h) (hdim V h),
      closeLeft_preBraiding (cr g⁻¹ A) hV hV, Linear.smul_comp]
  · change into g V hV A ≫ _ ≫ ((d U hdU)⁻¹ • out g U hU A) = _
    rw [transition, divDim_eq hdV (hd0 V hdV) (hdim V hdV),
      closeLeft_preBraiding (cr g⁻¹ A) hU hV, ← Linear.smul_comp, ← Category.assoc,
      ← Category.assoc, hio g V hV hdV A, Category.id_comp]
    exact hio g U hU hdU A
  · symm
    change into g V hV A ≫ (Vᘁ : C) ◁ f.f ▷ V ≫ ((d V h)⁻¹ • out g V hV B) = _
    rw [Linear.comp_smul, Linear.comp_smul]
    refine (congrArg ((d V h)⁻¹ • ·) (crossIn_whisker_crossOut (hdim V h) _ _ f.f
      ((Crossing.functor a cr g⁻¹).map f).f
      (Crossing.isOver_map a cr g⁻¹ f _ (dual_mem hV)))).trans ?_
    exact inv_smul_smul₀ (hd0 V h) _
  · change ((cr g⁻¹ A).pt.2.β X hX).hom =
      into g V hV A ▷ X ≫ _ ≫ X ◁ ((d V h)⁻¹ • out g V hV A)
    rw [conjugateHalfBraiding, divDim_eq h (hd0 V h) (hdim V h),
      closeLeft_preBraiding_tensor (cr g⁻¹ A) hV hV hX]
    have h' := crossIn_crossOut (hdim V h) ((cr g⁻¹ A).e (Vᘁ : C) (dual_mem hV))
    simp only [into, out, Linear.smul_comp, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      Category.assoc]
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, h']
    simp [smul_smul, hd0 V h]
  · change (Crossing.μIso a cr g⁻¹ A B).hom.f = (into g V hV A ⊗ₘ into g V hV B) ≫
      tensorContraction V A.1 B.1 ≫ ((d V h)⁻¹ • out g V hV (A ⊗ B))
    have e := crossIn_tensor ((cr g⁻¹ A).e (Vᘁ : C) (dual_mem hV))
      ((cr g⁻¹ B).e (Vᘁ : C) (dual_mem hV)) ((cr g⁻¹ (A ⊗ B)).e (Vᘁ : C) (dual_mem hV))
      (Crossing.μIso a cr g⁻¹ A B).hom.f
      ((Crossing.isOver_μIso a cr g⁻¹ A B _ (dual_mem hV)).trans
        (Crossing.whiskerLeft_id_f_comp _ _ _))
    refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) (hio g V hV h (A ⊗ B)).symm).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e.symm)).trans
      (Category.assoc _ _ _)
  · change (Crossing.εIso a cr g⁻¹).hom.f =
      rcoev V ≫ (Vᘁ : C) ◁ (λ_ V).inv ≫ ((d V h)⁻¹ • out g V hV (𝟙_ γ.GCentre))
    have e := crossIn_unit ((cr g⁻¹ (𝟙_ γ.GCentre)).e (Vᘁ : C) (dual_mem hV))
      (Crossing.εIso a cr g⁻¹).hom.f
      ((Crossing.isOver_εIso a cr g⁻¹ _ (dual_mem hV)).trans
        (Crossing.whiskerLeft_id_f_comp _ _ _))
    refine (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (hio g V hV h (𝟙_ γ.GCentre)).symm).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans (Category.assoc _ _ _)
  · change compMap a cr g h A = into g U hU (cr h⁻¹ A).pt ≫
      (Uᘁ : C) ◁ (into h V hV A ▷ U) ≫ composition hU hV hW hdU hdV A ≫
        ((d W hdW)⁻¹ • out (h * g) W hW A)
    have h12 := γ.tensor_mem (dual_mem hU) (dual_mem hV)
    have h12' : γ.component (h * g)⁻¹ ((Uᘁ : C) ⊗ (Vᘁ : C)) := by rwa [mul_inv_rev]
    have hX := γ.tensor_mem hV hU
    have hc : closeLeft U (closeLeft V (preBraiding hW hX A ≫ (α_ V U _).hom)) =
        (α_ _ _ _).inv ≫ ((Uᘁ : C) ⊗ (Vᘁ : C)) ◁ preBraiding hW hX A ≫
          (α_ _ (V ⊗ U) _).inv ≫ nestedEv U V ▷ _ ≫ (λ_ _).hom := by
      simp only [closeLeft, nestedEv]; monoidal
    have P := crossIn_pair (hdim U hdU) (hdim V hdV)
      ((cr h⁻¹ A).e (Vᘁ : C) (dual_mem hV))
      ((cr g⁻¹ (cr h⁻¹ A).pt).e (Uᘁ : C) (dual_mem hU)) (compMap a cr g h A)
      (into (h * g) W hW A)
    rw [composition, divDim_eq hdU (hd0 U hdU) (hdim U hdU),
      divDim_eq hdV (hd0 V hdV) (hdim V hdV), hc,
      key_unit (cr (h * g)⁻¹ A) hW hX h12',
      e_compMap a cr (dual_mem hU) (dual_mem hV) h12 h12', Crossing.pairE_hom]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, MonoidalCategory.whiskerLeft_comp]
    simp only [smul_smul]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp] at P
    rw [reassoc_of% P]
    have hW' : into (h * g) W hW A ≫ out (h * g) W hW A = d W hdW • 𝟙 _ :=
      crossIn_crossOut (hdim W hdW) _
    rw [Linear.smul_comp, Category.assoc, hW', Linear.comp_smul, Category.comp_id, smul_smul,
      smul_smul]
    refine (one_smul k _).symm.trans (congrArg (· • _) ?_)
    have := hd0 U hdU
    have := hd0 V hdV
    have := hd0 W hdW
    field_simp
  · let T := Crossing.action a cr
    let J : (cr (1 : G)⁻¹ A).pt.1 ⟶ A.1 :=
      (eqToHom (congrArg (fun m => (cr m A).pt) (inv_one (G := G))) ≫ T.unitIso.hom.app A).f
    let J' : A.1 ⟶ (cr (1 : G)⁻¹ A).pt.1 :=
      (T.unitIso.inv.app A ≫
        eqToHom (congrArg (fun m => (T.F m).obj A) (inv_one (G := G)).symm)).f
    have hJ : J' ≫ J = 𝟙 A.1 := congrArg (fun m : A ⟶ A => m.f)
      (show (T.unitIso.inv.app A ≫
          eqToHom (congrArg (fun m => (T.F m).obj A) (inv_one (G := G)).symm)) ≫
        (eqToHom (congrArg (fun m => (T.F m).obj A) (inv_one (G := G))) ≫
          T.unitIso.hom.app A) = 𝟙 A by simp)
    have hU' : γ.component 1 (Uᘁ : C) := by simpa using dual_mem hU
    have he : ((cr (1 : G)⁻¹ A).e (Uᘁ : C) (dual_mem hU)).hom ≫ J ▷ (Uᘁ : C) =
        (A.2.β (Uᘁ : C) hU').inv := by
      refine Eq.trans (congrArg (_ ≫ ·) (comp_whiskerRight _ _ _)) ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((Crossing.isOver_congr (inv_one (G := G)) (fun m => cr m A) _ hU').trans
          (Crossing.whiskerLeft_id_f_comp _ A _))).trans ?_)
      exact (Crossing.isOver_unitIso a cr A _ hU').trans (Crossing.whiskerLeft_id_f_comp _ A _)
    have e : J' ≫ into 1 U hU A = unitMap hU A := by
      refine (congrArg (J' ≫ ·) (crossIn_of_comp _ (A.2.β (Uᘁ : C) hU') J he)).trans ?_
      exact (reassoc_of% hJ) _
    change J' = unitMap hU A ≫ ((d U h)⁻¹ • out 1 U hU A)
    rw [← e, Category.assoc, hio 1 U hU h A, Category.comp_id]
  · change preBraiding hV hB' A ≫ B.1 ◁ ((d V h)⁻¹ • out g V hV A) ≫
      ((cr g (cr g⁻¹ A).pt).e B.1 _).hom ≫
        ((Crossing.action a cr).invCompIso g |>.hom.app A).f ▷ B.1 = 𝟙 (A.1 ⊗ B.1)
    have hY := tensor_dual_mem hV hB'
    have P := pairE_invCompIso a cr hB' (dual_mem hV) hY A
    rw [Crossing.pairE_hom] at P
    have M := preBraiding_crossOut (hdim V h) ((cr g⁻¹ A).e (Vᘁ : C) (dual_mem hV))
      ((cr g (cr g⁻¹ A).pt).e B.1 hB')
      ((Crossing.action a cr).invCompIso g |>.hom.app A).f (A.2.β _ hY) P
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
    exact (congrArg ((d V h)⁻¹ • ·) M).trans (inv_smul_smul₀ (hd0 V h) _)

include hend in
/-- When every degree has an object of invertible left dimension the structure of the crossings is
the constructed one. -/
theorem isGCentreConstruction [IsIdempotentComplete C]
    (hne : ∀ g, Nonempty (DimensionedObject γ g)) :
    IsGCentreConstruction γ (Crossing.structure' a cr) := by
  obtain ⟨L⟩ := nonempty_crossingData a cr hend
  exact L.isGCentreConstruction hne fun _ _ => Iff.rfl

section Fusion

variable [IsSpherical C] (hγ : γ.IsGFusion k)

include hγ in
/-- In a spherical fusion graded category every degree has an object with invertible left
dimension. -/
theorem exists_isIso_dim (g : G) :
    ∃ V, γ.component g V ∧ IsIso (PivotalCategoryB.dim V) := by
  let _ := PivotalCategoryB.leftDualPairing (hγ.simples g ⟨0, hγ.rank_pos g⟩)
  refine ⟨_, (hγ.anchor g).mem, ?_⟩
  have h : PivotalCategoryB.dim (hγ.anchor g).V = (hγ.anchor g).d • 𝟙 (𝟙_ C) := by
    rw [PivotalCategoryB.dim, IsSpherical.leftTrace_eq_rightTrace, PivotalCategoryB.rightTrace_eq]
    exact (hγ.anchor g).loop
  rw [h]
  exact ⟨⟨(hγ.anchor g).d⁻¹ • 𝟙 _, by simp [smul_smul, (hγ.anchor g).d_ne_zero],
    by simp [smul_smul, (hγ.anchor g).d_ne_zero]⟩⟩

include hγ in
/-- A spherical fusion graded category is non-singular. -/
theorem nonempty_dimensionedObject (g : G) : Nonempty (DimensionedObject γ g) := by
  obtain ⟨V, hV, hd⟩ := exists_isIso_dim hγ g
  exact ⟨⟨V, hV, hd⟩⟩

include hγ in
omit [IsSpherical C] in
/-- The constructed structure exists on the centre of every non-singular pivotal fusion graded
category. -/
theorem exists_isGCentreConstruction (hne : ∀ g, Nonempty (DimensionedObject γ g)) :
    ∃ S : BraidedGCrossed k G γ.GCentre, IsGCentreConstruction γ S := by
  have := hγ.isIdempotentComplete
  exact ⟨_, isGCentreConstruction hγ.anchor
    (fun g A => Crossing.ofAnchor (hγ.anchor g) A) hγ.unit_end hne⟩

include hγ in
omit [IsSpherical C] in
/-- Composing two transitions gives the transition. -/
theorem transition_comp {g : G} {U V W : C} (hU : γ.component g U) (hV : γ.component g V)
    (hW : γ.component g W) (hdV : IsIso (PivotalCategoryB.dim V))
    (hdW : IsIso (PivotalCategoryB.dim W)) (A : γ.GCentre) :
    transition hV hW hdW A ≫ transition hU hV hdV A = transition hU hW hdW A := by
  have := hγ.isIdempotentComplete
  obtain ⟨v, hv0, hv⟩ := exists_dim_eq hγ.unit_end V hdV
  obtain ⟨w, hw0, hw⟩ := exists_dim_eq hγ.unit_end W hdW
  let c := Crossing.ofAnchor (hγ.anchor g⁻¹) A
  have h := crossIn_crossOut hv (c.e (Vᘁ : C) (dual_mem hV))
  simp only [transition, divDim_eq hdV hv0 hv, divDim_eq hdW hw0 hw, closeLeft_preBraiding c]
  rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, ← Category.assoc (crossIn _), h]
  simp [smul_smul, hv0]

end Fusion

end Centre

end DefectTQFT.GCentre
