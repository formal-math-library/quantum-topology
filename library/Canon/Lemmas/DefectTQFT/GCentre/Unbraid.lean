import Canon.TensorCat.GCentre.Construction

/-!
# The way back from the crossing of the centre of a graded category

* `DefectTQFT.GCentre.unbraid`: for `V` and `X` of one degree, a morphism from `X ⊗ (Vᘁ ⊗ A ⊗ V)` to
  `A ⊗ X`.
* `DefectTQFT.GCentre.preBraiding_unbraid`, `DefectTQFT.GCentre.unbraid_preBraiding`: with
  `preBraiding` it makes the identity and the transitions.
-/

universe w' v u

noncomputable section

namespace DefectTQFT.GCentre

open CategoryTheory MonoidalCategory TensorCat

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The right coevaluation followed by the evaluation, divided by the left dimension. -/
theorem rcoev_comp_divided_ev (V : C) (hd : IsIso (PivotalCategoryB.dim V)) :
    rcoev V ≫ ε_ V (Vᘁ : C) ≫ inv (PivotalCategoryB.dim V) = 𝟙 _ := by
  rw [← Category.assoc, show rcoev V ≫ ε_ V (Vᘁ : C) = PivotalCategoryB.dim V by
    simp [rcoev, PivotalCategoryB.dim, PivotalCategoryB.leftTrace], IsIso.hom_inv_id]

variable [Preadditive C] [MonoidalPreadditive C] {γ : Grading G C} {g : G} {U V X : C}
  (hU : γ.component g U) (hV : γ.component g V) (hX : γ.component g X)
  (hd : IsIso (PivotalCategoryB.dim V)) (A : γ.GCentre)

/-- For `V` and `X` of one degree, the way back from `X ⊗ (Vᘁ ⊗ A ⊗ V)` to `A ⊗ X`: the inverse of
the half-braiding of `A` with `X ⊗ Vᘁ` followed by `d_V⁻¹` times the evaluation. -/
def unbraid : X ⊗ ((Vᘁ : C) ⊗ (A.1 ⊗ V)) ⟶ A.1 ⊗ X :=
  (α_ X (Vᘁ : C) (A.1 ⊗ V)).inv ≫ (α_ (X ⊗ (Vᘁ : C)) A.1 V).inv ≫
    (A.2.β _ (tensor_dual_mem hV hX)).inv ▷ V ≫ (α_ A.1 (X ⊗ (Vᘁ : C)) V).hom ≫
      A.1 ◁ ((α_ X (Vᘁ : C) V).hom ≫ X ◁ (ε_ V (Vᘁ : C) ≫ inv (PivotalCategoryB.dim V)) ≫
        (ρ_ X).hom)

/-- There and back again. -/
theorem preBraiding_unbraid : preBraiding hV hX A ≫ unbraid hV hX hd A = 𝟙 _ := by
  set σ := A.2.β _ (tensor_dual_mem hV hX)
  calc
    _ = A.1 ◁ ((ρ_ X).inv ≫ X ◁ rcoev V) ⊗≫ (σ.hom ≫ σ.inv) ▷ V ⊗≫
        A.1 ◁ X ◁ (ε_ V (Vᘁ : C) ≫ inv (PivotalCategoryB.dim V)) ⊗≫ 𝟙 _ := by
      simp only [preBraiding, unbraid]
      monoidal
    _ = 𝟙 _ ⊗≫ A.1 ◁ X ◁ (rcoev V ≫ ε_ V (Vᘁ : C) ≫ inv (PivotalCategoryB.dim V)) ⊗≫ 𝟙 _ := by
      rw [σ.hom_inv_id]
      monoidal
    _ = _ := by
      rw [rcoev_comp_divided_ev]
      monoidal

/-- Back from `V` and there to `U` is the transition from `V` to `U`. -/
theorem unbraid_preBraiding :
    unbraid hV hX hd A ≫ preBraiding hU hX A = X ◁ transition hU hV hd A := by
  set σ := A.2.β _ (tensor_dual_mem hV hX) with hσ
  set σ' := A.2.β _ (tensor_dual_mem hU hX) with hσ'
  set τ := A.2.β _ (tensor_dual_mem hU hV) with hτ
  set e : (Vᘁ : C) ⊗ V ⟶ 𝟙_ C := ε_ V (Vᘁ : C) ≫ inv (PivotalCategoryB.dim V) with he
  have h1 : γ.component 1 ((X ⊗ (Vᘁ : C)) ⊗ (V ⊗ (Uᘁ : C))) := by
    simpa using γ.tensor_mem (tensor_dual_mem hV hX) (tensor_dual_mem hU hV)
  let f : (X ⊗ (Vᘁ : C)) ⊗ (V ⊗ (Uᘁ : C)) ⟶ X ⊗ (Uᘁ : C) :=
    𝟙 _ ⊗≫ X ◁ e ▷ (Uᘁ : C) ⊗≫ 𝟙 _
  have n := A.2.naturality h1 (tensor_dual_mem hU hX) f
  rw [A.2.monoidal _ _ (tensor_dual_mem hV hX) (tensor_dual_mem hU hV) h1, ← hσ, ← hσ', ← hτ] at n
  have n' : (σ.hom ▷ (V ⊗ (Uᘁ : C)) ⊗≫ (X ⊗ (Vᘁ : C)) ◁ τ.hom ⊗≫ f ▷ A.1) =
      𝟙 _ ⊗≫ A.1 ◁ f ≫ σ'.hom := by
    rw [n]
    monoidal
  have key : σ.hom ▷ V ⊗≫ X ◁ transition hU hV hd A =
      𝟙 _ ⊗≫ A.1 ◁ X ◁ (e ≫ rcoev U) ⊗≫ σ'.hom ▷ U ⊗≫ 𝟙 _ := by
    calc
      _ = 𝟙 _ ⊗≫ (σ.hom ▷ (V ⊗ 𝟙_ C) ≫ _ ◁ V ◁ rcoev U) ⊗≫ (X ⊗ (Vᘁ : C)) ◁ τ.hom ▷ U ⊗≫
          f ▷ A.1 ▷ U ⊗≫ 𝟙 _ := by
        simp only [transition, divDim, closeLeft, preBraiding, f, he]
        monoidal
      _ = 𝟙 _ ⊗≫ A.1 ◁ X ◁ (Vᘁ : C) ◁ V ◁ rcoev U ⊗≫
          (σ.hom ▷ (V ⊗ (Uᘁ : C)) ⊗≫ (X ⊗ (Vᘁ : C)) ◁ τ.hom ⊗≫ f ▷ A.1) ▷ U ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
      _ = 𝟙 _ ⊗≫ A.1 ◁ X ◁ (((Vᘁ : C) ⊗ V) ◁ rcoev U ≫ e ▷ ((Uᘁ : C) ⊗ U)) ⊗≫
          σ'.hom ▷ U ⊗≫ 𝟙 _ := by
        rw [n']
        simp only [f]
        monoidal
      _ = _ := by
        rw [whisker_exchange]
        monoidal
  calc
    _ = 𝟙 _ ⊗≫ σ.inv ▷ V ≫
        (𝟙 _ ⊗≫ A.1 ◁ X ◁ (e ≫ rcoev U) ⊗≫ σ'.hom ▷ U ⊗≫ 𝟙 (X ⊗ ((Uᘁ : C) ⊗ (A.1 ⊗ U)))) := by
      simp only [unbraid, preBraiding]
      monoidal
    _ = 𝟙 _ ⊗≫ (σ.inv ≫ σ.hom) ▷ V ⊗≫ X ◁ transition hU hV hd A := by
      rw [← key]
      monoidal
    _ = _ := by
      rw [σ.inv_hom_id]
      monoidal

end DefectTQFT.GCentre
