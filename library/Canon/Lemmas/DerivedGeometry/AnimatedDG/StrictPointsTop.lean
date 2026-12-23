import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsSkeleta
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Families of points on a simplex extended by a point at the top

Let a subcomplex of `Δⁿ` contain every simplex that avoids the vertex `0`. A simplex outside it
has the algebra of the top simplex, so a family on the subcomplex and a point at the top that is
compatible with it give a family on the simplex.

* `DerivedGeometry.PointsFamilyOn.exists_extension_of_top`: the extension.
-/

universe u

open CategoryTheory Opposite Simplicial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ} {p : (Δ[n] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)}
  {B : SimplicialObject (CommAlgCat.{u} k)}

/-- The top simplex of the standard simplex. -/
abbrev topSimplex (n : ℕ) : (Δ[n] : SSet.{u}) _⦋n⦌ :=
  SSet.stdSimplex.objEquiv.symm (𝟙 _)

/-- A simplex of the standard simplex as an operator. -/
abbrev operatorOf {l : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj l) : op ⦋n⦌ ⟶ l :=
  (SSet.stdSimplex.objEquiv σ).op

theorem map_operatorOf {l : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj l) :
    (Δ[n] : SSet.{u}).map (operatorOf σ) (topSimplex n) = σ := by
  rw [SSet.stdSimplex.map_apply]
  simp

theorem operatorOf_map {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l) :
    operatorOf ((Δ[n] : SSet.{u}).map θ (topSimplex n)) = θ := by
  rw [operatorOf, SSet.stdSimplex.map_apply]
  simp

namespace PointsFamilyOn

/-- A family on a subcomplex that contains the simplices avoiding the vertex `0` extends by a
compatible point at the top simplex. -/
theorem exists_extension_of_top {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l), θ.unop.toOrderHom 0 ≠ 0 →
      (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l)
    (a : PointsFamilyOn p A B) (g : (diagramSource p (topSimplex n)).Ring →ₐ[k] B.obj (op ⦋n⦌))
    (hg : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l)
      (h : (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l),
        (B.map θ).hom.comp g =
          (a.value _ h).comp (diagramTransition p θ (topSimplex n))) :
    ∃ c : PointsFamily p B, c.restrict A.ι = a ∧ c.point (topSimplex n) = g := by
  classical
  have h₀ : ∀ {l : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj l), σ ∉ A.obj l →
      diagramSource p σ = diagramSource p (topSimplex n) := fun {l} σ hσ =>
    (congrArg (diagramSource p) (map_operatorOf σ)).symm.trans
      (diagramSource_map_of_zero p _ _ (by
        by_contra h
        exact hσ ((map_operatorOf σ) ▸ hA (operatorOf σ) h)))
  let val {l : SimplexCategoryᵒᵖ} (σ : (Δ[n] : SSet.{u}).obj l) :
      (diagramSource p σ).Ring →ₐ[k] B.obj l :=
    if h : σ ∈ A.obj l then a.value σ h else
      ((B.map (operatorOf σ)).hom.comp g).comp
        (eqToHom (h₀ σ h) : diagramSource p σ ⟶ diagramSource p (topSimplex n))
  have key : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l),
      (B.map θ).hom.comp g = (val ((Δ[n] : SSet.{u}).map θ (topSimplex n))).comp
        (diagramTransition p θ (topSimplex n)) := by
    intro l θ
    by_cases h : (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l
    · simp only [val, dif_pos h]
      exact hg θ h
    · have hθ : θ.unop.toOrderHom 0 = 0 := by
        by_contra h'
        exact h (hA θ h')
      simp only [val, dif_neg h]
      rw [operatorOf_map, diagramTransition_of_zero p θ _ hθ]
      have cancel : ∀ {a b : PolynomialAlgebraCat k} (e : a = b) {C : Type u} [CommRing C]
          [Algebra k C] (F : b.Ring →ₐ[k] C),
          F = (F.comp (eqToHom e : a ⟶ b)).comp (eqToHom e.symm : b ⟶ a) := by
        rintro a _ rfl C _ _ F
        rfl
      exact cancel _ _
  refine ⟨{ point := val, map_point := fun {l r} φ σ => ?_ },
    PointsFamily.ext (funext fun l => funext fun σ => dif_pos σ.2), ?_⟩
  · by_cases h : σ ∈ A.obj l
    · show (B.map φ).hom.comp (val σ) = (val ((Δ[n] : SSet.{u}).map φ σ)).comp _
      rw [show val σ = a.value σ h from dif_pos h,
        show val ((Δ[n] : SSet.{u}).map φ σ) = a.value _ (A.map φ h) from dif_pos _]
      exact a.map_value φ σ h
    · obtain ⟨θ, rfl⟩ : ∃ θ, (Δ[n] : SSet.{u}).map θ (topSimplex n) = σ := ⟨_, map_operatorOf σ⟩
      have hθ : θ.unop.toOrderHom 0 = 0 := by
        by_contra h'
        exact h (hA θ h')
      have e₁ := key θ
      have e₂ := key (θ ≫ φ)
      rw [B.map_comp, CommAlgCat.hom_comp, AlgHom.comp_assoc, e₁, diagramTransition_comp,
        diagramTransition_of_zero p θ _ hθ] at e₂
      rw [← AlgHom.comp_assoc] at e₂
      refine comp_eqToHom_injective (diagramSource_map_of_zero p θ _ hθ).symm (e₂.trans ?_)
      have congr : ∀ {x y : (Δ[n] : SSet.{u}).obj r} (e : x = y),
          val x = (val y).comp (eqToHom (congrArg (diagramSource p) e) :
            diagramSource p x ⟶ diagramSource p y) := by
        rintro x _ rfl
        rfl
      rw [congr (Functor.map_comp_apply (Δ[n] : SSet.{u}) θ φ (topSimplex n))]
      simp only [AlgHom.comp_assoc]
      refine congrArg (val _).comp ?_
      have fin : ∀ {a b x y : PolynomialAlgebraCat k} (e₁ : a = b) (f : b ⟶ x) (e₂ : x = y),
          AlgHom.comp (eqToHom e₂.symm : y ⟶ x) (eqToHom e₁ ≫ f ≫ eqToHom e₂) =
            AlgHom.comp f (eqToHom e₁ : a ⟶ b) := by
        rintro a _ x _ rfl f rfl
        show ((𝟙 _ ≫ f ≫ 𝟙 _) ≫ 𝟙 _ : a ⟶ x) = 𝟙 _ ≫ f
        simp
      exact fin _ _ _
  · have h := key (𝟙 _)
    rw [B.map_id, CommAlgCat.hom_id, AlgHom.id_comp, diagramTransition_of_zero p (𝟙 _) _ rfl] at h
    refine Eq.trans ?_ h.symm
    have congr : ∀ {x y : (Δ[n] : SSet.{u}) _⦋n⦌} (e : x = y),
        val x = (val y).comp (eqToHom (congrArg (diagramSource p) e) :
          diagramSource p x ⟶ diagramSource p y) := by
      rintro x _ rfl
      rfl
    exact congr (Functor.map_id_apply (Δ[n] : SSet.{u}) _ (topSimplex n)).symm

/-- Compatibility with some faces gives compatibility with the operators through them. -/
theorem map_comp_of_δ {N : ℕ} {p : (Δ[N + 1] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)}
    {A : (Δ[N + 1] : SSet.{u}).Subcomplex} (a : PointsFamilyOn p A B)
    (g : (diagramSource p (topSimplex (N + 1))).Ring →ₐ[k] B.obj (op ⦋N + 1⦌)) (j : Fin (N + 2))
    (hj : (Δ[N + 1] : SSet.{u}).map (SimplexCategory.δ j).op (topSimplex (N + 1)) ∈ A.obj _)
    (hg : (B.map (SimplexCategory.δ j).op).hom.comp g =
      (a.value _ hj).comp (diagramTransition p (SimplexCategory.δ j).op (topSimplex (N + 1))))
    {l : SimplexCategoryᵒᵖ} (θ : op ⦋N + 1⦌ ⟶ l) (hθ : ∀ x, θ.unop.toOrderHom x ≠ j)
    (h : (Δ[N + 1] : SSet.{u}).map θ (topSimplex (N + 1)) ∈ A.obj l) :
    (B.map θ).hom.comp g = (a.value _ h).comp (diagramTransition p θ (topSimplex (N + 1))) := by
  obtain ⟨φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' θ.unop j hθ
  obtain rfl : θ = (SimplexCategory.δ j).op ≫ φ.op := Quiver.Hom.unop_inj hφ
  rw [B.map_comp, CommAlgCat.hom_comp, AlgHom.comp_assoc, hg]
  exact a.map_comp_transition _ _ _ hj h

end PointsFamilyOn

end DerivedGeometry
