/-
Arrows of the nerve of a category.
-/
import Canon.InfinityCat.FinPointed
import Canon.Lemmas.AlgebraicTopology.AssocNullSection
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Arrows of the nerve of a category

A simplex of the simplicial set of arrows of the nerve of a category is a natural transformation
between two strings of morphisms.

## Main results

* `Checks.CubeEnvelope.hom_ext_arrows`: maps to the arrows are determined by the two ends and by
  the arrows at the vertices.
* `Checks.CubeEnvelope.exists_natTrans`: the natural transformation of a simplex.
* `Checks.CubeEnvelope.ofArrows`: the arrows of pointed finite sets as arrows of their nerve.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory MonoidalClosed InfinityCat SSet
open SSet.AssocSemiInert (curry_comp_evalArrow edgeOfArrowVertex_curry)

noncomputable section

namespace Checks.CubeEnvelope

/-- A map to the arrows of a strict Segal simplicial set is determined by the sources, the targets
and the arrows at the vertices. -/
theorem hom_ext_arrows {K X : SSet.{u}} [X.IsStrictSegal] {f g : K ⟶ (ihom Δ[1]).obj X}
    (h₀ : f ≫ evalArrow X 0 = g ≫ evalArrow X 0) (h₁ : f ≫ evalArrow X 1 = g ≫ evalArrow X 1)
    (hv : ∀ v : K _⦋0⦌, edgeOfArrowVertex (f.app _ v) = edgeOfArrowVertex (g.app _ v)) :
    f = g := by
  obtain ⟨F, rfl⟩ : ∃ F : Δ[1] ⊗ K ⟶ X, curry F = f := ⟨uncurry f, curry_uncurry f⟩
  obtain ⟨G, rfl⟩ : ∃ G : Δ[1] ⊗ K ⟶ X, curry G = g := ⟨uncurry g, curry_uncurry g⟩
  simp only [curry_comp_evalArrow, edgeOfArrowVertex_curry] at h₀ h₁ hv
  have key : (β_ K Δ[1]).hom ≫ F = (β_ K Δ[1]).hom ≫ G := by
    refine cylinder_hom_ext h₀ h₁ fun x => ?_
    rw [← component_eq_app_σ, ← component_eq_app_σ]
    exact hv x
  exact congrArg curry ((cancel_epi (β_ K Δ[1]).hom).1 key)

variable {D : Type u} [Category.{v} D] {m : ℕ}

/-- The edge of a simplex between two of its vertices. -/
def simplexEdge {i j : Fin (m + 1)} (h : i ≤ j) :
    Edge (stdSimplex.obj₀Equiv.{u}.symm i) (stdSimplex.obj₀Equiv.symm j) :=
  Edge.mk (stdSimplex.edge m i j h) (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    (SSet.stdSimplex.ext _ _ fun k => by fin_cases k; rfl)

/-- The edges of a string of morphisms are its maps. -/
theorem homEquiv_simplexEdge_map (F : ComposableArrows D m) {i j : Fin (m + 1)} (h : i ≤ j) :
    nerve.homEquiv (C := D) ((simplexEdge h).map
      ((SSet.yonedaEquiv (X := nerve D) (n := ⦋m⦌)).symm F)) = F.map (homOfLE h) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- A simplex of arrows is a natural transformation from its sources to its targets. -/
theorem exists_natTrans (a : Δ[m] ⟶ (ihom Δ[1]).obj (nerve D)) {F₀ F₁ : ComposableArrows D m}
    (h₀ : a ≫ evalArrow _ 0 = SSet.yonedaEquiv.symm F₀)
    (h₁ : a ≫ evalArrow _ 1 = SSet.yonedaEquiv.symm F₁) :
    ∃ α : F₀ ⟶ F₁, ∀ i, edgeOfArrowVertex (a.app _ (stdSimplex.obj₀Equiv.symm i)) =
      ComposableArrows.mk₁ (α.app i) := by
  obtain ⟨A, rfl⟩ : ∃ A : Δ[1] ⊗ Δ[m] ⟶ nerve D, curry A = a := ⟨uncurry a, curry_uncurry a⟩
  simp only [curry_comp_evalArrow, edgeOfArrowVertex_curry] at h₀ h₁ ⊢
  let H : Δ[m] ⊗ Δ[1] ⟶ nerve D := (β_ Δ[m] Δ[1]).hom ≫ A
  let α : F₀ ⟶ F₁ :=
    { app := fun i => nerve.homEquiv (componentEdge H h₀ h₁ (stdSimplex.obj₀Equiv.symm i))
      naturality := fun i j f => by
        have h := homEquiv_map_comp_componentEdge H h₀ h₁ (simplexEdge (leOfHom f))
        rw [homEquiv_simplexEdge_map, homEquiv_simplexEdge_map] at h
        exact h }
  refine ⟨α, fun i => ?_⟩
  refine Eq.trans ?_ (((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _))).symm
  rfl

/-- The arrows of pointed finite sets as arrows of their nerve. -/
def ofArrows : nerve (Arrow FinPtd.{1}) ⟶ (ihom Δ[1]).obj NFin.{1} :=
  curry ((β_ Δ[1] (nerve (Arrow FinPtd.{1}))).hom ≫
    nerveHomotopy (D := FinPtd.{1}) Arrow.leftToRight)

/-- The sources of the arrows. -/
theorem ofArrows_comp_evalArrow_zero :
    ofArrows ≫ evalArrow NFin.{1} 0 = nerveMap (Arrow.leftFunc (C := FinPtd.{1})) := by
  rw [ofArrows, curry_comp_evalArrow]
  exact ι₀_nerveHomotopy (D := FinPtd.{1}) Arrow.leftToRight

/-- The targets of the arrows. -/
theorem ofArrows_comp_evalArrow_one :
    ofArrows ≫ evalArrow NFin.{1} 1 = nerveMap (Arrow.rightFunc (C := FinPtd.{1})) := by
  rw [ofArrows, curry_comp_evalArrow]
  exact ι₁_nerveHomotopy (D := FinPtd.{1}) Arrow.leftToRight

/-- The edge of an arrow is the arrow. -/
theorem edgeOfArrowVertex_ofArrows (f : Arrow FinPtd.{1}) :
    edgeOfArrowVertex (ofArrows.app _ (nerveEquiv.symm f)) = ComposableArrows.mk₁ f.hom :=
  (edgeOfArrowVertex_curry _ _).trans (component_nerveHomotopy Arrow.leftToRight f)

end Checks.CubeEnvelope
