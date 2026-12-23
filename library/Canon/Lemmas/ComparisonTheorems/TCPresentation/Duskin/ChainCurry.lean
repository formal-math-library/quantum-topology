/-
Diagrams of chains of 2-cells on a product with the standard 1-simplex.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.FixedEnds

/-!
# Diagrams on a product with `Δ[1]` that are chains of modifications

A diagram of chains of 2-cells on `K ⊗ Δ[1]` is a given chain of modifications of diagrams of shape
`K` if its values on edges and on triangles are those of the chain.

* `ComparisonTheorems.TCPresentation.Chains.curry_eq_ofChain`
-/

universe u v w w'

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj)
open stdSimplex (obj₀Equiv)

namespace ComparisonTheorems.TCPresentation

variable {K L : SSet.{u}} {B : Type v} [Bicategory.{w, w'} B] {l : SimplexCategory}

/-- Equal pairs of isomorphisms have equal composites. -/
theorem iso_trans_symm_heq {C : Type*} [Category C] {x y z x' y' z' : C} (hx : x = x') (hy : y = y')
    (hz : z = z') {A : x ≅ y} {A' : x' ≅ y'} {D : z ≅ y} {D' : z' ≅ y'} (hA : A ≍ A')
    (hD : D ≍ D') : A ≪≫ D.symm ≍ A' ≪≫ D'.symm := by
  subst hx hy hz hA hD
  rfl

/-- Isomorphisms of functors are equal if their components are. -/
theorem natIso_heq_of_app {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D} (hF : F = F')
    (hG : G = G') {θ : F ≅ G} {θ' : F' ≅ G'} (H : ∀ i, θ.app i ≍ θ'.app i) : θ ≍ θ' := by
  subst hF hG
  exact heq_of_eq (Iso.ext (NatTrans.ext (funext fun i => congrArg Iso.hom (eq_of_heq (H i)))))

namespace Chains

section

variable {X Y : Diagrams K B} (F : Fin (l.len + 1) ⥤ (X ⟶ Y))
  {d : ∀ {x y : K _⦋0⦌}, Edge x y → ∀ _ : Fin (l.len + 1), X.as.obj x ⟶ Y.as.obj y}
  {A : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, X.as.map e ≫ (F.obj i).app y ≅ d e i}
  {C : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (F.obj i).app x ≫ Y.as.map e ≅ d e i}
  (hF : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (F.obj i).naturality e = A e i ≪≫ (C e i).symm)

include hF

/-- A transformation of diagrams of constant chains is a chain of modifications if its values are
those of the chain. -/
theorem heq_ofChain {D₀ D₁ : Diagrams K (Chains B l)} (h₀ : D₀ = constObj l X)
    (h₁ : D₁ = constObj l Y) {σ : D₀ ⟶ D₁} (h₂ : ∀ x, σ.app x ≍ F ⋙ appFunctor X Y x)
    {D : ∀ {x y : K _⦋0⦌}, Edge x y → (D₀.as.obj x ⟶ D₁.as.obj y)}
    (h₃ : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (D e).obj i ≍ d e i)
    {α : ∀ {x y : K _⦋0⦌} (e : Edge x y), D₀.as.map e ≫ σ.app y ≅ D e}
    {β : ∀ {x y : K _⦋0⦌} (e : Edge x y), σ.app x ≫ D₁.as.map e ≅ D e}
    (hα : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (α e).app i ≍ A e i)
    (hβ : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (β e).app i ≍ C e i)
    (hσ : ∀ {x y : K _⦋0⦌} (e : Edge x y), σ.naturality e = α e ≪≫ (β e).symm) :
    σ ≍ ofChain F := by
  subst h₀ h₁
  refine Diagrams.trans_heq rfl rfl h₂ fun {x y} e => ?_
  have hx := congrArg (· ≫ (constObj l Y).as.map e) (eq_of_heq (h₂ x))
  have hy := congrArg ((constObj l X).as.map e ≫ ·) (eq_of_heq (h₂ y))
  refine natIso_heq_of_app hy hx fun i => ?_
  rw [hσ]
  exact (iso_trans_symm_heq (congrArg (fun f => f.obj i) hy) (eq_of_heq (h₃ e i))
    (congrArg (fun f => f.obj i) hx) (hα e i) (hβ e i)).trans (heq_of_eq (hF e i).symm)

/-- A diagram of chains on `K ⊗ Δ[1]` is a chain of modifications if its values are those of the
chain. -/
theorem curry_eq_ofChain {Z : Diagram (tensorObj K Δ[1]) (Chains B l)}
    (h₀ : Curry.obj Z (obj₀Equiv.symm 0) = constObj l X)
    (h₁ : Curry.obj Z (obj₀Equiv.symm 1) = constObj l Y)
    (h₂ : ∀ x, Z.map (prodEdge (.id x) edge₁) ≍ F ⋙ appFunctor X Y x)
    (h₃ : ∀ {x y : K _⦋0⦌} (e : Edge x y) i, (Z.map (prodEdge e edge₁)).obj i ≍ d e i)
    (hA : ∀ {x y : K _⦋0⦌} (e : Edge x y) i,
      (Z.comp (prodTriangle (.compId e) (.idComp edge₁))).app i ≍ A e i)
    (hC : ∀ {x y : K _⦋0⦌} (e : Edge x y) i,
      (Z.comp (prodTriangle (.idComp e) (.compId edge₁))).app i ≍ C e i) :
    curry Z = arrowDiagram (ofChain F) := by
  refine ext_of_lt (fun i => ?_) (fun {i j} h h' => ?_) fun {i j l} _ _ h h' => by omega
  · fin_cases i
    · exact h₀
    · exact h₁
  · obtain ⟨rfl, rfl⟩ := eq_zero_one_of_lt h'
    exact heq_ofChain F hF h₀ h₁ (σ := Curry.map Z edge₁) h₂ h₃ hA hC fun _ => rfl

end

end Chains

end ComparisonTheorems.TCPresentation
