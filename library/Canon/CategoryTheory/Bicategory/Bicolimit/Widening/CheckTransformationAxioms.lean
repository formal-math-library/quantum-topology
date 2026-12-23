import Canon.CategoryTheory.Bicategory.Bicolimit
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace StrongTransAxioms

open CategoryTheory Bicategory

/-- The unit square of Figure A.1, as printed, for a strong
transformation `σ : F ⟶ G` of
pseudofunctors with `σ_f = (σ.naturality f).inv`: from `σ_a ≫ 𝟙` (the printed `I ∘ σ_a`) to
`𝟙 ≫ σ_a` (the printed `σ_a ∘ I`), the right unitor followed by the inverse left unitor equals
`ψ_a` whiskered by `σ_a`, then `σ_{𝟙 a}`, then `φ_a⁻¹` whiskered by `σ_a`.
See more: Schommer-Pries, thesis, Definition A.6 and Figure A.1, pp. 250–251.
Catalogue: qt-def-pseudonatural-transformation. -/
theorem naturality_id_printed {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {F G : Pseudofunctor B C} (σ : Pseudofunctor.StrongTrans F G)
    (a : B) :
    (ρ_ _).hom ≫ (λ_ _).inv =
      σ.app a ◁ (G.mapId a).inv ≫ (σ.naturality (𝟙 a)).inv ≫ (F.mapId a).hom ▷ σ.app a := by
  rw [Pseudofunctor.StrongTrans.naturality_id_inv]
  simp

/-- The composition octagon of Figure A.1, as printed, for a
strong transformation `σ : F ⟶ G`
of pseudofunctors with `σ_f = (σ.naturality f).inv`: from `σ_a ≫ (G f ≫ G g)` (the printed
`(G g ∘ G f) ∘ σ_a`) to `F (f ≫ g) ≫ σ_c` (the printed `σ_c ∘ F (g ∘ f)`), the short side
`ψ_{g,f}` whiskered by `σ_a`, then `σ_{g ∘ f}`, equals the long side: an associator, `σ_f`
whiskered by `G g`, an associator, `σ_g` whiskered by `F f`, an associator, and `φ_{g,f}`
whiskered by `σ_c`.
See more: Schommer-Pries, thesis, Definition A.6 and Figure A.1, pp. 250–251.
Catalogue: qt-def-pseudonatural-transformation. -/
theorem naturality_comp_printed {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] {F G : Pseudofunctor B C} (σ : Pseudofunctor.StrongTrans F G)
    {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    σ.app a ◁ (G.mapComp f g).inv ≫ (σ.naturality (f ≫ g)).inv =
      (α_ _ _ _).inv ≫ (σ.naturality f).inv ▷ G.map g ≫ (α_ _ _ _).hom ≫
        F.map f ◁ (σ.naturality g).inv ≫ (α_ _ _ _).inv ≫ (F.mapComp f g).inv ▷ σ.app c := by
  rw [Pseudofunctor.StrongTrans.naturality_comp_inv]
  simp

end StrongTransAxioms
