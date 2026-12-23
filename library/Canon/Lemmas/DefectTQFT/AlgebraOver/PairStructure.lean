import Canon.Lemmas.DefectTQFT.AlgebraOver.Induced
import Canon.Lemmas.DefectTQFT.Walls.Labels.Bimodules

/-!
# The bimodule structure induced on a bimodule over a pair

Let `F` and `G` be Frobenius algebras over `(A, B)`.  On an `F`–`G`-bimodule `X` the algebras `A`
and `B` act through `F` and through `G`.  For a bimodule over `(A, B)` these actions agree.

## Main result

* `DefectTQFT.isBimoduleOverPair_iff_existsUnique`.
-/

universe v u

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj BraidedCategory Walls
open TensorCat (FrobeniusAlgebraOver)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A B X : C}
  [MonObj A] [MonObj B]

/-- `TensorCat.IsBimoduleOverPair` says that an `F`–`G`-bimodule `X` carries one `A`–`B`-bimodule
structure that is compatible with the actions of `A` and `B` on `F` and on `G`:
`a(fx) = (af)x` and `(xg)b = x(gb)`, and also `(ax)g = x(ag)` and `f(xb) = (fb)x` after moving `A`
over `X`, and `B` under it. -/
theorem isBimoduleOverPair_iff_existsUnique {F G : FrobeniusAlgebraOver A B}
    (P : BimoduleStructure F.obj G.obj X) :
    TensorCat.IsBimoduleOverPair F.bimodule G.bimodule P ↔ ∃! Q : BimoduleStructure A B X,
      (A ◁ P.actLeft ≫ Q.actLeft = (α_ A F.obj X).inv ≫ F.bimodule.actLeft ▷ X ≫ P.actLeft ∧
        P.actRight ▷ B ≫ Q.actRight =
          (α_ X G.obj B).hom ≫ X ◁ G.bimodule.actRight ≫ P.actRight) ∧
      Q.actLeft ▷ G.obj ≫ P.actRight =
          (β_ A X).hom ▷ G.obj ≫ (α_ X A G.obj).hom ≫ X ◁ G.bimodule.actLeft ≫ P.actRight ∧
        F.obj ◁ Q.actRight ≫ P.actLeft =
          F.obj ◁ (β_ X B).hom ≫ (α_ F.obj B X).inv ≫ F.bimodule.actRight ▷ X ≫ P.actLeft := by
  have ha (F : FrobeniusAlgebraOver A B) :=
    (braiding_leftElement_mul F).trans (leftElement_mul F).symm
  have hb (F : FrobeniusAlgebraOver A B) :=
    (braiding_rightElement_mul F).trans (mul_rightElement F).symm
  have h₁ (q : A ⊗ X ⟶ X) : A ◁ P.actLeft ≫ q =
      (α_ A F.obj X).inv ≫ F.bimodule.actLeft ▷ X ≫ P.actLeft ↔
        q = inducedLeftA P.actLeft (leftElement F) := by
    rw [← leftElement_mul F]
    exact ⟨inducedLeftA_unique _ P.one_actLeft _ q, fun h =>
      h ▸ (inducedLeftA_compat _ P.mul_actLeft _ (ha F)).1⟩
  have h₂ (q : X ⊗ B ⟶ X) : P.actRight ▷ B ≫ q =
      (α_ X G.obj B).hom ≫ X ◁ G.bimodule.actRight ≫ P.actRight ↔
        q = inducedRightB P.actRight (rightElement G) := by
    rw [← mul_rightElement G]
    exact ⟨inducedRightB_unique _ P.actRight_one _ q, fun h =>
      h ▸ (inducedRightB_compat _ P.actRight_mul _ (hb G)).1⟩
  have h₃ (q : A ⊗ X ⟶ X) : q ▷ G.obj ≫ P.actRight =
      (β_ A X).hom ▷ G.obj ≫ (α_ X A G.obj).hom ≫ X ◁ G.bimodule.actLeft ≫ P.actRight ↔
        q = inducedRightA P.actRight (leftElement G) := by
    rw [← leftElement_mul G, ← cancel_epi (α_ A X G.obj).inv]
    refine ⟨inducedRightA_unique _ P.actRight_one _ q, fun h => h ▸ ?_⟩
    have h' := inducedRightA_compat _ P.actRight_mul _ (ha G)
    exact h'.1.symm.trans h'.2
  have h₄ (q : X ⊗ B ⟶ X) : F.obj ◁ q ≫ P.actLeft =
      F.obj ◁ (β_ X B).hom ≫ (α_ F.obj B X).inv ≫ F.bimodule.actRight ▷ X ≫ P.actLeft ↔
        q = inducedLeftB P.actLeft (rightElement F) := by
    rw [← mul_rightElement F, ← cancel_epi (α_ F.obj X B).hom]
    refine ⟨inducedLeftB_unique _ P.one_actLeft _ q, fun h => h ▸ ?_⟩
    have h' := inducedLeftB_compat _ P.mul_actLeft _ (hb F)
    exact h'.1.symm.trans h'.2
  simp only [h₁, h₂, h₃, h₄]
  constructor
  · rintro ⟨hl, hr⟩
    have : IsMonHom (leftElement F) :=
      ⟨one_leftElement F, by rw [tensorHom_def', Category.assoc, mul_leftElement]⟩
    have : IsMonHom (rightElement F) :=
      ⟨one_rightElement F, by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, mul_rightElement_eq]⟩
    obtain ⟨Q, hQl, hQr⟩ := exists_leftModule_bimodule P.actLeft P.one_actLeft P.mul_actLeft
      (leftElement F) (rightElement F) (hb F)
    refine ⟨Q, ⟨⟨hQl, hQr.trans hr.symm⟩, hQl.trans hl, hQr⟩, ?_⟩
    rintro ⟨q, q', _, _, _, _, _⟩ ⟨⟨h, -⟩, -, h'⟩
    obtain ⟨p, p', _, _, _, _, _⟩ := Q
    cases h.trans hQl.symm
    cases h'.trans hQr.symm
    rfl
  · rintro ⟨Q, ⟨⟨hl, hr⟩, hl', hr'⟩, -⟩
    exact ⟨hl.symm.trans hl', hr.symm.trans hr'⟩

end DefectTQFT
