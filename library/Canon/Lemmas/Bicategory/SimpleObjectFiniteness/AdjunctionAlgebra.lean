/-
The algebra of endomorphisms of an adjunction.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.EssSurj

/-!
# The algebra of an adjunction

An adjunction `l ⊣ r` makes `l ≫ r` an algebra of `EndCat a`; it is separable when the counit has
a section, and the adjunction then splits every algebra isomorphic to it.

* `CategoryTheory.Bicategory.adjunctionAlgebra`: the algebra.
* `CategoryTheory.Bicategory.isSeparableAlgebra_adjunctionAlgebra`: separability.
* `CategoryTheory.Bicategory.exists_monadSplitting_of_iso`: the splitting of an isomorphic algebra.
-/

noncomputable section

universe w w' v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w', v} B] {a b : B} {l : a ⟶ b} {r : b ⟶ a}
  (adj : Bicategory.Adjunction l r)

/-- The multiplication of the monad of an adjunction. -/
def adjunctionMul : (l ≫ r) ≫ l ≫ r ⟶ l ≫ r :=
  (α_ l r (l ≫ r)).hom ≫ l ◁ (α_ r l r).inv ≫ l ◁ (adj.counit ▷ r) ≫ l ◁ (λ_ r).hom

theorem adjunctionMul_one :
    (l ≫ r) ◁ adj.unit ≫ adjunctionMul adj = (ρ_ (l ≫ r)).hom := by
  calc _ = 𝟙 _ ⊗≫ l ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        simp only [adjunctionMul]; bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

theorem adjunctionMul_one' :
    adj.unit ▷ (l ≫ r) ≫ adjunctionMul adj = (λ_ (l ≫ r)).hom := by
  calc _ = 𝟙 _ ⊗≫ leftZigzag adj.unit adj.counit ▷ r ⊗≫ 𝟙 _ := by
        simp only [adjunctionMul]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

theorem adjunctionMul_assoc :
    adjunctionMul adj ▷ (l ≫ r) ≫ adjunctionMul adj =
      (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom ≫ (l ≫ r) ◁ adjunctionMul adj ≫ adjunctionMul adj := by
  calc _ = 𝟙 _ ⊗≫ l ◁ (adj.counit ▷ (r ≫ l) ≫ (𝟙 b) ◁ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
        simp only [adjunctionMul]; bicategory
    _ = _ := by rw [← whisker_exchange]; simp only [adjunctionMul]; bicategory

/-- The algebra of an adjunction in the category of 1-endomorphisms. -/
def adjunctionAlgebra : Mon (EndCat a) where
  X := EndCat.of (l ≫ r)
  mon :=
    { one := adj.unit
      mul := adjunctionMul adj
      one_mul := adjunctionMul_one adj
      mul_one := adjunctionMul_one' adj
      mul_assoc := (Iso.inv_comp_eq (α_ (l ≫ r) (l ≫ r) (l ≫ r))).2 (adjunctionMul_assoc adj)
        |>.symm }

theorem adjunctionMul_section (sec : 𝟙 b ⟶ r ≫ l) :
    adjunctionMul adj ≫ l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv =
        (l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv) ▷ (l ≫ r) ≫
          (α_ (l ≫ r) (l ≫ r) (l ≫ r)).hom ≫ (l ≫ r) ◁ adjunctionMul adj ∧
      adjunctionMul adj ≫ l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv =
        (l ≫ r) ◁ (l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv) ≫
          (α_ (l ≫ r) (l ≫ r) (l ≫ r)).inv ≫ adjunctionMul adj ▷ (l ≫ r) := by
  constructor
  · calc _ = 𝟙 _ ⊗≫ l ◁ ((𝟙 b) ◁ adj.counit ≫ sec ▷ 𝟙 b) ▷ r ⊗≫ 𝟙 _ := by
          simp only [adjunctionMul]; bicategory
      _ = _ := by rw [whisker_exchange]; simp only [adjunctionMul]; bicategory
  · calc _ = 𝟙 _ ⊗≫ l ◁ (adj.counit ▷ 𝟙 b ≫ (𝟙 b) ◁ sec) ▷ r ⊗≫ 𝟙 _ := by
          simp only [adjunctionMul]; bicategory
      _ = _ := by rw [← whisker_exchange]; simp only [adjunctionMul]; bicategory

/-- A section of the counit makes the algebra of the adjunction separable. -/
theorem isSeparableAlgebra_adjunctionAlgebra {sec : 𝟙 b ⟶ r ≫ l}
    (hsec : sec ≫ adj.counit = 𝟙 (𝟙 b)) :
    TensorCat.IsSeparableAlgebra (adjunctionAlgebra adj).X := by
  obtain ⟨h1, h2⟩ := adjunctionMul_section adj sec
  refine ⟨l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv, ?_, h1.symm,
    h2.symm⟩
  change (l ◁ ((λ_ r).inv ≫ sec ▷ r ≫ (α_ r l r).hom) ≫ (α_ l r (l ≫ r)).inv) ≫
    adjunctionMul adj = 𝟙 (l ≫ r)
  calc _ = 𝟙 _ ⊗≫ l ◁ (sec ≫ adj.counit) ▷ r ⊗≫ 𝟙 _ := by
        simp only [adjunctionMul]; bicategory
    _ = _ := by rw [hsec]; bicategory

/-- An adjunction splits every algebra isomorphic to its own. -/
theorem exists_monadSplitting_of_iso {R : Mon (EndCat a)} (φ : adjunctionAlgebra adj ≅ R) :
    letI := monadOfAlgebra R
    ∃ S : MonadSplitting R.X.hom l r, S.adj = adj := by
  let _ := monadOfAlgebra R
  let e : EndCat.of (l ≫ r) ≅ R.X := (Mon.forget (EndCat a)).mapIso φ
  let ψ : l ≫ r ≅ R.X.hom :=
    ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
  refine ⟨{ adj := adj, ψ := ψ, unit_ψ := φ.hom.isMonHom_hom.one_hom, mul_ψ := ?_ }, rfl⟩
  have h : adjunctionMul adj ≫ ψ.hom =
      ((l ≫ r) ◁ ψ.hom ≫ ψ.hom ▷ R.X.hom) ≫ monadMul R.X.hom := φ.hom.isMonHom_hom.mul_hom
  simp only [adjunctionMul, Category.assoc] at h
  rw [h, whisker_exchange_assoc]

end CategoryTheory.Bicategory
