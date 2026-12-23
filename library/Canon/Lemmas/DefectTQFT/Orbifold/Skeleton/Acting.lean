/-
Points of the discs that act on the lines at a point of a foam.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Combs

/-!
# Points on the discs at a point of a foam

A point on a disc of a foam, labelled by a central endomorphism of `A`, acts on each of the lines
around the disc.  At a point of the foam it does not matter on which of the two lines of the disc it
acts.

## Main definitions

* `DefectTQFT.ActedLine.act`: the action of an endomorphism of `A` on a line.
* `DefectTQFT.lineMap`: morphisms of the lines at a point of the foam.
* `DefectTQFT.faceAct`: the action of an endomorphism of `A` on one of them.

## Main results

* `DefectTQFT.IsPointLabel.act_eq`: it acts on both lines of a disc at a point alike.
-/

universe v u

noncomputable section

namespace DefectTQFT

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A M N : C}

/-- The endomorphism of the line `L` by which the endomorphism `γ` of `A` acts for one of the three
discs there: that of the edge of the triangle `0 < 1 < 2` of the line without the vertex `i`. -/
def ActedLine.act [MonObj A] (L : ActedLine A) (i : Fin 3) (γ : A ⟶ A) : L.X ⟶ L.X :=
  ![actRightBy (L.right true) γ, actLeftBy L.left γ, actRightBy (L.right false) γ] i

/-- A central element acts from the right through the coaction. -/
theorem coRight_counit [FrobeniusObj A] (r : M ⊗ A ⟶ M) {γ : A ⟶ A} (hγ : IsCentralEnd γ) :
    coRight r ≫ M ◁ (γ ≫ ε[A]) ≫ (ρ_ M).hom = actRightBy r γ := by
  have h : Δ[A] ≫ A ◁ (γ ≫ ε[A]) = γ ≫ (ρ_ A).inv := by
    rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hγ.comul_right, Category.assoc,
      ComonObj.comul_counit]
  simp only [coRight, actRightBy]
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (η[A] ≫ Δ[A]) ⊗≫ (r ▷ A ≫ M ◁ (γ ≫ ε[A])) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ M ◁ (η[A] ≫ Δ[A] ≫ A ◁ (γ ≫ ε[A])) ⊗≫ r ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- A central element acts from the left through the coaction. -/
theorem coLeft_counit [FrobeniusObj A] (l : A ⊗ N ⟶ N) {γ : A ⟶ A} (hγ : IsCentralEnd γ) :
    coLeft l ≫ (γ ≫ ε[A]) ▷ N ≫ (λ_ N).hom = actLeftBy l γ := by
  have h : Δ[A] ≫ (γ ≫ ε[A]) ▷ A = γ ≫ (λ_ A).inv := by
    rw [comp_whiskerRight, ← Category.assoc, hγ.comul_left, Category.assoc,
      ComonObj.counit_comul]
  simp only [coLeft, actLeftBy]
  calc
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ N ⊗≫ (A ◁ l ≫ (γ ≫ ε[A]) ▷ N) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A] ≫ (γ ≫ ε[A]) ▷ A) ▷ N ⊗≫ l ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h]; monoidal

/-- After a morphism for which the coactions on both lines agree central elements act alike. -/
theorem comp_actRightBy_eq_comp_actLeftBy [FrobeniusObj A] {Z : C} {r : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N}
    {f : Z ⟶ M ⊗ N} (hf : f ≫ coRight r ▷ N ≫ (α_ M A N).hom = f ≫ M ◁ coLeft l) {γ : A ⟶ A}
    (hγ : IsCentralEnd γ) : f ≫ actRightBy r γ ▷ N = f ≫ M ◁ actLeftBy l γ := by
  rw [← coRight_counit r hγ, ← coLeft_counit l hγ]
  calc
    _ = (f ≫ coRight r ▷ N ≫ (α_ M A N).hom) ≫ M ◁ (γ ≫ ε[A]) ▷ N ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [hf]; monoidal

section Points

variable [BraidedCategory C] [FrobeniusObj A]

/-- Morphisms of the four lines at a point, on one side of it. -/
def lineMap {N N' : Fin 4 → C} (φ : ∀ i, N i ⟶ N' i) :
    ∀ side, lineProduct N side ⟶ lineProduct N' side
  | true => φ 1 ⊗ₘ φ 3
  | false => φ 2 ⊗ₘ φ 0

/-- The index in the face without the vertex `l` of the vertex `v` of a tetrahedron. -/
def indexIn (l v : Fin 4) : Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 2, 0]] l v

/-- The endomorphism `γ` of `A` acts on the line to the face without the vertex `l`, for the disc of
the edge of this face without the vertex `v`. -/
def faceAct (L : Fin 4 → ActedLine A) (l v : Fin 4) (γ : A ⟶ A) (i : Fin 4) : (L i).X ⟶ (L i).X :=
  if i = l then (L i).act (indexIn l v) γ else 𝟙 _

variable {L : Fin 4 → ActedLine A} {γ : A ⟶ A}

/-- A point on a disc acts on both lines of the disc at a positive tetrahedron alike. -/
theorem IsPositiveLabel.act_eq (hγ : IsCentralEnd γ)
    {f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X} (hf : IsPositiveLabel L f) {i j : Fin 4}
    (h : i < j) : let φ i j := faceAct L (faceBefore i j) (faceBefore j i) γ
      (φ i j 2 ⊗ₘ φ i j 0) ≫ f ≫ (φ i j 1 ⊗ₘ φ i j 3) =
        (φ j i 2 ⊗ₘ φ j i 0) ≫ f ≫ (φ j i 1 ⊗ₘ φ j i 3) := by
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  intro φ
  rcases key i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := actRightBy_naturality hf.at01.symm γ
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at this
    change (actRightBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actRightBy _ γ)
    simpa using this
  · have := comp_actRightBy_eq_comp_actLeftBy hf.at02 hγ
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actLeftBy _ γ) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actRightBy _ γ ⊗ₘ 𝟙 _)
    simpa using this.symm
  · have := actLeftBy_naturality hf.at03.symm γ
    rw [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at this
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actLeftBy _ γ ⊗ₘ 𝟙 _) = (actLeftBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this.symm
  · have := actRightBy_naturality hf.at12.symm γ
    rw [actRightBy_actSecondRight, actRightBy_actSecondRight] at this
    change (𝟙 _ ⊗ₘ actRightBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actRightBy _ γ)
    simpa using this
  · have := hf.at13.actRightBy_eq γ
    change (actRightBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ actLeftBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this
  · have := actRightBy_naturality hf.at23.symm γ
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at this
    change (𝟙 _ ⊗ₘ actRightBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actRightBy _ γ ⊗ₘ 𝟙 _)
    simpa using this

/-- A point on a disc acts on both lines of the disc at a negative tetrahedron alike. -/
theorem IsNegativeLabel.act_eq (hγ : IsCentralEnd γ)
    {f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X} (hf : IsNegativeLabel L f) {i j : Fin 4}
    (h : i < j) : let φ i j := faceAct L (faceBefore i j) (faceBefore j i) γ
      (φ i j 1 ⊗ₘ φ i j 3) ≫ f ≫ (φ i j 2 ⊗ₘ φ i j 0) =
        (φ j i 1 ⊗ₘ φ j i 3) ≫ f ≫ (φ j i 2 ⊗ₘ φ j i 0) := by
  have key : ∀ i j : Fin 4, i < j → (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by decide
  intro φ
  rcases key i j h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := actRightBy_naturality hf.at01.symm γ
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at this
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actRightBy _ γ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ actRightBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this.symm
  · have := hf.at02.actRightBy_eq γ
    change (𝟙 _ ⊗ₘ actLeftBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (actRightBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this.symm
  · have := actLeftBy_naturality hf.at03.symm γ
    rw [actLeftBy_actFirstLeft, actLeftBy_actFirstLeft] at this
    change (actLeftBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actLeftBy _ γ ⊗ₘ 𝟙 _)
    simpa using this
  · have := actRightBy_naturality hf.at12.symm γ
    rw [actRightBy_actSecondRight, actRightBy_actSecondRight] at this
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actRightBy _ γ) = (𝟙 _ ⊗ₘ actRightBy _ γ) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this.symm
  · have := comp_actRightBy_eq_comp_actLeftBy hf.at13 hγ
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (actRightBy _ γ ⊗ₘ 𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actLeftBy _ γ)
    simpa using this
  · have := actRightBy_naturality hf.at23.symm γ
    rw [actRightBy_actFirstRight, actRightBy_actSecondRight] at this
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ actRightBy _ γ) = (actRightBy _ γ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)
    simpa using this.symm

/-- **A point on a disc acts on both lines of the disc alike.** -/
theorem IsPointLabel.act_eq (hγ : IsCentralEnd γ) {positive : Bool}
    {f : lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive}
    (hf : IsPointLabel L f) {i j : Fin 4} (h : i < j) :
    lineMap (faceAct L (faceBefore i j) (faceBefore j i) γ) (!positive) ≫ f ≫
        lineMap (faceAct L (faceBefore i j) (faceBefore j i) γ) positive =
      lineMap (faceAct L (faceBefore j i) (faceBefore i j) γ) (!positive) ≫ f ≫
        lineMap (faceAct L (faceBefore j i) (faceBefore i j) γ) positive := by
  cases positive
  exacts [IsNegativeLabel.act_eq hγ hf h, IsPositiveLabel.act_eq hγ hf h]

end Points

end DefectTQFT

end
