import Canon.RepresentationTheory.Soergel.Diagrammatic.Generators
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The morphism of a layer, with strands at its left and right

A layer of a Soergel graph is a generator between strands. Its morphism is the one of the generator,
tensored with the identities of the strands.
-/

open CategoryTheory MonoidalCategory CoxeterMatrix.Realization

namespace ComplementaryLemmas.SoergelCalculus

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h]
  [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*} [Category C]
  [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)

/-- One more strand at the left of a layer. -/
theorem evalLayer_cons (s : B) (l : List B) (g : P.Generator) (r : List B) :
    G.evalLayer ⟨s :: l, g, r⟩ = G.obj s ◁ G.evalLayer ⟨l, g, r⟩ := by
  change (whiskerLeftIso (G.obj s) (G.wordAppendIso l (g.bottom ++ r)) ≪≫ (α_ _ _ _).symm).hom ≫
    (G.obj s ⊗ G.wordObj l) ◁ ((G.wordAppendIso _ r).hom ≫ G.evalGenerator g ▷ G.wordObj r ≫
      (G.wordAppendIso _ r).inv) ≫
    (whiskerLeftIso (G.obj s) (G.wordAppendIso l (g.top ++ r)) ≪≫ (α_ _ _ _).symm).inv =
    G.obj s ◁ ((G.wordAppendIso l (g.bottom ++ r)).hom ≫ G.wordObj l ◁ ((G.wordAppendIso _ r).hom ≫
      G.evalGenerator g ▷ G.wordObj r ≫ (G.wordAppendIso _ r).inv) ≫
        (G.wordAppendIso l (g.top ++ r)).inv)
  generalize (G.wordAppendIso _ r).hom ≫ G.evalGenerator g ▷ G.wordObj r ≫
      (G.wordAppendIso _ r).inv = F
  simp [tensor_whiskerLeft]

/-- The map of a layer with no strand at its left. -/
theorem evalLayer_nil (g : P.Generator) (r : List B) : G.evalLayer ⟨[], g, r⟩ =
    (G.wordAppendIso g.bottom r).hom ≫ G.evalGenerator g ▷ G.wordObj r ≫
      (G.wordAppendIso g.top r).inv := by
  change (λ_ _).inv ≫ 𝟙_ C ◁ ((G.wordAppendIso _ r).hom ≫ G.evalGenerator g ▷ G.wordObj r ≫
      (G.wordAppendIso _ r).inv) ≫ (λ_ _).hom = _
  simp [id_whiskerLeft]

/-- A start dot with strands at its right. -/
theorem evalLayer_startDot (s : B) (r : List B) :
    G.evalLayer ⟨[], .startDot s, r⟩ = (λ_ _).inv ≫ G.startDot s ▷ G.wordObj r := by
  rw [evalLayer_nil]
  change (λ_ _).inv ≫ (G.startDot s ≫ (ρ_ _).inv) ▷ G.wordObj r ≫
    (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm).inv = _
  simp

/-- An end dot with strands at its right. -/
theorem evalLayer_endDot (s : B) (r : List B) :
    G.evalLayer ⟨[], .endDot s, r⟩ = G.endDot s ▷ G.wordObj r ≫ (λ_ _).hom := by
  rw [evalLayer_nil]
  change (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm).hom ≫
    ((ρ_ _).hom ≫ G.endDot s) ▷ G.wordObj r ≫ (λ_ _).hom = _
  simp

/-- A merge vertex with strands at its right. -/
theorem evalLayer_merge (s : B) (r : List B) :
    G.evalLayer ⟨[], .merge s, r⟩ = (α_ _ _ _).inv ≫ G.merge s ▷ G.wordObj r := by
  rw [evalLayer_nil]
  change (whiskerLeftIso (G.obj s) (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
    (α_ _ _ _).symm).hom ≫ (G.obj s ◁ (ρ_ _).hom ≫ G.merge s ≫ (ρ_ _).inv) ▷ G.wordObj r ≫
      (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm).inv = _
  simp

/-- A split vertex with strands at its right. -/
theorem evalLayer_split (s : B) (r : List B) :
    G.evalLayer ⟨[], .split s, r⟩ = G.split s ▷ G.wordObj r ≫ (α_ _ _ _).hom := by
  rw [evalLayer_nil]
  change (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm).hom ≫
    ((ρ_ _).hom ≫ G.split s ≫ G.obj s ◁ (ρ_ _).inv) ▷ G.wordObj r ≫
      (whiskerLeftIso (G.obj s) (whiskerLeftIso (G.obj s) (λ_ _).symm ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm).inv = _
  simp

/-- A box with strands at its right. -/
theorem evalLayer_box (i : ℤ) (f : SymmetricAlgebra.doubledIntGrading k (Module.Dual k h) i)
    (r : List B) : G.evalLayer ⟨[], .box i f, r⟩ = G.polyLeft f (G.wordObj r) := by
  rw [evalLayer_nil]
  rfl

end ComplementaryLemmas.SoergelCalculus
