/-
Degrees of the naturality squares of pseudonatural transformations.
-/
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Coherence
import Canon.Lemmas.ComplementaryLemmas.UnitCoherence.Tensor

/-!
# Degrees of squares

A square `u ≫ x' ≅ x ≫ v` marks its side `x` if the other three sides are marked. If the sides `x`
of the squares of a pseudonatural transformation are marked in this way by the squares at the chosen
equivalences with one object, then all its squares have degree one.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace ComplementaryLemmas.UnitCoherence

open Marked (mark)

variable {M : Type u} [Bicategory.{w, v} M]

section Square

variable {I P P' P₀ Q Q' Q₀ : M} [Pointed I P] [Pointed I P'] [Pointed I P₀] [Pointed I Q]
  [Pointed I Q'] [Pointed I Q₀]

/-- The marking of a side of a square by the other sides. -/
@[reducible] def markOfSquare {u : P ⟶ P'} {v : Q ⟶ Q'} {x : P ⟶ Q} {x' : P' ⟶ Q'} [Marked I u]
    [Marked I v] [Marked I x'] (n : u ≫ x' ≅ x ≫ v) : Marked I x :=
  ⟨whiskerLeftIso x (mark I v).symm ≪≫ (α_ x v _).symm ≪≫ whiskerRightIso n.symm _ ≪≫
    mark I (u ≫ x')⟩

/-- The square that marks a side has degree one. -/
theorem deg_markOfSquare {u : P ⟶ P'} {v : Q ⟶ Q'} {x : P ⟶ Q} {x' : P' ⟶ Q'} [Marked I u]
    [Marked I v] [Marked I x'] (n : u ≫ x' ≅ x ≫ v) :
    letI : Marked I x := markOfSquare n
    deg I n.hom = 1 := by
  let _ : Marked I x := markOfSquare n
  refine deg_eq ?_
  have h : mark I x = whiskerLeftIso x (mark I v).symm ≪≫ (α_ x v _).symm ≪≫
    whiskerRightIso n.symm _ ≪≫ mark I (u ≫ x') := rfl
  rw [act_one, mark_comp I x v, h]
  simp

/-- The marking of an inverse 1-cell by the counit. -/
@[reducible] def markOfCounit {x : P ⟶ Q} {y : Q ⟶ P} [Marked I x] (ε : y ≫ x ≅ 𝟙 Q) :
    Marked I y :=
  ⟨whiskerLeftIso y (mark I x).symm ≪≫ (α_ y x _).symm ≪≫ whiskerRightIso ε _ ≪≫ λ_ _⟩

/-- The counit that marks an inverse 1-cell has degree one. -/
theorem deg_markOfCounit {x : P ⟶ Q} {y : Q ⟶ P} [Marked I x] (ε : y ≫ x ≅ 𝟙 Q) :
    letI : Marked I y := markOfCounit ε
    deg I ε.hom = 1 := by
  let _ : Marked I y := markOfCounit ε
  refine deg_eq ?_
  have h : mark I y = whiskerLeftIso y (mark I x).symm ≪≫ (α_ y x _).symm ≪≫
    whiskerRightIso ε _ ≪≫ λ_ _ := rfl
  rw [act_one, mark_comp I y x, mark_id, h]
  simp

/-- A square has degree one if the squares that compare its ends with one square do. -/
theorem deg_square {u : P ⟶ P'} {v : Q ⟶ Q'} {x : P ⟶ Q} {x' : P' ⟶ Q'} {x₀ : P₀ ⟶ Q₀}
    {s : P ⟶ P₀} {s' : P' ⟶ P₀} {r : Q ⟶ Q₀} {r' : Q' ⟶ Q₀} [Marked I u] [Marked I v] [Marked I x]
    [Marked I x'] [Marked I x₀] [Marked I s] [Marked I s'] [Marked I r] [Marked I r']
    {n : u ≫ x' ≅ x ≫ v} {n₁ : s ≫ x₀ ≅ x ≫ r} {n₂ : s' ≫ x₀ ≅ x' ≫ r'} {φ : u ≫ s' ⟶ s}
    {ψ : v ≫ r' ⟶ r}
    (h : φ ▷ x₀ ≫ n₁.hom = (α_ _ _ _).hom ≫ u ◁ n₂.hom ≫ (α_ _ _ _).inv ≫ n.hom ▷ r' ≫
      (α_ _ _ _).hom ≫ x ◁ ψ)
    (h₁ : deg I n₁.hom = 1) (h₂ : deg I n₂.hom = 1) (hφ : deg I φ = 1) (hψ : deg I ψ = 1) :
    deg I n.hom = 1 := by
  simpa [h₁, h₂, hφ, hψ] using (congrArg (deg I) h).symm

end Square

/-- The squares of a pseudonatural transformation at the sides of a triangle. -/
theorem naturality_triangle {B : Type*} [Bicategory B] {F G : B ⥤ᵖ M} (θ : F ⟶ G) {b b' b₀ : B}
    (f : b ⟶ b') {t : b ⟶ b₀} {t' : b' ⟶ b₀} (m : f ≫ t' ⟶ t) :
    ((F.mapComp f t').inv ≫ F.map₂ m) ▷ θ.app b₀ ≫ (θ.naturality t).hom =
      (α_ _ _ _).hom ≫ F.map f ◁ (θ.naturality t').hom ≫ (α_ _ _ _).inv ≫
        (θ.naturality f).hom ▷ G.map t' ≫ (α_ _ _ _).hom ≫
          θ.app b ◁ ((G.mapComp f t').inv ≫ G.map₂ m) := by
  have h := θ.naturality_comp f t'
  have h' := θ.naturality_naturality m
  have e : (θ.naturality (f ≫ t')).hom = (F.mapComp f t').hom ▷ θ.app b₀ ≫ (α_ _ _ _).hom ≫
      F.map f ◁ (θ.naturality t').hom ≫ (α_ _ _ _).inv ≫ (θ.naturality f).hom ▷ G.map t' ≫
        (α_ _ _ _).hom ≫ θ.app b ◁ (G.mapComp f t').inv := by
    rw [← cancel_mono (θ.app b ◁ (G.mapComp f t').hom), h]
    simp
  rw [comp_whiskerRight, Category.assoc, h', e]
  simp

end ComplementaryLemmas.UnitCoherence
