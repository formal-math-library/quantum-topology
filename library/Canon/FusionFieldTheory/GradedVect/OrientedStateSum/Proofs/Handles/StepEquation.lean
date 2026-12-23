/-
A handle step on a closed surface cut along a slab.
-/
import Canon.Lemmas.FusionFieldTheory.Boundary.LinearHoms
import Mathlib.Data.Fintype.BigOperators

/-!
# A handle on a cut surface

A closed surface cut before and after a slab has as vector the pasting of the cells of its three
parts. When the cell of the slab is the image under a linear map, natural in the surface of the
slab, of a cell at one circle, an equation at that circle is one of the vectors: the equation of
a 1-handle takes the vector of the cut to the sum of the vectors of the colours across it, that
of a 2-handle takes each of these to the vector of the cut, or to zero.

## Main definitions

* `FusionFieldTheory.Handles.slabVector`: the pasting of the cells of the three parts.

## Main results

* `FusionFieldTheory.Handles.slabVector_comp_whisker`: a cell at the slab acts on it alone.
* `FusionFieldTheory.Handles.slabVector_oneHandle`: **a 1-handle on a cut surface.**
* `FusionFieldTheory.Handles.slabVector_twoHandle`: **a 2-handle on a cut surface.**
* `FusionFieldTheory.Handles.slabVector_twoHandle_eq_zero`: **a 2-handle that kills.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q Q₁ Q₂ : FinBimodCat k C D}
  {p : o ⟶ Q₁} {q : Q₂ ⟶ o} {b₁ : Q₁ ⟶ o} {b₂ : Q₂ ⟶ o} (gp : 𝟙 o ⟶ p ≫ b₁) (gq : b₂ ⟶ q)

/-- The vector of a surface cut before and after a slab, from the cells of its parts. -/
def slabVector {d : Q₁ ⟶ Q₂} (γ : b₁ ⟶ d ≫ b₂) : 𝟙 o ⟶ p ≫ d ≫ q :=
  gp ≫ p ◁ (γ ≫ d ◁ gq)

/-- A cell at the slab acts on the vector through the cell of the slab alone. -/
theorem slabVector_comp_whisker {d d' : Q₁ ⟶ Q₂} (γ : b₁ ⟶ d ≫ b₂) (h : d ⟶ d') :
    slabVector gp gq γ ≫ p ◁ h ▷ q = slabVector gp gq (γ ≫ h ▷ b₂) := by
  simp only [slabVector, Category.assoc, ← Bicategory.whiskerLeft_comp,
    Bicategory.whisker_exchange]

/-- The vector is additive in the cell of the slab and commutes with scalars. -/
theorem slabVector_smul_sum {ι : Type*} [Fintype ι] {d : Q₁ ⟶ Q₂} (c : k)
    (γ : ι → (b₁ ⟶ d ≫ b₂)) :
    slabVector gp gq (c • ∑ i, γ i) = c • ∑ i, slabVector gp gq (γ i) := by
  have h₁ : p ◁ ((c • ∑ i, γ i) ≫ d ◁ gq) = c • ∑ i, p ◁ (γ i ≫ d ◁ gq) := by
    rw [Linear.smul_comp, Preadditive.sum_comp]
    exact ((Bicategory.precomp o p).map_smul (R := k) _ _).trans
      (congrArg (c • ·) ((Bicategory.precomp o p).map_sum _ _))
  rw [slabVector, h₁, Linear.comp_smul, Preadditive.comp_sum]
  rfl

variable {N : (Q ⟶ Q) ⥤ (Q₁ ⟶ Q₂)} {b b' : Q ⟶ o}
  (Λ : ∀ d : Q ⟶ Q, (b ⟶ d ≫ b') →ₗ[k] (b₁ ⟶ N.obj d ≫ b₂))
  (hΛ : ∀ {d d' : Q ⟶ Q} (γ : b ⟶ d ≫ b') (h : d ⟶ d'),
    Λ d' (γ ≫ h ▷ b') = Λ d γ ≫ N.map h ▷ b₂)

include hΛ

/-- **A 1-handle on a cut surface.** An equation of a 1-handle at the circle takes the vector of
the cut to the sum of the vectors across it. -/
theorem slabVector_oneHandle {G : Type*} [Fintype G] {d : Q ⟶ Q} (h : d ⟶ 𝟙 Q)
    (γ : b ⟶ d ≫ b') (A : G → (b ⟶ b')) (c : k)
    (heq : γ ≫ h ▷ b' ≫ (λ_ b').hom = c • ∑ g, A g) :
    slabVector gp gq (Λ d γ) ≫ p ◁ N.map h ▷ q =
      c • ∑ g, slabVector gp gq (Λ (𝟙 Q) (A g ≫ (λ_ b').inv)) := by
  have e : γ ≫ h ▷ b' = c • ∑ g, A g ≫ (λ_ b').inv := by
    rw [← Preadditive.sum_comp, ← Linear.smul_comp, ← heq, Category.assoc, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [slabVector_comp_whisker, ← hΛ, e, map_smul, map_sum, slabVector_smul_sum]

/-- **A 2-handle on a cut surface.** An equation of a 2-handle at the circle takes the vector
across it to a multiple of that of the cut. -/
theorem slabVector_twoHandle {d : Q ⟶ Q} (h : 𝟙 Q ⟶ d) (A : b ⟶ b') (γ : b ⟶ d ≫ b') (c : k)
    (heq : A ≫ (λ_ b').inv ≫ h ▷ b' = c • γ) :
    slabVector gp gq (Λ (𝟙 Q) (A ≫ (λ_ b').inv)) ≫ p ◁ N.map h ▷ q =
      c • slabVector gp gq (Λ d γ) := by
  rw [slabVector_comp_whisker, ← hΛ, Category.assoc, heq, map_smul]
  simpa using slabVector_smul_sum gp gq c fun _ : Fin 1 => Λ d γ

/-- **A 2-handle that kills.** If no non-zero cell goes to the cut, the vector across it goes to
zero. -/
theorem slabVector_twoHandle_eq_zero {d : Q ⟶ Q} (h : 𝟙 Q ⟶ d) (A : b ⟶ b')
    (hzero : ∀ f : b ⟶ d ≫ b', f = 0) :
    slabVector gp gq (Λ (𝟙 Q) (A ≫ (λ_ b').inv)) ≫ p ◁ N.map h ▷ q = 0 := by
  rw [slabVector_comp_whisker, ← hΛ, hzero (_ ≫ _), map_zero]
  simpa using slabVector_smul_sum gp gq (0 : k) fun _ : Fin 1 => (0 : b₁ ⟶ N.obj d ≫ b₂)

end FusionFieldTheory.Handles
