/-
The vectors of surfaces cut in three parts, and steps between such cuts.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepEquation

/-!
# Surfaces cut in three parts

Let a closed surface be cut along two slices, so that the cells of its parts paste along two
triangles to the cell of the whole. Then, up to the two isomorphisms of the triangles, its vector
is `FusionFieldTheory.Handles.slabVector` of the cells of the parts. If a step between two such
surfaces is a cell at the middle part, an equation of that cell is one of the vectors, with one
constant for all the outer parts.

## Main results

* `FusionFieldTheory.Handles.comp_eq_slabVector`: **the vector of a surface cut in three.**
* `FusionFieldTheory.Handles.exists_forall_comp_eq_smul_sum`: a step that spreads a cut.
* `FusionFieldTheory.Handles.exists_forall_comp_eq_smul`: a step that closes a cut.
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q₁ Q₂ : FinBimodCat k C D}
  {p : o ⟶ Q₁} {q : Q₂ ⟶ o} {b₁ : Q₁ ⟶ o} {b₂ : Q₂ ⟶ o}

/-- **The vector of a surface cut in three.** -/
theorem comp_eq_slabVector {d : Q₁ ⟶ Q₂} {θ₁₃ : Q₁ ⟶ o} {θ₀₃ : o ⟶ o} (gp : 𝟙 o ⟶ p ≫ b₁)
    (γ : b₁ ⟶ d ≫ b₂) (γ₂₃ : b₂ ⟶ q ≫ 𝟙 o) (γ₁₃ : b₁ ⟶ θ₁₃ ≫ 𝟙 o) (γ₀₃ : 𝟙 o ⟶ θ₀₃ ≫ 𝟙 o)
    (j : θ₁₃ ≅ d ≫ q) (i : θ₀₃ ≅ p ≫ θ₁₃)
    (h₁₃ : γ₁₃ ≫ j.hom ▷ 𝟙 o = γ ≫ d ◁ γ₂₃ ≫ (α_ d q (𝟙 o)).inv)
    (h₀₃ : γ₀₃ ≫ i.hom ▷ 𝟙 o = gp ≫ p ◁ γ₁₃ ≫ (α_ p θ₁₃ (𝟙 o)).inv) :
    γ₀₃ ≫ (ρ_ θ₀₃).hom ≫ i.hom ≫ p ◁ j.hom = slabVector gp (γ₂₃ ≫ (ρ_ q).hom) γ := by
  have h₁₃' : γ₁₃ ≫ (ρ_ θ₁₃).hom ≫ j.hom = γ ≫ d ◁ (γ₂₃ ≫ (ρ_ q).hom) := by
    rw [← Bicategory.rightUnitor_naturality, reassoc_of% h₁₃,
      Bicategory.rightUnitor_comp, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp]
  rw [← Category.assoc (ρ_ θ₀₃).hom, ← Bicategory.rightUnitor_naturality, Category.assoc,
    reassoc_of% h₀₃, Bicategory.rightUnitor_comp, Category.assoc, Iso.inv_hom_id_assoc,
    ← Bicategory.whiskerLeft_comp, ← Bicategory.whiskerLeft_comp, h₁₃']
  rfl

variable {d d' : Q₁ ⟶ Q₂} (h : d ⟶ d') {S S' : o ⟶ o} (e : S ≅ p ≫ d ≫ q)
  (e' : S' ≅ p ≫ d' ≫ q) (u : S ⟶ S') (hu : u ≫ e'.hom = e.hom ≫ p ◁ h ▷ q)

include hu

/-- A step at the middle part acts on a vector through the cell of that part alone. -/
theorem comp_step {gp : 𝟙 o ⟶ p ≫ b₁} {gq : b₂ ⟶ q} {γ : b₁ ⟶ d ≫ b₂} {v : 𝟙 o ⟶ S}
    (hv : v ≫ e.hom = slabVector gp gq γ) :
    v ≫ u ≫ e'.hom = slabVector gp gq (γ ≫ h ▷ b₂) := by
  rw [hu, reassoc_of% hv, slabVector_comp_whisker]

/-- **A step that spreads a cut.** One constant serves all the surfaces with these middle
parts. -/
theorem exists_forall_comp_eq_smul_sum {X G : Type*} [Fintype G] (gp : X → (𝟙 o ⟶ p ≫ b₁))
    (gq : X → (b₂ ⟶ q)) (γ : b₁ ⟶ d ≫ b₂) (γ' : G → (b₁ ⟶ d' ≫ b₂)) {c : k}
    (heq : γ ≫ h ▷ b₂ = c • ∑ y, γ' y) (v : X → (𝟙 o ⟶ S)) (v' : X → G → (𝟙 o ⟶ S'))
    (hv : ∀ x, v x ≫ e.hom = slabVector (gp x) (gq x) γ)
    (hv' : ∀ x y, v' x y ≫ e'.hom = slabVector (gp x) (gq x) (γ' y)) :
    ∃ a : k, ∀ x, v x ≫ u = a • ∑ y, v' x y := by
  refine ⟨c, fun x => (cancel_mono e'.hom).1 ?_⟩
  rw [Category.assoc, comp_step h e e' u hu (hv x), heq, slabVector_smul_sum, Linear.smul_comp,
    Preadditive.sum_comp]
  simp only [hv']

/-- **A step that closes a cut.** One constant serves all the surfaces with these middle
parts. -/
theorem exists_forall_comp_eq_smul {X G : Type*} (gp : X → (𝟙 o ⟶ p ≫ b₁))
    (gq : X → (b₂ ⟶ q)) (γ : G → (b₁ ⟶ d ≫ b₂)) (γ' : b₁ ⟶ d' ≫ b₂) {c : k}
    (heq : ∀ y, γ y ≫ h ▷ b₂ = c • γ') (v : X → G → (𝟙 o ⟶ S)) (v' : X → (𝟙 o ⟶ S'))
    (hv : ∀ x y, v x y ≫ e.hom = slabVector (gp x) (gq x) (γ y))
    (hv' : ∀ x, v' x ≫ e'.hom = slabVector (gp x) (gq x) γ') :
    ∃ a : k, ∀ x y, v x y ≫ u = a • v' x := by
  refine ⟨c, fun x y => (cancel_mono e'.hom).1 ?_⟩
  rw [Category.assoc, comp_step h e e' u hu (hv x y), heq y, Linear.smul_comp, hv']
  simpa using slabVector_smul_sum (gp x) (gq x) c fun _ : Fin 1 => γ'

end FusionFieldTheory.Handles
