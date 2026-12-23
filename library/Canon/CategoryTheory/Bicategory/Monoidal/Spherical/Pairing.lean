import Canon.CategoryTheory.Bicategory.Pivotal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Mates and the cyclicity of the right planar trace

The counit and unit laws of conjugate 2-morphisms, and the cyclicity of the right planar trace
of a planar pivotal 2-category, from which the spherical traces inherit theirs.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

section Mates

variable {B : Type u} [Bicategory.{w, v} B]

/-- The counit law of a conjugate: for adjunctions `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and `α : l₂ ⟶ l₁`,
`(r₁ ◁ α) ≫ ε₁ = (α^* ▷ l₂) ≫ ε₂`, `α^* : r₁ ⟶ r₂` the conjugate of `α`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.2.1 (the mates of condition C5), pdf p. 47.

Catalogue: qt-def-trace-pairing-on-hom-sets. -/
theorem whiskerLeft_comp_counit_eq_conjugateEquiv {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    r₁ ◁ α ≫ adj₁.counit = conjugateEquiv adj₁ adj₂ α ▷ l₂ ≫ adj₂.counit := by
  rw [conjugateEquiv_apply']
  symm
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l₂ ⊗≫ r₁ ◁ α ▷ r₂ ▷ l₂ ⊗≫
          (adj₁.counit ▷ (r₂ ≫ l₂) ≫ 𝟙 d ◁ adj₂.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l₂ ⊗≫
          r₁ ◁ (α ▷ (r₂ ≫ l₂) ≫ l₁ ◁ adj₂.counit) ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ r₁ ◁ α ⊗≫ adj₁.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, leftZigzag]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

/-- The unit law of a conjugate: for adjunctions `l₁ ⊣ r₁`, `l₂ ⊣ r₂` and `α : l₂ ⟶ l₁`,
`η₁ ≫ (l₁ ◁ α^*) = η₂ ≫ (α ▷ r₂)`, `α^* : r₁ ⟶ r₂` the conjugate of `α`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.2.1 (the mates of condition C5), pdf p. 47.

Catalogue: qt-def-trace-pairing-on-hom-sets. -/
theorem unit_comp_whiskerLeft_conjugateEquiv {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    adj₁.unit ≫ l₁ ◁ conjugateEquiv adj₁ adj₂ α = adj₂.unit ≫ α ▷ r₂ := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ (adj₁.unit ▷ 𝟙 c ≫ (l₁ ≫ r₁) ◁ adj₂.unit) ⊗≫ l₁ ◁ r₁ ◁ α ▷ r₂ ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ adj₂.unit ⊗≫ (adj₁.unit ▷ (l₂ ≫ r₂) ≫ (l₁ ≫ r₁) ◁ α ▷ r₂) ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ adj₂.unit ⊗≫ α ▷ r₂ ⊗≫ leftZigzag adj₁.unit adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, leftZigzag]
      bicategory
    _ = _ := by
      rw [adj₁.left_triangle]
      bicategory

/-- Sliding a right whiskering past the identification `p ≫ x = p ≫ y` along `x = y`.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
Definition 2.2.2 (the trace reads `f** = f` along an identity 2-morphism), pdf p. 48.

Catalogue: qt-def-trace-pairing-on-hom-sets. -/
theorem eqToHom_whiskerLeft_comp_whiskerRight {a b : B} {x y : a ⟶ b} (e : x = y)
    {p q : b ⟶ a} (τ : p ⟶ q) :
    eqToHom (congrArg (p ≫ ·) e) ≫ τ ▷ y = τ ▷ x ≫ eqToHom (congrArg (q ≫ ·) e) := by
  subst e
  simp

end Mates

namespace PlanarPivotal

variable {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B) {a b : B}

/-- Cyclicity of the right planar trace: `tr_R(α ≫ β) = tr_R(β ≫ α)` for `α : f ⟹ g`,
`β : g ⟹ f`, `f, g : a ⟶ b`, in any planar pivotal 2-category. It uses the counit law of the
mate `α^* : g* ⟹ f*` and condition C5 (the right mate of `α` is its left mate).
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds,
pdf p. 58, proof of Proposition 2.3.14.

Catalogue: qt-def-trace-pairing-on-hom-sets. -/
theorem rightTrace_comp_comm {f g : a ⟶ b} (α : f ⟶ g) (β : g ⟶ f) :
    P.rightTrace (α ≫ β) = P.rightTrace (β ≫ α) := by
  have hA := whiskerLeft_comp_counit_eq_conjugateEquiv (P.adj g) (P.adj f) α
  have hB := unit_comp_whiskerLeft_conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g))
    (conjugateEquiv (P.adj g) (P.adj f) α)
  have hρ : conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g))
      (conjugateEquiv (P.adj g) (P.adj f) α) =
        eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm := by
    rw [P.mate_eq α, Equiv.apply_symm_apply]
  rw [hρ] at hB
  have hC := eqToHom_whiskerLeft_comp_whiskerRight (P.dual_dual g)
    (conjugateEquiv (P.adj g) (P.adj f) α)
  symm
  unfold rightTrace
  calc
    _ = (P.adj (P.dual g)).unit ≫ eqToHom (congrArg (P.dual g ≫ ·) (P.dual_dual g)) ≫
          P.dual g ◁ β ≫ P.dual g ◁ α ≫ (P.adj g).counit := by
      simp only [whiskerLeft_comp, Category.assoc]
    _ = (P.adj (P.dual g)).unit ≫ eqToHom (congrArg (P.dual g ≫ ·) (P.dual_dual g)) ≫
          conjugateEquiv (P.adj g) (P.adj f) α ▷ g ≫ P.dual f ◁ β ≫ (P.adj f).counit := by
      rw [hA, whisker_exchange_assoc]
    _ = ((P.adj (P.dual g)).unit ≫ conjugateEquiv (P.adj g) (P.adj f) α ▷ P.dual (P.dual g)) ≫
          eqToHom (congrArg (P.dual f ≫ ·) (P.dual_dual g)) ≫
          P.dual f ◁ β ≫ (P.adj f).counit := by
      rw [reassoc_of% hC, Category.assoc]
    _ = _ := by
      rw [← hB]
      simp only [whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]

end PlanarPivotal

end CategoryTheory.Bicategory
