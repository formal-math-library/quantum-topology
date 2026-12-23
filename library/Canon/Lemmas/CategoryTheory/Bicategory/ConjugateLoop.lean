/-
Conjugate 2-morphisms of adjunctions in a bicategory, units, counits and loops.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Conjugates, units and counits; the two loops of a 1-morphism with a two-sided adjoint

Let `adj₁ : l₁ ⊣ r₁` and `adj₂ : l₂ ⊣ r₂` be adjunctions in a bicategory between the same two
objects.  The conjugate `β : r₁ ⟶ r₂` of a 2-morphism `α : l₂ ⟶ l₁` is characterised by two
equations, one for the units and one for the counits.

For a 1-morphism `f` with a right adjoint `g`, a right adjoint `h` of `g` and an isomorphism
`a : f ≅ h`, there are two loops: the endomorphism `η_f ≫ a ▷ g ≫ ε_g` of the identity of the
source, and the endomorphism `η_g ≫ g ◁ a⁻¹ ≫ ε_f` of the identity of the target.  The last two
results compare the loops of two isomorphic 1-morphisms, for any two choices of the adjoints: the
loops differ by the comparison endomorphism `f ⟶ f`, inserted on the strand of `f`.

## Main results

* `CategoryTheory.Bicategory.Adjunction.unit_conjugateEquiv`,
  `CategoryTheory.Bicategory.Adjunction.conjugateEquiv_counit`: the conjugate and the units, the
  conjugate and the counits.
* `CategoryTheory.Bicategory.Adjunction.ofIsoLeft`: an adjunction carried along an isomorphism
  of its left adjoint.
* `CategoryTheory.Bicategory.loopComparison`: the comparison endomorphism.
* `CategoryTheory.Bicategory.sourceLoop_eq`, `CategoryTheory.Bicategory.targetLoop_eq`: the loops
  of two isomorphic 1-morphisms.
-/

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {c d : B}

section Conjugate

variable {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- The unit of the first adjunction followed by the conjugate of `α` is the unit of the second
adjunction followed by `α`. -/
theorem Adjunction.unit_conjugateEquiv (α : l₂ ⟶ l₁) :
    adj₁.unit ≫ l₁ ◁ conjugateEquiv adj₁ adj₂ α = adj₂.unit ≫ α ▷ r₂ := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ (adj₁.unit ▷ 𝟙 c ≫ (l₁ ≫ r₁) ◁ (adj₂.unit ≫ α ▷ r₂)) ⊗≫
          l₁ ◁ adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ (adj₂.unit ≫ α ▷ r₂) ⊗≫ leftZigzag adj₁.unit adj₁.counit ▷ r₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₁.left_triangle]
      bicategory

/-- The conjugate of `α` followed by the counit of the second adjunction is `α` followed by the
counit of the first adjunction. -/
theorem Adjunction.conjugateEquiv_counit (α : l₂ ⟶ l₁) :
    conjugateEquiv adj₁ adj₂ α ▷ l₂ ≫ adj₂.counit = r₁ ◁ α ≫ adj₁.counit := by
  rw [conjugateEquiv_apply']
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ adj₂.unit ▷ l₂ ⊗≫
          ((r₁ ◁ α ≫ adj₁.counit) ▷ (r₂ ≫ l₂) ≫ 𝟙 d ◁ adj₂.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ leftZigzag adj₂.unit adj₂.counit ⊗≫ (r₁ ◁ α ≫ adj₁.counit) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

end Conjugate

section Transport

variable {f f' : c ⟶ d} {g : d ⟶ c}

/-- An adjunction `f ⊣ g` carried along an isomorphism `e : f ≅ f'` of its left adjoint: the unit
is followed by `e`, the counit is preceded by the inverse of `e`. -/
def Adjunction.ofIsoLeft (adj : f ⊣ g) (e : f ≅ f') : f' ⊣ g where
  unit := adj.unit ≫ e.hom ▷ g
  counit := g ◁ e.inv ≫ adj.counit
  left_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ adj.unit ▷ f' ⊗≫ (e.hom ▷ (g ≫ f') ≫ f' ◁ g ◁ e.inv) ⊗≫
            f' ◁ adj.counit ⊗≫ 𝟙 _ := by
        dsimp only [leftZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f' ≫ (f ≫ g) ◁ e.inv) ⊗≫
            (e.hom ▷ (g ≫ f) ≫ f' ◁ adj.counit) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        bicategory
      _ = 𝟙 _ ⊗≫ 𝟙 c ◁ e.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ e.hom ▷ 𝟙 d ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, ← whisker_exchange]
        dsimp only [leftZigzag]
        bicategory
      _ = (λ_ f').hom ≫ (e.inv ≫ e.hom) ≫ (ρ_ f').inv := by
        rw [adj.left_triangle]
        bicategory
      _ = _ := by
        rw [Iso.inv_hom_id, Category.id_comp]
  right_triangle := by
    calc
      _ = 𝟙 _ ⊗≫ g ◁ adj.unit ⊗≫ g ◁ (e.hom ≫ e.inv) ▷ g ⊗≫ adj.counit ▷ g ⊗≫ 𝟙 _ := by
        dsimp only [rightZigzag]
        bicategory
      _ = 𝟙 _ ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]
        dsimp only [rightZigzag]
        bicategory
      _ = _ := by
        rw [adj.right_triangle]
        bicategory

end Transport

section Loops

variable {f f' : c ⟶ d} {g g' : d ⟶ c} {h h' : c ⟶ d}

/-- The comparison endomorphism of `f` attached to two 1-morphisms `f` and `f'`, each with a
right adjoint, a right adjoint of that adjoint and an isomorphism with it, and to an isomorphism
`e : f ≅ f'`: go to `f'` by `e`, to `h'`, back to `h` by the conjugate of the conjugate of
`e⁻¹`, and to `f`. -/
def loopComparison (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f' ⊣ g')
    (adj₂' : g' ⊣ h') (i' : f' ≅ h') (e : f ≅ f') : f ⟶ f :=
  e.hom ≫ i'.hom ≫ conjugateEquiv adj₂' adj₂ (conjugateEquiv adj₁ adj₁' e.inv) ≫ i.inv

variable (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f' ⊣ g') (adj₂' : g' ⊣ h')
  (i' : f' ≅ h') (e : f ≅ f')

/-- The loop of `f'` on the source object is the loop of `f` with the comparison endomorphism
inserted on the strand of `f`. -/
theorem sourceLoop_eq :
    adj₁'.unit ≫ i'.hom ▷ g' ≫ adj₂'.counit =
      adj₁.unit ≫ (loopComparison adj₁ adj₂ i adj₁' adj₂' i' e ≫ i.hom) ▷ g ≫ adj₂.counit := by
  have h₁ := Adjunction.unit_conjugateEquiv adj₁ adj₁' e.inv
  have h₂ := Adjunction.conjugateEquiv_counit adj₂' adj₂ (conjugateEquiv adj₁ adj₁' e.inv)
  calc
    _ = (adj₁'.unit ≫ e.inv ▷ g') ≫ (e.hom ≫ i'.hom) ▷ g' ≫ adj₂'.counit := by
      simp only [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc]
    _ = adj₁.unit ≫ (f ◁ conjugateEquiv adj₁ adj₁' e.inv ≫ (e.hom ≫ i'.hom) ▷ g') ≫
          adj₂'.counit := by
      rw [← h₁]
      simp only [Category.assoc]
    _ = adj₁.unit ≫ (e.hom ≫ i'.hom) ▷ g ≫
          conjugateEquiv adj₂' adj₂ (conjugateEquiv adj₁ adj₁' e.inv) ▷ g ≫ adj₂.counit := by
      rw [whisker_exchange, h₂]
      simp only [Category.assoc]
    _ = _ := by
      simp only [loopComparison, comp_whiskerRight, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]

/-- The loop of `f` on the target object is the loop of `f'` with the comparison endomorphism,
carried to `f'` along `e`, inserted on the strand of `f'`. -/
theorem targetLoop_eq :
    adj₂.unit ≫ g ◁ i.inv ≫ adj₁.counit =
      adj₂'.unit ≫ g' ◁ (i'.inv ≫ e.inv ≫ loopComparison adj₁ adj₂ i adj₁' adj₂' i' e ≫ e.hom) ≫
        adj₁'.counit := by
  have h₁ := Adjunction.unit_conjugateEquiv adj₂' adj₂ (conjugateEquiv adj₁ adj₁' e.inv)
  have h₂ := Adjunction.conjugateEquiv_counit adj₁ adj₁' e.inv
  calc
    _ = adj₂.unit ≫ g ◁ (i.inv ≫ e.hom) ≫ g ◁ e.inv ≫ adj₁.counit := by
      simp only [whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
    _ = adj₂.unit ≫ (g ◁ (i.inv ≫ e.hom) ≫ conjugateEquiv adj₁ adj₁' e.inv ▷ f') ≫
          adj₁'.counit := by
      rw [← h₂]
      simp only [Category.assoc]
    _ = adj₂'.unit ≫ g' ◁ conjugateEquiv adj₂' adj₂ (conjugateEquiv adj₁ adj₁' e.inv) ≫
          g' ◁ (i.inv ≫ e.hom) ≫ adj₁'.counit := by
      rw [whisker_exchange, ← Category.assoc adj₂'.unit, h₁]
      simp only [Category.assoc]
    _ = _ := by
      simp only [loopComparison, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- For one 1-morphism with one choice of adjoints, the comparison endomorphism attached to the
identity isomorphism is the identity. -/
theorem loopComparison_self :
    loopComparison adj₁ adj₂ i adj₁ adj₂ i (Iso.refl f) = 𝟙 f := by
  simp only [loopComparison, Iso.refl_hom, Iso.refl_inv, conjugateEquiv_id, Category.id_comp,
    Iso.hom_inv_id]

end Loops

end CategoryTheory.Bicategory
