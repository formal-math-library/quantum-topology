import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Morphisms that postcomposition detects

In a bicategory let `l : A ⟶ C`, and let `p : A ⟶ D` factor through `l` up to isomorphism.
Suppose that `s : D ⟶ A` comes with a 2-cell `η` from the identity of `A` to `p ≫ s`, for instance
the unit of an adjunction.  If `b ◁ η` is invertible for a 1-cell `b : K ⟶ A`, then `b` is as good
as a 1-cell to `D`, and this file shows that postcomposition with `l` is injective on the 2-cells to
`b`.  It is bijective on them when `η` extends along `l`.

The case of interest is a localisation `l` with a functor `p` that inverts what `l` inverts: then
`l` does not change the morphisms to the objects at which `η` is invertible.

## Main results

* `CategoryTheory.Bicategory.whiskerRight_injective_of_unit`: injectivity.
* `CategoryTheory.Bicategory.whiskerRight_bijective_of_unit`: bijectivity.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {𝓑 : Type u} [Bicategory.{w, v} 𝓑] {K A C D : 𝓑} {l : A ⟶ C} {p : A ⟶ D} {s : D ⟶ A}
  {p' : C ⟶ D} {a b : K ⟶ A}

/-- Let `p` factor through `l`, and let `η` be a 2-cell from the identity to `p ≫ s` that stays a
monomorphism before `b`.  Then postcomposition with `l` is injective on 2-cells to `b`. -/
theorem whiskerRight_injective_of_unit (e : l ≫ p' ≅ p) (η : 𝟙 A ⟶ p ≫ s) [Mono (b ◁ η)] :
    Function.Injective fun χ : a ⟶ b => χ ▷ l := by
  intro χ ψ (h : χ ▷ l = ψ ▷ l)
  have h₁ : χ ▷ (l ≫ p') = ψ ▷ (l ≫ p') := by rw [whiskerRight_comp, whiskerRight_comp, h]
  have h₂ : χ ▷ p = ψ ▷ p := by
    rw [← cancel_epi (a ◁ e.hom), whisker_exchange, whisker_exchange, h₁]
  have h₃ : χ ▷ 𝟙 A = ψ ▷ 𝟙 A := by
    rw [← cancel_mono (b ◁ η), ← whisker_exchange, ← whisker_exchange, whiskerRight_comp,
      whiskerRight_comp, h₂]
  simpa using h₃

/-- Let `p` factor through `l`, and let `η` be a 2-cell from the identity to `p ≫ s` that is
invertible before `b` and extends along `l` to a 2-cell `η'`.  Then postcomposition with `l` is
bijective on 2-cells to `b`. -/
theorem whiskerRight_bijective_of_unit (e : l ≫ p' ≅ p) (η : 𝟙 A ⟶ p ≫ s) [IsIso (b ◁ η)]
    (η' : 𝟙 C ⟶ p' ≫ s ≫ l) (h : l ◁ η' = (ρ_ l).hom ≫ (λ_ l).inv ≫ η ▷ l ≫ (α_ p s l).hom ≫
      e.inv ▷ (s ≫ l) ≫ (α_ l p' (s ≫ l)).hom) :
    Function.Bijective fun χ : a ⟶ b => χ ▷ l := by
  refine ⟨whiskerRight_injective_of_unit e η, fun φ => ?_⟩
  let ψ : a ≫ p ⟶ b ≫ p :=
    a ◁ e.inv ≫ (α_ a l p').inv ≫ φ ▷ p' ≫ (α_ b l p').hom ≫ b ◁ e.hom
  let u : ∀ x : K ⟶ A, x ⟶ (x ≫ p) ≫ s := fun x => (ρ_ x).inv ≫ x ◁ η ≫ (α_ x p s).inv
  let T : ∀ x : K ⟶ A, ((x ≫ p) ≫ s) ≫ l ≅ (x ≫ l) ≫ p' ≫ s ≫ l := fun x =>
    α_ (x ≫ p) s l ≪≫ whiskerRightIso (whiskerLeftIso x e.symm ≪≫ (α_ x l p').symm) (s ≫ l) ≪≫
      α_ (x ≫ l) p' (s ≫ l)
  have hx : ∀ x : K ⟶ A, (x ≫ l) ◁ η' = (ρ_ (x ≫ l)).hom ≫ u x ▷ l ≫ (T x).hom := fun x => by
    rw [comp_whiskerLeft, h]
    simp only [u, T, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom]
    bicategory
  have key := whisker_exchange φ η'
  rw [hx, hx, rightUnitor_naturality_assoc, Category.assoc, cancel_epi, Category.assoc] at key
  have hT : (T a).hom ≫ φ ▷ (p' ≫ s ≫ l) ≫ (T b).inv = ψ ▷ s ▷ l := by
    simp only [T, ψ, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
    bicategory
  have : IsIso (u b) := inferInstance
  refine ⟨u a ≫ ψ ▷ s ≫ inv (u b), ?_⟩
  have hl : (u a ≫ ψ ▷ s ≫ inv (u b)) ▷ l ≫ u b ▷ l = φ ≫ u b ▷ l := by
    rw [← cancel_mono (T b).hom, Category.assoc φ, ← key, ← comp_whiskerRight]
    simp [← hT]
  exact (cancel_mono (u b ▷ l)).1 hl

end CategoryTheory.Bicategory
