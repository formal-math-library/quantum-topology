import Canon.HigherCat.HomotopyTwoCategory
import Canon.Lemmas.ComplementaryLemmas.ZeroLineTwoCategory
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoints in the 2-category of the line and the zero space

In the 2-category whose 1-morphisms are the line and the zero space over the field with two
elements, every arrow has an adjoint, which is the same space: the line is adjoint to the line and
the zero space to the zero space, with zero maps as unit and counit. So the zero space has an
adjoint and is not invertible.

## Main statements

* `ComplementaryLemmas.ZeroLine.nonempty_adjunction_iff`: which arrows are adjoint.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace

namespace ComplementaryLemmas.ZeroLine

section Bicategory

variable {B : Type*} [Bicategory B] (L : ∀ {a b : B}, (a ⟶ b) → Bool)
  (hc : ∀ {a b c : B} (p : a ⟶ b) (q : b ⟶ c), L (p ≫ q) = (L p && L q))
  (hu : ∀ a : B, L (𝟙 a) = true)

include hc hu

/-- Let some 1-morphisms of a 2-category be marked, identities among them and a composite exactly
when its two factors are. If isomorphisms between marked 1-morphisms factor through marked ones
only, then a left adjoint is marked exactly when its right adjoint is. -/
theorem eq_of_adjunction
    (hf : ∀ {a b : B} {f g h : a ⟶ b} (u : f ⟶ h) (v : h ⟶ g), IsIso (u ≫ v) → L f = true →
      L h = true) {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g) : L f = L g := by
  have e₁ : adj.unit ▷ f ≫ ⊗𝟙.hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
  have e₂ : g ◁ adj.unit ≫ ⊗𝟙.hom ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle
  rw [Bool.eq_iff_iff]
  constructor <;> intro h
  · have h' := hf (adj.unit ▷ f) (⊗𝟙.hom ≫ f ◁ adj.counit) (by rw [e₁]; infer_instance)
      (by rw [hc, hu, h, Bool.and_self])
    simpa only [hc, h, Bool.and_true, Bool.true_and] using h'
  · have h' := hf (g ◁ adj.unit) (⊗𝟙.hom ≫ adj.counit ▷ g) (by rw [e₂]; infer_instance)
      (by rw [hc, hu, h, Bool.and_self])
    simpa only [hc, h, Bool.and_true, Bool.true_and] using h'

/-- Let some 1-morphisms of a 2-category be marked, identities among them and a composite exactly
when its two factors are. If marked 1-morphisms are isomorphic in one way and a 1-morphism that is
not marked has one 2-morphism to any other, then two 1-morphisms in opposite directions are adjoint
when both are marked or neither is. -/
theorem nonempty_adjunction_of_eq
    (hi : ∀ {a b : B} {f g : a ⟶ b}, L f = true → L g = true → Nonempty (f ≅ g))
    (h₁ : ∀ {a b : B} {f g : a ⟶ b} (u v : f ⟶ g), IsIso u → IsIso v → u = v)
    (h₀ : ∀ {a b : B} {f g : a ⟶ b}, L f = false → Subsingleton (f ⟶ g))
    (hn : ∀ {a b : B} (f g : a ⟶ b), Nonempty (f ⟶ g)) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (h : L f = L g) : Nonempty (f ⊣ g) := by
  cases hf : L f with
  | true =>
    have hg := h.symm.trans hf
    obtain ⟨η⟩ := hi (hu a) (show L (f ≫ g) = true by rw [hc, hf, hg, Bool.and_self])
    obtain ⟨ε⟩ := hi (show L (g ≫ f) = true by rw [hc, hf, hg, Bool.and_self]) (hu b)
    exact ⟨{ unit := η.hom
             counit := ε.hom
             left_triangle := h₁ _ _ (leftZigzagIso η ε).isIso_hom inferInstance
             right_triangle := h₁ _ _ (rightZigzagIso η ε).isIso_hom inferInstance }⟩
  | false =>
    have hg := h.symm.trans hf
    obtain ⟨η⟩ := hn (𝟙 a) (f ≫ g)
    obtain ⟨ε⟩ := hn (g ≫ f) (𝟙 b)
    exact ⟨{ unit := η
             counit := ε
             left_triangle := (h₀ (by rw [hc, hf, Bool.and_false])).elim _ _
             right_triangle := (h₀ (by rw [hc, hg, Bool.false_and])).elim _ _ }⟩

end Bicategory

/-- An isomorphism between lines does not factor through the zero space. -/
theorem isLine_of_isIso_comp {a b : space.Obj} {f g h : ArrowCat space a b} (u : f ⟶ h)
    (v : h ⟶ g) (hi : IsIso (u ≫ v)) (hf : isLine f = true) : isLine h = true := by
  have h₁ := (val_eq_of_isIso ((toSpace a b).map (u ≫ v))).1.trans hf
  rw [Functor.map_comp] at h₁
  exact (((toSpace a b).map u).2 (Bool.and_eq_true_iff.1 h₁).1).2

/-- Two arrows in opposite directions are adjoint exactly when they are both the line or both the
zero space. -/
theorem nonempty_adjunction_iff (hS : IsNFoldSegal space) {a b : space.Obj}
    (f : ArrowCat space a b) (g : ArrowCat space b a) :
    letI := homotopyTwoCategory space hS
    Nonempty (Bicategory.Adjunction (a := a) (b := b) f g) ↔ isLine f = isLine g := by
  let := homotopyTwoCategory space hS
  refine ⟨fun ⟨adj⟩ => eq_of_adjunction (B := space.Obj) (fun f => isLine f)
    (isLine_horizontalComp hS) isLine_unitArrow isLine_of_isIso_comp adj,
    nonempty_adjunction_of_eq (B := space.Obj) (fun f => isLine f)
      (isLine_horizontalComp hS) isLine_unitArrow
      (fun hf hg => (nonempty_iso_iff _ _).2 (hf.trans hg.symm))
      (fun u v _ _ => hom_eq_of_isIso u v) (fun h => subsingleton_hom (Or.inl h)) nonempty_hom⟩

end ComplementaryLemmas.ZeroLine
