/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedBalancing
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.OperadicNerveColimit

/-!
# The coefficients of marked factorization homology

Marked factorization homology is determined by its restriction to marked discs.  Its value `φ` on
the turn of the marked disc satisfies `φ_{m ⊙ a} = E_{m,a} ∘ (φ_m ⊙ θ_a⁻¹)`.  With `θ_a` in the
place of `θ_a⁻¹` this is true only if the square of the twist acts trivially on the module category.

## Main results

* `FactorizationHomology.IsMarkedFactorizationHomologyOf.exists_isInvertibleEdge`
* `FactorizationHomology.IsMarkedFactorizationHomologyOf.coherence_twist_iff`
-/

universe w v u v' u'

open CategoryTheory MonoidalCategory Simplicial InfinityCat InfinityCat.OperadicNerve
open scoped MonoidalRightAction

noncomputable section

namespace TensorCat.BraidedModuleCategory

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {N : Type u'} [Category.{v'} N] [MonoidalRightAction A N] {E : BraidedModuleCategory A N}
  {θ : 𝟭 A ≅ 𝟭 A} {φ : 𝟭 N ≅ 𝟭 N}

/-- **The coherence with the twist in the place of its inverse.**  If `φ` is a balancing
automorphism over the twist `θ`, then `φ_{m ⊙ x} = E_{m,x} ∘ (φ_m ⊙ θ_x)` holds for all `m` and `x`
exactly when the square of `θ` acts trivially on `N`. -/
theorem IsBalancedBy.coherence_twist_iff (h : E.IsBalancedBy θ φ) :
    (∀ (m : N) (x : A),
        φ.hom.app (m ⊙ᵣ x) = (φ.hom.app m ⊙ᵣₘ θ.hom.app x) ≫ (E.aut m x).hom) ↔
      ∀ (m : N) (x : A), m ⊴ᵣ (θ.hom.app x ≫ θ.hom.app x) = 𝟙 _ := by
  refine forall_congr' fun m => forall_congr' fun x => ?_
  have hinv : m ⊴ᵣ θ.hom.app x ≫ m ⊴ᵣ θ.inv.app x = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, Iso.hom_inv_id_app,
      MonoidalRightAction.actionHomRight_id]
  rw [h.2, cancel_mono, MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def,
    cancel_epi, MonoidalRightAction.actionHomRight_comp, ← hinv, cancel_epi]
  exact eq_comm

/-- If the square of a twist acts trivially, so does the square of the double braiding. -/
theorem actionHomRight_sq_braiding (hθ : IsTwist θ)
    (h : ∀ (m : N) (x : A), m ⊴ᵣ (θ.hom.app x ≫ θ.hom.app x) = 𝟙 _) (m : N) (x y : A) :
    m ⊴ᵣ ((β_ x y).hom ≫ (β_ y x).hom ≫ (β_ x y).hom ≫ (β_ y x).hom) = 𝟙 _ := by
  obtain ⟨t, ht, h⟩ : ∃ t : ∀ x : A, x ⟶ x,
      (∀ x y : A, t (x ⊗ y) = (β_ x y).hom ≫ (β_ y x).hom ≫ (t x ⊗ₘ t y)) ∧
        ∀ (m : N) (x : A), m ⊴ᵣ (t x ≫ t x) = 𝟙 (m ⊙ᵣ x) := ⟨fun x => θ.hom.app x, hθ, h⟩
  have h₁ := h m (x ⊗ y)
  have h₂ : m ⊴ᵣ ((t x ≫ t x) ⊗ₘ (t y ≫ t y)) = 𝟙 _ := by
    rw [tensorHom_def, MonoidalRightAction.actionHomRight_comp,
      MonoidalRightAction.actionHomRight_whiskerRight,
      MonoidalRightAction.whiskerRight_actionHomLeft, h, h]
    simp
  have h₃ : t (x ⊗ y) ≫ t (x ⊗ y) =
      ((β_ x y).hom ≫ (β_ y x).hom ≫ (β_ x y).hom ≫ (β_ y x).hom) ≫
        ((t x ≫ t x) ⊗ₘ (t y ≫ t y)) := by
    rw [ht, ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, BraidedCategory.braiding_naturality_assoc]
  rwa [h₃, MonoidalRightAction.actionHomRight_comp, h₂, Category.comp_id] at h₁

end TensorCat.BraidedModuleCategory

namespace FactorizationHomology

open MarkedPointSurface Mkd2Op

section Values

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {𝔾 𝔾' : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}

/-- **Marked factorization homology is determined by marked discs.**  If a factorization homology
of marked surfaces agrees on marked discs with the one that has given coefficients, then the values
of the two at every small marked surface are joined by an invertible edge. -/
theorem IsMarkedFactorizationHomologyOf.exists_isInvertibleEdge
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ)
    (h' : IsMarkedSurfaceFactorizationHomology.{w + 1, w} (PrTensor.PrOp.proj k) 𝔾')
    (hD : (Disk2MkdOp.{w + 1}).ι ≫ 𝔾 = (Disk2MkdOp.{w + 1}).ι ≫ 𝔾')
    (S : MarkedPointSurface.{w + 1}) [hS : Small.{w} S.surface] :
    ∃ (x x' : (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k) : SSet.{w + 2}) _⦋0⦌)
      (e : SSet.Edge x x'), x.1 = 𝔾.app _ (Mkd2Op.vertex S).1 ∧
        x'.1 = 𝔾'.app _ (Mkd2Op.vertex S).1 ∧ InfinityCat.IsInvertibleEdge e := by
  obtain ⟨c, x, hc, hx, hcol⟩ := h.1.2.2.2 S hS
  obtain ⟨c', x', hc', hx', hcol'⟩ := h'.2.2.2 S hS
  obtain ⟨e, he⟩ := hcol.exists_isInvertibleEdge hcol' (by
    rw [← cancel_mono (InfinityCat.underlying (PrTensor.PrOp.proj.{w} k)).ι, Category.assoc,
      Category.assoc, hc, hc']
    refine (ι₀_cocone_preimage_comp _ _ _ 𝔾).trans (Eq.trans ?_
      (ι₀_cocone_preimage_comp _ _ _ 𝔾').symm)
    rw [Category.assoc, hD, ← Category.assoc])
  exact ⟨x, x', e, hx, hx', he⟩

end Values

section Coherence

variable {k : Type w} [Field k] {A M : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {φ : 𝟭 M.carrier ≅ 𝟭 M.carrier}

/-- **The coherence (3.6) with the twist in the place of its inverse.**  If marked factorization
homology has the coefficients `(A, θ)` and `(M, E, φ)`, then `φ_{m ⊙ a} = E_{m,a} ∘ (φ_m ⊙ θ_a)`
holds for all `m` and `a` exactly when the square of `θ` acts trivially on `M`.  Then the square of
the double braiding acts trivially as well. -/
theorem IsMarkedFactorizationHomologyOf.coherence_twist_iff
    (h : IsMarkedFactorizationHomologyOf 𝔾 A θ M E φ) :
    ((∀ (m : M.carrier) (a : A.carrier),
        φ.hom.app (m ⊙ᵣ a) = (φ.hom.app m ⊙ᵣₘ θ.hom.app a) ≫ (E.aut m a).hom) ↔
      ∀ (m : M.carrier) (a : A.carrier), m ⊴ᵣ (θ.hom.app a ≫ θ.hom.app a) = 𝟙 _) ∧
    ((∀ (m : M.carrier) (a : A.carrier), m ⊴ᵣ (θ.hom.app a ≫ θ.hom.app a) = 𝟙 _) →
      ∀ (m : M.carrier) (a b : A.carrier),
        m ⊴ᵣ ((β_ a b).hom ≫ (β_ b a).hom ≫ (β_ a b).hom ≫ (β_ b a).hom) = 𝟙 _) :=
  ⟨h.isBalancedBy.coherence_twist_iff,
    TensorCat.BraidedModuleCategory.actionHomRight_sq_braiding h.isBalancedBy.1⟩

end Coherence

end FactorizationHomology

end
