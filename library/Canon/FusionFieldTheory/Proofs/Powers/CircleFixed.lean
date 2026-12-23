/-
Fixed morphisms of families over the circle.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleSwap

/-!
# Fixed morphisms of families over the circle

When morphisms of families over the circle are detected at the base point, a morphism between
values fixed by their automorphisms commutes with the monodromies, so it is the value of a
morphism of families, again fixed by automorphisms.

## Main results

* `FusionFieldTheory.Powers.exists_forall_conj_eq_circle`: **fixed morphisms of families.**
* `FusionFieldTheory.Powers.exists_forall_conj_eq_of_equivalence`: along equivalences.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)

noncomputable section

namespace FusionFieldTheory.Powers

variable {W : NUpleSimplicialSpace.{0} 1} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]

/-- **Fixed morphisms of families.** If between any two objects a morphism is fixed by the
automorphisms of its ends, so is one between any two families over the circle whose morphisms are
detected at the base point. -/
theorem exists_forall_conj_eq_circle (hW : IsCompleteNFoldSegal W)
    (hWc : IsCompleteNFoldSegal (powerSpace circle W))
    [(hoCat.map (evalPower W circleBase)).Faithful]
    (hfix : ∀ P Q : hoCat W, ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (P Q : hoCat (powerSpace circle W)) :
    ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨a, rfl⟩ : ∃ a, P = hoCat.mk a := ⟨P.as, rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, Q = hoCat.mk b := ⟨Q.as, rfl⟩
  obtain ⟨μ, hμ⟩ := exists_monodromy hW a
  obtain ⟨ν, hν⟩ := exists_monodromy hW b
  have := isIso_of_arrow_circleLoop hW hμ
  have := isIso_of_arrow_circleLoop hW hν
  obtain ⟨θ, hθ⟩ := hfix (hoCat.mk (objMap (evalPower W circleBase) a))
    (hoCat.mk (objMap (evalPower W circleBase) b))
  have h₁ : μ ≫ θ = θ := by simpa using hθ (asIso μ) (Iso.refl _)
  have h₂ : θ ≫ ν = θ := by simpa using hθ (Iso.refl _) (asIso ν)
  obtain ⟨z, hz⟩ := (exists_map_eq_iff hWc hμ hν θ).2 (h₁.trans h₂.symm)
  refine ⟨z, fun i j ↦ (hoCat.map (evalPower W circleBase)).map_injective ?_⟩
  simp only [Functor.map_comp, hz]
  exact hθ ((hoCat.map _).mapIso i) ((hoCat.map _).mapIso j)

omit [SSet.KanComplex (W.zeroSlice _⦋0⦌)] in
/-- Fixed morphisms are carried along equivalences. -/
theorem exists_forall_conj_eq_of_equivalence {B C : Type*} [Category B] [Category C] (F : B ⥤ C)
    [F.IsEquivalence]
    (h : ∀ p q : B, ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z) (P Q : C) :
    ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z := by
  let e := F.asEquivalence.symm.functor
  obtain ⟨z, hz⟩ := h (e.obj P) (e.obj Q)
  refine ⟨e.preimage z, fun i j ↦ e.map_injective ?_⟩
  simp only [Functor.map_comp, Functor.map_preimage]
  exact hz (e.mapIso i) (e.mapIso j)

end FusionFieldTheory.Powers
