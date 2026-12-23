import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.HomotopyPullback.Sanity
import Canon.Lemmas.TangleGeneral.BaseChangeFibres

/-!
# Fully faithful maps of simplicial spaces

A map of simplicial spaces is fully faithful when it induces weak homotopy equivalences of the
spaces of arrows; equivalently, the square of the arrows over the pairs of objects is a homotopy
pullback square.

## Main results

* `AdditionalLemmas.Completion.isFullyFaithful_iff_forall_mapSpace`
* `AdditionalLemmas.Completion.IsFullyFaithful.comp_iff`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace AdditionalLemmas.Completion

/-- The map from the arrows of a simplicial object to the pairs of objects. -/
abbrev ends {C : Type*} [Category* C] [CartesianMonoidalCategory C] (Z : SimplicialObject C) :
    Z _⦋1⦌ ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌ :=
  lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- A map of simplicial spaces is fully faithful when the arrows of its source are the homotopy base
change of those of its target along the map of pairs of objects. -/
def IsFullyFaithful {Z Z' : SimplicialObject SSet.{u}} (φ : Z ⟶ Z') : Prop :=
  IsHomotopyPullback (φ.app (op ⦋1⦌)) (ends Z) (ends Z') (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌))

variable {Z Z' Z'' : SimplicialObject SSet.{u}} {φ : Z ⟶ Z'} {ψ : Z' ⟶ Z''}

/-- The map to the pairs of objects is natural. -/
theorem ends_comp {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {Z Z' : SimplicialObject C} (φ : Z ⟶ Z') :
    ends Z ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) = φ.app (op ⦋1⦌) ≫ ends Z' := by
  ext : 1 <;> simp

/-- A fully faithful map induces weak homotopy equivalences of the spaces of arrows over a family of
pairs of objects. -/
theorem IsFullyFaithful.isWeakEquivalence_hoPullback_map (h : IsFullyFaithful φ)
    (k₀ : SSet.KanComplex (Z _⦋0⦌)) (k₁ : SSet.KanComplex (Z _⦋1⦌))
    (k₀' : SSet.KanComplex (Z' _⦋0⦌)) (k₁' : SSet.KanComplex (Z' _⦋1⦌)) {I : SSet.{u}}
    [SSet.KanComplex I] {m : I ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌} {m' : I ⟶ Z' _⦋0⦌ ⊗ Z' _⦋0⦌}
    (hm : m ≫ (φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) = 𝟙 I ≫ m') :
    IsWeakEquivalence (hoPullback.map (φ.app (op ⦋1⦌)) (𝟙 I) _ (ends_comp φ) hm) :=
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z' _⦋0⦌) (Z' _⦋0⦌)
  TangleGeneral.isWeakEquivalence_hoPullback_map_of_isHomotopyPullback h hm

/-- A map is fully faithful exactly when it induces weak homotopy equivalences of the spaces of
arrows. -/
theorem isFullyFaithful_iff_forall_mapSpace (k₀ : SSet.KanComplex (Z _⦋0⦌))
    (k₁ : SSet.KanComplex (Z _⦋1⦌)) (k₀' : SSet.KanComplex (Z' _⦋0⦌))
    (k₁' : SSet.KanComplex (Z' _⦋1⦌)) :
    IsFullyFaithful φ ↔ ∀ x y : (Z _⦋0⦌) _⦋0⦌, IsWeakEquivalence (mapSpace.map φ x y) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z' _⦋0⦌) (Z' _⦋0⦌)
  refine ⟨fun h x y => ?_, fun h => ?_⟩
  · exact h.isWeakEquivalence_hoPullback_map k₀ k₁ k₀' k₁' _
  · have hV : IsWeakEquivalence (hoPullback.map (f := ends Z) (g := 𝟙 _) (f' := ends Z')
        (g' := φ.app (op ⦋0⦌) ⊗ₘ φ.app (op ⦋0⦌)) (φ.app (op ⦋1⦌)) (𝟙 _) _ (ends_comp φ) rfl) :=
      isWeakEquivalence_hoPullback_map_of_fibres (ends_comp φ) fun c => by
        obtain ⟨x, y⟩ := c
        refine ⟨(x, y), rfl, lift (SSet.const x) (SSet.const y),
          lift (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) x))
            (SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) y)), ?_, ?_, h x y⟩
        · ext : 1 <;> simp [SSet.const_comp]
        · rfl
    refine IsHomotopyPullback.of_isWeakEquivalence_lift (ends_comp φ).symm ?_
    have e := (isWeakEquivalence_hoPullback_lift_id (ends Z)).comp hV
    rw [hoPullback.lift_map] at e
    rwa [hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)] at e

/-- Full faithfulness of a map followed by a fully faithful one. -/
theorem IsFullyFaithful.comp_iff (hψ : IsFullyFaithful ψ) :
    IsFullyFaithful (φ ≫ ψ) ↔ IsFullyFaithful φ := by
  have h := isHomotopyPullback_paste_iff hψ (ends_comp φ).symm
  rw [tensorHom_comp_tensorHom] at h
  exact h.symm

/-- A levelwise weak homotopy equivalence is fully faithful. -/
theorem isFullyFaithful_of_isWeakEquivalence (h₀ : IsWeakEquivalence (φ.app (op ⦋0⦌)))
    (h₁ : IsWeakEquivalence (φ.app (op ⦋1⦌))) : IsFullyFaithful φ :=
  (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (isWeakEquivalence_tensorHom h₀ h₀)).2
    ⟨(ends_comp φ).symm, h₁⟩

end AdditionalLemmas.Completion
