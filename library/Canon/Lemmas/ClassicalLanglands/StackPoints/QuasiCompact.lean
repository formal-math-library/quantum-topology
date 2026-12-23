import Canon.Lemmas.FurtherProofs.BasicBundle.SchematicDescent
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Descent
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Affine atlases of quasi-compact stacks

A morphism from a scheme to an algebraic stack restricts along maps of schemes, so a quasi-compact
atlas may be replaced by the disjoint union of a finite affine cover of it.

## Main results

* `CategoryTheory.Functor.IsSchematicAt.of_hom`: restriction of a morphism to a stack.
* `CategoryTheory.Functor.IsSchematicAt.exists_isAffine`: the affine atlas.
* `AlgebraicGeometry.not_compactSpace_sigma`: infinitely many points are not quasi-compact.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry
open CategoryTheory.Functor.IsFiberedInGroupoids

namespace CategoryTheory.Functor

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} [p.IsFiberedInGroupoids]
  {x : 𝒳}

/-- **A morphism to a stack restricts** along a map of schemes that has the same properties. -/
theorem IsSchematicAt.of_hom {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] (hΔ : p.HasSchematicDiagonal ⊤) (hx : p.IsSchematicAt P x) {x' : 𝒳}
    (m : x' ⟶ x) (hm : P (p.map m).left) : p.IsSchematicAt P x' := fun t ↦ by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx t
  obtain ⟨c', φ', ψ', ⟨hc'⟩⟩ := hΔ.exists_product x' t
  obtain ⟨n, hn₁, hn₂⟩ := BinaryFan.IsLimit.lift' hc (φ' ≫ m) ψ'
  refine ⟨c', φ', ψ', ⟨hc'⟩, ?_⟩
  rw [← show n ≫ ψ = ψ' from hn₂, p.map_comp]
  exact P.comp_mem _ _ (P.of_isPullback (isPullback_map_left (p := p) (x := t) (φ := ψ) (ψ := φ)
    (φ' := ψ') (ψ' := φ') (BinaryFan.isLimitFlip hc) (BinaryFan.isLimitFlip hc') m hn₂ hn₁).flip
      hm) hψ

set_option backward.isDefEq.respectTransparency.types false in
/-- **A stack with a quasi-compact atlas has an affine one.** -/
theorem IsSchematicAt.exists_isAffine (hΔ : p.HasSchematicDiagonal ⊤)
    (hx : p.IsSchematicAt (@Smooth ⊓ @Surjective) x) [CompactSpace (p.obj x).left] :
    ∃ x' : 𝒳, p.IsSchematicAt (@Smooth ⊓ @Surjective) x' ∧ IsAffine (p.obj x').left := by
  have := MorphismProperty.IsStableUnderBaseChange.inf (P := @Smooth) (Q := @Surjective)
  obtain ⟨V, v, _, hv, _⟩ := (p.obj x).left.exists_hom_isAffine_of_isZariskiLocalAtSource @Etale
  have : Etale v := hv
  let v' : Over.mk (v ≫ (p.obj x).hom) ⟶ p.obj x := Over.homMk v
  have hV := restrict_obj p x v'
  have : IsIso (eqToHom hV).left := inferInstanceAs (IsIso ((Over.forget B).map (eqToHom hV)))
  refine ⟨_, hx.of_hom hΔ (restrictMap p x v') ?_, ?_⟩
  · rw [map_restrictMap, Over.comp_left]
    exact ⟨inferInstanceAs (Smooth (_ ≫ v)), inferInstanceAs (Surjective (_ ≫ v))⟩
  · rw [hV]
    exact ‹IsAffine V›

end CategoryTheory.Functor

/-- Infinitely many points do not form a quasi-compact scheme. -/
theorem AlgebraicGeometry.not_compactSpace_sigma (k : Type) [Field k] :
    ¬ CompactSpace ↥(∐ fun _ : ℕ ↦ Spec (CommRingCat.of k)) := fun _ ↦ by
  have : CompactSpace (Σ _ : ℕ, Spec (CommRingCat.of k)) :=
    (sigmaMk fun _ : ℕ ↦ Spec (CommRingCat.of k)).symm.compactSpace
  have h := isCompact_range (f := (Sigma.fst : (Σ _ : ℕ, Spec (CommRingCat.of k)) → ℕ))
    (continuous_sigma fun _ ↦ continuous_const)
  rw [Set.range_eq_univ.2 (Sigma.fst_surjective
    (β := fun _ : ℕ ↦ Spec (CommRingCat.of k)))] at h
  exact Set.infinite_univ h.finite_of_discrete
