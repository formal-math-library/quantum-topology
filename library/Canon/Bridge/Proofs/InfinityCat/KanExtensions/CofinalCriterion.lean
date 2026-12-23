import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.UnderSlice
import Canon.Bridge.Proofs.InfinityCat.Sifted.Filtered
import Canon.InfinityFoundations.ColimitCofinal
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitTriangle

/-!
# The cofinality criterion and colimit invariance

Let `f : C ⟶ D` be a map to a quasicategory such that `C ×_D D_{d/}` is weakly contractible for
every object `d`.  The right fibration of a factorisation of `f` then has contractible fibres, so
it has a right anodyne section and `f` is cofinal.  A diagram on `D` then has a colimit exactly
when its restriction to `C` has one, and restriction carries colimit cocones to colimit cocones.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1 and Proposition 4.1.1.8.

## Main results

* `InfinityCat.KanExtensions.isCofinal_of_isContractible_underSlices`
* `InfinityCat.KanExtensions.isColimitCocone_precomp_iff`
* `InfinityCat.KanExtensions.exists_isColimitCocone_iff`
* `InfinityCat.KanExtensions.isCofinalForColimits_of_isContractible_underSlices`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace InfinityCat.KanExtensions

variable {C D E : SSet.{u}}

/-- A map to a quasicategory whose comma simplicial sets under the objects are weakly contractible
is cofinal. -/
theorem isCofinal_of_isContractible_underSlices [Quasicategory D] (f : C ⟶ D)
    (h : ∀ d : D _⦋0⦌,
      (pullback f (InfinityFoundations.sliceUnderVertexForget d)).IsContractible) :
    SSet.IsCofinal f := by
  obtain ⟨Z, i, q, -, hi, hq, hiq⟩ := exists_rightAnodyne_comp_isRightFibration f
  obtain ⟨t, -, ht, htq⟩ := exists_rightAnodyne_section
    (hq.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      obtain ⟨d, rfl⟩ := yonedaEquiv.symm.surjective σ
      obtain ⟨b₀, c, hb, hc₀, hc₁, hc⟩ := exists_contraction_sliceUnderVertex d
      have hP := (baseChange.isPullback (InfinityFoundations.sliceUnderVertexForget d) f).flip
      have hw := (baseChange.isWeakEquivalence_toPt_iff_of_map hP.isoPullback.hom
        (Canon.IsWeakEquivalence.of_isIso _)).2 (isWeakEquivalence_toPt_of_isContractible (h d))
      have hF := (baseChange.isWeakEquivalence_toPt_complex_iff _
        (exists_lift_sliceUnderVertex d) hb hc₀ hc₁ hc hi hq hiq).1 hw
      have := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal
        (terminal.from (Δ[0] : SSet.{u}))
      rw [← terminal.comp_from (toPt_o _)]
      exact hF.comp (Canon.IsWeakEquivalence.of_isIso _))
  exact isCofinal_of_factorisation hi ht htq hiq

variable [Quasicategory E] {f : C ⟶ D}

/-- Restriction along a cofinal map keeps and reflects colimit cocones. -/
theorem isColimitCocone_precomp_iff (hf : SSet.IsCofinal f) {k : D ⊗ Δ[1] ⟶ E} {z : E _⦋0⦌}
    (hk : ι₁ ≫ k = const z) : IsColimitCocone (f ▷ Δ[1] ≫ k) z ↔ IsColimitCocone k z := by
  rw [isColimitCocone_iff_isColimitCylinder, isColimitCocone_iff_isColimitCylinder]
  exact hf.isColimitCylinder_precomp_iff hk

/-- A diagram has a colimit exactly when its restriction along a cofinal map has one. -/
theorem exists_isColimitCocone_iff (hf : SSet.IsCofinal f) (p : D ⟶ E) :
    (∃ (k : D ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌), ι₀ ≫ k = p ∧ IsColimitCocone k z) ↔
      ∃ (k : C ⊗ Δ[1] ⟶ E) (z : E _⦋0⦌), ι₀ ≫ k = f ≫ p ∧ IsColimitCocone k z := by
  constructor
  · rintro ⟨k, z, hk₀, hk⟩
    exact ⟨f ▷ Δ[1] ≫ k, z, by rw [ι₀_comp_assoc, hk₀],
      (isColimitCocone_precomp_iff hf hk.choose).2 hk⟩
  · rintro ⟨k, z, hk₀, hk⟩
    obtain ⟨Z, i, q, t, hi, ht, hiq, htq⟩ := hf.exists_factorisation
    have : Mono i := rightAnodyne_le_monomorphisms _ hi
    have : Mono t := rightAnodyne_le_monomorphisms _ ht
    obtain ⟨kZ, kZ₀, kZ₁, kZi⟩ := exists_cylinder_extension_rightAnodyne i hi (q ≫ p)
      (k' := k) (by rw [reassoc_of% hiq]; exact hk₀) hk.choose
    refine ⟨t ▷ Δ[1] ≫ kZ, z, by rw [ι₀_comp_assoc, kZ₀, reassoc_of% htq],
      isColimitCocone_iff_isColimitCylinder.2 ?_⟩
    rw [IsColimitCylinder.precomp_iff_rightAnodyne kZ₁ t ht,
      ← IsColimitCylinder.precomp_iff_rightAnodyne kZ₁ i hi, kZi]
    exact isColimitCocone_iff_isColimitCylinder.1 hk

/-- A map to a quasicategory with weakly contractible comma simplicial sets under the objects
changes neither the existence of colimits nor, through the canonical map, their values. -/
theorem isCofinalForColimits_of_isContractible_underSlices [Quasicategory D] (f : C ⟶ D)
    (h : ∀ d : D _⦋0⦌,
      (pullback f (InfinityFoundations.sliceUnderVertexForget d)).IsContractible) :
    InfinityFoundations.IsCofinalForColimits f := by
  have hf := isCofinal_of_isContractible_underSlices f h
  intro E _ p
  exact ⟨exists_isColimitCocone_iff hf p, fun k x _ hk ↦
    (isColimitCocone_precomp_iff hf hk.choose).2 hk⟩

end InfinityCat.KanExtensions
