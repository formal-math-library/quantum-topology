/-
The deck transformation of an infinite cyclic covering on singular chains and on the first
homology.
-/
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.ValueAtOne
import Canon.Lemmas.SingularHomology.CyclicCoveringWang

/-!
# The deck transformation of an infinite cyclic covering in degree one

Let `p : E → Y` be a quotient covering map for an action of the integers on a path connected
space `E`, and let `t` be the map induced on homology by the deck transformation `y ↦ 1 +ᵥ y`.

* On singular chains the projection `p` does not see the deck transformations
  (`CyclicCovering.singularChainMap_proj_deck`).
* If the first integral homology of `Y` is infinite cyclic, then `t - 1` is surjective on the
  first integral homology of `E` (`CyclicCovering.exists_vadd_sub_eq_of_addEquiv_int`): this
  comes from the description of the first homology of `E` as the Alexander module of the
  fundamental group of `Y`.

These are the two inputs, beyond the Wang sequence, of the bijectivity of `t - 1` on the rational
homology of `E` over a rational homology circle (`Canon.Lemmas.CyclicCover.WangFiniteRat`).
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite LaurentPolynomial

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- On singular chains, the projection of a quotient covering map does not see the deck
transformations. -/
theorem singularChainMap_proj_deck (n : ℕ) (c : (singularChainComplexB ℤ E).X n) :
    ((singularChainMap ℤ (proj hp)).f n).hom (((singularChainMap ℤ (deck hp 1)).f n).hom c) =
      ((singularChainMap ℤ (proj hp)).f n).hom c := by
  have e : TopCat.ofHom (deck hp 1) ≫ TopCat.ofHom (proj hp) = TopCat.ofHom (proj hp) := by
    ext y
    exact hp.map_vadd 1
  have h : singularChainMap ℤ (deck hp 1) ≫ singularChainMap ℤ (proj hp) =
      singularChainMap ℤ (proj hp) := by
    rw [← Functor.map_comp, e]
  exact congrArg (fun g => (g.f n).hom c) h

include hp in
/-- **The deck transformation in degree one.**  Let `p : E → Y` be a quotient covering map for
an action of the integers on a path connected space `E`, and suppose that the first integral
homology of `Y` is infinite cyclic.  Then every class `z` in the first integral homology of `E`
is of the form `t z' - z'`, where `t` is induced by the deck transformation `y ↦ 1 +ᵥ y`. -/
theorem exists_vadd_sub_eq_of_addEquiv_int [PathConnectedSpace E]
    (h₁ : Nonempty ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Y)) ≃+ ℤ))
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) :
    ∃ z', (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom z' - z' =
      z := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  have : PathConnectedSpace Y := hp.surjective.pathConnectedSpace hp.continuous
  obtain ⟨l⟩ := h₁
  have hc : IsCyclic (Abelianization (FundamentalGroup Y (p e))) :=
    isAddCyclic_additive_iff.1 (((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ ℤ)
      (LinearEquiv.refl ℤ ℤ) (p e)).trans l).isAddCyclic.2 inferInstance)
  have hψ : Function.Surjective ⇑(Hurewicz.monodromyInt hp e)⁻¹ :=
    Alexander.surjective_inv (Hurewicz.monodromyInt_surjective hp e)
  have hker := MonoidHom.ker_eq_commutator_of_isCyclic_abelianization
    (Hurewicz.monodromyInt hp e)⁻¹ hψ
  obtain ⟨Φ, hΦ⟩ := Alexander.exists_addEquiv_homology_vadd hp e
  obtain ⟨m, hm⟩ := Alexander.Module.surjective_T_smul_sub _ hψ hker (Φ.symm z)
  refine ⟨Φ m, ?_⟩
  rw [← hΦ, ← map_sub]
  exact (congrArg Φ hm).trans (Φ.apply_symm_apply z)

end CyclicCovering
