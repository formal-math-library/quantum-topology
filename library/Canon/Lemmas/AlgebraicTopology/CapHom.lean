/-
The cap product with a homology class as a homomorphism.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.CupCap

/-!
# The cap product with a homology class

For a homology class `w`, the cap products `u ∩ w` are the values of a homomorphism in `u`.

## Main results

* `AlgebraicTopology.exists_capHom`: the homomorphism.
-/

open CategoryTheory

namespace AlgebraicTopology

open FurtherTheorems.JohnsonMassey

/-- The class of a cycle of the singular chain complex is that of its chain. -/
theorem homologyπ_eq_cycleClass {X : Type} [TopologicalSpace X] {d : ℕ}
    (c : (singularChainComplexB ℤ X).cycles d) :
    ((singularChainComplexB ℤ X).homologyπ d).hom c =
      cycleClass ℤ (singularChainComplexB ℤ X) d ((singularChainLinearEquivFinsupp ℤ X d).symm
        (singularChainLinearEquivFinsupp ℤ X d
          (((singularChainComplexB ℤ X).iCycles d).hom c))) := by
  obtain ⟨c', hc', h⟩ := exists_cycles_iCycles_eq_symm _ (singularChainBoundary_iCycles c)
  rw [LinearEquiv.symm_apply_apply] at hc'
  rw [← h, (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).iCycles d)).1
    inferInstance hc']

/-- **The cap product with a class** is a homomorphism. -/
theorem exists_capHom {X : Type} [TopologicalSpace X] {p q : ℕ}
    (w : (singularHomologyB ℤ (p + q)).obj (TopCat.of X)) :
    ∃ C : singularCohomologyB ℤ X ℤ q →+ (singularHomologyB ℤ p).obj (TopCat.of X),
      ∀ u y, IsCapProduct u w y → y = C u := by
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (inferInstance : Epi ((singularChainComplexB ℤ X).homologyπ (p + q))) w
  have hb := singularChainBoundary_iCycles c
  choose α hα using Submodule.Quotient.mk_surjective
    ((singularCoboundariesB ℤ X ℤ q).submoduleOf (singularCocyclesB ℤ X ℤ q))
  have hD : ∀ (β : singularCocyclesB ℤ X ℤ q) u y, Submodule.Quotient.mk β = u →
      IsCapProduct u (((singularChainComplexB ℤ X).homologyπ (p + q)).hom c) y →
      y = cycleClass ℤ (singularChainComplexB ℤ X) p ((singularChainLinearEquivFinsupp ℤ X p).symm
        (capChain p q (p + q) (β : singularCochain X ℤ q)
          (singularChainLinearEquivFinsupp ℤ X (p + q)
            (((singularChainComplexB ℤ X).iCycles (p + q)).hom c)))) := by
    rintro β u y hβ ⟨β', c', hβ', hc', rfl⟩
    rw [homologyπ_eq_cycleClass, homologyπ_eq_cycleClass] at hc'
    have hb' := singularChainBoundary_iCycles c'
    exact cycleClass_capChain_eq (mem_singularCocycles.1 β'.2) (mem_singularCocycles.1 β.2)
      (singularCohomologyB.mk_eq_mk_iff.1 (hβ'.trans hβ.symm)) hb' hb
      ((cycleClass_symm_eq_iff _ _ hb' hb).1 hc')
  refine ⟨AddMonoidHom.mk' (fun u => _) fun u v => ?_, fun u y => hD (α u) u y (hα u)⟩
  refine (hD (α (u + v)) _ _ (hα _) ⟨α u + α v, c, congrArg₂ (· + ·) (hα u) (hα v), rfl,
    rfl⟩).symm.trans ?_
  have h : ∀ β : singularCocyclesB ℤ X ℤ q, _ := fun β =>
    isCycle_singularChainLinearEquivFinsupp_symm _
      (singularChainBoundary_capChain_eq_zero p q (p + q) rfl _ (mem_singularCocycles.1 β.2) _ hb)
  refine Eq.trans ?_ (cycleClass_add ℤ p _ _ (h (α u)) (h (α v)))
  rw [← map_add, ← capChain_add_left]
  rfl

end AlgebraicTopology
