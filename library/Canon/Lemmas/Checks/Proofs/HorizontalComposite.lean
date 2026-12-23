/-
Composites of centered bimodule categories along an object exist and are unique up to equivalence.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInduced
import Canon.PrTensor.RelativeProduct

/-!
# Composites along an object exist and are unique

The relative Deligne–Kelly product of two centered bimodule categories over the middle braided
tensor category is a composite of them along this category. Two composites of the same centered
bimodule categories are equivalent centered bimodule categories: the centered bimodule functor
induced by the identities is an equivalence of categories.

## Main results

* `Checks.HorizontalComposite.exists_hom_isEquivalence`: the equivalence.
* `Checks.HorizontalComposite.exists_hcomposite_equivalence_relativeProduct`: the relative product
  is a composite, and every composite is equivalent to it.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 3.14 and Corollary 3.15.
-/

namespace Checks.HorizontalComposite

open CategoryTheory MonoidalCategory PrTensor PrTensor.CenteredBimod

open scoped MonoidalLeftAction MonoidalRightAction

universe u

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂}
  {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁}
  {N : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q Q' : CenteredBimod CC DD}

/-- The composite along an object is unique up to equivalence of centered bimodule categories:
between two composites there is a centered bimodule functor induced by the identities, and its
underlying functor is an equivalence. -/
theorem exists_hom_isEquivalence (c : HComposite M N cC cD Q) (c' : HComposite M N cC cD Q') :
    ∃ H : Q ⟶ Q', IsHInducedFunctor c c' (𝟙 M) (𝟙 N) H ∧
      H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨H, hH⟩ := BraidedDualizability.exists_isHInducedFunctor c c' (𝟙 M) (𝟙 N)
  refine ⟨H, hH, ?_⟩
  obtain ⟨e, he₁, he₂, -⟩ := hH
  have := Q'.toBimodCatB.isLocallyPresentable
  obtain ⟨E, hE, ⟨φ⟩⟩ :=
    c.isRelativeDeligneKellyProduct.exists_equivalence c'.isRelativeDeligneKellyProduct
  have hHc : IsCocontinuousLinear k H.toHom.toBimoduleFunctor.toFunctor :=
    ⟨H.toHom.toBimoduleFunctor.isRightExactLinear.1,
      H.toHom.toBimoduleFunctor.isRightExactLinear.2.1, H.toHom.preservesColimits⟩
  let ψ : c.functor.postcomp H.toHom.toBimoduleFunctor.toFunctor hHc.isRightExactLinear ≅
      c'.functor :=
    TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => e m n) fun {n n'} g => by
          have h := he₁ (𝟙 m) g
          change _ = (e m n).hom ≫ (c'.functor.functor.map (𝟙 m)).app n ≫
            (c'.functor.functor.obj m).map g at h
          simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
          exact h.trans (congrArg _ (Category.id_comp _)))
        fun {m m'} f => by
          ext n
          have h := he₁ f (𝟙 n)
          change _ = (e m n).hom ≫ (c'.functor.functor.map f).app n ≫
            (c'.functor.functor.obj m').map (𝟙 n) at h
          simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
          exact h.trans (congrArg _ (Category.comp_id _)))
      fun m b n => by
        have h := he₂ m b n
        change _ ≫ _ ≫ (c'.functor.functor.obj m).map (𝟙 (b ⊙ₗ n)) =
          _ ≫ (c'.functor.functor.map (𝟙 (m ⊙ᵣ b))).app n ≫ _ at h
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
        erw [Category.comp_id, Category.id_comp] at h
        exact h
  obtain ⟨η⟩ := c.isRelativeDeligneKellyProduct.factorization_unique hE hHc (φ ≪≫ ψ.symm)
  exact Functor.isEquivalence_of_iso η

/-- Any two centered bimodule categories `M` and `N` have a composite along `A₂`.  It is their
relative Deligne–Kelly product `M ⊠_{A₂} N`, with the actions and the centered structure induced
from `M` and `N`, and every composite of `M` and `N` along `A₂` is equivalent to it as a centered
bimodule category, by a functor induced by the identities of `M` and `N`. -/
theorem exists_hcomposite_equivalence_relativeProduct (M : CenteredBimod C₁ D₁)
    (N : CenteredBimod C₂ D₂) (cC : CentralAlg.Composite C₁ C₂ CC)
    (cD : CentralAlg.Composite D₁ D₂ DD) :
    ∃ (Q : CenteredBimod CC DD) (c : HComposite M N cC cD Q),
      (∀ P : RelativeDeligneKellyProduct k A₂.carrier M.carrier N.carrier,
        ∃ (e : Q.carrier ≌ P.carrier) (he : IsCocontinuousLinear k e.functor),
          Nonempty (c.functor.postcomp e.functor he.isRightExactLinear ≅ P.functor)) ∧
      ∀ (Q' : CenteredBimod CC DD) (c' : HComposite M N cC cD Q'),
        ∃ H : Q ⟶ Q', IsHInducedFunctor c c' (𝟙 M) (𝟙 N) H ∧
          H.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨Q, ⟨c⟩⟩ := BraidedDualizability.exists_hcomposite cC cD M N
  exact ⟨Q, c, fun P => c.isRelativeDeligneKellyProduct.exists_equivalence P.isUniversal,
    fun _ c' => exists_hom_isEquivalence c c'⟩

end Checks.HorizontalComposite
