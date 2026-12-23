/-
Composites of 3-morphisms along an object are unique.
-/
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInduced
import Canon.BraidedDualizability.RigidBrTens.Proofs.HInducedTransformation

/-!
# Uniqueness of functors induced on composites along an object

Two centered bimodule functors induce exactly one centered bimodule functor, up to isomorphism,
between composites of their sources and of their targets along the middle braided tensor category.

* `BraidedDualizability.exists_isHInducedFunctor_forall_nonempty_iso`: existence and uniqueness.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.13.
-/

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace BraidedDualizability

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
  CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂}
  {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃} {M M' : CenteredBimod C₁ D₁}
  {N N' : CenteredBimod C₂ D₂} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {Q Q' : CenteredBimod CC DD}

/-- **Two centered bimodule functors induce exactly one functor**, up to isomorphism of centered
bimodule functors, between composites along the middle braided tensor category. -/
theorem exists_isHInducedFunctor_forall_nonempty_iso (c : CenteredBimod.HComposite M N cC cD Q)
    (c' : CenteredBimod.HComposite M' N' cC cD Q') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q', CenteredBimod.IsHInducedFunctor c c' F G H ∧
      ∀ H' : Q ⟶ Q', CenteredBimod.IsHInducedFunctor c c' F G H' → Nonempty (H ≅ H') := by
  obtain ⟨H, hH⟩ := exists_isHInducedFunctor c c' F G
  refine ⟨H, hH, fun H' hH' => ?_⟩
  obtain ⟨e, hn, hb, hl, hr⟩ := hH
  obtain ⟨e', hn', hb', hl', hr'⟩ := hH'
  have := Q'.toBimodCatB.isLocallyPresentable
  obtain ⟨γ, hγ⟩ := exists_hom_hinduced c c' e hn hb hl hr e' hn' hb' hl' hr' (𝟙 F) (𝟙 G)
  obtain ⟨γ', hγ'⟩ := exists_hom_hinduced c c' e' hn' hb' hl' hr' e hn hb hl hr (𝟙 F) (𝟙 G)
  have h1 (K : Q ⟶ Q') (θ : K ⟶ K) (h : ∀ (m : M.carrier) (n : N.carrier),
      θ.1.app ((c.functor.functor.obj m).obj n) = 𝟙 _) : θ = 𝟙 K :=
    TensorCat.BimoduleFunctor.hom_ext (c.isRelativeDeligneKellyProduct.natTrans_ext
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom K.toHom)
      (PrTensorLemmas.isCocontinuousLinear_bimodCatHom K.toHom) _ _ h)
  have h2 (m : M.carrier) (n : N.carrier) :
      (c'.functor.functor.map ((𝟙 F : F ⟶ F).1.app m)).app
            (G.toHom.toBimoduleFunctor.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F.toHom.toBimoduleFunctor.toFunctor.obj m)).map
            ((𝟙 G : G ⟶ G).1.app n) = 𝟙 _ := by
    change (c'.functor.functor.map (𝟙 _)).app _ ≫ (c'.functor.functor.obj _).map (𝟙 _) = 𝟙 _
    simp
  have h3 (m : M.carrier) (n : N.carrier) :
      γ.1.app ((c.functor.functor.obj m).obj n) = (e m n).hom ≫ (e' m n).inv := by
    rw [Iso.eq_comp_inv, hγ, h2, Category.comp_id]
  have h4 (m : M.carrier) (n : N.carrier) :
      γ'.1.app ((c.functor.functor.obj m).obj n) = (e' m n).hom ≫ (e m n).inv := by
    rw [Iso.eq_comp_inv, hγ', h2, Category.comp_id]
  refine ⟨⟨γ, γ', h1 _ _ fun m n => ?_, h1 _ _ fun m n => ?_⟩⟩
  · change γ.1.app _ ≫ γ'.1.app _ = 𝟙 _
    simp [h3, h4]
  · change γ'.1.app _ ≫ γ.1.app _ = 𝟙 _
    simp [h3, h4]

end BraidedDualizability
