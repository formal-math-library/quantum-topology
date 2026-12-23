/-
Functors induced on composites by isomorphic pairs are isomorphic.
-/
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedFunctorComp
import Canon.PrTensor.InducedFunctor
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Induced functors respect isomorphisms

* `BraidedDualizability.nonempty_iso_of_isInducedFunctor_of_iso`: centred bimodule functors
  induced on composites by isomorphic pairs are isomorphic.
* `BraidedDualizability.nonempty_comp_iso_of_isInducedFunctor`,
  `BraidedDualizability.nonempty_comp_iso_comp_of_isInducedFunctor`: so are composites.
* `BraidedDualizability.exists_equivalence_of_composites`: two composites of the same pair are
  equivalent by the functors that the identities induce.
-/

universe u

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- Centred bimodule functors induced on composites by isomorphic pairs of functors are
isomorphic. -/
theorem nonempty_iso_of_isInducedFunctor_of_iso {c : CenteredBimod.Composite M N Q}
    {c' : CenteredBimod.Composite M' N' Q'} {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'}
    (hH : CenteredBimod.IsInducedFunctor c c' F G H)
    (hH' : CenteredBimod.IsInducedFunctor c c' F' G' H') (α : F ≅ F') (β : G ≅ G') :
    Nonempty (H ≅ H') := by
  have := Q'.toBimodCatB.isLocallyPresentable
  have cH := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H.toHom
  have cH' := PrTensorLemmas.isCocontinuousLinear_bimodCatHom H'.toHom
  obtain ⟨e, he⟩ := hH
  obtain ⟨e', he'⟩ := hH'
  have hb := c.toComposite.isRelativeDeligneKellyProduct
  obtain ⟨γ, hγ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso hb cH cH'
    Q.toBimodCatB.leftAction_bilinear.1 Q.toBimodCatB.rightAction_bilinear.1
    Q'.toBimodCatB.leftAction_bilinear.1 Q'.toBimodCatB.rightAction_bilinear.1
    c'.toComposite.bimoduleStructure.2 he he' α.hom β.hom
  obtain ⟨δ, hδ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso hb cH' cH
    Q.toBimodCatB.leftAction_bilinear.1 Q.toBimodCatB.rightAction_bilinear.1
    Q'.toBimodCatB.leftAction_bilinear.1 Q'.toBimodCatB.rightAction_bilinear.1
    c'.toComposite.bimoduleStructure.2 he' he α.inv β.inv
  have hα : ∀ m, α.hom.1.app m ≫ α.inv.1.app m = 𝟙 _ := fun m =>
    congrArg (fun t : F ⟶ F => t.1.app m) α.hom_inv_id
  have hα' : ∀ m, α.inv.1.app m ≫ α.hom.1.app m = 𝟙 _ := fun m =>
    congrArg (fun t : F' ⟶ F' => t.1.app m) α.inv_hom_id
  have hβ : ∀ n, β.hom.1.app n ≫ β.inv.1.app n = 𝟙 _ := fun n =>
    congrArg (fun t : G ⟶ G => t.1.app n) β.hom_inv_id
  have hβ' : ∀ n, β.inv.1.app n ≫ β.hom.1.app n = 𝟙 _ := fun n =>
    congrArg (fun t : G' ⟶ G' => t.1.app n) β.inv_hom_id
  refine ⟨⟨γ, δ, Subtype.ext (hb.natTrans_ext cH cH _ _ fun m n => ?_),
    Subtype.ext (hb.natTrans_ext cH' cH' _ _ fun m n => ?_)⟩⟩
  · change γ.1.app _ ≫ δ.1.app _ = 𝟙 _
    rw [← cancel_mono (e m n).hom, Category.assoc, hδ, reassoc_of% hγ,
      NatTrans.naturality_assoc, ← Functor.map_comp, hβ, CategoryTheory.Functor.map_id,
      Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, hα,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · change δ.1.app _ ≫ γ.1.app _ = 𝟙 _
    rw [← cancel_mono (e' m n).hom, Category.assoc, hγ, reassoc_of% hδ,
      NatTrans.naturality_assoc, ← Functor.map_comp, hβ', CategoryTheory.Functor.map_id,
      Category.comp_id, ← NatTrans.comp_app, ← Functor.map_comp, hα',
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.comp_id, Category.id_comp]

variable {M'' : CenteredBimod C D} {N'' : CenteredBimod D E} {Q'' : CenteredBimod C E}

/-- The identities induce the identity of a composite. -/
theorem isInducedFunctor_id_centered (c : CenteredBimod.Composite M N Q) :
    CenteredBimod.IsInducedFunctor c c (𝟙 M) (𝟙 N) (𝟙 Q) :=
  TensorCat.isInducedFunctor_id c.toComposite.functor

/-- A composite of induced bimodule functors is induced by the composites of the inducing
ones. -/
theorem isInducedFunctor_comp_bimod {A B C : TensCat k} {M M' M'' : BimodCatB A B}
    {N N' N'' : BimodCatB B C} {Q Q' Q'' : BimodCatB A C} {c : BimodCatB.Composite M N Q}
    {c' : BimodCatB.Composite M' N' Q'} {c'' : BimodCatB.Composite M'' N'' Q''}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : Q' ⟶ Q''}
    (h : BimodCatB.IsInducedFunctor c c' F G H) (h' : BimodCatB.IsInducedFunctor c' c'' F' G' H') :
    BimodCatB.IsInducedFunctor c c'' (F ≫ F') (G ≫ G') (H ≫ H') :=
  TensorCat.IsInducedFunctor.comp h h'

/-- A composite of induced functors is induced by the composites of the inducing ones. -/
theorem isInducedFunctor_comp_centered {c : CenteredBimod.Composite M N Q}
    {c' : CenteredBimod.Composite M' N' Q'} {c'' : CenteredBimod.Composite M'' N'' Q''}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : Q' ⟶ Q''}
    (h : CenteredBimod.IsInducedFunctor c c' F G H)
    (h' : CenteredBimod.IsInducedFunctor c' c'' F' G' H') :
    CenteredBimod.IsInducedFunctor c c'' (F ≫ F') (G ≫ G') (H ≫ H') :=
  isInducedFunctor_comp_bimod h h'

/-- A composite of induced functors is isomorphic to a functor induced by composites of the
inducing ones. -/
theorem nonempty_comp_iso_of_isInducedFunctor {c : CenteredBimod.Composite M N Q}
    {c' : CenteredBimod.Composite M' N' Q'} {c'' : CenteredBimod.Composite M'' N'' Q''}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : Q' ⟶ Q''}
    {F'' : M ⟶ M''} {G'' : N ⟶ N''} {H'' : Q ⟶ Q''}
    (h : CenteredBimod.IsInducedFunctor c c' F G H)
    (h' : CenteredBimod.IsInducedFunctor c' c'' F' G' H')
    (h'' : CenteredBimod.IsInducedFunctor c c'' F'' G'' H'') (α : F ≫ F' ≅ F'')
    (β : G ≫ G' ≅ G'') : Nonempty (H ≫ H' ≅ H'') :=
  nonempty_iso_of_isInducedFunctor_of_iso (isInducedFunctor_comp_centered h h') h'' α β

/-- Two composites of induced functors are isomorphic when the composites of the inducing ones
are. -/
theorem nonempty_comp_iso_comp_of_isInducedFunctor {K : CenteredBimod C E}
    {R : CenteredBimod C D} {T : CenteredBimod D E} {d : CenteredBimod.Composite R T K}
    {c : CenteredBimod.Composite M N Q}
    {c' : CenteredBimod.Composite M' N' Q'} {c'' : CenteredBimod.Composite M'' N'' Q''}
    {F : M ⟶ M'} {G : N ⟶ N'} {H : Q ⟶ Q'} {F' : M' ⟶ M''} {G' : N' ⟶ N''} {H' : Q' ⟶ Q''}
    {F₁ : M ⟶ R} {G₁ : N ⟶ T} {H₁ : Q ⟶ K} {F₂ : R ⟶ M''} {G₂ : T ⟶ N''} {H₂ : K ⟶ Q''}
    (h : CenteredBimod.IsInducedFunctor c c' F G H)
    (h' : CenteredBimod.IsInducedFunctor c' c'' F' G' H')
    (h₁ : CenteredBimod.IsInducedFunctor c d F₁ G₁ H₁)
    (h₂ : CenteredBimod.IsInducedFunctor d c'' F₂ G₂ H₂) (α : F ≫ F' ≅ F₁ ≫ F₂)
    (β : G ≫ G' ≅ G₁ ≫ G₂) : Nonempty (H ≫ H' ≅ H₁ ≫ H₂) :=
  nonempty_iso_of_isInducedFunctor_of_iso (isInducedFunctor_comp_centered h h')
    (isInducedFunctor_comp_centered h₁ h₂) α β

/-- Two composites of the same pair are equivalent by the functors that the identities induce. -/
theorem exists_equivalence_of_composites (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M N Q') :
    ∃ e : Bicategory.Equivalence Q Q', CenteredBimod.IsInducedFunctor c c' (𝟙 M) (𝟙 N) e.hom ∧
      CenteredBimod.IsInducedFunctor c' c (𝟙 M) (𝟙 N) e.inv := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_isInducedFunctor c c' (𝟙 M) (𝟙 N)
  obtain ⟨H', hH'⟩ := PrTensorLemmas.exists_isInducedFunctor c' c (𝟙 M) (𝟙 N)
  obtain ⟨η⟩ := nonempty_comp_iso_of_isInducedFunctor hH hH' (isInducedFunctor_id_centered c)
    (Bicategory.leftUnitor _) (Bicategory.leftUnitor _)
  obtain ⟨ε⟩ := nonempty_comp_iso_of_isInducedFunctor hH' hH (isInducedFunctor_id_centered c')
    (Bicategory.leftUnitor _) (Bicategory.leftUnitor _)
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε, hH, hH'⟩

end BraidedDualizability
