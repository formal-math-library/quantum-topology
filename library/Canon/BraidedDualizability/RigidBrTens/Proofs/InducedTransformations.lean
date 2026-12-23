/-
Composites of bimodule functors and transformations along a 1-morphism.
-/
import Canon.Lemmas.PrTensor.InducedDiagram
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InducedTransformationExistence
import Canon.PrTensor.InducedDiagram
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Induced 3- and 4-morphisms along a 1-morphism

Two centred bimodule functors induce one on composites along a 1-morphism, and two bimodule
transformations between such functors induce a bimodule transformation.

* `BraidedDualizability.exists_isInducedFunctor_bimodCatB`: the induced 3-morphism.
* `BraidedDualizability.exists_isInducedDiagram_mk₁`: the induced 4-morphism.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Section 3.
-/

open CategoryTheory MonoidalCategory PrTensor

universe u

namespace BraidedDualizability

variable {k : Type u} [Field k]

section Bimod

variable {A B C : TensCat k} {M M' : BimodCatB A B} {N N' : BimodCatB B C}
  {Q Q' : BimodCatB A C}

/-- Between functors induced on composites by two pairs of bimodule functors, every pair of
bimodule transformations induces one: the two induced functors with it form a diagram induced
by the two arrows. -/
theorem exists_isInducedDiagram_arrow (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : Q ⟶ Q'}
    (hH : BimodCatB.IsInducedFunctor c c' F G H)
    (hH' : BimodCatB.IsInducedFunctor c c' F' G' H') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', BimodCatB.IsInducedDiagram c c' (ComposableArrows.mk₁ α)
      (ComposableArrows.mk₁ β) (ComposableArrows.mk₁ γ) := by
  have := Q'.isLocallyPresentable
  obtain ⟨e, he⟩ := hH
  obtain ⟨e', he'⟩ := hH'
  obtain ⟨γ, hγ⟩ := PrTensorLemmas.exists_hom_of_isInducedFunctorIso
    c.isRelativeDeligneKellyProduct (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H)
    (PrTensorLemmas.isCocontinuousLinear_bimodCatHom H')
    Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1
    Q'.rightAction_bilinear.1 c'.bimoduleStructure.2 he he' α β
  refine ⟨γ, Fin.cases e fun i => Fin.cases e' (fun i => i.elim0) i, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact he
    · exact he'
  · intro i j s m n
    fin_cases i <;> fin_cases j
    · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ _ = _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
        (c'.functor.functor.obj _).map (𝟙 _)
      simp
    · exact hγ m n
    · exact absurd (leOfHom s) (by decide)
    · obtain rfl : s = 𝟙 _ := Subsingleton.elim _ _
      simp only [CategoryTheory.Functor.map_id]
      change 𝟙 _ ≫ _ = _ ≫ (c'.functor.functor.map (𝟙 _)).app _ ≫
        (c'.functor.functor.obj _).map (𝟙 _)
      simp

end Bimod

variable {X Y : BrTensCat k} {C D E : CentralAlg X Y} {M M' : CenteredBimod C D}
  {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- Two centred bimodule functors induce one on composites along a 1-morphism. -/
theorem exists_isInducedFunctor_bimodCatB (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q', BimodCatB.IsInducedFunctor c.toComposite c'.toComposite F.toHom G.toHom
      H.toHom :=
  PrTensorLemmas.exists_isInducedFunctor c c' F G

/-- Two bimodule transformations between centred bimodule functors induce, between some induced
functors, a bimodule transformation that is their composite along a 1-morphism. -/
theorem exists_isInducedDiagram_mk₁ (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') {F F' : M ⟶ M'} {G G' : N ⟶ N'} (α : F ⟶ F')
    (β : G ⟶ G') : ∃ (H H' : Q ⟶ Q') (γ : H ⟶ H'),
      BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
        (ComposableArrows.mk₁ (X₀ := F.toHom) (X₁ := F'.toHom) α)
        (ComposableArrows.mk₁ (X₀ := G.toHom) (X₁ := G'.toHom) β)
        (ComposableArrows.mk₁ (X₀ := H.toHom) (X₁ := H'.toHom) γ) := by
  obtain ⟨H, hH⟩ := exists_isInducedFunctor_bimodCatB c c' F G
  obtain ⟨H', hH'⟩ := exists_isInducedFunctor_bimodCatB c c' F' G'
  obtain ⟨γ, hγ⟩ := exists_isInducedDiagram_arrow c.toComposite c'.toComposite hH hH'
    (α : F.toHom ⟶ F'.toHom) (β : G.toHom ⟶ G'.toHom)
  exact ⟨H, H', γ, hγ⟩

end BraidedDualizability
