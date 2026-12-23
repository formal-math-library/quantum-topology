/-
Composition of 2-morphisms of a presentation as composition of bimodule functors.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.FusionFieldTheory.Proofs.Core.Composition
import Canon.TensorCat.FinBimodEnd

/-!
# Composition of labelled 2-morphisms as a functor

Composition in the space of 1-morphisms between two objects is a functor of two variables on the
homotopy categories of 2-morphisms. On labels it is composition of bimodule functors, naturally in
bimodule transformations, so whiskering a 3-morphism by a labelled 2-morphism is whiskering of
transformations.

* `FusionFieldTheory.exists_compositionFunctor_iso`: composition on labels.
* `FusionFieldTheory.eq_id_of_compositionFunctor_map_eq_id`: detection of automorphisms by
  composition with a labelled 2-morphism.
-/

namespace FusionFieldTheory

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

universe w

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{w, w, w + 1} k}

/-- Composition of the labels of two bimodule functors is the label of their composite, naturally
in bimodule transformations of both. -/
theorem exists_compositionFunctor_iso (M N Q : FinBimodCat k C D) :
    ∃ e : ∀ (f : M ⟶ N) (g : N ⟶ Q),
        (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
          (isCompleteNFoldSegal_oneHom P C D)).obj
            ((threeFunctor P M N).obj f, (threeFunctor P N Q).obj g) ≅
          (threeFunctor P M Q).obj (f ≫ g),
      ∀ {f f' : M ⟶ N} {g g' : N ⟶ Q} (a : f ⟶ f') (b : g ⟶ g'),
        (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
          (isCompleteNFoldSegal_oneHom P C D)).map
            (Prod.mkHom ((threeFunctor P M N).map a) ((threeFunctor P N Q).map b)) ≫
              (e f' g').hom =
          (e f g).hom ≫ (threeFunctor P M Q).map ((a ▷ g) ≫ (f' ◁ b)) := by
  obtain ⟨t, ht⟩ := P.three_hcomp M N Q
  obtain ⟨i, j, l, hu⟩ := exists_natIso_of_isNaturalCompositeAt ht
  let c := Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  let η := Core.compositionFunctorIso (P.one M) (P.one N) (P.one Q)
    (isCompleteNFoldSegal_oneHom P C D)
  refine ⟨fun f g => c.mapIso (Iso.prod (i (f, g)).symm (j (f, g)).symm) ≪≫
    η.app (hoCat.mk (t (f, g))) ≪≫ l (f, g), fun {f f' g g'} a b => ?_⟩
  obtain ⟨u, h₁, h₂, h₃⟩ := hu (τ := (f, g)) (τ' := (f', g')) (a, b)
  have e₁ : hoCat.homMk (P.three a) ≫ (i (f', g')).inv =
      (i (f, g)).inv ≫ (hoCat.map ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).compFirst
        (P.one M) (P.one N) (P.one Q))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  have e₂ : hoCat.homMk (P.three b) ≫ (j (f', g')).inv =
      (j (f, g)).inv ≫ (hoCat.map ((oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D)).compSecond
        (P.one M) (P.one N) (P.one Q))).map u := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  have e₀ : Prod.mkHom ((threeFunctor P M N).map a) ((threeFunctor P N Q).map b) ≫
        (Iso.prod (i (f', g')).symm (j (f', g')).symm).hom =
      (Iso.prod (i (f, g)).symm (j (f, g)).symm).hom ≫ (Core.witnessPair _ _ _).map u :=
    Prod.ext e₁ e₂
  have nat : (Core.witnessPair _ _ _ ⋙ c).map u ≫ η.hom.app _ =
      η.hom.app _ ≫ _ := η.hom.naturality u
  refine ((c.map_comp_assoc _ _ _).symm.trans ((congrArg (c.map · ≫ _) e₀).trans
    (c.map_comp_assoc _ _ _))).trans ((congrArg (c.map _ ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (l (f', g')).hom) nat).trans
    ((Category.assoc _ _ _).trans ((congrArg (η.hom.app _ ≫ ·) h₃).trans
      (Category.assoc _ _ _).symm)))

/-- An automorphism of a labelled 2-morphism whose endomorphisms are zero or invertible is the
identity as soon as its composite with a labelled 2-morphism whose composite with it is non-zero
is the identity. -/
theorem eq_id_of_compositionFunctor_map_eq_id {M N Q : FinBimodCat k C D} {f : M ⟶ N}
    {g : N ⟶ Q} (hf : ∀ a : f ⟶ f, a = 0 ∨ IsIso a) (hfg : 𝟙 (f ≫ g) ≠ 0)
    {θ : (threeFunctor P M N).obj f ⟶ (threeFunctor P M N).obj f}
    (h : (Core.compositionFunctor (P.one M) (P.one N) (P.one Q)
      (isCompleteNFoldSegal_oneHom P C D)).map
        (Prod.mkHom θ (𝟙 ((threeFunctor P N Q).obj g))) = 𝟙 _) : θ = 𝟙 _ := by
  obtain ⟨e, he⟩ := exists_compositionFunctor_iso P M N Q
  obtain ⟨a, rfl⟩ := (threeFunctor P M N).map_surjective θ
  have he' := he a (𝟙 g)
  rw [CategoryTheory.Functor.map_id, h, Category.id_comp] at he'
  have h₁ : (threeFunctor P M Q).map ((a ▷ g) ≫ (f ◁ 𝟙 g)) = 𝟙 _ :=
    (cancel_epi (e f g).hom).1 (he'.symm.trans (Category.comp_id _).symm)
  rw [← (threeFunctor P M Q).map_id, Bicategory.whiskerLeft_id, Category.comp_id] at h₁
  have h₂ : (a - 𝟙 f) ▷ g = 0 := BimoduleFunctor.hom_ext (by
    ext m
    have := g.isRightExactLinear.1
    have e : (a - 𝟙 f).1.app m = a.1.app m - (𝟙 f : f ⟶ f).1.app m := (sub_eq_add_neg _ _).symm
    exact (congrArg g.toFunctor.map e).trans (g.toFunctor.map_sub.trans (sub_eq_zero.2
      ((congrArg (fun t => t.1.app m) ((threeFunctor P M Q).map_injective h₁)).trans
        (g.toFunctor.map_id _).symm))))
  rcases hf (a - 𝟙 f) with h₀ | h₀
  · rw [sub_eq_zero.1 h₀, CategoryTheory.Functor.map_id]
  · refine absurd ?_ hfg
    rw [← Bicategory.id_whiskerRight, ← IsIso.hom_inv_id (a - 𝟙 f), Bicategory.comp_whiskerRight,
      h₂, Limits.zero_comp]

end FusionFieldTheory
