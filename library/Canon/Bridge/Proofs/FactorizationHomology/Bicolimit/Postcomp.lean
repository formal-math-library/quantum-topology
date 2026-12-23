/-
Bicolimits composed with equivalences of their apexes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Bicolimit.Cocone
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Bicolimits and equivalences of apexes

* `FactorizationHomology.Bridge.isBicolimit_postcomp`: a bicolimit composed with an equivalence of
  presentable linear categories is a bicolimit.
-/

open CategoryTheory Limits Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open Canon Canon.PresentableLinearCategory

variable {k : Type w} [CommRing k] {J : Type w} [SmallCategory J]
  {F : LocallyDiscrete J ⥤ᵖ PresentableLinearCategory.{w, w, w + 1} k}
  {D D' : PresentableLinearCategory.{w, w, w + 1} k}

theorem isEquivalence_precomposing (Φ : D ⟶ D') [Φ.functor.IsEquivalence]
    (E : PresentableLinearCategory.{w, w, w + 1} k) :
    ((precomposing D D' E).obj Φ).IsEquivalence := by
  have hA : Φ.functor.asEquivalence.functor.Additive := Φ.additive
  have hL : Φ.functor.asEquivalence.functor.Linear k := Φ.linear
  have : Φ.functor.asEquivalence.inverse.Additive := inferInstance
  let Ψ : D' ⟶ D :=
    { functor := Φ.functor.asEquivalence.inverse
      additive := inferInstance
      linear := inferInstance
      preservesColimits := inferInstance }
  let u : Φ ≫ Ψ ≅ 𝟙 D := PresentableLinearCategory.isoMk Φ.functor.asEquivalence.unitIso.symm
  let c : Ψ ≫ Φ ≅ 𝟙 D' := PresentableLinearCategory.isoMk Φ.functor.asEquivalence.counitIso
  refine (CategoryTheory.Equivalence.mk ((precomposing D D' E).obj Φ)
    ((precomposing D' D E).obj Ψ)
    (NatIso.ofComponents (fun Ξ => (λ_ Ξ).symm ≪≫ whiskerRightIso c.symm Ξ ≪≫ α_ Ψ Φ Ξ) ?_)
    (NatIso.ofComponents (fun Ξ => (α_ Φ Ψ Ξ).symm ≪≫ whiskerRightIso u Ξ ≪≫ λ_ Ξ)
      ?_)).isEquivalence_functor
  · exact fun {Ξ Ξ'} η => hom₂_ext fun y => natural η.iso.hom (c.inv.iso.hom.app y)
  · exact fun {Ξ Ξ'} η => hom₂_ext fun y => (natural η.iso.hom (u.hom.iso.hom.app y))
where
  natural {A : Type (w + 1)} [Category.{w} A] {B : Type (w + 1)} [Category.{w} B] {G G' : A ⥤ B}
      (η : G ⟶ G') {a b : A} (t : a ⟶ b) :
      η.app a ≫ 𝟙 _ ≫ G'.map t ≫ 𝟙 _ = (𝟙 _ ≫ G.map t ≫ 𝟙 _) ≫ η.app b := by
    simp

/-- A bicolimit composed with an equivalence of the apexes is a bicolimit. -/
theorem isBicolimit_postcomp {σ : F ⟶ constPseudofunctor _ D} (hσ : IsBicolimit σ) (Φ : D ⟶ D')
    [Φ.functor.IsEquivalence] : IsBicolimit (σ ≫ constPseudofunctorMap Φ) := fun E => by
  have := hσ E
  have := isEquivalence_precomposing Φ E
  refine Functor.isEquivalence_of_iso (F := (precomposing D D' E).obj Φ ⋙ coconePostcomp σ E)
    (NatIso.ofComponents (fun Ξ => coconeIsoOfComponents (fun i => Iso.refl _)
      fun {i j} f x => ?_) fun {Ξ Ξ'} η => ?_)
  · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (natIso_postcomp (σ ≫ constPseudofunctorMap Φ) Ξ f x).trans
      ((congrArg Ξ.functor.map (natIso_postcomp σ Φ f x)).trans ?_)
    exact (natIso_postcomp σ (Φ ≫ Ξ) f x).symm
  · refine Pseudofunctor.StrongTrans.homCategory.ext fun i => hom₂_ext fun x => ?_
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end FactorizationHomology.Bridge

end
