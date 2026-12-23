import Canon.Lemmas.ComplementaryLemmas.Syntomic.OpenCover
import Canon.Lemmas.ComplementaryLemmas.Syntomic.SmallSite

/-!
# Sheafification on the small syntomic-étale site

The affine schemes that are syntomic-étale over `X` are dense in the small syntomic-étale site and
form an essentially small category. So presheaves on the site can be sheafified.
-/

noncomputable section

universe u u'

open CategoryTheory Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency.types false

namespace ComplementaryLemmas.Syntomic

variable (X : Scheme.{u}) (p : ℕ)

/-- A syntomic morphism is locally of finite type. -/
theorem locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [Syntomic f] :
    LocallyOfFiniteType f :=
  (HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
    (RingHom.finiteType_stableUnderComposition.stableUnderCompositionWithLocalizationAway
      RingHom.finiteType_holdsForLocalizationAway).1).2 fun x ↦ by
    obtain ⟨V, U, hx, e, h⟩ := Syntomic.exists_affine (f := f) x
    algebraize [(f.appLE V.1 U.1 e).hom]
    have := h.finitePresentation
    exact ⟨V, U, hx, e, inferInstanceAs (Algebra.FiniteType Γ(Y, V.1) Γ(X, U.1))⟩

/-- Syntomic-étale morphisms as a property of morphisms. -/
abbrev syntomicEtale : MorphismProperty Scheme.{u} :=
  fun _ _ f ↦ SyntomicEtale p f

instance hasOpenCovers : SmallSite.HasOpenCovers (syntomicEtale p) (X.synEtTopology p) where
  comp_mem i _ f (_ : SyntomicEtale p f) := syntomicEtale_openImmersion_comp i f p
  ofArrows_mem U _ V g _ h := by
    refine Precoverage.generate_mem_toGrothendieck (C := X.SynEt p)
      (J := (Scheme.precoverage (syntomicEtale p)).comap
        (MorphismProperty.Over.forget _ ⊤ X ⋙ Over.forget X)) (R := Presieve.ofArrows V g) ?_
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows, Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨h, fun i ↦ syntomicEtale_of_isOpenImmersion (g i).left p⟩

instance essentiallySmall : EssentiallySmall.{u}
    ((syntomicEtale p).CostructuredArrow ⊤ Scheme.Spec X) :=
  SmallSite.essentiallySmall fun _ _ f h ↦ have := h.toSyntomic; locallyOfFiniteType f

variable (A : Type u') [Category.{u} A] {FA : A → A → Type*} {CD : A → Type u}
  [∀ X Y, FunLike (FA X Y) (CD X) (CD Y)] [ConcreteCategory.{u} A FA]
  [PreservesLimits (CategoryTheory.forget A)] [HasColimits A] [HasLimits A]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget A)]

instance hasSheafify : HasSheafify (X.synEtTopology p) A :=
  (SmallSite.hasSheafify _ _ A).1

instance wEqualsLocallyBijective : (X.synEtTopology p).WEqualsLocallyBijective A :=
  (SmallSite.hasSheafify _ _ A).2

end ComplementaryLemmas.Syntomic
