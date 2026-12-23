import Canon.AlgebraicGeometry.Perfectoid.Diamond.SolidKernel
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.BaseChange
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Projection
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Theory

/-!
# Direct images with compact support on derived categories of points

In the sheaf theory of derived categories of representations of the groupoids of points, every
relatively `0`-truncated map of stacks has a direct image with compact support, with base change and
the projection formula.
-/

open CategoryTheory Limits Opposite MonoidalCategory AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe u v w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

open TwoFiberProduct

variable {C : Type u} [Category.{v} C] (c : C) {W X Y S : Cᵒᵖ ⥤ Cat.{v, v}}

/-- Relatively `0`-truncated maps are faithful on points. -/
lemma faithful_points {f : X ⟶ Y} (hf : IsRelativelyZeroTruncated f) :
    ((points c).map f).toFunctor.Faithful where
  map_injective h := Core.hom_ext ((hf (op c)).map_injective (congrArg (fun u => u.iso.hom) h))

/-- The fibres of a functor `φ` with a full composite `r ∘ φ`, where `r` is faithful, have at most
one point. -/
lemma subsingleton_fibre_of_full {𝒲 𝒴 𝒵 : Type w} [SmallCategory 𝒲] [SmallCategory 𝒴]
    [SmallCategory 𝒵] [IsGroupoid 𝒲] [IsGroupoid 𝒴] (φ : 𝒲 ⥤ 𝒴) (r : 𝒴 ⥤ 𝒵) [r.Faithful]
    [(φ ⋙ r).Full] (y : 𝒴) : Subsingleton (Fibre φ y) := by
  refine ⟨fun p q => ?_⟩
  obtain ⟨w, h⟩ := p
  obtain ⟨w', h'⟩ := q
  obtain ⟨u, hu⟩ := (φ ⋙ r).map_surjective (r.map (inv h ≫ h'))
  refine Quotient.sound ⟨u, r.map_injective ?_⟩
  rw [r.map_comp]
  refine (congrArg (r.map h ≫ ·) hu).trans ?_
  rw [← r.map_comp, IsIso.hom_inv_id_assoc]

variable (k : Type v) [Field k] [∀ X : Cat.{v, v}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{v} k)]

/-- The direct image with compact support on the points of stacks. -/
def pointShriek (f : X ⟶ Y) (hf : IsRelativelyZeroTruncated f) :
    Sheaves k ((points c).obj X) ⥤ Sheaves k ((points c).obj Y) :=
  have := faithful_points c hf
  have := preservesFiniteLimits_lan_of_faithful k ((points c).map f).toFunctor
  lowerShriek k ((points c).map f).toFunctor

/-- The direct image with compact support is left adjoint to restriction. -/
def pointShriekAdj (f : X ⟶ Y) (hf : IsRelativelyZeroTruncated f) :
    pointShriek c k f hf ⊣ restrict k ((points c).map f).toFunctor :=
  have := faithful_points c hf
  have := preservesFiniteLimits_lan_of_faithful k ((points c).map f).toFunctor
  lowerShriekAdj k ((points c).map f).toFunctor

attribute [local instance] derivedTensor

variable {sm} (P : PerfdData.{u, v, w} C) {c}

/-- The direct images with compact support of relatively `0`-truncated maps. -/
def pointKernels (hfin : ∀ T, Finite (c ⟶ T)) (hc : ∀ R ∈ P.vTopology c, R (𝟙 c)) :
    CompactifiableKernels (pointTheory P (sm := sm) k hfin hc) where
  IsCompactifiable _ _ f := IsRelativelyZeroTruncated f
  isRelativelyZeroTruncated hf := hf
  isCompactifiable_id X T := inferInstanceAs (𝟭 _).Faithful
  isCompactifiable_comp {X Y Z f g} hf hg T := by
    have := hf T
    have := hg T
    exact inferInstanceAs ((f.app T).toFunctor ⋙ (g.app T).toFunctor).Faithful
  isCompactifiable_of_comp {X Y Z f g} hf hg T := by
    have : ((f.app T).toFunctor ⋙ (g.app T).toFunctor).Faithful := hf T
    exact Functor.Faithful.of_comp (f.app T).toFunctor (g.app T).toFunctor
  isCompactifiable_of_isTwoCartesian h := by
    obtain ⟨c, hc, e⟩ := h
    have H (T : Cᵒᵖ) := (isEquivalence_lift_iff hc T).1 (e T)
    refine ⟨fun hf T => ?_, fun hg T => ?_⟩
    · have := hf T
      exact (H T).faithful
    · have := hg T
      exact (H T).flip.faithful
  isCompactifiable_of_isOpen U _ := fun _ =>
    ⟨fun _ => Subsingleton.elim (α := _ ⟶ (_ : Discrete _)) _ _⟩
  lowerShriek f hf := pointShriek c k f hf
  nonempty_lowerShriek_id X :=
    ⟨(pointShriekAdj c k (𝟙 X) _).leftAdjointUniq (Adjunction.id.ofNatIsoRight
      (restrictId k _ (Cat.Hom.toNatIso (eqToIso ((points c).map_id X)))).symm)⟩
  nonempty_lowerShriek_comp f g hf hg := ⟨(pointShriekAdj c k (f ≫ g) _).leftAdjointUniq
    (((pointShriekAdj c k f hf).comp (pointShriekAdj c k g hg)).ofNatIsoRight
      (restrictComp k _ _ _ (compIso (points c) f g _ rfl)).symm)⟩
  nonempty_baseChange {W X Y S a b f g} h hf := by
    obtain ⟨i, hi, e⟩ := h
    have H (T : Cᵒᵖ) := (isEquivalence_lift_iff hi T).1 (e T)
    have := faithful_points c hf
    have := faithful_points c (f := b) fun T => have := hf T; (H T).faithful
    have := preservesFiniteLimits_lan_of_faithful k ((points c).map f).toFunctor
    have := preservesFiniteLimits_lan_of_faithful k ((points c).map b).toFunctor
    exact ⟨baseChange k (a := ((points c).map a).toFunctor) (b := ((points c).map b).toFunctor)
      (f := ((points c).map f).toFunctor) (g := ((points c).map g).toFunctor)
      (isCatPullback_core (H _))⟩
  nonempty_pullback_monoidal f := nonempty_monoidal_restrict k _
  nonempty_projection f hf :=
    have := faithful_points c hf
    have := preservesFiniteLimits_lan_of_faithful k ((points c).map f).toFunctor
    ⟨projectionFormula k ((points c).map f).toFunctor⟩
  nonempty_projection' f hf :=
    have := faithful_points c hf
    have := preservesFiniteLimits_lan_of_faithful k ((points c).map f).toFunctor
    ⟨projectionFormula' k ((points c).map f).toFunctor⟩
  nonempty_lowerShriek_open U hU := ⟨Iso.refl _⟩
  nonempty_lowerShriek_proper p hp hp' :=
    have := faithful_points c hp
    ⟨(pointShriekAdj c k p hp).leftAdjointUniq (lowerStarAdj' k ((points c).map p).toFunctor
      fun y => finite_fibre_of_isProper p y hfin hc (hp' c y.of))⟩
  nonempty_lowerShriek_diag {X S} f hf h := by
    have := faithful_points c h
    have h₁ : ((points c).map (Functor.fiberProductFst f f)).toFunctor.Faithful :=
      faithful_points c fun T => by
        have := hf T
        exact (isCatPullback_fiberProduct f f T).flip.faithful
    have h₂ : (((points c).map (Functor.fiberProductDiag f)).toFunctor ⋙
        ((points c).map (Functor.fiberProductFst f f)).toFunctor).Full := by
      have e : (points c).map (Functor.fiberProductDiag f) ≫
          (points c).map (Functor.fiberProductFst f f) = 𝟙 _ := by
        rw [← Functor.map_comp, ← (points c).map_id]
        exact congrArg _ ((pullback.lift_snd_assoc _ _ _ _).trans (prod.lift_fst _ _))
      exact @Functor.Full.of_iso _ _ _ _ _ _ (inferInstanceAs (𝟭 ((points c).obj X)).Full)
        (Cat.Hom.toNatIso (eqToIso e)).symm
    have h₃ (y) : Finite (Fibre ((points c).map (Functor.fiberProductDiag f)).toFunctor y) :=
      have := subsingleton_fibre_of_full ((points c).map (Functor.fiberProductDiag f)).toFunctor
        ((points c).map (Functor.fiberProductFst f f)).toFunctor y
      inferInstance
    exact ⟨(pointShriekAdj c k _ h).leftAdjointUniq (lowerStarAdj' k _ h₃)⟩

end ComplementaryLemmas.DerivedFunctors
