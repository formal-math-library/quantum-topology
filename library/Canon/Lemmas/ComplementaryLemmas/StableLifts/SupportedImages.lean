import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.ComplexFunctors
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Theory
import Canon.Lemmas.ComplementaryLemmas.StableLifts.ComplexFamilies

/-!
# Lifts of direct images with supports in open subsheaves

In the sheaf theories of derived categories of functors, the functors `A ↦ Rβ_*(j_!(A|_U))`, for the
open subsheaves `j : U ⊆ F`, come from functors of complexes, so they lift to stable ∞-categories.
The derived infinity-category enters as a localisation of a category of complexes.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData DerivedCategory InfinityCat

universe v w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type v) [Field k]

/-- The counit of the left Kan extension along a full subcategory becomes invertible after
restriction along any functor which factors through it. -/
lemma isIso_whiskeringLeft_map_counit {X Y Z : Cat.{v, v}} (φ : X ⥤ Y) (ψ : Y ⥤ Z) [ψ.Full]
    [ψ.Faithful] (χ : X ⥤ Z) (e : φ ⋙ ψ ≅ χ) (A : Z ⥤ ModuleCat.{v} k) :
    IsIso (((Functor.whiskeringLeft _ _ _).obj χ).map
      ((ψ.lanAdjunction (ModuleCat.{v} k)).counit.app A)) := by
  let W := Functor.whiskeringLeft Y Z (ModuleCat.{v} k)
  have : IsIso ((W.obj ψ).map ((ψ.lanAdjunction (ModuleCat.{v} k)).counit.app A)) :=
    IsIso.of_isIso_fac_left ((ψ.lanAdjunction _).right_triangle_components A)
  rw [← NatIso.isIso_map_iff ((Functor.whiskeringLeft X Z (ModuleCat.{v} k)).mapIso e)]
  exact Functor.map_isIso ((Functor.whiskeringLeft X Y (ModuleCat.{v} k)).obj φ)
    ((W.obj ψ).map ((ψ.lanAdjunction (ModuleCat.{v} k)).counit.app A))

variable [∀ X : Cat.{v, v}, HasDerivedCategory.{w} (X ⥤ ModuleCat.{v} k)]
  {C : Type v} [SmallCategory C] (P : PerfdData.{v, v, w'} C) (sm : CohomologicalSmoothness C)
  (Φ : (Cᵒᵖ ⥤ Cat.{v, v}) ⥤ Cat.{v, v})
  (hΦ : ∀ {F : Cᵒᵖ ⥤ Type v} (U : Subfunctor F), P.IsOpenSubfunctor U →
    ((inclusion Φ U).Full ∧ (inclusion Φ U).Faithful) ∧
      PreservesFiniteLimits ((inclusion Φ U).lan : (_ ⥤ ModuleCat.{v} k) ⥤ _))
  (hs : ∀ {W : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}} (p : W ⋙ typeToCat ⟶ Y)
    (O : Subfunctor W) (hO : P.IsOpenSubfunctor O),
    P.IsSmoothChart sm (Functor.whiskerRight O.ι typeToCat ≫ p) →
    (∀ (T : C) (t : Y.obj (op T)),
      P.IsProper (Y.fiberProj (Functor.whiskerRight p Cat.objects) t)) →
    Nonempty (openExtension k P Φ hΦ O hO ⋙ lowerStar k (Φ.map p).toFunctor ⊣
      restrict k (Φ.map (Functor.whiskerRight O.ι typeToCat ≫ p)).toFunctor))

variable {k P sm Φ hΦ hs}

/-- The functors `A ↦ Rβ_*(j_!(A|_U))`, for the open subsheaves `j : U ⊆ F`, have a lift. -/
theorem nonempty_stableLift_theory {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}}
    (β : F ⋙ typeToCat ⟶ Y) (hA : SSet.IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso
      (Φ.obj (F ⋙ typeToCat) ⥤ ModuleCat.{v} k) (ComplexShape.down ℤ)).inverseImage
        (IsFibrantComplex _).ι)) (derivedOfFibrant _)) :
    Nonempty (StableLift.{v + 1} (pushforwardSupported (theory k P sm Φ hΦ hs) β)) := by
  let J := ObjectProperty.FullSubcategory (P.IsOpenSubfunctor (F := F))
  have (U : J) := (hΦ U.obj U.property).2
  obtain ⟨ρ, ⟨κ⟩⟩ := exists_kInjectiveDerived_iso.{v}
    ((Φ.map β).toFunctor.ran : (_ ⥤ ModuleCat.{v} k) ⥤ _)
  let adj (U : J) := (inclusion Φ U.obj).lanAdjunction (ModuleCat.{v} k)
  have h {U U' : J} (f : U ⟶ U') (X : Φ.obj (F ⋙ typeToCat) ⥤ ModuleCat.{v} k) :
      IsIso (((Functor.whiskeringLeft _ _ _).obj (inclusion Φ U.obj)).map
        ((adj U').counit.app X)) :=
    have := (hΦ U'.obj U'.property).1.1
    have := (hΦ U'.obj U'.property).1.2
    isIso_whiskeringLeft_map_counit k
      (Φ.map (Functor.whiskerRight (Subfunctor.homOfLe (leOfHom f.hom)) typeToCat)).toFunctor
      (inclusion Φ U'.obj) (inclusion Φ U.obj)
      (compIso Φ (Functor.whiskerRight (Subfunctor.homOfLe (leOfHom f.hom)) typeToCat)
        (Functor.whiskerRight U'.obj.ι typeToCat) _ rfl) X
  have e := counitsIso adj h (isIso_restrict_openExtension k P Φ hΦ (F := F))
  have := StableLift.nonempty_stableLift (StableLift.compComplexIso e κ) hA
  exact this

/-- The case of representations of the groupoids of points. -/
theorem nonempty_stableLift_pointTheory {c : C} (hfin : ∀ T, Finite (c ⟶ T))
    (hc : ∀ R ∈ P.vTopology c, R (𝟙 c)) {F : Cᵒᵖ ⥤ Type v} {Y : Cᵒᵖ ⥤ Cat.{v, v}}
    (β : F ⋙ typeToCat ⟶ Y) (hA : SSet.IsLocalizationAt (nerveEdges ((HomologicalComplex.quasiIso
      ((points c).obj (F ⋙ typeToCat) ⥤ ModuleCat.{v} k) (ComplexShape.down ℤ)).inverseImage
        (IsFibrantComplex _).ι)) (derivedOfFibrant _)) :
    Nonempty (StableLift.{v + 1}
      (pushforwardSupported (pointTheory (sm := sm) P k hfin hc) β)) := by
  unfold pointTheory
  generalize_proofs _ hΦ hs
  exact nonempty_stableLift_theory (hΦ := hΦ) (hs := hs) β hA

end ComplementaryLemmas.DerivedFunctors
