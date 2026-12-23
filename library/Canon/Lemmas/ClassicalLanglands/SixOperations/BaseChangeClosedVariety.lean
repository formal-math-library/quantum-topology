import Canon.Lemmas.ClassicalLanglands.SixOperations.BaseChangeClosed
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Base change of direct images along an arbitrary map

For direct and extraordinary inverse images on a family of triangulated categories over smooth
varieties, base change along a closed immersion follows from Kashiwara's equivalence and the
composition of direct images; base change along any map follows from that along closed immersions
and along projections, by factoring the map through its graph.

## Main results

* `ClassicalLanglands.ProperComparison.isIso_mate_of_isClosedImmersion`
* `ClassicalLanglands.ProperComparison.nonempty_baseChange_of_isClosedImmersion`
* `ClassicalLanglands.ProperComparison.nonempty_baseChange_of_graph`
-/

universe u v w

open CategoryTheory Limits Pretriangulated AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ClassicalLanglands.ProperComparison

variable {k : Type u} [Field k] {H : SmoothVariety k → Type v} [∀ X, Category.{w} (H X)]
  (pull : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H Y ⥤ H X))
  (push : ∀ {X Y : SmoothVariety k}, (X ⟶ Y) → (H X ⥤ H Y))
  (pushComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
    Nonempty (push f ⋙ push g ≅ push (f ≫ g)))

section Closed

variable [∀ X, HasShift (H X) ℤ] [∀ X, HasZeroObject (H X)] [∀ X, Preadditive (H X)]
  [∀ X (n : ℤ), (shiftFunctor (H X) n).Additive] [∀ X, Pretriangulated (H X)]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).CommShift ℤ]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (pull f).IsTriangulated]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (push f).CommShift ℤ]
  [∀ {X Y : SmoothVariety k} (f : X ⟶ Y), (push f).IsTriangulated]
  (closedAdj : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y), IsClosedImmersion (toSchemeHom g) →
    (push g ⊣ pull g))
  (hunit : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)),
    IsIso (closedAdj g hg).unit)
  (openAdj : ∀ (X : SmoothVariety k) (U : X.obj.left.Opens),
    pull (openInclusion X U) ⊣ push (openInclusion X U))
  (hcounit : ∀ (X : SmoothVariety k) (U : X.obj.left.Opens), IsIso (openAdj X U).counit)
  (hvanish : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
    (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H X),
    IsZero ((pull (openInclusion Y U)).obj ((push g).obj M)))
  (hker : ∀ {X Y : SmoothVariety k} (g : X ⟶ Y) (_ : IsClosedImmersion (toSchemeHom g))
    (U : Y.obj.left.Opens) (_ : (U : Set Y.obj.left) = (Set.range (toSchemeHom g))ᶜ) (M : H Y),
    IsZero ((pull (openInclusion Y U)).obj M) → (push g).essImage M)

include pushComp closedAdj hunit openAdj hcounit hvanish hker in
/-- **The mate along a closed immersion is invertible**, for any adjunctions and any isomorphism
of the two composite direct images. -/
theorem isIso_mate_of_isClosedImmersion {X Y W V : SmoothVariety k} (g' : V ⟶ X)
    (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y) [hg : IsClosedImmersion (toSchemeHom g)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g))
    (adj' : push g' ⊣ pull g') (adj : push g ⊣ pull g)
    (e : push f' ⋙ push g ≅ push g' ⋙ push f) :
    IsIso (mateEquiv adj' adj (TwoSquare.mk (push f') (push g') (push g) (push f) e.hom)).natTrans := by
  have hg' : IsClosedImmersion (toSchemeHom g') := MorphismProperty.of_isPullback h.flip hg
  let U : Y.obj.left.Opens :=
    ⟨(Set.range (toSchemeHom g))ᶜ, (toSchemeHom g).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU' : ((toSchemeHom f ⁻¹ᵁ U : X.obj.left.Opens) : Set X.obj.left) =
      (Set.range (toSchemeHom g'))ᶜ := by
    rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
      Function.Surjective.range_comp (f := ⇑h.isoPullback.hom)
        h.isoPullback.hom.homeomorph.surjective, Scheme.Pullback.range_fst]
    rfl
  have := hunit g hg
  have := hunit g' hg'
  have := (closedAdj g hg).fullyFaithfulLOfIsIsoUnit.full
  have := (closedAdj g hg).fullyFaithfulLOfIsIsoUnit.faithful
  have := (closedAdj g' hg').fullyFaithfulLOfIsIsoUnit.full
  have := (closedAdj g' hg').fullyFaithfulLOfIsIsoUnit.faithful
  have := hcounit X (toSchemeHom f ⁻¹ᵁ U)
  exact adj'.isIso_mate adj e fun M => adj'.isIso_map_map_counit_of_supports (openAdj X _)
    (hvanish g' hg' _ hU') (hker g' hg' _ hU') adj (openAdj Y U) (hvanish g hg U rfl)
    ((pushComp (restrictHom f U _ le_rfl) (openInclusion Y U)).some ≪≫
      eqToIso (congrArg push (restrictHom_comp f U _ le_rfl)) ≪≫
        (pushComp (openInclusion X _) f).some.symm) M

include pushComp closedAdj hunit openAdj hcounit hvanish hker in
/-- **Base change along a closed immersion.** -/
theorem nonempty_baseChange_of_isClosedImmersion {X Y W V : SmoothVariety k} (g' : V ⟶ X)
    (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y) [hg : IsClosedImmersion (toSchemeHom g)]
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f') := by
  have hg' : IsClosedImmersion (toSchemeHom g') := MorphismProperty.of_isPullback h.flip hg
  have := isIso_mate_of_isClosedImmersion pull push pushComp closedAdj hunit openAdj hcounit
    hvanish hker g' f' f g h (closedAdj g' hg') (closedAdj g hg)
    ((pushComp f' g).some ≪≫ eqToIso (congrArg push (show f' ≫ g = g' ≫ f from
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w.symm))) ≪≫ (pushComp g' f).some.symm)
  exact ⟨(@asIso _ _ _ _ _ this).symm⟩

end Closed

/-- **Base change along any map**, from base change along closed immersions and along projections
`W × Y → Y`. -/
theorem nonempty_baseChange_of_graph
    (pullComp : ∀ {X Y Z : SmoothVariety k} (f : X ⟶ Y) (g : Y ⟶ Z),
      Nonempty (pull g ⋙ pull f ≅ pull (f ≫ g)))
    (hclosed : ∀ {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y),
      IsClosedImmersion (toSchemeHom g) →
      IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g) →
      Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f'))
    (hprojection : ∀ {X Y W V : SmoothVariety k} (f : X ⟶ Y) (p' : V ⟶ X)
      (f' : V ⟶ pullbackVariety (toPoint W) (toPoint Y)),
      IsPullback (toSchemeHom p') (toSchemeHom f') (toSchemeHom f)
        (toSchemeHom (pullbackSnd (toPoint W) (toPoint Y))) →
      Nonempty (push f ⋙ pull (pullbackSnd (toPoint W) (toPoint Y)) ≅ pull p' ⋙ push f'))
    {X Y W V : SmoothVariety k} (g' : V ⟶ X) (f' : V ⟶ W) (f : X ⟶ Y) (g : W ⟶ Y)
    (h : IsPullback (toSchemeHom g') (toSchemeHom f') (toSchemeHom f) (toSchemeHom g)) :
    Nonempty (push f ⋙ pull g ≅ pull g' ⋙ push f') := by
  let p := pullbackSnd (toPoint W) (toPoint Y)
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_lift (toPoint W) (toPoint Y) (𝟙 W) g
    (ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((Category.id_comp _).trans (Over.w g.hom).symm)))
  have hγ := isClosedImmersion_of_comp_eq_id hγ₁
  obtain ⟨γ', hγ'₁, hγ'₂⟩ := exists_lift p f (f' ≫ γ) g' (by
    rw [Category.assoc, hγ₂]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext h.w.symm))
  have hsq := (isPullback_pullbackVariety p f).flip
  have hl : IsPullback (toSchemeHom γ') (toSchemeHom f') (toSchemeHom (pullbackFst p f))
      (toSchemeHom γ) := by
    refine IsPullback.of_right ?_ (congrArg toSchemeHom hγ'₁) hsq
    rw [show toSchemeHom γ' ≫ toSchemeHom (pullbackSnd p f) = toSchemeHom g' from
        congrArg toSchemeHom hγ'₂,
      show toSchemeHom γ ≫ toSchemeHom p = toSchemeHom g from congrArg toSchemeHom hγ₂]
    exact h
  obtain ⟨e₁⟩ := hprojection f _ _ hsq
  obtain ⟨e₂⟩ := hclosed γ' f' (pullbackFst p f) γ hγ hl
  exact ⟨Functor.isoWhiskerLeft (push f) ((pullComp γ p).some ≪≫ eqToIso (congrArg pull hγ₂)).symm
    ≪≫ (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ _ ≪≫ Functor.associator _ _ _
    ≪≫ Functor.isoWhiskerLeft _ e₂ ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((pullComp γ' (pullbackSnd p f)).some ≪≫
      eqToIso (congrArg pull hγ'₂)) _⟩

end ClassicalLanglands.ProperComparison
