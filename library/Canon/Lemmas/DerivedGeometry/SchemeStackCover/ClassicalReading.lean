import Canon.Lemmas.DerivedGeometry.SchemeStacks.OrdinaryPoints
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.AffineOpenImmersion
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Unique
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase

/-!
# Reading the points of a scheme in a prestack

If the points of a scheme `X` map to a prestack `W` by an equivalence on ordinary algebras, then
`X` underlies `W`, by a retraction of that map, and the points of `W` have a function to those of
`X` that takes the image of each point of `X` to that point.

## Main results

* `DerivedGeometry.Prestack.exists_isUnderlyingScheme_of_schemeOnClassicalPoints`.
* `DerivedGeometry.Prestack.exists_pointFunction_schemeOnClassicalPoints`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W : Prestack k}
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}

/-- A map out of the points of a scheme that is an equivalence on ordinary algebras has a strict
retraction there, which exhibits the scheme as underlying. -/
theorem exists_isUnderlyingScheme_of_schemeOnClassicalPoints
    (η : (schemeOrdinaryPoints k).obj X ⟶ W.obj)
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    ∃ e : (classicalPoints W.obj).left ⟶ schemePointsNerve X,
      IsUnderlyingScheme W.obj X e ∧ schemeOnClassicalPoints η ≫ e = 𝟙 _ := by
  have hp : leftFibrations (schemePointsProjection X) := leftFibrations_nerveMap_π_small _
  have hq := ClosedSupport.leftFibrations_classicalPointsAlgebra W
  have := hp.innerFibration
  have := hq.innerFibration
  have := quasicategory_classicalPoints W
  have he : IsEquivalenceOver (schemePointsProjection X) (classicalPointsAlgebra W.obj)
      (schemeOnClassicalPoints η) :=
    hη.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration rfl
  obtain ⟨-, g, hg, h₁, h₂⟩ := id he
  have hinv : IsEquivalenceOver (classicalPointsAlgebra W.obj) (schemePointsProjection X) g :=
    ⟨hg, schemeOnClassicalPoints η, he.1,
      CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hq) h₂,
      CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hp) h₁⟩
  refine ⟨g, ⟨hg, hinv.isEquivalence⟩, ?_⟩
  obtain ⟨-, H, h₀, h₁', hH, -⟩ := h₁
  have hc := (ReducedPoints.isDiscreteLeftFibration_elements_small _).cylinder_eq H
    (h := schemePointsProjection X) (by simpa using hH)
  have := congrArg (ι₁ ≫ ·) hc
  simpa [h₀, h₁'] using this

/-- **The point function of a prestack through which the points of a scheme are read.** -/
theorem exists_pointFunction_schemeOnClassicalPoints
    (η : (schemeOrdinaryPoints k).obj X ⟶ W.obj)
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    ∃ (s : ∀ x, (algSpec (CommRingCat.of k)).obj
        (op (pointRing (animatedAlgebras.piZero k) W.proj x)) ⟶ X)
      (c : ∀ t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements,
        pointRing (animatedAlgebras.piZero k) W.proj
          (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) ≅ t.1),
      (∀ x y (d : SSet.Edge x y),
        (algSpec _).map (pointMap (animatedAlgebras.piZero k) W.proj d).op ≫ s x = s y) ∧
      (∀ {t t' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (f : t ⟶ t'),
        pointMap (animatedAlgebras.piZero k) W.proj ((nerve.edgeMk f).map η.left) ≫ (c t').hom =
          (c t).hom ≫ f.1) ∧
      ∀ t, s (η.left.app (op ⦋0⦌) (nerveEquiv.symm t)) =
        (algSpec _).map (c t).inv.op ≫ t.2 := by
  obtain ⟨e, he, hret⟩ := exists_isUnderlyingScheme_of_schemeOnClassicalPoints η hη
  obtain ⟨s, hsv, hs, -⟩ := exists_pointFunction_extends he
  let v (t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :=
    (schemeOnClassicalPoints η).app (op ⦋0⦌) (nerveEquiv.symm t)
  have hv (t) : pointElement e (v t) = t :=
    (congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app hret (op ⦋0⦌))
      (nerveEquiv.symm t))).trans (Equiv.apply_symm_apply _ _)
  let c (t : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements) :=
    (asIso (classicalPointRingMap he (v t))).symm ≪≫ eqToIso (congrArg Sigma.fst (hv t))
  refine ⟨s, c, hs, ?_, ?_⟩
  · intro t t' f
    let a := (nerve.edgeMk f).map (schemeOnClassicalPoints η)
    have hn := classicalPointRingMap_naturality he a
    have hm : nerve.homEquiv (a.map e) = eqToHom (hv t) ≫ f ≫ eqToHom (hv t').symm := by
      refine (ClosedSupport.homEquiv_map_congr hret (nerve.edgeMk f)).trans ?_
      rw [show nerve.homEquiv ((nerve.edgeMk f).map
          (𝟙 (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements))) = f from
        (congrArg nerve.homEquiv (SSet.Edge.ext rfl)).trans (nerve.homEquiv_edgeMk f)]
      rfl
    have key : ∀ {z z' : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements}
        (hz : z = t) (hz' : z' = t') (m : z ⟶ z'), m = eqToHom hz ≫ f ≫ eqToHom hz'.symm →
        ∀ {R R' : CommAlgCat.{u} k} (i : z.1 ⟶ R) (i' : z'.1 ⟶ R') [IsIso i] [IsIso i']
          (p : R ⟶ R'), m.val ≫ i' = i ≫ p →
          p ≫ ((asIso i').symm ≪≫ eqToIso (congrArg Sigma.fst hz')).hom =
            ((asIso i).symm ≪≫ eqToIso (congrArg Sigma.fst hz)).hom ≫ f.1 := by
      rintro _ _ rfl rfl m rfl R R' i i' _ _ p hp
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hp
      simp only [eqToIso_refl, Iso.trans_refl, Iso.symm_hom, asIso_inv]
      rw [IsIso.comp_inv_eq, Category.assoc, hp, IsIso.inv_hom_id_assoc]
    exact @key _ _ (hv t) (hv t') _ hm _ _ _ _ (isIso_classicalPointRingMap he (v t))
      (isIso_classicalPointRingMap he (v t')) _ hn
  · intro t
    refine (hsv (v t)).trans ?_
    have key : ∀ {z : ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements} (hz : z = t)
        {R : CommAlgCat.{u} k} (i : z.1 ⟶ R) [IsIso i],
        (algSpec (CommRingCat.of k)).map i.op ≫ z.2 = (algSpec _).map
          ((asIso i).symm ≪≫ eqToIso (congrArg Sigma.fst hz)).inv.op ≫ t.2 := by
      rintro _ rfl R i _
      simp
    exact @key _ (hv t) _ (classicalPointRingMap he (v t)) (isIso_classicalPointRingMap he (v t))

end DerivedGeometry.Prestack

end
