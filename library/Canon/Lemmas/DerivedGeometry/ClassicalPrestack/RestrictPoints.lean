import Canon.DerivedGeometry.ClassicalDeRham
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Sub-prestacks in groupoids on sets of points

A property of the points of a prestack in groupoids that passes to the targets of morphisms cuts
out a prestack in groupoids, whose simplicial set of points is the full simplicial subset on the
points with the property, as the components of a Picard stack are.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.restrictPoints X P hP`, with
  `DerivedGeometry.ClassicalPrestack.restrictPointsι` and
  `DerivedGeometry.ClassicalPrestack.restrictPointsLift`.

## Main results

* `DerivedGeometry.ClassicalPrestack.mono_pointsMap_restrictPointsι`,
  `DerivedGeometry.ClassicalPrestack.range_pointsMap_restrictPointsι`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k) (P : ObjectProperty X.obj)
  (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b)

/-- The sub-prestack of the points with a property that passes to targets of morphisms. -/
def restrictPoints : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (P.ι ⋙ X.p)
  exists_lift a S f := by
    obtain ⟨b, φ, hφ⟩ := X.exists_lift a.obj (f : X.p.obj a.obj ⟶ S)
    exact ⟨⟨b, hP φ a.property⟩, P.homMk φ,
      IsHomLift.of_fac' (P.ι ⋙ X.p) f _ rfl (@IsHomLift.codomain_eq _ _ _ _ X.p _ _ _ _ _ φ hφ)
        (@IsHomLift.fac' _ _ _ _ X.p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b} φ :=
    isStronglyCocartesian_of_unique (P.ι ⋙ X.p) φ fun {c} g φ' h => by
      have := X.isStronglyCocartesian φ.hom
      have : X.p.IsHomLift (X.p.map φ.hom ≫ g) φ'.hom :=
        (show X.p.map φ'.hom = X.p.map φ.hom ≫ g from h) ▸ IsHomLift.map X.p φ'.hom
      obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
        Functor.IsStronglyCocartesian.universal_property X.p (X.p.map φ.hom) φ.hom g _ rfl φ'.hom
      refine ⟨P.homMk χ, ⟨(IsHomLift.eq_of_isHomLift X.p g χ).symm, P.hom_ext hc⟩,
        fun χ' hχ' => P.hom_ext (hu χ'.hom ⟨?_, congrArg (·.hom) hχ'.2⟩)⟩
      exact (show X.p.map χ'.hom = g from hχ'.1) ▸ IsHomLift.map X.p χ'.hom

/-- The inclusion of a sub-prestack on a set of points. -/
def restrictPointsι : (restrictPoints X P hP).toBasedCategory ⥤ᵇ X.toBasedCategory where
  toFunctor := P.ι
  w := rfl

variable {X P hP} {Z : ClassicalPrestack k} (G : Z.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- A morphism whose points have the property, as one to the sub-prestack. -/
def restrictPointsLift (hG : ∀ z, P (G.obj z)) :
    Z.toBasedCategory ⥤ᵇ (restrictPoints X P hP).toBasedCategory where
  toFunctor := P.lift G.toFunctor hG
  w := G.w

/-- The inclusion of a sub-prestack is injective on chains of points. -/
theorem mono_pointsMap_restrictPointsι : Mono (pointsMap (restrictPointsι X P hP)) := by
  have : ∀ n, Mono ((pointsMap (restrictPointsι X P hP)).app n) := fun n => by
    refine (CategoryTheory.mono_iff_injective _).2 fun σ τ h => ?_
    let σ' : ComposableArrows P.FullSubcategory n.unop.len := σ
    let τ' : ComposableArrows P.FullSubcategory n.unop.len := τ
    have h' : σ' ⋙ P.ι = τ' ⋙ P.ι := h
    show σ' = τ'
    refine CategoryTheory.Functor.ext
      (fun i => ObjectProperty.FullSubcategory.ext (Functor.congr_obj h' i)) fun i j f =>
        P.ι.map_injective ?_
    simpa [eqToHom_map] using Functor.congr_hom h' f
  exact NatTrans.mono_of_mono_app _

/-- The image of the inclusion of a sub-prestack is the full simplicial subset on its points. -/
theorem range_pointsMap_restrictPointsι :
    Subcomplex.range (pointsMap (restrictPointsι X P hP)) =
      InfinityCat.fullSubcomplex X.points {a | P (nerveEquiv a)} := by
  refine le_antisymm ?_ fun n σ hσ => ?_
  · rintro n _ ⟨τ, rfl⟩ v
    exact ((show ComposableArrows P.FullSubcategory n.unop.len from τ).obj
      (v.toOrderHom 0)).property
  · let σ' : ComposableArrows X.obj n.unop.len := σ
    have hmem : ∀ i, P (σ'.obj i) := fun i => hσ (SimplexCategory.const ⦋0⦌ n.unop i)
    exact ⟨(P.lift σ' hmem : ComposableArrows P.FullSubcategory n.unop.len), rfl⟩

end DerivedGeometry.ClassicalPrestack
