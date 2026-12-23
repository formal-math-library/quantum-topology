import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.SliceAffine
import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.SimplicialModules.MonoidalPullback
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.QCStable
import Canon.Lemmas.InfinityCat.AdjunctionAcrossEquivalence
import Canon.Lemmas.InfinityCat.FamilySheaves.Affine
import Canon.Lemmas.InfinityCat.UnderlyingEquivalence

/-!
# Pushforward of sheaves through a descended family of modules

Let the quasi-coherent sheaves on prestacks over a commutative ring be, compatibly with pullback,
the sheaves of a family over animated algebras along the points.  Then right adjoints of pullback
of the latter give right adjoints of pullback of the former, preserving small colimits or
conservative with them; for a family of modules and a map affine on points this is the affine
pushforward (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `DerivedGeometry.Prestack.exists_qcPushforward_of_descended`
* `DerivedGeometry.Prestack.exists_qcPushforward_affine`
* `DerivedGeometry.Prestack.exists_qcPushforward_slice`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {M : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}} (hq₂ : IsCoCartesianFamily q₂)
  (D : ∀ Y : Prestack k,
    (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
  (hD : ∀ Y : Prestack k,
    IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hnat : ∀ {X Y : Prestack k} (f : X ⟶ Y),
    D Y ≫ qcPullback f = FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X)

include hD hnat in
/-- **Right adjoints of pullback pass to quasi-coherent sheaves.** -/
theorem exists_qcPushforward_of_descended {X Y : Prestack k} (f : X ⟶ Y)
    {G' : underlyingQCat (FamilySheaves.sheaves hq₂ X.proj) ⟶
      underlyingQCat (FamilySheaves.sheaves hq₂ Y.proj)}
    (adj : InfinityCat.Adjunction
      (FamilySheaves.pullbackFunctor hq₂ (Hom.points f) (Hom.points_proj f)) G') :
    ∃ (G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y))
      (_ : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G),
      (SSet.PreservesSmallColimits.{u} G'.hom → SSet.PreservesSmallColimits.{u} G.hom) ∧
      (IsConservative G'.hom → IsConservative G.hom) := by
  have := fun Y : Prestack k => (isSymmetricMonoidal_qcProj hq Y).isCoCartesianFibration.1
  have := fun Y : Prestack k =>
    (hq₂.isSymmetricMonoidal_sections Y.proj).isCoCartesianFibration.1
  let E := fun Y : Prestack k => InfinityCat.underlyingMap (D Y) (hD Y).1
  have hsq : E Y ≫ InfinityCat.underlyingMap (qcPullback f) (qcPullback_proj f) =
      (FamilySheaves.pullbackFunctor hq₂ (Hom.points f) (Hom.points_proj f)).hom ≫ E X := by
    refine (cancel_mono (underlying (qcProj X)).ι).1 ?_
    change (InfinityCat.underlyingMap (D Y) (hD Y).1 ≫ _) ≫ _ =
      (InfinityCat.underlyingMap (FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f))
        (FamilySheaves.pullback_proj _ _) ≫ InfinityCat.underlyingMap (D X) (hD X).1) ≫ _
    rw [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc, Category.assoc, underlyingMap_ι,
      underlyingMap_ι_assoc, hnat f]
  obtain ⟨G, adjG, hc, hcons⟩ := exists_rightAdjoint_across_equivalences
    (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) adj
    (DA := ObjectProperty.homMk (E Y)) (DB := ObjectProperty.homMk (E X))
    (hD Y).isEquivalence_underlyingMap (hD X).isEquivalence_underlyingMap hsq
  exact ⟨G, adjG, hc (qc_stable_cocomplete hq Y).2.1, hcons⟩

include hD hnat in
/-- **Pushforward along a map affine on points** preserves small colimits and is conservative. -/
theorem exists_qcPushforward_affine (hp : FamilySheaves.IsModuleFamily q₂) {X Y : Prestack k}
    (f : X ⟶ Y) (hf : SSet.leftFibrations (Hom.points f))
    (haff : DerivedGeometry.IsAffineMorphism (Hom.points f)) :
    ∃ (G : underlyingQCat (qcMonoidal hq X) ⟶ underlyingQCat (qcMonoidal hq Y))
      (_ : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq f)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom := by
  have key : ∀ (v : X.points ⟶ animatedAlgebras k) (hv : Hom.points f ≫ Y.proj = v),
      ∃ (G' : underlyingQCat (FamilySheaves.sheaves hp.family v) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family Y.proj))
        (_ : InfinityCat.Adjunction
          (FamilySheaves.pullbackFunctor hp.family (Hom.points f) hv) G'),
        SSet.PreservesSmallColimits.{u} G'.hom ∧ IsConservative G'.hom := by
    rintro v rfl
    obtain ⟨G', adj', -, -, hcol, -⟩ := hp.exists_affinePushforward Y.property hf haff
    exact ⟨G', adj', hcol, hp.isConservative_affinePushforward Y.property hf haff adj'⟩
  obtain ⟨G', adj', hcol, hcons⟩ := key X.proj (Hom.points_proj f)
  obtain ⟨G, adj, h₁, h₂⟩ := exists_qcPushforward_of_descended hq hp.family D hD hnat f adj'
  exact ⟨G, adj, h₁ hcol, h₂ hcons⟩

include hD hnat in
/-- Pushforward from the fibre product over a slice to the path replacement, over a prestack with
affine diagonal, preserves small colimits and is conservative. -/
theorem exists_qcPushforward_slice (hp : FamilySheaves.IsModuleFamily q₂) {X Y Z : Prestack k}
    (f : X ⟶ Y) (hdiag : HasAffineDiagonal Y.proj) (π : Z ⟶ Y)
    (hπ : SSet.leftFibrations (Hom.points π))
    (z : (simplicialPointsOf Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z.1.1 ≫ π) f)) ⟶
        underlyingQCat (qcMonoidal hq (pathReplacement f)))
      (_ : InfinityCat.Adjunction
        (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
          (fibreProduct.toPathReplacement (pointSlice.toBase Z z.1.1 ≫ π) f))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧ IsConservative G.hom :=
  have h := isAffineMorphism_points_slice_and_baseChange f hdiag π z.1.1 hπ
  exists_qcPushforward_affine hq D hD hnat hp _ h.2.2.1 h.2.2.2

end DerivedGeometry.Prestack
