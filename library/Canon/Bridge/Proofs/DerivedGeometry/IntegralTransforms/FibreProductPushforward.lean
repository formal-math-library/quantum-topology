import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.DescendedSheaves
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.FibreProductPushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# Pushforward from a fibre product to the source of a left fibration, over any commutative ring

Let quasi-coherent sheaves be, compatibly with pullback, those of a family of modules over
animated algebras, and let `π : Z ⟶ Y` and `f : X ⟶ Y`.  If over every slice `U` of `Z` under a
point pushforward from the fibre product to `U` is pointwise and preserves small colimits, then
pullback to the fibre product has a right adjoint that preserves small colimits, commutes with
restriction to the slices, and so stays zero on them (Ben-Zvi, Francis and Nadler, proof of
Proposition 3.24).

## Main results

* `DerivedGeometry.Prestack.exists_qcPushforward_fst_of_slices`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

/-- Right adjoints of functors that agree under equivalences agree under them. -/
theorem areNaturallyEquivalent_rightAdjoints_of_square {A B A' B' : SSet.QCat.{u}} {F : A ⟶ B}
    {G : B ⟶ A} (adj : InfinityCat.Adjunction F G) {F' : A' ⟶ B'} {G' : B' ⟶ A'}
    (adj' : InfinityCat.Adjunction F' G') {DA : A' ⟶ A} {DB : B' ⟶ B} (hA : IsEquivalence DA.hom)
    (hB : IsEquivalence DB.hom) (e : DA.hom ≫ F.hom = F'.hom ≫ DB.hom) :
    AreNaturallyEquivalent (G'.hom ≫ DA.hom) (DB.hom ≫ G.hom) := by
  have : Quasicategory A.obj := A.property
  have : Quasicategory A'.obj := A'.property
  have : Quasicategory B.obj := B.property
  obtain ⟨G'', ⟨adj''⟩, h⟩ := exists_rightAdjoint_square F' adj hA hB
    (e ▸ areNaturallyEquivalent_refl _)
  exact ((adj''.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)).comp_right
    DA.hom).symm.trans h

/-- Exchange of right adjoints passes along equivalences of the four corners. -/
theorem areNaturallyEquivalent_exchange_of_equivalences {A B C D A' B' C' D' : SSet.QCat.{u}}
    {F : A ⟶ B} {G : B ⟶ A} (adj : InfinityCat.Adjunction F G) {H : C ⟶ D} {K : D ⟶ C}
    (adjH : InfinityCat.Adjunction H K) {F' : A' ⟶ B'} {G' : B' ⟶ A'}
    (adj' : InfinityCat.Adjunction F' G') {H' : C' ⟶ D'} {K' : D' ⟶ C'}
    (adjH' : InfinityCat.Adjunction H' K') {eA : A' ⟶ A} {eB : B' ⟶ B} {eC : C' ⟶ C}
    {eD : D' ⟶ D} (hA : IsEquivalence eA.hom) (hB : IsEquivalence eB.hom)
    (hC : IsEquivalence eC.hom) (hD : IsEquivalence eD.hom)
    (hF : eA.hom ≫ F.hom = F'.hom ≫ eB.hom) (hH : eC.hom ≫ H.hom = H'.hom ≫ eD.hom)
    {t : A ⟶ C} {t' : A' ⟶ C'} (ht : eA.hom ≫ t.hom = t'.hom ≫ eC.hom)
    {j : B ⟶ D} {j' : B' ⟶ D'} (hj : eB.hom ≫ j.hom = j'.hom ≫ eD.hom)
    (h : AreNaturallyEquivalent (G'.hom ≫ t'.hom) (j'.hom ≫ K'.hom)) :
    AreNaturallyEquivalent (G.hom ≫ t.hom) (j.hom ≫ K.hom) := by
  have : Quasicategory C.obj := C.property
  have m := areNaturallyEquivalent_rightAdjoints_of_square adj adj' hA hB hF
  have m' := areNaturallyEquivalent_rightAdjoints_of_square adjH adjH' hC hD hH
  refine hB.cancel_left ?_
  have h₁ := (m.comp_right t.hom).symm
  have h₂ := h.comp_right eC.hom
  have h₃ := m'.comp_left j'.hom
  simp only [Category.assoc, ht] at h₁ h₂
  rw [← Category.assoc j'.hom, ← Category.assoc, ← hj, Category.assoc] at h₃
  exact h₁.trans (h₂.trans h₃)

end InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Quasicategory (animatedAlgebras k)]
  (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
  {M : SSet.{u + 1}} {q₂ : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}}
  (D : ∀ Y : Prestack k,
    (coCartesianSections q₂ (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
  (hD : ∀ Y : Prestack k,
    IsEquivalenceOver (coCartesianSectionsProj q₂ (Y.proj ▷ NFin.{u + 1})) (qcProj Y) (D Y))
  (hnat : ∀ {X Y : Prestack k} (f : X ⟶ Y),
    D Y ≫ qcPullback f = FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f) ≫ D X)
  (hp : FamilySheaves.IsModuleFamily q₂)

include hnat in
/-- The equivalences commute with pullback of underlying sheaves. -/
theorem underlyingMap_descended_comp_qcPullback {X Y : Prestack k} (f : X ⟶ Y) :
    InfinityCat.underlyingMap (D Y) (hD Y).1 ≫
        InfinityCat.underlyingMap (qcPullback f) (qcPullback_proj f) =
      (FamilySheaves.pullbackFunctor hp.family (Hom.points f) (Hom.points_proj f)).hom ≫
        InfinityCat.underlyingMap (D X) (hD X).1 := by
  refine (cancel_mono (underlying (qcProj X)).ι).1 ?_
  change (InfinityCat.underlyingMap (D Y) (hD Y).1 ≫ _) ≫ _ =
    (InfinityCat.underlyingMap (FamilySheaves.pullback q₂ (Hom.points f) (Hom.points_proj f))
      (FamilySheaves.pullback_proj _ _) ≫ InfinityCat.underlyingMap (D X) (hD X).1) ≫ _
  rw [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc, Category.assoc, underlyingMap_ι,
    underlyingMap_ι_assoc, hnat f]

variable {X Y Z : Prestack k} (f : X ⟶ Y) (π : Z ⟶ Y)
  (hloc : ∀ z : Z.points _⦋0⦌,
    FamilySheaves.HasPointwisePushforward q₂ (pointSlice Z z).proj
        (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) ∧
      ∃ (G' : underlyingQCat (FamilySheaves.sheaves hp.family
            (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f) ≫
              (pointSlice Z z).proj)) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj))
        (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) rfl) G'),
        SSet.PreservesSmallColimits.{u} G'.hom)

include hloc in
/-- The pushforward of descended sheaves, from the slices. -/
theorem exists_familyPushforward_fst_of_slices :
    ∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family (fibreProduct π f).proj) ⟶
        underlyingQCat (FamilySheaves.sheaves hp.family Z.proj))
      (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
        (Hom.points (fibreProduct.fst π f)) (Hom.points_proj _)) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        ∀ (z : Z.points _⦋0⦌) {G' : underlyingQCat (FamilySheaves.sheaves hp.family
              (fibreProduct (pointSlice.toBase Z z ≫ π) f).proj) ⟶
            underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj)}
          (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
            (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f))
            (Hom.points_proj _)) G'),
          AreNaturallyEquivalent (G.hom ≫ (FamilySheaves.pullbackFunctor hp.family
              (Hom.points (pointSlice.toBase Z z)) (Hom.points_proj _)).hom)
            ((FamilySheaves.pullbackFunctor hp.family
              (Hom.points (fibreProduct.mapLeft (g := f) (pointSlice.toBase Z z)
                (rfl : pointSlice.toBase Z z ≫ π = pointSlice.toBase Z z ≫ π)))
              (Hom.points_proj _)).hom ≫ G'.hom) := by
  have := pointSlice.quasicategory_base Z
  let t := fun z => pointSlice.toBase Z z
  let j := fun z => fibreProduct.mapLeft (g := f) (t z) (rfl : t z ≫ π = t z ≫ π)
  -- the squares over the slices
  have hsq : ∀ z, IsPullback (Hom.points (j z)) (Hom.points (fibreProduct.fst (t z ≫ π) f))
      (Hom.points (fibreProduct.fst π f)) (Hom.points (t z)) := fun z => by
    refine IsPullback.of_right ?_ ?_ (isPullback_points_toPathReplacement π f)
    · change IsPullback (Hom.points (j z ≫ fibreProduct.toPathReplacement π f)) _ _
        (Hom.points (t z ≫ π))
      rw [fibreProduct.mapLeft_toPathReplacement]
      exact isPullback_points_toPathReplacement (t z ≫ π) f
    · exact congrArg Hom.points (fibreProduct.mapLeft_fst (g := f) (t z) rfl)
  obtain ⟨G, adj, hext, hG⟩ :=
    hp.exists_cocontinuous_pushforward_of_slices (v := Z.proj)
      (z := Hom.points (fibreProduct.fst π f)) fun z =>
      ⟨_, _, Hom.points (t z), Hom.points (j z), Hom.points (fibreProduct.fst (t z ≫ π) f), hsq z,
        pointSlice.identityPoint Z z, pointSlice.leftFibrations_points Z z,
        pointSlice.toBase_identityPoint Z z, HomInitial.isStronglyInitial_identity z, hloc z⟩
  have key : ∀ (w : (fibreProduct π f).points ⟶ animatedAlgebras k)
      (hw : Hom.points (fibreProduct.fst π f) ≫ Z.proj = w),
      ∃ (G : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family Z.proj))
        (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst π f)) hw) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧
          ∀ (z : Z.points _⦋0⦌) (w' : (fibreProduct (t z ≫ π) f).points ⟶ animatedAlgebras k)
            (hw' : Hom.points (fibreProduct.fst (t z ≫ π) f) ≫ (pointSlice Z z).proj = w')
            (ha : Hom.points (j z) ≫ w = w') {G' : underlyingQCat (FamilySheaves.sheaves hp.family
                w') ⟶ underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj)}
            (_ : InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
              (Hom.points (fibreProduct.fst (t z ≫ π) f)) hw') G'),
            AreNaturallyEquivalent (G.hom ≫ (FamilySheaves.pullbackFunctor hp.family
                (Hom.points (t z)) (Hom.points_proj (t z))).hom)
              ((FamilySheaves.pullbackFunctor hp.family (Hom.points (j z)) ha).hom ≫ G'.hom) := by
    rintro _ rfl
    refine ⟨G, adj, hG, fun z => ?_⟩
    rintro _ rfl ha G' adj'
    have := pointSlice.quasicategory_base (pointSlice Z z)
    exact FamilySheaves.areNaturallyEquivalent_pushforward_restrict hp.family hext adj
      (pointSlice.leftFibrations_points Z z) (hsq z) adj'
  obtain ⟨G₁, adj₁, hG₁, h₁⟩ := key _ (Hom.points_proj _)
  exact ⟨G₁, adj₁, hG₁, fun z _ adj' => h₁ z _ (Hom.points_proj _) (Hom.points_proj _) adj'⟩

include hq hD hnat hloc in
/-- **Pushforward from a fibre product, over any commutative ring**: pullback has a right adjoint
that preserves small colimits and commutes with restriction to the slices. -/
theorem exists_qcPushforward_fst_of_slices :
    ∃ (G : underlyingQCat (qcMonoidal hq (fibreProduct π f)) ⟶ underlyingQCat (qcMonoidal hq Z))
      (_ : InfinityCat.Adjunction (underlyingFunctor
        (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.fst π f))) G),
      SSet.PreservesSmallColimits.{u} G.hom ∧
        ∀ (z : Z.points _⦋0⦌)
          {G' : underlyingQCat (qcMonoidal hq (fibreProduct (pointSlice.toBase Z z ≫ π) f)) ⟶
            underlyingQCat (qcMonoidal hq (pointSlice Z z))}
          (_ : InfinityCat.Adjunction (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq
            (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f))) G'),
          ∀ s, IsZeroVertex (underlyingSSet (qcMonoidal hq Z)) (G.hom.app _ s) →
            IsZeroVertex (underlyingSSet (qcMonoidal hq (pointSlice Z z))) (G'.hom.app _
              ((InfinityCat.underlyingMap (qcPullback (fibreProduct.mapLeft (g := f)
                (pointSlice.toBase Z z)
                (rfl : pointSlice.toBase Z z ≫ π = pointSlice.toBase Z z ≫ π)))
                  (qcPullback_proj _)).app _ s)) := by
  have := fun W : Prestack k => (qc_stable_cocomplete hq W).1.quasicategory
  have := fun W : Prestack k => (isSymmetricMonoidal_qcProj hq W).isCoCartesianFibration.1
  have := fun W : Prestack k =>
    (hp.family.isSymmetricMonoidal_sections W.proj).isCoCartesianFibration.1
  have := fun W : Prestack k => (underlyingQCat (qcMonoidal hq W)).property
  have := fun W : Prestack k =>
    (underlyingQCat (FamilySheaves.sheaves hp.family W.proj)).property
  obtain ⟨G₁, adj₁, hG₁, h₁⟩ := exists_familyPushforward_fst_of_slices hp f π hloc
  obtain ⟨G, adj, hcol, -⟩ :=
    exists_qcPushforward_of_descended hq hp.family D hD hnat (fibreProduct.fst π f) adj₁
  refine ⟨G, adj, hcol hG₁, fun z G' adj' s hs => ?_⟩
  let W' := fibreProduct (pointSlice.toBase Z z ≫ π) f
  let j := fibreProduct.mapLeft (g := f) (pointSlice.toBase Z z)
    (rfl : pointSlice.toBase Z z ≫ π = pointSlice.toBase Z z ≫ π)
  let E := fun W : Prestack k => (ObjectProperty.homMk (InfinityCat.underlyingMap (D W) (hD W).1) :
    underlyingQCat (FamilySheaves.sheaves hp.family W.proj) ⟶ underlyingQCat (qcMonoidal hq W))
  have hE : ∀ W, InfinityCat.IsEquivalence (E W).hom := fun W =>
    (hD W).isEquivalence_underlyingMap
  have hsq : ∀ {A B : Prestack k} (q : A ⟶ B), (E B).hom ≫
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq q)).hom =
        (FamilySheaves.pullbackFunctor hp.family (Hom.points q) (Hom.points_proj q)).hom ≫
          (E A).hom :=
    fun q => underlyingMap_descended_comp_qcPullback D hD hnat hp q
  -- a right adjoint of pullback of descended sheaves over the slice
  have key : ∀ (w : W'.points ⟶ animatedAlgebras k)
      (hw : Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f) ≫
        (pointSlice Z z).proj = w),
      ∃ G'' : underlyingQCat (FamilySheaves.sheaves hp.family w) ⟶
          underlyingQCat (FamilySheaves.sheaves hp.family (pointSlice Z z).proj),
        Nonempty (InfinityCat.Adjunction (FamilySheaves.pullbackFunctor hp.family
          (Hom.points (fibreProduct.fst (pointSlice.toBase Z z ≫ π) f)) hw) G'') := by
    rintro _ rfl
    exact ⟨_, ⟨(hloc z).2.choose_spec.choose⟩⟩
  obtain ⟨G'', ⟨adj''⟩⟩ := key _ (Hom.points_proj _)
  obtain ⟨i⟩ := (areNaturallyEquivalent_exchange_of_equivalences adj adj' adj₁ adj'' (hE _) (hE _)
    (hE _) (hE _) (hsq _) (hsq _) (hsq (pointSlice.toBase Z z)) (hsq j)
    (h₁ z adj'')).nonempty_iso_hoFunctor
  exact isZeroVertex_of_iso (i.app (hoObj s))
    (isZeroVertex_app_of_preservesSmallColimits
      (preservesSmallColimits_qcPullback_of_commRing (pointSlice.toBase Z z))
      (qc_stable_cocomplete hq _).1.exists_zero hs)

end DerivedGeometry.Prestack
