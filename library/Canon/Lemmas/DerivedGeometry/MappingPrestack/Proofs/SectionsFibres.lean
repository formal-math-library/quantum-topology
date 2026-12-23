import Canon.Bridge.Proofs.DerivedGeometry.AffineSheaves.ProductPoints
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Bridge.Proofs.InfinityCat.Presheaves.FibrewiseOver
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationFibre
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.SectionsComparison
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalCommas

/-!
# The comparison of sections with maps to the affine line on fibres

The comparison from maps out of the ground ring into the values of a sheaf on the point to maps
from `Z` sends, on the fibre at a dg algebra `A`, a family on the arrows out of `A` to its
restriction to the dg points of `Z` under `A`, transported along the values of an edge of sheaves
and composed with an equivalence.  So it is an equivalence over dg algebras as soon as that
transport is a weak equivalence at every `A`, as it is when the edge is pointwise final.

## Main results

* `DerivedGeometry.Prestack.isEquivalenceOver_sectionsComparison_of_transport`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits SSet InfinityCat
open CartesianMonoidalCategory (fst snd)
open SSet.ArrowRetraction

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z W : Prestack k}

/-- At the arrows out of `A`, composition with the transported families is a weak equivalence
when transport over the dg points is. -/
theorem isWeakEquivalence_pairsComp_sections
    {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (w : Edge x y)
    (L : Limits.pullback (groundMapsTo (valuesOnPoint s)).hom
          ((Over.pullback (toAnimated k)).obj Z.obj).hom ⊗ Δ[1] ⟶
        InfinityCat.altSlice (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k))
    (hL₁ : (SSet.ι₁ ≫ L) ≫ InfinityCat.altSlice.forget _ =
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) ≫
        unitObjectsSection k)
    (hL₀ : SSet.ι₀ ≫ L = pullback.fst _ _ ≫ pullback.fst _ _)
    (hL : L ≫ InfinityCat.altSlice.forget _ =
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ▷ Δ[1]) ≫ edgeValues w)
    (A : (DGAlgebra k) _⦋0⦌)
    (hfin :
      let σ : Δ[0] ⟶ (dgPoints (point k) : SSet.{u + 1}) :=
        SSet.const ((pointOfAlgebra (k := k)).app _ A)
      let fg := InfinityCat.altSlice.forget
        (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)
      ∀ (Ψ : mapOver ((tripleEnd σ (𝟙 _) ≫ dgPoints.algebra (point k)) ≫ valuesOnPoint s) fg ⟶
          mapOver (tripleEnd σ (dgPointsMap (toPoint Z)) ≫ dgPoints.algebra Z ≫
            unitObjectsSection k) fg)
        (H : (arrowTriples σ (dgPointsMap (toPoint Z)) ⊗
            mapOver ((tripleEnd σ (𝟙 _) ≫ dgPoints.algebra (point k)) ≫ valuesOnPoint s) fg) ⊗
              Δ[1] ⟶
          InfinityCat.altSlice (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)),
        SSet.ι₀ ≫ H = LocalComma.toSlice σ (dgPointsMap (toPoint Z)) ▷ _ ≫ mapOver.ev _ _ →
        H ≫ fg = fst (arrowTriples σ (dgPointsMap (toPoint Z))) _ ▷ Δ[1] ≫
          tripleEnd σ (dgPointsMap (toPoint Z)) ▷ Δ[1] ≫ edgeValues w →
        SSet.ι₁ ≫ H = _ ◁ Ψ ≫ mapOver.ev _ _ →
        HigherCat.IsWeakEquivalence Ψ) :
    HigherCat.IsWeakEquivalence (mappingFibration.pairsComp
      (outArrows (SSet.const A : Δ[0] ⟶ DGAlgebra k))
      (T := groundMapsTo (valuesOnPoint s)) (N := ((Over.pullback (toAnimated k)).obj Z.obj))
      (W := groundMapsTo (unitObjectsSection k))
      (Over.homMk (pullback.lift (SSet.ι₁ ≫ L)
          ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) hL₁)
        ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (pullback.snd _ ((Over.pullback (toAnimated k)).obj Z.obj).hom ≫ ·)
            (isPullback_dgPoints Z).isoPullback_inv_snd))))) := by
  let T := groundMapsTo (valuesOnPoint s)
  let U := groundMapsTo (unitObjectsSection k)
  let N := ((Over.pullback (toAnimated k)).obj Z.obj)
  let fg := InfinityCat.altSlice.forget (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)
  let O := outArrows (SSet.const A : Δ[0] ⟶ DGAlgebra k)
  -- the arrows out of `A`, read at the dg points
  let σ : Δ[0] ⟶ (dgPoints (point k) : SSet.{u + 1}) :=
    SSet.const ((pointOfAlgebra (k := k)).app _ A)
  let z := dgPointsMap (toPoint Z)
  let alg : (dgPoints (point k) : SSet.{u + 1}) ⟶ DGAlgebra k := dgPoints.algebra (point k)
  have : IsIso alg := isIso_algebra_point
  let i₁ : arrowPairs σ ⟶ arrowPairs (SSet.const A : Δ[0] ⟶ DGAlgebra k) :=
    pullback.map σ (source _) (SSet.const A) (source _) (𝟙 _) ((ihom Δ[1]).map alg) alg
      (by rw [Category.id_comp]; exact SSet.const_comp _ _)
      (mappingFibration.map_arrowSource alg).symm
  have hi₁ : i₁ ≫ O.hom = (pullback.snd σ (source _) ≫ target _) ≫ alg := by
    simp only [i₁, O, Over.mk_hom, pullback.map, pullback.lift_snd_assoc, Category.assoc]
    exact congrArg (pullback.snd _ _ ≫ ·) (mappingFibration.map_arrowTarget alg)
  let i₂ : (dgPoints Z : SSet.{u + 1}) ⟶ N.left := (isPullback_dgPoints Z).isoPullback.hom
  have hi₂ : i₂ ≫ N.hom = dgPoints.algebra Z := (isPullback_dgPoints Z).isoPullback_hom_snd
  let γ : arrowTriples σ (𝟙 _) ⟶ O.left := pullback.fst _ _ ≫ i₁
  have hγ : γ ≫ O.hom = tripleEnd σ (𝟙 _) ≫ alg := by
    rw [Category.assoc, hi₁, ← Category.assoc]
    exact congrArg (· ≫ alg) (pullback.condition.trans (Category.comp_id _))
  let β : arrowTriples σ z ⟶ Limits.pullback O.hom N.hom :=
    pullback.map (pullback.snd σ (source _) ≫ target _) z O.hom N.hom i₁ i₂ alg hi₁.symm
      (by rw [hi₂]; exact (dgPointsMap_algebra (toPoint Z)))
  have hβ₁ : β ≫ pullback.fst O.hom N.hom = LocalComma.toSlice σ z ≫ γ := by
    refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ i₁) (pullback.hom_ext ?_ ?_)
    · exact ((Category.assoc _ _ _).trans (triplesLift_point _ _ _ _ _ _ _)).symm
    · exact ((Category.assoc _ _ _).trans (triplesLift_arrow _ _ _ _ _ _ _)).symm
  have hβ₂ : β ≫ pullback.snd O.hom N.hom = tripleEnd σ z ≫ i₂ := pullback.lift_snd _ _ _
  have hβ : β ≫ pullback.snd O.hom N.hom ≫ N.hom = tripleEnd σ z ≫ dgPoints.algebra Z := by
    rw [reassoc_of% hβ₂, hi₂]
  have : IsIso i₁ := inferInstance
  have : IsIso γ := inferInstance
  have : IsIso β := inferInstance
  have hρ : β ≫ pullback.snd O.hom N.hom ≫ (isPullback_dgPoints Z).isoPullback.inv =
      tripleEnd σ z := by
    rw [reassoc_of% hβ₂, Iso.hom_inv_id, Category.comp_id]
  have ha : γ ≫ O.hom ≫ valuesOnPoint s = (tripleEnd σ (𝟙 _) ≫ alg) ≫ valuesOnPoint s := by
    rw [← Category.assoc, hγ]
  have hb : β ≫ (pullback.snd O.hom N.hom ≫ N.hom) ≫ unitObjectsSection k =
      tripleEnd σ z ≫ dgPoints.algebra Z ≫ unitObjectsSection k := by
    rw [← Category.assoc, hβ, Category.assoc]
  have key := fun φ hφ => mappingFibration.isWeakEquivalence_pairsComp_of_transport (fg := fg)
    (a := valuesOnPoint s) (b := unitObjectsSection k) (N := N) (D := O)
    (ρ := (isPullback_dgPoints Z).isoPullback.inv) (ω := edgeValues w) (L := L) (φ := φ) (hφ := hφ)
    (hL₀ := hL₀) (hL := hL) (g := γ) (β := β) (r := LocalComma.toSlice σ z) (hβ := hβ₁)
    (p := tripleEnd σ z) (hp := hρ) (ha := ha) (hb := hb) (hfin := hfin)
  exact key _ (pullback.lift_fst _ _ _)

/-- **A comparison is an equivalence when transport along the values of its edge is one.** -/
theorem isEquivalenceOver_sectionsComparison_of_transport
    {s : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌} {x y : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (w : Edge x y)
    (L : Limits.pullback (groundMapsTo (valuesOnPoint s)).hom
          ((Over.pullback (toAnimated k)).obj Z.obj).hom ⊗ Δ[1] ⟶
        InfinityCat.altSlice (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k))
    (hL₁ : (SSet.ι₁ ≫ L) ≫ InfinityCat.altSlice.forget _ =
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) ≫
        unitObjectsSection k)
    (hL₀ : SSet.ι₀ ≫ L = pullback.fst _ _ ≫ pullback.fst _ _)
    (hL : L ≫ InfinityCat.altSlice.forget _ =
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ▷ Δ[1]) ≫ edgeValues w)
    (u : (groundMapsTo (unitObjectsSection k)).left ⟶
      ((Over.pullback (toAnimated k)).obj W.obj).left)
    (hu : InfinityCat.IsEquivalenceOver (groundMapsTo (unitObjectsSection k)).hom
      ((Over.pullback (toAnimated k)).obj W.obj).hom u)
    (e : groundMapsTo (valuesOnPoint s) ⟶
      mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
        ((Over.pullback (toAnimated k)).obj W.obj))
    (he : (mappingFibration.uncurry e).left = pullback.lift (SSet.ι₁ ≫ L)
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) hL₁ ≫ u)
    (hfin : ∀ (A : (DGAlgebra k) _⦋0⦌),
      let σ : Δ[0] ⟶ (dgPoints (point k) : SSet.{u + 1}) :=
        SSet.const ((pointOfAlgebra (k := k)).app _ A)
      let fg := InfinityCat.altSlice.forget
        (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)
      ∀ (Ψ : mapOver ((tripleEnd σ (𝟙 _) ≫ dgPoints.algebra (point k)) ≫ valuesOnPoint s) fg ⟶
          mapOver (tripleEnd σ (dgPointsMap (toPoint Z)) ≫ dgPoints.algebra Z ≫
            unitObjectsSection k) fg)
        (H : (arrowTriples σ (dgPointsMap (toPoint Z)) ⊗
            mapOver ((tripleEnd σ (𝟙 _) ≫ dgPoints.algebra (point k)) ≫ valuesOnPoint s) fg) ⊗
              Δ[1] ⟶
          InfinityCat.altSlice (SSet.const (groundSingle k) : Δ[0] ⟶ singleModules k)),
        SSet.ι₀ ≫ H = LocalComma.toSlice σ (dgPointsMap (toPoint Z)) ▷ _ ≫ mapOver.ev _ _ →
        H ≫ fg = fst (arrowTriples σ (dgPointsMap (toPoint Z))) _ ▷ Δ[1] ≫
          tripleEnd σ (dgPointsMap (toPoint Z)) ▷ Δ[1] ≫ edgeValues w →
        SSet.ι₁ ≫ H = _ ◁ Ψ ≫ mapOver.ev _ _ →
        HigherCat.IsWeakEquivalence Ψ) :
    InfinityCat.IsEquivalenceOver (groundMapsTo (valuesOnPoint s)).hom
      (mappingFibration ((Over.pullback (toAnimated k)).obj Z.obj)
        ((Over.pullback (toAnimated k)).obj W.obj)).hom e.left := by
  have := quasicategory_dgAlgebra k
  let T := groundMapsTo (valuesOnPoint s)
  let U := groundMapsTo (unitObjectsSection k)
  let N := (Over.pullback (toAnimated k)).obj Z.obj
  let W' := (Over.pullback (toAnimated k)).obj W.obj
  have hT : SSet.leftFibrations T.hom := leftFibrations_mapsFromGround (valuesOnPoint s)
  have hU : SSet.leftFibrations U.hom := leftFibrations_mapsFromGround (unitObjectsSection k)
  have hW : SSet.leftFibrations W'.hom :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) W.2
  refine hT.isEquivalenceOver_of_fibrewise (mappingFibration.leftFibrations_hom hW) e.left
    (Over.w e) fun A => ?_
  refine mappingFibration.isWeakEquivalence_fibre_of_pairsComp hT hW e A ?_
  let O := outArrows (SSet.const A : Δ[0] ⟶ DGAlgebra k)
  -- the evaluation factors through the maps from the ground ring to the units
  let φ₀ : Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ U :=
    Over.homMk (pullback.lift (SSet.ι₁ ≫ L)
      ((pullback.snd _ _ ≫ (isPullback_dgPoints Z).isoPullback.inv) ≫ dgPoints.algebra Z) hL₁)
      ((pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        (congrArg (pullback.snd T.hom N.hom ≫ ·) (isPullback_dgPoints Z).isoPullback_inv_snd)))
  have hcomp : mappingFibration.pairsComp O (mappingFibration.uncurry e) =
      mappingFibration.pairsComp O φ₀ ≫ mapOver.postcomp _ u hu.1 := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, mapOver.whiskerLeft_postcomp_ev,
      mappingFibration.pairsComp, mapOver.whiskerLeft_curry_ev,
      mappingFibration.pairsComp, reassoc_of% (mapOver.whiskerLeft_curry_ev (p := _) (q := _) _ _)]
    exact (congrArg (_ ≫ ·) he).trans (Category.assoc _ _ _).symm
  rw [hcomp]
  refine (isWeakEquivalence_pairsComp_sections w L hL₁ hL₀ hL A (hfin A)).comp
    (mapOver.isWeakEquivalence_postcomp_of_fibrewise _ hU hW u hu.1 fun b => ?_)
  exact hu.isWeakEquivalence_onFibre _

end DerivedGeometry.Prestack
