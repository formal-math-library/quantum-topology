import Canon.Lemmas.DerivedGeometry.MappingPrestack.UncurryEquivalence
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.ReflectiveRestriction

/-!
# Restriction of mapping objects along a map of bases, on maps out of triples

A map to the pullback along `s : S' ⟶ S` of a mapping object, composed with the restriction to
`S'`, has as adjunct the adjunct over `S` restricted along the map of triples.  So on spaces of
maps restriction to `S'` is restriction along the map of triples.

## Main results

* `InfinityCat.mappingFibration.adjunctMap_comap`
* `InfinityCat.mappingFibration.postcomp_comap_curriedMap`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} (s : S' ⟶ S) {N W : Over S} {N₁ T : Over S'}
  (g : (Over.map s).obj N₁ ⟶ N)

/-- A map to the pullback of a mapping object, as a map over the old base. -/
abbrev overOld (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    (Over.map s).obj T ⟶ mappingFibration N W :=
  Over.homMk (f.left ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans
    ((congrArg (f.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ s) (Over.w f)))))

/-- The map of triples along the map of bases, between the triples. -/
def alongTriples {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    arrowTriples σ N₁.hom ⟶ arrowTriples τ N.hom :=
  triplesAlong s g σ τ h

/-- The map of triples lies over the map of bases. -/
theorem alongTriples_hom {K : SSet.{u}} (σ : K ⟶ S') :
    alongTriples s g σ (σ ≫ s) rfl ≫ arrowTriples.hom (σ ≫ s) N.hom =
      arrowTriples.hom σ N₁.hom ≫ s :=
  triplesAlong_hom s g σ (σ ≫ s) rfl

/-- The adjunct over the old base, restricted along the triples. -/
def oldAdjunct (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    arrowTriples T.hom N₁.hom ⟶ W.left :=
  alongTriples s g T.hom ((Over.map s).obj T).hom rfl ≫ adjunctMap (overOld s f)

/-- The adjunct over the old base lies over it. -/
theorem oldAdjunct_hom (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    oldAdjunct s g f ≫ W.hom = arrowTriples.hom T.hom N₁.hom ≫ s := by
  rw [oldAdjunct, Category.assoc, adjunctMap_hom]
  exact triplesAlong_hom s g T.hom ((Over.map s).obj T).hom rfl

/-- The map out of the triples over the new base. -/
def comapAdjunct (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    (arrowsOut N₁).obj T ⟶ (Over.pullback s).obj W :=
  Over.homMk (U := (arrowsOut N₁).obj T) (V := (Over.pullback s).obj W)
    (pullback.lift (f := W.hom) (g := s) (oldAdjunct s g f) (arrowTriples.hom T.hom N₁.hom)
      (oldAdjunct_hom s g f))
    (pullback.lift_snd (f := W.hom) (g := s) _ _ _)

/-- **The adjunct of a restricted map is the adjunct restricted along the triples.** -/
theorem adjunctMap_comap (f : T ⟶ (Over.pullback s).obj (mappingFibration N W)) :
    adjunctMap (f ≫ comap s g W) = (comapAdjunct s g f).left := by
  suffices h : f ≫ comap s g W = ofAdjunct (comapAdjunct s g f) by
    rw [h]
    exact congrArg CommaMorphism.left (adjunct_ofAdjunct _)
  refine Over.OverMorphism.ext (NatTrans.ext (funext fun n ↦
    ConcreteCategory.hom_ext _ _ fun t ↦ ?_))
  let σ : SSet.stdSimplex.obj n.unop ⟶ S' := SSet.yonedaEquiv.symm t ≫ T.hom
  have hσ : SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n
      (f.left.app n t)) = σ := by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w f) n) t
  have hx : (pullback.fst (mappingFibration N W).hom s).app n (f.left.app n t) =
      (ofAdjunct (adjunct (overOld s f))).left.app n t :=
    (congrArg (fun k : (Over.map s).obj T ⟶ mappingFibration N W ↦ k.left.app n t)
      (ofAdjunct_adjunct (overOld s f))).symm
  let x : MappingSimplex N W n := (ofAdjunct (adjunct (overOld s f))).left.app n t
  have hxb : σ ≫ s = x.base := Category.assoc _ _ _
  refine (comapSimplex_congr s g hσ hx (h' := hxb)).trans ?_
  refine congrArg (MappingSimplex.mk σ) (Over.OverMorphism.ext ?_)
  change pullback.lift (triplesAlong s g σ x.base hxb ≫ x.map.left) (pullback.snd _ _ ≫ N₁.hom) _ =
    triplesMap N₁ (SSet.yonedaEquiv.symm t) T.hom ≫ pullback.lift _ _ _
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ adjunctMap (overOld s f))
      (triplesAlong_natural s g (SSet.yonedaEquiv.symm t) T.hom (T.hom ≫ s) rfl)).symm
    exact (Category.assoc _ _ _).symm
  · simp only [Category.assoc, pullback.lift_snd]
    exact (pullback.lift_snd_assoc _ _ _ _).symm

/-- The triples of a cylinder go to those of the cylinder over the old base. -/
theorem cylinderTriple_alongTriples (T : Over S') (A : SSet.{u}) :
    cylinderTriple T.hom N₁.hom A ≫
        alongTriples s g (fst T.left A ≫ T.hom) (fst T.left A ≫ T.hom ≫ s)
          (Category.assoc _ _ _) =
      (alongTriples s g T.hom (T.hom ≫ s) rfl ▷ A) ≫ cylinderTriple (T.hom ≫ s) N.hom A := by
  refine triples_ext ?_ ?_ ?_
  · rw [Category.assoc, Category.assoc, cylinderTriple_point]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [alongTriples, triplesAlong, triplePoint, cylinderTriple, triplesLift, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, lift_fst, whiskerRight_fst_assoc]
    · simp only [alongTriples, triplesAlong, triplePoint, cylinderTriple, triplesLift, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc, lift_snd, whiskerRight_snd]
  · rw [Category.assoc, Category.assoc, cylinderTriple_arrow]
    simp only [alongTriples, triplesAlong, tripleArrow, cylinderTriple, triplesLift, Category.assoc,
      pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc, whiskerRight_fst_assoc]
  · rw [Category.assoc, Category.assoc, cylinderTriple_end]
    simp only [alongTriples, triplesAlong, tripleEnd, cylinderTriple, triplesLift, Category.assoc,
      pullback.lift_snd, pullback.lift_snd_assoc, whiskerRight_fst_assoc]

/-- The adjunct over the old base of a map out of a cylinder. -/
theorem cylinderTriple_oldAdjunct (T : Over S') (A : SSet.{u})
    (f : cylinderOver T A ⟶ (Over.pullback s).obj (mappingFibration N W))
    (f' : cylinderOver ((Over.map s).obj T) A ⟶ mappingFibration N W)
    (hf : f'.left = f.left ≫ pullback.fst _ _) :
    cylinderTriple T.hom N₁.hom A ≫ oldAdjunct (T := cylinderOver T A) s g f =
      (alongTriples s g T.hom (T.hom ≫ s) rfl ▷ A) ≫ cylinderTriple (T.hom ≫ s) N.hom A ≫
        adjunctMap (T := cylinderOver ((Over.map s).obj T) A) f' := by
  have key : ∀ (τ : T.left ⊗ A ⟶ S) (h : (fst T.left A ≫ T.hom) ≫ s = τ)
      (k : Over.mk τ ⟶ mappingFibration N W), k.left = f.left ≫ pullback.fst _ _ →
      oldAdjunct (T := cylinderOver T A) s g f =
        alongTriples s g (fst T.left A ≫ T.hom) τ h ≫
          adjunctMap (T := Over.mk τ) k := by
    intro τ h k hk
    subst h
    obtain rfl : k = overOld s f := Over.OverMorphism.ext hk
    rfl
  refine (congrArg (cylinderTriple T.hom N₁.hom A ≫ ·)
    (key (fst T.left A ≫ T.hom ≫ s) (Category.assoc _ _ _) f' hf)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ adjunctMap (T := cylinderOver ((Over.map s).obj T) A) f') (cylinderTriple_alongTriples s g T A)).trans ?_
  exact Category.assoc _ _ _

/-- The square of a pulled back mapping object. -/
theorem isPullback_left (s : S' ⟶ S) (X : Over S) :
    IsPullback (pullback.fst X.hom s) ((Over.pullback s).obj X).hom X.hom s :=
  IsPullback.of_hasPullback _ _

/-- **On spaces of maps, restriction to the new base is restriction along the triples.** -/
theorem postcomp_comap_curriedMap (T : Over S') :
    mapOver.postcomp T.hom (comap s g W).left (Over.w (comap s g W)) ≫
        curriedMap T N₁ ((Over.pullback s).obj W) ≫
        (mapOverIsoOfIsPullback (isPullback_left s W) (arrowTriples.hom T.hom N₁.hom)).hom =
      (mapOverIsoOfIsPullback (isPullback_left s (mappingFibration N W)) T.hom).hom ≫
        curriedMap ((Over.map s).obj T) N W ≫
        mapOver.precomp (alongTriples s g T.hom (T.hom ≫ s) rfl)
          (alongTriples_hom s g T.hom) W.hom := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ Subtype.ext ?_
  let A := SSet.stdSimplex.obj n.unop
  have hev : ∀ {B E P : SSet.{u}} {p : P ⟶ B} {q : E ⟶ B} {E' : SSet.{u}} (t : E ⟶ E')
      (k : (mapOver p q).obj n),
      (P ◁ SSet.yonedaEquiv.symm k) ≫ mapOver.ev p q ≫ t = k.1 ≫ t := fun t k ↦
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ t) (mapOver.whiskerLeft_yonedaEquiv_symm_ev _ _ k))
  let f : cylinderOver T A ⟶ (Over.pullback s).obj (mappingFibration N W) := Over.homMk h.1 h.2
  let f' : cylinderOver ((Over.map s).obj T) A ⟶ mappingFibration N W :=
    cylinderHom
      ((mapOverIsoOfIsPullback (isPullback_left s (mappingFibration N W)) T.hom).hom.app n h)
  have hf : f'.left = f.left ≫ pullback.fst _ _ := hev _ h
  refine (hev _ _).trans ?_
  change (cylinderTriple T.hom N₁.hom A ≫
      adjunctMap (T := cylinderOver T A) (f ≫ comap s g W)) ≫ pullback.fst _ _ =
    (alongTriples s g T.hom (T.hom ≫ s) rfl ▷ A) ≫
      cylinderTriple (T.hom ≫ s) N.hom A ≫ adjunctMap (T := cylinderOver ((Over.map s).obj T) A) f'
  rw [adjunctMap_comap]
  refine (Category.assoc _ _ _).trans ((congrArg (cylinderTriple T.hom N₁.hom A ≫ ·) ?_).trans
    (cylinderTriple_oldAdjunct s g T A f f' hf))
  exact pullback.lift_fst (f := W.hom) (g := s) (oldAdjunct s g f) _ _

end InfinityCat.mappingFibration

end
