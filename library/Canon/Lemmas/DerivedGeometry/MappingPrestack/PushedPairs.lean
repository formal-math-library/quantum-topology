import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangedDiagram
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CurryingNatural
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceElements
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalBaseChange
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Pushing a diagram forward to pairs

Let a diagram indexed by the nerve of a category map to a left fibration `N`, such that a mapping
object out of the arrows out of `a` is local along it, and let a functor push each index forward to
one with an arrow out of `a`, the triples so obtained being initial over the indices.  Then maps
out of the pairs of a point of `N` and an arrow out of `a` are maps out of the pushed indices.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_precomp_pushedPairs`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace SSet.ArrowRetraction

variable {B T T' Z : SSet.{u}}

/-- The triples of a diagram are those of its target pulled back. -/
theorem isPullback_arrowTriplesMap (k : T' ⟶ T) {q' : T' ⟶ B} {q : T ⟶ B} (hk : k ≫ q = q')
    (z : Z ⟶ B) :
    IsPullback (arrowTriplesMap k hk z) (triplePoint q' z) (triplePoint q z) k := by
  subst hk
  refine IsPullback.mk' (arrowTriplesMap_point k rfl z) (fun M a b h₁ h₂ ↦ triples_ext h₂ ?_ ?_)
    fun M a b h ↦ ?_
  · simpa only [Category.assoc, arrowTriplesMap_arrow] using h₁ =≫ tripleArrow q z
  · simpa only [Category.assoc, arrowTriplesMap_end] using h₁ =≫ tripleEnd q z
  · refine ⟨triplesLift _ z b (a ≫ tripleArrow q z) (a ≫ tripleEnd q z) ?_ ?_, ?_,
      triplesLift_point _ _ _ _ _ _ _⟩
    · exact (((Category.assoc b k q).symm.trans (congrArg (· ≫ q) h.symm)).trans
        (Category.assoc _ _ _)).trans
          ((congrArg (a ≫ ·) (triplePoint_comp q z)).trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, tripleArrow_comp, Category.assoc]
    · refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, arrowTriplesMap_point, ← Category.assoc, triplesLift_point, h]
      · rw [Category.assoc, arrowTriplesMap_arrow, triplesLift_arrow]
      · rw [Category.assoc, arrowTriplesMap_end, triplesLift_end]

end SSet.ArrowRetraction

namespace InfinityCat.mappingFibration

open LeftLocalization

variable {P J C : Type (u + 1)} [Category.{u} P] [Category.{u} J] [Category.{u} C] (p : P ⥤ C)
  {S : SSet.{u + 1}} (w : nerve C ⟶ S) {a : C}

/-- The pairs of the pushed indices are those of the pairs of indices and arrows. -/
theorem nerveMap_slicePairs (L : P ⥤ ArrowsUnder p a) :
    nerveMap L ≫ slicePairs p w a =
      pairOfNatTrans (L := L ⋙ arrowsUnderπ p a) p w
        (Functor.whiskerLeft L (arrowsUnderHom p a)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, slicePairs_fst, pairOfNatTrans_fst]
    rfl
  · refine ((Category.assoc _ _ _).trans ((congrArg (nerveMap L ≫ ·)
      (pullback.lift_snd _ _ _)).trans ?_)).trans (pairOfNatTrans_snd p w _).symm
    refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, sliceOfNatTrans, pullback.lift_snd, sliceOfNatTrans, pullback.lift_snd]
    refine toHomotopy_injective ?_
    rw [toHomotopy_comp, toHomotopy_toArrows, toHomotopy_toArrows, ← Category.assoc,
      whiskerRight_nerveMap_comp_nerveHomotopy]

variable {N W : Over S} (u' : nerve P ⟶ N.left) (hu' : u' ≫ N.hom = nerveMap p ≫ w)

/-- The pairs of points of `N` and arrows given by indices with an arrow out of `a`. -/
def pointPairs (a : C) : nerve (ArrowsUnder p a) ⟶
    pullback N.hom (sliceEnd (w.app _ (nerveEquiv.symm a))) :=
  slicePairs p w a ≫ pairsMap u' hu' _

/-- They lie over the ends. -/
theorem pointPairs_hom (a : C) :
    pointPairs p w u' hu' a ≫ pullback.snd N.hom _ ≫ sliceEnd (w.app _ (nerveEquiv.symm a)) =
      nerveMap (arrowsUnderπ p a ⋙ p) ≫ w := by
  exact ((Category.assoc _ _ _).trans (congrArg (slicePairs p w a ≫ ·) (pairsMap_hom u' hu' _))).trans
    ((pullback.lift_snd_assoc _ _ _ _).trans (sliceOfNatTrans_end _ _ _))

variable [SSet.Quasicategory S] (hN : SSet.leftFibrations N.hom) (hW : SSet.leftFibrations W.hom)

include hN hW in
/-- **Maps out of pairs are maps out of pushed indices.** -/
theorem isWeakEquivalence_precomp_pushedPairs (L : P ⥤ ArrowsUnder p a)
    (η : 𝟭 P ⟶ L ⋙ arrowsUnderπ p a)
    (hinit : ∀ x, IsInitialOver
      (triplePoint (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))))
      ((tripleOfNatTrans p w η (Functor.whiskerLeft L (arrowsUnderHom p a))).app _ x))
    (j : J ⥤ P)
    (hloc : SSet.IsLocalAlong
      (Over.homMk (nerveMap j ≫ u') (by rw [Category.assoc, hu'] :
          (nerveMap j ≫ u') ≫ N.hom = nerveMap j ≫ nerveMap p ≫ w) :
        Over.mk (nerveMap j ≫ nerveMap p ≫ w) ⟶ N)
      (mappingFibration (Over.mk (sliceEnd (w.app _ (nerveEquiv.symm a)))) W))
    (h : (nerveMap (j ⋙ L) ≫ pointPairs p w u' hu' a) ≫
        pullback.snd N.hom _ ≫ sliceEnd (w.app _ (nerveEquiv.symm a)) =
      nerveMap (j ⋙ L ⋙ arrowsUnderπ p a ⋙ p) ≫ w) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp (nerveMap (j ⋙ L) ≫ pointPairs p w u' hu' a) h W.hom) := by
  let z := sliceEnd (w.app _ (nerveEquiv.symm a))
  let ι : (Functor.const P).obj a ⟶ (L ⋙ arrowsUnderπ p a) ⋙ p :=
    Functor.whiskerLeft L (arrowsUnderHom p a)
  let τ := tripleOfNatTrans p w η ι
  let qJ := nerveMap j ≫ nerveMap p ≫ w
  let v := nerveMap (j ⋙ L ⋙ arrowsUnderπ p a ⋙ p) ≫ w
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_tripleOfNatTrans p w η ι
  -- the triples of the indices, as a section of those pulled back
  have sq := isPullback_arrowTriplesMap (nerveMap j) (rfl : nerveMap j ≫ nerveMap p ≫ w = qJ) z
  let τJ : nerve J ⟶ arrowTriples qJ z := sq.lift (nerveMap j ≫ τ) (𝟙 _)
    (by rw [Category.assoc, tripleOfNatTrans_point]; exact
      (Category.comp_id _).trans (Category.id_comp _).symm)
  have hτ₁ : τJ ≫ arrowTriplesMap (nerveMap j) rfl z = nerveMap j ≫ τ := sq.lift_fst _ _ _
  have hinitJ : ∀ x, IsInitialOver (triplePoint qJ z) (τJ.app _ x) := fun x ↦ by
    refine isInitialOver_of_isPullback sq ?_
    rw [← NatTrans.comp_app_apply, hτ₁, NatTrans.comp_app_apply]
    exact hinit _
  -- locality, read on the triples
  let e : Over.mk qJ ⟶ N := Over.homMk (nerveMap j ≫ u') (by rw [Category.assoc, hu']; rfl)
  have hmap : HigherCat.IsWeakEquivalence (mapOver.precomp (arrowTriplesMap e.left (Over.w e) z)
      (arrowTriplesMap_hom e.left (Over.w e) z) W.hom) := by
    have hM : SSet.leftFibrations (mappingFibration (Over.mk z) W).hom := leftFibrations_hom hW
    have := hM.kanComplex_mapOver (Over.mk qJ).hom
    have := hM.kanComplex_mapOver N.hom
    have key := (SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((SSet.isLocalAlong_iff_isEquivalence_precomp e _).1 hloc)
    refine (HigherCat.isWeakEquivalence_of_isIso (curriedMap N (Over.mk z) W)).of_comp_left ?_
    exact curriedMap_precomp e (Over.mk z) W ▸
      key.comp (HigherCat.isWeakEquivalence_of_isIso (curriedMap (Over.mk qJ) (Over.mk z) W))
  have hmH : (nerveMap j ▷ Δ[1] ≫ H ≫ arrowTriplesMap u' hu' z) ≫ arrowTriples.hom N.hom z =
      fst _ _ ≫ v := by
    rw [Category.assoc, Category.assoc, arrowTriplesMap_hom, hH, whiskerRight_fst_assoc]
    rfl
  have e₀ : SSet.ι₀ ≫ nerveMap j ▷ Δ[1] ≫ H ≫ arrowTriplesMap u' hu' z =
      τJ ≫ arrowTriplesMap e.left (Over.w e) z := by
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, reassoc_of% h₀,
      ← reassoc_of% hτ₁, arrowTriplesMap_comp]
    rfl
  have e₁ : SSet.ι₁ ≫ nerveMap j ▷ Δ[1] ≫ H ≫ arrowTriplesMap u' hu' z =
      (nerveMap (j ⋙ L) ≫ pointPairs p w u' hu' a) ≫ constTriple N.hom z := by
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, reassoc_of% h₁, constTriple_naturality,
      pointPairs, ← nerveMap_slicePairs p w L]
    simp only [Category.assoc]
    rfl
  have hτ : (τJ ≫ arrowTriplesMap e.left (Over.w e) z) ≫ arrowTriples.hom N.hom z = v := by
    rw [← e₀, Category.assoc, hmH, SSet.ι₀_fst_assoc]
  have hc : ((nerveMap (j ⋙ L) ≫ pointPairs p w u' hu' a) ≫ constTriple N.hom z) ≫
      arrowTriples.hom N.hom z = v := by
    rw [Category.assoc, constTriple_hom]
    exact h
  obtain ⟨K⟩ := exists_homotopy_precomp W.hom hτ hc _ e₀ e₁ hmH
  have hτJ : τJ ≫ arrowTriples.hom qJ z = v :=
    (congrArg (τJ ≫ ·) (arrowTriplesMap_hom e.left (Over.w e) z)).symm.trans
      ((Category.assoc _ _ _).symm.trans hτ)
  have hs : HigherCat.IsWeakEquivalence (mapOver.precomp τJ hτJ W.hom) := by
    have := hW.kanComplex_mapOver (arrowTriples.hom qJ z)
    have := hW.kanComplex_mapOver v
    refine (SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((SSet.isLocalAlong_iff_isEquivalence_precomp
        (Over.homMk τJ hτJ : Over.mk v ⟶ Over.mk (arrowTriples.hom qJ z)) W).1 ?_)
    exact SSet.isLocalAlong_of_leftAnodyne _
      (IsInitialOver.leftAnodyne_section (sq.lift_snd _ _ _) hinitJ) hW
  refine (isWeakEquivalence_precomp_constTriple N.hom hN z W.hom).of_comp_left ?_
  rw [precomp_comp]
  refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq ?_
    (HigherCat.HomotopyClass.mk_eq_of_homotopy K)
  have := hmap.comp hs
  rwa [precomp_comp] at this

end InfinityCat.mappingFibration

end
