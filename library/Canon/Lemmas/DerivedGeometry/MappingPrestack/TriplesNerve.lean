import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.InitialSectionAnodyne
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LocalFibrewise

/-!
# Pairs and triples over the nerve of a category

Let `p : P ⥤ C`, a map `w : nerve C ⟶ S`, an object `a` of `C`, an endofunctor `L` of `P` under
the identity and a natural map from `a` to the image of `L` be given, as for coproducts with `a`.
Each point of `P` has then a triple: the point, the arrow to the image of `L` of it and the arrow
there out of `a`.  When these triples are initial over the points, maps out of the pairs of a point
and an arrow out of `a` are maps out of the triples, provided they are maps out of the pairs given
by `L`.

## Main definitions

* `InfinityCat.mappingFibration.pairOfNatTrans`, `InfinityCat.mappingFibration.tripleOfNatTrans`.

## Main results

* `InfinityCat.mappingFibration.isWeakEquivalence_precomp_constTriple_of_section`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

open LeftLocalization

variable {P C : Type (u + 1)} [Category.{u} P] [Category.{u} C] (p : P ⥤ C) {S : SSet.{u + 1}}
  (w : nerve C ⟶ S) {a : C} {L : P ⥤ P} (η : 𝟭 P ⟶ L) (ι : (Functor.const P).obj a ⟶ L ⋙ p)

/-- The arrows out of `a` given by the natural map. -/
def sliceOfNatTrans : nerve P ⟶ slice (w.app _ (nerveEquiv.symm a)) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (toArrows (nerveHomotopy ι ≫ w)) (by
    rw [SSet.comp_const]
    refine Eq.trans ?_ (comp_source _).symm
    refine Eq.trans ?_ ((congrArg (SSet.ι₀ ≫ ·) (toHomotopy_toArrows _)).trans
      (ι₀_nerveHomotopy_assoc ι w)).symm
    exact ((congrArg (· ≫ w) (nerveMap_const a)).trans (SSet.const_comp _ _)).symm)

/-- These arrows end at the images of `L`. -/
theorem sliceOfNatTrans_end :
    sliceOfNatTrans p w ι ≫ sliceEnd (w.app _ (nerveEquiv.symm a)) =
      nerveMap (L ⋙ p) ≫ w := by
  rw [sliceOfNatTrans, pullback.lift_snd_assoc]
  exact (comp_target _).trans (by rw [toHomotopy_toArrows, ι₁_nerveHomotopy_assoc])

/-- The pair of the image under `L` and the arrow out of `a`. -/
def pairOfNatTrans : nerve P ⟶
    pullback (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))) :=
  pullback.lift (nerveMap L) (sliceOfNatTrans p w ι) (sliceOfNatTrans_end p w ι).symm

/-- The point of such a pair. -/
theorem pairOfNatTrans_fst : pairOfNatTrans p w ι ≫ pullback.fst _ _ = nerveMap L :=
  pullback.lift_fst _ _ _

/-- The arrow out of `a` of such a pair. -/
theorem pairOfNatTrans_snd :
    pairOfNatTrans p w ι ≫ pullback.snd _ _ = sliceOfNatTrans p w ι :=
  pullback.lift_snd _ _ _

/-- The arrows to the images of `L`. -/
def unitArrowsOfNatTrans : nerve P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj S :=
  toArrows (nerveHomotopy η ≫ nerveMap p ≫ w)

/-- The triple of a point, the arrow to the image of `L` and the arrow out of `a`. -/
def tripleOfNatTrans : nerve P ⟶
    arrowTriples (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))) :=
  triplesLift _ _ (𝟙 _) (unitArrowsOfNatTrans p w η) (sliceOfNatTrans p w ι)
    (((comp_source _).trans ((congrArg (SSet.ι₀ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₀_nerveHomotopy_assoc η _).trans rfl))).symm)
    (((comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₁_nerveHomotopy_assoc η _).trans rfl))).trans (sliceOfNatTrans_end p w ι).symm)

/-- The triples are a section of the points. -/
theorem tripleOfNatTrans_point : tripleOfNatTrans p w η ι ≫ triplePoint _ _ = 𝟙 _ :=
  triplesLift_point _ _ _ _ _ _ _

/-- The deformation of the triples onto the pairs, keeping their ends. -/
theorem exists_homotopy_tripleOfNatTrans :
    ∃ H : nerve P ⊗ Δ[1] ⟶
        arrowTriples (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))),
      SSet.ι₀ ≫ H = tripleOfNatTrans p w η ι ∧
      SSet.ι₁ ≫ H = pairOfNatTrans p w ι ≫ constTriple _ _ ∧
      H ≫ arrowTriples.hom _ _ = fst _ _ ≫ nerveMap (L ⋙ p) ≫ w := by
  let g := unitArrowsOfNatTrans p w η
  have hg : g ≫ target S = nerveMap (L ⋙ p) ≫ w := by
    exact (comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) (toHomotopy_toArrows _)).trans
      ((ι₁_nerveHomotopy_assoc η _).trans rfl))
  let H := triplesLift (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a)))
    (nerveHomotopy η) (shrink g) (fst _ _ ≫ sliceOfNatTrans p w ι)
    ((shrink_source g).trans (toHomotopy_toArrows _)).symm
    (by rw [shrink_target, hg, Category.assoc, sliceOfNatTrans_end])
  refine ⟨H, triples_ext ?_ ?_ ?_, triples_ext ?_ ?_ ?_, ?_⟩
  · rw [Category.assoc, triplesLift_point]
    exact ((ι₀_nerveHomotopy η).trans rfl).trans (triplesLift_point _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_arrow, ι₀_shrink]
    exact (triplesLift_arrow _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_end]
    exact (SSet.ι₀_fst_assoc _ _).trans (triplesLift_end _ _ _ _ _ _ _).symm
  · rw [Category.assoc, triplesLift_point, Category.assoc, constTriple_point]
    exact (ι₁_nerveHomotopy η).trans (pairOfNatTrans_fst p w ι).symm
  · rw [Category.assoc, triplesLift_arrow, Category.assoc, constTriple_arrow, ι₁_shrink, hg]
    exact Eq.trans rfl ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (nerveMap p ≫ w) ≫ constArrow S) (pairOfNatTrans_fst p w ι))).symm
  · rw [Category.assoc, triplesLift_end, Category.assoc, constTriple_end]
    exact (SSet.ι₁_fst_assoc _ _).trans (pairOfNatTrans_snd p w ι).symm
  · rw [arrowTriples.hom]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ sliceEnd _) (triplesLift_end _ _ _ _ _ _ _)).trans ?_)
    rw [Category.assoc, sliceOfNatTrans_end]

/-- **Maps out of pairs are maps out of triples.** When the triples are initial over the points
and maps out of the pairs are those out of the pairs given by `L`, restriction along the constant
arrows is a weak equivalence. -/
theorem isWeakEquivalence_precomp_constTriple_of_section [SSet.Quasicategory S] {W : Over S}
    (hW : SSet.leftFibrations W.hom)
    (hinit : ∀ x, IsInitialOver
      (triplePoint (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))))
      ((tripleOfNatTrans p w η ι).app _ x))
    (hρ : ∀ h : pairOfNatTrans p w ι ≫ pullback.snd _ _ ≫
        sliceEnd (w.app _ (nerveEquiv.symm a)) = nerveMap (L ⋙ p) ≫ w,
      HigherCat.IsWeakEquivalence (mapOver.precomp (pairOfNatTrans p w ι) h W.hom)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp
      (constTriple (nerveMap p ≫ w) (sliceEnd (w.app _ (nerveEquiv.symm a))))
      (constTriple_hom _ _) W.hom) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_tripleOfNatTrans p w η ι
  let q := nerveMap p ≫ w
  let z := sliceEnd (w.app _ (nerveEquiv.symm a))
  let v := nerveMap (L ⋙ p) ≫ w
  have hσ : tripleOfNatTrans p w η ι ≫ arrowTriples.hom q z = v := by
    rw [← h₀, Category.assoc, hH, SSet.ι₀_fst_assoc]
  have hc : (pairOfNatTrans p w ι ≫ constTriple q z) ≫ arrowTriples.hom q z = v := by
    rw [← h₁, Category.assoc, hH, SSet.ι₁_fst_assoc]
  have hp : pairOfNatTrans p w ι ≫ pullback.snd q z ≫ z = v := by
    rw [← constTriple_hom, ← Category.assoc]
    exact hc
  obtain ⟨K⟩ := exists_homotopy_precomp W.hom hσ hc H h₀ h₁ hH
  have hs : HigherCat.IsWeakEquivalence
      (mapOver.precomp (tripleOfNatTrans p w η ι) hσ W.hom) := by
    have := hW.kanComplex_mapOver (arrowTriples.hom q z)
    have := hW.kanComplex_mapOver v
    refine (SSet.isEquivalence_iff_isWeakEquivalence _).1
      ((SSet.isLocalAlong_iff_isEquivalence_precomp
        (Over.homMk (tripleOfNatTrans p w η ι) hσ :
          Over.mk v ⟶ Over.mk (arrowTriples.hom q z)) W).1 ?_)
    exact SSet.isLocalAlong_of_leftAnodyne _
      (IsInitialOver.leftAnodyne_section (tripleOfNatTrans_point p w η ι) hinit) hW
  refine (hρ hp).of_comp_right ?_
  rw [precomp_comp]
  exact hs.of_homotopyClass_eq (HigherCat.HomotopyClass.mk_eq_of_homotopy K)

end InfinityCat.mappingFibration
