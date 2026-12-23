import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationAdjunct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.CurryingNatural

/-!
# The mapping object of a left fibration is a left fibration

Over a quasi-category the mapping object of any simplicial set and a left fibration is a left
fibration, so it is again a functor to spaces; and maps into it from a left fibration `T` are,
up to homotopy, maps out of the product with `T`.

## Main results

* `InfinityCat.mappingFibration.leftFibrations_hom`
* `InfinityCat.mappingFibration.constTriple_adjunctMap`: composition with evaluation is the
  adjunct, restricted along the constant arrows.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W T : Over S}

/-- **The mapping object into a left fibration is a left fibration.** -/
theorem leftFibrations_hom [SSet.Quasicategory S] (hW : SSet.leftFibrations W.hom) :
    SSet.leftFibrations (mappingFibration N W).hom := by
  rintro _ _ _ ⟨k, hk⟩
  refine ⟨fun {f σ} sq ↦ ?_⟩
  rename_i n
  let C := (SSet.horn.{u} (n + 1) k).ι
  let TΛ : Over S := Over.mk (C ≫ σ)
  let TΔ : Over S := Over.mk σ
  let c : TΛ ⟶ TΔ := Over.homMk C rfl
  let f' : TΛ ⟶ mappingFibration N W := Over.homMk f sq.w
  obtain ⟨w, hw, hwf⟩ := exists_extension_of_horn hW k hk σ N.hom (adjunctMap f')
    (adjunctMap_hom f')
  let g : (arrowsOut N).obj TΔ ⟶ W := Over.homMk w hw
  have hg : (arrowsOut N).map c ≫ g = adjunct f' :=
    Over.OverMorphism.ext ((congrArg (· ≫ w) (arrowsOut_map_left_eq N c)).trans hwf)
  refine ⟨⟨⟨(ofAdjunct g).left, ?_, Over.w (ofAdjunct g)⟩⟩⟩
  have h := congrArg CommaMorphism.left (((ofAdjunct_map c g).symm.trans
    (congrArg ofAdjunct hg)).trans (ofAdjunct_adjunct f'))
  exact h

section constTriple

variable {B T Z : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B)

/-- The point of the triple with a constant arrow. -/
theorem constTriple_point : constTriple q z ≫ triplePoint q z = pullback.fst q z := by
  simp only [constTriple, triplePoint, pullback.lift_fst_assoc, pullback.lift_fst]

/-- The arrow of the triple with a constant arrow. -/
theorem constTriple_arrow :
    constTriple q z ≫ tripleArrow q z = pullback.fst q z ≫ q ≫ constArrow B := by
  simp only [constTriple, tripleArrow, pullback.lift_fst_assoc, pullback.lift_snd]

/-- The end of the triple with a constant arrow. -/
theorem constTriple_end : constTriple q z ≫ tripleEnd q z = pullback.snd q z := by
  simp only [constTriple, tripleEnd, pullback.lift_snd]

end constTriple

/-- The two names of the constant arrows agree. -/
theorem constantArrows_eq (S : SSet.{u}) : constantArrows S = constArrow S :=
  congrArg MonoidalClosed.curry (braiding_hom_fst _ _).symm

/-- The two names of the triple with a constant arrow agree. -/
theorem constantTriple_eq (N : Over S) {K : SSet.{u}} (σ : K ⟶ S) :
    constantTriple N σ = constTriple σ N.hom := by
  unfold constantTriple constTriple
  simp only [constantArrows_eq]

/-- Composition with evaluation is the adjunct restricted along the constant arrows. -/
theorem constTriple_adjunctMap (f : T ⟶ mappingFibration N W) :
    constTriple T.hom N.hom ≫ adjunctMap f = (uncurry f).left := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  let q : pullback T.hom N.hom ⟶ pullback (mappingFibration N W).hom N.hom :=
    pullback.lift (pullback.fst T.hom N.hom ≫ f.left) (pullback.snd T.hom N.hom)
      ((Category.assoc _ _ _).trans
        ((congrArg (pullback.fst T.hom N.hom ≫ ·) (Over.w f)).trans pullback.condition))
  have hq₁ : q ≫ pullback.fst (mappingFibration N W).hom N.hom =
      pullback.fst T.hom N.hom ≫ f.left := pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd (mappingFibration N W).hom N.hom = pullback.snd T.hom N.hom :=
    pullback.lift_snd _ _ _
  let P := SSet.yonedaEquiv.symm p
  let P' := SSet.yonedaEquiv.symm ((constTriple T.hom N.hom).app n p)
  have hP : P' = P ≫ constTriple T.hom N.hom := (SSet.yonedaEquiv_symm_comp p _).symm
  have h₁ := constTriple_point T.hom N.hom
  have h₂ := constTriple_arrow T.hom N.hom
  have h₃ := constTriple_end T.hom N.hom
  have hpt : P' ≫ triplePoint T.hom N.hom = P ≫ pullback.fst T.hom N.hom :=
    (congrArg (· ≫ _) hP).trans ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) h₁))
  have hl : (pairLeft (q.app n p) : MappingSimplex N W n) =
      f.left.app n (SSet.yonedaEquiv (P' ≫ triplePoint T.hom N.hom)) := by
    have e : SSet.yonedaEquiv (P' ≫ triplePoint T.hom N.hom) =
        (pullback.fst T.hom N.hom).app n p :=
      (congrArg SSet.yonedaEquiv hpt).trans ((SSet.yonedaEquiv_comp P _).trans
        (congrArg _ (Equiv.apply_symm_apply _ p)))
    rw [e]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hq₁ n) p
  have hr : pairRight (q.app n p) = P ≫ pullback.snd T.hom N.hom :=
    (congrArg SSet.yonedaEquiv.symm
      (ConcreteCategory.congr_hom (NatTrans.congr_app hq₂ n) p)).trans
      (SSet.yonedaEquiv_symm_comp p _).symm
  refine Eq.trans ?_ (evalSimplex_congr hl rfl (h := pairRight_hom _)
    (h' := (pairRight_hom _).trans (congrArg MappingSimplex.base hl))).symm
  refine congrArg SSet.yonedaEquiv ?_
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine congrArg (· ≫ _) ?_
  refine triples_ext ?_ ?_ ?_
  · refine (triplesLift_point _ _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [constantTriple_eq]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·) (constTriple_point _ _)).symm
    exact (pullback.lift_fst _ _ _).symm
  · refine (triplesLift_arrow _ _ _ _ _ _ _).trans ((congrArg (· ≫ _) hP).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) h₂)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [constantTriple_eq]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·) (constTriple_arrow _ _)).symm
    refine Eq.trans ?_ (pullback.lift_fst_assoc _ _ _ _).symm
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine Eq.trans ?_ (congrArg (· ≫ constArrow S) (base_app f _)).symm
    refine Eq.trans ?_ (congrArg (fun a ↦ (a ≫ T.hom) ≫ constArrow S) hpt).symm
    simp only [Category.assoc]
  · refine (triplesLift_end _ _ _ _ _ _ _).trans ((congrArg (· ≫ _) hP).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) h₃)).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    rw [constantTriple_eq]
    refine Eq.trans ?_ (congrArg (pullback.lift _ _ _ ≫ ·) (constTriple_end _ _)).symm
    exact hr.symm.trans (pullback.lift_snd _ _ _).symm

end InfinityCat.mappingFibration
