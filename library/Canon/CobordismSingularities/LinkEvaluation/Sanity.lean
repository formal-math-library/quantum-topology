import Canon.Bordism.Higher.BoundaryTheory.Sanity
import Canon.CobordismSingularities.LinkEvaluation
import Canon.CobordismSingularities.Cone.Sanity
import Canon.CobordismSingularities.Link.Sanity
import Canon.CobordismProgram.FreeBoundary.Sanity
import Canon.Lemmas.CobordismSingularities.Test.Cone
import Canon.Lemmas.CobordismSingularities.Test.PointLink
import Canon.CobordismSingularities.LoopMorphisms.Sanity
import Canon.HigherCat.HomotopyFiberProduct.Sanity
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.CobordismSingularities.BoolTheories
import Canon.Lemmas.HigherCat.HomotopyFiberProduct

/-!
# Tests for the values at the cone on one link

* The path of a pair starts at the value of the functor at the manifold and ends at the target
  of the arrow, and a functor and an arrow make a pair exactly when such a path exists.  In the
  target with two points the constant ones make a pair exactly when their values are equal, and
  there are no other pairs.
* The arrow is the component that the datum of the link gives at its label.
* The first component of the pair of a functor is its restriction to the framed bordisms, the
  second its value at the cone, an arrow out of the unit, and the path between its target and the
  value of the restriction at the manifold is constant.
* For a functor given by a natural transformation `F` the arrow is `F` at the cone; for the
  identity it is the cone, which is no framed bordism: it has a singular point.
* The restriction of the identity has the manifold as value.
* The end of the half-interval is a cube in `ℝ^0` over `(3/4, 1) × (0, 1)^n`; its last frame
  coordinate of a vector is the radial component and the others are the later components, so for
  `n ≥ 1` it differs from the point framed in the coordinate order.
* Along its vertex, the free boundary, the cone on this end and the standard half-interval obey
  one law: the frame is that of the boundary followed by the vector that leaves it for the
  interior.  Forgetting the vertex sends the cone into the component of the half-interval.
-/

namespace CobordismSingularities.LinkEvaluationSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open Limits (Pi.π Pi.lift_π)
open LoopMorphismsSanity (value not_looped_id not_outOfUnit_id value_eval_ofNatTrans)

variable {n : ℕ} {i : Fin n} (Y : Link n i) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The functor of a pair of `evalPairs` is the restriction to the framed bordisms. -/
theorem evalPairs_fst :
    Y.evalPairs C ≫ hoPullback.fst _ _ =
      (symmMonoidalFun.precomp Y.frInclusion C).app (op (zeroIndex n)) :=
  hoPullback.lift_fst _

/-- The arrow of a pair of `evalPairs` is the value at the cone. -/
theorem evalPairs_snd :
    Y.evalPairs C ≫ hoPullback.snd _ _ =
      loopUnitArrowsEval i (Y.datum.cone Y.singularLabel)
        (Y.datum.isTrivialOn_cone Y.singularLabel) C :=
  hoPullback.lift_snd _

/-- The target of the value at the cone is the value of the restriction at the manifold. -/
theorem evalPairs_target :
    Y.evalPairs C ≫ hoPullback.fst _ _ ≫ loopObjectsEval i Y.object Y.isTrivialOn_object C =
      Y.evalPairs C ≫ hoPullback.snd _ _ ≫ loopTarget i C := by
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (evalPairs_fst Y C)).trans
    ((Y.evalPairs_condition C).trans ((congrArg (· ≫ _) (evalPairs_snd Y C)).symm.trans
      (Category.assoc _ _ _))))

/-- The path of a pair of `evalPairs` does not move. -/
theorem evalPairs_path :
    Y.evalPairs C ≫ hoPullback.path _ _ =
      (symmMonoidalFun.precomp Y.frInclusion C).app (op (zeroIndex n)) ≫
        loopObjectsEval i Y.object Y.isTrivialOn_object C ≫ pathSpace.const _ :=
  hoPullback.lift_path _

/-- The path of a pair starts at the value of its functor at the manifold. -/
theorem pairs_start (P : (Y.pairs C) _⦋0⦌) :
    (pathSpace.ev (loopObjects i C) 0).app _ ((hoPullback.path _ _).app _ P) =
      (loopObjectsEval i Y.object Y.isTrivialOn_object C).app _
        ((hoPullback.fst _ _).app _ P) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback_fst_comp
    (loopObjectsEval i Y.object Y.isTrivialOn_object C) (loopTarget i C)) (op ⦋0⦌)) P).symm

/-- The path of a pair ends at the target of its arrow. -/
theorem pairs_end (P : (Y.pairs C) _⦋0⦌) :
    (pathSpace.ev (loopObjects i C) 1).app _ ((hoPullback.path _ _).app _ P) =
      (loopTarget i C).app _ ((hoPullback.snd _ _).app _ P) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (hoPullback_snd_comp
    (loopObjectsEval i Y.object Y.isTrivialOn_object C) (loopTarget i C)) (op ⦋0⦌)) P).symm

/-- A functor and an arrow are those of a pair exactly when a path runs from the value of the
functor at the manifold to the target of the arrow. -/
theorem exists_pair_iff (Z₀ : (symmMonoidalFun (PBordFrGamma n n) C).core _⦋0⦌)
    (η : (loopUnitArrows i C) _⦋0⦌) :
    (∃ P : (Y.pairs C) _⦋0⦌,
        (hoPullback.fst _ _).app _ P = Z₀ ∧ (hoPullback.snd _ _).app _ P = η) ↔
      Nonempty (SSet.Edge ((loopObjectsEval i Y.object Y.isTrivialOn_object C).app _ Z₀)
        ((loopTarget i C).app _ η)) :=
  exists_vertex_hoPullback_iff _ _ Z₀ η

/-- The arrow out of the unit with constant value `b` in the target with two points. -/
noncomputable def constArrow (i : Fin n) (b : Bool) : (loopUnitArrows i (boolTarget n)) _⦋0⦌ :=
  coherentNat.ofNatTrans
    ((UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).cellNat (A := boolTarget n) b
      fun _ _ _ => rfl)

/-- In the target with two points the theory with value `b` and the arrow with value `b'` make a
pair exactly when `b = b'`: not every functor goes with every arrow. -/
theorem exists_pair_boolTarget_iff (b b' : Bool) :
    (∃ P : (Y.pairs (boolTarget n)) _⦋0⦌,
        (hoPullback.fst _ _).app _ P = PBordFrGamma.constTheory n b ∧
          (hoPullback.snd _ _).app _ P = constArrow i b') ↔ b = b' := by
  refine (exists_pair_iff Y _ _ _).trans ⟨fun ⟨e⟩ => ?_, fun h => ?_⟩
  · let e' := e.map (coherentNat.evalAt (G := Functor.uncurry.obj (boolTarget n))
      (((1 : ℕ), op (morphismIndex n i.val)) : SegalGamma × _)
      (ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun h => absurd h (not_looped_id i)⟩))
    exact e'.src_eq.symm.trans e'.tgt_eq
  · subst h
    have h' : (loopObjectsEval i Y.object Y.isTrivialOn_object (boolTarget n)).app _
        (PBordFrGamma.constTheory n b) =
          (loopTarget i (boolTarget n)).app _ (constArrow i b) :=
      (coherentNat.precomp_ofNatTrans _ _).trans
        ((congrArg coherentNat.ofNatTrans (NatTrans.ext (funext fun _ => NatTrans.ext
          (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)))).trans
            (coherentNat.precomp_ofNatTrans _ _).symm)
    exact ⟨h' ▸ SSet.Edge.id _⟩

/-- In the target with two points there are at most two pairs: a pair is given by its functor,
and the functor is constant. -/
theorem pairs_boolTarget (P Q R : (Y.pairs (boolTarget n)) _⦋0⦌) : P = Q ∨ P = R ∨ Q = R := by
  have hc : HasConstantPaths (loopObjects i (boolTarget n)) :=
    PairsFacts.hasConstantPaths_cell (C := boolTarget n) (V := fun _ => Bool) (fun _ => rfl) _
      (LoopFibres.not_looped_id i)
  have aux : ∀ {A B Z : SSet.{0}} (hZ : HasConstantPaths Z) (f : A ⟶ Z) (g : B ⟶ Z)
      (φ ψ : Δ[0] ⟶ hoPullback f g), φ ≫ hoPullback.fst f g = ψ ≫ hoPullback.fst f g →
      φ ≫ hoPullback.snd f g = ψ ≫ hoPullback.snd f g → φ = ψ := by
    intro A B Z hZ f g φ ψ h₁ h₂
    refine hoPullback.hom_ext h₁ h₂ ?_
    have e : ∀ p : Δ[0] ⟶ pathSpace Z, p = (p ≫ pathSpace.ev _ 0) ≫ pathSpace.const _ :=
      fun p => by rw [Category.assoc, hZ.ev_comp_const, Category.comp_id]
    rw [e (φ ≫ _), e (ψ ≫ _)]
    simp only [Category.assoc, ← hoPullback.condition₀_assoc, reassoc_of% h₁]
  have hext : ∀ P Q : (Y.pairs (boolTarget n)) _⦋0⦌,
      (hoPullback.fst _ _).app _ P = (hoPullback.fst _ _).app _ Q → P = Q := by
    intro P Q h
    have h₂ : ∀ (P : (Y.pairs (boolTarget n)) _⦋0⦌),
        (loopTarget i (boolTarget n)).app _ ((hoPullback.snd _ _).app _ P) =
          (loopObjectsEval i Y.object Y.isTrivialOn_object (boolTarget n)).app _
            ((hoPullback.fst _ _).app _ P) := fun P =>
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (hc.hoPullback_condition _ _) (op ⦋0⦌)) P).symm
    refine SSet.yonedaEquiv.symm.injective (aux hc _ _ _ _ ?_ ?_)
    · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        (h.trans (congrArg _ (Equiv.apply_symm_apply _ _).symm))
    · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm
      exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans
        ((boolTarget_arrow_ext i ((h₂ P).trans ((congrArg _ h).trans (h₂ Q).symm))).trans
          (congrArg _ (Equiv.apply_symm_apply _ _).symm))
  rcases constTheory_or ((hoPullback.fst _ _).app _ P) with hp | hp <;>
    rcases constTheory_or ((hoPullback.fst _ _).app _ Q) with hq | hq <;>
    rcases constTheory_or ((hoPullback.fst _ _).app _ R) with hr | hr <;>
    first
    | exact Or.inl (hext P Q (hp.trans hq.symm))
    | exact Or.inr (Or.inl (hext P R (hp.trans hr.symm)))
    | exact Or.inr (Or.inr (hext Q R (hq.trans hr.symm)))

/-- The arrow is the component at the label of the evaluation of the datum of the link. -/
theorem evalPairs_datum :
    Y.evalPairs C ≫ hoPullback.snd _ _ =
      Y.datum.evalPairs C ≫ hoPullback.snd _ _ ≫
        Pi.π (fun _ : Y.datum.Label (Fin.last (i.val + 1)) =>
          loopUnitArrows Y.datum.coneDirection C) Y.singularLabel :=
  (evalPairs_snd Y C).trans (((congrArg (· ≫ Pi.π _ Y.singularLabel)
    (hoPullback_lift_comp (Y.datum.evalPairs_condition C)).2.1).trans (Pi.lift_π _ _)).symm.trans
      (Category.assoc _ _ _))

/-- **Comparison with the pairs of the datum.**  Restriction of the functor to the framed bordisms
and the arrow and path at the one label give a map from the pairs of the datum of the link to the
pairs of the link that carries the one evaluation to the other. -/
theorem exists_comparison_datum_pairs :
    ∃ φ : Y.datum.pairs C ⟶ Y.pairs C,
      φ ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫
          (symmMonoidalFun.precomp (Y.datum.below.baseInclusion (Link.regularLabel i.val)) C).app
            (op (zeroIndex n)) ∧
        φ ≫ hoPullback.snd _ _ = hoPullback.snd _ _ ≫
          Pi.π (fun _ : Y.datum.Label (Fin.last (i.val + 1)) =>
            loopUnitArrows Y.datum.coneDirection C) Y.singularLabel ∧
        Y.datum.evalPairs C ≫ φ = Y.evalPairs C := by
  have hq : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn
      (A := Y.datum.below.bord)
      ((((Y.datum.below.baseInclusion (Link.regularLabel i.val)).app (1 : ℕ)).app
        (op (morphismIndex n i.val))).app _ Y.object) := by
    rw [← Y.linkObject_eq]
    exact Y.datum.isTrivialOn_linkObject Y.singularLabel
  have e := loopObjectsEval_map (Y.datum.below.baseInclusion (Link.regularLabel i.val)) i
    Y.object Y.isTrivialOn_object hq C
  refine ⟨hoPullback.map _ (Pi.π _ Y.singularLabel) (Pi.π _ Y.singularLabel) ?_
    (Limits.Pi.map_π _ _), hoPullback.map_fst _ _ _ _ _, hoPullback.map_snd _ _ _ _ _, ?_⟩
  · refine (Pi.lift_π _ _).trans (Eq.trans ?_ e.symm)
    congr 1
    exact Y.linkObject_eq
  · refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_ ?_)
    · refine Eq.trans ?_ (congrArg (fun η => (symmMonoidalFun.precomp η C).app (op (zeroIndex n)))
        Y.frInclusion_eq).symm
      rw [BoundaryTheorySanity.precomp_comp]
      rfl
    · exact Pi.lift_π _ _

variable {C}

/-- The arrow of the pair of a natural transformation is the image of the cone. -/
theorem arrow_evalPairs (F : Y.datum.bord ⟶ C) :
    (value _ (not_outOfUnit_id i) C).app _ ((hoPullback.snd
        (loopObjectsEval i Y.object Y.isTrivialOn_object C) (loopTarget i C)).app _
          ((Y.evalPairs C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (i.val + 1)))).app _
        (Y.datum.cone Y.singularLabel) := by
  refine (congrArg (fun t => (value _ (not_outOfUnit_id i) C).app _ t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (evalPairs_snd Y C) (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans F))).trans ?_
  exact value_eval_ofNatTrans F _ (not_outOfUnit_id i) _
    (Y.datum.isTrivialOn_cone Y.singularLabel)

/-- For the identity the arrow is no framed bordism: it has a singular point, whatever the link
is. -/
theorem identity_arrow_notMem_frInclusion :
    ¬ ∃ q, ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n (i.val + 1)))).app _ q =
      (value _ (not_outOfUnit_id i) Y.datum.bord).app _ ((hoPullback.snd
        (loopObjectsEval i Y.object Y.isTrivialOn_object Y.datum.bord)
          (loopTarget i Y.datum.bord)).app _
            ((Y.evalPairs Y.datum.bord).app _
              (symmMonoidalFun.ofNatTrans (𝟙 Y.datum.bord)))) := by
  rintro ⟨q, hq⟩
  obtain ⟨z, hz⟩ := ConeSanity.vertex_nonempty Y.datum Y.singularLabel
  rw [arrow_evalPairs] at hq
  have h := (LinkSanity.frInclusion_strata Y _ q (Fin.last i.val) 0).2
  rw [hq] at h
  exact (Set.eq_empty_iff_forall_notMem.1 h z) hz

/-- The restriction of the identity has the manifold, included, as its value. -/
theorem identity_object :
    (value _ (not_looped_id i) Y.datum.bord).app _
        ((loopObjectsEval i Y.object Y.isTrivialOn_object Y.datum.bord).app _
          ((hoPullback.fst (loopObjectsEval i Y.object Y.isTrivialOn_object Y.datum.bord)
            (loopTarget i Y.datum.bord)).app _ ((Y.evalPairs Y.datum.bord).app _
              (symmMonoidalFun.ofNatTrans (𝟙 Y.datum.bord))))) =
      ((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object := by
  have hq' : (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (A := Y.datum.bord)
      (((Y.frInclusion.app (1 : ℕ)).app (op (morphismIndex n i.val))).app _ Y.object) := by
    rw [← Y.target_cone]
    exact (Y.datum.isTrivialOn_cone Y.singularLabel).target
  have h := congrArg (fun t : (symmMonoidalFun Y.datum.bord Y.datum.bord).core ⟶ _ =>
      t.app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans (𝟙 Y.datum.bord)))
    ((congrArg (· ≫ loopObjectsEval i Y.object Y.isTrivialOn_object Y.datum.bord)
      (evalPairs_fst Y Y.datum.bord)).trans
      (loopObjectsEval_map Y.frInclusion i Y.object Y.isTrivialOn_object hq' Y.datum.bord))
  refine (congrArg (fun t => (value _ (not_looped_id i) Y.datum.bord).app (op ⦋0⦌) t) h).trans ?_
  exact value_eval_ofNatTrans (𝟙 Y.datum.bord) _ (not_looped_id i) _ hq'

/-- A point of the end of the half-interval: the body coordinates are `0`, the radial time is
in `(3/4, 1)` and the later times in `(0, 1)`; the vectors have no body component. -/
theorem halfIntervalEnd_mem (m : ℕ) {z} (hz : z ∈ (halfIntervalEnd m).cell.1.2 (0 : Fin 1)) :
    z.1.1.1 = 0 ∧ z.1.2.1 = 0 ∧ (3 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 1) ∧
      ∀ q : Fin m, 0 < z.1.1.2.1 q.succ ∧ z.1.1.2.1 q.succ < 1 := by
  obtain ⟨h1, h2, h3, -⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
  refine ⟨h1, h3, ?_, fun q => ?_⟩
  · simpa [linkIntervals, upperInterval] using h2 0
  · simpa [linkIntervals, IntSimplex.unitFamily] using h2 q.succ

/-- The frame of the end of the half-interval: the radial component of a vector is its last
coordinate and the component `q + 1` its coordinate `q`. -/
theorem halfIntervalEnd_frame (m : ℕ) {z} (hz : z ∈ (halfIntervalEnd m).cell.1.2 (0 : Fin 1)) :
    (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) (Fin.last m) = z.1.2.2 0 ∧
      ∀ q : Fin m,
        (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) q.castSucc = z.1.2.2 q.succ := by
  obtain ⟨-, -, -, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
  have key : ∀ p : Fin (m + 1), (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) p =
      z.1.2.2 (finRotate (m + 1) p) := by
    intro p
    rw [h4]
    show (CobordismProgram.halfIntervalFrame m).repr.symm (WithLp.toLp 2 z.1.2.2) p = _
    simp [CobordismProgram.halfIntervalFrame, OrthonormalBasis.reindex, finRotate_apply,
      EuclideanSpace.basisFun, Equiv.piCongrLeft'_apply]
  refine ⟨?_, fun q => ?_⟩
  · rw [key, finRotate_last]
  · rw [key, finRotate_apply, Fin.coeSucc_eq_succ]

/-- The radial vector at a middle point of the end of the half-interval: its only frame
coordinate that is not `0` is the last one. -/
theorem halfIntervalEnd_radial (m : ℕ) :
    ∃ z ∈ (halfIntervalEnd m).cell.1.2 (0 : Fin 1), z.1.2.2 0 = 1 ∧
      (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) (Fin.last m) = 1 ∧
      ∀ q : Fin m, (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) q.castSucc = 0 := by
  let w : GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) 0 :=
    (((0, (LinkSanity.midTime (m + 1) 0, ExtSimplex.vertex 0)), (0, Pi.single 0 1)),
      ⟨PUnit.unit, ((WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.trans
        (CobordismProgram.halfIntervalFrame m).repr.symm.toLinearEquiv) (Pi.single 0 1)⟩)
  have hw : w ∈ (halfIntervalEnd m).cell.1.2 (0 : Fin 1) :=
    (StrSimplex.mem_graphInf_box _ _ _ _).2 ⟨rfl, LinkSanity.midTime_mem (m + 1) 0, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := halfIntervalEnd_frame m hw
  exact ⟨w, hw, (show (Pi.single 0 1 : Fin (m + 1) → ℝ) 0 = 1 from Pi.single_eq_same _ _),
    h1.trans
      (show (Pi.single 0 1 : Fin (m + 1) → ℝ) 0 = 1 from Pi.single_eq_same _ _),
    fun q => (h2 q).trans
      (show (Pi.single 0 1 : Fin (m + 1) → ℝ) q.succ = 0 from
        Pi.single_eq_of_ne (Fin.succ_ne_zero q) _)⟩

/-- The end of the half-interval, as a shape, has the point with the inward frame as its link. -/
theorem isPointLink_halfIntervalEnd (m : ℕ) :
    Test.IsPointLink (halfIntervalEnd m).datum.toShape :=
  Test.isPointLink_of_box (halfIntervalEnd m).datum.isLink
    (linkIntervals (m + 1) (0 : Fin (m + 1)).val) _
    Test.repr_symm_trans_apply fun _ =>
    ⟨WithTopology.toTopology ⊥ (Link.regularLabel 0), rfl⟩

/-- The cone on the end of the half-interval and the standard half-interval have the same sign at
the free boundary.  At a point of either at height `0` over the hyperplane the first `m` frame
coordinates of a vector are its components along the boundary and the last is its component into
the half-space, the interior; every such vector occurs in the cone. -/
theorem cone_halfIntervalEnd_inward (m : ℕ) :
    (∀ u : Fin (m + 1) → ℝ,
      ∃ z ∈ ((halfIntervalEnd m).datum.cone (halfIntervalEnd m).singularLabel).1.2 0 (0 : Fin 1),
        z.1.1.1 0 = 0 ∧ z.1.2.1 0 = u 0 ∧ ∀ q : Fin m, z.1.2.2 q.succ = u q.succ) ∧
      (∀ z ∈ ((halfIntervalEnd m).datum.cone (halfIntervalEnd m).singularLabel).1.2 0 (0 : Fin 1),
        z.1.1.1 0 = 0 →
          (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) (Fin.last m) = z.1.2.1 0 ∧
            ∀ q : Fin m, (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) q.castSucc =
              z.1.2.2 q.succ) ∧
      ∀ z ∈ (CobordismProgram.halfInterval m).1.1.2 0, z.1.1.1 0 = 0 →
        (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) (Fin.last m) = z.1.2.1 0 ∧
          ∀ q : Fin m, (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) q.castSucc =
            z.1.2.2 q.succ := by
  have hX := isPointLink_halfIntervalEnd m
  let X := (halfIntervalEnd m).datum
  let x := (halfIntervalEnd m).singularLabel
  have hcone : X.coneGraphs x 0 0 =
      bendGraph X.coneDirection (linkGraph 0 0 '' X.link (Fin.last 0) x 0) :=
    X.coneGraphs_castSucc x 0 0
  refine ⟨fun u => ?_, fun z hz h0 => ?_, fun z hz h0 => ?_⟩
  · obtain ⟨y, hy, hyu⟩ := hX.exists_mem x u
    obtain ⟨hy1, hy2, -⟩ := hX.mem x y hy
    refine ⟨bendPoint X.coneDirection 0 (linkGraph 0 0 y),
      hcone.symm.subset ⟨0, ⟨le_rfl, by norm_num⟩, _, ⟨y, hy, rfl⟩, rfl⟩, ?_, ?_, fun q => ?_⟩
    · show shiftInf (coneRadial 0) (linkEmb 0 0 y.1.1.1) 0 = 0
      exact coneRadial_eq_self (by simp)
    · show (1 - deriv coneRise 0) * y.1.2.2 0 = u 0
      rw [deriv_coneRise_eq_zero (by simp), hyu, sub_zero, one_mul]
    · show Function.update y.1.2.2 (0 : Fin (m + 1)) (deriv coneRise 0 * y.1.2.2 0) q.succ = u q.succ
      rw [Function.update_of_ne (Fin.succ_ne_zero q), hyu]
  · obtain ⟨s, ⟨hs, -⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := hcone.subset hz
    obtain ⟨-, -, hy3⟩ := hX.mem x y hy
    have hs0 : s = 0 := by
      by_contra hne
      exact (coneRadial_pos (lt_of_le_of_ne hs (Ne.symm hne))).ne' h0
    subst hs0
    refine ⟨?_, fun q => ?_⟩
    · show (show EuclideanSpace ℝ (Fin (m + 1)) from y.2.snd) (Fin.last m) =
        (1 - deriv coneRise 0) * y.1.2.2 0
      rw [hy3, deriv_coneRise_eq_zero (by simp), sub_zero, one_mul]
      exact CobordismProgram.sum_halfIntervalFrame_last m _
    · show (show EuclideanSpace ℝ (Fin (m + 1)) from y.2.snd) q.castSucc =
        Function.update y.1.2.2 (0 : Fin (m + 1)) (deriv coneRise 0 * y.1.2.2 0) q.succ
      rw [Function.update_of_ne (Fin.succ_ne_zero q), hy3]
      exact Test.sum_halfIntervalFrame_castSucc _ q
  · obtain ⟨y, u, -, -, -, rfl⟩ := (CobordismProgram.FreeBoundarySanity.mem_iff z).1 hz
    exact ⟨(CobordismProgram.sum_halfIntervalFrame_last m u).trans
      (extendZero_one_zero fun _ => u 0).symm, Test.sum_halfIntervalFrame_castSucc u⟩

/-- Forgetting the vertex is a map of the bordisms with this singularity to the framed bordisms
with free boundary that sends the cone on the end of the half-interval into the component of the
standard half-interval, inward framing included. -/
theorem cone_halfIntervalEnd_component (m : ℕ) :
    ∃ f : (halfIntervalEnd m).datum.bord ⟶ CobordismProgram.freeBoundaryBord m,
      SSet.π₀.mk (((f.app (1 : ℕ)).app (op (morphismIndex (m + 1) 1))).app (op ⦋0⦌)
          ((halfIntervalEnd m).datum.cone (halfIntervalEnd m).singularLabel)) =
        SSet.π₀.mk (CobordismSingularities.halfIntervalCell m) :=
  let X : SingularityDatum (m + 1) 1 := (halfIntervalEnd m).datum
  have : Unique (X.toShape.Label 0) := ⟨⟨⟨Or.inl rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  have : Unique (X.toShape.Label (0 : Fin 1).succ) := ⟨⟨⟨Or.inr rfl⟩⟩, fun ⟨_⟩ => rfl⟩
  ⟨Test.forgetStratum (X := X.toShape) (isPointLink_halfIntervalEnd m),
    Test.π₀_mk_forgetStratum_cone X (isPointLink_halfIntervalEnd m)
      (halfIntervalEnd m).singularLabel⟩

/-- For `n ≥ 1` the end of the half-interval is not the point framed in the coordinate order. -/
theorem halfIntervalEnd_ne_point (m : ℕ) :
    (halfIntervalEnd (m + 1)).cell.1.2 (0 : Fin 1) ≠
      (LinkSanity.point (m + 1)).cell.1.2 (0 : Fin 1) := by
  intro h
  obtain ⟨z, hz, hr, -, hq⟩ := halfIntervalEnd_radial (m + 1)
  rw [h] at hz
  obtain ⟨-, -, -, h4⟩ := (StrSimplex.mem_graphInf_box _ _ _ z).1 hz
  have h0 := hq 0
  rw [h4] at h0
  simp [DatumSanity.standardFrame, hr] at h0

end CobordismSingularities.LinkEvaluationSanity
