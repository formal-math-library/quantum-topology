import Canon.CobordismSingularities.Cone.Sanity
import Canon.CobordismSingularities.Evaluation
import Canon.CobordismSingularities.LoopMorphisms.Sanity
import Canon.CobordismSingularities.Structured.Evaluation.Sanity
import Canon.Lemmas.CobordismSingularities.PairsFacts
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.HigherCat.HomotopyFiberProduct
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Tests for the pairs and the evaluation at cones

* A pair is a functor on the shorter datum, an arrow for every label of the greatest codimension,
  and paths from the values of the functor at the links to the targets of the arrows; any such
  triple is the one of exactly one pair, and not every functor goes with every arrow.
* For a functor given by a natural transformation `F` the pair is `F` restricted along the
  inclusion, with the images of the cones as arrows, and the paths are constant: the value of the
  restriction at a link is the target of the image of the cone.
* For the identity of the bordisms of `X` the arrows are the cones, so they tell the labels
  apart, and none is the image of a bordism of the shorter datum.
* For manifolds with boundary the pair of the identity has as arrow the cone on the framed point,
  and in every pair over its functor the path starts at that point, which is not empty.
* With labels in a space and links over the frames there, as in the structured datum of `X`, the
  arrow of a functor at the standard frame over a label is its arrow at the label here.
* Without labels of the greatest codimension a pair is its functor.
* Into a target with discrete levels a pair is its functor and its cells, and any family of cells
  out of the unit with the values at the links as targets occurs.  Over an isolated point with
  empty link, in the natural numbers with their order, the one possible arrow is `0 ≤ 0`, and it
  is possible over every functor, of which the constant one is an example.
-/

namespace CobordismSingularities.EvaluationSanity

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat Limits
open LoopMorphismsSanity (value not_looped_id not_outOfUnit_id value_eval_ofNatTrans natArrows
  natArrow chain chain_injective push_zero)
open PairsFacts (HasLevels)
open DatumSanity (emptyLinks pointDatum pointLink_nonempty)

variable {n k : ℕ} (X : SingularityDatum n (k + 1))
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n)

/-- The functor of a pair. -/
noncomputable abbrev functorPart : X.pairs C ⟶ (symmMonoidalFun X.below.bord C).core :=
  hoPullback.fst _ _

/-- The arrow of a pair at a label. -/
noncomputable abbrev arrowPart (x : X.Label (Fin.last (k + 1))) :
    X.pairs C ⟶ loopUnitArrows X.coneDirection C :=
  hoPullback.snd _ _ ≫ Pi.π _ x

/-- The identity does not go to the unit among the arrows out of the unit. -/
theorem cell_not_unit (i : Fin n) :
    ¬ (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).Mem (𝟙 _) :=
  not_outOfUnit_id i

/-- The cell under an arrow out of the unit. -/
noncomputable abbrev arrowCell (i : Fin n) :
    loopUnitArrows i C ⟶ (C.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1))) :=
  coherentNat.evalAt (G := Functor.uncurry.obj C)
    (((1 : ℕ), op (morphismIndex n (i.val + 1))) : SegalGamma × _)
    (ULift.up ⟨(𝟙 _, (1 : Fin 2)), fun h => absurd h (cell_not_unit i)⟩)

/-- The path of a pair at a label. -/
noncomputable abbrev pathPart (x : X.Label (Fin.last (k + 1))) (i : Fin 2) :
    X.pairs C ⟶ loopObjects X.coneDirection C :=
  hoPullback.path _ _ ≫ pathSpace.ev _ i ≫ Pi.π _ x

/-- The path of a pair starts at the value of its functor at the link. -/
theorem pathPart_start (x : X.Label (Fin.last (k + 1))) :
    pathPart X C x 0 = functorPart X C ≫
      loopObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.condition₀ _ _).symm).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Pi.lift_π _ x))))

/-- The path of a pair ends at the target of its arrow. -/
theorem pathPart_end (x : X.Label (Fin.last (k + 1))) :
    pathPart X C x 1 = arrowPart X C x ≫ loopTarget X.coneDirection C := by
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (hoPullback.condition₁ _ _).symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ x)).trans
        (Category.assoc _ _ _).symm)))

variable {X C}

/-- The functor part of the pair of a natural transformation is its restriction. -/
theorem functorPart_evalPairs (F : X.bord ⟶ C) :
    (functorPart X C).app _ ((X.evalPairs C).app _ (symmMonoidalFun.ofNatTrans F)) =
      symmMonoidalFun.ofNatTrans (X.inclusion ≫ F) := by
  have h : X.evalPairs C ≫ functorPart X C =
      (symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) :=
    hoPullback.lift_fst _
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (symmMonoidalFun.ofNatTrans F)).trans ?_
  refine (coherentNat.precomp_ofNatTrans _ _).trans ?_
  refine congrArg coherentNat.ofNatTrans ?_
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Δ => ?_))
  exact ConcreteCategory.hom_ext _ _ fun s => rfl

/-- The arrows of the pair of a natural transformation are the images of the cones. -/
theorem arrowPart_evalPairs (F : X.bord ⟶ C) (x : X.Label (Fin.last (k + 1))) :
    (arrowCell C X.coneDirection).app _
        ((arrowPart X C x).app _ ((X.evalPairs C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app _ (X.cone x) := by
  have h : X.evalPairs C ≫ arrowPart X C x =
      loopUnitArrowsEval X.coneDirection (X.cone x) (X.isTrivialOn_cone x) C := by
    exact (Category.assoc _ _ _).symm.trans (Eq.trans
      (congrArg (· ≫ Pi.π _ x) (hoPullback.lift_snd (X.evalPairs_condition C))) (Pi.lift_π _ x))
  refine (congrArg (fun t => (arrowCell C X.coneDirection).app _ t)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (symmMonoidalFun.ofNatTrans F))).trans ?_
  exact value_eval_ofNatTrans F _ (not_outOfUnit_id X.coneDirection) _ (X.isTrivialOn_cone x)

/-- **Labels in a space.**  A functor on the bordisms of the structured datum of `X` has a pair over
the space of frames.  Its arrow at the standard frame over a label is the arrow at that label of the
functor which it gives on the bordisms of `X`. -/
theorem arrowPart_toStructuredBord (F : X.toStructured.bord ⟶ C) (x : X.Label (Fin.last (k + 1))) :
    (arrowCell C X.coneDirection).app _ ((arrowPart X C x).app _
        ((X.evalPairs C).app _ (symmMonoidalFun.ofNatTrans (X.toStructuredBord ≫ F)))) =
      (arrowCell C X.coneDirection).app _
        ((evalLoopHalfInterval k (n - (k + 1)) X.toStructured.length_eq C).app _
          (((hoPullback.snd _ _).app (op ⦋0⦌) ((X.toStructured.evalPairs C).app _
            (symmMonoidalFun.ofNatTrans F))).1.app (op ⦋0⦌) (𝟙 _) (X.linkFrame x))) := by
  refine (arrowPart_evalPairs (X.toStructuredBord ≫ F) x).trans ?_
  refine Eq.trans ?_ ((X.toStructured.evalAt_evalLoopHalfInterval_evalPairs C _ _).trans
    (symmMonoidalFun.evalAt_ofNatTrans_app _ _ _)).symm
  exact congrArg (fun t => ((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app _ t)
    (X.toStructuredTuple_cone x)

/-- At the link the restriction of a natural transformation has as value the target of the image
of the cone. -/
theorem linkValue_evalPairs (F : X.bord ⟶ C) (x : X.Label (Fin.last (k + 1))) :
    (value _ (not_looped_id X.coneDirection) C).app _
        ((pathPart X C x 0).app _ ((X.evalPairs C).app _ (symmMonoidalFun.ofNatTrans F))) =
      ((C.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _
        (((F.app (1 : ℕ)).app (op (morphismIndex n (k + 1)))).app _ (X.cone x)) := by
  rw [pathPart_start]
  refine (congrArg (fun t => (value _ (not_looped_id X.coneDirection) C).app _
    ((loopObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C).app _ t))
    (functorPart_evalPairs F)).trans ?_
  refine (value_eval_ofNatTrans (X.inclusion ≫ F) _ _ _ (X.isTrivialOn_linkObject x)).trans ?_
  refine (congrArg (fun t => ((F.app (1 : ℕ)).app (op (morphismIndex n k))).app _ t)
    (X.target_cone x).symm).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    ((F.app (1 : ℕ)).naturality (targetHom X.coneDirection).op) (op ⦋0⦌)) (X.cone x)

/-- The paths of the pair of a functor are constant. -/
theorem path_evalPairs (x : X.Label (Fin.last (k + 1))) :
    X.evalPairs C ≫ pathPart X C x 0 = X.evalPairs C ≫ pathPart X C x 1 := by
  have h : ∀ i, X.evalPairs C ≫ pathPart X C x i =
      ((symmMonoidalFun.precomp X.inclusion C).app (op (zeroIndex n)) ≫
        Pi.lift fun x => loopObjectsEval X.coneDirection (X.linkObject x)
          (X.isTrivialOn_linkObject x) C) ≫ Pi.π _ x := fun i =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.lift_path (X.evalPairs_condition C))).trans
        (by simp only [Category.assoc, reassoc_of% pathSpace.const_ev]))
  exact (h 0).trans (h 1).symm

/-- For the identity the arrows tell the labels apart. -/
theorem arrowPart_identity_injective :
    Function.Injective fun x => (arrowPart X X.bord x).app _
      ((X.evalPairs X.bord).app _ (symmMonoidalFun.ofNatTrans (𝟙 X.bord))) := fun a b h =>
  ConeSanity.cone_injective X ((arrowPart_evalPairs (𝟙 X.bord) a).symm.trans
    ((congrArg (fun t => (arrowCell X.bord X.coneDirection).app _ t) h).trans
      (arrowPart_evalPairs (𝟙 X.bord) b)))

/-- **Example.** For the identity of the bordisms with an isolated singular point, the arrow is
the cone, which is no bordism of the shorter datum. -/
theorem emptyLinks_arrow_identity (n k : ℕ) :
    ¬ ∃ p, (((emptyLinks n (k + 1)).inclusion.app (1 : ℕ)).app
        (op (morphismIndex (n + (k + 1)) (k + 1)))).app _ p =
      (arrowCell _ (emptyLinks n (k + 1)).coneDirection).app _
        ((arrowPart (emptyLinks n (k + 1)) _ PUnit.unit).app _
          (((emptyLinks n (k + 1)).evalPairs _).app _
            (symmMonoidalFun.ofNatTrans (𝟙 (emptyLinks n (k + 1)).bord)))) := by
  rintro ⟨p, hp⟩
  exact ConeSanity.cone_notMem_inclusion (emptyLinks n (k + 1)) PUnit.unit
    ⟨p, hp.trans (arrowPart_evalPairs (𝟙 _) _)⟩

/-- **Example with a link.**  For manifolds with boundary, in every pair over the restriction of
the identity the path starts at the link, which is not empty: points at radial coordinate `1`,
framed with the radial component first. -/
theorem pathPart_start_pointDatum (m : ℕ)
    (p : ((pointDatum m).pairs (pointDatum m).bord) _⦋0⦌)
    (hp : (functorPart (pointDatum m) _).app _ p =
      symmMonoidalFun.ofNatTrans ((pointDatum m).inclusion ≫ 𝟙 (pointDatum m).bord)) :
    let c := (value _ (not_looped_id (pointDatum m).coneDirection) (pointDatum m).bord).app _
      ((pathPart (pointDatum m) _ PUnit.unit 0).app _ p)
    (c.1.2 (Fin.castSucc 0) (0 : Fin 1)).Nonempty ∧
      ∀ z ∈ c.1.2 (Fin.castSucc 0) (0 : Fin 1), z.1.1.1 0 = 1 ∧
        (show EuclideanSpace ℝ (Fin (m + 1)) from z.2.snd) 0 = z.1.2.2 0 := by
  intro c
  have hc : c = (((pointDatum m).inclusion.app (1 : ℕ)).app (op (morphismIndex (m + 1) 0))).app _
      ((pointDatum m).linkObject PUnit.unit) := by
    show (value _ _ _).app _ ((pathPart (pointDatum m) _ PUnit.unit 0).app _ p) = _
    erw [pathPart_start (pointDatum m) _ PUnit.unit]
    exact (congrArg (fun t => (value _ (not_looped_id (pointDatum m).coneDirection) _).app _
      ((loopObjectsEval (pointDatum m).coneDirection ((pointDatum m).linkObject PUnit.unit)
        ((pointDatum m).isTrivialOn_linkObject PUnit.unit) _).app _ t)) hp).trans
      (value_eval_ofNatTrans ((pointDatum m).inclusion ≫ 𝟙 _) _ _ _
        ((pointDatum m).isTrivialOn_linkObject PUnit.unit))
  have hset : c.1.2 (Fin.castSucc 0) (0 : Fin 1) =
      GraphInf.shift 1 '' ((pointDatum m).linkObject PUnit.unit).1.2 (0 : Fin 1) 0 := by
    rw [hc]
    show (pointDatum m).toShape.shiftGraphs _ (Fin.castSucc 0) (0 : Fin 1) = _
    simp only [SingularityShape.shiftGraphs, Fin.lastCases_castSucc]
    rfl
  rw [hset]
  obtain ⟨w, hw⟩ := pointLink_nonempty m
  refine ⟨⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨-, -, -, hv⟩ := (DatumSanity.linkObject_pointDatum m z).1 hz
  exact ⟨rfl, congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) => v 0) hv⟩

/-- Such a pair exists: the one of the identity, whose arrow is the cone on the framed point. -/
theorem exists_pair_pointDatum (m : ℕ) :
    ∃ p : ((pointDatum m).pairs (pointDatum m).bord) _⦋0⦌,
      (functorPart (pointDatum m) _).app _ p =
          symmMonoidalFun.ofNatTrans ((pointDatum m).inclusion ≫ 𝟙 (pointDatum m).bord) ∧
        (arrowCell _ (pointDatum m).coneDirection).app _
            ((arrowPart (pointDatum m) _ PUnit.unit).app _ p) =
          (pointDatum m).cone PUnit.unit :=
  ⟨((pointDatum m).evalPairs (pointDatum m).bord).app _
      (symmMonoidalFun.ofNatTrans (𝟙 (pointDatum m).bord)),
    functorPart_evalPairs (X := pointDatum m) (𝟙 (pointDatum m).bord),
    arrowPart_evalPairs (X := pointDatum m) (𝟙 (pointDatum m).bord) PUnit.unit⟩

/-- **The pairs are the triples of the source.**  A functor, an arrow at every label and, at
every label, a path from the value of the functor at the link to the target of the arrow are the
parts of exactly one pair. -/
theorem existsUnique_pair {K : SSet.{0}} (a : K ⟶ (symmMonoidalFun X.below.bord C).core)
    (η : X.Label (Fin.last (k + 1)) → (K ⟶ loopUnitArrows X.coneDirection C))
    (p : X.Label (Fin.last (k + 1)) → (K ⟶ pathSpace (loopObjects X.coneDirection C)))
    (h₀ : ∀ x, p x ≫ pathSpace.ev _ 0 =
      a ≫ loopObjectsEval X.coneDirection (X.linkObject x) (X.isTrivialOn_linkObject x) C)
    (h₁ : ∀ x, p x ≫ pathSpace.ev _ 1 = η x ≫ loopTarget X.coneDirection C) :
    ∃! φ : K ⟶ X.pairs C, φ ≫ functorPart X C = a ∧ (∀ x, φ ≫ arrowPart X C x = η x) ∧
      ∀ x, (φ ≫ hoPullback.path _ _) ≫ (ihom (Δ[1] : SSet.{0})).map (Pi.π _ x) = p x := by
  refine ⟨hoPullback.mk a (Pi.lift η) (pathSpace.pi p) ?_ ?_,
    ⟨hoPullback.mk_fst _ _ _ _ _, fun x => ?_, fun x => ?_⟩, ?_⟩
  · refine Limits.Pi.hom_ext _ _ fun x => ?_
    simp [pathSpace.pi_ev, h₀]
  · refine Limits.Pi.hom_ext _ _ fun x => ?_
    simp [pathSpace.pi_ev, h₁]
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).trans (Pi.lift_π _ x))
  · exact (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).trans (pathSpace.pi_map_π p x)
  · rintro ψ ⟨ha, hη, hp⟩
    refine hoPullback.hom_ext (ha.trans (hoPullback.mk_fst _ _ _ _ _).symm)
      (Limits.Pi.hom_ext _ _ fun x => ?_) (pathSpace.pi_hom_ext fun x => ?_)
    · exact (Category.assoc _ _ _).trans ((hη x).trans ((Pi.lift_π _ x).symm.trans
        (congrArg (· ≫ _) (hoPullback.mk_snd _ _ _ _ _)).symm))
    · exact (hp x).trans ((pathSpace.pi_map_π p x).symm.trans
        (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _)).symm)

/-- Without labels of the greatest codimension a pair is its functor. -/
theorem isIso_functorPart_of_isEmpty [IsEmpty (X.Label (Fin.last (k + 1)))] :
    IsIso (functorPart X C) :=
  PairsFacts.isIso_fst X C

/-- Into discrete levels two pairs with equal functors and equal cells are equal. -/
theorem pair_ext_discrete {V} (hV : HasLevels C V) {p q : (X.pairs C) _⦋0⦌}
    (h₁ : (functorPart X C).app _ p = (functorPart X C).app _ q)
    (h₂ : ∀ x, (arrowCell C X.coneDirection).app _ ((arrowPart X C x).app _ p) =
      (arrowCell C X.coneDirection).app _ ((arrowPart X C x).app _ q)) : p = q := by
  have e : ∀ {Y : SSet.{0}} (u : X.pairs C ⟶ Y) (t : (X.pairs C) _⦋0⦌),
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm t ≫ u) = u.app _ t := fun u t =>
    (SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _))
  refine SSet.yonedaEquiv.symm.injective (PairsFacts.pairs_hom_ext X hV
    (SSet.yonedaEquiv.injective ((e _ p).trans (h₁.trans (e _ q).symm))) fun x => ?_)
  let u := PairsFacts.pairArrow (C := C) X x ≫ PairsFacts.arrowValue X C
  exact (Category.assoc _ _ _).trans ((SSet.yonedaEquiv.injective ((e u p).trans
    ((h₂ x).trans (e u q).symm))).trans (Category.assoc _ _ _).symm)

/-- Into discrete levels the cells of a pair over a functor are any cells out of the unit whose
targets are the values of the functor at the links. -/
theorem exists_pair_discrete_iff {V} (hV : HasLevels C V)
    (Z₀ : (symmMonoidalFun X.below.bord C).core _⦋0⦌)
    (f : X.Label (Fin.last (k + 1)) → ((C.obj (1 : ℕ)).obj (op (morphismIndex n (k + 1)))) _⦋0⦌) :
    (∃ p, (functorPart X C).app _ p = Z₀ ∧
        ∀ x, (arrowCell C X.coneDirection).app _ ((arrowPart X C x).app _ p) = f x) ↔
      ∀ x, (UnitPart.outOfUnit X.coneDirection (morphismIndex n (k + 1))).IsTrivialOn (f x) ∧
        ((C.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _ (f x) =
          (value _ (not_looped_id X.coneDirection) C).app _
            ((loopObjectsEval X.coneDirection (X.linkObject x)
              (X.isTrivialOn_linkObject x) C).app _ Z₀) :=
  PairsFacts.exists_pair_iff X hV Z₀ f

/-- The constant functor at the unit into the natural numbers with their order. -/
noncomputable def constFunctor {k' : ℕ} (Y : SingularityDatum 1 k') : Y.bord ⟶ natArrows where
  app m :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun _ =>
            OrderHom.const _ (MonoidChain.ofList ([] : List (Multiplicative ℕ)) m) } }
  naturality m m' φ := by
    refine NatTrans.ext (funext fun K => NatTrans.ext (funext fun Δ => ?_))
    refine ConcreteCategory.hom_ext _ _ fun s => OrderHom.ext _ _ (funext fun _ => ?_)
    refine Subtype.ext (funext fun a => funext fun b => ?_)
    refine (show ((List.drop a.val ([] : List (Multiplicative ℕ))).take (b - a : ℕ)).prod = 1
      by simp).trans (Eq.symm ?_)
    refine (MonoidChain.push_apply _ _ a b).trans (Finset.prod_eq_one fun j _ => ?_)
    split
    · show ((List.drop _ ([] : List (Multiplicative ℕ))).take _).prod = 1
      simp
    · rfl

/-- **Example and non-example.**  Over an isolated point with empty link, in the natural numbers
with their order, a pair over any functor has the arrow `a ≤ b` exactly when `a = 0` and
`b = 0`. -/
theorem exists_pair_natArrow_iff
    (Z₀ : (symmMonoidalFun (emptyLinks 0 1).below.bord natArrows).core _⦋0⦌)
    (a b : ℕ) (h : a ≤ b) :
    (∃ p, (functorPart (emptyLinks 0 1) natArrows).app _ p = Z₀ ∧
      (arrowCell natArrows (emptyLinks 0 1).coneDirection).app _
        ((arrowPart (emptyLinks 0 1) natArrows PUnit.unit).app _ p) = natArrow a b h) ↔
      a = 0 ∧ b = 0 := by
  have hV : HasLevels natArrows _ := fun _ => rfl
  let X := emptyLinks 0 1
  have hlink := ConcreteCategory.congr_hom (NatTrans.congr_app
    (PairsFacts.map_zero_linkValue X (C := natArrows) hV PUnit.unit fun _ => rfl) (op ⦋0⦌)) Z₀
  have hZ : (value _ (not_looped_id X.coneDirection) natArrows).app _
      ((loopObjectsEval X.coneDirection (X.linkObject PUnit.unit)
        (X.isTrivialOn_linkObject PUnit.unit) natArrows).app _ Z₀) =
      orderNerve.vertex (chain 0) := by
    refine Eq.trans (hlink.symm :) (OrderHom.ext _ _ (funext fun t => ?_))
    show MonoidChain.pushHom _ _ = chain 0
    exact push_zero _
  have ht : ∀ b : ℕ, ((natArrows.obj (1 : ℕ)).map (targetHom X.coneDirection).op).app _
      (natArrow 0 b (Nat.zero_le b)) = orderNerve.vertex (chain b) := fun b => by
    refine OrderHom.ext _ _ (funext fun x => ?_)
    show (if (targetHom (0 : Fin 1) 0).toOrderHom x = 0 then chain 0 else chain b) = chain b
    refine if_neg fun h => ?_
    exact absurd ((targetHom_self_val (0 : Fin 1) x).symm.trans (congrArg Fin.val h)) one_ne_zero
  have htriv : (UnitPart.outOfUnit (0 : Fin 1)
      (morphismIndex 1 ((0 : Fin 1).val + 1))).IsTrivialOn (natArrow a b h) ↔ a = 0 :=
    (LoopMorphismsSanity.exists_value_iff natArrows (fun _ _ => hasConstantPaths_discrete _) _
      (not_outOfUnit_id (0 : Fin 1)) _).symm.trans
      (LoopMorphismsSanity.exists_unitArrow_natArrow_iff a b h)
  constructor
  · rintro ⟨p, hp, hf⟩
    obtain ⟨h₁, h₂⟩ := (exists_pair_discrete_iff hV Z₀ fun _ => natArrow a b h).1
      ⟨p, hp, fun _ => hf⟩ PUnit.unit
    obtain rfl := htriv.1 h₁
    refine ⟨rfl, chain_injective ?_⟩
    exact congrArg (fun c : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => c 0)
      ((ht b).symm.trans (h₂.trans hZ))
  · rintro ⟨rfl, rfl⟩
    obtain ⟨p, hp, hf⟩ := (exists_pair_discrete_iff hV Z₀ fun _ => natArrow 0 0 h).2
      fun _ => ⟨htriv.2 rfl, (ht 0).trans hZ.symm⟩
    exact ⟨p, hp, hf _⟩

/-- Such pairs exist: there is one over the constant functor. -/
theorem exists_pair_constFunctor :
    ∃ p : ((emptyLinks 0 1).pairs natArrows) _⦋0⦌,
      (arrowCell natArrows (emptyLinks 0 1).coneDirection).app _
        ((arrowPart (emptyLinks 0 1) natArrows PUnit.unit).app _ p) = natArrow 0 0 le_rfl :=
  ((exists_pair_natArrow_iff (symmMonoidalFun.ofNatTrans (constFunctor _)) 0 0 le_rfl).2
    ⟨rfl, rfl⟩).imp fun _ h => h.2

/-- An isolated singular point in dimension one with no other strata: the only label is that of
the point. -/
def noRegular : SingularityDatum 1 1 where
  length_le := le_rfl
  Label i := PLift (i = Fin.last 1)
  link _ _ _ := ∅
  isLink _ _ := ⟨⟨fun _ => isStratum_empty _, fun _ _ _ hz => hz.elim, fun _ _ _ =>
    ⟨fun _ => 1, continuousOn_const, fun _ _ => one_pos, fun _ _ =>
      iff_of_false (fun h => h) fun ⟨_, h, _⟩ => h⟩⟩, fun _ _ hz => hz.elim⟩

/-- Without labels every bordism is the empty one, so a functor into the natural numbers is
constant: there is one such functor. -/
theorem subsingleton_functors_noRegular :
    Subsingleton ((symmMonoidalFun noRegular.below.bord natArrows).core _⦋0⦌) := by
  refine ⟨fun Z Z' => Subtype.ext ?_⟩
  have hV : HasLevels natArrows _ := fun _ => rfl
  refine CoherentFamily.ext_of_evalAt_of_eq_discrete hV Z.2 Z'.2 fun d x => ?_
  let z : d ⟶ d := Prod.mkHom (SegalGamma.ofFun (m := d.1) (m' := d.1) fun _ => 0) (𝟙 _)
  have hP := PairsFacts.hasConstantPaths_levels hV d
  have hA : ∀ (m : SegalGamma) (K : (Fin 1 → SimplexCategory)ᵒᵖ)
      (a : ((noRegular.below.bord.obj m).obj K) _⦋0⦌),
      ((noRegular.below.bord.map (SegalGamma.ofFun (m := m) (m' := m) fun _ => 0)).app K).app _
        a = a := fun m K a => by
    have hno : ∀ i (z : noRegular.below.toShape.Graph i 0), False := fun i z => by
      exact absurd (congrArg Fin.val z.2.proj.ofTopology.down) (by simp)
    exact Subtype.ext (Prod.ext rfl (funext fun i => funext fun β => Set.ext fun z =>
      (hno i z).elim))
  have hx : ((_ : SegalGamma × _ ⥤ SSet.{0}).map z).app (op ⦋0⦌) x = x := by
    refine Prod.ext ?_ ?_
    · refine Eq.trans ?_ (hA d.1 d.2 x.1)
      show ((noRegular.below.bord.map (SegalGamma.ofFun (m := d.1) (m' := d.1) fun _ => 0)).app
        d.2 ≫ (noRegular.below.bord.obj d.1).map (𝟙 d.2)).app _ x.1 = _
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · exact ULift.ext _ _ (@Subsingleton.elim _
        (NUpleSimplicialSpace.subsingleton_cellSet_zeroIndex 1 d.2) _ _)
  rw [← hx, Z.2.evalAt_map z hP x, Z'.2.evalAt_map z hP x]
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm))
  refine OrderHom.ext _ _ (funext fun t => ?_)
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  refine (MonoidChain.push_apply _ _ a b).trans (Eq.trans ?_ (MonoidChain.push_apply _ _ a b).symm)
  exact Finset.prod_congr rfl fun j _ =>
    (if_neg fun h => Fin.not_lt_zero a h.1).trans (if_neg fun h => Fin.not_lt_zero a h.1).symm

/-- **The pairs are not all combinations.**  Over an isolated point with no other strata there is
at most one pair into the natural numbers, though the arrows out of the unit are the `0 ≤ b`:
the target of the arrow must be the value at the link, the unit. -/
theorem subsingleton_pairs_noRegular :
    Subsingleton ((noRegular.pairs (orderedGamma (Multiplicative ℕ))) _⦋0⦌) := by
  have hV : HasLevels natArrows _ := fun _ => rfl
  have hZ := subsingleton_functors_noRegular
  refine ⟨fun p q => pair_ext_discrete hV (hZ.elim _ _) fun x => ?_⟩
  have key : ∀ p : (noRegular.pairs natArrows) _⦋0⦌,
      (arrowCell natArrows noRegular.coneDirection).app _
        ((arrowPart noRegular natArrows x).app _ p) = natArrow 0 0 le_rfl := fun p => by
    obtain ⟨h₁, -⟩ := (exists_pair_discrete_iff hV _ fun x =>
      (arrowCell natArrows noRegular.coneDirection).app _
        ((arrowPart noRegular natArrows x).app _ p)).1 ⟨p, rfl, fun _ => rfl⟩ x
    have h₂ := PairsFacts.map_zero_target_pairArrow noRegular hV x (fun _ => rfl) p
    have hs := h₁ (fun _ => SimplexCategory.const _ _ 0 :
      zeroIndex 1 ⟶ morphismIndex 1 ((0 : Fin 1).val + 1)) (Or.inr fun _ => rfl)
    refine OrderHom.ext _ _ (funext fun t => ?_)
    have e0 : ∀ u : Fin 2, (show Fin 2 →o MonoidChain (Multiplicative ℕ) 1 from natArrow 0 0 le_rfl) u =
        chain 0 := fun u => by
      show (if u = 0 then chain 0 else chain 0) = chain 0
      exact ite_self _
    refine Eq.trans ?_ (e0 t).symm
    induction t using Fin.cases with
    | zero =>
      exact (congrArg (fun c : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => c 0) hs).symm.trans
        (push_zero _)
    | succ u =>
      have hu : (u : ℕ) = 0 := Nat.lt_one_iff.1 u.isLt
      have h1 : (targetHom noRegular.coneDirection 0).toOrderHom 0 = Fin.succ u :=
        Fin.ext ((targetHom_self_val (0 : Fin 1) 0).trans (by rw [Fin.val_succ, hu]))
      have h3 := congrArg (fun c : Fin 1 →o MonoidChain (Multiplicative ℕ) 1 => c 0) h₂
      rw [← h1]
      exact h3.symm.trans (push_zero _)
  exact (key p).trans (key q).symm

end CobordismSingularities.EvaluationSanity
