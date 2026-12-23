/-
The looped target read between the empty legs of a cut.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutValue
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.Target
import Canon.Lemmas.HigherCat.LoopDelooping

/-!
# Cuts in the closed cells of the target

A commuting square from `u : U ⟶ X` to `u' : U' ⟶ X'` maps the arrows of `X` at the image of an
object of `U` to those of `X'` with both ends in `U'`, and the identity there lies on the leg of
the objects of the arrows of `U'`: the empty slices.  Applied to the resolution of a target, the
arrows between two empty legs are the closed cells of dimension two and the bimodule functors
read between them are the looped target, so a cut cell with empty outer slices has the value of
`FusionFieldTheory.Handles.exists_cutIso` in the looped target.

## Main definitions

* `FusionFieldTheory.Handles.relArrow`: the arrow under an arrow with both ends in the source.

## Main results

* `FusionFieldTheory.Handles.exists_emptyLeg_of_eq`: the empty leg of a square, with the
  comparison of twofold loops and closed cells.
* `FusionFieldTheory.Handles.relLooping_two`: closed cells of dimension two as arrows between
  empty legs.
* `FusionFieldTheory.Handles.exists_emptyLeg`: the arrows between empty legs of the resolution are
  read by the looped target.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat

section Generic

variable {n : ℕ}

/-- Closed cells of dimension one are the arrows with both ends in the source. -/
theorem relLooping_one {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) :
    relLooping 1 (n := n) u = relHom u :=
  rfl

/-- The arrows with both ends in the source are those on the legs of its objects. -/
theorem relHom_eq_legsHom {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) :
    relHom u = legsHom ((curryMap u).app (op ⦋0⦌)) ((curryMap u).app (op ⦋0⦌)) :=
  rfl

/-- The arrow under an arrow with both ends in the source. -/
def relArrow {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) :
    relHom u ⟶ X.curry _⦋1⦌ :=
  hoPullbackFunctor.fst X.ends ((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌))

/-- One step of the closed cells. -/
theorem relLooping_succ (k : ℕ) {U X : NUpleSimplicialSpace.{w} (n + (k + 1))} (u : U ⟶ X) :
    relLooping (k + 1) (n := n) u = relLooping k (n := n) (relUnit (n := n + k) u) :=
  rfl

/-- The map of closed cells of dimension one of a square. -/
theorem heq_relLoopingMap_one {U X U' X' : NUpleSimplicialSpace.{w} (n + 1)} {u : U ⟶ X}
    {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap 1 (n := n) a b h) (relHomMap a b h) :=
  HEq.rfl

/-- One step of the map of closed cells of a square. -/
theorem heq_relLoopingMap_succ (k : ℕ) {U X U' X' : NUpleSimplicialSpace.{w} (n + (k + 1))}
    {u : U ⟶ X} {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    HEq (relLoopingMap (k + 1) (n := n) a b h)
      (relLoopingMap k (n := n) ((curryMap (n := n + k) a).app (op ⦋1⦌))
        (relHomMap (n := n + k) a b h) (relUnit_comp_relHomMap (n := n + k) a b h)) :=
  HEq.rfl

/-- A loop as a closed cell of dimension one. -/
theorem heq_loopToRel_one {U X : NUpleSimplicialSpace.{w} (n + 1)} (u : U ⟶ X) (e : U.Obj) :
    HEq (loopToRel 1 (n := n) u e) (homSpaceToRelHom u e e) :=
  heq_of_eq (Category.comp_id _)

/-- One step of the comparison of loops with closed cells. -/
theorem heq_loopToRel_succ (k : ℕ) {U X : NUpleSimplicialSpace.{w} (n + (k + 1))} (u : U ⟶ X)
    (e : U.Obj) : HEq (loopToRel (k + 1) (n := n) u e)
      (iteratedLoopingMap k (homSpaceToRelHom (n := n + k) u e e)
          (objMap_homSpaceToRelHom_idHom (n := n + k) u e) ≫
        loopToRel k (n := n) (relUnit (n := n + k) u) (idArrow (n := n + k) U e)) :=
  HEq.rfl

/-- Equal composites of equal maps. -/
theorem heq_comp {C : Type*} [Category* C] {x y z y' z' : C} {f : x ⟶ y} {f' : x ⟶ y'}
    {g : y ⟶ z} {g' : y' ⟶ z'} (hy : y = y') (hz : z = z') (hf : HEq f f') (hg : HEq g g') :
    HEq (f ≫ g) (f' ≫ g') := by
  subst hy hz hf hg
  rfl

variable {X₀ U X U' X' : NUpleSimplicialSpace.{w} (n + 1)} {u : U ⟶ X} {u' : U' ⟶ X'}
  (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e : U.Obj) (f : X₀ ⟶ X) {x : X₀.Obj}
  (hf : objMap f x = objMap u e)

include h hf in
/-- An object whose image comes from the source lies, after a square, on the leg of the new
source. -/
theorem objPoint_comp_curryMap_of_square :
    U'.objPoint (objMap a e) ≫ (curryMap u').app (op ⦋0⦌) =
      X₀.objPoint x ≫ (curryMap (f ≫ b)).app (op ⦋0⦌) := by
  rw [objPoint_comp_curryMap, objPoint_comp_curryMap]
  exact congrArg _ ((congrArg (fun t => objMap t e) h).symm.trans (congrArg (objMap b) hf).symm)

/-- Between legs of the source the comparison is the map of arrows followed by that of arrows with
both ends in the source. -/
theorem toLegsHom_of_square :
    toLegsHom (f ≫ b) (objPoint_comp_curryMap_of_square a b h e f hf)
        (objPoint_comp_curryMap_of_square a b h e f hf) =
      (homSpaceMapOfEq f hf hf ≫ homSpaceToRelHom u e e) ≫ relHomMap a b h := by
  dsimp only [toLegsHom, homSpaceMapOfEq, homSpaceToRelHom, relHomMap]
  refine Eq.trans ?_ (congrArg (· ≫ _) (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · simp [curryMap_comp]
  · ext : 1 <;> simp [objPoint_comp_curryMap]
  · simp [curryMap_comp, tensorHom_comp_tensorHom]

end Generic

/-- A loop of dimension one is an arrow between two equal objects. -/
theorem heq_iteratedLoopingMap_one {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)} (f : X ⟶ Y)
    {x : X.Obj} {y : Y.Obj} (h : objMap f x = y) :
    HEq (iteratedLoopingMap 1 (n := n) f h) (homSpaceMapOfEq f h h) :=
  HEq.rfl

/-- A loop of dimension one lies in the space of arrows. -/
theorem iteratedLooping_one {n : ℕ} (X : NUpleSimplicialSpace.{w} (n + 1)) (x : X.Obj) :
    iteratedLooping 1 (n := n) X x = X.homSpace x x :=
  rfl

section TwoSteps

variable {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (n + 1 + 1)} {u : U ⟶ X} {u' : U' ⟶ X'}
  (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e : U.Obj)
  (f : X.homSpace (objMap u e) (objMap u e) ⟶ relHom u)
  (hf : objMap f (X.idHom (objMap u e)) = objMap (relUnit u) (U.idArrow e))

/-- Between empty legs the comparison is two steps of the closed cells. -/
theorem heq_toLegsHom_emptyLeg :
    HEq
      (toLegsHom (f ≫ relHomMap a b h)
        (objPoint_comp_curryMap_of_square ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
          (relUnit_comp_relHomMap a b h) (U.idArrow e) f hf)
        (objPoint_comp_curryMap_of_square ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
          (relUnit_comp_relHomMap a b h) (U.idArrow e) f hf))
      ((iteratedLoopingMap 1 (n := n) f hf ≫ loopToRel 1 (n := n) (relUnit u) (U.idArrow e)) ≫
        relLoopingMap 1 (n := n) ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
          (relUnit_comp_relHomMap a b h)) := by
  refine (heq_of_eq (toLegsHom_of_square ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
    (relUnit_comp_relHomMap a b h) (U.idArrow e) f hf)).trans ?_
  exact heq_comp (relLooping_one _).symm (relLooping_one _).symm
    (heq_comp (iteratedLooping_one _ _).symm (relLooping_one _).symm
      (heq_iteratedLoopingMap_one f hf).symm (heq_loopToRel_one _ _).symm)
    (heq_relLoopingMap_one _ _ _).symm

end TwoSteps

/-- The iterated identity of the objects of the source lies on the leg of the empty slices, by a
weak equivalence, and between empty legs this comparison is that of the twofold loops with the
closed cells.  The arrow under a point of the comparison is the image of that of the point, and the
empty leg is the image of the identity arrow of the object. -/
theorem exists_emptyLeg_of_eq {n : ℕ} {U X U' X' : NUpleSimplicialSpace.{w} (n + 1 + 1)}
    (u : U ⟶ X) (u' : U' ⟶ X') (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') (e : U.Obj)
    {x : X.Obj} (hx : x = objMap u e) {φ : (X.homSpace x x).Obj} (hφ : φ = X.idHom x)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M))) (kU' : ∀ M, SSet.KanComplex (U'.obj M))
    (kX' : ∀ M, SSet.KanComplex (X'.obj M)) (ha : ∀ M, IsWeakEquivalence (a.app M))
    (hb : ∀ M, IsWeakEquivalence (b.app M)) :
    ∃ (Φ : X.homSpace x x ⟶ relHom u')
      (c : (Functor.const _).obj Δ[0] ⟶ (U'.curry _⦋1⦌).curry _⦋0⦌)
      (hc : c ≫ (curryMap (relUnit u')).app (op ⦋0⦌) =
          (X.homSpace x x).objPoint φ ≫ (curryMap Φ).app (op ⦋0⦌)),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
      Φ ≫ relArrow u' =
        TCPresentation.homSpaceArrow X x x ≫ (curryMap b).app (op ⦋1⦌) ∧
      HEq (toLegsHom Φ hc hc)
        (loopToRel (1 + 1) (n := n) u e ≫ relLoopingMap (1 + 1) (n := n) a b h) ∧
      c = (U'.curry _⦋1⦌).objPoint (objMap ((curryMap a).app (op ⦋1⦌)) (U.idArrow e)) := by
  subst hx hφ
  refine ⟨homSpaceToRelHom u e e ≫ relHomMap a b h, _,
    objPoint_comp_curryMap_of_square ((curryMap a).app (op ⦋1⦌)) (relHomMap a b h)
      (relUnit_comp_relHomMap a b h) (U.idArrow e) (homSpaceToRelHom u e e)
      (objMap_homSpaceToRelHom_idHom u e), fun K => ?_, ?_, ?_, rfl⟩
  · exact (isWeakEquivalence_homSpaceToRelHom_app u e e kU kX cU K).comp
      (isWeakEquivalence_relHomMap_app a b h kU kX kU' kX' ha hb K)
  · dsimp only [homSpaceToRelHom, relHomMap, relArrow]
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (hoPullbackFunctor.map_fst ..)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (curryMap b).app (op ⦋1⦌)) ?_)
    exact (hoPullbackFunctor.map_fst ..).trans (Category.comp_id _)
  · exact (heq_toLegsHom_emptyLeg a b h e _ (objMap_homSpaceToRelHom_idHom u e)).trans
      (heq_comp (relLooping_succ 1 u).symm (relLooping_succ 1 u').symm
        (heq_loopToRel_succ 1 u e).symm (heq_relLoopingMap_succ 1 a b h).symm)

/-- Closed cells of dimension two are the arrows between two empty legs. -/
theorem relLooping_two {n : ℕ} {U X : NUpleSimplicialSpace.{w} (n + 1 + 1)} (u : U ⟶ X) :
    relLooping (1 + 1) (n := n) u = legsHom ((curryMap (relUnit u)).app (op ⦋0⦌))
      ((curryMap (relUnit u)).app (op ⦋0⦌)) :=
  (relLooping_succ 1 u).trans ((relLooping_one (relUnit u)).trans (relHom_eq_legsHom _))

/-- A reading through a map equal to another, up to equalities of its ends. -/
theorem comp_hoCat_map_eq_of_heq {C : Type*} [Category* C]
    {V V' W W' : NUpleSimplicialSpace.{w} 1} (F : C ⥤ hoCat V) (t : V ⟶ W) (g : V' ⟶ W')
    (q : V = V') (p : W' = W) (h : HEq t g) :
    F ⋙ hoCat.map t = (F ⋙ hoCat.map (eqToHom q ≫ g)) ⋙ hoCat.map (eqToHom p) := by
  subst q p
  cases h
  simp [hoCat.map_id, Functor.comp_id]

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  {e : (A.obj (0 : ℕ)).Obj}

/-- **The empty legs of the resolution**: the 1-morphisms of vector spaces are mapped to the
closed cells of dimension one by a weak equivalence carrying the regular bimodule category to the
empty leg and squares to their images, and the bimodule functors read between two empty legs are
the looped target.  The empty leg is the image of the identity arrow of the base object. -/
theorem exists_emptyLeg (P : TCPresentation k A) (hP : P.IsStrictAtUnit e) :
    ∃ (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k)) (P.obj (FinTensorCat.vect k)) ⟶
        relHom ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ))))
      (c : (Functor.const _).obj Δ[0] ⟶
        (((symmMonoidalFun.resolution A).obj (0 : ℕ)).curry _⦋1⦌).curry _⦋0⦌)
      (hc : c ≫ (curryMap (relUnit ((symmMonoidalFun.resolution A).map
              (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌) =
          (oneHom (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
              (P.obj (FinTensorCat.vect k))).objPoint
            (P.one (FinBimodCat.regular (FinTensorCat.vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
      (p : closedCells 2 (n := 1) (symmMonoidalFun.resolution (n := 3) A) =
        legsHom ((curryMap (relUnit ((symmMonoidalFun.resolution A).map
            (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))
          ((curryMap (relUnit ((symmMonoidalFun.resolution A).map
            (SegalGamma.unitHom (1 : ℕ))))).app (op ⦋0⦌))),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
      Φ ≫ relArrow ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ))) =
        TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj (FinTensorCat.vect k))
          (P.obj (FinTensorCat.vect k)) ≫
          (curryMap ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))).app (op ⦋1⦌) ∧
      legsLabel P Φ hc hc = loopedTarget P hP ⋙ hoCat.map (eqToHom p) ∧
      c = (((symmMonoidalFun.resolution A).obj (0 : ℕ)).curry _⦋1⦌).objPoint
        (objMap ((curryMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ))).app (op ⦋1⦌))
          ((A.obj (0 : ℕ)).idArrow e)) := by
  obtain ⟨Φ, c, hc, hΦ, hcell, h, hce⟩ := exists_emptyLeg_of_eq (n := 1)
    (A.map (SegalGamma.unitHom (1 : ℕ)))
    ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ)))
    ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ))
    ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
    ((symmMonoidalFun.resolutionUnit A).naturality _) e hP.1 hP.2.1
    (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    (fun M => (P.monoidal.1.1 _).1.kanComplex_obj 0 M.unop)
    P.monoidal.1.isWeakEquivalence_toUnit_obj_zero (fun _ => inferInstance)
    (fun _ => inferInstance)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
    (fun _ => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ _)
  refine ⟨Φ, c, hc,
    relLooping_two (n := 1) ((symmMonoidalFun.resolution A).map (SegalGamma.unitHom (1 : ℕ))),
    hΦ, hcell, ?_, hce⟩
  exact comp_hoCat_map_eq_of_heq (threeFunctor P (FinBimodCat.regular (FinTensorCat.vect k))
      (FinBimodCat.regular (FinTensorCat.vect k))) (toLegsHom Φ hc hc) (loopToResolution A e)
    (twoHom_unit P hP) _ h

end FusionFieldTheory.Handles
