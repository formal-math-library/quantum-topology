import Canon.Bordism.Higher.Framed.Sanity
import Canon.HigherCat.ClosedCellsValue.Sanity
import Canon.HigherCat.LoopGamma.Sanity
import Canon.HigherFusion.GappedBoundary.DiscLoop.Sanity
import Canon.HigherFusion.GappedBoundary.FramedCircle.Sanity
import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.Bordism.Higher.ReplaceEntry
import Canon.Lemmas.HigherFusion.GappedBoundary.CircleBordism
import Canon.Lemmas.HigherFusion.GappedBoundary.CirclePair
import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyLoop
import Canon.Lemmas.HigherFusion.GappedBoundary.ResolutionInjective

/-!
# Checks for the truncation of fully extended theories

* The truncation of a theory given by a natural transformation `a` is the map of loopings of `a`
  followed by the map to the resolution.
* Its value at a closed 1-morphism is, as a closed cell of the resolution, the value of the
  theory there, and the cell under it lies in the component of the image of the value of the
  theory on the cell.
* The same holds for its values at the surfaces and the bordisms of dimension three, the cells of
  every multi-index.
* The target is equivalent to the looping of the target of the theory at any unit.
* The bordisms of dimensions one to three have the two framed circles as different objects, and
  the truncation of the identity theory of the framed bordisms tells them apart.
* The framing belongs to the objects: the two circles have the same points, so they lie beside the
  same bordisms, and yet no surface joins them.
* Their 1-morphisms are surfaces: the disc is one from the empty 1-manifold to the bounding
  circle, which is another object.
* Their 2-morphisms are kept: one with two different ends exists.
* Both directions are read upwards, from the lower cut to the higher one, and the cuts themselves
  do not matter: the empty 1-manifold cut at another height is an equivalent object.
* The monoidal product of the bordisms of dimensions one to three is disjoint union.
* Truncation respects composition with a map of targets.
* A computed example: on the natural numbers regarded as a symmetric monoidal category with one
  object, the truncations of the identity and of the doubling take different values; regarded as a
  symmetric monoidal 2-category with one 1-morphism, they are kept apart by the truncation of the
  identity though all of them have the same ends.
-/

namespace HigherFusion.TruncationSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord

universe u

variable {n : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The value of a truncation at an object is the image under the map of loopings of the strict
model. -/
theorem evalObj_truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj)
    (x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj (truncationTarget e Z) x).app (op ⦋0⦌) (truncation e Z) =
      objMap ((loopGammaMap 1 (symmMonoidalFun.strictify Z) rfl).app (1 : ℕ)) x := by
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-- The value of a truncation at a morphism of any degree, a cell of multi-index `k`, is its image
under the map of loopings of the strict model. -/
theorem evalAt_truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (x : (((loopGamma 1 F e).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt (truncationTarget e Z) k x).app (op ⦋0⦌) (truncation e Z) =
      (((loopGammaMap 1 (symmMonoidalFun.strictify Z) rfl).app (1 : ℕ)).app k).app (op ⦋0⦌) x :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-- The truncation of the theory of a natural transformation `a` is the theory of the map of
loopings of `a` followed by the map to the resolution. -/
theorem truncation_ofNatTrans (a : F ⟶ A) (e : (F.obj (0 : ℕ)).Obj) :
    ∃ h, truncation e (symmMonoidalFun.ofNatTrans a) =
      symmMonoidalFun.ofNatTrans
        (loopGammaMap 1 (a ≫ symmMonoidalFun.resolutionUnit A) h) := by
  have hs := symmMonoidalFun.strictify_ofNatTrans (F := F) (A := A) a
  have key : ∀ (α : F ⟶ symmMonoidalFun.resolution A)
      (_ : symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a) = α),
      ∃ h, truncation e (symmMonoidalFun.ofNatTrans a) =
        symmMonoidalFun.ofNatTrans (loopGammaMap 1 α h) := by
    rintro α rfl
    exact ⟨rfl, rfl⟩
  exact key _ hs

/-- As a closed cell of the resolution, the value of the truncation of `Z` at an endomorphism of
the base is the value of `Z` at that closed 1-morphism. -/
theorem closedCellsValue_eq_truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj)
    (x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj) :
    objMap (symmMonoidalFun.closedCellsValue 1 Z) (objMap (closedCells.ofLoop 1 F e) x) =
      objMap (closedCells.ofLoop 1 (symmMonoidalFun.resolution A)
          (objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e))
        ((symmMonoidalFun.evalObj (truncationTarget e Z) x).app (op ⦋0⦌) (truncation e Z)) := by
  rw [evalObj_truncation]
  exact congrArg (fun t => objMap t x)
    (closedCells.ofLoop_comp_closedCellsMap 1 (symmMonoidalFun.strictify Z) rfl)

/-- The cell under the value of the truncation at a closed 1-morphism lies in the component of
the image of the value of the theory on the cell under that 1-morphism. -/
theorem π₀_mk_toCell_truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj)
    (x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj) :
    SSet.π₀.mk ((iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _
        (zeroIndex n)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalObj (truncationTarget e Z) x).app (op ⦋0⦌) (truncation e Z))) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex 1 (zeroIndex n)))).app (op ⦋0⦌)
        ((coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma
            (Fin (n + 1) → SimplexCategory)ᵒᵖ)
          (F := Functor.uncurry.obj F) (G := Functor.uncurry.obj A)
          (((1 : ℕ), op (loopIndex 1 (zeroIndex n))) : SegalGamma × _)
          ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ (zeroIndex n)).app (op ⦋0⦌) x)).app
            (op ⦋0⦌) Z)) := by
  rw [evalObj_truncation]
  have h := congrArg (fun t => t.app (op ⦋0⦌) x)
    (LoopGammaSanity.loopGammaMap_toCell (k := 1) (symmMonoidalFun.strictify Z) rfl (1 : ℕ)
      (zeroIndex n))
  exact (congrArg SSet.π₀.mk h).trans
    (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (loopIndex 1 (zeroIndex n))) _)

/-- The cell under the value of a truncation at a cell of multi-index `k` lies in the component of
the image of the value of the theory on the cell under it: surfaces and bordisms of dimension three
go to the values of the theory on them. -/
theorem π₀_mk_toCell_evalAt_truncation (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj)
    (k : Fin n → SimplexCategory) (x : (((loopGamma 1 F e).obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    SSet.π₀.mk ((iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _
        k).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt (truncationTarget e Z) (op k) x).app (op ⦋0⦌) (truncation e Z))) =
      SSet.π₀.mk ((((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex 1 k))).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt A (op (loopIndex 1 k))
          ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ k).app (op ⦋0⦌) x)).app (op ⦋0⦌) Z)) := by
  rw [evalAt_truncation]
  have h := congrArg (fun t => t.app (op ⦋0⦌) x)
    (LoopGammaSanity.loopGammaMap_toCell (k := 1) (symmMonoidalFun.strictify Z) rfl (1 : ℕ) k)
  exact (congrArg SSet.π₀.mk h).trans
    (symmMonoidalFun.π₀_mk_strictify Z (1 : ℕ) (op (loopIndex 1 k)) _)

/-- The target of the truncation is the endomorphisms of the unit of the target: for a symmetric
monoidal `A` with Kan levels and any object `a` of `A⟨0⟩` it is joined to the looping of `A` at
`a` by levelwise weak homotopy equivalences. -/
theorem exists_truncationTarget_equiv
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) (a : (A.obj (0 : ℕ)).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
      (f : loopGamma 1 A a ⟶ loopGamma 1 (symmMonoidalFun.resolution A)
        (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) a))
      (p : B ⟶ loopGamma 1 (symmMonoidalFun.resolution A)
        (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) a))
      (q : B ⟶ truncationTarget e Z),
      (∀ m K, IsWeakEquivalence ((f.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((q.app m).app K) := by
  have c := symmMonoidalFun.isWeakEquivalence_toUnit_resolution_obj_zero_obj A cA
  obtain ⟨B, p, q, hp, hq⟩ := LoopGammaSanity.exists_loopGamma_span_of_π₀_mk_eq
    (A := symmMonoidalFun.resolution A) (k := 1)
    (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
    (e := objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) a)
    (e' := objMap ((symmMonoidalFun.strictify Z).app (0 : ℕ)) e)
    (π₀_mk_eq_of_isWeakEquivalence_toUnit (c _) _ _)
  exact ⟨B, loopGammaMap 1 (symmMonoidalFun.resolutionUnit A) rfl, p, q,
    fun m K => LoopGammaSanity.isWeakEquivalence_loopGammaMap (k := 1)
      (symmMonoidalFun.resolutionUnit A) rfl kA
      (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
      (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) m K, hp, hq⟩

/-- The values of the truncation are endomorphisms of the unit `a` of the target: along levelwise
weak homotopy equivalences the component of each value comes from the looping of `A` at `a`. -/
theorem exists_truncation_value_equiv
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence
      (CartesianMonoidalCategory.toUnit ((A.obj (0 : ℕ)).obj M)))
    (e : (F.obj (0 : ℕ)).Obj) (Z : (symmMonoidalFun F A).Obj) (a : (A.obj (0 : ℕ)).Obj) :
    ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
      (f : loopGamma 1 A a ⟶ loopGamma 1 (symmMonoidalFun.resolution A)
        (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) a))
      (p : B ⟶ loopGamma 1 (symmMonoidalFun.resolution A)
        (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) a))
      (q : B ⟶ truncationTarget e Z),
      (∀ m K, IsWeakEquivalence ((f.app m).app K)) ∧
        (∀ m K, IsWeakEquivalence ((p.app m).app K)) ∧
          (∀ m K, IsWeakEquivalence ((q.app m).app K)) ∧
            ∀ x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj,
              ∃ (b : (B.obj (1 : ℕ)).Obj) (y : ((loopGamma 1 A a).obj (1 : ℕ)).Obj),
                SSet.π₀.mk (objMap (p.app (1 : ℕ)) b) = SSet.π₀.mk (objMap (f.app (1 : ℕ)) y) ∧
                SSet.π₀.mk (objMap (q.app (1 : ℕ)) b) = SSet.π₀.mk
                  ((symmMonoidalFun.evalObj (truncationTarget e Z) x).app (op ⦋0⦌)
                    (truncation e Z)) := by
  obtain ⟨B, f, p, q, hf, hp, hq⟩ := exists_truncationTarget_equiv kA cA e Z a
  refine ⟨B, f, p, q, hf, hp, hq, fun x => ?_⟩
  obtain ⟨b', hb⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hq (1 : ℕ) (op (zeroIndex n)))).2
    (SSet.π₀.mk ((symmMonoidalFun.evalObj (truncationTarget e Z) x).app (op ⦋0⦌)
      (truncation e Z)))
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b'
  obtain ⟨y', hy⟩ := (IsWeakEquivalence.bijective_mapπ₀ (hf (1 : ℕ) (op (zeroIndex n)))).2
    (SSet.π₀.mk (objMap (p.app (1 : ℕ)) b))
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y'
  rw [SSet.mapπ₀_mk] at hb hy
  exact ⟨b, y, hy.symm, hb⟩

/-- The bordisms of dimensions one to three have the empty 1-manifold as an object, and its cell
is the degenerate, empty, bordism. -/
theorem nonempty_framedBordLoop_obj (m : SegalGamma) :
    Nonempty ((framedBordLoop.{u}).obj m).Obj :=
  ⟨(framedBordThree.{u}.obj m).idHom (gammaBase framedBordThree.{u} emptyBordBase m)⟩

/-- The cell under the value of the truncation of the theory of a natural transformation `a` is
the image in the resolution of the value of `a` on the cell under the closed 1-morphism. -/
theorem toCell_truncation_ofNatTrans (a : F ⟶ A) (e : (F.obj (0 : ℕ)).Obj)
    (x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj) :
    (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _
        (zeroIndex n)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalObj (truncationTarget e (symmMonoidalFun.ofNatTrans a)) x).app
          (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans a))) =
      (((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app
          (op (loopIndex 1 (zeroIndex n)))).app (op ⦋0⦌)
        (((a.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex n)))).app (op ⦋0⦌)
          ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ (zeroIndex n)).app (op ⦋0⦌) x)) := by
  rw [evalObj_truncation]
  have key : ∀ (α : F ⟶ symmMonoidalFun.resolution A)
      (hα : symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a) = α),
      (((symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a)).app (1 : ℕ)).app
          (op (loopIndex 1 (zeroIndex n)))).app (op ⦋0⦌)
        ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ (zeroIndex n)).app (op ⦋0⦌) x) =
      ((α.app (1 : ℕ)).app (op (loopIndex 1 (zeroIndex n)))).app (op ⦋0⦌)
        ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ (zeroIndex n)).app (op ⦋0⦌) x) := by
    rintro α rfl
    rfl
  exact (congrArg (fun t => t.app (op ⦋0⦌) x)
    (LoopGammaSanity.loopGammaMap_toCell (k := 1)
      (symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a)) rfl (1 : ℕ) (zeroIndex n))).trans
    (key _ (symmMonoidalFun.strictify_ofNatTrans a))

/-- The bordisms of dimensions one to three have two objects whose cells are the bounding and the
non-bounding circle; they are different. -/
theorem exists_framedBordLoop_circles :
    ∃ x y : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj,
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) x =
        ULift.up boundingCircle ∧
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) y =
        ULift.up nonBoundingCircle ∧ x ≠ y :=
  ⟨_, _, FramedCircleSanity.toCell_boundingCircleLoop,
    FramedCircleSanity.toCell_nonBoundingCircleLoop,
    FramedCircleSanity.boundingCircleLoop_ne_nonBoundingCircleLoop⟩

/-- The bordisms of dimensions one to three have more than one object. -/
theorem exists_ne_framedBordLoop : ∃ x y : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj, x ≠ y :=
  ⟨_, _, FramedCircleSanity.boundingCircleLoop_ne_nonBoundingCircleLoop⟩

/-- Two bordisms lie side by side: they are the entries of a pair of disjoint bordisms. -/
def LieBeside {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    (p q : (((framedBordThree.{u}).obj (1 : ℕ)).obj K) _⦋0⦌) : Prop :=
  ∃ z : (((framedBordThree.{u}).obj (2 : ℕ)).obj K) _⦋0⦌,
    (((framedBordThree.{u}).map (SegalGamma.segalMorphism 2 0)).app K).app (op ⦋0⦌) z = p ∧
      (((framedBordThree.{u}).map (SegalGamma.segalMorphism 2 1)).app K).app (op ⦋0⦌) z = q

/-- Whether a framed bordism lies beside another one depends on its points alone. -/
theorem lieBeside_of_support_eq {K : (Fin 3 → SimplexCategory)ᵒᵖ}
    {p p' q : (((framedBordThree.{u}).obj (1 : ℕ)).obj K) _⦋0⦌} (hI : p.down.1.1 = p'.down.1.1)
    (hs : GraphInf.support _ _ (p.down.1.2 0) = GraphInf.support _ _ (p'.down.1.2 0))
    (h : LieBeside p q) : LieBeside p' q := by
  obtain ⟨z, rfl, rfl⟩ := h
  have h0 := FramedSanity.map_segalMorphism z.down 0
  obtain ⟨z', hz'⟩ := StableStrTuple.exists_replace z.down 0 p'.down (hI.symm.trans h0.1)
    (hs.symm.trans (congrArg _ h0.2))
  have hI' : z'.1.1 = z.down.1.1 := (Prod.ext_iff.1 hz').1
  have hG' : ∀ β, z'.1.2 β = Function.update z.down.1.2 0 (p'.down.1.2 0) β :=
    congrFun (Prod.ext_iff.1 hz').2
  have h0' := FramedSanity.map_segalMorphism (K := K) (L := op ⦋0⦌) (n := 3) (d := 3) z' 0
  have h1' := FramedSanity.map_segalMorphism (K := K) (L := op ⦋0⦌) (n := 3) (d := 3) z' 1
  have h1 := FramedSanity.map_segalMorphism z.down 1
  refine ⟨ULift.up z', ULift.down_injective (Subtype.ext (Prod.ext ?_ (funext fun β => ?_))),
    ULift.down_injective (Subtype.ext (Prod.ext ?_ (funext fun β => ?_)))⟩
  · exact h0'.1.trans (hI'.trans (h0.1.symm.trans hI))
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h0'.2.trans ((hG' 0).trans (Function.update_self ..))
  · exact h1'.1.trans (hI'.trans h1.1.symm)
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact h1'.2.trans ((hG' 1).trans ((Function.update_of_ne (by decide) ..).trans h1.2.symm))

/-- The bounding and the non-bounding circle lie beside the same bordisms. -/
theorem lieBeside_circles_iff (q) :
    LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          boundingCircleLoop) q ↔
      LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          nonBoundingCircleLoop) q := by
  have hI : boundingCircle.1.1 = nonBoundingCircle.1.1 :=
    (rfl : boundingCircle.1.1 = circleIntervals).trans
      (rfl : circleIntervals = nonBoundingCircle.1.1)
  rw [FramedCircleSanity.toCell_boundingCircleLoop, FramedCircleSanity.toCell_nonBoundingCircleLoop]
  exact ⟨lieBeside_of_support_eq hI FramedCircleSanity.support_eq,
    lieBeside_of_support_eq hI.symm FramedCircleSanity.support_eq.symm⟩

/-- A closed 1-manifold is more than its set of points: two different ones lie beside the same
bordisms. -/
theorem exists_framedBordLoop_lieBeside_iff :
    ∃ x y : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj,
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) x ≠
        (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) y ∧
      ∀ q, LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) x) q ↔
        LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) y) q :=
  ⟨boundingCircleLoop, nonBoundingCircleLoop, fun h =>
    FramedCircleSanity.boundingCircle_ne_nonBoundingCircle
      (ULift.up_injective (FramedCircleSanity.toCell_boundingCircleLoop.symm.trans
        (h.trans FramedCircleSanity.toCell_nonBoundingCircleLoop))), lieBeside_circles_iff⟩

/-- The framing decides about the surfaces: the two circles lie beside the same bordisms, so they
have the same points, and yet no surface joins them and they are not equivalent. -/
theorem exists_framedBordLoop_not_isEquivalentObj :
    ∃ x y : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj,
      (∀ q, LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) x) q ↔
        LieBeside ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) y) q) ∧
      IsEmpty (((framedBordLoop.{u}).obj (1 : ℕ)).homSpace x y).Obj ∧
      IsEmpty (((framedBordLoop.{u}).obj (1 : ℕ)).homSpace y x).Obj ∧
      ¬ IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ)) x y :=
  ⟨boundingCircleLoop, nonBoundingCircleLoop, lieBeside_circles_iff,
    isEmpty_homSpace_boundingCircleLoop, isEmpty_homSpace_nonBoundingCircleLoop,
    not_isEquivalentObj_boundingCircleLoop⟩

/-- An invariant of the framing: closed framed 1-manifolds have a sign, multiplicative in disjoint
unions, which is `1` on the bounding circle and `-1` on the non-bounding one. -/
theorem exists_framedBordLoop_sign :
    ∃ σ : framedBordLoop.{u} ⟶ (gammaConst 2).obj (AddCommMonCat.of (ULift.{u} (Additive ℤˣ))),
      objMap (σ.app (1 : ℕ)) boundingCircleLoop =
          gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul 1)) ∧
        objMap (σ.app (1 : ℕ)) nonBoundingCircleLoop =
          gammaConst.ofElement 2 _ (ULift.up (Additive.ofMul (-1))) :=
  ⟨frameSign, frameSign_boundingCircleLoop, frameSign_nonBoundingCircleLoop⟩

/-- The 1-morphisms are bordisms of dimension two: the disc is one, its target is the bounding
circle, its source is equivalent to the empty 1-manifold, and source and target differ. -/
theorem exists_framedBordLoop_disc :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      (((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w =
        boundingCircleLoop ∧
      IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ))
        ((((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w)
        (objMap ((framedBordLoop.{u}).map (SegalGamma.unitHom (1 : ℕ)))
          (((framedBordThree.{u}).obj (0 : ℕ)).idHom
            (gammaBase framedBordThree.{u} emptyBordBase (0 : ℕ)))) ∧
      (((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w ≠
        (((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w := by
  refine ⟨boundingDiscLoop, DiscLoopSanity.target_boundingDiscLoop,
    DiscLoopSanity.source_boundingDiscLoop, fun h => ?_⟩
  rw [DiscLoopSanity.source_boundingDiscLoop_eq, DiscLoopSanity.target_boundingDiscLoop] at h
  have h' : DiscLoopSanity.discSource = boundingCircle := ULift.up_injective
    ((toCell_loopOfEmptyEnds _ _).symm.trans ((congrArg ((iteratedLooping.toCell 1 _ _
      (zeroIndex 2)).app (op ⦋0⦌)) h).trans FramedCircleSanity.toCell_boundingCircleLoop))
  have he := congrArg (fun c => c.1.2 0) h'
  exact FramedCircleSanity.nonempty_circles.1.ne_empty
    (he.symm.trans (congrFun DiscLoopSanity.discSource_eq_empty 0))

/-- Emptying the only entry of the bounding circle changes it. -/
theorem collapse_boundingCircleLoop_ne :
    objMap ((framedBordLoop.{u}).map SegalGamma.collapse) boundingCircleLoop ≠
      boundingCircleLoop := fun h => by
  have h' := (toCell_map_framedBordLoop SegalGamma.collapse boundingCircleLoop.{u}).symm.trans
    ((congrArg ((iteratedLooping.toCell 1 _ _ (zeroIndex 2)).app (op ⦋0⦌)) h).trans
      FramedCircleSanity.toCell_boundingCircleLoop)
  rw [FramedCircleSanity.toCell_boundingCircleLoop] at h'
  have he := congrArg (fun c => (ULift.down c).1.2 0) h'
  refine FramedCircleSanity.nonempty_circles.1.ne_empty (he.symm.trans ?_)
  exact Set.iUnion_eq_empty.2 fun β => Set.iUnion_eq_empty.2 fun hβ =>
    absurd hβ.symm (Fin.succ_ne_zero _)

/-- A closed 1-manifold with a framing of rank three other than the empty one exists. -/
theorem exists_framedBordLoop_collapse_ne :
    ∃ x : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj,
      objMap ((framedBordLoop.{u}).map SegalGamma.collapse) x ≠ x :=
  ⟨_, collapse_boundingCircleLoop_ne⟩

/-- The first direction of the 2-category is that of the surfaces: the disc leads from an empty
1-manifold to one that is not empty. -/
theorem exists_framedBordLoop_filling :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap ((framedBordLoop.{u}).map SegalGamma.collapse)
          ((((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w) =
        (((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w ∧
      objMap ((framedBordLoop.{u}).map SegalGamma.collapse)
          ((((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w) ≠
        (((framedBordLoop.{u}).obj (1 : ℕ)).map (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w := by
  refine ⟨boundingDiscLoop, ?_, ?_⟩
  · rw [DiscLoopSanity.source_boundingDiscLoop_eq]
    refine (map_framedBordLoop_eq_of_empty SegalGamma.collapse (𝟙 _) _ fun β => ?_).trans
      (congrArg (fun t => objMap t _) ((framedBordLoop.{u}).map_id _))
    exact (congrArg (fun t => t.down.1.2 β) (toCell_loopOfEmptyEnds _ _)).trans
      (congrFun DiscLoopSanity.discSource_eq_empty β)
  · rw [DiscLoopSanity.target_boundingDiscLoop]
    exact collapse_boundingCircleLoop_ne

/-- The height at which a closed 1-manifold is cut in the direction `i`: the lower end of its
interval there. -/
noncomputable def cutHeight (i : Fin 3) (x : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj) : ℝ :=
  (((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
    (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌) x).down.1.1
      i).a 0 (ExtSimplex.vertex 0)

/-- Surfaces are read upwards in the second direction: the source of the disc is cut at a lower
height than its target. -/
theorem exists_framedBordLoop_cutHeight_lt :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      cutHeight 1 ((((framedBordLoop.{u}).obj (1 : ℕ)).map
          (DiscLoopSanity.endOf 0).op).app (op ⦋0⦌) w) <
        cutHeight 1 ((((framedBordLoop.{u}).obj (1 : ℕ)).map
          (DiscLoopSanity.endOf 1).op).app (op ⦋0⦌) w) := by
  refine ⟨boundingDiscLoop, ?_⟩
  rw [DiscLoopSanity.source_boundingDiscLoop_eq, DiscLoopSanity.target_boundingDiscLoop]
  unfold cutHeight
  rw [FramedCircleSanity.toCell_boundingCircleLoop, toCell_loopOfEmptyEnds]
  exact (by norm_num : (-2 : ℝ) < 0)

/-- Where a closed 1-manifold is cut does not matter: the empty one, cut at two different heights,
gives equivalent objects. -/
theorem exists_isEquivalentObj_cutHeight_lt :
    ∃ x y : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj,
      IsEquivalentObj ((framedBordLoop.{u}).obj (1 : ℕ)) x y ∧ cutHeight 1 x < cutHeight 1 y := by
  refine ⟨_, _, DiscLoopSanity.isEquivalentObj_idHom_of_empty DiscLoopSanity.discSource
    DiscLoopSanity.hasEmptyEnds_discSource DiscLoopSanity.discSource_eq_empty, ?_⟩
  let X := (framedBordThree.{u}).obj (1 : ℕ)
  let b := gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)
  have h : (iteratedLooping.toCell 1 X b (zeroIndex 2)).app (op ⦋0⦌) (X.idHom b) =
      SSet.yonedaEquiv ((X.objPoint b).app (op (zeroIndex 2)) ≫
        (X.curry.σ 0).app (op (zeroIndex 2))) :=
    (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (hoPullback.lift_fst _)))
  unfold cutHeight
  rw [toCell_loopOfEmptyEnds, h]
  exact (by norm_num : (-2 : ℝ) < 0)

/-- Not every 1-morphism of the bordisms of dimensions one to three has the same source and
target. -/
theorem exists_framedBordLoop_morphism_ne :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).curry _⦋1⦌).Obj,
      objMap (((framedBordLoop.{u}).obj (1 : ℕ)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) w ≠
        objMap (((framedBordLoop.{u}).obj (1 : ℕ)).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) w := by
  obtain ⟨w, -, -, h⟩ := exists_framedBordLoop_disc.{u}
  refine ⟨w, fun e => h ?_⟩
  let X := (framedBordLoop.{u}).obj (1 : ℕ)
  let φ : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) := fun i => match i with
    | ⟨0, _⟩ => 𝟙 ⦋0⦌
    | ⟨1, _⟩ => 𝟙 ⦋0⦌
  have hj : ∀ j : Fin 2, (X.map (DiscLoopSanity.endOf j).op).app (op ⦋0⦌) w =
      (X.map φ.op).app (op ⦋0⦌) ((X.map ((consFunctor 1).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 1)) :
          (⦋0⦌, zeroIndex 1) ⟶ (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) w) := fun j => by
    refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋0⦌) w) (X.map_comp _ _))
    refine congrArg (fun ψ => (X.map ψ).app (op ⦋0⦌) w) (Quiver.Hom.unop_inj ?_)
    exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact (hj 0).trans ((congrArg ((X.map φ.op).app (op ⦋0⦌)) e).trans (hj 1).symm)

/-- The multi-index `(0, 1)` of the 2-morphisms between identities. -/
abbrev twoMorphismLevel : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋0⦌, fun _ => ⦋1⦌)

/-- The operator that selects the end `j` of a 2-morphism. -/
def twoEnd (j : Fin 2) : zeroIndex 2 ⟶ twoMorphismLevel :=
  Fin.cases (motive := fun i => zeroIndex 2 i ⟶ twoMorphismLevel i)
    (𝟙 ⦋0⦌) (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) fun i => i.elim0)

/-- Intervals with two different cuts in the third direction. -/
noncomputable def twoCuts :
    ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋1⦌, twoMorphismLevel)) i).len 0 :=
  fun i => match i with
  | ⟨0, _⟩ => IntSimplex.const 1 0 0 1 zero_lt_one
  | ⟨1, _⟩ => IntSimplex.const 0 0 0 1 zero_lt_one
  | ⟨2, _⟩ => IntSimplex.constPair 0 0 1 1 2 zero_lt_one one_lt_two zero_le_one one_le_two

/-- The bordisms of dimension three are read upwards in the third direction: the empty one between
two cuts has its source at the lower cut. -/
theorem exists_framedBordLoop_twoMorphism_lt :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).obj (op twoMorphismLevel)) _⦋0⦌,
      cutHeight 2 ((((framedBordLoop.{u}).obj (1 : ℕ)).map (twoEnd 0).op).app (op ⦋0⦌) w) <
        cutHeight 2 ((((framedBordLoop.{u}).obj (1 : ℕ)).map (twoEnd 1).op).app (op ⦋0⦌) w) := by
  let p := PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1
    (K := op ((consFunctor 2).obj (⦋1⦌, twoMorphismLevel))) (L := op ⦋0⦌) twoCuts
  have hp : HasEmptyEndsAt p := fun j => funext fun β => Set.empty_inter _
  refine ⟨loopCellOfEmptyEnds p hp, ?_⟩
  have key : ∀ j, (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
      (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        ((((framedBordLoop.{u}).obj (1 : ℕ)).map (twoEnd j).op).app (op ⦋0⦌)
          (loopCellOfEmptyEnds p hp)) =
      ((((framedBordThree.{u}).obj (1 : ℕ))).map (loopIndexMap 1 (twoEnd j)).op).app (op ⦋0⦌)
        (ULift.up p) := fun j => by
    refine (congrArg (fun t => t.app (op ⦋0⦌) (loopCellOfEmptyEnds p hp))
      (toCell_naturality 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (twoEnd j))).trans ?_
    exact congrArg ((((framedBordThree.{u}).obj (1 : ℕ))).map
      (loopIndexMap 1 (twoEnd j)).op |>.app (op ⦋0⦌)) (toCell_loopCellOfEmptyEnds p hp)
  unfold cutHeight
  rw [key, key]
  exact zero_lt_one (α := ℝ)

/-- The bordisms of dimension three are kept: a 2-morphism need not have equal ends. -/
theorem exists_framedBordLoop_twoMorphism_ne :
    ∃ w : (((framedBordLoop.{u}).obj (1 : ℕ)).obj (op twoMorphismLevel)) _⦋0⦌,
      (((framedBordLoop.{u}).obj (1 : ℕ)).map (twoEnd 0).op).app (op ⦋0⦌) w ≠
        (((framedBordLoop.{u}).obj (1 : ℕ)).map (twoEnd 1).op).app (op ⦋0⦌) w :=
  let ⟨w, h⟩ := exists_framedBordLoop_twoMorphism_lt
  ⟨w, fun e => h.ne (congrArg (cutHeight 2) e)⟩

/-- The monoidal product is disjoint union: the pair of a bounding circle and a non-bounding one
beside it is an object over `⟨2⟩`, with the bounding circle as first factor and the union of the
two as product. -/
theorem exists_framedBordLoop_product :
    ∃ x : ((framedBordLoop.{u}).obj (2 : ℕ)).Obj,
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism 2 0)) x) =
        ULift.up boundingCircle ∧
      ∃ c, (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map SegalGamma.fold) x) = ULift.up c ∧
        c.1.2 0 = boundingCircle.1.2 0 ∪ shiftedNonBoundingCircle.1.2 0 :=
  ⟨circlePairLoop, toCell_segalMorphism_zero_circlePairLoop, _, toCell_fold_circlePairLoop,
    map_fold_circlePair⟩

/-- The two circles side by side are an object over `⟨2⟩` with those two as its factors. -/
theorem exists_framedBordLoop_pair :
    ∃ x : ((framedBordLoop.{u}).obj (2 : ℕ)).Obj,
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism 2 0)) x) =
        ULift.up boundingCircle ∧
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism 2 1)) x) =
        ULift.up shiftedNonBoundingCircle :=
  ⟨circlePairLoop, toCell_segalMorphism_zero_circlePairLoop,
    ((toCell_map_framedBordLoop _ _).trans
      (congrArg _ (toCell_tupleLoopOfEmptyEnds circlePair hasEmptyTupleEnds_circlePair))).trans
      (congrArg ULift.up map_segalMorphism_one_circlePair)⟩

/-- An object over `⟨m⟩`, `m` positive, is on cells the tuple of its factors. -/
theorem toCell_eq_of_segalMorphism {m : ℕ} (hm : 0 < m)
    (x y : ((framedBordLoop.{u}).obj m).Obj)
    (h : ∀ β, (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism m β)) x) =
        (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
          (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
          (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism m β)) y)) :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
        (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2)).app (op ⦋0⦌) x =
      (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
        (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2)).app (op ⦋0⦌) y :=
  congrArg ULift.up (HigherBord.FramedSanity.segalMorphism_injective hm _ _ fun β =>
    ULift.up_injective ((toCell_map_framedBordLoop _ x).symm.trans
      ((h β).trans (toCell_map_framedBordLoop _ y))))

/-- The product of two objects is in general not the first of them. -/
theorem exists_fold_ne_segalMorphism :
    ∃ x : ((framedBordLoop.{u}).obj (2 : ℕ)).Obj,
      objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism 2 0)) x ≠
        objMap ((framedBordLoop.{u}).map SegalGamma.fold) x :=
  ⟨circlePairLoop, fun h => map_fold_circlePair_ne (ULift.up_injective
    ((toCell_segalMorphism_zero_circlePairLoop.{u}.symm.trans
      (congrArg ((iteratedLooping.toCell 1 _ _ (zeroIndex 2)).app (op ⦋0⦌)) h)).trans
        toCell_fold_circlePairLoop)).symm⟩

/-- The source's case: the truncation of the identity theory of the framed bordisms at the empty
manifold takes different values at the two circles. -/
theorem evalObj_truncation_circles_ne :
    (symmMonoidalFun.evalObj (truncationTarget emptyBordBase.{u}
        (symmMonoidalFun.ofNatTrans (𝟙 framedBordThree.{u}))) boundingCircleLoop.{u}).app (op ⦋0⦌)
        (truncation emptyBordBase (symmMonoidalFun.ofNatTrans (𝟙 framedBordThree.{u}))) ≠
      (symmMonoidalFun.evalObj (truncationTarget emptyBordBase.{u}
        (symmMonoidalFun.ofNatTrans (𝟙 framedBordThree.{u}))) nonBoundingCircleLoop.{u}).app
          (op ⦋0⦌)
        (truncation emptyBordBase (symmMonoidalFun.ofNatTrans (𝟙 framedBordThree.{u}))) :=
  fun h => by
  have h' := congrArg ((iteratedLooping.toCell 1 _ _ (zeroIndex 2)).app (op ⦋0⦌)) h
  have h2 := ((toCell_truncation_ofNatTrans (n := 2) _ _ _).symm.trans h').trans
    (toCell_truncation_ofNatTrans (n := 2) _ _ _)
  exact FramedCircleSanity.boundingCircle_ne_nonBoundingCircle
    (ULift.up_injective ((FramedCircleSanity.toCell_boundingCircleLoop.{u}).symm.trans
      ((resolutionUnit_injective _ _ _ _ h2).trans
        FramedCircleSanity.toCell_nonBoundingCircleLoop)))

/-- Truncation respects composition: the cell of the truncation of `a ≫ b` at a closed 1-morphism
is that of the truncation of `b` at its image under `a`. -/
theorem toCell_truncation_comp {A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (a : F ⟶ A)
    (b : A ⟶ A') (e : (F.obj (0 : ℕ)).Obj) (x : ((loopGamma 1 F e).obj (1 : ℕ)).Obj) :
    (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A').obj (1 : ℕ)) _
        (zeroIndex n)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalObj (truncationTarget e (symmMonoidalFun.ofNatTrans (a ≫ b))) x).app
          (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (a ≫ b)))) =
      (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A').obj (1 : ℕ)) _
        (zeroIndex n)).app (op ⦋0⦌)
        ((symmMonoidalFun.evalObj (truncationTarget (objMap (a.app (0 : ℕ)) e)
            (symmMonoidalFun.ofNatTrans b)) (objMap ((loopGammaMap 1 a rfl).app (1 : ℕ)) x)).app
          (op ⦋0⦌) (truncation (objMap (a.app (0 : ℕ)) e) (symmMonoidalFun.ofNatTrans b))) := by
  rw [toCell_truncation_ofNatTrans, toCell_truncation_ofNatTrans]
  exact congrArg _ (congrArg _ (congrArg (fun t => t.app (op ⦋0⦌) x)
    (LoopGammaSanity.loopGammaMap_toCell (k := 1) a rfl (1 : ℕ) (zeroIndex n))).symm)

/-- The cell under the value of the truncation of the theory of a natural transformation `a` at a
morphism of any degree is the image in the resolution of the value of `a` on the cell under it. -/
theorem toCell_evalAt_truncation_ofNatTrans (a : F ⟶ A) (e : (F.obj (0 : ℕ)).Obj)
    (k : Fin n → SimplexCategory) (x : (((loopGamma 1 F e).obj (1 : ℕ)).obj (op k)) _⦋0⦌) :
    (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution A).obj (1 : ℕ)) _ k).app (op ⦋0⦌)
        ((symmMonoidalFun.evalAt (truncationTarget e (symmMonoidalFun.ofNatTrans a)) (op k) x).app
          (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans a))) =
      (((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app (op (loopIndex 1 k))).app (op ⦋0⦌)
        (((a.app (1 : ℕ)).app (op (loopIndex 1 k))).app (op ⦋0⦌)
          ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ k).app (op ⦋0⦌) x)) := by
  rw [evalAt_truncation]
  refine (congrArg (fun t => t.app (op ⦋0⦌) x) (LoopGammaSanity.loopGammaMap_toCell (k := 1)
    (symmMonoidalFun.strictify (symmMonoidalFun.ofNatTrans a)) rfl (1 : ℕ) k)).trans ?_
  exact congrArg (fun t : F ⟶ symmMonoidalFun.resolution A =>
    ((t.app (1 : ℕ)).app (op (loopIndex 1 k))).app (op ⦋0⦌)
      ((iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ k).app (op ⦋0⦌) x))
    (symmMonoidalFun.strictify_ofNatTrans a)

/-- The truncation of the identity theory keeps the morphisms of every degree apart: their cells
are determined by its values. -/
theorem toCell_eq_of_evalAt_truncation_eq (e : (F.obj (0 : ℕ)).Obj)
    (k : Fin n → SimplexCategory) (x y : (((loopGamma 1 F e).obj (1 : ℕ)).obj (op k)) _⦋0⦌)
    (h : (symmMonoidalFun.evalAt (truncationTarget e (symmMonoidalFun.ofNatTrans (𝟙 F))) (op k)
          x).app (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (𝟙 F))) =
        (symmMonoidalFun.evalAt (truncationTarget e (symmMonoidalFun.ofNatTrans (𝟙 F))) (op k)
          y).app (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (𝟙 F)))) :
    (iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ k).app (op ⦋0⦌) x =
      (iteratedLooping.toCell 1 (F.obj (1 : ℕ)) _ k).app (op ⦋0⦌) y :=
  resolutionUnit_injective _ _ _ _ ((toCell_evalAt_truncation_ofNatTrans (𝟙 F) e k x).symm.trans
    ((congrArg _ h).trans (toCell_evalAt_truncation_ofNatTrans (𝟙 F) e k y)))

/-- The doubling of the natural numbers, a homomorphism other than the identity. -/
abbrev double : ℕ →+ ℕ :=
  AddMonoidHom.id ℕ + AddMonoidHom.id ℕ

/-- A computed example: on the natural numbers regarded as a symmetric monoidal category with one
object, the truncations of the identity and of the doubling take different values on the closed
1-morphism `1`. -/
theorem exists_toCell_truncation_double_ne
    (e : (((barGamma (0 + 1)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    let G := (barGamma (0 + 1)).obj (AddCommMonCat.of ℕ)
    let a := (barGamma (0 + 1)).map (AddCommMonCat.ofHom double)
    ∃ x : ((loopGamma 1 (n := 0) G e).obj (1 : ℕ)).Obj,
      (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution G).obj (1 : ℕ)) _
          (zeroIndex 0)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalObj (truncationTarget e (symmMonoidalFun.ofNatTrans (𝟙 G))) x).app
            (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (𝟙 G)))) ≠
        (iteratedLooping.toCell 1 ((symmMonoidalFun.resolution G).obj (1 : ℕ)) _
          (zeroIndex 0)).app (op ⦋0⦌)
          ((symmMonoidalFun.evalObj (truncationTarget e (symmMonoidalFun.ofNatTrans a)) x).app
            (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans a))) := by
  intro G a
  obtain ⟨x, hx⟩ := (LoopGammaSanity.loopBarLabel_bijective ℕ 1 e 1).2 fun _ => 1
  refine ⟨x, fun h => ?_⟩
  rw [toCell_truncation_ofNatTrans, toCell_truncation_ofNatTrans] at h
  have : SSet.KanComplex ((G.obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 0)))) :=
    discrete_kanComplex _
  have h' := symmMonoidalFun.resolutionUnit_app_app_app_injective G (1 : ℕ)
    (op (loopIndex 1 (zeroIndex 0))) (op ⦋0⦌) h
  have h'' : (fun _ : Fin 1 => (1 : ℕ)) = double ∘ fun _ : Fin 1 => (1 : ℕ) :=
    (hx.symm.trans (congrArg (fun c => boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) ∘ c)
      h')).trans (by rw [← hx]; rfl)
  exact absurd (congrFun h'' 0) (by simp [double])

/-- Morphisms with the same ends can have different values: on the natural numbers regarded as a
symmetric monoidal 2-category with one object and one 1-morphism, the truncation of the identity
keeps the 2-morphisms apart. -/
theorem exists_evalAt_truncation_ne
    (e : (((barGamma (1 + 1)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    let G := (barGamma (1 + 1)).obj (AddCommMonCat.of ℕ)
    ∃ x y : (((loopGamma 1 (n := 1) G e).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (∀ v : zeroIndex 1 ⟶ fun _ => ⦋1⦌,
        (((loopGamma 1 (n := 1) G e).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) x =
          (((loopGamma 1 (n := 1) G e).obj (1 : ℕ)).map v.op).app (op ⦋0⦌) y) ∧
      (symmMonoidalFun.evalAt (truncationTarget e (symmMonoidalFun.ofNatTrans (𝟙 G)))
          (op fun _ => ⦋1⦌) x).app (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (𝟙 G))) ≠
        (symmMonoidalFun.evalAt (truncationTarget e (symmMonoidalFun.ofNatTrans (𝟙 G)))
          (op fun _ => ⦋1⦌) y).app (op ⦋0⦌) (truncation e (symmMonoidalFun.ofNatTrans (𝟙 G))) := by
  intro G
  have hG : ∀ K, HasConstantPaths ((G.obj (1 : ℕ)).obj K) := fun _ => hasConstantPaths_discrete _
  have hS : ∀ M : Fin 2 → SimplexCategory, (∃ i, (M i).len = 0) →
      ∀ a b : ((G.obj (1 : ℕ)).obj (op M)) _⦋0⦌, a = b := fun M ⟨_, hi⟩ a b =>
    funext fun j : Fin 1 => (boxSubmonoid.eq_zero_of_len_eq_zero hi (a j)).trans
      (boxSubmonoid.eq_zero_of_len_eq_zero hi (b j)).symm
  have hs := LoopingSanity.toCell_app_surjective 1 (n := 1) (G.obj (1 : ℕ)) hG
    (fun M ⟨i, _, hi⟩ => ⟨hS M ⟨i, hi⟩⟩) (gammaBase G e (1 : ℕ)) fun _ => ⦋1⦌
  have hc := (boxSubmonoid.eval_corner_bijective (A := ℕ)
    (LoopingSanity.loopIndex_eq_one 1 (fun _ : Fin 1 => ⦋1⦌) fun _ => rfl)).2
  obtain ⟨f, hf⟩ := hc 1
  obtain ⟨x, hx⟩ := hs fun _ => f
  obtain ⟨y, hy⟩ := hs fun _ => 0
  refine ⟨x, y, fun v => LoopingSanity.toCell_app_injective 1 (n := 1) (G.obj (1 : ℕ)) hG
    (gammaBase G e (1 : ℕ)) (zeroIndex 1) (hS _ ⟨1, rfl⟩ _ _), fun h => ?_⟩
  have h' := hx.symm.trans
    ((toCell_eq_of_evalAt_truncation_eq (n := 1) e (fun _ => ⦋1⦌) x y h).trans hy)
  exact zero_ne_one (α := ℕ) ((congrArg (boxSubmonoid.eval _ _) (congrFun h' 0)).symm.trans hf)

end HigherFusion.TruncationSanity
