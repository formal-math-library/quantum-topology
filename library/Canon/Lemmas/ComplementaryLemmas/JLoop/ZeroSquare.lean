import Canon.Lemmas.CobordismLurie.RecursiveAdjoints.ZeroSquare
import Canon.Lemmas.HigherCat.ZeroLineSquareMonoidal

/-!
# Arrows of the monoidal 2-category of the unit and `Z`

In the 2-category with the two objects `1` and `Z` every object, 1-morphism and 2-morphism is
determined by its ends and a truth value. This file regards it as a monoidal 2-category and reads
its arrows, the points of its spaces of arrows, by their truth values.

## Main definitions and results

* `ComplementaryLemmas.ArrowTruthValues`: truth values that determine the objects and the arrows.
* `ComplementaryLemmas.zeroSquareTensor`: the monoidal structure.
* `ComplementaryLemmas.squareTruthValues`: the truth values of its arrows.
* `ComplementaryLemmas.exists_ne_squareCell`: the identity of the unit has two endomorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace ComplementaryLemmas

open HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

/-- Truth values of the objects and of the arrows of a multi-simplicial space that determine them,
such that an arrow is at most as true as its objects and an identity as true as its object. -/
structure ArrowTruthValues {N : ℕ} (C : NUpleSimplicialSpace.{u} (N + 1)) where
  /-- The truth value of an object. -/
  obj : C.Obj → Bool
  /-- The truth value of an arrow. -/
  arrow : ∀ a b : C.Obj, (C.homSpace a b).Obj → Bool
  obj_injective : Function.Injective obj
  arrow_injective : ∀ a b, Function.Injective (arrow a b)
  le : ∀ a b f, arrow a b f = true → obj a = true ∧ obj b = true
  id : ∀ a, arrow a a (C.idHom a) = obj a

/-- The 2-category of the unit and `Z` is that of the levels `(1, a, b)` of its bar
construction. -/
def zeroSquareShiftIso : zeroSquareShift ≅ zeroSquareSpace 1 :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun c =>
      zeroSquareShift.map_app f.unop c)

/-- The monoidal structure of the 2-category of the unit and `Z`. -/
def zeroSquareTensor : KTuplyMonoidalStructure 1 (zeroSquareSpace 1) where
  delooping := zeroSquareMonoidal.delooping
  isKMonoidal := zeroSquareMonoidal.isKMonoidal
  shiftIso := zeroSquareMonoidal.shiftIso ≪≫ zeroSquareShiftIso

/-- The unit object, the identity 1-morphism of an object of the delooping, is true. -/
theorem squareObjVal_unit (x : zeroSquareTensor.delooping.Obj) :
    squareObjVal ((zeroSquareTensor.shiftIso.hom.app (op (zeroIndex 2))).app (op ⦋0⦌)
      ((zeroSquareTensor.delooping.map
        (toZero ((shiftIndexFunctor 1 2).obj (zeroIndex 2))).op).app (op ⦋0⦌) x)) = true := by
  obtain rfl := zeroSquareMonoidal.eq_base x
  exact congrArg squareObjVal zeroSquareMonoidal.degenerate_base

/-- The truth values of the arrows of the 2-category of the unit and `Z`. -/
noncomputable def squareTruthValues : ArrowTruthValues (N := 0 + 1) (zeroSquareSpace 1) where
  obj := squareObjVal
  arrow a b f := squareVal (a := a) (b := b) f
  obj_injective := squareObjVal_injective
  arrow_injective a b := squareVal_injective (a := a) (b := b)
  le a b f := squareVal_le (a := a) (b := b) f
  id := squareVal_idHom

/-- The object with a given truth value: `1` is true and `Z` is false. -/
def truthObject (t : Bool) : (zeroSquareSpace 1).Obj :=
  (MonoidChain.ofList [ZeroLineSquare.ofChain 0 (ZeroLineChain.alternating 0 t t t)] 1 :
    MonoidChain (ZeroLineSquare 0 0) 1)

/-- The truth value of the object with a given truth value. -/
theorem squareObjVal_truthObject (t : Bool) : squareObjVal (truthObject t) = t :=
  (congrArg (fun s : ZeroLineSquare 0 0 => s.val 0 0 0 0)
    (MonoidChain.ofList_one_entry _)).trans (by revert t; decide)

/-- Over the right ends every cell of the level `(1, 1, 0, …, 0)` is under a 2-morphism. -/
theorem exists_cellUnder_eq {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))
    (hX : ∀ K, HasConstantPaths (X.obj K)) {a b : X.Obj} (f g : (X.homSpace a b).Obj)
    (d : ((X.curry _⦋1⦌).zeroSlice _⦋1⦌) _⦋0⦌)
    (hd : ((CartesianMonoidalCategory.lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) d =
      ((CartesianMonoidalCategory.lift (X.objPoint a) (X.objPoint b)).app
        (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) pointVertex)
    (h0 : edgeSource (X.curry _⦋1⦌).zeroSlice d =
      (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) f))
    (h1 : edgeTarget (X.curry _⦋1⦌).zeroSlice d =
      (X.curry _⦋1⦌).objZero (objMap (hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _) g)) :
    ∃ t : ((X.homSpace a b).homSpace f g).Obj, cellUnder X f g t = d := by
  obtain ⟨p, hp⟩ := hoPullback.exists_fst_app_eq _ _ _ hd
  obtain ⟨q, hq⟩ := exists_objMap_fst_homSpace_eq (X.homSpace a b) f g p
    (hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _
      ((fst_zeroSlice_map X 0 p).trans ((congrArg (fun t =>
        ((X.curry _⦋1⦌).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) t)
        hp).trans (h0.trans (fst_app_objZero X f).symm))))
    (hoPullback.fst_app_injective ((hX _).tensor (hX _)) _ _
      ((fst_zeroSlice_map X 1 p).trans ((congrArg (fun t =>
        ((X.curry _⦋1⦌).zeroSlice.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) t)
        hp).trans (h1.trans (fst_app_objZero X g).symm))))
  refine ⟨q, Eq.trans ?_ hp⟩
  exact congrArg (fun t => ((hoPullbackFunctor.fst _ _ : X.homSpace a b ⟶ _).app
    (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))).app (op ⦋0⦌) t) hq

/-- Between two 1-morphisms of truth value `true` there are two 2-morphisms. -/
theorem exists_ne_squareCell {a b : (zeroSquareSpace 1).Obj} {f g : (squareHom a b).Obj}
    (hf : squareVal f = true) (hg : squareVal g = true) :
    ∃ t t' : ((squareHom a b).homSpace f g).Obj, t ≠ t' := by
  obtain ⟨ha, hb⟩ := squareVal_le f hf
  have hx : ∀ h : (squareHom a b).Obj, squareVal h = true → ∀ x y : Fin 2,
      ((squareArrow h).1 0 1).val x y 0 0 = true := by
    intro h hh x y
    fin_cases x <;> fin_cases y
    · exact (squareArrow_ends h).1.trans ha
    · exact hh
    · exact (ZeroLineSquare.symm₁ _ 1 0 0 0).trans hh
    · exact (squareArrow_ends h).2.trans hb
  have hw : ∀ (t : Bool) (x y u : Fin 2),
      (ZeroLineSquare.twoArrow true true true true t).val x y u u = true := by decide
  have key : ∀ t : Bool, ∃ c : ((squareHom a b).homSpace f g).Obj,
      (show MonoidChain (ZeroLineSquare 1 1) 1 from
        cellUnder (n := 0) (zeroSquareSpace 1) f g c).1 0 1 =
          ZeroLineSquare.twoArrow true true true true t := by
    intro t
    let s := ZeroLineSquare.twoArrow true true true true t
    let d : MonoidChain (ZeroLineSquare 1 1) 1 := MonoidChain.ofList [s] 1
    have hs : d.1 0 1 = s := MonoidChain.ofList_one_entry _
    have hv : ∀ x y u : Fin 2, s.val x y u u = true := hw t
    refine (exists_cellUnder_eq (n := 0) (zeroSquareSpace 1)
      (fun _ => hasConstantPaths_discrete _) f g d (Prod.ext ?_ ?_) ?_ ?_).imp fun c hc =>
        (congrArg (fun c : MonoidChain (ZeroLineSquare 1 1) 1 => c.1 0 1) hc).trans hs
    · refine Eq.trans ?_ (objPoint_app_pointVertex (n := 0 + 1) (zeroSquareSpace 1) a _).symm
      refine zeroSquareNerve.ext_val (i := 0) (j := 1) fun x y u v => ?_
      obtain rfl : x = 0 := Fin.fin_one_eq_zero x
      obtain rfl : y = 0 := Fin.fin_one_eq_zero y
      exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val 0 0 u v) hs).trans
        ((s.glob 0 u v).trans ((hv 0 0 0).trans ha.symm))
    · refine Eq.trans ?_ (objPoint_app_pointVertex (n := 0 + 1) (zeroSquareSpace 1) b _).symm
      refine zeroSquareNerve.ext_val (i := 0) (j := 1) fun x y u v => ?_
      obtain rfl : x = 0 := Fin.fin_one_eq_zero x
      obtain rfl : y = 0 := Fin.fin_one_eq_zero y
      exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val 1 1 u v) hs).trans
        ((s.glob 1 u v).trans ((hv 1 1 0).trans hb.symm))
    · refine zeroSquareNerve.ext_val (i := 1) (j := 0) fun x y u v => ?_
      obtain rfl : u = 0 := Fin.fin_one_eq_zero u
      obtain rfl : v = 0 := Fin.fin_one_eq_zero v
      exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val x y 0 0) hs).trans
        ((hv x y 0).trans (hx f hf x y).symm)
    · refine zeroSquareNerve.ext_val (i := 1) (j := 0) fun x y u v => ?_
      obtain rfl : u = 0 := Fin.fin_one_eq_zero u
      obtain rfl : v = 0 := Fin.fin_one_eq_zero v
      exact (congrArg (fun t : ZeroLineSquare 1 1 => t.val x y 1 1) hs).trans
        ((hv x y 1).trans (hx g hg x y).symm)
  obtain ⟨c, hc⟩ := key true
  obtain ⟨c', hc'⟩ := key false
  refine ⟨c, c', fun h => ?_⟩
  subst h
  exact Bool.false_ne_true (congrArg (fun s : ZeroLineSquare 1 1 => s.val 0 1 0 1)
    (hc'.symm.trans hc))

end ComplementaryLemmas
