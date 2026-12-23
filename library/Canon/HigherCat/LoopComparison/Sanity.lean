import Canon.HigherCat.ClosedCellsValue
import Canon.HigherCat.ClosedValue
import Canon.HigherCat.ClosedValue.Witnesses.UnitEndomorphisms
import Canon.HigherCat.LoopComparison
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.ClosedCellsResolution
import Canon.Lemmas.HigherCat.ClosedValueBar
import Canon.Lemmas.HigherCat.LoopComparisonCell
import Canon.Lemmas.HigherCat.LoopToRelNatural
import Canon.Lemmas.HigherCat.UnitEndomorphisms
import Canon.Lemmas.HigherCat.UnitEndomorphismsPath

/-!
# Tests of the comparison of loops at the unit with closed cells

* The cell under the image of a loop is the image of the cell under the loop; in dimension zero
  the map is the unit of the resolution, and the iterated identity goes to the closed cell of
  the unit.
* Loops may be carried to the resolution first and read as closed cells there; and the map is
  the value of the identity field theory at the closed cell of the loop.
* For Kan levels and a weakly contractible unit part the map is a weak homotopy equivalence in
  every level, so every closed cell is one loop up to paths; with two points in the unit part
  it misses a closed cell.
* In bar constructions and in vector spaces it keeps elements and scalars apart, a loop giving
  the element on the opposite corners of the cell under it.
* At every level and in every number of remaining directions the components of the images in
  bar constructions are the cells of shape `(1, …, 1, K)`; in vector spaces the images keep the
  paths on the ends, without which all nonzero scalars would be one.
* A strict field theory acts on loops as the looped natural transformation does.
* A loop is a value in the sense of `HigherCat.symmMonoidalFun.IsLoopValue` exactly when its
  image agrees with the value of the field theory at the closed cell.
-/

namespace HigherCat

namespace LoopComparisonSanity

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

section General

variable {n k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k)}
  (e : (A.obj (0 : ℕ)).Obj)

/-- In every dimension and level the cell under the image of a loop is the image in the
resolution of the cell under the loop, which lies between the iterated identities of the unit:
no loop is reversed, moved or forgotten. -/
theorem loopComparison_app_toCell (K : Fin n → SimplexCategory) :
    (symmMonoidalFun.loopComparison k A e).app (op K) ≫
        closedCells.toCell k (symmMonoidalFun.resolution A) K =
      iteratedLooping.toCell k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ)) K ≫
        ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ)).app (op (loopIndex k K)) := by
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg ((closedCells.ofLoop k A e).app (op K) ≫ ·)
    (closedCellsMap_app_toCell k (symmMonoidalFun.resolutionUnit A) K)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (closedCells.ofLoop_app_toCell k A e K))

/-- The unit of the resolution may be applied to the loops first: the same map reads their
images, loops at the image of `e`, as closed cells of the resolution. -/
theorem loopComparison_eq_loops_in_resolution :
    symmMonoidalFun.loopComparison k A e =
      iteratedLoopingMap k ((symmMonoidalFun.resolutionUnit A).app (1 : ℕ))
          (objMap_app_gammaBase (symmMonoidalFun.resolutionUnit A) e (1 : ℕ)) ≫
        closedCells.ofLoop k (symmMonoidalFun.resolution A)
          (objMap ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)) e) :=
  loopToRel_comp_relLoopingMap k _ _ _ _ _ rfl _

/-- The map is the value of the identity field theory at the closed cell of a loop. -/
theorem loopComparison_eq_value_id :
    symmMonoidalFun.loopComparison k A e =
      closedCells.ofLoop k A e ≫
        symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans (𝟙 A)) := by
  unfold symmMonoidalFun.loopComparison symmMonoidalFun.closedCellsValue
  rw [symmMonoidalFun.closedCellsMap_strictify_ofNatTrans_id]

/-- The iterated identity of the unit goes to the closed cell of the resolution given by the
degenerate cell of the unit part on the image of `e`. -/
theorem objMap_loopComparison_base :
    objMap (symmMonoidalFun.loopComparison k A e)
        (iteratedLooping.base k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))) =
      objMap (closedCells.ofZero k (symmMonoidalFun.resolution A))
        (objMap (onesCellsMap k ((symmMonoidalFun.resolutionUnit A).app (0 : ℕ)))
          (degenerateCell k (A.obj (0 : ℕ)) e)) := by
  refine (congrArg (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit A)))
    (closedCells.objMap_ofLoop_base k A e)).trans ?_
  exact congrArg (fun t => objMap t (degenerateCell k (A.obj (0 : ℕ)) e))
    (closedCells.ofZero_comp_closedCellsMap k (symmMonoidalFun.resolutionUnit A))

/-- For Kan levels and a weakly contractible unit part the map is a weak homotopy equivalence
in every level. -/
theorem isWeakEquivalence_loopComparison_app
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((symmMonoidalFun.loopComparison k A e).app K) :=
  (closedCells.isWeakEquivalence_ofLoop_app k A e kA cA K).comp
    (isWeakEquivalence_closedCellsMap_app k (symmMonoidalFun.resolutionUnit A) kA
      (fun m M => symmMonoidalFun.kanComplex_resolution_obj_obj A m M)
      (fun m M => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m M) K)

/-- So every closed cell of the resolution is, up to paths, the image of exactly one loop up
to paths: closed cells are the loops `Ωᵏ C` at the unit. -/
theorem existsUnique_π₀_loop
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M)))
    (x : (closedCells k (symmMonoidalFun.resolution A)).Obj) :
    ∃! a, SSet.mapπ₀ ((symmMonoidalFun.loopComparison k A e).app (op (zeroIndex n))) a =
      SSet.π₀.mk x :=
  (isWeakEquivalence_loopComparison_app e kA cA
    (op (zeroIndex n))).bijective_mapπ₀.existsUnique _

/-- A strict symmetric monoidal functor `α` acts on the loops at the unit as `Ωᵏ α`: its value
at the closed cell of a loop is the comparison of the image of the loop. -/
theorem ofLoop_comp_closedCellsValue_ofNatTrans (α : A ⟶ F) :
    closedCells.ofLoop k A e ≫
        symmMonoidalFun.closedCellsValue k (symmMonoidalFun.ofNatTrans α) =
      iteratedLoopingMap k (α.app (1 : ℕ)) (objMap_app_gammaBase α e (1 : ℕ)) ≫
        symmMonoidalFun.loopComparison k F (objMap (α.app (0 : ℕ)) e) :=
  (congrArg (closedCells.ofLoop k A e ≫ ·)
      (symmMonoidalFun.closedCellsMap_strictify_ofNatTrans k α)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (closedCells.ofLoop_comp_closedCellsMap k α rfl)).trans
        (Category.assoc _ _ _)))

/-- A loop is the value of `Z` at a closed cell `p` exactly when its image and the value of
`Z` at the closed cell on `p` are equivalent closed cells of the resolution. -/
theorem isLoopValue_iff (Z : (symmMonoidalFun F A).Obj)
    (p : ((F.obj (1 : ℕ)).obj (op (loopIndex k (zeroIndex n)))) _⦋0⦌)
    (hp : closedCells.HasUnitFaces k F (zeroIndex n) p)
    (ℓ : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj) :
    symmMonoidalFun.IsLoopValue k Z p e ℓ ↔
      IsEquivalentObj (closedCells k (symmMonoidalFun.resolution A))
        (objMap (symmMonoidalFun.closedCellsValue k Z)
          (closedCells.ofCell k F (zeroIndex n) p hp))
        (objMap (symmMonoidalFun.loopComparison k A e) ℓ) :=
  ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

end General

/-- In dimension zero the loops are the cells of the value at `⟨1⟩`, and the map is the unit of
the resolution there. -/
theorem loopComparison_zero {n : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 0))
    (e : (A.obj (0 : ℕ)).Obj) :
    symmMonoidalFun.loopComparison 0 A e = (symmMonoidalFun.resolutionUnit A).app (1 : ℕ) :=
  Category.id_comp _

section Bar

variable (k : ℕ) {M : Type u} [AddCommMonoid M]
  (e : (((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)

/-- In the iterated bar construction of a commutative monoid the image of a loop lies in the
component of the image of a closed cell `ω` exactly when both have the same element. -/
theorem π₀_mk_loopComparison_barGamma_iff
    (ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e (1 : ℕ))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison k
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e) ℓ) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)))) ω) ↔
      barGamma.closedScalar k M (objMap (closedCells.ofLoop k
          ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e) ℓ) =
        barGamma.closedScalar k M ω := by
  rw [← barGamma.π₀_mk_closedCells_eq_iff k M]
  exact ⟨fun h => closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq k _
    (barGamma.kanComplex_obj_obj (0 + k) M) h,
    fun h => ((SSet.mapπ₀_mk _ _).symm.trans (congrArg (SSet.mapπ₀
      ((closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)))).app (op (zeroIndex 0)))) h)).trans
      (SSet.mapπ₀_mk _ _)⟩

/-- So the image of a loop is read off the loop itself: it lies in the component of the image
of `ω` exactly when the cell under the loop assigns the element of `ω` to the opposite corners
of the cube. -/
theorem π₀_mk_loopComparison_barGamma_iff_corners
    (ℓ : (iteratedLooping k (((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ))
      (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e (1 : ℕ))).Obj)
    (ω : (closedCells k (n := 0) ((barGamma (0 + k)).obj (AddCommMonCat.of M))).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison k
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e) ℓ) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)))) ω) ↔
      boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _)
        ((show Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) from
          (iteratedLooping.toCell k (((barGamma (0 + k)).obj (AddCommMonCat.of M)).obj (1 : ℕ))
            (gammaBase ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e (1 : ℕ))
            (zeroIndex 0)).app (op ⦋0⦌) ℓ) 0) = barGamma.closedScalar k M ω := by
  rw [π₀_mk_loopComparison_barGamma_iff]
  have h := congrArg (fun t => t.app (op ⦋0⦌) ℓ) (closedCells.ofLoop_app_toCell k
    ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e (zeroIndex 0))
  exact Eq.congr_left (congrArg (fun t : Fin 1 → boxSubmonoid M (loopIndex k (zeroIndex 0)) =>
    boxSubmonoid.eval (fun _ => 0) (fun _ => Fin.last _) (t 0)) h)

/-- Every element is the element of a loop, so the map tells loops apart whenever the monoid
has two elements. -/
theorem exists_loop_π₀_mk_loopComparison_eq (x : M) :
    ∃ ℓ, ∀ ω, SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison k
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)) e) ℓ) =
      SSet.π₀.mk (objMap (closedCellsMap k (symmMonoidalFun.resolutionUnit
        ((barGamma (0 + k)).obj (AddCommMonCat.of M)))) ω) ↔
      barGamma.closedScalar k M ω = x := by
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq k M e x
  refine ⟨ℓ, fun ω => (π₀_mk_loopComparison_barGamma_iff k e ℓ ω).trans ?_⟩
  rw [hℓ, eq_comm]

end Bar

/-- In a bar construction, in every loop dimension, number of remaining directions and level `K`,
the components of the loops correspond through the comparison to those of the cells of shape
`(1, …, 1, K)` of the resolution: no loop direction and no morphism between loops is lost. -/
theorem bijective_π₀_loopComparison_toCell_barGamma (k n : ℕ) (M : Type u) [AddCommMonoid M]
    (e : (((barGamma (n + k)).obj (AddCommMonCat.of M)).obj (0 : ℕ)).Obj)
    (K : Fin n → SimplexCategory) :
    Function.Bijective (SSet.mapπ₀ ((symmMonoidalFun.loopComparison k
        ((barGamma (n + k)).obj (AddCommMonCat.of M)) e).app (op K) ≫
      closedCells.toCell k
        (symmMonoidalFun.resolution ((barGamma (n + k)).obj (AddCommMonCat.of M))) K)) := by
  rw [loopComparison_app_toCell]
  refine IsWeakEquivalence.bijective_mapπ₀
    (IsWeakEquivalence.comp (isWeakEquivalence_toCell k _ _
      (barGamma.kanComplex_obj_obj (n + k) M _) (fun L i _ hL _ => ?_) K)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app _ _ _))
  refine (isWeakEquivalence_toUnit_discrete_iff (Fin 1 → boxSubmonoid M L)).2
    ⟨{ default := 0, uniq := fun f => funext fun j => ?_ }⟩
  exact boxSubmonoid.eq_zero_of_len_eq_zero (i := i) (congrArg SimplexCategory.len hL) (f j)

/-- In the iterated bar construction of the natural numbers the images of the loops of `0` and
`1` lie in different components. -/
theorem exists_loop_π₀_mk_loopComparison_ne (k : ℕ)
    (e : (((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)).obj (0 : ℕ)).Obj) :
    ∃ ℓ ℓ', SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)) e) ℓ) ≠
      SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison k (n := 0)
        ((barGamma (0 + k)).obj (AddCommMonCat.of ℕ)) e) ℓ') := by
  obtain ⟨ℓ, hℓ⟩ := barGamma.exists_closedScalar_ofLoop_eq k ℕ e 1
  obtain ⟨ℓ', hℓ'⟩ := barGamma.exists_closedScalar_ofLoop_eq k ℕ e 0
  refine ⟨ℓ, ℓ', fun h => ?_⟩
  exact one_ne_zero (hℓ.symm.trans (((π₀_mk_loopComparison_barGamma_iff k e ℓ _).1 h).trans hℓ'))

/-- In the vector spaces over a field the loop of the scalar `a` goes to the closed cell of `a`
in the resolution. -/
theorem objMap_loopComparison_scalarLoop (K : Type u) [Field K] (E : TensorFamily K 0) (a : K) :
    objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
        (vectGamma.scalarLoop K E a) =
      objMap (closedCellsMap 1 (symmMonoidalFun.resolutionUnit (vectGamma K)))
        (vectGamma.scalarCell K E a) :=
  congrArg (objMap (closedCellsMap 1 (symmMonoidalFun.resolutionUnit (vectGamma K))))
    (gammaNerve.objMap_ofLoop_unitLoop (tensorFamilyGamma K) (TensorFamily.scalarEnd E a))

/-- In the vector spaces over a field two scalars have images in one component only when they
are equal: the numerical invariants are kept. -/
theorem π₀_mk_loopComparison_scalarLoop_iff (K : Type u) [Field K] (E : TensorFamily K 0)
    (a b : K) :
    SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
        (vectGamma.scalarLoop K E a)) =
      SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
        (vectGamma.scalarLoop K E b)) ↔ a = b := by
  rw [objMap_loopComparison_scalarLoop, objMap_loopComparison_scalarLoop]
  refine ⟨fun h => (vectGamma.bijective_π₀_mk_scalarCell K E).1
    (closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq 1 (vectGamma K)
      (gammaNerve.kanComplex_obj_obj (tensorFamilyGamma K)) h), fun h => by rw [h]⟩

/-- The paths on the ends matter: the cells under the images of two nonzero scalars lie in one
component, while the images do so only for equal scalars. -/
theorem toCell_loopComparison_scalarLoop_eq_and_ne (K : Type u) [Field K] (E : TensorFamily K 0)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (symmMonoidalFun.resolution (vectGamma K))
          (zeroIndex 0)).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
          (vectGamma.scalarLoop K E a))) =
      SSet.π₀.mk ((closedCells.toCell (n := 0) 1 (symmMonoidalFun.resolution (vectGamma K))
          (zeroIndex 0)).app (op ⦋0⦌)
        (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
          (vectGamma.scalarLoop K E b))) ∧
    SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
        (vectGamma.scalarLoop K E a)) ≠
      SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison 1 (vectGamma K) (isoNervePoint E))
        (vectGamma.scalarLoop K E b)) := by
  refine ⟨?_, fun h => hab ((π₀_mk_loopComparison_scalarLoop_iff K E a b).1 h)⟩
  rw [objMap_loopComparison_scalarLoop, objMap_loopComparison_scalarLoop]
  exact closedCells.π₀_mk_toCell_closedCellsMap_eq 1 _
    (vectGamma.π₀_mk_toCell_scalarCell_eq K E ha hb)

/-- Contractibility of the unit part is needed: in the constant functor at a set, the closed
cell on a point other than `e` is not, up to paths, the image of a loop at `e`. -/
theorem forall_loop_π₀_mk_loopComparison_ne (S : Type u) {x y : S} (hxy : x ≠ y)
    (ℓ : (iteratedLooping 1 (n := 0)
      ((((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)))).obj
        (1 : ℕ))
      (gammaBase ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))) x (1 : ℕ))).Obj) :
    SSet.π₀.mk (objMap (symmMonoidalFun.loopComparison 1 (n := 0) ((Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))) x) ℓ) ≠
      SSet.π₀.mk (objMap (closedCellsMap 1 (symmMonoidalFun.resolutionUnit
          ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)))))
        (objMap (closedCells.ofLoop 1 (n := 0) ((Functor.const SegalGamma).obj
            (NUpleSimplicialSpace.const (0 + 1) (discrete.obj S))) y)
          (iteratedLooping.base 1 _ _))) := by
  intro h
  let X := NUpleSimplicialSpace.const (0 + 1) (discrete.obj S)
  have h₁ := closedCells.π₀_mk_eq_of_π₀_mk_closedCellsMap_resolutionUnit_eq 1
    ((Functor.const SegalGamma).obj X) (fun _ _ => discrete_kanComplex _) h
  let τ := closedCells.toCell 1 (n := 0) ((Functor.const SegalGamma).obj X) (zeroIndex 0)
  have hτ : ∀ (z : S) (v : (iteratedLooping 1 (n := 0) X z).Obj),
      τ.app (op ⦋0⦌) (objMap (closedCells.ofLoop 1 ((Functor.const SegalGamma).obj X) z) v) = z := by
    intro z v
    refine (congrArg (fun t => t.app (op ⦋0⦌) v)
      (closedCells.ofLoop_app_toCell 1 ((Functor.const SegalGamma).obj X) z (zeroIndex 0))).trans ?_
    have hc := congrArg (fun φ => φ.app (op ⦋0⦌) v)
      (((hasConstantPaths_discrete S).tensor (hasConstantPaths_discrete S)).hoPullback_condition
        ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0)))
        ((lift (X.objPoint z) (X.objPoint z)).app (op (zeroIndex 0))))
    exact congrArg Prod.fst hc
  have h₂ := (SSet.mapπ₀_mk τ _).symm.trans
    ((congrArg (SSet.mapπ₀ τ) h₁).trans (SSet.mapπ₀_mk τ _))
  have h₃ := congrArg (π₀DiscreteEquiv S) (((congrArg SSet.π₀.mk (hτ x ℓ)).symm.trans h₂).trans
    (congrArg SSet.π₀.mk (hτ y _)))
  rw [π₀DiscreteEquiv_mk, π₀DiscreteEquiv_mk] at h₃
  exact hxy h₃

end LoopComparisonSanity

end HigherCat
