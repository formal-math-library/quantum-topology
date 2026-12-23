import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.LevelPoints
import Canon.Lemmas.HigherCat.UnderlyingSegalZero
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.Cartesian

/-!
# Adjoints for higher cells in the underlying n-fold Segal space

The cells of degree `j + 1` of the underlying n-fold Segal space of `X` are, up to paths, images
of cells of degree `j` of the underlying n-fold Segal spaces of the spaces of arrows of `X`. So
adjoints for the cells of all degrees follow from adjoints for the cells of degree one in the
iterated spaces of arrows.

## Main results

* `HigherCat.Bridge.exists_π₀_eq_underlyingSegal_map_homToRestrict`
* `HigherCat.Bridge.admitsAdjointCells_cells_succ_underlyingSegal`
* `HigherCat.Bridge.admitsAdjointCells_underlyingSegal`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

variable {n : ℕ}

section Components

variable (X : NUpleSimplicialSpace.{u} (n + 1)) (hX : ∀ k, SSet.KanComplex (X.obj k))

include hX in
/-- The levels of the squares of the space of objects are Kan complexes. -/
theorem kanComplex_objectPairs (k : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((objectPairs X).obj k) :=
  have : SSet.KanComplex ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n))) :=
    hX (op ((consFunctor n).obj (⦋0⦌, zeroIndex n)))
  kanComplex_vertexPower (op ⦋1⦌) ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n)))

/-- The squares of the space of objects form an essentially constant diagram. -/
theorem isEssentiallyConstant_objectPairs : IsEssentiallyConstant (objectPairs X) := fun l => by
  show IsWeakEquivalence ((vertexPower.obj (op ⦋1⦌)).map (𝟙 _))
  rw [CategoryTheory.Functor.map_id]
  exact isWeakEquivalence_id _

/-- Every point of the square of the space of objects is the pair of two objects. -/
theorem exists_objPair_eq (q : (vertexPower.obj (op ⦋1⦌)).obj
      ((X.curry.obj (op ⦋0⦌)).obj (op (zeroIndex n))) _⦋0⦌) :
    ∃ x y, ((objPair X x y).app (op (zeroIndex n))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = q := by
  let r : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) := fun i =>
    SimplexCategory.const _ _ 0
  have hr : r ≫ toZero _ = 𝟙 _ := hom_zeroIndex_ext _ _
  have hr' : toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n)) ≫ r = 𝟙 _ := funext fun i => by
    have : ∀ s : SimplexCategory, s = ⦋0⦌ → ∀ α β : s ⟶ s, α = β := by
      rintro _ rfl α β
      exact SimplexCategory.hom_zero_zero α ▸ (SimplexCategory.hom_zero_zero β).symm
    exact this _ (by cases i using Fin.cases <;> rfl) _ _
  let o : Fin 2 → X.Obj := fun v => (X.map r.op).app (op ⦋0⦌) (q v)
  refine ⟨o 0, o 1, funext fun (v : Fin 2) => ?_⟩
  have key : ∀ w : Fin 2, ((X.objPoint (o w)).app (op (zeroIndex n))).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) = q w := fun w => by
    refine ((SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
        (SSet.yonedaEquiv_const _))).trans ?_
    refine (map_app_map_app X r _ (q w)).trans ?_
    rw [hr', op_id, X.map_id]
    rfl
  fin_cases v
  · exact key 0
  · exact key 1

end Components

/-- Every component of a level of the underlying n-fold Segal space of the level `1` of the
step is the image of a component for the space of arrows between two objects. -/
theorem exists_π₀_eq_underlyingSegal_map_homToRestrict (X : NUpleSimplicialSpace.{u} (n + 2))
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (p : (((underlyingSegal (n + 1)).obj
      (((restrictObjects (n + 1)).obj X.curry).obj (op ⦋1⦌))).obj k) _⦋0⦌) :
    ∃ (x y : X.Obj) (z : (((underlyingSegal (n + 1)).obj (X.homSpace x y)).obj k) _⦋0⦌),
      SSet.π₀.mk ((((underlyingSegal (n + 1)).map (homToRestrict X x y)).app k).app (op ⦋0⦌) z) =
        SSet.π₀.mk p := by
  have kQ := kanComplex_objectPairs X hX
  have kR : ∀ l, SSet.KanComplex ((((restrictObjects (n + 1)).obj X.curry).obj (op ⦋1⦌)).obj l) :=
    fun l => kanComplex_restrictObjects_obj_obj _
      (fun a κ => hX (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))) _ l
  have kpt : ∀ l, SSet.KanComplex (((Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj l) := fun _ => kanComplex_stdSimplex_zero
  have := kanComplex_underlyingSegal_obj (n + 1) _ kQ k
  have := kanComplex_underlyingSegal_obj (n + 1) _ kR k
  have := kanComplex_underlyingSegal_obj (n + 1) _ kpt k
  have hess := isEssentiallyConstant_underlyingSegal (n + 1) _ kQ
    (isEssentiallyConstant_objectPairs X)
  obtain ⟨e, he⟩ := (hess k.unop).bijective_mapπ₀.2
    (SSet.π₀.mk ((((underlyingSegal (n + 1)).map (restrictToPairs X)).app k).app (op ⦋0⦌) p))
  obtain ⟨e₀, rfl⟩ := SSet.π₀.mk_surjective e
  rw [SSet.mapπ₀_mk] at he
  obtain ⟨x, y, hxy⟩ := exists_objPair_eq X
    ((((underlyingSegalCounit (n + 1)).app (objectPairs X)).app (op (zeroIndex (n + 1)))).app
      (op ⦋0⦌) e₀)
  obtain ⟨d, hd⟩ := (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) _
    kpt).bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
  obtain ⟨d₀, rfl⟩ := SSet.π₀.mk_surjective d
  rw [SSet.mapπ₀_mk] at hd
  have hb : SSet.π₀.mk ((((underlyingSegal (n + 1)).map (objPair X x y)).app
      (op (zeroIndex (n + 1)))).app (op ⦋0⦌) d₀) = SSet.π₀.mk e₀ := by
    refine (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) _
      kQ).bijective_mapπ₀.1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← hxy]
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg (fun t =>
      (t.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) d₀)
        ((underlyingSegalCounit (n + 1)).naturality (objPair X x y)))) ?_
    refine (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      ((objPair X x y).app (op (zeroIndex (n + 1))))) hd).trans ?_)
    exact SSet.mapπ₀_mk _ _
  have hk : SSet.π₀.mk
        ((((underlyingSegal (n + 1)).map (restrictToPairs X)).app k).app (op ⦋0⦌) p) =
      SSet.π₀.mk ((((underlyingSegal (n + 1)).map (objPair X x y)).app k).app (op ⦋0⦌)
        ((((underlyingSegal (n + 1)).obj _).map (toZero k.unop).op).app (op ⦋0⦌) d₀)) := by
    rw [← he]
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀
      (((underlyingSegal (n + 1)).obj (objectPairs X)).map (toZero k.unop).op)) hb).symm.trans
        (SSet.mapπ₀_mk _ _))).trans ?_
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) d₀)
      (((underlyingSegal (n + 1)).map (objPair X x y)).naturality (toZero k.unop).op).symm)
  obtain ⟨w, hw⟩ := exists_hoPullback_point _ _ hk
  have sq := preservesHomotopyCartesian_underlyingSegal (n + 1)
    (homToRestrict_restrictToPairs X x y) (kanComplex_homSpace_obj hX x y) kR kpt kQ
    (isHomotopyPullback_homToRestrict X x y hX) k
  obtain ⟨z, hz⟩ := sq.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨z₀, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨x, y, z₀, ?_⟩
  have h' := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, hw] at h'
  refine Eq.trans ?_ h'
  exact congrArg SSet.π₀.mk
    (congrArg (fun t => t.app (op ⦋0⦌) z₀) (hoPullback.lift_fst sq.w)).symm

/-- A level of a simplicial object as the part of the diagram joined from it with first index
fixed. -/
def joinFirstLevel (W : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    W.obj (op ⦋1⦌) ⟶ (Prod.sectR ⦋1⦌ _ ⋙ Canon.MultiSimplex.cons n).op ⋙ (joinFirst n).obj W where
  app _ := 𝟙 _
  naturality k l ψ := by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (W.obj (op ⦋1⦌)).map ψ = (W.map (𝟙 (op ⦋1⦌))).app k ≫ (W.obj (op ⦋1⦌)).map ψ
    rw [CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm

/-- The cells of the level `1` as cells one degree up of the joined diagram. -/
def joinFirstCellsMap {j : ℕ} (hj : 0 < j) (W : SimplicialObject (NUpleSimplicialSpace.{u} n)) :
    (W.obj (op ⦋1⦌)).cells j ⟶ ((joinFirst n).obj W).cells (j + 1) :=
  cellsMap j (joinFirstLevel W) ≫ Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerRight (NatTrans.op (cellIndexSuccIso j n hj).inv) ((joinFirst n).obj W)))

/-- Adjoints for the cells of degree `j` of the level `1` give them for the cells of degree
`j + 1` of the joined diagram. -/
theorem admitsAdjointCells_cells_succ_joinFirst {j : ℕ} (hj : 0 < j)
    (W : SimplicialObject (NUpleSimplicialSpace.{u} n))
    (h : AdmitsAdjointCells ((W.obj (op ⦋1⦌)).cells j)) :
    AdmitsAdjointCells (((joinFirst n).obj W).cells (j + 1)) := by
  intro c
  let m := (cellIndexSuccIso j n hj).app (⦋1⦌, ⦋0⦌)
  refine (((h ((((joinFirst n).obj W).map m.hom.op).app (op ⦋0⦌) c)).map
    (joinFirstCellsMap hj W)).congr (congrArg SSet.π₀.mk ?_) :)
  refine (map_app_map_app ((joinFirst n).obj W) m.hom m.inv c).trans ?_
  rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Adjoints for the cells of degree `j` in the spaces of arrows give them for the cells of
degree `j + 1`. -/
theorem admitsAdjointCells_cells_succ_underlyingSegal {j : ℕ} (hj : 0 < j)
    (X : NUpleSimplicialSpace.{u} (n + 2)) (hX : ∀ k, SSet.KanComplex (X.obj k))
    (h : ∀ x y : X.Obj,
      AdmitsAdjointCells (((underlyingSegal (n + 1)).obj (X.homSpace x y)).cells j)) :
    AdmitsAdjointCells (((underlyingSegal (n + 2)).obj X).cells (j + 1)) := by
  have key : AdmitsAdjointCells (((underlyingSegal (n + 1)).obj
      (((restrictObjects (n + 1)).obj X.curry).obj (op ⦋1⦌))).cells j) := fun c => by
    obtain ⟨x, y, z, hz⟩ := exists_π₀_eq_underlyingSegal_map_homToRestrict X hX _ c
    exact ((h x y z).map
      (cellsMap j ((underlyingSegal (n + 1)).map (homToRestrict X x y)))).congr hz
  rw [underlyingSegal_obj_succ_succ n X]
  exact admitsAdjointCells_cells_succ_joinFirst hj _ key

/-- Adjoints for the cells of the degrees up to `i` follow from a property of uple spaces with
Kan levels that passes to spaces of arrows, one degree down, and gives adjoints for the cells of
degree one. -/
theorem admitsAdjointCells_underlyingSegal
    (P : ℕ → ∀ {N : ℕ}, NUpleSimplicialSpace.{u} N → Prop)
    (kan : ∀ {i N : ℕ} {X : NUpleSimplicialSpace.{u} N}, P i X → ∀ k, SSet.KanComplex (X.obj k))
    (dim : ∀ {i N : ℕ} {X : NUpleSimplicialSpace.{u} N}, P i X → i < N)
    (hom : ∀ {i N : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}, P (i + 1) X → 0 < i →
      ∀ x y : X.Obj, P i (X.homSpace x y))
    (base : ∀ {i N : ℕ} {X : NUpleSimplicialSpace.{u} N}, P i X → 0 < i →
      AdmitsAdjointCells (((underlyingSegal N).obj X).cells 1)) :
    ∀ (j : ℕ) {i N : ℕ} {X : NUpleSimplicialSpace.{u} N}, P i X → 0 < j → j ≤ i →
      AdmitsAdjointCells (((underlyingSegal N).obj X).cells j) := by
  intro j
  induction j with
  | zero => exact fun _ h _ => absurd h (lt_irrefl 0)
  | succ j ih =>
    intro i N X hP _ hi
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact base hP (by omega)
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N by have := dim hP; omega)
    exact admitsAdjointCells_cells_succ_underlyingSegal hj X (kan hP) fun x y =>
      ih (hom hP (by omega) x y) hj (by omega)

end HigherCat.Bridge
