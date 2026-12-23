import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellStep
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.FormsRanges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.SingleCell
import Canon.Lemmas.DerivedGeometry.ClosedSupport.CellBaseChange

/-!
# Forms with coefficients in the finite stages of a cell extension

An extension of `R` by cells of degree `n` is exhausted by the extensions by finitely many of the
cells.  Their forms map injectively, reach every form, and adjoining one more cell has cell
coordinates with the opposite of the cell as generator.

* `DerivedGeometry.finiteStage`, with `finiteStageBase`, `finiteStageIncl`, `finiteStageStep`.
* `DerivedGeometry.finiteStageCoordinates`: the coordinates of one more cell.
* `DerivedGeometry.classTerm_eq_constants_mul`: the class with a coefficient as a product.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat
open DerivedGeometry.CellCoordinates (mapForms Level)

noncomputable section

namespace DerivedGeometry

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k]

/-- A class with a coefficient is the product of the constant and the class of the simplex. -/
theorem classTerm_eq_constants_mul (T : CommDGAlgCat.{u} k) (n : ℕ) (a : T.obj.carrier) :
    classTerm T n a = (constants T (op ⦋n⦌)).hom.toAlgHom a * simplexClass T n := by
  have key : ∀ (P : CommDGAlgCat.{u} k) (w : P.obj.carrier),
      (tm a w : TensorCarrier T P) = tm a 1 * tm 1 w := fun P w => by
    rw [tm_mul _ _ (SetLike.one_mem_graded P.obj.deg) (SetLike.one_mem_graded T.obj.deg), zero_mul,
      Int.negOnePow_zero, Units.val_one, one_smul, mul_one, one_mul]
  exact key ((polynomialForms k).obj (op ⦋n⦌)) (PolynomialForm.relativeClass k n)

/-- Maps of algebras keep the class of the simplex. -/
theorem mapForms_simplexClass {S T : CommDGAlgCat.{u} k} (i : S ⟶ T) (n : ℕ) :
    mapForms i (op ⦋n⦌) (simplexClass S n) = simplexClass T n :=
  congrArg (fun f : (polynomialForms k).obj (op ⦋n⦌) ⟶ (tensorForms T).obj (op ⦋n⦌) =>
    f.hom.toAlgHom (PolynomialForm.relativeClass k n)) (formsIncl_tensorFormsHom i (op ⦋n⦌))

/-- A subalgebra of an extension with the base and the cells is everything. -/
theorem CellExtension.eq_top_of_incl_gen_mem [Algebra ℚ k] {B : CommDGAlgCat.{u} k}
    {E : CellExtension B}
    (T : Subalgebra k E.total.obj.carrier) (hB : ∀ a, E.incl.hom.toAlgHom a ∈ T)
    (hgen : ∀ i, E.gen i ∈ T) : T = ⊤ :=
  eq_top_iff.2 fun x _ => FreeExtension.induction_on (C := fun p => p ∈ T) (one_mem T)
    (fun _ _ => add_mem) (fun a _ hp => mul_mem (hB a) hp) (fun i _ hp => mul_mem (hgen i) hp) x

variable [Algebra ℚ k] {R : CommDGAlgCat.{u} k} {n : ℕ} {J : Type u} (z : J → R.obj.carrier)
  (hz : ∀ j, z j ∈ R.obj.deg ((n : ℤ) - 1)) (hdz : ∀ j, R.obj.d (z j) = 0)

/-- The extension by all the cells. -/
abbrev allCells : CellExtension R :=
  CellExtension.ofCycles R (fun _ : J => n) z hz hdz

variable (F G : Finset J)

/-- The extension by the cells of a finite set. -/
abbrev finiteCells : CellExtension R :=
  CellExtension.ofCycles R (fun _ : {j // j ∈ F} => n) (fun j => z j.1) (fun j => hz j.1)
    fun j => hdz j.1

/-- The finite stage. -/
abbrev finiteStage : CommDGAlgCat.{u} k :=
  (finiteCells z hz hdz F).total

/-- The base in a finite stage. -/
abbrev finiteStageBase : R ⟶ finiteStage z hz hdz F :=
  (finiteCells z hz hdz F).incl

/-- A finite stage in the whole extension. -/
def finiteStageIncl : finiteStage z hz hdz F ⟶ (allCells z hz hdz).total :=
  CellExtension.liftCycles _ _ _ _ (allCells z hz hdz).incl
    (y := fun j => (allCells z hz hdz).gen j.1) (fun j => (allCells z hz hdz).gen_mem j.1)
    fun j => CellExtension.ofCycles_d_gen _ _ hz hdz j.1

theorem finiteStageBase_incl :
    finiteStageBase z hz hdz F ≫ finiteStageIncl z hz hdz F = (allCells z hz hdz).incl :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem finiteStageIncl_gen (j : {j // j ∈ F}) :
    (finiteStageIncl z hz hdz F).hom.toAlgHom ((finiteCells z hz hdz F).gen j) =
      (allCells z hz hdz).gen j.1 :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ j

variable {F G}

/-- A finite stage in a larger one. -/
def finiteStageStep (h : F ≤ G) : finiteStage z hz hdz F ⟶ finiteStage z hz hdz G :=
  CellExtension.liftCycles _ _ _ _ (finiteStageBase z hz hdz G)
    (y := fun j => (finiteCells z hz hdz G).gen ⟨j.1, h j.2⟩)
    (fun j => (finiteCells z hz hdz G).gen_mem ⟨j.1, h j.2⟩)
    fun j => CellExtension.ofCycles_d_gen _ _ (fun l : {j // j ∈ G} => hz l.1)
      (fun l => hdz l.1) ⟨j.1, h j.2⟩

theorem finiteStageBase_step (h : F ≤ G) :
    finiteStageBase z hz hdz F ≫ finiteStageStep z hz hdz h = finiteStageBase z hz hdz G :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem finiteStageStep_gen (h : F ≤ G) (j : {j // j ∈ F}) :
    (finiteStageStep z hz hdz h).hom.toAlgHom ((finiteCells z hz hdz F).gen j) =
      (finiteCells z hz hdz G).gen ⟨j.1, h j.2⟩ :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ j

theorem finiteStageStep_incl (h : F ≤ G) :
    finiteStageStep z hz hdz h ≫ finiteStageIncl z hz hdz G = finiteStageIncl z hz hdz F := by
  refine CellExtension.hom_ext (E := finiteCells z hz hdz F) ?_ fun j => ?_
  · rw [← Category.assoc, finiteStageBase_step, finiteStageBase_incl, finiteStageBase_incl]
  · exact (congrArg (finiteStageIncl z hz hdz G).hom.toAlgHom
      (finiteStageStep_gen z hz hdz h j)).trans ((finiteStageIncl_gen z hz hdz G _).trans
        (finiteStageIncl_gen z hz hdz F j).symm)

variable (F)

open Classical in
/-- The value at a cell of the retraction to a finite stage. -/
def retractCell (j : J) : (finiteStage z hz hdz F).obj.carrier :=
  if h : j ∈ F then (finiteCells z hz hdz F).gen ⟨j, h⟩ else 0

theorem retractCell_mem (j : (allCells z hz hdz).Index) :
    retractCell z hz hdz F j ∈
      (finiteStage z hz hdz F).obj.deg ((allCells z hz hdz).degree j : ℤ) := by
  rw [retractCell]
  split_ifs with h
  · exact (finiteCells z hz hdz F).gen_mem ⟨j, h⟩
  · exact zero_mem _

/-- The retraction of the whole extension to a finite stage, as graded algebras. -/
def finiteStageRetract :
    (allCells z hz hdz).total.obj.carrier →ₐ[k] (finiteStage z hz hdz F).obj.carrier :=
  CellExtension.algLift (E := allCells z hz hdz) (finiteStageBase z hz hdz F).hom.toAlgHom
    (finiteStageBase z hz hdz F).hom.map_mem (retractCell_mem z hz hdz F)

theorem finiteStageRetract_base (b : R.obj.carrier) :
    finiteStageRetract z hz hdz F ((allCells z hz hdz).incl.hom.toAlgHom b) =
      (finiteStageBase z hz hdz F).hom.toAlgHom b :=
  CellExtension.algLift_incl (E := allCells z hz hdz) _
    (finiteStageBase z hz hdz F).hom.map_mem (retractCell_mem z hz hdz F) b

theorem finiteStageRetract_gen (j : {j // j ∈ F}) :
    finiteStageRetract z hz hdz F ((allCells z hz hdz).gen j.1) =
      (finiteCells z hz hdz F).gen j :=
  (CellExtension.algLift_gen (E := allCells z hz hdz) _
    (finiteStageBase z hz hdz F).hom.map_mem (retractCell_mem z hz hdz F) j.1).trans (dif_pos j.2)

theorem finiteStageRetract_incl (a : (finiteStage z hz hdz F).obj.carrier) :
    finiteStageRetract z hz hdz F ((finiteStageIncl z hz hdz F).hom.toAlgHom a) = a := by
  refine DFunLike.congr_fun (CellExtension.algHom_ext (E := finiteCells z hz hdz F)
    (φ := (finiteStageRetract z hz hdz F).comp (finiteStageIncl z hz hdz F).hom.toAlgHom)
    (ψ := AlgHom.id k _) (fun b => ?_) fun j => ?_) a
  · refine (congrArg (finiteStageRetract z hz hdz F) (congrArg
      (fun f : R ⟶ _ => f.hom.toAlgHom b) (finiteStageBase_incl z hz hdz F))).trans ?_
    exact finiteStageRetract_base z hz hdz F b
  · refine (congrArg (finiteStageRetract z hz hdz F) (finiteStageIncl_gen z hz hdz F j)).trans ?_
    exact finiteStageRetract_gen z hz hdz F j

/-- The forms of a finite stage inject into those of the whole extension. -/
theorem injective_mapForms_finiteStageIncl (d : SimplexCategoryᵒᵖ) :
    Function.Injective (mapForms (finiteStageIncl z hz hdz F) d) :=
  mapForms_injective (finiteStageRetract z hz hdz F).toLinearMap
    (finiteStageRetract_incl z hz hdz F) d

variable {F}

theorem finiteStageRetract_step_incl (h : F ≤ G) (a : (finiteStage z hz hdz F).obj.carrier) :
    finiteStageRetract z hz hdz F ((finiteStageIncl z hz hdz G).hom.toAlgHom
      ((finiteStageStep z hz hdz h).hom.toAlgHom a)) = a := by
  have e : (finiteStageIncl z hz hdz G).hom.toAlgHom
      ((finiteStageStep z hz hdz h).hom.toAlgHom a) =
      (finiteStageIncl z hz hdz F).hom.toAlgHom a :=
    congrArg (fun f : finiteStage z hz hdz F ⟶ (allCells z hz hdz).total => f.hom.toAlgHom a)
      (finiteStageStep_incl z hz hdz h)
  rw [e]
  exact finiteStageRetract_incl z hz hdz F a

/-- The forms of a finite stage inject into those of a larger one. -/
theorem injective_mapForms_finiteStageStep (h : F ≤ G) (d : SimplexCategoryᵒᵖ) :
    Function.Injective (mapForms (finiteStageStep z hz hdz h) d) :=
  mapForms_injective (i := finiteStageStep z hz hdz h)
    ((finiteStageRetract z hz hdz F).toLinearMap ∘ₗ
      (finiteStageIncl z hz hdz G).hom.toAlgHom.toLinearMap)
    (finiteStageRetract_step_incl z hz hdz h) d

/-- Every element comes from all large finite stages. -/
theorem exists_finiteStageIncl_eq (a : (allCells z hz hdz).total.obj.carrier) :
    ∃ F : Finset J, ∀ G, F ≤ G → ∃ b, (finiteStageIncl z hz hdz G).hom.toAlgHom b = a := by
  classical
  let S : Finset J → Subalgebra k (allCells z hz hdz).total.obj.carrier :=
    fun G => (finiteStageIncl z hz hdz G).hom.toAlgHom.range
  have hS : Monotone S := fun F G h => by
    rintro _ ⟨b, rfl⟩
    exact ⟨(finiteStageStep z hz hdz h).hom.toAlgHom b, congrArg
      (fun f : finiteStage z hz hdz F ⟶ _ => f.hom.toAlgHom b) (finiteStageStep_incl z hz hdz h)⟩
  have h : (⨆ G, S G) = ⊤ := CellExtension.eq_top_of_incl_gen_mem _
    (fun b => le_iSup S ∅ ⟨_, congrArg (fun f : R ⟶ _ => f.hom.toAlgHom b)
      (finiteStageBase_incl z hz hdz ∅)⟩)
    fun j => le_iSup S {j} ⟨_, finiteStageIncl_gen z hz hdz {j} ⟨j, Finset.mem_singleton_self j⟩⟩
  have ha : a ∈ (⨆ G, S G : Subalgebra k _) := by rw [h]; exact Algebra.mem_top
  rw [← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hS.directed_le, Set.mem_iUnion] at ha
  obtain ⟨F, hF⟩ := ha
  exact ⟨F, fun G hG => hS hG hF⟩

/-- Every form comes from all large finite stages. -/
theorem exists_mapForms_finiteStageIncl_eq {d : SimplexCategoryᵒᵖ}
    (x : (Level (allCells z hz hdz).total d).obj.carrier) :
    ∃ F : Finset J, ∀ G, F ≤ G → ∃ y, mapForms (finiteStageIncl z hz hdz G) d y = x := by
  classical
  exact exists_mapForms_eq_of_exhausted (finiteStageIncl z hz hdz)
    (exists_finiteStageIncl_eq z hz hdz) x

/-- The stage without cells is the base. -/
theorem bijective_finiteStageBase_empty :
    Function.Bijective (finiteStageBase z hz hdz ∅).hom.toAlgHom := by
  let E := finiteCells z hz hdz ∅
  have e : ∀ i : E.Index, False := fun i => Finset.notMem_empty i.1 i.2
  let ρ := CellExtension.algLift (E := E) (A := R) (AlgHom.id k _) (fun h => h)
    (x := fun i => (e i).elim) fun i => (e i).elim
  have h : ∀ a, ρ (E.incl.hom.toAlgHom a) = a := CellExtension.algLift_incl _ _ _
  refine ⟨Function.LeftInverse.injective h, fun x => ⟨ρ x, ?_⟩⟩
  exact DFunLike.congr_fun (CellExtension.algHom_ext (E := E)
    (φ := E.incl.hom.toAlgHom.comp ρ) (ψ := AlgHom.id k _)
    (fun a => congrArg E.incl.hom.toAlgHom (h a)) fun i => (e i).elim) x

/-- A finite stage of a connective algebra is connective. -/
theorem finiteStage_eq_zero_of_neg (hR : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0)
    (F : Finset J) : ∀ m : ℤ, m < 0 → ∀ a ∈ (finiteStage z hz hdz F).obj.deg m, a = 0 :=
  (finiteCells z hz hdz F).eq_zero_of_neg hR

section OneMore

variable (F : Finset J) (j : J)

theorem finiteStageBase_cycle_mem :
    (finiteStageBase z hz hdz F).hom.toAlgHom (z j) ∈
      (finiteStage z hz hdz F).obj.deg ((n : ℤ) - 1) :=
  (finiteStageBase z hz hdz F).hom.map_mem (hz j)

theorem d_finiteStageBase_cycle :
    (finiteStage z hz hdz F).obj.d ((finiteStageBase z hz hdz F).hom.toAlgHom (z j)) = 0 :=
  ((finiteStageBase z hz hdz F).hom.map_d (z j)).symm.trans
    ((congrArg _ (hdz j)).trans (map_zero _))


/-- The extension of a finite stage by one more cell. -/
abbrev oneMoreCell : CellExtension (finiteStage z hz hdz F) :=
  CellCoordinates.singleExtension (finiteStage z hz hdz F) n
    ((finiteStageBase z hz hdz F).hom.toAlgHom (z j)) (finiteStageBase_cycle_mem z hz hdz F j)
    (d_finiteStageBase_cycle z hz hdz F j)

/-- The new cell. -/
abbrev newCell : (oneMoreCell z hz hdz F j).total.obj.carrier :=
  (oneMoreCell z hz hdz F j).gen PUnit.unit

theorem d_newCell : (oneMoreCell z hz hdz F j).total.obj.d (newCell z hz hdz F j) =
    (oneMoreCell z hz hdz F j).incl.hom.toAlgHom
      ((finiteStageBase z hz hdz F).hom.toAlgHom (z j)) :=
  CellExtension.ofCycles_d_gen (fun _ : PUnit.{u + 1} => n)
    (fun _ => (finiteStageBase z hz hdz F).hom.toAlgHom (z j))
    (fun _ => finiteStageBase_cycle_mem z hz hdz F j)
    (fun _ => d_finiteStageBase_cycle z hz hdz F j) PUnit.unit

variable [DecidableEq J]

/-- One more cell gives the next stage. -/
def ofOneMoreCell : (oneMoreCell z hz hdz F j).total ⟶ finiteStage z hz hdz (insert j F) :=
  CellExtension.liftCycles (fun _ : PUnit.{u + 1} => n)
    (fun _ => (finiteStageBase z hz hdz F).hom.toAlgHom (z j))
    (fun _ => finiteStageBase_cycle_mem z hz hdz F j)
    (fun _ => d_finiteStageBase_cycle z hz hdz F j)
    (finiteStageStep z hz hdz (Finset.subset_insert j F))
    (y := fun _ => (finiteCells z hz hdz (insert j F)).gen ⟨j, Finset.mem_insert_self j F⟩)
    (fun _ => (finiteCells z hz hdz (insert j F)).gen_mem ⟨j, _⟩)
    fun _ => (CellExtension.ofCycles_d_gen _ _ (fun l : {l // l ∈ insert j F} => hz l.1)
      (fun l => hdz l.1) ⟨j, Finset.mem_insert_self j F⟩).trans
        (congrArg (fun f : R ⟶ _ => f.hom.toAlgHom (z j))
          (finiteStageBase_step z hz hdz (Finset.subset_insert j F))).symm

theorem incl_ofOneMoreCell :
    (oneMoreCell z hz hdz F j).incl ≫ ofOneMoreCell z hz hdz F j =
      finiteStageStep z hz hdz (Finset.subset_insert j F) :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem ofOneMoreCell_newCell :
    (ofOneMoreCell z hz hdz F j).hom.toAlgHom (newCell z hz hdz F j) =
      (finiteCells z hz hdz (insert j F)).gen ⟨j, Finset.mem_insert_self j F⟩ :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ PUnit.unit

/-- The value at a cell of the next stage in one more cell. -/
def nextCell (l : {l // l ∈ insert j F}) : (oneMoreCell z hz hdz F j).total.obj.carrier :=
  if h : l.1 ∈ F then
    (oneMoreCell z hz hdz F j).incl.hom.toAlgHom ((finiteCells z hz hdz F).gen ⟨l.1, h⟩)
  else newCell z hz hdz F j

theorem nextCell_mem (l : {l // l ∈ insert j F}) :
    nextCell z hz hdz F j l ∈ (oneMoreCell z hz hdz F j).total.obj.deg (n : ℤ) := by
  rw [nextCell]
  split_ifs with h
  · exact (oneMoreCell z hz hdz F j).incl.hom.map_mem
      ((finiteCells z hz hdz F).gen_mem ⟨l.1, h⟩)
  · exact (oneMoreCell z hz hdz F j).gen_mem PUnit.unit

theorem d_nextCell (l : {l // l ∈ insert j F}) :
    (oneMoreCell z hz hdz F j).total.obj.d (nextCell z hz hdz F j l) =
      (finiteStageBase z hz hdz F ≫ (oneMoreCell z hz hdz F j).incl).hom.toAlgHom (z l.1) := by
  rw [nextCell]
  split_ifs with h
  · exact ((oneMoreCell z hz hdz F j).incl.hom.map_d _).symm.trans
      (congrArg _ (CellExtension.ofCycles_d_gen _ _ (fun i : {i // i ∈ F} => hz i.1)
        (fun i => hdz i.1) ⟨l.1, h⟩))
  · obtain ⟨l, hl⟩ := l
    obtain rfl : l = j := (Finset.mem_insert.1 hl).resolve_right h
    exact d_newCell z hz hdz F l

/-- The next stage as one more cell. -/
def toOneMoreCell : finiteStage z hz hdz (insert j F) ⟶ (oneMoreCell z hz hdz F j).total :=
  CellExtension.liftCycles (fun _ : {l // l ∈ insert j F} => n) (fun l => z l.1) (fun l => hz l.1)
    (fun l => hdz l.1) (finiteStageBase z hz hdz F ≫ (oneMoreCell z hz hdz F j).incl)
    (nextCell_mem z hz hdz F j) (d_nextCell z hz hdz F j)

theorem base_toOneMoreCell :
    finiteStageBase z hz hdz (insert j F) ≫ toOneMoreCell z hz hdz F j =
      finiteStageBase z hz hdz F ≫ (oneMoreCell z hz hdz F j).incl :=
  CellExtension.incl_liftCycles _ _ _ _ _ _ _

theorem toOneMoreCell_gen (l : {l // l ∈ insert j F}) :
    (toOneMoreCell z hz hdz F j).hom.toAlgHom ((finiteCells z hz hdz (insert j F)).gen l) =
      nextCell z hz hdz F j l :=
  CellExtension.liftCycles_gen _ _ _ _ _ _ _ l

variable {j}

theorem step_toOneMoreCell :
    finiteStageStep z hz hdz (Finset.subset_insert j F) ≫ toOneMoreCell z hz hdz F j =
      (oneMoreCell z hz hdz F j).incl := by
  refine CellExtension.hom_ext (E := finiteCells z hz hdz F) ?_ fun l => ?_
  · rw [← Category.assoc, finiteStageBase_step]
    exact base_toOneMoreCell z hz hdz F j
  · exact (congrArg (toOneMoreCell z hz hdz F j).hom.toAlgHom
      (finiteStageStep_gen z hz hdz (Finset.subset_insert j F) l)).trans
        ((toOneMoreCell_gen z hz hdz F j _).trans (dif_pos l.2))

/-- One more cell and the next stage are isomorphic. -/
def oneMoreCellIso (hj : j ∉ F) :
    (oneMoreCell z hz hdz F j).total ≅ finiteStage z hz hdz (insert j F) where
  hom := ofOneMoreCell z hz hdz F j
  inv := toOneMoreCell z hz hdz F j
  hom_inv_id := by
    refine CellExtension.hom_ext (E := oneMoreCell z hz hdz F j) ?_ fun i => ?_
    · rw [Category.comp_id, ← Category.assoc, incl_ofOneMoreCell, step_toOneMoreCell]
    · exact ((congrArg (toOneMoreCell z hz hdz F j).hom.toAlgHom
        (ofOneMoreCell_newCell z hz hdz F j)).trans
          ((toOneMoreCell_gen z hz hdz F j _).trans (dif_neg hj)))
  inv_hom_id := by
    refine CellExtension.hom_ext (E := finiteCells z hz hdz (insert j F)) ?_ fun l => ?_
    · rw [Category.comp_id, ← Category.assoc, base_toOneMoreCell, Category.assoc,
        incl_ofOneMoreCell, finiteStageBase_step]
    · refine (congrArg (ofOneMoreCell z hz hdz F j).hom.toAlgHom
        (toOneMoreCell_gen z hz hdz F j l)).trans ?_
      rw [nextCell]
      obtain ⟨l, hl⟩ := l
      split_ifs with h
      · exact (congrArg (fun f : finiteStage z hz hdz F ⟶ _ =>
          f.hom.toAlgHom ((finiteCells z hz hdz F).gen ⟨l, h⟩))
            (incl_ofOneMoreCell z hz hdz F j)).trans (finiteStageStep_gen z hz hdz _ _)
      · obtain rfl : l = j := (Finset.mem_insert.1 hl).resolve_right h
        exact ofOneMoreCell_newCell z hz hdz F l

/-- **The coordinates of one more cell**: the generator is the opposite of the cell. -/
def finiteStageCoordinates (hj : j ∉ F) :
    CellCoordinates (finiteStageStep z hz hdz (Finset.subset_insert j F)) n :=
  (CellCoordinates.singleCell (finiteStage z hz hdz F) n
    ((finiteStageBase z hz hdz F).hom.toAlgHom (z j)) (finiteStageBase_cycle_mem z hz hdz F j)
    (d_finiteStageBase_cycle z hz hdz F j)).ofIso
    (oneMoreCellIso z hz hdz F hj) (incl_ofOneMoreCell z hz hdz F j)

theorem finiteStageIncl_coordinates_gen (hj : j ∉ F) :
    (finiteStageIncl z hz hdz (insert j F)).hom.toAlgHom
      (finiteStageCoordinates z hz hdz F hj).gen = -(allCells z hz hdz).gen j := by
  show (finiteStageIncl z hz hdz (insert j F)).hom.toAlgHom
    ((ofOneMoreCell z hz hdz F j).hom.toAlgHom (-newCell z hz hdz F j)) = _
  rw [map_neg, map_neg]
  exact congrArg Neg.neg ((congrArg (finiteStageIncl z hz hdz (insert j F)).hom.toAlgHom
    (ofOneMoreCell_newCell z hz hdz F j)).trans (finiteStageIncl_gen z hz hdz _ _))

end OneMore

end DerivedGeometry

end
