import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellularPoints
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.CellGenerators

/-!
# The family of points of the semifree algebra of a diagram is cellular

The semifree algebra of a diagram of polynomial algebras is free on the cells of its tower, one
for each nondegenerate simplex and variable of its algebra, and at such a simplex a variable goes
to elements of the earlier stages minus the generator times the class of the simplex.

* `DerivedGeometry.cellGenerators p`: the generators of the semifree algebra.
* `DerivedGeometry.cellularCellPoints p`: the cellular structure.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

attribute [local instance] CellExtension.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : SSet.{u}}
  (p : K ⟶ nerve (PolynomialAlgebraCat k))

omit [Algebra ℚ k] in
theorem formsCoefficients_map_sub_classTerm {R S U : CommDGAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ U)
    (n : ℕ) (x : ((tensorForms R).obj (op ⦋n⦌)).obj.carrier) (y : S.obj.carrier) :
    formsCoefficients U n (((tensorFormsHom g).app (op ⦋n⦌)).hom.toAlgHom
        (((tensorFormsHom f).app (op ⦋n⦌)).hom.toAlgHom x - classTerm S n y)) =
      LinearMap.rTensor (PolynomialForm k n)
          (g.hom.toAlgHom.toLinearMap ∘ₗ f.hom.toAlgHom.toLinearMap) (formsCoefficients R n x) -
        g.hom.toAlgHom y ⊗ₜ[k] PolynomialForm.relativeClass k n := by
  rw [map_sub, map_sub, formsCoefficients_tensorFormsHom, formsCoefficients_tensorFormsHom,
    formsCoefficients_tensorFormsHom, formsCoefficients_classTerm, LinearMap.rTensor_tmul,
    ← LinearMap.rTensor_comp_apply]
  rfl

/-- The free generators of the semifree algebra of a diagram. -/
def cellGenerators : FreeGenerators (cellAlgebra p) :=
  (CellTower.extension (diagramTower p)).generators (groundGenerators k)

/-- The generators are the cells of the tower. -/
def cellIndexEquiv : (cellGenerators p).Index ≃
    Σ n : ℕ, Σ τ : K.nonDegenerate n, Fin (diagramSource p τ.1).arity :=
  ofLex.trans (Equiv.emptySum PEmpty (CellTower.extension (diagramTower p)).Index)

theorem degree_cellGenerators (i : (cellGenerators p).Index) :
    (cellGenerators p).degree i = (cellIndexEquiv p i).1 := by
  rcases CellExtension.generators_cases (CellTower.extension (diagramTower p))
    (groundGenerators k) i with ⟨j, -⟩ | ⟨j, rfl⟩
  · exact PEmpty.elim j
  · rfl

theorem gen_cellIndexEquiv_symm {n : ℕ}
    (c : DiagramCell ((diagramTower p).stage n).state) :
    (cellGenerators p).gen ((cellIndexEquiv p).symm ⟨n, c⟩) =
      CellTower.stageGen (diagramTower p) n c :=
  rfl

/-- The `n`-th stage lies in the subalgebra of the generators of degree less than `n`. -/
theorem emb_mem_below : ∀ (n : ℕ) (x : ((diagramTower p).stage n).R.obj.carrier),
    CellTower.emb (diagramTower p) n x ∈ (cellGenerators p).below n := fun n => by
  induction n with
  | zero =>
    intro a
    exact Set.mem_of_eq_of_mem ((CellTower.emb (diagramTower p) 0).commutes (show k from a))
      (Subalgebra.algebraMap_mem _ _)
  | succ n ih =>
    intro x
    let T := diagramTower p
    let _ : LinearOrder (T.cells n).Index := (T.cells n).order
    refine FreeExtension.induction_on
      (C := fun x : (T.cells n).total.obj.carrier =>
        CellTower.emb T (n + 1) x ∈ (cellGenerators p).below (n + 1))
      ?_ (fun x y hx hy => ?_) (fun a x hx => ?_) (fun c x hx => ?_) x
    · exact Set.mem_of_eq_of_mem (map_one (CellTower.emb T (n + 1))) (one_mem _)
    · exact Set.mem_of_eq_of_mem (map_add (CellTower.emb T (n + 1)) x y) (add_mem hx hy)
    · exact Set.mem_of_eq_of_mem (map_mul (CellTower.emb T (n + 1)) _ _) (mul_mem
        (Set.mem_of_eq_of_mem (CellTower.emb_succ_incl T n a)
          ((cellGenerators p).below_mono (Nat.le_succ n) (ih a))) hx)
    · refine Set.mem_of_eq_of_mem (map_mul (CellTower.emb T (n + 1)) _ _) (mul_mem
        (Set.mem_of_eq_of_mem (CellTower.emb_succ_gen T n c) (Algebra.subset_adjoin
          ⟨(cellIndexEquiv p).symm ⟨n, c⟩, ?_, gen_cellIndexEquiv_symm p c⟩)) hx)
      show (cellGenerators p).degree _ < n + 1
      rw [degree_cellGenerators, Equiv.apply_symm_apply]
      exact Nat.lt_succ_self n

/-- The family of points of the semifree algebra of a diagram is cellular. -/
def cellularCellPoints : CellularPoints (cellPoints p) where
  gens := cellGenerators p
  cell := cellIndexEquiv p
  degree_eq := degree_cellGenerators p
  point_X_add_gen n τ i := by
    let T := diagramTower p
    let c : DiagramCell (T.stage n).state := ⟨τ, i⟩
    let E := diagramCells (T.stage n).state
    let φ : (T.stage n).R.obj.carrier →ₗ[k] (cellAlgebra p).obj.carrier :=
      (CellTower.emb T n).toLinearMap
    let ψ : (T.stage n).R.obj.carrier →ₗ[k] ((cellGenerators p).below n).toSubmodule :=
      φ.codRestrict _ (emb_mem_below p n)
    refine ⟨LinearMap.rTensor (PolynomialForm k n) ψ
      (formsCoefficients (T.stage n).R n (cellFiller (T.stage n).state c)), ?_⟩
    rw [gen_cellIndexEquiv_symm p c, cellPoints_point_X, ← LinearMap.rTensor_comp_apply]
    have hψ : ((cellGenerators p).below n).toSubmodule.subtype.comp ψ = φ := rfl
    rw [hψ]
    refine eq_add_of_sub_eq ?_
    show _ = formsCoefficients (cellAlgebra p) n
      (((tensorFormsHom (CellTower.embHom T (n + 1))).app (op ⦋n⦌)).hom.toAlgHom
        (((tensorFormsHom E.incl).app (op ⦋n⦌)).hom.toAlgHom (cellFiller (T.stage n).state c) -
          classTerm E.total n (E.gen c)))
    have hφ : (CellTower.embHom T (n + 1)).hom.toAlgHom.toLinearMap.comp
        E.incl.hom.toAlgHom.toLinearMap = φ :=
      LinearMap.ext fun a => CellTower.emb_succ_incl T n a
    refine Eq.trans ?_
      (formsCoefficients_map_sub_classTerm E.incl (CellTower.embHom T (n + 1)) n _ (E.gen c)).symm
    exact congrArg₂ (fun f g => LinearMap.rTensor (PolynomialForm k n) f
      (formsCoefficients (T.stage n).R n (cellFiller (T.stage n).state c)) -
        g ⊗ₜ[k] PolynomialForm.relativeClass k n) hφ.symm (CellTower.emb_succ_gen T n c).symm

end DerivedGeometry
