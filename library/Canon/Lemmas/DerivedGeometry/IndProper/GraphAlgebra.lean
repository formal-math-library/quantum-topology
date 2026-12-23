import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.Cells.PolynomialExtension
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# The graph of finitely many functions

For cycles `a i` of degree zero of a commutative dg algebra `R` and elements `c i` of an ordinary
algebra `C`, the graph is `R ⊗ C` with an odd generator of differential `c i - a i` for each `i`.
For `C` a polynomial algebra and `c` its variables it retracts onto `R`, and for `C` a field it
is the fibre of `R` at a point of affine space.

## Main definitions

* `DerivedGeometry.graphAlgebra R a C c`, with `graphAlgebra.fromBase` out of `R` and
  `graphAlgebra.fromCoeff` out of `C`;
* `DerivedGeometry.graphAlgebra.map`: functoriality in `C`;
* `DerivedGeometry.graphAlgebra.retraction`: the retraction onto `R`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : CommDGAlgCat.{u} k) {σ : Type u}
  (a : σ → CommDGAlgCat.zeroCycles R)

section

variable (C : Type u) [CommRing C] [Algebra k C] (c : σ → C)

/-- The difference `1 ⊗ c i - a i ⊗ 1`. -/
def graphCycle (i : σ) : (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)).obj.carrier :=
  (CommDGAlgCat.tensorRight R (CommDGAlgCat.ofAlgebra k C)).hom.toAlgHom (c i) -
    (CommDGAlgCat.tensorLeft R (CommDGAlgCat.ofAlgebra k C)).hom.toAlgHom (a i).1

omit [Algebra ℚ k] in
theorem graphCycle_mem (i : σ) : graphCycle R a C c i ∈
    (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)).obj.deg (((1 : ℕ) : ℤ) - 1) := by
  rw [Nat.cast_one, sub_self]
  exact sub_mem ((CommDGAlgCat.tensorRight _ _).hom.map_mem
    (CommDGAlgCat.mem_degreeZeroDeg_zero (c i)))
    ((CommDGAlgCat.tensorLeft _ _).hom.map_mem (a i).2.1)

omit [Algebra ℚ k] in
theorem d_graphCycle (i : σ) :
    (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)).obj.d (graphCycle R a C c i) = 0 := by
  rw [graphCycle, map_sub, ← (CommDGAlgCat.tensorRight _ _).hom.map_d,
    ← (CommDGAlgCat.tensorLeft _ _).hom.map_d, (a i).2.2, map_zero]
  exact (sub_zero _).trans (map_zero _)

/-- The cells of the graph. -/
@[reducible] def graphCells :
    CellExtension (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)) :=
  CellExtension.ofCycles _ (fun _ : σ => 1) (graphCycle R a C c) (graphCycle_mem R a C c)
    (d_graphCycle R a C c)

/-- The graph: `R ⊗ C` with odd generators killing `c i - a i`. -/
abbrev graphAlgebra : CommDGAlgCat.{u} k :=
  (graphCells R a C c).total

namespace graphAlgebra

/-- The map from `R`. -/
def fromBase : R ⟶ graphAlgebra R a C c :=
  CommDGAlgCat.tensorLeft R _ ≫ (graphCells R a C c).incl

/-- The map from `C`. -/
def fromCoeff : CommDGAlgCat.ofAlgebra k C ⟶ graphAlgebra R a C c :=
  CommDGAlgCat.tensorRight R _ ≫ (graphCells R a C c).incl

/-- In the graph `c i` and `a i` differ by the boundary of a generator. -/
theorem exists_d_eq (i : σ) : ∃ e ∈ (graphAlgebra R a C c).obj.deg 1,
    (graphAlgebra R a C c).obj.d e = (fromCoeff R a C c).hom.toAlgHom (c i) -
      (fromBase R a C c).hom.toAlgHom (a i).1 := by
  refine ⟨(graphCells R a C c).gen i, (graphCells R a C c).gen_mem i, ?_⟩
  exact (CellExtension.ofCycles_d_gen _ _ _ _ i).trans
    (map_sub (graphCells R a C c).incl.hom.toAlgHom _ _)

variable {C c} {C' : Type u} [CommRing C'] [Algebra k C'] {c' : σ → C'} (g : C →ₐ[k] C')
  (hg : ∀ i, g (c i) = c' i)

omit [Algebra ℚ k] in
include hg in
theorem tensorMap_graphCycle (i : σ) :
    (CommDGAlgCat.tensorMap (𝟙 R) (CommDGAlgCat.ofAlgebraMap g)).hom.toAlgHom
      (graphCycle R a C c i) = graphCycle R a C' c' i := by
  rw [graphCycle, graphCycle, map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · refine (congrArg
      (fun h : CommDGAlgCat.ofAlgebra k C ⟶ CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C') =>
        h.hom.toAlgHom (c i))
      (CommDGAlgCat.tensorRight_tensorMap (𝟙 R) (CommDGAlgCat.ofAlgebraMap g))).trans ?_
    exact congrArg (CommDGAlgCat.tensorRight R (CommDGAlgCat.ofAlgebra k C')).hom.toAlgHom
      (hg i)
  · exact congrArg
      (fun h : R ⟶ CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C') => h.hom.toAlgHom (a i).1)
      (CommDGAlgCat.tensorLeft_tensorMap (𝟙 R) (CommDGAlgCat.ofAlgebraMap g))

/-- The map of graphs of a map of coefficient algebras. -/
def map : graphAlgebra R a C c ⟶ graphAlgebra R a C' c' :=
  CellExtension.liftCycles _ _ (graphCycle_mem R a C c) (d_graphCycle R a C c)
    (CommDGAlgCat.tensorMap (𝟙 R) (CommDGAlgCat.ofAlgebraMap g) ≫ (graphCells R a C' c').incl)
    (y := (graphCells R a C' c').gen) (fun i => (graphCells R a C' c').gen_mem i) fun i =>
      (CellExtension.ofCycles_d_gen _ _ _ _ i).trans
        (congrArg (graphCells R a C' c').incl.hom.toAlgHom (tensorMap_graphCycle R a g hg i).symm)

theorem fromBase_map : fromBase R a C c ≫ map R a g hg = fromBase R a C' c' := by
  rw [fromBase, Category.assoc, map]
  refine (congrArg (CommDGAlgCat.tensorLeft R _ ≫ ·)
    (CellExtension.incl_lift (E := graphCells R a C c) _ _ _)).trans ?_
  rw [← Category.assoc, CommDGAlgCat.tensorLeft_tensorMap, Category.id_comp]
  rfl

/-- The map of graphs keeps the monomials in the generators and maps the coefficients. -/
theorem map_monomial (e : σ →₀ ℕ)
    (x : (CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C)).obj.carrier) :
    (map R a g hg).hom.toAlgHom (FreeExtension.monomial _ (fun _ : σ => 1) e x) =
      FreeExtension.monomial _ (fun _ : σ => 1) e
        ((CommDGAlgCat.tensorMap (𝟙 R) (CommDGAlgCat.ofAlgebraMap g)).hom.toAlgHom x) := by
  refine (CellExtension.extend_monomial (E := graphCells R a C c) _
    (fun i => (graphCells R a C' c').gen_mem i) e x).trans ?_
  let _ : LinearOrder σ := (graphCells R a C' c').order
  refine Eq.trans ?_ (FreeExtension.monomial_eq_mul e _).symm
  exact congrArg₂ (· * ·) rfl
    (FreeExtension.orderedMonomial_gen (B := CommDGAlgCat.tensor R (CommDGAlgCat.ofAlgebra k C'))
      (n := fun _ : σ => 1) e)

end graphAlgebra

end

namespace graphAlgebra

/-- The map of the variables to the cycles. -/
def evalCycles : MvPolynomial σ k →ₐ[k] CommDGAlgCat.zeroCycles R :=
  MvPolynomial.aeval a

theorem retraction_aux (i : σ) : R.obj.d 0 =
    (CommDGAlgCat.tensorDesc (𝟙 R) (CommDGAlgCat.ofZeroCyclesHom (evalCycles R a))).hom.toAlgHom
      (graphCycle R a (MvPolynomial σ k) MvPolynomial.X i) := by
  rw [map_zero, graphCycle, map_sub, eq_comm, sub_eq_zero]
  refine (congrArg (fun h : CommDGAlgCat.ofAlgebra k (MvPolynomial σ k) ⟶ R =>
    h.hom.toAlgHom (MvPolynomial.X i))
    (CommDGAlgCat.tensorRight_tensorDesc (𝟙 R) _)).trans ?_
  refine Eq.trans ?_ (congrArg (fun h : R ⟶ R => h.hom.toAlgHom (a i).1)
    (CommDGAlgCat.tensorLeft_tensorDesc (𝟙 R) _)).symm
  exact congrArg Subtype.val (MvPolynomial.aeval_X a i)

/-- The graph over the polynomial algebra retracts onto `R`. -/
def retraction : graphAlgebra R a (MvPolynomial σ k) MvPolynomial.X ⟶ R :=
  CellExtension.liftCycles _ _ (graphCycle_mem R a _ _) (d_graphCycle R a _ _)
    (CommDGAlgCat.tensorDesc (𝟙 R) (CommDGAlgCat.ofZeroCyclesHom (evalCycles R a)))
    (y := fun _ => (0 : R.obj.carrier)) (fun _ => zero_mem _) (retraction_aux R a)

theorem fromBase_retraction :
    fromBase R a (MvPolynomial σ k) MvPolynomial.X ≫ retraction R a = 𝟙 R := by
  rw [fromBase, Category.assoc, retraction]
  refine (congrArg (CommDGAlgCat.tensorLeft R _ ≫ ·)
    (CellExtension.incl_lift (E := graphCells R a _ _) _ _ _)).trans ?_
  exact CommDGAlgCat.tensorLeft_tensorDesc _ _

end graphAlgebra

end DerivedGeometry

end
