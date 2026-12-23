import Canon.DerivedGeometry.DG.AlgebraVertex.Sanity
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.Lemmas.DerivedGeometry.GroundAlgebra.Initial
import Canon.Lemmas.DerivedGeometry.ReducedPoints.KoszulDiscrete

/-!
# Checks of the ground algebra

It is concentrated in degree zero and is the initial commutative dg algebra.  Its vertex is an
initial object of the infinity-category, with exactly one edge to each object, and the edges to it
from the functions on an affine space are the points of the space.
-/

namespace DerivedGeometry.GroundAlgebraSanity

universe u

open CategoryTheory Simplicial Opposite

variable (k : Type u) [CommRing k]

/-- Every element has degree zero. -/
theorem mem_deg_zero (x : k) : x ∈ (groundAlgebra k).obj.deg 0 := by
  simp [groundDeg]

/-- Outside degree zero there is only zero. -/
theorem eq_zero_of_mem_deg {n : ℤ} (hn : n ≠ 0) {x : k}
    (hx : x ∈ (groundAlgebra k).obj.deg n) : x = 0 :=
  eq_zero_of_mem_groundDeg k hn hx

/-- There is exactly one map to every commutative dg algebra: it is the initial one. -/
theorem exists_unique_map (A : CommDGAlgCat.{u} k) :
    ∃ f : groundAlgebra k ⟶ A, ∀ g : groundAlgebra k ⟶ A, g = f := by
  refine ⟨⟨{ toAlgHom := Algebra.ofId k A.obj.carrier, map_mem := ?_, map_d := ?_ }⟩, fun g => ?_⟩
  · intro n x hx
    by_cases hn : n = 0
    · subst hn
      change algebraMap k A.obj.carrier x ∈ _
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ x (SetLike.one_mem_graded A.obj.deg)
    · rw [eq_zero_of_mem_groundDeg k hn hx, map_zero]
      exact zero_mem _
  · intro x
    change algebraMap k A.obj.carrier 0 = A.obj.d (algebraMap k A.obj.carrier x)
    rw [map_zero, Algebra.algebraMap_eq_smul_one, map_smul, DGAlgCat.d_unit, smul_zero]
  · apply InducedCategory.hom_ext
    exact DGAlgCat.Hom.ext (Subsingleton.elim (α := k →ₐ[k] A.obj.carrier) _ _)

/-- A real example: over the rationals it is not the zero algebra. -/
theorem one_ne_zero_rat : (1 : (groundAlgebra ℚ).obj.carrier) ≠ 0 :=
  one_ne_zero

/-- The vertex is an initial object of the infinity-category. -/
theorem isStronglyInitial_groundVertex : InfinityCat.IsStronglyInitial (groundVertex k) :=
  isStronglyInitial_of_scalars (R := groundAlgebra k) Function.bijective_id rfl

/-- There is exactly one edge from the vertex to every object. -/
theorem nonempty_unique_edge (y : (DGAlgebra k) _⦋0⦌) :
    Nonempty (Unique (SSet.Edge (groundVertex k) y)) := by
  obtain ⟨F, -⟩ := AlgebraVertexSanity.exists_edgeEquiv (k := k)
  obtain ⟨S, rfl⟩ := AlgebraVertexSanity.algebraVertex_surjective y
  obtain ⟨f, hf⟩ := exists_unique_map k S.1
  let : Unique (groundAlgebra k ⟶ S.1) := ⟨⟨f⟩, hf⟩
  exact ⟨(F ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ S).symm.unique⟩

/-- The edges from the functions on affine `n`-space to the vertex are the points of affine
`n`-space. -/
theorem nonempty_edge_equiv (n : ℕ) :
    Nonempty (SSet.Edge (algebraVertex (polynomialDGAlgebra k n)) (groundVertex k) ≃
      (Fin n → k)) := by
  obtain ⟨F, -⟩ := AlgebraVertexSanity.exists_edgeEquiv (k := k)
  refine ⟨(F (polynomialDGAlgebra k n) ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩).symm.trans
    (Equiv.ofBijective (fun f i => f.hom.toAlgHom (MvPolynomial.X i)) ⟨fun f g h => ?_, fun x =>
      ⟨CommDGAlgCat.ofAlgebraMap (MvPolynomial.aeval x), funext (MvPolynomial.aeval_X x)⟩⟩)⟩
  exact ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (MvPolynomial.algHom_ext (congrFun h)))

/-- It is the algebra `k` over itself, placed in degree zero. -/
theorem groundAlgebra_eq_ofAlgebra : groundAlgebra k = CommDGAlgCat.ofAlgebra k k :=
  rfl

/-- The vertex is the one that every semifree algebra has, for this algebra. -/
theorem groundVertex_eq_algebraVertex :
    groundVertex k = algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ :=
  rfl

/-- The vertex has the ground algebra as its algebra. -/
theorem groundVertex_obj :
    (((groundVertex k : (DGAlgebra k) _⦋0⦌) : EnrichedFunctor SSet.{u}
      (SimplicialThickening (ULift.{u} (Fin 1))) (semifreeAlgebras k).Obj).obj ⟨⟨0⟩⟩).1 =
      groundAlgebra k :=
  rfl

end DerivedGeometry.GroundAlgebraSanity
