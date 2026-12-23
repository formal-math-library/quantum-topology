/-
The simplicial invariant of a state sum model is a trace.
-/
import Canon.Lemmas.StateSum.TraceForm

/-!
# The simplicial invariant as a trace

On an oriented singular manifold with labelled edges the partition functions of all tetrahedra make
up one endomorphism of the tensor product of the state spaces of all triangles.  Its trace is the
simplicial invariant of the state sum model.

## Main result

* `ComplementaryLemmas.StateSum.exists_trace_eq_simplicialInvariant`
-/

open scoped TensorProduct
open PreAbstractSimplicialComplex TensorNetwork StateSum

namespace ComplementaryLemmas.StateSum

variable {k : Type*} [Field k] {I : Type*} {V : Type*} [LT V] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} [K.IsOrdered]

open Classical in
/-- **The simplicial invariant is a trace.**  On an oriented singular manifold with labelled edges
there is an endomorphism of the tensor product of the state spaces of all triangles whose
coefficient between pure tensors of vectors and of linear forms is the product of those of the
partition functions: a positive tetrahedron takes the vectors of its faces `∂₁`, `∂₃` and the forms
of `∂₀`, `∂₂`, a negative one the vectors of `∂₀`, `∂₂` and the forms of `∂₁`, `∂₃`.  Its trace is
the simplicial invariant. -/
theorem exists_trace_eq_simplicialInvariant (M : Model k I) {P : Set (Fin 4 → V)}
    (hK : K.IsSingularManifold) (hP : K.IsOrientation P) (ℓ : K.OrdEdge → I)
    [Finite K.OrdTriangle] :
    ∃ Φ : Module.End k (⨂[k] t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2)),
      (∀ (x : ∀ t : K.OrdTriangle, M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))
        (φ : ∀ t : K.OrdTriangle, Module.Dual k (M.H (ℓ t.edge0) (ℓ t.edge1) (ℓ t.edge2))),
        PiTensorProduct.dualDistrib (⨂ₜ[k] t, φ t) (Φ (⨂ₜ[k] t, x t)) =
          ∏ᶠ σ : K.OrdTetrahedron,
            if σ.toFun ∈ P then
              TensorProduct.dualDistrib k _ _ (φ σ.face0 ⊗ₜ[k] φ σ.face2)
                (M.pos (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                  (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                  (x σ.face1 ⊗ₜ[k] x σ.face3))
            else
              TensorProduct.dualDistrib k _ _ (φ σ.face1 ⊗ₜ[k] φ σ.face3)
                (M.neg (ℓ σ.face3.edge2) (ℓ σ.face3.edge1) (ℓ σ.face3.edge0)
                  (ℓ σ.face0.edge0) (ℓ σ.face0.edge1) (ℓ σ.face1.edge1)
                  (x σ.face0 ⊗ₜ[k] x σ.face2))) ∧
        LinearMap.trace k _ Φ = simplicialInvariant M K P ℓ := by
  have : Finite K.OrdTetrahedron := finite_ordTetrahedron hK.1
  let _ : Fintype K.OrdTriangle := Fintype.ofFinite _
  let _ : Fintype K.OrdTetrahedron := Fintype.ofFinite _
  refine ⟨_, fun x φ => ?_, trace_formEnd_prodWeight_eq_simplicialInvariant M hK hP ℓ⟩
  rw [dualDistrib_formEnd_tprod, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun σ _ => ?_
  unfold weight
  split_ifs <;> rfl

end ComplementaryLemmas.StateSum
