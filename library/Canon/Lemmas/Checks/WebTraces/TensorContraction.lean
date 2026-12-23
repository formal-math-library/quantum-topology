import Canon.Lemmas.Skein.SLnWeb.NetworkSum
import Canon.Skein.SLnWeb.Trace
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The trace of a web as a contraction of tensors

Every source of a web carries the alternating tensor in the `n`-th tensor power of the space of row
vectors, every sink that in the tensor power of the dual space, with the factors in the order of the
numbering of the edges.  There is exactly one multilinear function of tensors at the vertices that
evaluates, for decomposable tensors, the covector at the end of every edge at the vector at its
beginning moved by the matrix of the edge.  The trace of the web is the value of this contraction at
the alternating tensors, times the traces of the circles.

## Main results

* `Checks.WebTraces.existsUnique_isContraction`: there is exactly one contraction.
* `Checks.WebTraces.webTrace_eq_contraction`: the trace of a web.
-/

universe u v

open Equiv TensorProduct FundamentalGroup Skein SikoraGraph SLnWeb

open scoped MatrixGroups

noncomputable section

namespace Checks.WebTraces

variable (K : Type v) [CommRing K] (n : ℕ)

/-- The space at an end of an edge: the row vectors at its beginning, the covectors at its end. -/
def EndSpace : Bool → Type v
  | false => Fin n → K
  | true => Module.Dual K (Fin n → K)

instance (b : Bool) : AddCommGroup (EndSpace K n b) :=
  match b with
  | false => inferInstanceAs (AddCommGroup (Fin n → K))
  | true => inferInstanceAs (AddCommGroup (Module.Dual K (Fin n → K)))

instance (b : Bool) : Module K (EndSpace K n b) :=
  match b with
  | false => inferInstanceAs (Module K (Fin n → K))
  | true => inferInstanceAs (Module K (Module.Dual K (Fin n → K)))

/-- The standard basis of the row vectors and the dual basis of the covectors. -/
def endBasis : ∀ b, Module.Basis (Fin n) K (EndSpace K n b)
  | false => Pi.basisFun K (Fin n)
  | true => (Pi.basisFun K (Fin n)).dualBasis

variable {n} (D : SikoraGraph) (hD : D.IsGn n)

/-- The tensors at a vertex of a graph, with one factor for every edge at the vertex, in the order
of the numbering: tensors of vectors at a source and of covectors at a sink. -/
abbrev VertexSpace (v : D.V) : Type v :=
  ⨂[K] k : Fin n, EndSpace K n (endEquiv D hD (v, k)).2

/-- The alternating tensor at a vertex of a graph. -/
def alternatingTensor (v : D.V) : VertexSpace K D hD v :=
  ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) • ⨂ₜ[K] k, endBasis K n _ (σ k)

variable {K D}

/-- The function `C` of tensors at the vertices is the contraction along the edges with matrices
`M`: for decomposable tensors it is the product over the edges of the value of the covector at the
end of the edge at the vector at its beginning, multiplied by the matrix. -/
def IsContraction (M : D.E → Matrix (Fin n) (Fin n) K)
    (C : MultilinearMap K (VertexSpace K D hD) K) : Prop :=
  ∀ x : ∀ h : D.E × Bool, EndSpace K n h.2,
    C (fun v ↦ ⨂ₜ[K] k, x (endEquiv D hD (v, k))) =
      ∏ᶠ e, (show Module.Dual K (Fin n → K) from x (e, true)) (Matrix.vecMul (x (e, false)) (M e))

/-- The basis of the tensors at a vertex. -/
private def vertexBasis (v : D.V) : Module.Basis (Fin n → Fin n) K (VertexSpace K D hD v) :=
  Basis.piTensorProduct fun k ↦ endBasis K n (endEquiv D hD (v, k)).2

/-- The contraction in coordinates. -/
private def coordContraction [Fintype D.V] [Fintype D.E] [DecidableEq D.E]
    (M : D.E → Matrix (Fin n) (Fin n) K) : MultilinearMap K (VertexSpace K D hD) K :=
  ∑ f : D.E × Bool → Fin n, (∏ e, M e (f (e, false)) (f (e, true))) •
    (MultilinearMap.mkPiAlgebra K D.V K).compLinearMap fun v ↦
      (vertexBasis hD v).coord fun k ↦ f (endEquiv D hD (v, k))

/-- The value of the contraction in coordinates. -/
private theorem coordContraction_apply [Fintype D.V] [Fintype D.E] [DecidableEq D.E]
    (M : D.E → Matrix (Fin n) (Fin n) K) (t : ∀ v, VertexSpace K D hD v) :
    coordContraction hD M t = ∑ f : D.E × Bool → Fin n, (∏ e, M e (f (e, false)) (f (e, true))) *
      ∏ v, (vertexBasis hD v).repr (t v) fun k ↦ f (endEquiv D hD (v, k)) := by
  simp [coordContraction]

/-- The value of a covector at a vector times a matrix, in coordinates. -/
private theorem apply_vecMul (M : Matrix (Fin n) (Fin n) K) (x : EndSpace K n false)
    (φ : EndSpace K n true) :
    (show Module.Dual K (Fin n → K) from φ) (Matrix.vecMul x M) =
      ∑ p : Bool → Fin n, M (p false) (p true) *
        ((endBasis K n false).repr x (p false) * (endBasis K n true).repr φ (p true)) := by
  let ψ : Fin n × Fin n ≃ (Bool → Fin n) := (Equiv.boolArrowEquivProd (Fin n)).symm
  rw [← ψ.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have h (φ : Module.Dual K (Fin n → K)) (x : Fin n → K) : φ (Matrix.vecMul x M) =
      ∑ j, ∑ i, M i j * (x i * φ (Pi.basisFun K (Fin n) j)) := by
    conv_lhs => rw [← (Pi.basisFun K (Fin n)).sum_repr (Matrix.vecMul x M), map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, Pi.basisFun_repr, Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine (h φ x).trans (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  exact congrArg (fun z ↦ M i j * (x i * z)) ((Pi.basisFun K (Fin n)).dualBasis_repr φ j).symm

/-- The contraction in coordinates is a contraction. -/
private theorem isContraction_coordContraction [Fintype D.V] [Fintype D.E] [DecidableEq D.E]
    (M : D.E → Matrix (Fin n) (Fin n) K) : IsContraction hD M (coordContraction hD M) := by
  intro x
  rw [coordContraction_apply, finprod_eq_prod_of_fintype]
  simp only [apply_vecMul]
  rw [Fintype.prod_sum, ← Equiv.sum_comp (Equiv.curry D.E Bool (Fin n))]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) rfl ?_
  simp only [vertexBasis, Basis.piTensorProduct_repr_tprod_apply]
  rw [← Fintype.prod_prod_type', (endEquiv D hD).prod_comp fun h ↦
    (endBasis K n h.2).repr (x h) (f h), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

/-- There is at most one contraction. -/
private theorem IsContraction.eq {M : D.E → Matrix (Fin n) (Fin n) K}
    {C C' : MultilinearMap K (VertexSpace K D hD) K} (h : IsContraction hD M C)
    (h' : IsContraction hD M C') : C = C' := by
  refine Module.Basis.ext_multilinear (vertexBasis hD) fun f ↦ ?_
  let x (a : D.E × Bool) : EndSpace K n a.2 :=
    endBasis K n a.2 (f ((endEquiv D hD).symm a).1 ((endEquiv D hD).symm a).2)
  have hx : (fun v ↦ vertexBasis hD v (f v)) = fun v ↦ ⨂ₜ[K] k, x (endEquiv D hD (v, k)) := by
    funext v
    rw [vertexBasis, Basis.piTensorProduct_apply]
    simp only [x, Equiv.symm_apply_apply]
  rw [hx, h x, h' x]

/-- **The contraction**: there is exactly one contraction along the edges of a graph with given
matrices. -/
theorem existsUnique_isContraction (M : D.E → Matrix (Fin n) (Fin n) K) :
    ∃! C, IsContraction hD M C := by
  classical
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  exact ⟨_, isContraction_coordContraction hD M, fun C h ↦
    h.eq hD (isContraction_coordContraction hD M)⟩

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- **The trace of a web** is the contraction of the alternating tensors at its vertices along the
edges with the matrices of the representation, times the traces of the matrices of its circles. -/
theorem webTrace_eq_contraction (D : GraphRep X n) (α : D.BasePaths x₀)
    (ρ : Concat X x₀ →* SL(n, K)) {C : MultilinearMap K (VertexSpace K D.graph D.isGn) K}
    (hC : IsContraction D.isGn (fun e ↦ (ρ (D.edgeClass α e)).1) C) :
    D.webTrace α ρ = (∏ᶠ l, Matrix.trace (ρ (D.circleClass α l)).1) *
      C (alternatingTensor K D.graph D.isGn) := by
  classical
  have := Fintype.ofFinite D.graph.E
  have := Fintype.ofFinite D.graph.V
  obtain rfl := hC.eq D.isGn (isContraction_coordContraction D.isGn _)
  refine congrArg₂ (· * ·) rfl ?_
  rw [coordContraction_apply, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun v _ ↦ ?_)
  rw [vertexTensor_eq _ D.isGn, sgnTensor, ← Matrix.det_transpose, Matrix.det_apply]
  simp [alternatingTensor, vertexBasis, Matrix.one_apply, Finsupp.single_apply, Units.smul_def,
    eq_comm]

end Checks.WebTraces
