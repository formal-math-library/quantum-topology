import Canon.Lemmas.AGS.GraphPresentation.Basic
import Canon.Lemmas.AGS.GraphPresentation.Operators
import Canon.Lemmas.ComplementaryLemmas.LatticeGauge.SelfExchange
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# The Clebsch–Gordan maps of the symmetry and the matrices of the coend algebra

## Main results

* `AGS.GraphPresentation.IsSymmetry.fusion_entries`: the fusion relation of the source for the
  matrices of a map of algebras out of the coend algebra, divided by `κ`.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory MonObj BraidedCategory
open ComplementaryLemmas.LatticeGauge
open scoped Kronecker Matrix

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] (D : GaugeData (fun _ : Unit => H) n)

/-- The matrix of an element of the symmetry. -/
theorem toMatrix_object (I : ι) (ξ : H) :
    LinearMap.toMatrix (basis D I) (basis D I) ((object D I).ρ ξ) = D.rep () I ξ :=
  LinearMap.toMatrix'_toLin' _

/-- The matrix of a two-tensor. -/
theorem toMatrix_tensorAction (I J : ι) (u : H ⊗[ℂ] H) :
    LinearMap.toMatrix ((basis D I).tensorProduct (basis D J))
        ((basis D I).tensorProduct (basis D J)) (FDRep.tensorAction (object D I) (object D J) u) =
      tensorMatrix (D.rep () I) (D.rep () J) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  | tmul x y =>
    rw [tensorMatrix_tmul, ← toMatrix_object D I, ← toMatrix_object D J, ← TensorProduct.toMatrix_map]
    rfl

/-- The matrix of a two-tensor with entries in an algebra. -/
theorem tensorEntries_eq_pair (L : FDRep ℂ H) [MonObj L] (I J : ι) (u : H ⊗[ℂ] H) :
    tensorEntries L (object D I) (object D J) (basis D I) (basis D J) u =
      pair D (Carrier L) I J u :=
  congrArg (fun M => M.map (algebraMap ℂ (Carrier L))) (toMatrix_tensorAction D I J u)

/-- A Clebsch–Gordan map as a map of representations. -/
theorem exists_cgHom (I J K : ι) (a : Fin (D.mult I J K)) :
    ∃ u : object D I ⊗ object D J ⟶ object D K,
      LinearMap.toMatrix ((basis D I).tensorProduct (basis D J)) (basis D K) u.1 = D.cg () I J K a := by
  let b := (basis D I).tensorProduct (basis D J)
  let u := Matrix.toLin b (basis D K) (D.cg () I J K a)
  refine ⟨⟨u, fun ξ => ?_⟩, LinearMap.toMatrix_toLin _ _ _⟩
  refine (LinearMap.toMatrix b (basis D K)).injective ?_
  have h := D.cg_intertwine () I J K a ξ
  have h1 : LinearMap.toMatrix b b (FDRep.tensorAction (object D I) (object D J)
      (Coalgebra.comul (R := ℂ) ξ)) = _ := toMatrix_tensorAction D I J _
  rw [← toMatrix_object, ← h1, ← LinearMap.toMatrix_toLin b (basis D K) (D.cg () I J K a),
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp] at h
  exact h.symm

variable {D} {v κ : H} (h : IsSymmetry D v κ)

include h in
/-- The double of the R-matrix on the adjoint of a Clebsch–Gordan map. -/
theorem IsSymmetry.rMatrix_mul_conjTranspose (I J K : ι) (a : Fin (D.mult I J K)) :
    tensorMatrix (D.rep () I) (D.rep () J) (D.rMatrix ()) *
        tensorMatrix (D.rep () I) (D.rep () J) (TensorProduct.comm ℂ H H (D.rMatrix ())) *
          (D.cg () I J K a)ᴴ = (D.phase I J K : ℂ) ^ 2 • (D.cg () I J K a)ᴴ := by
  obtain ⟨c, hc, hp⟩ := h.phase
  have hK : K ∈ (D.mult I J).support := Finsupp.mem_support_iff.2 fun h0 => (h0 ▸ a).elim0
  let T := tensorMatrix (D.rep () I) (D.rep () J)
  have hv : ∀ I, D.rep () I v = (c I ^ 2) • (1 : Matrix (n I) (n I) ℂ) := fun I => by
    rw [← h.sq, map_mul, hc, ← map_mul, ← pow_two, Algebra.algebraMap_eq_smul_one]
  have hs : c I * c J / c K ≠ 0 := hp I J K hK ▸ Circle.coe_ne_zero _
  have hK0 : c K ≠ 0 := fun h0 => hs (by rw [h0, div_zero])
  have hIJ : c I * c J ≠ 0 := fun h0 => hs (by rw [h0, zero_div])
  have h1 : T (TensorProduct.comm ℂ H H (Coalgebra.comul (R := ℂ) v)) *
      (T (D.rMatrix ()) * T (TensorProduct.comm ℂ H H (D.rMatrix ()))) = (c I * c J) ^ 2 • 1 := by
    have h2 := congrArg (fun u => T (Algebra.TensorProduct.comm ℂ H H u))
      h.isRibbonElement.comul_mul
    simp only [map_mul] at h2
    have h3 : Algebra.TensorProduct.comm ℂ H H (TensorProduct.comm ℂ H H (D.rMatrix ())) =
      D.rMatrix () := (TensorProduct.comm ℂ H H).symm_apply_apply _
    rw [h3, Algebra.TensorProduct.comm_tmul] at h2
    refine h2.trans ?_
    rw [tensorMatrix_tmul, hv, hv, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one, smul_smul, mul_pow]
  have h2 : (c K ^ 2) • (D.cg () I J K a)ᴴ =
      T (TensorProduct.comm ℂ H H (Coalgebra.comul (R := ℂ) v)) * (D.cg () I J K a)ᴴ := by
    rw [← D.cg_adjoint () I J K a v, hv, Matrix.mul_smul, Matrix.mul_one]
  set M := T (TensorProduct.comm ℂ H H (Coalgebra.comul (R := ℂ) v))
  set N := T (D.rMatrix ()) * T (TensorProduct.comm ℂ H H (D.rMatrix ()))
  have h3 : N * (((c I * c J) ^ 2)⁻¹ • M) = 1 := mul_eq_one_comm.1 <| by
    rw [Matrix.smul_mul, h1, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hIJ), one_smul]
  have h4 : N * M = (c I * c J) ^ 2 • 1 := by
    rw [← h3, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hIJ), one_smul]
  have h5 : (D.cg () I J K a)ᴴ = (c K ^ 2)⁻¹ • (M * (D.cg () I J K a)ᴴ) := by
    rw [← h2, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hK0), one_smul]
  calc N * (D.cg () I J K a)ᴴ = (c K ^ 2)⁻¹ • (N * M * (D.cg () I J K a)ᴴ) := by
        conv_lhs => rw [h5]
        rw [Matrix.mul_smul, ← Matrix.mul_assoc]
    _ = _ := by
        rw [h4, Matrix.smul_mul, Matrix.one_mul, smul_smul, hp I J K hK, div_pow, div_eq_inv_mul]

variable [BraidedCategory (FDRep ℂ H)] {F : CoendAlgebra (FDRep ℂ H)} {L : FDRep ℂ H} [MonObj L]
  (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
    (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
  {f : F.X ⟶ L}

include h hβ in
/-- **Fusion** of the matrices of a map of algebras at two labels. -/
theorem IsSymmetry.fusion_entries (hf : (f ⊗ₘ f) ≫ μ = F.mul ≫ f) (I J : ι) :
    (entries f (object D I) (basis D I) ⊗ₖ 1) * pair D (Carrier L) I J (D.rMatrix ()) *
        (1 ⊗ₖ entries f (object D J) (basis D J)) =
      ∑ K ∈ (D.mult I J).support, ∑ a, (D.phase I J K : ℂ) •
        ((D.cg () I J K a)ᴴ.map (algebraMap ℂ (Carrier L)) *
          entries f (object D K) (basis D K) * (D.cg () I J K a).map (algebraMap ℂ (Carrier L))) := by
  rw [← tensorEntries_eq_pair, fusion hβ _ _ _ _ hf, tensorEntries_eq_pair]
  set Z := entries f (object D I ⊗ object D J) ((basis D I).tensorProduct (basis D J))
  let ψ := (Algebra.ofId ℂ (Carrier L)).mapMatrix (m := n I × n J)
  have hψ : pair D (Carrier L) I J (D.rMatrix ()) * Z = ψ (tensorMatrix (D.rep () I) (D.rep () J)
      (D.rMatrix ()) * ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K),
        ((D.phase I J K : ℂ))⁻¹ • (pairRep D () I J (TensorProduct.comm ℂ H H (D.rMatrix ())) *
          (D.cg () I J K a)ᴴ * D.cg () I J K a)) * Z := by
    rw [sum_conjTranspose_mul_cg D () I J, Matrix.mul_one]
    rfl
  rw [hψ, Matrix.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Matrix.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨u, hu⟩ := exists_cgHom D I J K a
  have hnat := entries_naturality (f := f) u ((basis D I).tensorProduct (basis D J)) (basis D K)
  rw [hu] at hnat
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.rMatrix_mul_conjTranspose,
    Matrix.smul_mul, smul_smul, map_smul, Matrix.smul_mul]
  have hC : ψ ((D.cg () I J K a)ᴴ * D.cg () I J K a) =
      (D.cg () I J K a)ᴴ.map (algebraMap ℂ (Carrier L)) *
        (D.cg () I J K a).map (algebraMap ℂ (Carrier L)) :=
    Matrix.map_mul (f := algebraMap ℂ (Carrier L))
  rw [hC, Matrix.mul_assoc, hnat, ← Matrix.mul_assoc, pow_two,
    inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

end AGS.GraphPresentation

end
