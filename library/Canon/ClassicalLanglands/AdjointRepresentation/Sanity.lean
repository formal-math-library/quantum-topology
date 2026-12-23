/-
Tests for differentials and the adjoint representation.
-/
import Canon.ClassicalLanglands.AdjointRepresentation
import Canon.Lemmas.Supplements.HopfAlgebra.Differential
import Canon.RingTheory.HopfAlgebra.PointDerivation.Sanity
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for differentials and the adjoint representation

The differential is functorial and left exact. For the diagonal torus of `SL₂` it has diagonal
matrices as values, and for the determinant of a representation it is the trace. The adjoint
representation of `SL_n` is conjugation of matrices. Central points act trivially, and the
differential of the adjoint representation is the bracket.
-/

noncomputable section

namespace HopfAlgebra.AdjointRepresentationSanity

open Coalgebra TensorProduct Matrix WithConv PointDerivationSanity

section Functoriality

variable {k : Type*} [CommRing k] {H H' H'' : Type*} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] [CommRing H''] [HopfAlgebra k H'']

/-- The differential of the identity is the identity. -/
theorem map_id (ξ : PointDerivation k H) : PointDerivation.map (BialgHom.id k H) ξ = ξ :=
  PointDerivation.ext fun _ => rfl

/-- The differential of a composite is the composite of the differentials. -/
theorem map_comp (φ : H →ₐc[k] H') (ψ : H' →ₐc[k] H'') (ξ : PointDerivation k H'') :
    PointDerivation.map (ψ.comp φ) ξ = PointDerivation.map φ (PointDerivation.map ψ ξ) :=
  PointDerivation.ext fun _ => rfl

/-- The differential of a surjection on functions, that is of a closed immersion, is
injective. -/
theorem map_injective {φ : H →ₐc[k] H'} (hφ : Function.Surjective φ) :
    Function.Injective (PointDerivation.map φ) := fun ξ η h => PointDerivation.ext fun a => by
  obtain ⟨b, rfl⟩ := hφ a
  exact LinearMap.congr_fun (congrArg (PointDerivation.toForm k H) h) b

/-- The adjoint action of a point preserves brackets. -/
theorem adjointRepresentation_lie (g : WithConv (H →ₐ[k] k)) (ξ η : PointDerivation k H) :
    lieAdjointRepresentation k H g ⁅ξ, η⁆ =
      ⁅lieAdjointRepresentation k H g ξ, lieAdjointRepresentation k H g η⁆ := by
  have hinv : toConv (pointInv g.ofConv).toLinearMap * toConv g.ofConv.toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convOne, ← inv_mul_cancel g, AlgHom.toLinearMap_convMul]
    rfl
  have hlie : ∀ x y : PointDerivation k H, toConv (PointDerivation.toForm k H ⁅x, y⁆) =
      toConv (PointDerivation.toForm k H x) * toConv (PointDerivation.toForm k H y) -
        toConv (PointDerivation.toForm k H y) * toConv (PointDerivation.toForm k H x) :=
    fun x y => rfl
  refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg ofConv ?_) a
  rw [lieAdjointRepresentation_apply, lieAdjointRepresentation_apply,
    lieAdjointRepresentation_apply, PointDerivation.toConv_toForm_adjoint, hlie, hlie,
    PointDerivation.toConv_toForm_adjoint, PointDerivation.toConv_toForm_adjoint]
  generalize hu : toConv (pointInv g.ofConv).toLinearMap = u at hinv ⊢
  generalize toConv g.ofConv.toLinearMap = v at hinv ⊢
  simp only [mul_sub, sub_mul, mul_assoc]
  simp only [← mul_assoc u v, hinv, one_mul]

/-- A linear form at a right translate is its product with the point. -/
theorem ofConv_rightShift (φ : WithConv (H →ₗ[k] k)) (g : H →ₐ[k] k) (f : H) :
    φ.ofConv (rightShift g f) = (φ * toConv g.toLinearMap).ofConv f := by
  rw [LinearMap.convMul_apply]
  simp only [rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [mul_comm]

/-- A central point `g`, one with `g x = x g` for all `x`, acts trivially. -/
theorem adjointRepresentation_of_central (g : WithConv (H →ₐ[k] k))
    (hg : leftShift g.ofConv = rightShift g.ofConv) : lieAdjointRepresentation k H g = 1 := by
  have h : toConv g.ofConv.toLinearMap * toConv (pointInv g.ofConv).toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convOne, ← mul_inv_cancel g, AlgHom.toLinearMap_convMul]
    rfl
  refine LinearMap.ext fun ξ => PointDerivation.ext fun f => ?_
  rw [lieAdjointRepresentation_apply, PointDerivation.adjoint_apply, pointConjugation, hg,
    AlgHom.comp_apply, ← ofConv_toConv (PointDerivation.toForm k H ξ), ofConv_rightShift,
    ofConv_rightShift, mul_assoc, h, mul_one]
  rfl

/-- A commutative group acts trivially on its Lie algebra. -/
theorem adjointRepresentation_cocommutative [IsCocomm k H] (g : WithConv (H →ₐ[k] k)) :
    lieAdjointRepresentation k H g = 1 := by
  refine adjointRepresentation_of_central g (AlgHom.ext fun f => ?_)
  simp only [leftShift, rightShift, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    Bialgebra.comulAlgHom_apply]
  conv_rhs => rw [← comm_comul k f]
  induction comul (R := k) f using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

/-- The point `1 + e η` with a number `e` of square zero. -/
def infinitesimalPoint (e : k) (he : e * e = 0) (η : PointDerivation k H) :
    WithConv (H →ₐ[k] k) :=
  toConv <| AlgHom.ofLinearMap (counit + e • PointDerivation.toForm k H η)
    (by simp [PointDerivation.toForm_one]) fun a b => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Bialgebra.counit_mul,
        PointDerivation.toForm_mul]
      linear_combination (-(PointDerivation.toForm k H η a * PointDerivation.toForm k H η b)) * he

/-- The differential of the adjoint representation is the bracket: `Ad (1 + e η) ξ = ξ + e [η, ξ]`
when `e² = 0`. -/
theorem adjointRepresentation_infinitesimalPoint (e : k) (he : e * e = 0)
    (η ξ : PointDerivation k H) :
    lieAdjointRepresentation k H (infinitesimalPoint e he η) ξ = ξ + e • ⁅η, ξ⁆ := by
  set g := infinitesimalPoint e he η with hgdef
  set y : WithConv (H →ₗ[k] k) := toConv (PointDerivation.toForm k H η) with hy
  set x : WithConv (H →ₗ[k] k) := toConv (PointDerivation.toForm k H ξ) with hx
  have hg : toConv g.ofConv.toLinearMap = 1 + e • y := by
    refine WithConv.ofConv_injective (LinearMap.ext fun a => ?_)
    rfl
  have hinv : toConv g.ofConv.toLinearMap * toConv (pointInv g.ofConv).toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convOne, ← mul_inv_cancel g, AlgHom.toLinearMap_convMul]
    rfl
  have hsq : (e • y) * (e • y) = 0 := by rw [smul_mul_smul_comm, he, zero_smul]
  have hi : toConv (pointInv g.ofConv).toLinearMap = 1 - e • y := by
    have h1 : (1 - e • y) * toConv g.ofConv.toLinearMap = 1 := by
      rw [hg, sub_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_sub_cancel_right]
    exact (left_inv_eq_right_inv h1 hinv).symm
  have hlie : toConv (PointDerivation.toForm k H ⁅η, ξ⁆) = y * x - x * y := rfl
  refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg ofConv (?_ :
    toConv (PointDerivation.toForm k H (lieAdjointRepresentation k H g ξ)) =
      x + e • toConv (PointDerivation.toForm k H ⁅η, ξ⁆))) a
  rw [lieAdjointRepresentation_apply, PointDerivation.toConv_toForm_adjoint, hi, hg, hlie]
  have h0 : (e • y * x) * (e • y) = 0 := by
    rw [smul_mul_assoc, smul_mul_smul_comm, he, zero_smul]
  rw [add_mul, one_mul, mul_sub, mul_one, add_mul, h0, add_zero, smul_sub, mul_smul_comm,
    smul_mul_assoc]
  abel

/-- The differential of a homomorphism `f` commutes with the adjoint actions of `g` and `f g`. -/
theorem map_adjointRepresentation (φ : H →ₐc[k] H') (g : WithConv (H' →ₐ[k] k))
    (ξ : PointDerivation k H') :
    PointDerivation.map φ (lieAdjointRepresentation k H' g ξ) =
      lieAdjointRepresentation k H (toConv (g.ofConv.comp (φ : H →ₐ[k] H')))
        (PointDerivation.map φ ξ) := by
  set g' : WithConv (H →ₐ[k] k) := toConv (g.ofConv.comp (φ : H →ₐ[k] H'))
  let c (f : WithConv (H' →ₗ[k] k)) : WithConv (H →ₗ[k] k) :=
    toConv (f.ofConv ∘ₗ φ.toCoalgHom.toLinearMap)
  have hc : ∀ f f', c (f * f') = c f * c f' := fun f f' =>
    WithConv.ofConv_injective (LinearMap.convMul_comp_coalgHom_distrib f f' φ.toCoalgHom)
  have hone : c 1 = 1 := WithConv.ofConv_injective (LinearMap.ext fun a => by simp [c])
  have hl : ∀ g : WithConv (H' →ₐ[k] k), toConv g.ofConv.toLinearMap *
      toConv (pointInv g.ofConv).toLinearMap = 1 := fun g => by
    rw [← AlgHom.toLinearMap_convOne, ← mul_inv_cancel g, AlgHom.toLinearMap_convMul]
    rfl
  have hr : toConv (pointInv g'.ofConv).toLinearMap * toConv g'.ofConv.toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convOne, ← inv_mul_cancel g', AlgHom.toLinearMap_convMul]
    rfl
  have hi : toConv (pointInv g'.ofConv).toLinearMap = c (toConv (pointInv g.ofConv).toLinearMap) :=
    left_inv_eq_right_inv hr (((hc _ _).symm.trans (congrArg c (hl g))).trans hone)
  refine PointDerivation.ext fun a => LinearMap.congr_fun (congrArg ofConv (?_ :
    c (toConv (PointDerivation.toForm k H' (PointDerivation.adjoint g.ofConv ξ))) =
      toConv (PointDerivation.toForm k H (PointDerivation.adjoint g'.ofConv
        (PointDerivation.map φ ξ))))) a
  rw [PointDerivation.toConv_toForm_adjoint, PointDerivation.toConv_toForm_adjoint, hc, hc, hi]
  rfl

end Functoriality

section SpecialLinear

variable {k : Type} [CommRing k]

/-- The adjoint representation of `SL_n` is conjugation of matrices. -/
theorem toMatrix_adjointRepresentation {n : ℕ}
    (g : WithConv (SpecialLinearFunctions k n →ₐ[k] k))
    (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    toMatrix (lieAdjointRepresentation k _ g ξ) =
      pointMatrix g.ofConv * toMatrix ξ * adjugate (pointMatrix g.ofConv) :=
  toMatrix_adjoint g.ofConv ξ

/-- The matrix `diag (T, T⁻¹)` over the functions on the multiplicative group. -/
def diagMatrix (k : Type) [CommRing k] : Matrix (Fin 2) (Fin 2) (AddMonoidAlgebra k ℤ) :=
  Matrix.diagonal ![AddMonoidAlgebra.single 1 1, AddMonoidAlgebra.single (-1) 1]

/-- `diag (T, T⁻¹)` has determinant one. -/
theorem det_diagMatrix : (diagMatrix k).det = 1 := by
  rw [diagMatrix, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.one_def]
  norm_num

/-- The diagonal torus of `SL₂` on functions. -/
def diagTorus (k : Type) [CommRing k] :
    SpecialLinearFunctions k 2 →ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgHom.ofAlgHom (SpecialLinearFunctions.lift (diagMatrix k) det_diagMatrix)
    (SpecialLinearFunctions.algHom_ext fun i j => by
      rw [AlgHom.comp_apply, SpecialLinearFunctions.lift_entry]
      change _ = SpecialLinearFunctions.counitAlg k 2 _
      rw [SpecialLinearFunctions.counitAlg_entry]
      fin_cases i <;> fin_cases j <;> simp [diagMatrix])
    (SpecialLinearFunctions.algHom_ext fun i j => by
      simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        SpecialLinearFunctions.lift_entry, comul_entry, Fin.sum_univ_two, map_add,
        Algebra.TensorProduct.map_tmul]
      fin_cases i <;> fin_cases j <;> simp [diagMatrix])

/-- The diagonal torus on an entry. -/
theorem diagTorus_entry (i j : Fin 2) :
    diagTorus k (SpecialLinearFunctions.entry k 2 i j) = diagMatrix k i j :=
  SpecialLinearFunctions.lift_entry _ det_diagMatrix i j

/-- The diagonal torus is closed in `SL₂`: its functions are generated by those of `SL₂`. -/
theorem diagTorus_surjective : Function.Surjective (diagTorus k) := by
  have hpow : ∀ n : ℕ, (AddMonoidAlgebra.single (n : ℤ) (1 : k) =
        diagTorus k (SpecialLinearFunctions.entry k 2 0 0) ^ n) ∧
      AddMonoidAlgebra.single (-(n : ℤ)) (1 : k) =
        diagTorus k (SpecialLinearFunctions.entry k 2 1 1) ^ n := fun n => by
    rw [diagTorus_entry, diagTorus_entry]
    simp [diagMatrix]
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single n c =>
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · exact ⟨c • SpecialLinearFunctions.entry k 2 0 0 ^ m, by
        rw [map_smul, map_pow, ← (hpow m).1, AddMonoidAlgebra.smul_single', mul_one]⟩
    · exact ⟨c • SpecialLinearFunctions.entry k 2 1 1 ^ m, by
        rw [map_smul, map_pow, ← (hpow m).2, AddMonoidAlgebra.smul_single', mul_one]⟩

/-- The differential of the diagonal torus sends `ξ` to `diag (ξ T, ξ T⁻¹)`. -/
theorem toMatrix_map_diagTorus (ξ : PointDerivation k (AddMonoidAlgebra k ℤ)) :
    toMatrix (PointDerivation.map (diagTorus k) ξ) = Matrix.diagonal
      ![PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single 1 1),
        PointDerivation.toForm k _ ξ (AddMonoidAlgebra.single (-1) 1)] := by
  ext i j
  simp only [toMatrix, Matrix.of_apply, PointDerivation.toForm_map, diagTorus_entry]
  fin_cases i <;> fin_cases j <;> simp [diagMatrix]

/-- The differential of `t ↦ t ^ n` on the multiplicative group is multiplication by `n`. -/
theorem map_mulLeft (n : ℤ) (ξ : PointDerivation k (AddMonoidAlgebra k ℤ)) :
    PointDerivation.map (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.mulLeft n)) ξ =
      n • ξ := by
  let f : ℤ →+ k := AddMonoidHom.mk' (fun m => PointDerivation.toForm k _ ξ (.single m 1))
    fun a b => by
      rw [← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single, PointDerivation.toForm_mul]
      simp [add_comm]
  refine PointDerivation.ext fun a => ?_
  rw [PointDerivation.toForm_map, map_zsmul, LinearMap.smul_apply]
  induction a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single m c =>
    have h : ∀ i : ℤ, PointDerivation.toForm k _ ξ (.single i c) = c * f i := fun i => by
      rw [← mul_one c, ← AddMonoidAlgebra.smul_single', map_smul, mul_one]
      rfl
    rw [AddMonoidAlgebra.mapDomainBialgHom_single, h, h, AddMonoidHom.coe_mulLeft,
      ← smul_eq_mul n m, map_zsmul, mul_smul_comm]

/-- The adjoint representation of `SL₂` is not trivial. -/
theorem exists_adjointRepresentation_ne :
    ∃ (g : WithConv (SpecialLinearFunctions ℚ 2 →ₐ[ℚ] ℚ))
      (ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)),
      lieAdjointRepresentation ℚ (SpecialLinearFunctions ℚ 2) g ξ ≠ ξ := by
  obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  refine ⟨toConv (SpecialLinearFunctions.lift (!![2, 0; 0, 2⁻¹] : Matrix (Fin 2) (Fin 2) ℚ)
    (by simp [Matrix.det_fin_two])), ξ, fun h => ?_⟩
  have := congrFun (congrFun (congrArg toMatrix h) 0) 1
  rw [toMatrix_adjointRepresentation, hξ] at this
  simp [pointMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] at this
  norm_num at this

/-- The differential of the identity of `SL₂` is not zero. -/
theorem exists_map_ne_zero :
    ∃ ξ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2),
      PointDerivation.map (BialgHom.id ℚ (SpecialLinearFunctions ℚ 2)) ξ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_toMatrix_eq (k := ℚ) !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  refine ⟨ξ, fun h => ?_⟩
  rw [map_id] at h
  have := congrFun (congrFun (congrArg toMatrix h) 0) 1
  rw [hξ] at this
  simp [toMatrix] at this

end SpecialLinear

end HopfAlgebra.AdjointRepresentationSanity

namespace Supplements.DifferentialTests

open Coalgebra HopfAlgebra TensorProduct

/-- **The Lie algebra of the kernel is the kernel of the differential.** The kernel of the
homomorphism `f` given by `φ` is the closed subgroup `Spec Q` on which the functions `h ∘ f` with
`h(1) = 0` vanish. -/
theorem exact_map {k H H' Q : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing H']
    [HopfAlgebra k H'] [CommRing Q] [HopfAlgebra k Q] {φ : H →ₐc[k] H'} {π : H' →ₐc[k] Q}
    (hπ : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span (φ '' {a | counit (R := k) a = 0})) :
    Function.Exact (PointDerivation.map π) (PointDerivation.map φ) :=
  exact_map_map hπ hker

/-- **The differential of the determinant is the trace**, for every representation of the group,
with matrix coefficients `c`. -/
theorem exists_map_eq_trace {k H n : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [Fintype n]
    [DecidableEq n] {c : Matrix n n H}
    (hε : ∀ i j, counit (R := k) (c i j) = (1 : Matrix n n k) i j)
    (hΔ : ∀ i j, comul (R := k) (c i j) = ∑ l, c i l ⊗ₜ[k] c l j) :
    ∃ δ : AddMonoidAlgebra k ℤ →ₐc[k] H, δ (.single 1 1) = c.det ∧
      ∀ ξ, PointDerivation.toForm k _ (PointDerivation.map δ ξ) (.single 1 1) =
        (c.map (PointDerivation.toForm k H ξ)).trace :=
  ⟨determinant hε hΔ, determinant_single_one hε hΔ, toForm_map_determinant hε hΔ⟩

end Supplements.DifferentialTests

end
