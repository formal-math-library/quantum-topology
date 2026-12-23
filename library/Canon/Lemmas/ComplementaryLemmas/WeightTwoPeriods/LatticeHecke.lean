import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.FiniteRank
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeAdjoint
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeCommute
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeLattice
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Riesz
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The Hecke algebra on the homology of a modular curve

The transposes of the Hecke operators act on the lattice of periods `H₁(X₀(N), ℤ)`. They commute,
and they are adjoint to each other, up to `w_N`, for the intersection form.

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.latticeHeckeAlgebra`
* `ComplementaryLemmas.WeightTwoPeriods.latticeHeckeAlgebra_adjoint`
* `ComplementaryLemmas.WeightTwoPeriods.isPerfPair_baseChange`
-/

open CongruenceSubgroup TensorProduct
open scoped MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.WeightTwoPeriods

section BaseChange

variable {L : Type*} [AddCommGroup L] (O : Type*) [CommRing O] {e : LinearMap.BilinForm ℤ L}

/-- An alternating form stays so with coefficients in `O`. -/
theorem baseChange_self (h : ∀ φ, e φ φ = 0) (x : O ⊗[ℤ] L) : e.baseChange O x x = 0 := by
  have hs (φ ψ : L) : e φ ψ + e ψ φ = 0 := by
    have h1 := h (φ + ψ)
    simpa [h] using h1
  have hs' (x y : O ⊗[ℤ] L) : e.baseChange O x y + e.baseChange O y x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply, map_add, add_add_add_comm, hx, hx', add_zero]
    | tmul r φ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        rw [map_add, map_add, LinearMap.add_apply, add_add_add_comm, hy, hy', add_zero]
      | tmul s ψ =>
        rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, mul_comm s,
          ← add_smul, hs, zero_smul]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [map_add (e.baseChange O), LinearMap.add_apply, map_add, map_add, hx, hy, zero_add, add_zero,
      hs']
  | tmul r φ => rw [LinearMap.BilinForm.baseChange_tmul, h, zero_smul]

/-- A perfect form on a free group of finite rank stays so with coefficients in `O`. -/
theorem isPerfPair_baseChange [Module.Free ℤ L] [Module.Finite ℤ L] [e.IsPerfPair] :
    (e.baseChange O).IsPerfPair := by
  let b := Module.Free.chooseBasis ℤ L
  let c := b.dualBasis.map (LinearMap.toPerfPair e).symm
  have hbc (i j) : e (c i) (b j) = if j = i then 1 else 0 := by
    have h : e (c i) = b.dualBasis i := (LinearMap.toPerfPair e).apply_symm_apply _
    rw [h, Module.Basis.dualBasis_apply_self]
  have h : e.baseChange O = ((c.baseChange O).equiv (b.baseChange O).dualBasis
      (Equiv.refl _)).toLinearMap := by
    refine (c.baseChange O).ext fun i ↦ (b.baseChange O).ext fun j ↦ ?_
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.dualBasis_apply_self, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul, hbc]
    simp
  refine .of_bijective _ ?_
  rw [h]
  exact LinearEquiv.bijective _

end BaseChange

variable (N : ℕ) [NeZero N]

/-- The transpose of `Tₙ` on the lattice of periods. -/
def latticeHecke (n : ℕ) : Module.End ℤ (ModularCurve.jacobianPeriodLattice N) :=
  AddMonoidHom.toIntLinearMap
    { toFun φ := ⟨_, comp_gamma0Hecke_mem_jacobianPeriodLattice n φ.2⟩
      map_zero' := Subtype.ext (LinearMap.zero_comp _)
      map_add' φ ψ := Subtype.ext (LinearMap.add_comp _ ψ.1 φ.1) }

/-- The transpose of `w_N` on the lattice of periods. -/
def latticeAtkinLehner : ModularCurve.jacobianPeriodLattice N ≃ₗ[ℤ]
    ModularCurve.jacobianPeriodLattice N :=
  have h (φ : ModularCurve.jacobianPeriodLattice N) :
      φ.1 ∘ₗ atkinLehner N ∈ ModularCurve.jacobianPeriodLattice N :=
    comp_mem_jacobianPeriodLattice (det_atkinLehnerMatrix_pos _) (coe_atkinLehner N)
      exists_atkinLehnerMatrix_mul φ.2
  let w : ModularCurve.jacobianPeriodLattice N →+ ModularCurve.jacobianPeriodLattice N :=
    { toFun φ := ⟨_, h φ⟩
      map_zero' := Subtype.ext (LinearMap.zero_comp _)
      map_add' φ ψ := Subtype.ext (LinearMap.add_comp _ ψ.1 φ.1) }
  .ofInvolutive w.toIntLinearMap fun φ ↦ Subtype.ext <| LinearMap.ext fun f ↦
    congrArg φ.1 (LinearMap.congr_fun (atkinLehner_mul_self N) f)

variable {N}

/-- The transposes of Hecke operators commute. -/
theorem latticeHecke_commute (m n : ℕ) : Commute (latticeHecke N m) (latticeHecke N n) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| LinearMap.ext fun f ↦
    congrArg φ.1 (LinearMap.congr_fun (gamma0Hecke_commute n m) f)

variable {e : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice N)}

/-- For the intersection form, the Hecke operators are adjoint up to `w_N`. -/
theorem latticeHecke_adjoint
    (he : ∀ (φ ψ : ModularCurve.jacobianPeriodLattice N) (F G : CuspForm (Gamma0 N) 2),
      (∀ h, φ.1 h = CuspForm.peterssonProduct (Gamma0 N) 2 h F) →
      (∀ h, ψ.1 h = CuspForm.peterssonProduct (Gamma0 N) 2 h G) →
      4 * Real.pi ^ 2 * (e φ ψ : ℝ) = (CuspForm.peterssonProduct (Gamma0 N) 2 F G).im) (n : ℕ)
    (φ ψ : ModularCurve.jacobianPeriodLattice N) :
    e (latticeAtkinLehner N (latticeHecke N n φ)) ψ =
      e (latticeAtkinLehner N φ) (latticeHecke N n ψ) := by
  obtain ⟨F, hF⟩ := Haberland.exists_eq_peterssonProduct (Γ := Gamma0 N) φ.1
  obtain ⟨G, hG⟩ := Haberland.exists_eq_peterssonProduct (Γ := Gamma0 N) ψ.1
  have h1 := he (latticeAtkinLehner N (latticeHecke N n φ)) ψ
    (CuspForm.gamma0Hecke N n (atkinLehner N F)) G (fun h ↦ by
      refine (hF _).trans ?_
      rw [peterssonProduct_gamma0Hecke, peterssonProduct_atkinLehner, ← Module.End.mul_apply,
        atkinLehner_mul_self, Module.End.one_apply]) hG
  have h2 := he (latticeAtkinLehner N φ) (latticeHecke N n ψ) (atkinLehner N F)
    (atkinLehner N (CuspForm.gamma0Hecke N n (atkinLehner N G)))
    (fun h ↦ (hF _).trans (peterssonProduct_atkinLehner h F))
    (fun h ↦ (hG _).trans (peterssonProduct_gamma0Hecke n h G))
  rw [peterssonProduct_gamma0Hecke, ← h2] at h1
  exact_mod_cast mul_left_cancel₀ (by positivity) h1

variable (O : Type*) [CommRing O]

variable (N) in
/-- The Hecke algebra `T_O`, generated by the transposes of the Hecke operators on the homology
with coefficients in `O`. -/
def latticeHeckeAlgebra :
    Subalgebra O (Module.End O (O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N)) :=
  Algebra.adjoin O (Set.range fun n ↦ (latticeHecke N n).baseChange O)

/-- The Hecke algebra is commutative. -/
instance isMulCommutative_latticeHeckeAlgebra : IsMulCommutative (latticeHeckeAlgebra N O) :=
  Algebra.isMulCommutative_adjoin O <| by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [← LinearMap.baseChange_mul, latticeHecke_commute, LinearMap.baseChange_mul]

open scoped IsMulCommutative in
/-- The Hecke algebra as a commutative ring. -/
instance commRing_latticeHeckeAlgebra : CommRing (latticeHeckeAlgebra N O) :=
  inferInstance

/-- For the intersection form, the elements of the Hecke algebra are adjoint up to `w_N`. -/
theorem latticeHeckeAlgebra_adjoint
    (he : ∀ (n : ℕ) (φ ψ : ModularCurve.jacobianPeriodLattice N),
      e (latticeAtkinLehner N (latticeHecke N n φ)) ψ =
        e (latticeAtkinLehner N φ) (latticeHecke N n ψ))
    {t : Module.End O (O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N)}
    (ht : t ∈ latticeHeckeAlgebra N O) (x y : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N) :
    e.baseChange O ((latticeAtkinLehner N).baseChange ℤ O _ _ (t x)) y =
      e.baseChange O ((latticeAtkinLehner N).baseChange ℤ O _ _ x) (t y) := by
  induction ht using Algebra.adjoin_induction generalizing x y with
  | mem t h =>
    obtain ⟨n, rfl⟩ := h
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul r φ =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul s ψ => simp [he]
  | algebraMap r => simp
  | add s t _ _ hs ht => simp only [LinearMap.add_apply, map_add, hs, ht]
  | mul s t hs' ht' hs ht =>
    rw [Module.End.mul_apply, hs, ht, ← Module.End.mul_apply]
    have h : t * s = s * t := setLike_mul_comm (s := latticeHeckeAlgebra N O) ht' hs'
    rw [h]

end ComplementaryLemmas.WeightTwoPeriods
