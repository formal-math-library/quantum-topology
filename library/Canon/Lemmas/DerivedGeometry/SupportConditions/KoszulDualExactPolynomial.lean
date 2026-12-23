import Canon.Lemmas.DerivedGeometry.DGModule.Component
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso
import Canon.Lemmas.DerivedGeometry.SupportConditions.KoszulDualExact
import Canon.Lemmas.DerivedGeometry.SupportConditions.PolynomialAlgebraKernel
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The Koszul dual of a free graded module is the module

For a module `P` over `C` the module `C[x₁, …, xₙ] ⊗ P` is graded by giving `P` degree zero and
every variable degree `-2`.  Its Koszul dual receives `P`, with the generators of the exterior
algebra acting by zero, by `v ↦ 1 ⊗ v` at the empty set, and this is a quasi-isomorphism: the
Koszul kernel of the polynomial algebra contracts onto its constants.

## Main definitions and results

* `DerivedGeometry.SupportConditions.ExteriorAction.trivial`: a module in degree zero.
* `DerivedGeometry.SupportConditions.PolyGrading.tensor`: the grading.
* `DerivedGeometry.SupportConditions.PolyGrading.tensorIncl`: the map, with
  `quasiIsomorphisms_tensorIncl`.
-/

universe u

open CategoryTheory DirectSum MvPolynomial
open scoped TensorProduct

namespace DerivedGeometry.SupportConditions

variable (k : Type u) [CommRing k] {C : Type u} [CommRing C] [Algebra k C]

namespace ExteriorAction

variable (C) (E : Type u) [AddCommGroup E] [Module C E] (P : Type u) [AddCommGroup P] [Module C P]

/-- A module in degree zero, the operators and the differential being zero. -/
noncomputable def trivial : ExteriorAction C E P where
  deg d := if d = 0 then ⊤ else ⊥
  isInternal := by
    classical
    have h : DirectSum.IsInternal fun d : ℤ => (if d = 0 then ⊤ else ⊥ : Submodule C P) := by
      refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
        (iSupIndep_def.2 fun d => ?_) (eq_top_iff.2 (le_iSup_of_le 0 (le_of_eq (if_pos rfl).symm)))
      rcases eq_or_ne d 0 with rfl | hd
      · refine disjoint_bot_right.mono_right (iSup₂_le fun e he => ?_)
        rw [if_neg he]
      · rw [if_neg hd]
        exact disjoint_bot_left
    have e : (fun d : ℤ => (if d = 0 then ⊤ else ⊥ : AddSubgroup P)) =
        fun d : ℤ => (if d = 0 then ⊤ else ⊥ : Submodule C P).toAddSubgroup :=
      funext fun d => by split_ifs <;> rfl
    rw [e]
    exact h
  smul_mem {d} c x hx := by
    split_ifs at hx ⊢
    · exact AddSubgroup.mem_top _
    · rw [AddSubgroup.mem_bot] at hx ⊢
      rw [hx, smul_zero]
  γ := 0
  γ_sq _ := mul_zero _
  γ_mem _ _ _ := zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_d _ := rfl
  d_γ _ _ := by simp

theorem mem_trivial_deg {d : ℤ} {x : P} : x ∈ (trivial C E P).deg d ↔ d = 0 ∨ x = 0 := by
  change x ∈ (if d = 0 then ⊤ else ⊥ : AddSubgroup P) ↔ _
  by_cases h : d = 0 <;> simp [h]

end ExteriorAction

namespace PolyGrading

variable (C) (n : ℕ) (P : Type u) [AddCommGroup P] [Module C P]

/-- The coefficients at the monomials. -/
noncomputable def tensorCoeff :
    MvPolynomial (Fin n) C ⊗[C] P ≃ₗ[C] (Fin n →₀ ℕ) →₀ P :=
  TensorProduct.equivFinsuppOfBasisLeft (MvPolynomial.basisMonomials (Fin n) C)

theorem tensorCoeff_symm_single (μ : Fin n →₀ ℕ) (v : P) :
    (tensorCoeff C n P).symm (Finsupp.single μ v) = monomial μ 1 ⊗ₜ v := by
  rw [← LinearEquiv.coe_coe, tensorCoeff, TensorProduct.equivFinsuppOfBasisLeft_symm]
  simp

/-- The monomials of a degree. -/
def monomialsOfDegree (m : ℤ) : Set (Fin n →₀ ℕ) :=
  {μ | -2 * (μ.degree : ℤ) = m}

/-- The grading of `C[x₁, …, xₙ] ⊗ P` with `P` in degree zero and the variables in degree `-2`. -/
noncomputable def tensor : PolyGrading C n (MvPolynomial (Fin n) C ⊗[C] P) where
  piece m :=
    (Finsupp.supported P C (monomialsOfDegree n m)).map (tensorCoeff C n P).symm.toLinearMap
  isInternal := by
    classical
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_def.2 fun m => ?_) (eq_top_iff.2 fun x _ => ?_)
    · refine Disjoint.mono_right (iSup₂_le fun e he => Submodule.map_mono
        (f := (tensorCoeff C n P).symm.toLinearMap) (Finsupp.supported_mono
          (t := (monomialsOfDegree n m)ᶜ) fun μ (hμ : _ = e) (h : _ = m) => he (hμ.symm.trans h)))
        ?_
      refine Submodule.disjoint_def.2 ?_
      rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
      obtain rfl := (tensorCoeff C n P).symm.injective e
      rw [show y' = 0 from Finsupp.ext fun μ => by
        by_cases hμ : μ ∈ monomialsOfDegree n m
        · exact (Finsupp.mem_supported' C _).1 hy' μ (fun h => h hμ)
        · exact (Finsupp.mem_supported' C _).1 hy μ hμ, map_zero]
    · rw [← (tensorCoeff C n P).symm_apply_apply x, ← (tensorCoeff C n P x).sum_single,
        Finsupp.sum, map_sum]
      refine sum_mem fun μ _ => Submodule.mem_iSup_of_mem (-2 * (μ.degree : ℤ)) ?_
      exact Submodule.mem_map_of_mem (Finsupp.single_mem_supported C _ rfl)
  X_smul_mem i {m v} := by
    rintro ⟨y, hy, rfl⟩
    rw [← y.sum_single, Finsupp.sum, map_sum, Finset.smul_sum]
    refine sum_mem fun μ hμ => ⟨Finsupp.single (μ + Finsupp.single i 1) (y μ), ?_, ?_⟩
    · refine Finsupp.single_mem_supported C _ ?_
      have h : -2 * (μ.degree : ℤ) = m := (Finsupp.mem_supported C _).1 hy hμ
      show -2 * ((μ + Finsupp.single i 1).degree : ℤ) = m - 2
      rw [map_add, Finsupp.degree_single, Nat.cast_add, Nat.cast_one]
      omega
    · rw [LinearEquiv.coe_coe, tensorCoeff_symm_single, tensorCoeff_symm_single,
        TensorProduct.smul_tmul', smul_eq_mul, X, monomial_mul, add_comm, mul_one]

theorem one_tmul_mem_tensor (v : P) :
    (1 : MvPolynomial (Fin n) C) ⊗ₜ[C] v ∈ (tensor C n P).piece 0 :=
  ⟨Finsupp.single 0 v, Finsupp.single_mem_supported C _ (by simp [monomialsOfDegree]),
    (tensorCoeff_symm_single C n P 0 v).trans (by rw [monomial_zero', C_1])⟩

/-- The constant families. -/
noncomputable def constantFamily :
    P →ₗ[C] Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P :=
  LinearMap.single C (fun _ => MvPolynomial (Fin n) C ⊗[C] P) ∅ ∘ₗ
    TensorProduct.mk C (MvPolynomial (Fin n) C) P 1

theorem familyContract_constantFamily (i : Fin n) (v : P) :
    familyContract (MvPolynomial (Fin n) C) (MvPolynomial (Fin n) C ⊗[C] P) i
      (constantFamily C n P v) = 0 := by
  funext s
  rw [familyContract_apply]
  split_ifs
  · rfl
  · simp [constantFamily, Finset.insert_ne_empty]

/-- The map of a module in degree zero into the Koszul dual of the free graded module on it. -/
noncomputable def tensorIncl :
    (ExteriorAction.trivial C (Fin n → C) P).toDGModule k ⟶ (tensor C n P).koszulDual k :=
  ExteriorAction.homOfLinearMap k (constantFamily C n P)
    (fun {d x} hx => by
      rcases (ExteriorAction.mem_trivial_deg C (Fin n → C) P).1 hx with rfl | rfl
      · intro s
        rcases eq_or_ne s ∅ with rfl | hs
        · simpa [constantFamily] using one_tmul_mem_tensor C n P x
        · simp [constantFamily, Pi.single_eq_of_ne hs]
      · rw [map_zero]
        exact zero_mem _)
    (fun v => by
      change constantFamily C n P 0 = differential C n _ (constantFamily C n P v)
      simp [differential_apply, familyContract_constantFamily])
    (fun w v => by
      change constantFamily C n P 0 = vectorAction C n _ w (constantFamily C n P v)
      simp [vectorAction_apply, familyContract_constantFamily])

theorem tensorIncl_apply (v : P) :
    (tensorIncl k C n P).toLinearMap v = constantFamily C n P v :=
  rfl

/-- The polynomial families with coefficients in `P`. -/
noncomputable def familyTensor :
    PolyFamily C n ⊗[C] P ≃ₗ[C] (Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P) :=
  TensorProduct.piLeft C P (fun _ : Finset (Fin n) => MvPolynomial (Fin n) C)

theorem familyTensor_tmul (q : PolyFamily C n) (v : P) :
    familyTensor C n P (q ⊗ₜ v) =
      (LinearMap.toSpanSingleton (MvPolynomial (Fin n) C) (MvPolynomial (Fin n) C ⊗[C] P)
        (1 ⊗ₜ v)).compLeft (Finset (Fin n)) q := by
  funext s
  simp [familyTensor, TensorProduct.smul_tmul']

theorem differential_familyTensor (q : PolyFamily C n) (v : P) :
    differential C n (MvPolynomial (Fin n) C ⊗[C] P) (familyTensor C n P (q ⊗ₜ v)) =
      familyTensor C n P (variableDifferential q ⊗ₜ v) := by
  rw [familyTensor_tmul, familyTensor_tmul]
  exact (compLeft_differential_vectorAction _ q 0).1.symm

theorem familyTensor_constantClass (c : C) (v : P) :
    familyTensor C n P (constantClass c ⊗ₜ v) = constantFamily C n P (c • v) := by
  funext s
  rcases eq_or_ne s ∅ with rfl | hs
  · simp only [familyTensor, constantClass, constantFamily, TensorProduct.piLeft,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, LinearEquiv.piCongrRight_apply, LinearMap.comp_apply,
      LinearMap.single_apply, Pi.single_eq_same, TensorProduct.mk_apply, monomial_zero']
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  · simp [familyTensor, constantClass, constantFamily, Pi.single_eq_of_ne hs]

/-- The constant term. -/
noncomputable def familyConstant :
    (Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P) →ₗ[C] P :=
  (TensorProduct.lid C P).toLinearMap ∘ₗ constantTerm.rTensor P ∘ₗ
    (familyTensor C n P).symm.toLinearMap

theorem familyConstant_familyTensor (q : PolyFamily C n) (v : P) :
    familyConstant C n P (familyTensor C n P (q ⊗ₜ v)) = constantTerm q • v := by
  simp [familyConstant]

theorem familyConstant_constantFamily (v : P) :
    familyConstant C n P (constantFamily C n P v) = v := by
  have h := familyTensor_constantClass C n P 1 v
  rw [one_smul] at h
  rw [← h, familyConstant_familyTensor]
  simp [constantTerm, constantClass]

theorem familyConstant_differential (η : Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P) :
    familyConstant C n P (differential C n _ η) = 0 := by
  obtain ⟨x, rfl⟩ := (familyTensor C n P).surjective η
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul q v =>
    rw [differential_familyTensor, familyConstant_familyTensor]
    exact smul_eq_zero_of_left ((polynomialAlgebraKernel_contraction (B := C) (n := n)).2.2.1 q) v

/-- The families contract onto the constants. -/
theorem exists_familyHomotopy :
    ∃ H : (Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P) →ₗ[C]
        (Finset (Fin n) → MvPolynomial (Fin n) C ⊗[C] P),
      ∀ η, differential C n _ (H η) + H (differential C n _ η) =
        η - constantFamily C n P (familyConstant C n P η) := by
  obtain ⟨h, hh⟩ := (polynomialAlgebraKernel_contraction (B := C) (n := n)).2.2.2
  refine ⟨(familyTensor C n P).toLinearMap ∘ₗ h.rTensor P ∘ₗ
    (familyTensor C n P).symm.toLinearMap, fun η => ?_⟩
  obtain ⟨x, rfl⟩ := (familyTensor C n P).surjective η
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, add_sub_add_comm, ← ha, ← hb]
    abel
  | tmul q v =>
    have e : variableDifferential (h q) + h (variableDifferential q) =
        q - constantClass (constantTerm q) := hh q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.rTensor_tmul, differential_familyTensor, familyConstant_familyTensor,
      ← familyTensor_constantClass, ← map_add, ← map_sub, ← TensorProduct.add_tmul,
      ← TensorProduct.sub_tmul, e]

/-- **The Koszul dual of the free graded module on `P` is `P`.** -/
theorem quasiIsomorphisms_tensorIncl :
    DGModule.quasiIsomorphisms (exteriorDG k C (Fin n → C)).obj (tensorIncl k C n P) := by
  obtain ⟨H, hH⟩ := exists_familyHomotopy C n P
  intro d
  constructor
  · intro y hy
    let K := (tensor C n P).koszulDual k
    have hd : differential C n (MvPolynomial (Fin n) C ⊗[C] P) y = 0 := hy.2
    have hy' : K.d (H y) = y - constantFamily C n P (familyConstant C n P y) := by
      have := hH y
      rw [hd, map_zero, add_zero] at this
      exact this
    have hb : K.component d (K.d (H y)) ∈ K.boundaries d :=
      ⟨_, K.component_mem (d + 1) _, (K.component_d d _).symm⟩
    rw [hy', map_sub, K.component_of_mem hy.1] at hb
    rcases eq_or_ne d 0 with rfl | hd0
    · have hcy : familyConstant C n P y ∈
          ((ExteriorAction.trivial C (Fin n → C) P).toDGModule k).cycles 0 :=
        ⟨(ExteriorAction.mem_trivial_deg C (Fin n → C) P).2 (Or.inl rfl), rfl⟩
      refine ⟨_, hcy, ?_⟩
      have hm : constantFamily C n P (familyConstant C n P y) ∈ K.deg 0 :=
        (tensorIncl k C n P).map_mem hcy.1
      rw [K.component_of_mem hm] at hb
      have := neg_mem hb
      rwa [neg_sub] at this
    · refine ⟨0, zero_mem _, ?_⟩
      have hm : constantFamily C n P (familyConstant C n P y) ∈ K.deg 0 :=
        (tensorIncl k C n P).map_mem
          ((ExteriorAction.mem_trivial_deg C (Fin n → C) P).2 (Or.inl rfl))
      rw [K.component_of_mem_ne hm hd0.symm, sub_zero] at hb
      rw [map_zero, zero_sub]
      exact neg_mem hb
  · rintro x - ⟨w, -, hw⟩
    have := congrArg (familyConstant C n P) hw
    rw [tensorIncl_apply, familyConstant_constantFamily] at this
    rw [← this]
    exact ⟨0, zero_mem _, (map_zero _).trans (familyConstant_differential C n P w).symm⟩

end PolyGrading

end DerivedGeometry.SupportConditions
