import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.Tactic.LinearCombination

open scoped TensorProduct Pointwise

namespace CommDGAlgebra

variable {K M : Type*} [Field K] [Ring M] [Algebra K M] (A : CommDGAlgebra K M)

/-- The differential kills the unit: `d 1 = 0` (graded Leibniz rule in degree 0). -/
theorem d_one : A.d 1 = 0 := by
  have h := A.d_mul 1 A.one_mem
  simpa using h

/-- In a commutative dg algebra over a field with `2 ≠ 0`, an element of odd degree 1 squares to
zero (graded commutativity `ab = (-1)^{ij} ba`). -/
theorem mul_self_eq_zero_of_mem_deg_one (h2 : (2 : K) ≠ 0) {a : M} (ha : a ∈ A.deg 1) :
    a * a = 0 := by
  have h := A.mul_comm' ha ha
  simp only [mul_one, pow_one, neg_smul, one_smul] at h
  have h' : (2 : K) • (a * a) = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel _
  calc a * a = (2 : K)⁻¹ • ((2 : K) • (a * a)) := by rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = 0 := by rw [h', smul_zero]

/-- Degenerate case (reflexivity): the identity is homotopic to itself, by the constant homotopy
`P = C`, `Q = 0`. -/
theorem isHomotopic_id : A.IsHomotopic A (AlgHom.id K M) (AlgHom.id K M) :=
  ⟨{ P := Polynomial.CAlgHom
     Q := 0
     P_mem := by
       intro i a k ha
       simp only [Polynomial.CAlgHom, AlgHom.coe_mk, Polynomial.coeff_C]
       split_ifs
       · exact ha
       · exact zero_mem _
     Q_mem := by intro i a k _; simp
     Q_deg_zero := by intro a _; simp
     Q_mul := by intro j a b _; simp
     P_d := by
       intro a k
       simp only [Polynomial.CAlgHom, AlgHom.coe_mk, Polynomial.coeff_C]
       split_ifs <;> simp
     Q_d := by intro i a k _; simp [Polynomial.CAlgHom]
     eval_zero := by intro a; simp [Polynomial.CAlgHom]
     eval_one := by intro a; simp [Polynomial.CAlgHom] }⟩

end CommDGAlgebra

namespace WeightGradingModels

open TrivSqZeroExt

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- The grading of `R ⊕ Rε`: `R` in degree 0, `Rε` in degree 1. -/
def dualDeg : ℕ → Submodule ℚ (TrivSqZeroExt R R)
  | 0 => { carrier := {x | x.snd = 0}
           add_mem' := by intro a b ha hb; simp_all
           zero_mem' := by simp
           smul_mem' := by intro c x hx; simp_all }
  | 1 => { carrier := {x | x.fst = 0}
           add_mem' := by intro a b ha hb; simp_all
           zero_mem' := by simp
           smul_mem' := by intro c x hx; simp_all }
  | _ + 2 => ⊥

variable {R}

theorem mem_dualDeg_zero {x : TrivSqZeroExt R R} : x ∈ dualDeg R 0 ↔ x.snd = 0 := Iff.rfl
theorem mem_dualDeg_one {x : TrivSqZeroExt R R} : x ∈ dualDeg R 1 ↔ x.fst = 0 := Iff.rfl
theorem dualDeg_two : dualDeg R 2 = ⊥ := rfl
theorem dualDeg_add_two (i : ℕ) : dualDeg R (i + 2) = ⊥ := rfl

theorem dualDeg_isInternal : DirectSum.IsInternal (dualDeg R) := by
  have hd : Disjoint (dualDeg R 0) (dualDeg R 1) :=
    Submodule.disjoint_def.2 fun x h0 h1 => by
      rw [mem_dualDeg_zero] at h0; rw [mem_dualDeg_one] at h1
      ext <;> simp [h0, h1]
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    rcases i with _ | _ | i
    · refine hd.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact absurd rfl hj
      · exact le_rfl
      · simp [dualDeg_add_two]
    · refine hd.symm.mono_right (iSup₂_le fun j hj => ?_)
      rcases j with _ | _ | j
      · exact le_rfl
      · exact absurd rfl hj
      · simp [dualDeg_add_two]
    · simp [dualDeg_add_two]
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← inl_fst_add_inr_snd_eq x]
    exact Submodule.add_mem _ (Submodule.mem_iSup_of_mem 0 (by simp [mem_dualDeg_zero]))
      (Submodule.mem_iSup_of_mem 1 (by simp [mem_dualDeg_one]))

/-- The graded Leibniz rule for `x ↦ D(x.fst) ε` on `R ⊕ Rε`, `D` a derivation. -/
theorem dualD_mul (D : R →ₗ[ℚ] R) (hD : ∀ p q, D (p * q) = D p * q + p * D q) {i : ℕ}
    {a : TrivSqZeroExt R R} (b : TrivSqZeroExt R R) (ha : a ∈ dualDeg R i) :
    (inr (D (a * b).fst) : TrivSqZeroExt R R) =
      inr (D a.fst) * b + (-1 : ℚ) ^ i • (a * inr (D b.fst)) := by
  rcases i with _ | _ | i
  · rw [mem_dualDeg_zero] at ha
    ext <;> simp [ha, hD, mul_comm]
  · rw [mem_dualDeg_one] at ha
    ext <;> simp [ha]
  · rw [dualDeg_add_two, Submodule.mem_bot] at ha; simp [ha]

/-- `R ⊕ Rε` with `d(r + sε) = D(r) ε`, a commutative dg algebra for a derivation `D` of `R`. -/
def dualModel (D : R →ₗ[ℚ] R) (hD : ∀ p q, D (p * q) = D p * q + p * D q) :
    CommDGAlgebra ℚ (TrivSqZeroExt R R) where
  deg := dualDeg R
  isInternal := dualDeg_isInternal
  one_mem := by simp [mem_dualDeg_zero]
  mul_mem {i j a b} ha hb := by
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · rw [mem_dualDeg_zero] at ha hb; simp [mem_dualDeg_zero, ha, hb]
      · rw [mem_dualDeg_one] at hb; simp [mem_dualDeg_one, hb]
      · rw [dualDeg_add_two, Submodule.mem_bot] at hb; simp [hb]
    · rcases j with _ | _ | j
      · rw [mem_dualDeg_one] at ha; simp [mem_dualDeg_one, ha]
      · rw [mem_dualDeg_one] at ha hb
        simp [dualDeg_two, TrivSqZeroExt.ext_iff, ha, hb]
      · rw [dualDeg_add_two, Submodule.mem_bot] at hb; simp [hb]
    · rw [dualDeg_add_two, Submodule.mem_bot] at ha; simp [ha]
  d :=
    { toFun := fun x => inr (D x.fst)
      map_add' := by intro x y; simp [add_smul]
      map_smul' := by intro c x; simp }
  d_mem {i a} ha := by
    rcases i with _ | _ | i
    · simp [mem_dualDeg_one]
    · rw [mem_dualDeg_one] at ha; simp [dualDeg_two, ha]
    · rw [dualDeg_add_two, Submodule.mem_bot] at ha; simp [ha]
  d_comp_d := by ext x <;> simp
  d_mul {i a} b ha := dualD_mul D hD b ha
  mul_comm' {i j a b} ha hb := by
    rcases i with _ | _ | i
    · rcases j with _ | _ | j
      · ext <;> simp [mul_comm]
      · ext <;> simp [mul_comm]
      · rw [dualDeg_add_two, Submodule.mem_bot] at hb; simp [hb]
    · rcases j with _ | _ | j
      · ext <;> simp [mul_comm]
      · rw [mem_dualDeg_one] at ha hb
        ext <;> simp [ha, hb]
      · rw [dualDeg_add_two, Submodule.mem_bot] at hb; simp [hb]
    · rw [dualDeg_add_two, Submodule.mem_bot] at ha; simp [ha]

theorem dualModel_d_apply (D : R →ₗ[ℚ] R) (hD : ∀ p q, D (p * q) = D p * q + p * D q)
    (x : TrivSqZeroExt R R) : (dualModel D hD).d x = inr (D x.fst) := rfl

/-- The two-step filtration `e_0 = K`, `e_{n+1} = M`. -/
def twoStepFilt (K M : Type*) [Field K] [Ring M] [Algebra K M] : ℕ → Subalgebra K M
  | 0 => ⊥
  | _ + 1 => ⊤

theorem twoStepFilt_zero (K M : Type*) [Field K] [Ring M] [Algebra K M] :
    twoStepFilt K M 0 = ⊥ := rfl

theorem twoStepFilt_succ (K M : Type*) [Field K] [Ring M] [Algebra K M] (n : ℕ) :
    twoStepFilt K M (n + 1) = ⊤ := rfl

theorem twoStepFilt_one (K M : Type*) [Field K] [Ring M] [Algebra K M] :
    twoStepFilt K M 1 = ⊤ := rfl

theorem twoStepFilt_mono (K M : Type*) [Field K] [Ring M] [Algebra K M] :
    Monotone (twoStepFilt K M) :=
  monotone_nat_of_le_succ fun n => by cases n <;> simp [twoStepFilt_zero, twoStepFilt_succ]

/-- A finitely generated commutative dg algebra with the two-step filtration. -/
noncomputable def twoStep {K M : Type*} [Field K] [Ring M] [Algebra K M] (A : CommDGAlgebra K M)
    (hfg : (⊤ : Subalgebra K M).FG) : FilteredCommDGAlgebra K M :=
  { A with
    filt := twoStepFilt K M
    filt_mono := twoStepFilt_mono K M
    filt_exhaustive := fun _ => ⟨1, by rw [twoStepFilt_one]; exact Algebra.mem_top⟩
    filt_graded := fun n => by
      rcases n with _ | n
      · simp only [twoStepFilt_zero]
        refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
        rintro x ⟨r, rfl⟩
        refine Submodule.mem_iSup_of_mem 0 ⟨⟨r, rfl⟩, ?_⟩
        show algebraMap K M r ∈ A.deg 0
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ r A.one_mem
      · simp only [twoStepFilt_succ, Algebra.top_toSubmodule, top_inf_eq]
        exact A.isInternal.submodule_iSup_eq_top.symm
    filt_d := fun {n a} ha => by
      rcases n with _ | n
      · rw [twoStepFilt_zero] at ha ⊢
        obtain ⟨r, rfl⟩ := ha
        have h0 : A.d (algebraMap K M r) = 0 := by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, A.d_one, smul_zero]
        show A.d (algebraMap K M r) ∈ _
        rw [h0]
        exact Subalgebra.zero_mem _
      · rw [twoStepFilt_succ]
        exact Algebra.mem_top
    filt_fg := fun n => by
      rcases n with _ | n
      · rw [twoStepFilt_zero]
        exact Subalgebra.fg_bot
      · rw [twoStepFilt_succ]
        exact hfg }

/-- The minimal model `Λ(y)`, `|y| = 1`, `d = 0`, of the circle, with the filtration
`e_0 = ℚ`, `e_{n+1} = Λ(y)`. -/
noncomputable def circle : FilteredCommDGAlgebra ℚ (DualNumber ℚ) :=
  twoStep (dualModel (0 : ℚ →ₗ[ℚ] ℚ) (by simp)) (by
    refine Subalgebra.fg_of_submodule_fg (Submodule.fg_def.2
      ⟨{1, inr 1}, Set.toFinite _, eq_top_iff.2 fun x _ => ?_⟩)
    have hx : x = x.fst • (1 : DualNumber ℚ) + x.snd • inr (1 : ℚ) := by ext <;> simp
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))

theorem circle_d (x : DualNumber ℚ) : circle.d x = 0 := by
  show inr ((0 : ℚ →ₗ[ℚ] ℚ) x.fst) = 0
  simp

theorem circle_filt_zero : circle.filt 0 = ⊥ := rfl

theorem circle_filt_succ (n : ℕ) : circle.filt (n + 1) = ⊤ := rfl

theorem mem_circle_deg_one {x : DualNumber ℚ} : x ∈ circle.deg 1 ↔ x.fst = 0 := Iff.rfl

/-- The polynomial de Rham forms `ℚ[s] ⊕ ℚ[s] ds` on the interval. -/
noncomputable def interval : CommDGAlgebra ℚ (TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ)) :=
  dualModel Polynomial.derivative fun _ _ => Polynomial.derivative_mul

/-- Test (nonzero differential): in the de Rham forms on the interval, `d s = ds`. -/
theorem interval_d_X : interval.d (inl Polynomial.X) = inr 1 := by
  simp [interval, dualModel_d_apply]

/-- The polynomial de Rham forms `ℚ[s] ⊕ ℚ[s] ds` on the interval, with the graded
Leibniz rule checked directly, form a commutative dg algebra with `d s = ds`. -/
theorem exists_interval : ∃ A : CommDGAlgebra ℚ (TrivSqZeroExt (Polynomial ℚ) (Polynomial ℚ)),
    A.d (inl Polynomial.X) = inr 1 :=
  ⟨{ interval with
      d_mul := fun {_ _} b ha => dualD_mul Polynomial.derivative
        (fun _ _ => Polynomial.derivative_mul) b ha }, interval_d_X⟩

/-- The two-step filtration `e_0 = ℚ ⊆ e_1 = Λ(y)` of the circle model is an admissible
(increasing) filtration. -/
theorem exists_circle : ∃ A : FilteredCommDGAlgebra ℚ (DualNumber ℚ),
    A.filt 0 = ⊥ ∧ A.filt 1 = ⊤ :=
  ⟨{ circle with filt_mono := twoStepFilt_mono ℚ (DualNumber ℚ) }, rfl, rfl⟩

/-- The automorphism `y ↦ q y` of `Λ(y)`. -/
noncomputable def scaleEquiv (q : ℚ) (hq : q ≠ 0) : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ where
  toFun x := inl x.fst + inr (q * x.snd)
  invFun x := inl x.fst + inr (q⁻¹ * x.snd)
  left_inv x := by ext <;> simp [hq]
  right_inv x := by ext <;> simp [hq]
  map_mul' x y := by
    ext <;> simp
    ring
  map_add' x y := by
    ext <;> simp
    ring
  commutes' r := by ext <;> simp [algebraMap_eq_inl]

theorem scaleEquiv_apply (q : ℚ) (hq : q ≠ 0) (x : DualNumber ℚ) :
    scaleEquiv q hq x = inl x.fst + inr (q * x.snd) := rfl

theorem scaleEquiv_eps (q : ℚ) (hq : q ≠ 0) :
    scaleEquiv q hq DualNumber.eps = q • DualNumber.eps := by
  ext <;> simp [scaleEquiv_apply]

theorem smul_submodule_eq {M : Type*} [Ring M] [Algebra ℚ M] (σ : M ≃ₐ[ℚ] M)
    (S : Submodule ℚ M) (h : ∀ x, σ x ∈ S ↔ x ∈ S) : σ • S = S := by
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [AlgEquiv.smul_def]
    exact (h x).2 hx
  · intro hy
    exact ⟨σ.symm y, (h _).1 (by simpa using hy), by simp [AlgEquiv.smul_def]⟩

/-- `y ↦ q y` (`q ≠ 0`) lies in the group `G` of the circle model. -/
theorem scaleEquiv_mem_filtAut (q : ℚ) (hq : q ≠ 0) : scaleEquiv q hq ∈ circle.filtAut := by
  refine ⟨⟨Subgroup.mem_iInf.2 fun i => ?_, Subgroup.mem_iInf.2 fun n => ?_⟩, fun a => ?_⟩
  · refine MulAction.mem_stabilizer_iff.2 (smul_submodule_eq _ _ fun x => ?_)
    rcases i with _ | _ | i
    · show (scaleEquiv q hq x).snd = 0 ↔ x.snd = 0
      simp [scaleEquiv_apply, hq]
    · show (scaleEquiv q hq x).fst = 0 ↔ x.fst = 0
      simp [scaleEquiv_apply]
    · show scaleEquiv q hq x ∈ (⊥ : Submodule ℚ _) ↔ x ∈ (⊥ : Submodule ℚ _)
      simp
  · refine MulAction.mem_stabilizer_iff.2 (smul_submodule_eq _ _ fun x => ?_)
    rcases n with _ | n
    · simp only [circle_filt_zero, Subalgebra.mem_toSubmodule]
      rw [Algebra.mem_bot, Algebra.mem_bot]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, (scaleEquiv q hq).injective (by rw [AlgEquiv.commutes, hr])⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r, ((scaleEquiv q hq).commutes r).symm⟩
    · simp [circle_filt_succ]
  · rw [circle_d, circle_d, map_zero]

/-- `y ↦ q y` as an element of `G`. -/
noncomputable def scaleG (q : ℚ) (hq : q ≠ 0) : circle.filtAut :=
  ⟨scaleEquiv q hq, scaleEquiv_mem_filtAut q hq⟩

theorem fst_aut_eps (σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) : (σ DualNumber.eps).fst = 0 := by
  have h : σ DualNumber.eps * σ DualNumber.eps = 0 := by
    rw [← map_mul, DualNumber.eps_mul_eps, map_zero]
  have h' := congrArg TrivSqZeroExt.fst h
  rw [fst_mul, fst_zero] at h'
  exact mul_self_eq_zero.1 h'

theorem aut_eps (σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) :
    σ DualNumber.eps = (σ DualNumber.eps).snd • DualNumber.eps := by
  ext <;> simp [fst_aut_eps]

/-- The eigenvalue of an element of `G` on the generator `y`. -/
noncomputable def epsChar : circle.filtAut →* ℚ where
  toFun σ := ((σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) DualNumber.eps).snd
  map_one' := by simp
  map_mul' σ τ := by
    change ((σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) ((τ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ)
      DualNumber.eps)).snd = _
    conv_lhs => rw [aut_eps (τ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ)]
    rw [map_smul, snd_smul, smul_eq_mul, mul_comm]

/-- Homotopic maps out of the circle model agree on the generator `y` (char 0). -/
theorem homotopy_eps {f g : DualNumber ℚ →ₐ[ℚ] DualNumber ℚ}
    (h : CommDGAlgebra.Homotopy circle.toCommDGAlgebra circle.toCommDGAlgebra f g) :
    f DualNumber.eps = g DualNumber.eps := by
  have hε : DualNumber.eps ∈ circle.deg 1 := by rw [mem_circle_deg_one]; simp
  have hder : Polynomial.derivative (h.P DualNumber.eps) = 0 := by
    refine Polynomial.ext fun k => ?_
    have hk := h.Q_d k hε
    rw [circle_d, circle_d, map_zero, Polynomial.coeff_zero] at hk
    rw [Polynomial.coeff_zero]
    simpa using hk
  have := IsAddTorsionFree.of_module_rat (DualNumber ℚ)
  have hc := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.1 hder)
  rw [← h.eval_zero, ← h.eval_one, hc, Polynomial.eval_C, Polynomial.eval_C]

/-- Non-instance: `y ↦ 2y` is not homotopic to the identity on the circle model. -/
theorem not_isHomotopic_scale_two :
    ¬ CommDGAlgebra.IsHomotopic circle.toCommDGAlgebra circle.toCommDGAlgebra
      ((scaleEquiv 2 two_ne_zero : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) : DualNumber ℚ →ₐ[ℚ] _)
      (AlgHom.id ℚ _) := by
  rintro ⟨h⟩
  have h1 := congrArg TrivSqZeroExt.snd (homotopy_eps h)
  simp [scaleEquiv_apply] at h1

/-- Non-instance: the class of `y ↦ 2y` in `Aut^h` of the circle model is not the identity. -/
theorem autH_scale_two_ne_one : (QuotientGroup.mk (scaleG 2 two_ne_zero) : circle.AutH) ≠ 1 := by
  rw [Ne, QuotientGroup.eq_one_iff]
  intro hmem
  have hle : circle.homotopicToId ≤ epsChar.toHomUnits.ker := by
    refine Subgroup.normalClosure_le_normal fun σ hσ => ?_
    obtain ⟨h⟩ := hσ
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    ext
    simp only [MonoidHom.coe_toHomUnits, Units.val_one]
    show ((σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) DualNumber.eps).snd = 1
    rw [show (σ : DualNumber ℚ ≃ₐ[ℚ] DualNumber ℚ) DualNumber.eps = DualNumber.eps from
      homotopy_eps h]
    simp
  have h2 := congrArg Units.val (MonoidHom.mem_ker.1 (hle hmem))
  simp only [MonoidHom.coe_toHomUnits, Units.val_one] at h2
  have : ((scaleEquiv 2 two_ne_zero) DualNumber.eps).snd = (1 : ℚ) := h2
  simp [scaleEquiv_apply] at this

/-- Elements of `G` map cocycles to cocycles. -/
theorem filtAut_map_cocycle {K M : Type*} [Field K] [Ring M] [Algebra K M]
    (A : FilteredCommDGAlgebra K M) (σ : A.filtAut) {a : M} (ha : A.d a = 0) :
    A.d ((σ : M ≃ₐ[K] M) a) = 0 := by
  rw [← σ.2.2 a, ha, map_zero]

/-- The 2-adic valuation `ℚˣ → ℤ`. -/
noncomputable def val2 : ℚˣ →* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (padicValRat 2 u)
  map_one' := by simp
  map_mul' u v := by rw [Units.val_mul, padicValRat.mul u.ne_zero v.ne_zero, ofAdd_add]

/-- For `σ = (y ↦ 2y)` on the circle model and `ν` the 2-adic valuation, `1 ⊗ y` has
weight 1. -/
theorem tmul_eps_mem_weightGrading_one :
    (1 : ℚ) ⊗ₜ[ℚ] (DualNumber.eps : DualNumber ℚ) ∈ FilteredCommDGAlgebra.weightGrading ℚ
      (scaleG 2 two_ne_zero)
      (val2.comp (FilteredCommDGAlgebra.eigenvalueGroup ℚ (scaleG 2 two_ne_zero)).subtype) 1 := by
  have hv : FilteredCommDGAlgebra.baseChangeAut ℚ (scaleG 2 two_ne_zero)
      ((1 : ℚ) ⊗ₜ[ℚ] (DualNumber.eps : DualNumber ℚ)) =
        (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℚ] DualNumber.eps) := by
    rw [FilteredCommDGAlgebra.baseChangeAut, LinearMap.baseChange_tmul, ← TensorProduct.tmul_smul]
    congr 1
    exact scaleEquiv_eps 2 two_ne_zero
  have hne : (1 : ℚ) ⊗ₜ[ℚ] (DualNumber.eps : DualNumber ℚ) ≠ 0 := by
    intro h
    have h' := congrArg (fun z => (TensorProduct.lid ℚ (DualNumber ℚ) z).snd) h
    simp at h'
  have hmem : Units.mk0 (2 : ℚ) two_ne_zero ∈
      FilteredCommDGAlgebra.eigenvalueGroup ℚ (scaleG 2 two_ne_zero) :=
    Subgroup.subset_closure
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hv, hne⟩)
  refine Submodule.mem_iSup_of_mem ⟨_, hmem⟩ (Submodule.mem_iSup_of_mem ?_
    (Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.2 hv)))
  show Multiplicative.ofAdd (padicValRat 2 (2 : ℚ)) = Multiplicative.ofAdd 1
  have := padicValRat.self (p := 2) one_lt_two
  simp only [Nat.cast_ofNat] at this
  rw [this]

section IntervalHomotopy

open Polynomial

/-- The algebra map `Λ(y) → S`, `a + b y ↦ a + b e`, for `e² = 0`. -/
noncomputable def dualHom {S : Type*} [CommRing S] [Algebra ℚ S] (e : S) (he : e * e = 0) :
    DualNumber ℚ →ₐ[ℚ] S where
  toFun x := algebraMap ℚ S x.fst + x.snd • e
  map_one' := by simp
  map_mul' x y := by
    simp only [fst_mul, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      Algebra.smul_def, map_mul, map_add]
    linear_combination (-(algebraMap ℚ S x.snd * algebraMap ℚ S y.snd)) * he
  map_zero' := by simp
  map_add' x y := by
    simp only [fst_add, snd_add, map_add, add_smul]
    abel
  commutes' r := by simp [algebraMap_eq_inl]

theorem dualHom_apply {S : Type*} [CommRing S] [Algebra ℚ S] (e : S) (he : e * e = 0)
    (x : DualNumber ℚ) : dualHom e he x = algebraMap ℚ S x.fst + x.snd • e := rfl

/-- The polynomial de Rham forms on the interval. -/
abbrev Forms := TrivSqZeroExt ℚ[X] ℚ[X]

/-- The form `ds`. -/
noncomputable def ds : Forms := inr 1

@[simp] theorem fst_ds : ds.fst = 0 := rfl

@[simp] theorem snd_ds : ds.snd = 1 := rfl

theorem ds_mul_ds : ds * ds = 0 := by ext <;> simp [ds]

theorem algebraMap_forms (r : ℚ) : algebraMap ℚ Forms r = inl (C r) := by
  rw [algebraMap_eq_inl', Polynomial.algebraMap_eq]

/-- `y ↦ 0`. -/
noncomputable def zeroMap : DualNumber ℚ →ₐ[ℚ] Forms := dualHom 0 (mul_zero 0)

/-- `y ↦ ds`. -/
noncomputable def dsMap : DualNumber ℚ →ₐ[ℚ] Forms := dualHom ds ds_mul_ds

theorem monomial_ds_mul_self : monomial 1 ds * monomial 1 ds = 0 := by
  rw [monomial_mul_monomial, ds_mul_ds, monomial_zero_right]

/-- The `Λ⁰(t, dt)` component `a + b y ↦ a + b t ds`. -/
noncomputable def homP : DualNumber ℚ →ₐ[ℚ] Polynomial Forms :=
  dualHom (monomial 1 ds) monomial_ds_mul_self

/-- The `dt` component `a + b y ↦ b s`. -/
noncomputable def homQ : DualNumber ℚ →ₗ[ℚ] Polynomial Forms where
  toFun x := x.snd • C (inl X)
  map_add' x y := by rw [snd_add, add_smul]
  map_smul' c x := by rw [snd_smul, smul_eq_mul, mul_smul, RingHom.id_apply]

theorem smul_polyForms (r : ℚ) (p : Polynomial Forms) :
    r • p = algebraMap ℚ (Polynomial Forms) r * p :=
  Algebra.smul_def r p

theorem homP_apply (x : DualNumber ℚ) :
    homP x = algebraMap ℚ (Polynomial Forms) x.fst + x.snd • monomial 1 ds := rfl

theorem homQ_apply (x : DualNumber ℚ) : homQ x = x.snd • C (inl X) := rfl

theorem coeff_homP (x : DualNumber ℚ) (k : ℕ) :
    (homP x).coeff k =
      (if k = 0 then inl (C x.fst) else 0) + (if k = 1 then x.snd • ds else 0) := by
  rw [homP_apply, Polynomial.algebraMap_apply, algebraMap_forms, coeff_add, coeff_C, coeff_smul,
    coeff_monomial]
  congr 1
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · exact smul_zero _

theorem coeff_homQ (x : DualNumber ℚ) (k : ℕ) :
    (homQ x).coeff k = if k = 0 then x.snd • inl X else 0 := by
  rw [homQ_apply, coeff_smul, coeff_C]
  split_ifs
  · rfl
  · exact smul_zero _

theorem derivative_homP (x : DualNumber ℚ) : derivative (homP x) = C (x.snd • ds) := by
  rw [homP_apply, Polynomial.algebraMap_apply, derivative_add, derivative_C, zero_add,
    derivative_smul, derivative_monomial, ← C_mul_X_pow_eq_monomial, Nat.cast_one, mul_one,
    pow_zero, mul_one, smul_C]

theorem mem_circle_deg_zero {x : DualNumber ℚ} : x ∈ circle.deg 0 ↔ x.snd = 0 := Iff.rfl

theorem circle_deg_add_two (i : ℕ) : circle.deg (i + 2) = ⊥ := rfl

theorem mem_interval_deg_zero {x : Forms} : x ∈ interval.deg 0 ↔ x.snd = 0 := Iff.rfl

theorem mem_interval_deg_one {x : Forms} : x ∈ interval.deg 1 ↔ x.fst = 0 := Iff.rfl

theorem interval_d_apply (x : Forms) : interval.d x = inr (derivative x.fst) := rfl

/-- Test (positive homotopy): the homotopy `y ↦ t ds + s dt = d(st)` (`P y = t ds`, `Q y = s`)
from `y ↦ 0` to `y ↦ ds`, dga maps from the circle model `Λ(y)` to the polynomial de Rham forms
`Ω(Δ¹)` on the interval; the two maps are distinct (`zeroMap_ne_dsMap`). -/
noncomputable def intervalHomotopy :
    CommDGAlgebra.Homotopy circle.toCommDGAlgebra interval zeroMap dsMap where
  P := homP
  Q := homQ
  P_mem {i a} k ha := by
    rw [coeff_homP]
    rcases i with _ | _ | i
    · rw [mem_circle_deg_zero] at ha
      rw [mem_interval_deg_zero]
      split_ifs <;> simp [ha]
    · rw [mem_circle_deg_one] at ha
      rw [mem_interval_deg_one]
      split_ifs <;> simp [ha]
    · rw [circle_deg_add_two, Submodule.mem_bot] at ha
      subst ha
      split_ifs <;> simp
  Q_mem {i a} k ha := by
    rw [coeff_homQ]
    rcases i with _ | i
    · rw [mem_interval_deg_zero]
      split_ifs <;> simp
    · rw [circle_deg_add_two, Submodule.mem_bot] at ha
      subst ha
      split_ifs <;> simp
  Q_deg_zero {a} ha := by
    rw [mem_circle_deg_zero] at ha
    rw [homQ_apply, ha, zero_smul]
  Q_mul {j} a b hb := by
    rcases j with _ | _ | j
    · rw [mem_circle_deg_zero] at hb
      have hab : (a * b).snd = a.snd * b.fst := by simp [snd_mul, hb, mul_comm]
      rw [homQ_apply, homQ_apply, homQ_apply, homP_apply, homP_apply, hab, hb]
      simp only [smul_polyForms, map_mul, map_zero, pow_zero, one_mul, map_one]
      ring
    · rw [mem_circle_deg_one] at hb
      have hab : (a * b).snd = a.fst * b.snd := by simp [snd_mul, hb]
      rw [homQ_apply, homQ_apply, homQ_apply, homP_apply, homP_apply, hab, hb]
      have hm : algebraMap ℚ (Polynomial Forms) ((-1) ^ (0 + 1)) = -1 := by simp
      simp only [smul_polyForms, map_mul, map_zero, hm]
      ring
    · rw [circle_deg_add_two, Submodule.mem_bot] at hb
      subst hb
      simp
  P_d a k := by
    rw [circle_d, map_zero, coeff_zero, interval_d_apply, coeff_homP]
    split_ifs <;> simp
  Q_d {i a} k ha := by
    rw [circle_d, map_zero, coeff_zero, derivative_homP, coeff_homQ, coeff_C]
    split_ifs
    · rcases i with _ | _ | i
      · rw [mem_circle_deg_zero] at ha
        simp [ha]
      · rw [mem_circle_deg_one] at ha
        rw [interval_d_apply]
        ext <;> simp
      · rw [circle_deg_add_two, Submodule.mem_bot] at ha
        subst ha
        simp
    · simp
  eval_zero a := by
    rw [homP_apply, zeroMap, dualHom_apply]
    simp [Polynomial.eval_smul]
  eval_one a := by
    rw [homP_apply, dsMap, dualHom_apply]
    simp [Polynomial.eval_smul]

/-- The two endpoints of `intervalHomotopy` are distinct maps: `y ↦ 0` and `y ↦ ds`. -/
theorem zeroMap_ne_dsMap : zeroMap ≠ dsMap := by
  intro h
  have h1 := congrArg (fun φ : DualNumber ℚ →ₐ[ℚ] Forms => (φ DualNumber.eps).snd) h
  simp [zeroMap, dsMap, dualHom_apply] at h1

/-- `y ↦ 0` and `y ↦ ds` are homotopic (`ds = d s` is exact). -/
theorem isHomotopic_zeroMap_dsMap :
    CommDGAlgebra.IsHomotopic circle.toCommDGAlgebra interval zeroMap dsMap :=
  ⟨intervalHomotopy⟩

end IntervalHomotopy

section IntervalShift

open Polynomial

/-- `Ω(Δ¹) = ℚ[s, ds]` is generated by `s` and `ds`. -/
theorem forms_fg : (⊤ : Subalgebra ℚ Forms).FG := by
  refine Subalgebra.fg_def.2 ⟨{inl X, ds}, Set.toFinite _, eq_top_iff.2 fun x _ => ?_⟩
  have hinl : ∀ p : ℚ[X], (inl p : Forms) ∈ Algebra.adjoin ℚ ({inl X, ds} : Set Forms) := by
    intro p
    have hp : (inl p : Forms) = aeval (inl X : Forms) p := by
      rw [show (inl X : Forms) = inlAlgHom ℚ ℚ[X] ℚ[X] X from rfl, aeval_algHom_apply,
        aeval_X_left_apply, inlAlgHom_apply]
    rw [hp]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
      (aeval_mem_adjoin_singleton ℚ _)
  have hx : x = inl x.fst + inl x.snd * ds := by ext <;> simp [ds]
  rw [hx]
  exact Subalgebra.add_mem _ (hinl _) (Subalgebra.mul_mem _ (hinl _)
    (Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)))

/-- `Ω(Δ¹)` with the two-step filtration `e_0 = ℚ`, `e_{n+1} = Ω(Δ¹)`. -/
noncomputable def intervalF : FilteredCommDGAlgebra ℚ Forms := twoStep interval forms_fg

theorem mem_intervalF_deg_zero {x : Forms} : x ∈ intervalF.deg 0 ↔ x.snd = 0 := Iff.rfl

theorem mem_intervalF_deg_one {x : Forms} : x ∈ intervalF.deg 1 ↔ x.fst = 0 := Iff.rfl

theorem intervalF_deg_add_two (i : ℕ) : intervalF.deg (i + 2) = ⊥ := rfl

theorem intervalF_d_apply (x : Forms) : intervalF.d x = inr (derivative x.fst) := rfl

theorem intervalF_filt_zero : intervalF.filt 0 = ⊥ := rfl

theorem intervalF_filt_succ (n : ℕ) : intervalF.filt (n + 1) = ⊤ := rfl

theorem comp_X_add_one_eq_zero_iff {p : ℚ[X]} : p.comp (X + 1) = 0 ↔ p = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun q => q.comp (X - 1)) h
    simpa [comp_assoc] using h'
  · rintro rfl
    simp

/-- The translation `s ↦ s + 1` of `Ω(Δ¹)`: `p + q ds ↦ p(s + 1) + q(s + 1) ds`. -/
noncomputable def shiftEquiv : Forms ≃ₐ[ℚ] Forms where
  toFun x := inl (x.fst.comp (X + 1)) + inr (x.snd.comp (X + 1))
  invFun x := inl (x.fst.comp (X - 1)) + inr (x.snd.comp (X - 1))
  left_inv x := by ext <;> simp [comp_assoc]
  right_inv x := by ext <;> simp [comp_assoc]
  map_mul' x y := by
    ext <;> simp [mul_comp, add_comp]
  map_add' x y := by ext <;> simp [add_comp]
  commutes' r := by ext <;> simp [algebraMap_eq_inl']

theorem shiftEquiv_apply (x : Forms) :
    shiftEquiv x = inl (x.fst.comp (X + 1)) + inr (x.snd.comp (X + 1)) := rfl

/-- `s ↦ s + 1` lies in the group `G` of `Ω(Δ¹)` with the two-step filtration. -/
theorem shiftEquiv_mem_filtAut : shiftEquiv ∈ intervalF.filtAut := by
  refine ⟨⟨Subgroup.mem_iInf.2 fun i => ?_, Subgroup.mem_iInf.2 fun n => ?_⟩, fun a => ?_⟩
  · refine MulAction.mem_stabilizer_iff.2 (smul_submodule_eq _ _ fun x => ?_)
    rcases i with _ | _ | i
    · rw [mem_intervalF_deg_zero, mem_intervalF_deg_zero]
      simp [shiftEquiv_apply, comp_X_add_one_eq_zero_iff]
    · rw [mem_intervalF_deg_one, mem_intervalF_deg_one]
      simp [shiftEquiv_apply, comp_X_add_one_eq_zero_iff]
    · show shiftEquiv x ∈ (⊥ : Submodule ℚ _) ↔ x ∈ (⊥ : Submodule ℚ _)
      simp
  · refine MulAction.mem_stabilizer_iff.2 (smul_submodule_eq _ _ fun x => ?_)
    rcases n with _ | n
    · simp only [intervalF_filt_zero, Subalgebra.mem_toSubmodule]
      rw [Algebra.mem_bot, Algebra.mem_bot]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨r, shiftEquiv.injective (by rw [AlgEquiv.commutes, hr])⟩
      · rintro ⟨r, rfl⟩
        exact ⟨r, (shiftEquiv.commutes r).symm⟩
    · simp [intervalF_filt_succ]
  · rw [intervalF_d_apply, intervalF_d_apply, shiftEquiv_apply, shiftEquiv_apply]
    ext <;> simp [derivative_comp]

/-- `s ↦ s + 1` as an element of `G`. -/
noncomputable def shiftG : intervalF.filtAut := ⟨shiftEquiv, shiftEquiv_mem_filtAut⟩

/-- `s ↦ s + 1` is not the identity. -/
theorem shiftG_ne_one : shiftG ≠ 1 := by
  intro h
  have h1 := congrArg (fun σ : intervalF.filtAut =>
    ((σ : Forms ≃ₐ[ℚ] Forms) (inl X)).fst.eval 0) h
  simp [shiftG, shiftEquiv_apply] at h1

/-- The substitution `p(s) ↦ p(s + 1 - t)`, `ℚ[s] → ℚ[s][t]`. -/
noncomputable def shiftSub : ℚ[X] →ₐ[ℚ] Polynomial ℚ[X] :=
  aeval (C (X + 1) - X : Polynomial ℚ[X])

theorem shiftSub_mul_X (p : ℚ[X]) :
    shiftSub (p * X) = shiftSub p * (C (X + 1) - X) := by
  simp [shiftSub]

theorem eval_shiftSub (p c : ℚ[X]) : (shiftSub p).eval c = p.comp (X + 1 - c) := by
  induction p using Polynomial.induction_on with
  | C a => simp [shiftSub, Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, eval_add, hp, hq, add_comp]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, shiftSub_mul_X, eval_mul, h, mul_comp (C a * X ^ n) X, X_comp]
    simp

theorem coeff_mul_shift_zero (g : Polynomial ℚ[X]) :
    (g * (C (X + 1) - X)).coeff 0 = g.coeff 0 * (X + 1) := by
  rw [mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X_zero, sub_zero]

theorem coeff_mul_shift_succ (g : Polynomial ℚ[X]) (k : ℕ) :
    (g * (C (X + 1) - X)).coeff (k + 1) = g.coeff (k + 1) * (X + 1) - g.coeff k := by
  rw [mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X]

/-- Differentiating `p(s + 1 - t)` in `s`, coefficientwise in `t`, gives `p'(s + 1 - t)`. -/
theorem derivative_coeff_shiftSub (p : ℚ[X]) (k : ℕ) :
    derivative ((shiftSub p).coeff k) = (shiftSub (derivative p)).coeff k := by
  induction p using Polynomial.induction_on generalizing k with
  | C a =>
    simp only [shiftSub, aeval_C, Polynomial.algebraMap_apply, coeff_C, derivative_C, map_zero,
      coeff_zero]
    split_ifs <;> simp
  | add p q hp hq => rw [map_add, coeff_add, derivative_add, hp, hq, derivative_add, map_add,
      coeff_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add, shiftSub_mul_X,
      shiftSub_mul_X, coeff_add]
    rcases k with _ | k
    · rw [coeff_mul_shift_zero, coeff_mul_shift_zero, derivative_mul, h]
      simp
    · rw [coeff_mul_shift_succ, coeff_mul_shift_succ, derivative_sub, derivative_mul, h, h]
      simp only [derivative_add, derivative_X, derivative_one, add_zero, mul_one]
      ring

/-- Differentiating `p(s + 1 - t)` in `t` gives `-p'(s + 1 - t)`. -/
theorem derivative_shiftSub (p : ℚ[X]) :
    derivative (shiftSub p) = -shiftSub (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => simp [shiftSub, Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add, derivative_add, hp, hq, derivative_add, map_add, neg_add]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, derivative_mul (f := C a * X ^ n) (g := X), derivative_X, mul_one,
      map_add, shiftSub_mul_X, shiftSub_mul_X, derivative_mul, h]
    simp only [derivative_sub, derivative_C, derivative_X, zero_sub]
    ring

/-- The algebra map `ℚ[s] ⊕ ℚ[s] ds → S`, `p + q ds ↦ f p + f q · e`, for `e² = 0`. -/
noncomputable def formsLift {S : Type*} [CommRing S] [Algebra ℚ S] (f : ℚ[X] →ₐ[ℚ] S) (e : S)
    (he : e * e = 0) : Forms →ₐ[ℚ] S where
  toFun x := f x.fst + f x.snd * e
  map_one' := by simp
  map_mul' x y := by
    simp only [fst_mul, snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      map_mul, map_add]
    linear_combination (-(f x.snd * f y.snd)) * he
  map_zero' := by simp
  map_add' x y := by
    simp only [fst_add, snd_add, map_add, add_mul]
    abel
  commutes' r := by
    have h := f.commutes r
    rw [Polynomial.algebraMap_eq] at h
    simpa [algebraMap_eq_inl'] using h

/-- `p(s) ↦ p(s + 1 - t)` with values in `Ω(Δ¹)[t]`. -/
noncomputable def shiftSubF : ℚ[X] →ₐ[ℚ] Polynomial Forms :=
  (mapAlgHom (inlAlgHom ℚ ℚ[X] ℚ[X])).comp shiftSub

theorem shiftSubF_apply (p : ℚ[X]) :
    shiftSubF p = (shiftSub p).map (inlAlgHom ℚ ℚ[X] ℚ[X]) := by
  rw [shiftSubF, AlgHom.comp_apply, coe_mapAlgHom]

theorem coeff_shiftSubF (p : ℚ[X]) (k : ℕ) :
    (shiftSubF p).coeff k = inl ((shiftSub p).coeff k) := by
  rw [shiftSubF_apply, coeff_map]
  rfl

theorem C_ds_mul_self : (C ds : Polynomial Forms) * C ds = 0 := by
  rw [← C_mul, ds_mul_ds, C_0]

/-- The `Λ⁰(t, dt)` component of the homotopy: `p + q ds ↦ p(s + 1 - t) + q(s + 1 - t) ds`. -/
noncomputable def shiftP : Forms →ₐ[ℚ] Polynomial Forms :=
  formsLift shiftSubF (C ds) C_ds_mul_self

/-- The `dt` component of the homotopy: `p + q ds ↦ -q(s + 1 - t)`. -/
noncomputable def shiftQ : Forms →ₗ[ℚ] Polynomial Forms where
  toFun x := -shiftSubF x.snd
  map_add' x y := by rw [snd_add, map_add, neg_add]
  map_smul' c x := by rw [snd_smul, map_smul, smul_neg, RingHom.id_apply]

theorem shiftP_apply (x : Forms) : shiftP x = shiftSubF x.fst + shiftSubF x.snd * C ds := rfl

theorem shiftQ_apply (x : Forms) : shiftQ x = -shiftSubF x.snd := rfl

theorem coeff_shiftP (x : Forms) (k : ℕ) :
    (shiftP x).coeff k = inl ((shiftSub x.fst).coeff k) + inr ((shiftSub x.snd).coeff k) := by
  rw [shiftP_apply, coeff_add, coeff_mul_C, coeff_shiftSubF, coeff_shiftSubF, ds, inl_mul_inr,
    smul_eq_mul, mul_one]

theorem coeff_shiftQ (x : Forms) (k : ℕ) :
    (shiftQ x).coeff k = -inl ((shiftSub x.snd).coeff k) := by
  rw [shiftQ_apply, coeff_neg, coeff_shiftSubF]

theorem derivative_shiftSubF (p : ℚ[X]) :
    derivative (shiftSubF p) = -shiftSubF (derivative p) := by
  rw [shiftSubF_apply, shiftSubF_apply, derivative_map, derivative_shiftSub, Polynomial.map_neg]

theorem coeff_derivative_shiftP (x : Forms) (k : ℕ) :
    (derivative (shiftP x)).coeff k =
      -(inl ((shiftSub (derivative x.fst)).coeff k) +
        inr ((shiftSub (derivative x.snd)).coeff k)) := by
  rw [shiftP_apply, derivative_add, derivative_mul, derivative_C, mul_zero, add_zero,
    derivative_shiftSubF, derivative_shiftSubF]
  simp only [coeff_add, coeff_neg, neg_mul, coeff_mul_C, coeff_shiftSubF, ds, inl_mul_inr,
    smul_eq_mul, mul_one, neg_add]

theorem eval_shiftSubF (p c : ℚ[X]) :
    (shiftSubF p).eval (inl c) = inl (p.comp (X + 1 - c)) := by
  rw [shiftSubF_apply, eval_map, show (inl c : Forms) =
    ((inlAlgHom ℚ ℚ[X] ℚ[X] : ℚ[X] →ₐ[ℚ] Forms) : ℚ[X] →+* Forms) c from rfl, eval₂_at_apply,
    eval_shiftSub]
  rfl

/-- The homotopy `p(s) ↦ p(s + 1 - t)`, `ds ↦ ds - dt` from the translation `s ↦ s + 1` to the
identity of `Ω(Δ¹)` (`P s = s + (1 - t)`, `P ds = ds`, `Q s = 0`, `Q ds = -1`). -/
noncomputable def shiftHomotopy :
    CommDGAlgebra.Homotopy intervalF.toCommDGAlgebra intervalF.toCommDGAlgebra
      (shiftEquiv : Forms →ₐ[ℚ] Forms) (AlgHom.id ℚ Forms) where
  P := shiftP
  Q := shiftQ
  P_mem {i a} k ha := by
    rw [coeff_shiftP]
    rcases i with _ | _ | i
    · rw [mem_intervalF_deg_zero] at ha
      rw [mem_intervalF_deg_zero]
      simp [ha]
    · rw [mem_intervalF_deg_one] at ha
      rw [mem_intervalF_deg_one]
      simp [ha]
    · rw [intervalF_deg_add_two, Submodule.mem_bot] at ha
      subst ha
      simp
  Q_mem {i a} k ha := by
    rw [coeff_shiftQ]
    rcases i with _ | i
    · rw [mem_intervalF_deg_zero]
      simp
    · rw [intervalF_deg_add_two, Submodule.mem_bot] at ha
      subst ha
      simp
  Q_deg_zero {a} ha := by
    rw [mem_intervalF_deg_zero] at ha
    rw [shiftQ_apply, ha, map_zero, neg_zero]
  Q_mul {j} a b hb := by
    rcases j with _ | _ | j
    · rw [mem_intervalF_deg_zero] at hb
      have hab : (a * b).snd = a.snd * b.fst := by simp [snd_mul, hb, mul_comm]
      rw [shiftQ_apply, shiftQ_apply, shiftQ_apply, shiftP_apply, shiftP_apply, hab, hb]
      simp only [map_mul, map_zero, pow_zero, one_smul]
      ring
    · rw [mem_intervalF_deg_one] at hb
      have hab : (a * b).snd = a.fst * b.snd := by simp [snd_mul, hb]
      rw [shiftQ_apply, shiftQ_apply, shiftQ_apply, shiftP_apply, shiftP_apply, hab, hb]
      simp only [map_mul, map_zero, zero_add, pow_one, neg_smul, one_smul]
      ring
    · rw [intervalF_deg_add_two, Submodule.mem_bot] at hb
      subst hb
      simp
  P_d a k := by
    rw [intervalF_d_apply, intervalF_d_apply, coeff_shiftP, coeff_shiftP]
    simp [derivative_coeff_shiftSub]
  Q_d {i a} k ha := by
    rw [coeff_derivative_shiftP, coeff_shiftQ, coeff_shiftQ, intervalF_d_apply, intervalF_d_apply]
    rcases i with _ | _ | i
    · rw [mem_intervalF_deg_zero] at ha
      ext <;> simp [ha]
    · rw [mem_intervalF_deg_one] at ha
      ext <;> simp [ha, derivative_coeff_shiftSub]
    · rw [intervalF_deg_add_two, Submodule.mem_bot] at ha
      subst ha
      simp
  eval_zero a := by
    rw [shiftP_apply, eval_add, eval_mul, eval_C, ← inl_zero, eval_shiftSubF, eval_shiftSubF]
    show _ = inl (a.fst.comp (X + 1)) + inr (a.snd.comp (X + 1))
    rw [sub_zero, ds, inl_mul_inr, smul_eq_mul, mul_one]
  eval_one a := by
    rw [shiftP_apply, eval_add, eval_mul, eval_C, ← inl_one, eval_shiftSubF, eval_shiftSubF,
      add_sub_cancel_right, comp_X, comp_X, ds, inl_mul_inr, smul_eq_mul, mul_one,
      inl_fst_add_inr_snd_eq]
    rfl

/-- Admission test for `H`: the translation `s ↦ s + 1` of `Ω(Δ¹)` (two-step filtration) is a
non-identity element of `G` lying in `H`, so its class in `Aut^h` is `1`. -/
theorem shiftG_ne_one_mem_homotopicToId :
    shiftG ≠ 1 ∧ shiftG ∈ intervalF.homotopicToId ∧
      (QuotientGroup.mk shiftG : intervalF.AutH) = 1 := by
  have hmem : shiftG ∈ intervalF.homotopicToId := Subgroup.subset_normalClosure ⟨shiftHomotopy⟩
  exact ⟨shiftG_ne_one, hmem, (QuotientGroup.eq_one_iff _).2 hmem⟩

end IntervalShift

end WeightGradingModels

namespace FilteredCommDGAlgebra

variable {K M : Type*} [Field K] [Ring M] [Algebra K M] {A : FilteredCommDGAlgebra K M}
  (L : Type*) [Field L] [Algebra K L]

theorem eq_one_of_eq_smul {V : Type*} [AddCommGroup V] [Module L V] {a : L} {v : V}
    (hv : v = a • v) (hne : v ≠ 0) : a = 1 := by
  by_contra ha1
  have h' : a - 1 ≠ 0 := sub_ne_zero.2 ha1
  apply hne
  calc v = (a - 1)⁻¹ • ((a - 1) • v) := by rw [smul_smul, inv_mul_cancel₀ h', one_smul]
    _ = 0 := by rw [sub_smul, one_smul, ← hv, sub_self, smul_zero]

/-- Degenerate case: the eigenvalue group of the identity automorphism is trivial. -/
theorem eigenvalueGroup_one : eigenvalueGroup L (1 : A.filtAut) = ⊥ := by
  have h1 : baseChangeAut L (1 : A.filtAut) = LinearMap.id := by
    rw [baseChangeAut]
    convert LinearMap.baseChange_id (R := K) (A := L) (M := M)
    exact LinearMap.ext fun _ => rfl
  rw [eq_bot_iff, eigenvalueGroup, Subgroup.closure_le]
  intro a ha
  obtain ⟨v, hv, hne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector ha
  rw [Module.End.mem_eigenspace_iff, h1, LinearMap.id_apply] at hv
  rw [SetLike.mem_coe, Subgroup.mem_bot]
  exact Units.ext (eq_one_of_eq_smul L hv hne)

/-- Degenerate case: for `σ = 1` every weight-`n` piece with `n ≠ 0` vanishes. -/
theorem weightGrading_one_eq_bot (ν : eigenvalueGroup L (1 : A.filtAut) →* Multiplicative ℤ)
    {n : ℤ} (hn : n ≠ 0) : weightGrading L (1 : A.filtAut) ν n = ⊥ := by
  rw [weightGrading]
  refine iSup₂_eq_bot.2 fun a ha => ?_
  exfalso
  apply hn
  have ha1 : a = 1 := by
    exact Subtype.ext (Subgroup.mem_bot.1 ((eigenvalueGroup_one (A := A) L).le a.2))
  rw [ha1, map_one] at ha
  exact ofAdd_eq_one.1 ha.symm

end FilteredCommDGAlgebra
