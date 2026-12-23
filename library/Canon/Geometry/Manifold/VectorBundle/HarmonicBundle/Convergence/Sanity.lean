import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle.Convergence
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

open Matrix Filter Topology

namespace HarmonicBundle.ConvergenceSanity

open FormComplex

/-- The space of translation-invariant forms, `ℂ⁴`. -/
abbrev V := Fin 4 → ℂ

/-- The bidegrees of the basis `1, dz, dz̄, dz ∧ dz̄`. -/
def idx : Fin 4 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

lemma idx_injective : Function.Injective idx := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [idx]

/-- The forms of type `i`. -/
def typeT (i : ℕ × ℕ) : Submodule ℂ V :=
  ⨅ (k : Fin 4) (_ : idx k ≠ i), LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k)

lemma mem_typeT {i : ℕ × ℕ} {x : V} : x ∈ typeT i ↔ ∀ k, idx k ≠ i → x k = 0 := by
  simp [typeT]

lemma typeT_isInternal : DirectSum.IsInternal typeT := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, ?_⟩
  · have hle : (⨆ (j : ℕ × ℕ) (_ : j ≠ i), typeT j) ≤
        ⨅ (k : Fin 4) (_ : idx k = i),
          LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) :=
      iSup₂_le fun j hj x hx => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
        intro k hk
        exact mem_typeT.1 hx k (hk ▸ hj.symm)
    refine Disjoint.mono_right hle ?_
    rw [Submodule.disjoint_def]
    intro x hx hx'
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply] at hx'
    funext k
    by_cases hk : idx k = i
    · exact hx' k hk
    · exact mem_typeT.1 hx k hk
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (idx k) ?_
    refine mem_typeT.2 fun l hl => ?_
    have : l ≠ k := fun h => hl (h ▸ rfl)
    simp [this]

/-- A matrix as an operator on `ℂ⁴`. -/
noncomputable abbrev op : Matrix (Fin 4) (Fin 4) ℂ ≃ₐ[ℂ] Module.End ℂ V := Matrix.toLinAlgEquiv'

/-- `dz ∧`. -/
def tDz : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]

/-- `dz̄ ∧`. -/
def tDzb : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, -1, 0, 0]

/-- `Λ`, with `Λ (dz ∧ dz̄) = -i`. -/
def lam : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, -Complex.I; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

lemma tDz_mul_tDz : tDz * tDz = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tDz, Matrix.mul_apply, Fin.sum_univ_four]

lemma tDzb_mul_tDzb : tDzb * tDzb = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tDzb, Matrix.mul_apply, Fin.sum_univ_four]

lemma tDz_mul_tDzb : tDz * tDzb + tDzb * tDz = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [tDz, tDzb]

lemma tDz_conjTranspose : tDzᴴ = -Complex.I • (lam * tDzb - tDzb * lam) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tDz, tDzb, lam]

lemma tDzb_conjTranspose : tDzbᴴ = Complex.I • (lam * tDz - tDz * lam) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tDz, tDzb, lam]

lemma mulVec_mem_typeT {M : Matrix (Fin 4) (Fin 4) ℂ} {s : ℕ × ℕ}
    (hM : ∀ k l, M k l ≠ 0 → idx k = idx l + s) {i : ℕ × ℕ} {x : V} (hx : x ∈ typeT i) :
    op M x ∈ typeT (i + s) := by
  rw [mem_typeT] at hx ⊢
  intro k hk
  rw [Matrix.toLinAlgEquiv'_apply]
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases hkl : M k l = 0
  · simp [hkl]
  · have hl : idx l ≠ i := fun h => hk (by rw [hM k l hkl, h])
    simp [hx l hl]

lemma smul_tDz_support (a : ℂ) : ∀ k l, (a • tDz) k l ≠ 0 → idx k = idx l + (1, 0) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [tDz, idx]

lemma smul_tDzb_support (a : ℂ) : ∀ k l, (a • tDzb) k l ≠ 0 → idx k = idx l + (0, 1) := by
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [tDzb, idx]

/-- The standard `L²` product `⟪x, y⟫ = Σ x_k ȳ_k`. -/
noncomputable def innerT : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => x ⬝ᵥ star y)
    (fun x y z => add_dotProduct x y _) (fun c x y => by simp [smul_dotProduct])
    (fun x y z => by simp [star_add, dotProduct_add])
    (fun c x y => by simp [star_smul, dotProduct_smul])

lemma innerT_apply (x y : V) : innerT x y = x ⬝ᵥ star y := rfl

lemma innerT_adjoint (M : Matrix (Fin 4) (Fin 4) ℂ) :
    LinearMap.IsAdjointPair innerT innerT (op M) (op Mᴴ) := fun x y => by
  simp only [innerT_apply, Matrix.toLinAlgEquiv'_apply]
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_comm, dotProduct_mulVec,
    dotProduct_comm]

/-- The form complex of the harmonic Higgs line bundle `(𝒪, a dz)` on a flat torus, on
translation-invariant forms. -/
noncomputable def torus (a : ℂ) : FormComplex V where
  type := typeT
  isInternal := typeT_isInternal
  del := 0
  delBar := 0
  theta := op (a • tDz)
  thetaBar := op (star a • tDzb)
  del_mem := by intros; simp
  delBar_mem := by intros; simp
  theta_mem := fun hx => by simpa using mulVec_mem_typeT (smul_tDz_support a) hx
  thetaBar_mem := fun hx => by simpa using mulVec_mem_typeT (smul_tDzb_support (star a)) hx
  del_sq := by simp
  delBar_sq := by simp
  theta_sq := by rw [← map_mul, smul_mul_smul_comm, tDz_mul_tDz, smul_zero, map_zero]
  thetaBar_sq := by rw [← map_mul, smul_mul_smul_comm, tDzb_mul_tDzb, smul_zero, map_zero]
  del_theta := by simp
  delBar_thetaBar := by simp
  del_thetaBar := by simp
  delBar_theta := by simp
  curvature := by
    rw [← map_mul, ← map_mul, ← map_add, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a,
      ← smul_add, tDz_mul_tDzb]
    simp
  inner := innerT
  inner_conj x y := by
    rw [innerT_apply, innerT_apply, starRingEnd_apply, ← star_dotProduct_star, star_star]
  inner_self_pos x hx := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
    simp only [innerT_apply, dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨k, Finset.mem_univ _, ?_⟩
    · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    · rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_pos.2 hk
  type_orthogonal i j hij x hx y hy := by
    rw [innerT_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : idx k = i
    · simp [mem_typeT.1 hy k (hk ▸ hij)]
    · simp [mem_typeT.1 hx k hk]
  delStar := 0
  delBarStar := 0
  thetaStar := op (a • tDz)ᴴ
  thetaBarStar := op (star a • tDzb)ᴴ
  del_adjoint x y := by simp
  delBar_adjoint x y := by simp
  theta_adjoint := innerT_adjoint _
  thetaBar_adjoint := innerT_adjoint _
  lambda := op lam
  delStar_eq := by simp
  delBarStar_eq := by simp
  thetaStar_eq := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, conjTranspose_smul, tDz_conjTranspose]
    congr 1
    simp only [mul_smul_comm, smul_mul_assoc]
    module
  thetaBarStar_eq := by
    rw [← map_mul, ← map_mul, ← map_sub, ← map_smul, conjTranspose_smul, star_star,
      tDzb_conjTranspose]
    congr 1
    simp only [mul_smul_comm, smul_mul_assoc]
    module

lemma torus_d (a : ℂ) : (torus a).d = a • op tDz + star a • op tDzb := by
  simp only [FormComplex.d, FormComplex.dPrime, FormComplex.dDoublePrime, torus, map_smul]
  abel

lemma torus_dDoublePrime (a : ℂ) : (torus a).dDoublePrime = a • op tDz := by
  simp [FormComplex.dDoublePrime, torus]

/-- The scalar forms `1, dz, dz̄, dz ∧ dz̄` of the torus, acting on forms by wedge product:
the algebra of operators generated by `dz ∧` and `dz̄ ∧`. -/
noncomputable abbrev Rt : Subalgebra ℂ (Module.End ℂ V) := Algebra.adjoin ℂ {op tDz, op tDzb}

/-- The scalar form `dz`. -/
noncomputable def dzR : Rt := ⟨op tDz, Algebra.subset_adjoin (by simp)⟩

variable {R : Type*} [Ring R] [Algebra ℂ R] [Module R V] [IsScalarTower ℂ R V]

/-- The identity of `ℂ⁴` between `(𝒪, a dz)` and `(𝒪, b dz)`. -/
def torusEquiv (a b : ℂ) : MetricEquiv R (torus a) (torus b) where
  equiv := LinearEquiv.refl R V
  map_type _ := Submodule.map_id _
  inner_map _ _ := rfl
  map_lambda _ := rfl

/-- `1`, `dz`. -/
def e0 : V := Pi.single 0 1

/-- `dz`. -/
def e1 : V := Pi.single 1 1

lemma op_tDz_e0 : op tDz e0 = e1 := by
  funext k
  fin_cases k <;> simp [tDz, e0, e1, Matrix.toLinAlgEquiv'_apply, mulVec, dotProduct,
    Fin.sum_univ_four]

lemma innerT_self_of_mem {k : Fin 4} {x : V} (hx : x ∈ typeT (idx k)) :
    innerT x x = Complex.normSq (x k) := by
  rw [innerT_apply, dotProduct, Finset.sum_eq_single k]
  · rw [Pi.star_apply, Complex.star_def, Complex.mul_conj]
  · intro l _ hl
    simp [mem_typeT.1 hx l (fun h => hl (idx_injective h))]
  · simp

/-- A form of pure type `idx k` and `L²` norm `1` is a unit multiple of the basis form. -/
lemma eq_smul_single_of_mem {k : Fin 4} {x : V} (hx : x ∈ typeT (idx k)) (h1 : innerT x x = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ x = c • Pi.single k 1 := by
  refine ⟨x k, ?_, ?_⟩
  · rw [innerT_self_of_mem hx, Complex.normSq_eq_norm_sq] at h1
    have h1' : ‖x k‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg (x k)]
  · funext l
    by_cases hl : l = k
    · subst hl; simp
    · simp [hl, mem_typeT.1 hx l (fun h => hl (idx_injective h))]

lemma innerT_single (k : Fin 4) : innerT (Pi.single k 1) (Pi.single k 1) = 1 := by
  rw [innerT_self_of_mem (k := k) (mem_typeT.2 fun l hl => by
    simp [show l ≠ k from fun h => hl (h ▸ rfl)])]
  simp

/-- Agreement: the identity of the forms is a metric-preserving isomorphism `(𝒪, a dz) ≅ (𝒪, b dz)`
for all `a, b`: the Higgs field is not part of the metric data. -/
theorem metricEquiv_torus_nonempty (a b : ℂ) : Nonempty (MetricEquiv R (torus a) (torus b)) :=
  ⟨torusEquiv a b⟩

/-- The constant unitary gauge transformation `φ = i` of the trivial line bundle, acting on forms
by `1 ⊗ φ`, as a metric-preserving isomorphism (linear over the scalar forms `Rt`) between the
distinct harmonic Higgs line bundles `(𝒪, dz)` and `(𝒪, 2 dz)` on a flat torus. -/
noncomputable def metricEquivTorusOneTwo : MetricEquiv Rt (torus 1) (torus 2) where
  equiv :=
    { toFun := fun x => Complex.I • x
      invFun := fun x => (-Complex.I) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun r x => (smul_comm r Complex.I x).symm
      left_inv := fun x => by
        change (-Complex.I) • Complex.I • x = x
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      right_inv := fun x => by
        change Complex.I • (-Complex.I) • x = x
        rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] }
  map_type i := by
    ext x
    change x ∈ (typeT i).map (LinearMap.lsmul ℂ V Complex.I) ↔ x ∈ typeT i
    simp only [Submodule.mem_map, LinearMap.lsmul_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact Submodule.smul_mem _ _ hy
    · intro hx
      refine ⟨(-Complex.I) • x, Submodule.smul_mem _ _ hx, ?_⟩
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  inner_map x y := by
    change innerT (Complex.I • x) (Complex.I • y) = innerT x y
    rw [LinearMap.map_smul innerT, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_smul,
      Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  map_lambda x := by
    change Complex.I • op lam x = op lam (Complex.I • x)
    rw [map_smul]

/-- Non-instance: multiplication by `2` is not a metric-preserving isomorphism. -/
theorem not_metricEquiv_two_smul :
    ¬ ∃ φ : MetricEquiv R (torus 1) (torus 1), ∀ x, φ.equiv x = (2 : ℂ) • x := by
  rintro ⟨φ, hφ⟩
  have h := φ.inner_map e0 e0
  rw [hφ] at h
  change innerT ((2 : ℂ) • e0) ((2 : ℂ) • e0) = innerT e0 e0 at h
  have h0 : innerT e0 e0 = 1 := innerT_single 0
  rw [LinearMap.map_smul innerT, LinearMap.smul_apply, LinearMap.map_smulₛₗ, h0] at h
  norm_num at h
  rw [Complex.conj_ofNat] at h
  norm_num at h

/-- Characterisation: a metric-preserving isomorphism `(𝒪, a dz) ≅ (𝒪, b dz)` sends `dz` to a unit
multiple of `dz`. -/
theorem metricEquiv_torus_e1 {a b : ℂ} (φ : MetricEquiv R (torus a) (torus b)) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ φ.equiv e1 = d • e1 := by
  have hmem : φ.equiv e1 ∈ typeT (idx 1) := by
    rw [← show (torus b).type (idx 1) = typeT (idx 1) from rfl, ← φ.map_type]
    exact Submodule.mem_map_of_mem (mem_typeT.2 fun l hl => by
      simp [e1, show l ≠ 1 from fun h => hl (h ▸ rfl)])
  refine eq_smul_single_of_mem hmem ?_
  rw [show innerT = (torus b).inner from rfl, φ.inner_map]
  exact innerT_single 1

lemma metricEquiv_torus_symm_e0 {a b : ℂ} (φ : MetricEquiv R (torus a) (torus b)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ.equiv.symm e0 = c • e0 := by
  have hmem : φ.equiv.symm e0 ∈ typeT (idx 0) := by
    have he0 : e0 ∈ (torus b).type (idx 0) := mem_typeT.2 fun l hl => by
      simp [e0, show l ≠ 0 from fun h => hl (h ▸ rfl)]
    rw [← φ.map_type] at he0
    obtain ⟨y, hy, hye⟩ := he0
    have hs : φ.equiv.symm e0 = y := by rw [← hye]; simp
    rw [hs]
    exact hy
  refine eq_smul_single_of_mem hmem ?_
  rw [show innerT = (torus a).inner from rfl, ← φ.inner_map, LinearEquiv.apply_symm_apply]
  exact innerT_single 0

/-- `(φ(D''_a) - D''_b)(1) = (a c d - b) dz` with `‖c‖ = ‖d‖ = 1`. -/
lemma conj_dDoublePrime_e0 {a b : ℂ} (φ : MetricEquiv R (torus a) (torus b)) :
    ∃ z : ℂ, ‖z‖ = 1 ∧
      ((φ.equiv.restrictScalars ℂ).conj (torus a).dDoublePrime - (torus b).dDoublePrime) e0 =
        (a * z - b) • e1 := by
  obtain ⟨c, hc, hce⟩ := metricEquiv_torus_symm_e0 φ
  obtain ⟨d, hd, hde⟩ := metricEquiv_torus_e1 φ
  have hs : ∀ (k : ℂ) (x : V), φ.equiv (k • x) = k • φ.equiv x :=
    fun k x => map_smul (φ.equiv.restrictScalars ℂ) k x
  refine ⟨c * d, by rw [norm_mul, hc, hd, one_mul], ?_⟩
  rw [LinearMap.sub_apply, LinearEquiv.conj_apply_apply]
  change φ.equiv ((torus a).dDoublePrime (φ.equiv.symm e0)) - _ = _
  rw [hce, torus_dDoublePrime,
    torus_dDoublePrime]
  simp only [LinearMap.smul_apply, map_smul, op_tDz_e0, hs, hde, smul_smul, sub_smul]
  ring_nf

/-- Characterisation: if `a_n → a` then `(𝒪, a_n dz) → (𝒪, a dz)` for every seminorm. -/
theorem torus_convergesTo {a : ℕ → ℂ} {b : ℂ} (h : Tendsto a atTop (𝓝 b))
    (ν : Seminorm ℂ (Module.End ℂ V)) :
    ConvergesTo R (A := fun _ => V) (fun n => torus (a n)) (torus b) ν := by
  have hc : ∀ T : Module.End ℂ V, ((LinearEquiv.refl R V).restrictScalars ℂ).conj T = T :=
    fun T => LinearMap.ext fun _ => rfl
  have h' : Tendsto (fun n => ‖a n - b‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h
  refine ⟨fun n => torusEquiv (a n) b, ?_, ?_⟩
  · refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_)
      (by simpa using (h'.mul_const (ν (op tDz))).add (h'.mul_const (ν (op tDzb))))
    change ν (((LinearEquiv.refl R V).restrictScalars ℂ).conj _ - _) ≤ _
    rw [hc, torus_d, torus_d,
      show a n • op tDz + star (a n) • op tDzb - (b • op tDz + star b • op tDzb) =
        (a n - b) • op tDz + (star (a n) - star b) • op tDzb by module]
    refine (map_add_le_add ν _ _).trans (le_of_eq ?_)
    rw [map_smul_eq_mul, map_smul_eq_mul, ← star_sub, norm_star]
  · refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_)
      (by simpa using h'.mul_const (ν (op tDz)))
    change ν (((LinearEquiv.refl R V).restrictScalars ℂ).conj _ - _) ≤ _
    rw [hc, torus_dDoublePrime, torus_dDoublePrime,
      show a n • op tDz - b • op tDz = (a n - b) • op tDz by module, map_smul_eq_mul]

/-- The coefficient of `dz` in `T(1)`, as a seminorm. -/
noncomputable def nuDz : Seminorm ℂ (Module.End ℂ V) :=
  (normSeminorm ℂ ℂ).comp
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1).comp (LinearMap.applyₗ e0))

/-- The sum of the coefficients of `dz` and `dz̄` in `T(1)`, as a seminorm. -/
noncomputable def nuSum : Seminorm ℂ (Module.End ℂ V) :=
  (normSeminorm ℂ ℂ).comp
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 1 +
      LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) 2).comp (LinearMap.applyₗ e0))

/-- Non-instance: the constant sequence `(𝒪, 2 dz)` does not converge to `(𝒪, dz)`. -/
theorem not_convergesTo_two_one :
    ¬ ConvergesTo R (A := fun _ => V) (fun _ => torus 2) (torus 1) nuDz := by
  rintro ⟨φ, -, h⟩
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨z, hz, hze⟩ := conj_dDoublePrime_e0 (φ n)
  have hv : nuDz (((φ n).equiv.restrictScalars ℂ).conj (torus 2).dDoublePrime -
      (torus 1).dDoublePrime) =
      ‖2 * z - 1‖ := by
    simp [nuDz, hze, e1]
  rw [hv] at hn
  have := norm_sub_norm_le (2 * z) 1
  rw [norm_mul, hz, norm_one] at this
  norm_num at this
  linarith

/-- Non-instance: the constant sequence `(𝒪, i dz)` does not converge to `(𝒪, 0)` for the
seminorm `T ↦ |T(1)_{dz} + T(1)_{dz̄}|` (which is small on `D_i - D_0 = i dz ∧ - i dz̄ ∧`, but not
on `D''_i - D''_0 = i dz ∧`). -/
theorem not_convergesTo_I_zero :
    ¬ ConvergesTo R (A := fun _ => V) (fun _ => torus Complex.I) (torus 0) nuSum := by
  rintro ⟨φ, -, h⟩
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds one_pos)).exists
  obtain ⟨z, hz, hze⟩ := conj_dDoublePrime_e0 (φ n)
  have hv : nuSum (((φ n).equiv.restrictScalars ℂ).conj (torus Complex.I).dDoublePrime -
      (torus 0).dDoublePrime) =
      ‖Complex.I * z‖ := by
    simp [nuSum, hze, e1]
  rw [hv, norm_mul, Complex.norm_I, hz] at hn
  norm_num at hn

/-- An isomorphism linear over the scalar forms `Rt` commutes with `dz ∧`. -/
lemma conj_op_tDz {a b : ℂ} (φ : MetricEquiv Rt (torus a) (torus b)) :
    (φ.equiv.restrictScalars ℂ).conj (op tDz) = op tDz := by
  refine LinearMap.ext fun x => ?_
  rw [LinearEquiv.conj_apply_apply]
  change φ.equiv (dzR • φ.equiv.symm x) = op tDz x
  rw [map_smul, LinearEquiv.apply_symm_apply]
  rfl

/-- Non-instance: over the scalar forms `Rt`, the constant sequence `(𝒪, dz)` does not converge
to `(𝒪, -dz)` (for the seminorm `T ↦ |T(1)_{dz}|`). The pullback of forms along `x ↦ -x`,
`diag(1, -1, -1, 1)` on `1, dz, dz̄, dz ∧ dz̄`, is metric-preserving, type-preserving, commutes
with `Λ` and conjugates `D''` of `(𝒪, dz)` onto that of `(𝒪, -dz)`, but it is not induced by a
bundle map: it does not commute with `dz ∧`. -/
theorem not_convergesTo_one_neg_one :
    ¬ ConvergesTo Rt (A := fun _ => V) (fun _ => torus 1) (torus (-1)) nuDz := by
  rintro ⟨φ, -, h⟩
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds two_pos)).exists
  have hv : nuDz (((φ n).equiv.restrictScalars ℂ).conj (torus 1).dDoublePrime -
      (torus (-1)).dDoublePrime) = 2 := by
    rw [torus_dDoublePrime, torus_dDoublePrime, one_smul, conj_op_tDz,
      show op tDz - (-1 : ℂ) • op tDz = (2 : ℂ) • op tDz by module, map_smul_eq_mul]
    have h1 : nuDz (op tDz) = 1 := by
      change ‖op tDz e0 1‖ = 1
      rw [op_tDz_e0]
      simp [e1]
    rw [h1]
    norm_num
  rw [hv] at hn
  exact lt_irrefl _ hn

end HarmonicBundle.ConvergenceSanity
