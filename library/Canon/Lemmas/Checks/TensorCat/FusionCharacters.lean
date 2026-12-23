/-
The number of fusion characters of a braided fusion category.
-/
import Canon.Lemmas.Checks.TensorCat.FusionMatrix
import Canon.Lemmas.ModularData.RankThreeBound
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.TensorCat.Verlinde
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# The number of fusion characters

A braided fusion category has as many complex fusion characters as simple objects (Kitaev,
appendix E.4): the fusion matrices commute and are normal, so they have a basis of common
eigenvectors, and each character belongs to exactly one of its lines.

## Main results

* `Checks.FusionCharacters.natCard_isFusionCharacter`: the number of complex fusion characters.
* `Checks.FusionCharacters.isGreatest_eigenvalue_fusionMatrix`: the largest real eigenvalue of the
  fusion matrix of a simple object is its Frobenius–Perron dimension.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat FusionClosure
open scoped ComplexOrder Matrix

namespace Checks.FusionCharacters

variable {I : Type*} [Fintype I]

/-- A vector that is killed by a power of a normal matrix is killed by the matrix. -/
theorem mulVec_eq_zero_of_pow [DecidableEq I] {T : Matrix I I ℂ} (hT : Tᴴ * T = T * Tᴴ) (n : ℕ)
    (v : I → ℂ) (h : (T ^ n) *ᵥ v = 0) : T *ᵥ v = 0 := by
  have key : ∀ w : I → ℂ, T *ᵥ (T *ᵥ w) = 0 → T *ᵥ w = 0 := fun w hw => by
    refine (Matrix.conjTranspose_mul_self_mulVec_eq_zero T w).1
      ((Matrix.conjTranspose_mul_self_mulVec_eq_zero (Tᴴ * T) w).1 ?_)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      show Tᴴ * T * (Tᴴ * T) = Tᴴ * Tᴴ * (T * T) by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, ← hT]
        simp only [Matrix.mul_assoc],
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec w T T, hw, Matrix.mulVec_zero]
  induction n with
  | zero => rw [show v = 0 by simpa using h, Matrix.mulVec_zero]
  | succ n ih =>
    cases n with
    | zero => simpa using h
    | succ n =>
      refine ih ?_
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      refine key _ ?_
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, ← pow_succ', ← pow_succ']

/-- The complex matrix of left multiplication by the label `a`, as a linear map. -/
noncomputable def mulMap [DecidableEq I] (N : I → I → I → ℕ) (a : I) : Module.End ℂ (I → ℂ) :=
  Matrix.toLin' (Matrix.of fun c b => (N a b c : ℂ))

variable [DecidableEq I] {N : I → I → I → ℕ} {one : I} {dual : I → I}

/-- The matrices of left multiplication multiply as the labels do. -/
theorem mulMap_mul (h : IsFusionSystem N one dual) (a b : I) :
    mulMap N a * mulMap N b = ∑ c, (N a b c : ℂ) • mulMap N c := by
  simp only [mulMap, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← map_smul, ← map_sum]
  congr 1
  ext d e
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have := congrArg (Nat.cast : ℕ → ℂ) (h.assoc a b e d)
  push_cast at this
  rw [this]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- A vector that is killed by a power of `N_a - μ` is an eigenvector of the matrix `N_a` of left
multiplication, for commutative fusion rules. -/
theorem mulMap_apply_of_mem (h : IsFusionSystem N one dual) (hN : ∀ a b c, N a b c = N b a c)
    {a : I} {μ : ℂ} {v : I → ℂ} (hv : v ∈ (mulMap N a).maxGenEigenspace μ) :
    mulMap N a v = μ • v := by
  obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hv
  set M : I → Matrix I I ℂ := fun a => Matrix.of fun c b => (N a b c : ℂ) with hM
  have hstar : (M a)ᴴ = M (dual a) := by
    ext c b
    simp [hM, h.frobenius]
  have hcomm : M (dual a) * M a = M a * M (dual a) := Matrix.toLin'.injective (by
    have h1 := mulMap_mul h (dual a) a
    have h2 := mulMap_mul h a (dual a)
    simp only [hN a (dual a)] at h2
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact h1.trans h2.symm)
  have hT : (M a - μ • 1)ᴴ * (M a - μ • 1) = (M a - μ • 1) * (M a - μ • 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, hstar, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.sub_mul, Matrix.mul_sub, hcomm, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_comm μ]
    abel
  have hlin : Matrix.toLin' (M a - μ • 1) = mulMap N a - μ • 1 := by
    rw [map_sub, map_smul, Matrix.toLin'_one]
    rfl
  have h0 := mulVec_eq_zero_of_pow hT n v (by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_pow, hlin]
    exact hn)
  rw [← Matrix.toLin'_apply, hlin] at h0
  exact sub_eq_zero.1 h0

/-- **Commutative fusion rules have as many complex characters as labels.** -/
theorem natCard_character (h : IsFusionSystem N one dual) (hN : ∀ a b c, N a b c = N b a c) :
    Nat.card {χ : I → ℂ // χ one = 1 ∧ ∀ a b, χ a * χ b = ∑ c, (N a b c : ℂ) * χ c} =
      Fintype.card I := by
  set X := {χ : I → ℂ // χ one = 1 ∧ ∀ a b, χ a * χ b = ∑ c, (N a b c : ℂ) * χ c} with hX
  have hle : ∀ (n : ℕ) (f : Fin n → X), Function.Injective f → n ≤ Fintype.card I :=
    fun n f hf => by
      simpa using ModularData.card_le_card_of_mul_eq_sum (fun i => (f i).1)
        (Subtype.val_injective.comp hf) (fun i => (f i).2.2) fun i => (f i).2.1
  have hfin : Finite X := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have := hle (Fintype.card I + 1) (fun i => Infinite.natEmbedding X i)
      ((Infinite.natEmbedding X).injective.comp Fin.val_injective)
    omega
  have := Fintype.ofFinite X
  refine le_antisymm ?_ ?_
  · exact hle _ (Finite.equivFin X).symm (Finite.equivFin X).symm.injective
  -- the lines of common eigenvectors
  set W : (I → ℂ) → Submodule ℂ (I → ℂ) := fun χ => ⨅ a, (mulMap N a).maxGenEigenspace (χ a) with hW
  have htop : ⨆ χ, W χ = ⊤ :=
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (mulMap N) (fun a b _ => by
        change mulMap N a * mulMap N b = mulMap N b * mulMap N a
        rw [mulMap_mul h, mulMap_mul h]
        simp only [hN a b]) fun a => Module.End.iSup_maxGenEigenspace_eq_top _
  have heig : ∀ {χ : I → ℂ} {v : I → ℂ}, v ∈ W χ → ∀ a, mulMap N a v = χ a • v :=
    fun hv a => mulMap_apply_of_mem h hN ((Submodule.mem_iInf _).1 hv a)
  have hone : mulMap N one = 1 := by
    rw [mulMap, show (Matrix.of fun c b => (N one b c : ℂ)) = 1 by
      ext c b
      simp [h.one_left, Matrix.one_apply, eq_comm], Matrix.toLin'_one]
    rfl
  have hval : ∀ {χ : I → ℂ} {v : I → ℂ}, v ∈ W χ → ∀ a, v (dual a) = χ a * v one := by
    intro χ v hv a
    have e := congrFun (heig hv a) one
    rw [mulMap, Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at e
    simpa [h.dual_one] using e
  have hchar : ∀ {χ : I → ℂ} {v : I → ℂ}, v ∈ W χ → v ≠ 0 →
      χ one = 1 ∧ ∀ a b, χ a * χ b = ∑ c, (N a b c : ℂ) * χ c := by
    intro χ v hv hv0
    refine ⟨?_, fun a b => ?_⟩
    · have e := heig hv one
      rw [hone, Module.End.one_apply] at e
      exact smul_left_injective ℂ hv0 (by simpa using e.symm)
    · refine smul_left_injective ℂ hv0 ?_
      have e := congrArg (fun T => T v) (mulMap_mul h a b)
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply, heig hv,
        map_smul] at e
      simp only [Finset.sum_smul, mul_smul]
      rw [smul_comm]
      exact e
  have hline : ∀ χ : X, ∃ e : I → ℂ, W χ.1 ≤ Submodule.span ℂ {e} := fun χ => by
    by_cases h0 : W χ.1 = ⊥
    · exact ⟨0, h0.le.trans bot_le⟩
    · obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      have he1 : e one ≠ 0 := fun h1 => he0 (funext fun a => by
        rw [← h.dual_dual a, hval he, h1, mul_zero, Pi.zero_apply])
      refine ⟨e, fun v hv => Submodule.mem_span_singleton.2 ⟨v one / e one, funext fun a => ?_⟩⟩
      rw [Pi.smul_apply, smul_eq_mul, ← h.dual_dual a, hval he, hval hv]
      field_simp
  choose e he using hline
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun χ v hv => ?_
    by_cases hv0 : v = 0
    · exact hv0 ▸ Submodule.zero_mem _
    · exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self _))
        (he ⟨χ, hchar hv hv0⟩ hv)
  have := finrank_range_le_card (R := ℂ) e
  rw [Set.finrank, hspan, finrank_top, Module.finrank_fintype_fun_eq_card] at this
  rwa [Nat.card_eq_fintype_card]

section Category

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)]

/-- **A braided fusion category has as many complex fusion characters as simple objects.** -/
theorem natCard_isFusionCharacter [BraidedCategory C] :
    Nat.card {χ : SimpleClass C → ℂ // IsFusionCharacter k χ} = Fintype.card (SimpleClass C) := by
  classical
  exact natCard_character (SimpleClass.isFusionSystem_of_split k
      fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f)
    fun a b c => fusionCoeff_comm k a.out b.out c.out

variable {C}

/-- **The largest real eigenvalue of the fusion matrix of a simple object** is its
Frobenius–Perron dimension. -/
theorem isGreatest_eigenvalue_fusionMatrix [DecidableEq (SimpleClass C)] (y : SimpleClass C) :
    IsGreatest {r : ℝ | Module.End.HasEigenvalue (Matrix.toLin' (fusionMatrix k ℝ y)) r}
      (FPdim y.out) :=
  FusionMatrix.isGreatest_eigenvalue_fusionMatrix k y.out

end Category

end Checks.FusionCharacters
