/-
Subfactors of finite index: the larger factor as a finitely generated projective module.
-/
import Canon.Subfactor.HyperfiniteSubfactor
import Canon.Lemmas.Subfactor.TraceBasic
import Canon.Lemmas.VonNeumann.TraceUnique
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Finite index and finitely generated projective modules

A subfactor `N ⊆ M` has finite index when `M` is a finitely generated projective left module over
`N`, and the index is then the trace of an idempotent matrix over `N` that presents the module.
`Subfactor.IsFiniteIndexHyperfiniteSubfactor` asks that `VonNeumannAlgebra.jonesIndex`, an infimum
over dual bases, is finite; the two conditions and the two values agree.

## Main results

* `FiniteIndexModule.jonesIndex_ne_top_iff`: the index is finite exactly for these modules.
* `FiniteIndexModule.isFiniteIndexHyperfiniteSubfactor_iff`: the condition on the module.
* `FiniteIndexModule.exists_matrix`, `FiniteIndexModule.jonesIndex_eq_trace`: the module is given by
  an idempotent matrix, whose trace is the index.
-/

open Matrix VonNeumannAlgebra

namespace Checks.FiniteIndexModule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The ring of a von Neumann algebra. -/
abbrev ringOf (N : VonNeumannAlgebra H) : Subalgebra ℂ (H →L[ℂ] H) :=
  N.toStarSubalgebra.toSubalgebra

/-- The algebra `M` as a left module over `N`, by multiplication. -/
def leftModule (h : N ≤ M) : Submodule (ringOf N) (H →L[ℂ] H) where
  carrier := M
  add_mem' hx hy := (ringOf M).add_mem hx hy
  zero_mem' := (ringOf M).zero_mem
  smul_mem' a _ hx := (ringOf M).mul_mem (h a.2) hx

/-- The multiplication of the module, to be found at once. -/
local instance (h : N ≤ M) : SMul (ringOf N) (leftModule h) :=
  (leftModule h).module.toSMul

/-- The elements of the module. -/
theorem mem_leftModule {h : N ≤ M} {x : H →L[ℂ] H} : x ∈ leftModule h ↔ x ∈ M :=
  Iff.rfl

/-- A dual basis presents the module as a direct summand of a free module of finite rank. -/
theorem finite_projective_of_isDualBasis (h : N ≤ M) {n : ℕ} {b : Fin n → H →L[ℂ] H}
    {f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H} (hbf : IsDualBasis N M b f) :
    Module.Finite (ringOf N) (leftModule h) ∧ Module.Projective (ringOf N) (leftModule h) := by
  let i : leftModule h →ₗ[ringOf N] (Fin n → ringOf N) :=
    { toFun x k := ⟨f k x, hbf.2.1 k x (mem_leftModule.1 x.2)⟩
      map_add' x y := funext fun k ↦
        Subtype.ext (hbf.2.2.1 k x (mem_leftModule.1 x.2) y (mem_leftModule.1 y.2))
      map_smul' a x := funext fun k ↦
        Subtype.ext (hbf.2.2.2.1 k a a.2 x (mem_leftModule.1 x.2)) }
  let s : (Fin n → ringOf N) →ₗ[ringOf N] leftModule h :=
    Fintype.linearCombination (ringOf N) fun k ↦ (⟨b k, mem_leftModule.2 (hbf.1 k)⟩ : leftModule h)
  have hsi (x : leftModule h) : s (i x) = x := by
    refine Subtype.ext ?_
    simp only [s, i, Fintype.linearCombination_apply, Submodule.coe_sum]
    exact hbf.2.2.2.2 x (mem_leftModule.1 x.2)
  exact ⟨Module.Finite.of_surjective s fun x ↦ ⟨i x, hsi x⟩,
    Module.Projective.of_split i s (LinearMap.ext hsi)⟩

open Classical in
/-- A direct summand of a free module of finite rank has a dual basis. -/
theorem exists_isDualBasis_of_split (h : N ≤ M) {n : ℕ}
    (i : leftModule h →ₗ[ringOf N] (Fin n → ringOf N))
    (s : (Fin n → ringOf N) →ₗ[ringOf N] leftModule h) (hsi : ∀ x, s (i x) = x) :
    ∃ (b : Fin n → H →L[ℂ] H) (f : Fin n → (H →L[ℂ] H) → H →L[ℂ] H), IsDualBasis N M b f ∧
      ∀ k, f k (b k) = i (s (Pi.single k 1)) k := by
  let f (k : Fin n) (x : H →L[ℂ] H) : H →L[ℂ] H := if hx : x ∈ leftModule h then i ⟨x, hx⟩ k else 0
  have hf (k : Fin n) (x : leftModule h) : f k x = i x k := dif_pos x.2
  refine ⟨fun k ↦ s (Pi.single k 1), f, ⟨fun k ↦ mem_leftModule.1 (s (Pi.single k 1)).2,
    fun k x hx ↦ ?_, fun k x hx y hy ↦ ?_, fun k a ha x hx ↦ ?_, fun x hx ↦ ?_⟩, fun k ↦ hf k _⟩
  · rw [hf k ⟨x, mem_leftModule.2 hx⟩]
    exact (i _ k).2
  · lift x to leftModule h using hx
    lift y to leftModule h using hy
    rw [hf, hf, ← Submodule.coe_add, hf, map_add]
    rfl
  · lift x to leftModule h using hx
    lift a to ringOf N using ha
    rw [show f k (a * x) = i (a • x) k from hf k (a • x), hf, map_smul]
    rfl
  · lift x to leftModule h using hx
    conv_rhs => rw [← hsi x, pi_eq_sum_univ' (i x), map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hf, map_smul]
    rfl

/-- **The index is finite** exactly when `M` is a finitely generated projective left module over
`N`. -/
theorem jonesIndex_ne_top_iff (h : N ≤ M) {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    jonesIndex N M ≠ ⊤ ↔
      Module.Finite (ringOf N) (leftModule h) ∧ Module.Projective (ringOf N) (leftModule h) := by
  simp only [jonesIndex, ne_eq, iInf_eq_top, not_forall]
  refine ⟨fun ⟨_, _, _, _, hbf, _⟩ ↦ finite_projective_of_isDualBasis h hbf, fun ⟨_, _⟩ ↦ ?_⟩
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' (ringOf N) (leftModule h)
  obtain ⟨i, hi⟩ := Module.projective_lifting_property s LinearMap.id hs
  obtain ⟨b, f, hbf, -⟩ := exists_isDualBasis_of_split h i s fun x ↦ LinearMap.congr_fun hi x
  exact ⟨n, b, f, τ, hbf, hτ, ENNReal.ofReal_ne_top⟩

/-- **The condition on the module**: a subfactor of finite index of a hyperfinite factor of type II₁
is one for which the larger factor is a finitely generated projective left module over the
smaller. -/
theorem isFiniteIndexHyperfiniteSubfactor_iff :
    Subfactor.IsFiniteIndexHyperfiniteSubfactor N M ↔
      ∃ h : N ≤ M, N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧
        Module.Finite (ringOf N) (leftModule h) ∧ Module.Projective (ringOf N) (leftModule h) := by
  refine ⟨fun ⟨h, hN, hM, hyp, hi⟩ ↦ ⟨h, hN, hM, hyp, ?_⟩, fun ⟨h, hN, hM, hyp, hi⟩ ↦
    ⟨h, hN, hM, hyp, ?_⟩⟩
  · exact (jonesIndex_ne_top_iff h hN.2.2.choose_spec).1 hi
  · exact (jonesIndex_ne_top_iff h hN.2.2.choose_spec).2 hi

/-- A finitely generated projective module is given by an idempotent matrix. -/
theorem exists_matrix (h : N ≤ M) [Module.Finite (ringOf N) (leftModule h)]
    [Module.Projective (ringOf N) (leftModule h)] :
    ∃ (n : ℕ) (e : Matrix (Fin n) (Fin n) (ringOf N)), e * e = e ∧
      Nonempty (leftModule h ≃ₗ[ringOf N] LinearMap.range (toLinearMapRight' e)) := by
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin' (ringOf N) (leftModule h)
  obtain ⟨i, hi⟩ := Module.projective_lifting_property s LinearMap.id hs
  have he : toLinearMapRight' (LinearMap.toMatrixRight' (i ∘ₗ s)) = i ∘ₗ s :=
    toLinearMapRight'.apply_symm_apply _
  refine ⟨n, LinearMap.toMatrixRight' (i ∘ₗ s), toLinearMapRight'.injective ?_, ⟨?_⟩⟩
  · rw [toLinearMapRight'_mul, he, LinearMap.comp_assoc, ← LinearMap.comp_assoc s i s, hi,
      LinearMap.id_comp]
  · have hinj : Function.Injective i :=
      Function.LeftInverse.injective (g := s) fun x ↦ LinearMap.congr_fun hi x
    refine (LinearEquiv.ofInjective i hinj).trans (LinearEquiv.ofEq _ _ ?_)
    rw [he, LinearMap.range_comp_of_range_eq_top i (LinearMap.range_eq_top.2 hs)]

/-- **The index is the trace of an idempotent matrix** over the smaller factor: if `M` is, as a left
module, the space of the rows `x` with `x e = x`, the index is the trace of `e`. -/
theorem jonesIndex_eq_trace (hN : N.IsFactorB) (h : N ≤ M) {n : ℕ}
    {e : Matrix (Fin n) (Fin n) (ringOf N)} (he : e * e = e)
    (φ : leftModule h ≃ₗ[ringOf N] LinearMap.range (toLinearMapRight' e))
    {τ : (H →L[ℂ] H) → ℂ} (hτ : N.IsTrace τ) :
    jonesIndex N M = ENNReal.ofReal (τ e.trace).re := by
  let i : leftModule h →ₗ[ringOf N] (Fin n → ringOf N) := (Submodule.subtype _).comp φ.toLinearMap
  let s : (Fin n → ringOf N) →ₗ[ringOf N] leftModule h :=
    φ.symm.toLinearMap.comp (toLinearMapRight' e).rangeRestrict
  have hsi (x : leftModule h) : s (i x) = x := by
    obtain ⟨y, hy⟩ := (φ x).2
    refine φ.symm_apply_eq.2 (Subtype.ext ?_)
    change toLinearMapRight' e (φ x).1 = (φ x).1
    rw [← hy, toLinearMapRight'_apply, toLinearMapRight'_apply, vecMul_vecMul, he]
  obtain ⟨b, f, hbf, hk⟩ := exists_isDualBasis_of_split h i s hsi
  have hsum : ∑ k, τ (f k (b k)) = τ e.trace := by
    have h1 (k : Fin n) : f k (b k) = e k k := by
      rw [hk k]
      change ((φ (φ.symm ((toLinearMapRight' e).rangeRestrict _))).1 k : H →L[ℂ] H) = _
      rw [φ.apply_symm_apply]
      change ((Pi.single k 1 : Fin n → ringOf N) ᵥ* e) k = (e k k : H →L[ℂ] H)
      rw [single_one_vecMul, row_apply]
    rw [Matrix.trace, AddSubmonoidClass.coe_finsetSum, hτ.map_sum _ _ fun k _ ↦ (e.diag k).2]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg τ (h1 k)
  refine le_antisymm ?_ ?_
  · refine iInf_le_of_le n (iInf_le_of_le b (iInf_le_of_le f (iInf_le_of_le τ
      (iInf_le_of_le hbf (iInf_le_of_le hτ ?_)))))
    rw [hsum]
  · refine le_iInf fun m ↦ le_iInf fun c ↦ le_iInf fun g ↦ le_iInf fun τ' ↦
      le_iInf fun hcg ↦ le_iInf fun hτ' ↦ ?_
    have h1 : ∑ j, τ' (g j (c j)) = ∑ j, τ (g j (c j)) :=
      Finset.sum_congr rfl fun j _ ↦ IsTrace.eq_of_isFactor hN hτ hτ' (hcg.2.1 j _ (hcg.1 j))
    rw [h1, IsDualBasis.sum_trace_eq h hcg hbf hτ, hsum]

end Checks.FiniteIndexModule
