/-
Operators in the first places: composition, and values of operators at a point.
-/
import Canon.Lemmas.FieldTheory.BV.CEDifferential
import Canon.Lemmas.FieldTheory.BV.Tensor

/-!
# Calculus of operators in the first places

Two operators in nested first places compose to one, and the value of a polydifferential operator at
a point and an index is a functional with support in that point.

## Main results

* `BVTheory.applyFirst_applyFirst`, `BVTheory.applyFirst_comp_reindex`
* `BVTheory.IsPolyDifferentialOperator.evalFunctional_spec`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {B : MultiOp E k}

/-- Minus one to a power, squared. -/
theorem neg_one_zpow_mul_self (a : ℤ) : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

/-- Operators in nested first places compose. -/
theorem applyFirst_applyFirst {a b : ℕ} (B' : MultiOp E (1 + a)) (B : MultiOp E k)
    (u : Kernel E (k + a + b)) :
    applyFirst B' (castKernel (Nat.add_assoc 1 a b).symm
        (applyFirst B (castKernel (Nat.add_assoc k a b) u))) =
      applyFirst (fun s => B' (applyFirst B s)) u := by
  funext y γ
  rw [applyFirst_eq, applyFirst_eq]
  refine congrFun (congrFun (congrArg B' (funext fun x => funext fun α => ?_)) _) _
  have e0 : Fin.cast (Nat.add_assoc 1 a b).symm (Fin.castAdd (a + b) 0) =
      Fin.castAdd b (Fin.castAdd a 0) := rfl
  have e1 : ∀ i : Fin (a + b), Fin.cast (Nat.add_assoc 1 a b).symm (Fin.natAdd 1 i) =
      Fin.addCases (fun j => Fin.castAdd b (Fin.natAdd 1 j)) (fun j => Fin.natAdd (1 + a) j) i :=
    fun i => Fin.addCases (fun j => by rw [Fin.addCases_left]; rfl)
      (fun j => by
        rw [Fin.addCases_right]
        exact Fin.ext (by simp [Nat.add_assoc])) i
  have hx : Fin.append x (y ∘ Fin.natAdd 1) ∘ Fin.cast (Nat.add_assoc 1 a b).symm ∘ Fin.natAdd 1 =
      Fin.append (x ∘ Fin.natAdd 1) (y ∘ Fin.natAdd 1) :=
    funext fun i => Fin.addCases
      (fun j => by rw [Function.comp_apply, Function.comp_apply, e1]; simp)
      (fun j => by rw [Function.comp_apply, Function.comp_apply, e1]; simp) i
  have hα : Fin.append α (γ ∘ Fin.natAdd 1) ∘ Fin.cast (Nat.add_assoc 1 a b).symm ∘ Fin.natAdd 1 =
      Fin.append (α ∘ Fin.natAdd 1) (γ ∘ Fin.natAdd 1) :=
    funext fun i => Fin.addCases
      (fun j => by rw [Function.comp_apply, Function.comp_apply, e1]; simp)
      (fun j => by rw [Function.comp_apply, Function.comp_apply, e1]; simp) i
  show B (firstSlice (_ ∘ Fin.natAdd 1) (_ ∘ Fin.natAdd 1) (castKernel _ u)) _ _ = _
  simp only [Function.comp_assoc, hx, hα, Function.comp_apply, e0, Fin.append_left]
  rw [applyFirst_eq]
  refine congrFun (congrFun (congrArg B (funext fun x' => funext fun α' => ?_)) _) _
  simp only [firstSlice, castKernel, Fin.append_assoc]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator after a permutation of its arguments, in the first places. -/
theorem applyFirst_comp_reindex (σ : Equiv.Perm (Fin k)) (B : MultiOp E k)
    (s : Kernel E (k + l)) :
    applyFirst (fun v => B (reindex σ v)) s = applyFirst B (reindex (blockPerm σ 1) s) := by
  funext y γ
  rw [applyFirst_eq, applyFirst_eq]
  refine congrFun (congrFun (congrArg B (funext fun x => funext fun α => ?_)) _) _
  simp only [firstSlice, reindex, append_comp_blockPerm, koszulSign_blockPerm, koszulSign_one,
    mul_one, Equiv.Perm.coe_one, Function.comp_id]

/-- The value of an operator at a point and an index, as a function on arrays. -/
def evalFunctional (B : MultiOp E k) (z : M) (c : Fin E.size) : Functional E k :=
  onSmooth fun v => B v z c

namespace IsPolyDifferentialOperator

variable (hB : IsPolyDifferentialOperator B)
include hB

/-- **The value at a point and an index is a functional** with support in that point, and for an
operator of degree `e` its degree is `e` less the degree of the index. -/
theorem evalFunctional_spec {e : ℤ} (hproj : ∀ s, IsSmoothKernel s → B (E.projectKernel s) = B s)
    (hdeg : ∀ s : Kernel E k, IsSmoothKernel s → ∀ x a,
      (∀ y α, E.wordDegree α + e = E.degree a → s y α = 0) → B s x a = 0)
    (z : M) (c : Fin E.size) :
    IsDistribution (evalFunctional B z c) ∧
      IsCompact (distSupport (evalFunctional B z c)) ∧
        IsOfDegree (evalFunctional B z c) (e - E.degree c) := by
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB z
  replace hBD := hBD.self_of_nhds
  have := boundaryless_powModel n k
  obtain ⟨h1, h2⟩ := isDistribution_of_localised (H := evalFunctional B z c)
    (isCompact_singleton (x := fun _ : Fin k => z))
    (fun s t hs ht => by
      simp [evalFunctional, onSmooth_apply _ (hs.add ht), onSmooth_apply _ hs, onSmooth_apply _ ht,
        hB.map_add hs ht])
    (fun a s hs => by
      simp [evalFunctional, onSmooth_apply _ (hs.const_smul a), onSmooth_apply _ hs,
        hB.map_smul a hs])
    (fun s hs => onSmooth_of_not _ hs)
    (fun φ hφ h1 s hs => by
      simp only [evalFunctional, onSmooth_apply _ (hs.mul_fun hφ), onSmooth_apply _ hs,
        hBD _ (hs.mul_fun hφ), hBD _ hs]
      exact congrFun (hD.apply_congr_nhds (hs.mul_fun hφ) hs
        ((h1 _ rfl).mono fun y hy => by simp [hy])) c)
    (fun s hs => by
      simp [evalFunctional, onSmooth_apply _ hs.projectKernel, onSmooth_apply _ hs, hproj s hs])
    fun m σ hσ => by
      have hσ' : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp
        (contMDiff_const.prodMk contMDiff_id)
      have h := (contMDiff_pi_space.1 (hD.contMDiff_apply_family hσ) c).comp
        ((contMDiff_id (I := 𝓡 m)).prodMk (contMDiff_const (c := fun _ : Fin k => z)))
      simp only [evalFunctional, onSmooth_apply _ (hσ' _), hBD _ (hσ' _)]
      exact contMDiff_iff_contDiff.1 h
  refine ⟨h1, isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) h2,
    fun s hs h0 => ?_⟩
  rw [evalFunctional, onSmooth_apply _ hs.1]
  exact hdeg s hs.1 z c fun y α hα => h0 y α (by omega)

end IsPolyDifferentialOperator

end BVTheory
