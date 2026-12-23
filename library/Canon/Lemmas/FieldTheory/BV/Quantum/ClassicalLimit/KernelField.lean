/-
The insertions that a two point kernel makes of an observable.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.ClassicalLimit.Derivative
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross

/-!
# The field of a kernel and an observable

A two point kernel at a point and an index of its first place is a field; the derivative of an
observable `B` in its direction is a functional, and as the point and the index vary these form an
insertion of the degree of the kernel plus that of `B`.

## Main definitions and results

* `BVTheory.kernelRow`, `BVTheory.kernelField`.
* `BVTheory.isInsertion_kernelField`: the insertion.
-/

open scoped Manifold ContDiff Topology
open Set Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l : ℕ} {K : Kernel E 2}

/-- The field that a two point kernel is at a point and an index of its first place. -/
def kernelRow (K : Kernel E 2) (z : M) (c' : Fin E.size) : M → Fin E.size → ℝ :=
  fun x c => K ![z, x] ![c', c]

/-- The operators that a kernel makes of an observable `B` of degree `b`: at a point and an index
the derivative of `B` in the direction of the row there, with the sign of passing `B`. -/
def kernelField (K : Kernel E 2) (b : ℤ) (B : Jet E) (k : ℕ) : MultiOp E k :=
  fun v z c' => (-1 : ℝ) ^ (b * E.degree c') * B (1 + k) (insertField (kernelRow K z c') v)

/-- The values of the operators are derivatives. -/
theorem evalFunctional_kernelField (K : Kernel E 2) (b : ℤ) (B : Jet E) (k : ℕ) (z : M)
    (c' : Fin E.size) :
    evalFunctional (kernelField K b B k) z c' =
      (-1 : ℝ) ^ (b * E.degree c') • fieldDerivative (kernelRow K z c') B k := by
  funext v
  by_cases hv : IsSmoothKernel v
  · simp [evalFunctional, fieldDerivative, kernelField, onSmooth_apply _ hv]
  · simp [evalFunctional, fieldDerivative, onSmooth_of_not _ hv]

/-- The rows of a smooth kernel form a smooth family. -/
theorem contMDiff_kernelRow_family (hK : IsSmoothKernel K) (c' : Fin E.size) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun q : M × M => kernelRow K q.1 c' q.2 :=
  contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hK ![c', c]).comp
    (contMDiff_pow_iff.2 (Fin.forall_fin_two.2 ⟨contMDiff_fst, contMDiff_snd⟩))

/-- The rows of a smooth kernel are smooth. -/
theorem contMDiff_kernelRow (hK : IsSmoothKernel K) (z : M) (c' : Fin E.size) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (kernelRow K z c') :=
  (contMDiff_kernelRow_family hK c').comp (contMDiff_const.prodMk contMDiff_id)

/-- The rows of a kernel of degree `e` have one degree. -/
theorem kernelRow_eq_zero {e : ℤ} (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0) (z : M)
    (c' : Fin E.size) (x : M) (c : Fin E.size) (hc : E.degree c ≠ e - E.degree c') :
    kernelRow K z c' x c = 0 :=
  hKe _ _ fun h => hc (by
    simp [FieldBundle.wordDegree] at h
    omega)

/-- A kernel fixed by the projector is fixed by it in the first place. -/
theorem sum_proj_kernel (hKp : E.projectKernel K = K) (x : Fin 2 → M) (a c : Fin E.size) :
    ∑ b, E.proj (x 0) a b * K x ![b, c] = K x ![a, c] := by
  have hK : ∀ α, K x α = ∑ β : Fin 2 → Fin E.size,
      (E.proj (x 0) (α 0) (β 0) * E.proj (x 1) (α 1) (β 1)) * K x β := fun α => by
    conv_lhs => rw [← hKp]
    simp [FieldBundle.projectKernel, Fin.prod_univ_two]
  rw [hK ![a, c], Finset.sum_congr rfl fun b _ => congrArg (E.proj (x 0) a b * ·) (hK ![b, c])]
  simp only [Finset.mul_sum, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  have h := congrFun (congrFun (E.proj_mul_proj (x 0)) a) (β 0)
  rw [Matrix.mul_apply] at h
  rw [← h, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- The rows of a kernel of fields are fields. -/
theorem projectField_kernelRow (hKp : E.projectKernel K = K)
    (hKs : ∀ π : Equiv.Perm (Fin 2), reindex π K = K) (z : M) (c' : Fin E.size) :
    E.projectField (kernelRow K z c') = kernelRow K z c' := by
  funext x c
  have hswap : ∀ (p q : M) (a b : Fin E.size),
      K ![p, q] ![a, b] = koszulSign (Equiv.swap (0 : Fin 2) 1) ![a, b] * K ![q, p] ![b, a] := by
    intro p q a b
    conv_lhs => rw [← hKs (Equiv.swap 0 1)]
    have eM : (![p, q] : Fin 2 → M) ∘ (Equiv.swap (0 : Fin 2) 1) = ![q, p] :=
      funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
    have eE : (![a, b] : Fin 2 → Fin E.size) ∘ (Equiv.swap (0 : Fin 2) 1) = ![b, a] :=
      funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)
    simp only [reindex, eM, eE]
  simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, kernelRow]
  rw [hswap z x c' c, ← sum_proj_kernel hKp ![x, z] c c', Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hswap z x c' b]
  simp only [Matrix.cons_val_zero]
  by_cases hb : E.degree c = E.degree b
  · have : koszulSign (Equiv.swap (0 : Fin 2) 1) ![c', c] =
        koszulSign (Equiv.swap (0 : Fin 2) 1) ![c', b] := by
      simp [koszulSign, Fin.prod_univ_two, hb]
    rw [this]
    ring
  · simp [E.proj_eq_zero _ _ _ hb]

/-- A field in the first place and a permutation of the others. -/
theorem insertField_reindex (u : M → Fin E.size → ℝ) (π : Equiv.Perm (Fin k)) (w : Kernel E k) :
    insertField u (reindex π w) = reindex (blockPerm 1 π) (insertField u w) := by
  funext y α
  have hy := Fin.append_castAdd_natAdd (f := y)
  have hα := Fin.append_castAdd_natAdd (f := α)
  simp only [reindex, insertField]
  conv_rhs => rw [← hy, ← hα, koszulSign_blockPerm, append_comp_blockPerm, append_comp_blockPerm]
  simp only [koszulSign_one, one_mul, Fin.append_left, Fin.append_right, Function.comp_def,
    Equiv.Perm.coe_one, id_eq]
  ring

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {U : Set M} {b e : ℤ} {B : Jet E}

omit [IsManifold (𝓡 n) ∞ M] in
/-- The values of the field are supported in the set of the observable. -/
theorem exists_compact_kernelField (hB : IsClassicalObservable U b B) (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ z c, distSupport (evalFunctional (kernelField K b B k) z c) ⊆
      univ.pi fun _ => insert z C := by
  obtain ⟨C, hCU, hC, hBC⟩ := hB.hasCompactSupportIn (1 + k)
  refine ⟨C, hCU, hC, fun z c x hx => pi_mono (fun _ _ => subset_insert z C) ?_⟩
  by_contra hxC
  refine notMem_distSupport (isCompact_univ_pi fun _ : Fin k => hC).isClosed.isOpen_compl hxC
    (fun w hw hws => ?_) hx
  rw [evalFunctional_kernelField, Pi.smul_apply, fieldDerivative, onSmooth_apply _ hw.1]
  have h : B (1 + k) (insertField (kernelRow K z c) w) = 0 := by
    by_cases ha : IsAdmissible (B (1 + k)) (insertField (kernelRow K z c) w)
    · exact (hB.isDistribution _).apply_of_disjoint _ ha (disjoint_left.2 fun y hy hyB =>
        hws (tsupport_insertField_subset _ _ hy).2 fun i _ => hBC hyB (Fin.natAdd 1 i) trivial)
    · exact (hB.isDistribution _).apply_of_not_isAdmissible _ ha
  simp [h]

variable (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ e → K x α = 0)
  (hKp : E.projectKernel K = K) (hKs : ∀ π : Equiv.Perm (Fin 2), reindex π K = K)
  (hB : IsClassicalObservable U b B)
include hK hKe hKp hKs hB

/-- **The field of a kernel and an observable is an insertion.** -/
theorem isInsertion_kernelField (k : ℕ) : IsInsertion (e + b) (kernelField K b B k) := by
  have hd := hB.isDistribution (1 + k)
  have hc := (hB.hasCompactSupportIn (1 + k)).isCompact_distSupport
  have hmem : ∀ z c, evalFunctional (kernelField K b B k) z c ∈
      observableTerms E k U (e + b - E.degree c) := fun z c => by
    rw [evalFunctional_kernelField, show e + b - E.degree c = b + (e - E.degree c) by ring]
    exact Submodule.smul_mem _ _ ((hB.fieldDerivative (contMDiff_kernelRow hK z c)
      (kernelRow_eq_zero hKe z c) (projectField_kernelRow hKp hKs z c)).coeff k)
  exact
    { isDistribution := fun z c => (hmem z c).1
      isCompact_distSupport := fun z c => (hmem z c).2.1.isCompact_distSupport
      isOfDegree := fun z c => (hmem z c).2.2.2
      projectField_apply := fun s hs => funext fun z => funext fun a => by
        have hins := fun a => isSmoothKernel_insertField (contMDiff_kernelRow hK z a) hs
        simp only [FieldBundle.projectField, Matrix.mulVec, dotProduct, kernelField]
        rw [Finset.sum_congr rfl fun c _ => show E.proj z a c * ((-1 : ℝ) ^ (b * E.degree c) *
            B (1 + k) (insertField (kernelRow K z c) s)) = (-1 : ℝ) ^ (b * E.degree a) *
              B (1 + k) (E.proj z a c • insertField (kernelRow K z c) s) by
          rw [hd.map_smul _ _ ((isAdmissible_iff hc).2 (hins c))]
          by_cases hca : E.degree a = E.degree c
          · rw [hca]; ring
          · simp [E.proj_eq_zero _ _ _ hca],
          ← Finset.mul_sum, ← hd.map_sum hc _ fun c _ => (hins c).const_smul _]
        refine congrArg (_ * ·) (congrArg (B (1 + k)) (funext fun y => funext fun γ => ?_))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, insertField, kernelRow,
          ← mul_assoc, ← Finset.sum_mul]
        exact congrArg (· * _) (sum_proj_kernel hKp ![z, y (Fin.castAdd k 0)] a _)
      apply_reindex := fun π s hs => funext fun z => funext fun c => by
        simp only [kernelField, insertField_reindex]
        rw [(hB.isSymmetric (1 + k)).apply_reindex hd hc _
          (isSmoothKernel_insertField (contMDiff_kernelRow hK z c) hs)]
      contMDiff_apply := fun m j i Φ hΦ => contMDiff_pi_space.2 fun c => by
        refine contMDiff_const.mul (hd.contMDiff_apply_family hc
          (fun t y => insertField (kernelRow K (y i) c) (Φ t y)) (contMDiff_pi_space.2 fun γ => ?_))
        exact ((contMDiff_pi_space.1 (contMDiff_kernelRow_family hK c) _).comp
          (((contMDiff_pow_apply i).comp (contMDiff_snd.comp contMDiff_fst)).prodMk
            ((contMDiff_pow_apply _).comp contMDiff_snd))).mul
          ((contMDiff_pi_space.1 hΦ _).comp
            (contMDiff_fst.prodMk ((contMDiff_pow_comp _).comp contMDiff_snd))) }

end BVTheory
