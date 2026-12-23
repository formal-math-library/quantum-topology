/-
Functionals for which it does not matter in which argument an element of odd degree is put.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Flow.OrderZero
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Translation.Constant
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Invariance
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-!
# Balanced functionals and the absence of loops

Let `θ` be a constant matrix of degree one.  A functional is balanced if it does not matter in which
of its arguments `θ` is put.  Flows by kernels for which this does not matter either keep balanced
functionals.  If `θ` has a contracting homotopy, such a kernel in two arguments of a balanced
functional gives zero: there are no loops.

## Main definitions

* `BVTheory.IsBalanced`: balanced functionals.

## Main results

* `BVTheory.IsBalanced.apply_insertKernel`: contractions and Laplacians of balanced functionals
  vanish.
* `BVTheory.IsRGFlow.eq_single_of_isBalanced`: the flow of a balanced interaction of order zero has
  order zero.
-/

open scoped Manifold ContDiff Matrix Topology
open Function Set FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n k l m : ℕ} {E : FieldBundle n (Rn n)} {θ : Matrix (Fin E.size) (Fin E.size) ℝ}

/-- A constant matrix in one place of an array. -/
theorem applyAt_matrixOp (i : Fin k) (s : Kernel E k) (x : Fin k → Rn n) (α : Fin k → Fin E.size) :
    applyAt 1 (matrixOp θ) i s x α =
      (-1) ^ (∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) *
        ∑ c, θ (α i) c * s x (update α i c) := by
  simp [applyAt, matrixOp, Matrix.mulVec, dotProduct]

/-- A constant matrix of degree one raises the degree of a letter by one. -/
theorem IsFieldOperator.degree_of_matrix (hθ : IsFieldOperator 1 (matrixOp θ : FieldOp E))
    {a b : Fin E.size} (h : θ a b ≠ 0) : E.degree b + 1 = E.degree a := by
  by_contra hab
  refine h ?_
  have := hθ.apply_eq_zero (fun _ => Pi.single b 1) contMDiff_const a 0 fun y c hc => by
    have : c ≠ b := fun h => hab (h ▸ hc)
    simp [this]
  simpa [matrixOp] using this

/-- The matrix in a place of the second block acts on slices. -/
theorem tensorSlice_applyAt_natAdd (hθ : IsFieldOperator 1 (matrixOp θ : FieldOp E)) (i : Fin l)
    (s : Kernel E (k + l)) (x : Fin k → Rn n) (α : Fin k → Fin E.size) :
    tensorSlice x α (applyAt 1 (matrixOp θ) (Fin.natAdd k i) s) =
      applyAt 1 (matrixOp θ) i (tensorSlice x α s) := by
  funext y β
  have hu : ∀ c, update (Fin.append α β) (Fin.natAdd k i) c = Fin.append α (update β i c) :=
    fun c => funext fun j => Fin.addCases (fun j => by
      rw [update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_left, Fin.append_left])
      (fun j => by
        rw [Fin.append_right]
        rcases eq_or_ne j i with rfl | hj
        · simp
        · rw [update_of_ne hj, update_of_ne (by simpa using hj), Fin.append_right]) j
  have hsum : ∑ j ∈ Finset.univ.filter (· < Fin.natAdd k i), E.degree (Fin.append α β j) =
      E.wordDegree α + ∑ j ∈ Finset.univ.filter (· < i), E.degree (β j) := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · rw [if_pos (Fin.lt_def.2 (by simp; omega)), Fin.append_left]
    · rw [Fin.append_right]
      exact if_congr (Fin.natAdd_lt_natAdd_iff k) rfl rfl
  rw [tensorSlice, applyAt_matrixOp, applyAt_matrixOp, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, hsum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hu, Fin.append_right, tensorSlice]
  by_cases hc : θ (β i) c = 0
  · simp [hc]
  have hd : E.wordDegree (update β i c) = E.wordDegree β - 1 := by
    rw [wordDegree_update, ← hθ.degree_of_matrix hc]
    ring
  have h1 : ((-1 : ℝ) ^ E.wordDegree α)⁻¹ = (-1) ^ E.wordDegree α := by
    rw [← inv_zpow]
    norm_num
  rw [hd, mul_sub, mul_one, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), div_eq_mul_inv, h1]
  ring

/-- The matrix in a place of the first block acts on slices by changing the letter. -/
theorem tensorSlice_applyAt_castAdd (hθ : IsFieldOperator 1 (matrixOp θ : FieldOp E)) (i : Fin k)
    (s : Kernel E (k + l)) (x : Fin k → Rn n) (α : Fin k → Fin E.size) :
    tensorSlice x α (applyAt 1 (matrixOp θ) (Fin.castAdd l i) s) =
      ∑ c, ((-1) ^ (∑ j ∈ Finset.univ.filter (· < i), E.degree (α j)) * θ (α i) c) •
        parity (tensorSlice x (update α i c) s) := by
  funext y β
  have hu : ∀ c, update (Fin.append α β) (Fin.castAdd l i) c = Fin.append (update α i c) β :=
    fun c => funext fun j => Fin.addCases (fun j => by
        rw [Fin.append_left]
        rcases eq_or_ne j i with rfl | hj
        · simp
        · rw [update_of_ne hj, update_of_ne (by simpa using hj), Fin.append_left])
      (fun j => by
        rw [update_of_ne (by simp [Fin.ext_iff]; omega), Fin.append_right, Fin.append_right]) j
  have hsum : ∑ j ∈ Finset.univ.filter (· < Fin.castAdd l i), E.degree (Fin.append α β j) =
      ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_add]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_eq_zero fun j _ => ?_)).trans (add_zero _)
    · rw [Fin.append_left]
      exact if_congr Iff.rfl rfl rfl
    · exact if_neg fun h => by simp [Fin.lt_def] at h; omega
  rw [tensorSlice, applyAt_matrixOp, Finset.mul_sum, Finset.mul_sum, hsum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hu, Fin.append_left, parity, tensorSlice]
  by_cases hc : θ (α i) c = 0
  · simp [hc]
  have hd : E.wordDegree α = E.wordDegree (update α i c) + 1 := by
    rw [wordDegree_update, ← hθ.degree_of_matrix hc]
    ring
  rw [hd, add_mul, one_mul, zpow_add₀ (by norm_num)]
  ring

/-- The support of an array with a matrix in one place. -/
theorem tsupport_applyAt_matrixOp (i : Fin k) (s : Kernel E k) :
    tsupport (applyAt 1 (matrixOp θ) i s) ⊆ tsupport s :=
  closure_mono fun x hx h => hx (funext fun α => by simp [applyAt_matrixOp, h])

/-- Products with functions pass a matrix. -/
theorem applyAt_matrixOp_mul_fun (i : Fin k) (φ : (Fin k → Rn n) → ℝ) (s : Kernel E k) :
    applyAt 1 (matrixOp θ) i (φ • s) = φ • applyAt 1 (matrixOp θ) i s := by
  funext x α
  simp only [applyAt_matrixOp, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- Two point kernels with matrices as coefficients for which the place of a matrix does not
matter. -/
theorem applyAt_matrixOp_sum {ι : Type*} [Fintype ι] (g : ι → (Fin 2 → Rn n) → ℝ)
    {M : ι → Matrix (Fin E.size) (Fin E.size) ℝ}
    (hM : ∀ i, θ * M i = .diagonal (fun a => (-1) ^ E.degree a) * (M i * θᵀ)) :
    applyAt 1 (matrixOp θ) 0 (fun x α => ∑ i, g i x * M i (α 0) (α 1) : Kernel E 2) =
      applyAt 1 (matrixOp θ) 1 fun x α => ∑ i, g i x * M i (α 0) (α 1) := by
  funext x α
  have h i : ∑ c, θ (α 0) c * M i c (α 1) =
      (-1) ^ E.degree (α 0) * ∑ c, M i (α 0) c * θ (α 1) c := by
    have := congrFun (congrFun (hM i) (α 0)) (α 1)
    rwa [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.mul_apply] at this
  have h0 : ∑ j ∈ Finset.univ.filter (· < (0 : Fin 2)), E.degree (α j) = 0 := by
    simp
  have h1 : ∑ j ∈ Finset.univ.filter (· < (1 : Fin 2)), E.degree (α j) = E.degree (α 0) := by
    simp [Finset.sum_filter]
  rw [applyAt_matrixOp, applyAt_matrixOp, h0, h1, zpow_zero, one_mul]
  simp only [update_self, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (g i x * ·) (h i)
  simp only [Finset.mul_sum] at h
  refine Eq.trans ?_ (h.trans ?_) <;> refine Finset.sum_congr rfl fun c _ => ?_ <;>
    rw [update_of_ne (by decide)] <;> ring

/-- A functional is **balanced** for a matrix `θ` of degree one if the place in which the matrix is
applied does not matter. -/
def IsBalanced (θ : Matrix (Fin E.size) (Fin E.size) ℝ) (F : Functional E k) : Prop :=
  ∀ (i j : Fin k) (s : Kernel E k), IsTestKernel s →
    F (applyAt 1 (matrixOp θ) i s) = F (applyAt 1 (matrixOp θ) j s)

variable (hθ : IsFieldOperator 1 (matrixOp θ : FieldOp E)) {F : Functional E k} {G : Functional E l}
include hθ

/-- An admissible array stays admissible. -/
theorem IsAdmissible.applyAt_matrixOp {s : Kernel E k} (hs : IsAdmissible F s) (i : Fin k) :
    IsAdmissible F (applyAt 1 (matrixOp θ) i s) :=
  ⟨hθ.isSmoothKernel_applyAt 1 i hs.1, hs.2.of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_distSupport F))
    (inter_subset_inter_left _ (tsupport_applyAt_matrixOp i s))⟩

/-- A balanced functional is so on all arrays that it accepts. -/
theorem IsBalanced.apply_eq (h : IsBalanced θ F) (hF : IsDistribution F) {s : Kernel E k}
    (hs : IsAdmissible F s) (i j : Fin k) :
    F (applyAt 1 (matrixOp θ) i s) = F (applyAt 1 (matrixOp θ) j s) := by
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
  have e : ∀ i, F (applyAt 1 (matrixOp θ) i (χ • s)) = F (applyAt 1 (matrixOp θ) i s) := fun i => by
    rw [applyAt_matrixOp_mul_fun]
    exact hF.apply_mul_fun_of_isAdmissible (hs.applyAt_matrixOp hθ i) hχ fun x hx =>
      h1 x ⟨tsupport_applyAt_matrixOp i s hx.1, hx.2⟩
  rw [← e i, ← e j]
  exact h i j _ (hs.1.isTestKernel_mul_fun hχ hχc)

omit hθ in
/-- A functional of degree zero does not see the signs of the degrees. -/
theorem IsOfDegree.apply_parity_of_isAdmissible (hG : IsOfDegree G 0) (hGd : IsDistribution G)
    {s : Kernel E l} (hs : IsAdmissible G s) : G (parity s) = G s := by
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hs.2 isOpen_univ (subset_univ _)
  have hsub : tsupport (parity s) ⊆ tsupport s :=
    closure_mono fun x hx h => hx (funext fun α => by simp [parity, h])
  have hp : IsAdmissible G (parity s) := ⟨hs.1.parity, hs.2.of_isClosed_subset
    ((isClosed_tsupport _).inter (isClosed_distSupport G)) (inter_subset_inter_left _ hsub)⟩
  have ht := hs.1.isTestKernel_mul_fun hχ hχc
  have h0 := hG (parity (χ • s) + (-1 : ℝ) • (χ • s)) (ht.parity.add (ht.const_smul _))
    fun x α hα => by
      rw [add_zero] at hα
      simp [parity, hα]
  rw [hGd.map_add _ _ (ht.parity.isAdmissible G) ((ht.const_smul _).isAdmissible G),
    hGd.map_smul _ _ (ht.isAdmissible G), parity_mul_fun,
    hGd.apply_mul_fun_of_isAdmissible hs hχ h1,
    hGd.apply_mul_fun_of_isAdmissible hp hχ fun x hx => h1 x ⟨hsub hx.1, hx.2⟩] at h0
  linarith

/-- The matrix in the first block of a tensor product passes the second functional. -/
theorem tensor_applyAt_castAdd (hG : IsDistribution G) (hG0 : IsOfDegree G 0)
    {s : Kernel E (k + l)} (hs : IsTensorAdmissible F G s) (i : Fin k) :
    tensor F G (applyAt 1 (matrixOp θ) (Fin.castAdd l i) s) =
      F (applyAt 1 (matrixOp θ) i fun x α => G (tensorSlice x α s)) := by
  have hp : ∀ x α, IsAdmissible G (parity (tensorSlice x α s)) := fun x α =>
    ⟨(hs.isAdmissible_slice x α).1.parity, (hs.isAdmissible_slice x α).2.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport G)) (inter_subset_inter_left _
        (closure_mono fun x hx h => hx (funext fun α => by simp [parity, h])))⟩
  rw [tensor_apply]
  refine congrArg F (funext fun x => funext fun α => ?_)
  rw [tensorSlice_applyAt_castAdd hθ, applyAt_matrixOp,
    (hG.map_sum_of_isAdmissible _ fun c _ => (hp x _).const_smul _).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hG.map_smul _ _ (hp x _), hG0.apply_parity_of_isAdmissible hG (hs.isAdmissible_slice x _),
    mul_assoc]

/-- **Tensor products of balanced functionals** are balanced in either block. -/
theorem IsBalanced.tensor_applyAt_eq (hFb : IsBalanced θ F) (hF : IsDistribution F)
    (hGb : IsBalanced θ G) (hG : IsDistribution G) (hG0 : IsOfDegree G 0) {s : Kernel E (k + l)}
    (hs : IsTensorAdmissible F G s) {i j : Fin (k + l)} (hij : (i : ℕ) < k ↔ (j : ℕ) < k) :
    tensor F G (applyAt 1 (matrixOp θ) i s) = tensor F G (applyAt 1 (matrixOp θ) j s) := by
  revert hij
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
  · rw [tensor_applyAt_castAdd hθ hG hG0 hs, tensor_applyAt_castAdd hθ hG hG0 hs]
    exact hFb.apply_eq hθ hF (hs.isAdmissible_apply hG) i j
  · simp at hij
  · simp at hij
  · rw [tensor_apply, tensor_apply]
    refine congrArg F (funext fun x => funext fun α => ?_)
    rw [tensorSlice_applyAt_natAdd hθ, tensorSlice_applyAt_natAdd hθ]
    exact hGb.apply_eq hθ hG (hs.isAdmissible_slice x α) i j

/-- The matrix in one place of a permuted array. -/
theorem applyAt_matrixOp_reindex (π : Equiv.Perm (Fin k)) (i : Fin k) {s : Kernel E k}
    (hs : IsSmoothKernel s) : applyAt 1 (matrixOp θ) (π i) (reindex π s) =
      reindex π (applyAt 1 (matrixOp θ) i s) := by
  have h := (hθ.isOddFieldMap odd_one).applyAt_parity_reindex π (π i) hs.parity
  rwa [parity_reindex, parity_parity_self, Equiv.symm_apply_apply] at h

/-- Limits of balanced functionals are balanced. -/
theorem isBalanced_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {J : ι → Functional E k}
    (hJ : ∀ᶠ i in l, IsBalanced θ (J i))
    (h : ∀ w, IsTestKernel w → Filter.Tendsto (fun i => J i w) l (𝓝 (F w))) : IsBalanced θ F :=
  fun i j _ hs => tendsto_nhds_unique_of_eventuallyEq (h _ (hθ.isTestKernel_applyAt 1 i hs))
    (h _ (hθ.isTestKernel_applyAt 1 j hs)) (hJ.mono fun _ ha => ha i j _ hs)

/-- For a symmetric functional two places suffice. -/
theorem IsSymmetric.isBalanced (hF : IsSymmetric F) {i j : Fin k} (hij : i ≠ j)
    (h : ∀ s : Kernel E k, IsTestKernel s →
      F (applyAt 1 (matrixOp θ) i s) = F (applyAt 1 (matrixOp θ) j s)) : IsBalanced θ F := by
  intro i' j' s hs
  rcases eq_or_ne i' j' with rfl | hij'
  · rfl
  obtain ⟨π, rfl, rfl⟩ : ∃ π : Equiv.Perm (Fin k), π i' = i ∧ π j' = j :=
    MulAction.is_two_pretransitive_iff.1 (Equiv.Perm.isMultiplyPretransitive _ 2) hij' hij
  have e : ∀ a, F (applyAt 1 (matrixOp θ) a s) =
      F (applyAt 1 (matrixOp θ) (π a) (reindex π s)) := fun a => by
    rw [applyAt_matrixOp_reindex hθ π a hs.1]
    exact (hF π _ (hθ.isTestKernel_applyAt 1 a hs)).symm
  rw [e, e]
  exact h _ (FurtherNotions.ClassicalObservables.isTestKernel_reindex π hs)

/-- The matrix in a place of the array of a cross contraction. -/
theorem applyAt_crossArray {P : Kernel E 2} (hP : IsSmoothKernel P)
    (hP0 : ∀ x α, E.wordDegree α ≠ 0 → P x α = 0) (π : Equiv.Perm (Fin (1 + k + (1 + l))))
    {w : Kernel E (k + l)} (hw : IsSmoothKernel w) :
    (∀ a, crossArray P π (applyAt 1 (matrixOp θ) a w) = applyAt 1 (matrixOp θ)
      (π (Fin.cast (two_add_add_eq k l) (Fin.natAdd 2 a))) (crossArray P π w)) ∧
    ∀ j, crossArray (applyAt 1 (matrixOp θ) j P) π w = applyAt 1 (matrixOp θ)
      (π (Fin.cast (two_add_add_eq k l) (Fin.castAdd (k + l) j))) (crossArray P π w) := by
  have hcast : ∀ {p q : ℕ} (h : p = q) (i : Fin p) (s : Kernel E p),
      applyAt 1 (matrixOp θ) (Fin.cast h i) (castKernel h s) =
        castKernel h (applyAt 1 (matrixOp θ) i s) := by
    rintro p _ rfl i s
    rfl
  have hs := (hP.insertKernel hw).castKernel (two_add_add_eq k l)
  refine ⟨fun a => ?_, fun j => ?_⟩
  · have h := (hθ.isOddFieldMap odd_one).applyAt_natAdd_insertKernel hP0 a hw
    rw [zpow_zero, one_smul] at h
    rw [crossArray, crossArray, applyAt_matrixOp_reindex hθ _ _ hs, hcast, h]
  · rw [crossArray, crossArray, applyAt_matrixOp_reindex hθ _ _ hs, hcast,
      (hθ.isOddFieldMap odd_one).applyAt_castAdd_insertKernel hP]

/-- **Cross contractions of balanced functionals** by a balanced kernel are balanced. -/
theorem IsBalanced.crossContract {P : Kernel E 2} (hP : IsContractionKernel P)
    (hPb : applyAt 1 (matrixOp θ) 0 P = applyAt 1 (matrixOp θ) 1 P) {F : Functional E (1 + k)}
    {G : Functional E (1 + l)} (hFb : IsBalanced θ F) (hF : IsDistribution F)
    (hFp : HasProperSupport F) (hGb : IsBalanced θ G) (hG : IsDistribution G)
    (hGp : HasProperSupport G) (hG0 : IsOfDegree G 0) :
    IsBalanced θ (BVTheory.crossContract P F G) := by
  intro i j w hw
  have h : ∀ a : Fin (k + l), BVTheory.crossContract P F G (applyAt 1 (matrixOp θ) a w) =
      (1 / 2 : ℝ) * ∑ π ∈ crossShuffles k l,
        tensor F G (crossArray (applyAt 1 (matrixOp θ) 0 P) π w) := fun a => by
    rw [crossContract_apply]
    refine congrArg _ (Finset.sum_congr rfl fun π hπ => ?_)
    have hs := isTensorAdmissible_crossArray hP.isSmoothKernel hP.isProper hFp hGp hπ hw.1
      (.inr (.inr ⟨hw, a.pos⟩))
    obtain ⟨h1, h2⟩ := applyAt_crossArray hθ hP.isSmoothKernel hP.apply_eq_zero π hw.1
    have hc := (Finset.mem_filter.1 hπ).2
    set p := π (Fin.cast (two_add_add_eq k l) (Fin.natAdd 2 a))
    by_cases hp : (p : ℕ) < 1 + k ↔ (π ⟨0, by omega⟩ : ℕ) < 1 + k
    · rw [h1, h2]
      exact hFb.tensor_applyAt_eq hθ hF hGb hG hG0 hs hp
    · rw [h1, hPb, h2]
      exact hFb.tensor_applyAt_eq hθ hF hGb hG hG0 hs
        (show _ ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k by tauto)
  rw [h, h]

/-- **The part of order zero along a flow** by a balanced kernel stays balanced. -/
theorem isBalanced_interactionPath {P : Kernel E 2} (hP : IsContractionKernel P)
    (hPb : applyAt 1 (matrixOp θ) 0 P = applyAt 1 (matrixOp θ) 1 P) {γ : ℝ → Series E}
    (hγ : ∀ t, IsInteraction (γ t))
    (hd : ∀ i m, 0 < m → ∀ w : Kernel E m, IsTestKernel w → ∀ t : ℝ,
      HasDerivAt (fun t => γ t i m w) (hbarShift (fun _ => contract P) (γ t) i m w +
        (1 / 2 : ℝ) * seriesCross P (γ t) (γ t) i m w) t)
    (h0 : ∀ m, IsBalanced θ (γ 0 0 m)) (m : ℕ) : ∀ t, IsBalanced θ (γ t 0 m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  have hcross : ∀ t, IsBalanced θ (jetCross P (γ t 0) (γ t 0) m) := fun t i j w hw => by
    simp only [jetCross, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ⟨⟨k, l⟩, hp⟩ _ => ?_
    obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
    show BVTheory.crossContract P (γ t 0 (1 + k)) (γ t 0 (1 + l)) _ =
      BVTheory.crossContract P (γ t 0 (1 + k)) (γ t 0 (1 + l)) _
    have hz := fun l hl => (hγ t).apply_of_lt l hl
    by_cases hk : 1 + k < k + l
    · by_cases hl : 1 + l < k + l
      · exact (ih _ hk t).crossContract hθ hP hPb ((hγ t).isDistribution 0 _)
          ((hγ t).hasProperSupport 0 _) (ih _ hl t) ((hγ t).isDistribution 0 _)
          ((hγ t).hasProperSupport 0 _) ((hγ t).isOfDegree 0 _) i j w hw
      · simp only [hz (1 + k) (by omega), crossContract_zero_left]
        rfl
    · simp only [hz (1 + l) (by omega), crossContract_zero_right P ((hγ t).isDistribution 0 _)]
      rfl
  intro t i j w hw
  have hm := i.pos
  have hs : ∀ t v, seriesCross P (γ t) (γ t) 0 m v = jetCross P (γ t 0) (γ t 0) m v := fun t v => by
    simp [seriesCross]
  refine eq_of_hasDerivAt_eq (g := fun t => γ t 0 m (applyAt 1 (matrixOp θ) j w))
    (hd 0 m hm _ (hθ.isTestKernel_applyAt 1 i hw)) (fun t => ?_)
    (h0 m i j w hw) t
  have h := hd 0 m hm _ (hθ.isTestKernel_applyAt 1 j hw) t
  rw [hs, ← hcross t i j w hw, ← hs] at h
  exact h

/-- **No loops**: a balanced functional vanishes on the arrays that are balanced in two places, when
the matrix has a contracting homotopy. -/
theorem IsBalanced.apply_eq_zero {δ : Matrix (Fin E.size) (Fin E.size) ℝ}
    (hδ : IsFieldOperator (-1) (matrixOp δ : FieldOp E)) (hθδ : θ * δ + δ * θ = 1)
    (hFb : IsBalanced θ F) (hF : IsDistribution F) {s : Kernel E k} (hs : IsAdmissible F s)
    {i j : Fin k} (hij : i ≠ j)
    (h : applyAt 1 (matrixOp θ) i s = applyAt 1 (matrixOp θ) j s) : F s = 0 := by
  have hθ' := hθ.isProperFieldMap
  have hδ' := hδ.isProperFieldMap
  have hr : IsAdmissible F (applyAt 1 (matrixOp δ) i s) :=
    ⟨hδ.isSmoothKernel_applyAt 1 i hs.1, hs.2.of_isClosed_subset
      ((isClosed_tsupport _).inter (isClosed_distSupport F))
      (inter_subset_inter_left _ (tsupport_applyAt_matrixOp i s))⟩
  have e : s = applyAt 1 (matrixOp θ) i (applyAt 1 (matrixOp δ) i s) +
      (-1 : ℝ) • applyAt 1 (matrixOp θ) j (applyAt 1 (matrixOp δ) i s) := by
    rw [hθ'.applyAt_anticomm hθ.isHomogeneousFieldMap odd_one hδ' hδ.isHomogeneousFieldMap
      (by decide) hij.symm hs.1, ← h, hθ'.applyAt_applyAt_self hδ' 1 1 i hs.1,
      hδ'.applyAt_applyAt_self hθ' 1 1 i hs.1, neg_smul, one_smul, neg_neg]
    funext x α
    have h1 := congrFun (congrArg (· *ᵥ slotField i x α s (x i)) hθδ) (α i)
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Pi.add_apply] at h1
    have h2 : ∀ z : ℤ, (-1 : ℝ) ^ ((1 + 1) * z) = 1 := fun z => by rw [zpow_mul]; norm_num
    rw [Pi.add_apply, Pi.add_apply, applyAt_eq, applyAt_eq, h2, one_mul, one_mul]
    exact (by simp [slotField] : s x α = slotField i x α s (x i) (α i)).trans h1.symm
  rw [e, hF.map_add _ _ (hr.applyAt_matrixOp hθ i) ((hr.applyAt_matrixOp hθ j).const_smul _),
    hF.map_smul _ _ (hr.applyAt_matrixOp hθ j), hFb.apply_eq hθ hF hr i j]
  ring

/-- **No loops**: balanced functionals vanish on arrays with a balanced kernel in two places. -/
theorem IsBalanced.apply_insertKernel {δ : Matrix (Fin E.size) (Fin E.size) ℝ}
    (hδ : IsFieldOperator (-1) (matrixOp δ : FieldOp E)) (hθδ : θ * δ + δ * θ = 1)
    {F : Functional E (2 + m)} (hFb : IsBalanced θ F) (hF : IsDistribution F)
    (hFp : HasProperSupport F) {P : Kernel E 2} (hP : IsSmoothKernel P)
    (hPb : applyAt 1 (matrixOp θ) 0 P = applyAt 1 (matrixOp θ) 1 P) (hm : 0 < m) {w : Kernel E m}
    (hw : IsTestKernel w) : F (insertKernel P w) = 0 := by
  refine hFb.apply_eq_zero hθ hδ hθδ hF (isAdmissible_insertKernel hFp hP hw hm)
    (i := Fin.castAdd m 0) (j := Fin.castAdd m 1) (by simp) ?_
  have hθ' := hθ.isOddFieldMap odd_one
  rw [hθ'.applyAt_castAdd_insertKernel hP, hθ'.applyAt_castAdd_insertKernel hP, hPb]

/-- **Flows without loops**: the flow of a balanced interaction of order zero by a balanced kernel
has order zero and is balanced, when the matrix has a contracting homotopy. -/
theorem IsRGFlow.eq_single_of_isBalanced {δ : Matrix (Fin E.size) (Fin E.size) ℝ}
    (hδ : IsFieldOperator (-1) (matrixOp δ : FieldOp E)) (hθδ : θ * δ + δ * θ = 1) {P : Kernel E 2}
    (hP : IsContractionKernel P)
    (hPb : applyAt 1 (matrixOp θ) 0 P = applyAt 1 (matrixOp θ) 1 P) {J : Jet E}
    (hJ : ∀ m, IsBalanced θ (J m)) {B : Series E} (h : IsRGFlow P (Pi.single 0 J) B) :
    B = Pi.single 0 (B 0) ∧ ∀ m, IsBalanced θ (B 0 m) := by
  obtain ⟨γ, h0, rfl, hγ, hd⟩ := h
  have hb := isBalanced_interactionPath hθ hP hPb hγ hd (by rwa [h0, Pi.single_eq_same])
  refine ⟨?_, fun m => hb m 1⟩
  let γ' : ℝ → Series E := fun t => Pi.single 0 (γ t 0)
  have hγ' : ∀ t, IsInteraction (γ' t) := fun t => isInteraction_single ((hγ t).isDistribution 0)
    ((hγ t).isSymmetric 0) ((hγ t).isOfDegree 0) ((hγ t).hasProperSupport 0) (hγ t).apply_of_lt
  refine interactionPath_unique hγ hγ' hd (fun i m hm w hw t => ?_) ?_ 1
  · rcases i with _ | i
    · have e : seriesCross P (γ' t) (γ' t) 0 m w = seriesCross P (γ t) (γ t) 0 m w := by
        simp [seriesCross, γ']
      rw [e]
      exact hd 0 m hm w hw t
    · have hl : contract P (γ' t i (2 + m)) w = 0 := by
        rcases i with _ | i
        · exact mul_eq_zero_of_right _ ((hb (2 + m) t).apply_insertKernel hθ hδ hθδ
            ((hγ t).isDistribution 0 _) ((hγ t).hasProperSupport 0 _) hP.isSmoothKernel hPb hm hw)
        · exact mul_zero _
      have hc : seriesCross P (γ' t) (γ' t) (i + 1) m w = 0 := by
        simp only [seriesCross, jetCross, Finset.sum_apply, castFunctional]
        refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun p _ => ?_
        have hz : ∀ j ≠ 0, γ' t j = 0 := fun j hj => Pi.single_eq_of_ne hj _
        rw [Finset.mem_antidiagonal] at hq
        by_cases h1 : q.1 = 0
        · rw [hz q.2 (by omega)]
          exact congrFun (crossContract_zero_right P ((hγ' t).isDistribution _ _)) _
        · rw [hz q.1 h1]
          exact congrFun (crossContract_zero_left P _) _
      rw [hc, mul_zero, add_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_deriv hl.symm
  · simp [γ', h0]

end BVTheory
