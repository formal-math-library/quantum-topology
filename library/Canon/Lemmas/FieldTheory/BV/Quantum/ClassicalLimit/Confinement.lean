/-
Cross terms of jets on test kernels read only near a compact set.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Cross
import Canon.Lemmas.FieldTheory.BV.Quantum.Rank
import Canon.Lemmas.FieldTheory.BV.Quantum.Support.Proper

/-!
# Confinement of cross terms

If the supports of two jets without terms below degree two are confined over a compact set `K`
to `L`, then on a test kernel that lives over `K` their cross terms see both jets only near the
powers of `L`: each factor keeps a point of the test kernel.  No condition on the kernel of the
cross terms is needed beyond smoothness and proper support.

## Main results

* `BVTheory.tensor_mulFunctional_both`: cut-offs on both factors of a tensor product.
* `BVTheory.jetCross_mulFunctional_of_confined`: the cut-off equality.
-/

open scoped Manifold ContDiff Topology
open Set Filter Finset

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k l m : ℕ}

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- Both factors of a tensor product may be cut off where the array meets their supports. -/
theorem tensor_mulFunctional_both {F : Functional E k} {G : Functional E l} {s : Kernel E (k + l)}
    (h : IsTensorAdmissible F G s) (hF : IsDistribution F) (hG : IsDistribution G)
    {φ : (Fin k → M) → ℝ} (hφ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ φ)
    (h1 : ∀ x ∈ distSupport F, (∃ y ∈ distSupport G, Fin.append x y ∈ tsupport s) →
      φ =ᶠ[𝓝 x] 1)
    {ψ : (Fin l → M) → ℝ} (hψ : ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ ψ)
    (h2 : ∀ x, ∀ y ∈ distSupport G, Fin.append x y ∈ tsupport s → ψ =ᶠ[𝓝 y] 1) :
    tensor (mulFunctional φ F) (mulFunctional ψ G) s = tensor F G s := by
  have e : (fun x α => mulFunctional ψ G (tensorSlice x α s) : Kernel E k) =
      fun x α => G (tensorSlice x α s) := funext fun x => funext fun α => by
    rw [mulFunctional_apply (h.isSmoothKernel.tensorSlice x α)]
    exact hG.apply_mul_fun_of_isAdmissible (h.isAdmissible_slice x α) hψ fun y hy =>
      h2 x y hy.2 (tsupport_tensorSlice_subset s x α hy.1)
  rw [← h.tensor_mulFunctional hF hG hφ h1, tensor_apply, tensor_apply, e]

variable {P : Kernel E 2} {A A' : Jet E}

/-- **On a test kernel over a compact set the cross terms of confined jets see them only near the
set to which they are confined.** -/
theorem jetCross_mulFunctional_of_confined (hP : IsSmoothKernel P)
    (hPp : ∀ (j : Fin 2) (C : Set M), IsCompact C → IsCompact (tsupport P ∩ {x | x j ∈ C}))
    (hA : ∀ l, IsDistribution (A l) ∧ HasProperSupport (A l)) (hA0 : ∀ l < 2, A l = 0)
    (hA' : ∀ l, IsDistribution (A' l) ∧ HasProperSupport (A' l)) (hA'0 : ∀ l < 2, A' l = 0)
    {K L : Set M} (hm : 0 < m) (hAL : ∀ l ≤ m + 1, IsConfinedOver (distSupport (A l)) K L)
    (hA'L : ∀ l ≤ m + 1, IsConfinedOver (distSupport (A' l)) K L)
    {χ χ' : (l : ℕ) → (Fin l → M) → ℝ} (hχ : ∀ l, ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ (χ l))
    (hχ1 : ∀ l, ∀ x ∈ univ.pi (fun _ : Fin l => L), χ l =ᶠ[𝓝 x] 1)
    (hχ' : ∀ l, ContMDiff (powModel n l) 𝓘(ℝ, ℝ) ∞ (χ' l))
    (hχ'1 : ∀ l, ∀ x ∈ univ.pi (fun _ : Fin l => L), χ' l =ᶠ[𝓝 x] 1)
    {w : Kernel E m} (hw : IsTestKernel w) (hwK : tsupport w ⊆ univ.pi fun _ => K) :
    jetCross P (fun l => mulFunctional (χ l) (A l)) (fun l => mulFunctional (χ' l) (A' l)) m w =
      jetCross P A A' m w := by
  simp only [jetCross, Finset.sum_apply, castFunctional]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨⟨k, l⟩, hp⟩ := p
  obtain rfl : k + l = m := Finset.mem_antidiagonal.mp hp
  show crossContract P (mulFunctional (χ (1 + k)) (A (1 + k)))
      (mulFunctional (χ' (1 + l)) (A' (1 + l))) w = crossContract P (A (1 + k)) (A' (1 + l)) w
  have hmul : ∀ {j : ℕ} (φ : (Fin j → M) → ℝ), mulFunctional φ (0 : Functional E j) = 0 :=
    fun φ => funext fun s => by simp [mulFunctional]
  have hzero : ∀ (F : Functional E (1 + k)), crossContract P F (0 : Functional E (1 + l)) w =
      (1 / 2 : ℝ) * ∑ π ∈ crossShuffles k l, F 0 := fun F => by
    rw [crossContract_apply]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => rfl)
  rcases lt_or_ge (1 + k) 2 with hk | hk
  · rw [hA0 _ hk, hmul, crossContract_zero_left, crossContract_zero_left]
  rcases lt_or_ge (1 + l) 2 with hl | hl
  · have h0 : mulFunctional (χ (1 + k)) (A (1 + k)) 0 = 0 := by
      rw [mulFunctional_apply isSmoothKernel_zero, smul_zero, (hA _).1.map_zero]
    rw [hA'0 _ hl, hmul, hzero, hzero, h0, (hA _).1.map_zero]
  rw [crossContract_apply, crossContract_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun π hπ => ?_)
  -- each factor keeps a point of the test kernel
  have htail : ∀ (x : Fin (1 + k) → M) (y : Fin (1 + l) → M),
      Fin.append x y ∈ tsupport (crossArray P π w) → ∀ q : Fin (1 + k + (1 + l)),
        q ≠ π ⟨0, by omega⟩ → q ≠ π ⟨1, by omega⟩ → Fin.append x y q ∈ K := by
    intro x y hxy q h0 h1
    obtain ⟨r, hr⟩ : ∃ r, π (Fin.cast (two_add_add_eq k l) r) = q :=
      ⟨Fin.cast (two_add_add_eq k l).symm (π.symm q), by simp⟩
    obtain ⟨q', rfl⟩ : ∃ q', Fin.natAdd 2 q' = r := by
      refine ⟨⟨(r : ℕ) - 2, ?_⟩, Fin.ext ?_⟩
      · have := r.isLt
        by_contra hlt
        omega
      · by_cases hr2 : (r : ℕ) < 2
        · rcases (show (r : ℕ) = 0 ∨ (r : ℕ) = 1 by omega) with e | e
          · exact absurd (hr.symm.trans (congrArg π (Fin.ext (by simpa using e)))) h0
          · exact absurd (hr.symm.trans (congrArg π (Fin.ext (by simpa using e)))) h1
        · simp only [Fin.natAdd_mk]
          omega
    exact hr ▸ hwK (tsupport_crossArray_subset P π w hxy).2 q' trivial
  have hpair : ¬((π ⟨0, by omega⟩ : ℕ) < 1 + k ↔ (π ⟨1, by omega⟩ : ℕ) < 1 + k) :=
    (Finset.mem_filter.1 hπ).2
  have hx : ∀ (x : Fin (1 + k) → M) (y : Fin (1 + l) → M),
      Fin.append x y ∈ tsupport (crossArray P π w) → ∃ a, x a ∈ K := fun x y hxy => by
    by_cases h : Fin.castAdd (1 + l) (⟨0, by omega⟩ : Fin (1 + k)) = π ⟨0, by omega⟩ ∨
        Fin.castAdd (1 + l) (⟨0, by omega⟩ : Fin (1 + k)) = π ⟨1, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have := htail x y hxy (Fin.castAdd (1 + l) ⟨1, by omega⟩)
        (fun e => hpair ?_) (fun e => hpair ?_)
      · rwa [Fin.append_left] at this
      all_goals
        simp only [Fin.ext_iff, Fin.val_castAdd] at h e
        omega
    · rw [not_or] at h
      exact ⟨⟨0, by omega⟩, by simpa using htail x y hxy _ h.1 h.2⟩
  have hy : ∀ (x : Fin (1 + k) → M) (y : Fin (1 + l) → M),
      Fin.append x y ∈ tsupport (crossArray P π w) → ∃ b, y b ∈ K := fun x y hxy => by
    by_cases h : Fin.natAdd (1 + k) (⟨0, by omega⟩ : Fin (1 + l)) = π ⟨0, by omega⟩ ∨
        Fin.natAdd (1 + k) (⟨0, by omega⟩ : Fin (1 + l)) = π ⟨1, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      have := htail x y hxy (Fin.natAdd (1 + k) ⟨1, by omega⟩)
        (fun e => hpair ?_) (fun e => hpair ?_)
      · rwa [Fin.append_right] at this
      all_goals
        simp only [Fin.ext_iff, Fin.val_natAdd] at h e
        omega
    · rw [not_or] at h
      exact ⟨⟨0, by omega⟩, by simpa using htail x y hxy _ h.1 h.2⟩
  refine tensor_mulFunctional_both (isTensorAdmissible_crossArray hP hPp (hA _).2 (hA' _).2 hπ hw.1
    (.inr (.inr ⟨hw, by omega⟩))) (hA _).1 (hA' _).1 (hχ _) ?_ (hχ' _) fun x y hy' hxy => ?_
  · rintro x hx' ⟨y, -, hxy⟩
    obtain ⟨a, ha⟩ := hx x y hxy
    exact hχ1 _ x fun i _ => hAL _ (by omega) x hx' a ha i
  · obtain ⟨b, hb⟩ := hy x y hxy
    exact hχ'1 _ y fun i _ => hA'L _ (by omega) y hy' b hb i

end BVTheory
