/-
Graded symmetry of functionals, tested on products of fields.
-/
import Canon.Lemmas.FieldTheory.BV.ProductForm
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Invariance

/-!
# Graded symmetry on products of fields

A functional of several fields is graded symmetric if and only if the exchange of two neighbouring
homogeneous fields changes its value by the sign of the product of their degrees.

## Main results

* `BVTheory.isSymmetric_of_swap`: exchanging neighbouring places suffices for graded symmetry.
* `BVTheory.IsTestFunctional.eq_of_forall_prod`: determination by products of homogeneous fields.
* `BVTheory.isSymmetric_iff_exchange`: graded symmetry.
-/

open scoped Manifold ContDiff Topology
open FurtherNotions.ClassicalObservables Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ}

/-- The Koszul sign of the exchange of two neighbours. -/
theorem koszulSign_swap_neighbours {i j : Fin k} (hij : (j : ℕ) = i + 1)
    (α : Fin k → Fin E.size) :
    koszulSign (Equiv.swap i j) α = (-1 : ℝ) ^ (E.degree (α i) * E.degree (α j)) := by
  have key : ∀ a b : Fin k, (a < b ∧ Equiv.swap i j b < Equiv.swap i j a) ↔ a = i ∧ b = j := by
    intro a b
    simp only [Equiv.swap_apply_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def] at * <;> omega
  simp only [koszulSign, key, ite_and]
  rw [Finset.prod_eq_single i (by simp +contextual) (by simp),
    Finset.prod_eq_single j (by simp +contextual) (by simp)]
  simp [mul_comm]

/-- The exchange of two neighbours in a product of homogeneous fields. -/
theorem reindex_swap_prod {i j : Fin k} (hij : (j : ℕ) = i + 1) {d : Fin k → ℤ}
    {e : Fin k → M → Fin E.size → ℝ} (he : ∀ l x a, E.degree a ≠ d l → e l x a = 0) :
    reindex (Equiv.swap i j) (fun y α => ∏ l, e l (y l) (α l) : Kernel E k) =
      (-1 : ℝ) ^ (d i * d j) •
        (fun y α => ∏ l, e (Equiv.swap i j l) (y l) (α l) : Kernel E k) := by
  funext y α
  have h1 : ∏ l, e l ((y ∘ Equiv.swap i j) l) ((α ∘ Equiv.swap i j) l) =
      ∏ l, e (Equiv.swap i j l) (y l) (α l) := by
    rw [← Equiv.prod_comp (Equiv.swap i j) fun l => e (Equiv.swap i j l) (y l) (α l)]
    simp
  simp only [reindex, h1, Pi.smul_apply, smul_eq_mul, koszulSign_swap_neighbours hij]
  by_cases h : ∀ l, E.degree (α l) = d (Equiv.swap i j l)
  · rw [h i, h j, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm (d j)]
  · obtain ⟨l, hl⟩ := not_forall.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ l) (he _ _ _ hl), mul_zero, mul_zero]

/-- A functional is graded symmetric if exchanging neighbouring places does not change it. -/
theorem isSymmetric_of_swap {F : Functional E (k + 1)} (h : ∀ (i : Fin k) s, IsTestKernel s →
    F (reindex (Equiv.swap i.castSucc i.succ) s) = F s) : IsSymmetric F := fun π => by
  induction (Equiv.Perm.mclosure_swap_castSucc_succ k).ge (Submonoid.mem_top π) using
    Submonoid.closure_induction with
  | mem π hπ =>
    obtain ⟨i, rfl⟩ := hπ
    exact h i
  | one => exact fun s _ => by rw [reindex_one]
  | mul π ρ _ _ hπ hρ =>
    exact fun s hs => by rw [← reindex_reindex, hπ _ (isTestKernel_reindex ρ hs), hρ s hs]

variable [T2Space M]

/-- Permuting the places before a form on test kernels gives such a form. -/
theorem IsTestFunctional.comp_reindex {F : Functional E k} (hF : IsTestFunctional F)
    (π : Equiv.Perm (Fin k)) : IsTestFunctional fun s => F (reindex π s) := by
  refine ⟨fun s t hs ht => ?_, fun c s hs => ?_, fun s hs => ?_, fun m σ hσ hloc => ?_⟩
  · rw [← hF.map_add _ _ (isTestKernel_reindex π hs) (isTestKernel_reindex π ht)]
    congr 1
    funext x α
    simp [reindex, mul_add]
  · rw [← hF.map_smul _ _ (isTestKernel_reindex π hs)]
    congr 1
    funext x α
    simp [reindex, mul_left_comm]
  · rw [← projectKernel_reindex, hF.apply_projectKernel _ (isTestKernel_reindex π hs)]
  · have hp := contMDiff_pow_comp (n := n) (r := ∞) (M := M) π.symm
    refine hF.contDiff_family m _ (contMDiff_pi_space.2 fun α => contMDiff_const.mul
      ((contMDiff_pi_space.1 hσ _).comp (contMDiff_fst.prodMk
        ((contMDiff_pow_comp π).comp contMDiff_snd)))) fun t₀ => ?_
    obtain ⟨V, hV, C, hC, h⟩ := hloc t₀
    refine ⟨V, hV, _, hC.image hp.continuous, fun t ht => closure_minimal (fun x hx => ?_)
      (hC.image hp.continuous).isClosed⟩
    refine ⟨x ∘ π, h t ht (subset_tsupport _ fun h0 => hx ?_), funext fun i => by simp⟩
    funext α
    simp [reindex, h0]

variable [IsManifold (𝓡 n) ∞ M]

/-- **A form on test kernels is determined by its values on the products of homogeneous fields.** -/
theorem IsTestFunctional.eq_of_forall_prod {F G : Functional E (k + 1)} (hF : IsTestFunctional F)
    (hG : IsTestFunctional G)
    (h : ∀ (d : Fin (k + 1) → ℤ) (e : Fin (k + 1) → M → Fin E.size → ℝ),
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
      (∀ j x a, E.degree a ≠ d j → e j x a = 0) →
        F (fun y α => ∏ j, e j (y j) (α j)) = G fun y α => ∏ j, e j (y j) (α j))
    {s : Kernel E (k + 1)} (hs : IsTestKernel s) : F s = G s := by
  classical
  -- the products of all fields
  have hall : ∀ e : Fin (k + 1) → M → Fin E.size → ℝ,
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
        F (fun y α => ∏ j, e j (y j) (α j)) = G fun y α => ∏ j, e j (y j) (α j) := fun e he => by
    let e' : (Fin (k + 1) → Fin E.size) → Fin (k + 1) → M → Fin E.size → ℝ := fun c j x a =>
      if a = c j then e j x a else 0
    have he' : ∀ c j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e' c j) ∧
        HasCompactSupport (e' c j) := fun c j => by
      refine ⟨contMDiff_pi_space.2 fun a => ?_, (he j).2.mono fun x hx h0 => hx ?_⟩
      · by_cases ha : a = c j
        · simpa only [e', if_pos ha] using contMDiff_pi_space.1 (he j).1 a
        · simpa only [e', if_neg ha] using contMDiff_const
      · funext a
        simp [e', h0]
    have hsum : (fun y α => ∏ j, e j (y j) (α j) : Kernel E (k + 1)) =
        ∑ c, fun y α => ∏ j, e' c j (y j) (α j) := by
      funext y α
      rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single α]
      · simp [e']
      · intro c _ hc
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
        exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj.symm)
      · simp
    rw [hsum, hF.map_sum _ fun c _ => isTestKernel_prod (he' c),
      hG.map_sum _ fun c _ => isTestKernel_prod (he' c)]
    exact Finset.sum_congr rfl fun c _ => h (fun j => E.degree (c j)) _ (he' c) fun j x a ha =>
      if_neg fun hac => ha (by rw [hac])
  -- cut off
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n) (isCompact_iUnion fun j : Fin (k + 1) =>
    hs.2.image (continuous_apply j))
  let X : (Fin (k + 1) → M) → ℝ := fun y => ∏ j, χ (y j)
  have hX : ContMDiff (powModel n (k + 1)) 𝓘(ℝ, ℝ) ∞ X :=
    contMDiff_finsetProd fun j _ => hχ.comp (contMDiff_pow_apply j)
  have hX0 : ∀ y, y ∉ univ.pi (fun _ => tsupport χ) → X y = 0 := fun y hy => by
    obtain ⟨j, -, hj⟩ : ∃ j, j ∈ univ ∧ y j ∉ tsupport χ := by simpa [mem_pi] using hy
    exact Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport hj)
  have hXc : IsCompact (univ.pi fun _ : Fin (k + 1) => tsupport χ) :=
    isCompact_univ_pi fun _ => hχc
  have hXt : ∀ t : Kernel E (k + 1), tsupport (X • t) ⊆ univ.pi fun _ => tsupport χ := fun t =>
    closure_minimal (fun y hy => by_contra fun hn => hy (by simp [hX0 y hn])) hXc.isClosed
  have hXk : ∀ {t : Kernel E (k + 1)}, IsSmoothKernel t → IsTestKernel (X • t) := fun ht =>
    ⟨ht.mul_fun hX, hXc.of_isClosed_subset (isClosed_tsupport _) (hXt _)⟩
  have hXs : X • s = s := by
    funext y α
    by_cases hy : y ∈ tsupport s
    · have : X y = 1 := Finset.prod_eq_one fun j _ =>
        (h1 _ (mem_iUnion.2 ⟨j, y, hy, rfl⟩)).self_of_nhds
      simp [this]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have key : F (X • s) - G (X • s) = 0 := by
    refine eq_zero_of_forall_prod (Δ := fun t => F (X • t) - G (X • t)) hχc (k + 1)
      (fun t t' ht ht' => ?_) (fun a t ht => ?_) (fun φ hφ h1 t ht => ?_) (fun m σ hσ => ?_)
      (fun e he => ?_) hs.1
    · simp only [smul_add, hF.map_add _ _ (hXk ht) (hXk ht'), hG.map_add _ _ (hXk ht) (hXk ht')]
      ring
    · simp only [smul_comm X a, hF.map_smul a _ (hXk ht), hG.map_smul a _ (hXk ht), mul_sub]
    · have e : X • φ • t = X • t := by
        funext y α
        by_cases hy : y ∈ univ.pi fun _ => tsupport χ
        · simp [(h1 y hy).self_of_nhds]
        · simp [hX0 y hy]
      simp only [e]
    · have hσX : ContMDiff ((𝓡 m).prod (powModel n (k + 1)))
          𝓘(ℝ, (Fin (k + 1) → Fin E.size) → ℝ) ∞
          fun p : EuclideanSpace ℝ (Fin m) × (Fin (k + 1) → M) => (X • σ p.1) p.2 :=
        (hX.comp contMDiff_snd).smul hσ
      exact (hF.contDiff_family m _ hσX fun t₀ => ⟨univ, Filter.univ_mem, _, hXc, fun t _ =>
        hXt _⟩).sub (hG.contDiff_family m _ hσX fun t₀ => ⟨univ, Filter.univ_mem, _, hXc,
          fun t _ => hXt _⟩)
    · have e1 : (X • fun (y : Fin (k + 1) → M) (α : Fin (k + 1) → Fin E.size) =>
          ∏ j, e j (y j) (α j)) = fun y α => ∏ j, (χ • e j) (y j) (α j) := by
        funext y α
        simp [X, Finset.prod_mul_distrib]
      simp only [e1, hall _ fun j => ⟨hχ.smul (he j).1, (he j).2.smul_left⟩, sub_self]
  rwa [hXs, sub_eq_zero] at key

/-- **Graded symmetry.**  A functional of several fields is graded symmetric if and only if the
exchange of two neighbouring homogeneous fields changes its value by the sign of the product of
their degrees. -/
theorem isSymmetric_iff_exchange {F : Functional E (k + 1)} (hF : IsDistribution F) :
    IsSymmetric F ↔ ∀ (i : Fin k) (d : Fin (k + 1) → ℤ) (e : Fin (k + 1) → M → Fin E.size → ℝ),
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
      (∀ j x a, E.degree a ≠ d j → e j x a = 0) →
        F (fun y α => ∏ j, e (Equiv.swap i.castSucc i.succ j) (y j) (α j)) =
          (-1) ^ (d i.castSucc * d i.succ) * F fun y α => ∏ j, e j (y j) (α j) := by
  have hF' := hF.isTestFunctional
  have hsign : ∀ m : ℤ, (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := fun m => by
    rw [← mul_zpow]
    simp
  have hswap : ∀ (i : Fin k) {d : Fin (k + 1) → ℤ} {e : Fin (k + 1) → M → Fin E.size → ℝ},
      (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j) ∧ HasCompactSupport (e j)) →
      (∀ j x a, E.degree a ≠ d j → e j x a = 0) →
        F (reindex (Equiv.swap i.castSucc i.succ) fun y α => ∏ j, e j (y j) (α j)) =
          (-1) ^ (d i.castSucc * d i.succ) *
            F fun y α => ∏ j, e (Equiv.swap i.castSucc i.succ j) (y j) (α j) :=
    fun i {d e} he hd => by
      rw [reindex_swap_prod (by simp) hd, hF'.map_smul _ _ (isTestKernel_prod fun j => he _)]
  refine ⟨fun h i d e he hd => ?_, fun h => isSymmetric_of_swap fun i s hs => ?_⟩
  · rw [← h _ _ (isTestKernel_prod he), hswap i he hd, ← mul_assoc, hsign, one_mul]
  · refine (hF'.comp_reindex _).eq_of_forall_prod hF' (fun d e he hd => ?_) hs
    rw [hswap i he hd, h i d e he hd, ← mul_assoc, hsign, one_mul]

end BVTheory
