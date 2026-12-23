/-
Zeros of holomorphic maps outside a small set.
-/
import Canon.Lemmas.Analysis.HolomorphicOpenAtZero
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Zeros outside a small set

A zero of a holomorphic map `f : E → F` lies in the closure of the zeros outside a set which is
covered by countably many holomorphic images of dimension less than `dim E - dim F`
(`IsolatedZero.mem_closure_zeros_diff`): a linear complement of dimension `dim F` through the zero
meets that set only there, so the zeros near it project onto a neighbourhood in the other
directions, which the small set cannot cover.
-/

noncomputable section

open Filter Module Set Topology

namespace IsolatedZero

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

omit [FiniteDimensional ℂ F] in
/-- Holomorphic images do not raise the dimension. -/
theorem dimH_image_le_two_mul_finrank {φ : E → F} {s : Set E} (hs : IsOpen s)
    (hφ : ContDiffOn ℂ 1 φ s) : dimH (φ '' s) ≤ (2 * finrank ℂ E : ℕ) := by
  rw [← finrank_real_of_complex E]
  refine ((dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
    (dimH_mono (subset_univ s))).trans (Real.dimH_univ_eq_finrank E).le
  obtain ⟨C, t, ht, hC⟩ :=
    ((hφ.contDiffAt (hs.mem_nhds hx)).restrict_scalars ℝ).exists_lipschitzOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩

variable {ι : Type*} [Countable ι] {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, NormedSpace ℂ (H i)] [∀ i, FiniteDimensional ℂ (H i)] {B : Set E}
  {s : ∀ i, Set (H i)} {φ : ∀ i, H i → E}

/-- An injective linear map whose image through `a` meets the set only at `a`. -/
theorem exists_injective_avoiding {a : E} (ha : a ∈ B)
    (hs : ∀ i, IsOpen (s i)) (hφ : ∀ i, ContDiffOn ℂ 1 (φ i) (s i))
    (hB : B ⊆ ⋃ i, φ i '' s i)
    (hdim : ∀ i, finrank ℂ (H i) + finrank ℂ F < finrank ℂ E) :
    ∃ L : F →ₗ[ℂ] E, Function.Injective L ∧ ∀ w, a + L w ∈ B → w = 0 := by
  classical
  rcases Nat.eq_zero_or_pos (finrank ℂ F) with hk | hk
  · have : Subsingleton F := Module.finrank_zero_iff.1 hk
    exact ⟨0, fun _ _ _ => Subsingleton.elim _ _, fun w _ => Subsingleton.elim _ _⟩
  set k := finrank ℂ F
  set n := finrank ℂ E
  let b : Basis (Fin k) ℂ F := Module.finBasis ℂ F
  -- the tuples whose combinations meet the set
  let dom : ∀ p : ι × Fin k, Set (H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E)) := fun p =>
    s p.1 ×ˢ ({c | c p.2 ≠ 0} ×ˢ univ)
  let Φ : ∀ p : ι × Fin k, H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E) → Fin k → E :=
    fun p x j => if h : j = p.2 then
      (x.2.1 p.2)⁻¹ • (φ p.1 x.1 - a - ∑ j : {j // j ≠ p.2}, x.2.1 j • x.2.2 j)
    else x.2.2 ⟨j, h⟩
  have hopen : ∀ p, IsOpen (dom p) := fun p =>
    (hs p.1).prod ((isOpen_ne_fun (continuous_apply _) continuous_const).prod isOpen_univ)
  have hΦ : ∀ p, ContDiffOn ℂ 1 (Φ p) (dom p) := fun p => contDiffOn_pi.2 fun j => by
    by_cases h : j = p.2
    · simp only [Φ, h, dif_pos]
      refine (ContDiffOn.inv ?_ fun x hx => hx.2.1).smul
        ((((hφ p.1).comp contDiffOn_fst fun x hx => hx.1).sub contDiffOn_const).sub
          (ContDiffOn.sum fun j _ => ?_))
      · exact (by fun_prop : ContDiff ℂ 1 fun x : H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E) =>
          x.2.1 p.2).contDiffOn
      · exact (by fun_prop : ContDiff ℂ 1 fun x : H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E) =>
          x.2.1 (j : Fin k) • x.2.2 j).contDiffOn
    · simp only [Φ, h, dif_neg, not_false_eq_true]
      exact (by fun_prop : ContDiff ℂ 1 fun x : H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E) =>
        x.2.2 ⟨j, h⟩).contDiffOn
  have hbad : dimH (⋃ p, Φ p '' dom p) < (finrank ℝ (Fin k → E) : ℕ) := by
    rw [dimH_iUnion, finrank_real_of_complex, finrank_pi_fintype, Fin.sum_const, smul_eq_mul]
    have hle : ∀ p : ι × Fin k,
        finrank ℂ (H p.1 × (Fin k → ℂ) × ({j // j ≠ p.2} → E)) + 1 ≤ k * n := fun p => by
      have hd := hdim p.1
      have hc : Fintype.card {j // j ≠ p.2} = k - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
      rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_pi_fintype, Finset.sum_const,
        Finset.card_univ, hc, smul_eq_mul]
      have : (k - 1) * n + n = k * n := by
        rw [← add_one_mul, Nat.sub_add_cancel (show 1 ≤ k from hk)]
      change finrank ℂ (H p.1) + (k + (k - 1) * n) + 1 ≤ k * n
      change finrank ℂ (H p.1) + k < n at hd
      omega
    refine lt_of_le_of_lt (b := ((2 * (k * n - 1) : ℕ) : ENNReal)) (iSup_le fun p => ?_) ?_
    · refine (dimH_image_le_two_mul_finrank (hopen p) (hΦ p)).trans (Nat.cast_le.2 ?_)
      have := hle p
      omega
    · obtain ⟨i, -, -⟩ := mem_iUnion.1 (hB ha)
      have := hdim i
      have : 0 < k * n := mul_pos hk (by omega)
      exact_mod_cast (show 2 * (k * n - 1) < 2 * (k * n) by omega)
  obtain ⟨v, hv⟩ := (dense_compl_of_dimH_lt_finrank hbad).nonempty
  refine ⟨b.constr ℂ v, ?_, ?_⟩ <;>
    have key : ∀ w, a + b.constr ℂ v w ∈ B → w = 0 := fun w hw => by
      by_contra h0
      obtain ⟨j₀, hj₀⟩ : ∃ j, b.repr w j ≠ 0 := by
        by_contra! hall
        exact h0 (b.repr.injective (Finsupp.ext fun j => by simp [hall j]))
      obtain ⟨i, x, hx, hxw⟩ := mem_iUnion.1 (hB hw) |>.imp fun i h => h
      refine hv (mem_iUnion.2 ⟨(i, j₀), (x, ⇑(b.repr w), fun j => v j), ⟨hx, hj₀, trivial⟩,
        funext fun j => ?_⟩)
      by_cases h : j = j₀
      · subst h
        simp only [Φ, dif_pos]
        rw [hxw, inv_smul_eq_iff₀ hj₀, add_sub_cancel_left, Basis.constr_apply_fintype (S := ℂ)]
        simp only [b.equivFun_apply]
        rw [← Finset.sum_subtype (Finset.univ.erase j) (by simp)
          (fun l => b.repr w l • v l), sub_eq_iff_eq_add,
          Finset.add_sum_erase _ (fun l => b.repr w l • v l) (Finset.mem_univ _)]
      · simp [Φ, h]
  · exact (injective_iff_map_eq_zero _).2 fun w hw => key w (by rwa [hw, add_zero])
  · exact key

/-- **A zero is a limit of zeros outside a small set.** -/
theorem mem_closure_zeros_diff {f : E → F} {a : E} {O : Set E} (hO : IsOpen O) (haO : a ∈ O)
    (hf : ContDiffOn ℂ 1 f O) (ha : f a = 0) (hs : ∀ i, IsOpen (s i))
    (hφ : ∀ i, ContDiffOn ℂ 1 (φ i) (s i)) (hB : B ⊆ ⋃ i, φ i '' s i)
    (hdim : ∀ i, finrank ℂ (H i) + finrank ℂ F < finrank ℂ E) :
    a ∈ closure ({z ∈ O | f z = 0} \ B) := by
  by_cases haB : a ∈ B
  swap
  · exact subset_closure ⟨⟨haO, ha⟩, haB⟩
  by_contra hnot
  obtain ⟨V, hV, hVB⟩ : ∃ V ∈ 𝓝 a, ∀ z ∈ V, z ∈ O → f z = 0 → z ∈ B := by
    rw [mem_closure_iff_nhds] at hnot
    push Not at hnot
    obtain ⟨V, hV, hVe⟩ := hnot
    exact ⟨V, hV, fun z hz hzO hfz => by_contra fun hzB =>
      eq_empty_iff_forall_notMem.1 hVe z ⟨hz, ⟨hzO, hfz⟩, hzB⟩⟩
  obtain ⟨L, hL, hLB⟩ := exists_injective_avoiding (F := F) haB hs hφ hB hdim
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (LinearMap.range L)
  set π : E →ₗ[ℂ] Q := Q.projectionOnto (LinearMap.range L) hQ.symm with hπ
  have hker : LinearMap.ker π = LinearMap.range L := Submodule.ker_projectionOnto hQ.symm
  have hQn : finrank ℂ F + finrank ℂ Q = finrank ℂ E := by
    rw [← LinearMap.finrank_range_of_inj hL, Submodule.finrank_add_eq_of_isCompl hQ]
  let e : (F × Q) ≃L[ℂ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod, hQn])
  let p : E →L[ℂ] Q := LinearMap.toContinuousLinearMap π
  let G : E → E := fun z => e (f z, p (z - a))
  have hG : ContDiffOn ℂ 1 G O :=
    e.contDiff.comp_contDiffOn
      (hf.prodMk (p.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn)
  have hG0 : G a = 0 := by simp [G, ha]
  have hiso : ∀ᶠ z in 𝓝[≠] a, G z ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (inter_mem hV (hO.mem_nhds haO)), self_mem_nhdsWithin]
      with z hz hne hGz
    simp only [G, map_eq_zero_iff e e.injective, Prod.mk_eq_zero] at hGz
    have hmem : z - a ∈ LinearMap.range L := hker ▸ hGz.2
    obtain ⟨w, hw⟩ := hmem
    have hzB := hVB z hz.1 hz.2 hGz.1
    rw [show z = a + L w by rw [hw, add_sub_cancel]] at hzB
    exact hne (show z = a by rw [← sub_eq_zero, ← hw, hLB w hzB, map_zero])
  have hnhd := exists_preimage_of_contDiffOn hO hG haO hG0 hiso (inter_mem hV (hO.mem_nhds haO))
  have hW : {y : Q | e (0, y) ∈ G '' (V ∩ O)} ∈ 𝓝 (0 : Q) := by
    refine (e.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousAt.preimage_mem_nhds
      ?_
    simpa [Prod.mk_zero_zero] using hnhd
  have hsub : {y : Q | e (0, y) ∈ G '' (V ∩ O)} ⊆ ⋃ i, (fun h => p (φ i h - a)) '' s i := by
    rintro y ⟨z, hz, hzy⟩
    have h := e.injective hzy
    simp only [Prod.mk.injEq] at h
    obtain ⟨i, x, hx, hxz⟩ := mem_iUnion.1 (hB (hVB z hz.1 hz.2 h.1))
    exact mem_iUnion.2 ⟨i, x, hx, show p (φ i x - a) = y by rw [hxz]; exact h.2⟩
  have hle := dimH_mono hsub
  rw [Real.dimH_of_mem_nhds hW, dimH_iUnion, finrank_real_of_complex] at hle
  obtain ⟨i, -⟩ := mem_iUnion.1 (hB haB)
  have h1 : ((2 * finrank ℂ Q : ℕ) : ENNReal) ≤ ((2 * (finrank ℂ Q - 1) : ℕ) : ENNReal) :=
    hle.trans (iSup_le fun j => (dimH_image_le_two_mul_finrank (hs j)
      (p.contDiff.comp_contDiffOn ((hφ j).sub contDiffOn_const))).trans (Nat.cast_le.2 (by
        have := hdim j
        omega)))
  have h2 := Nat.cast_le.1 h1
  have := hdim i
  omega

end IsolatedZero

end
