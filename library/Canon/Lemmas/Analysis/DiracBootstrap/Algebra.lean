/-
Local Sobolev bounds of high order bound finitely many derivatives and are stable under products.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Compactness
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding

/-!
# Local Sobolev bounds of high order

An order above that of a derivative by the dimension bounds it on compact sets.  In dimension
four the product of families bounded to the orders `k` and `l` is therefore bounded to every
order `r ≤ k, l` with `r + 4 ≤ k + l`, so the orders from four on are algebras.

## Main results

* `DiracSystem.IsBddSobolev.exists_norm_iteratedFDeriv_le_of_le`: the bound on a derivative.
* `DiracSystem.IsBddSobolev.bilinear_of_le`: the product.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {α : Type*} {ι : Type*} [Fintype ι] {b : Module.Basis ι ℝ E} {U : Set E}

omit [FiniteDimensional ℝ F] in
/-- An order above `j` by the dimension bounds the `j`th derivatives on compact sets. -/
theorem IsBddSobolev.exists_norm_iteratedFDeriv_le_of_le (hU : IsOpen U) {j m : ℕ}
    {u : α → E → F} (hu : IsBddSobolev μ b U m u) (hjm : j + Fintype.card ι ≤ m) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C, ∀ n, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (u n) x‖ ≤ C := by
  obtain ⟨χ, hχ, hχs, hχU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK hU hKU
  have hz : IsBddSobolev μ b U m fun n x => χ x • u n x :=
    (hu.clm_apply hU (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.contDiffOn.smul contDiffOn_const)).congr hU fun n x _ => by simp
  have hsm : ∀ n, ContDiff ℝ ∞ fun x => χ x • u n x := fun n =>
    contDiff_smul_of_contDiffOn hU hχ hχU (hu.contDiffOn n)
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_derivList b hsm j fun L hL => by
    obtain ⟨C, hC0, hC⟩ := exists_sup_le (F := F) μ b (hχs : IsCompact (tsupport χ))
    have hap : ∀ (L₁ L₂ : List ι) (φ : E → F),
        derivList b L₂ (derivList b L₁ φ) = derivList b (L₁ ++ L₂) φ := fun L₁ => by
      induction L₁ with
      | nil => exact fun L₂ φ => rfl
      | cons i L₁ ih => exact fun L₂ φ => ih L₂ _
    obtain ⟨A, hA⟩ := (hz.isLocBdd_derivList (L := L ++ Finset.univ.toList) (by
      rw [List.length_append, hL, Finset.length_toList, Finset.card_univ]
      exact hjm)).2 (tsupport χ) hχs hχU
    refine ⟨C * Real.sqrt A, fun n x => ?_⟩
    have hsub := tsupport_smul_subset_left χ (u n)
    obtain ⟨h1, h2, h3⟩ := contDiff_derivList b L (hsm n) hχs.smul_right
    refine (hC _ h1 (h3.trans hsub) x).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC0)
    rw [hap, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport χ) fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport fun hm => hy (hsub
        ((contDiff_derivList b (L ++ Finset.univ.toList) (hsm n) hχs.smul_right).2.2 hm))]
      simp]
    exact hA n
  refine ⟨C, fun n x hx => le_of_eq_of_le ?_ (hC n x)⟩
  have he : u n =ᶠ[𝓝 x] fun y => χ y • u n y :=
    eventually_of_mem (hW.mem_nhds (hKW hx)) fun y hy => by simp [hW1 y hy]
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]

omit [FiniteDimensional ℝ F] in
/-- An order at least the dimension bounds the functions on compact sets. -/
theorem IsBddSobolev.exists_norm_le_of_le (hU : IsOpen U) {m : ℕ} {u : α → E → F}
    (hu : IsBddSobolev μ b U m u) (hm : Fintype.card ι ≤ m) {K : Set E}
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ C, ∀ n, ∀ x ∈ K, ‖u n x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hu.exists_norm_iteratedFDeriv_le_of_le hU (j := 0) (by omega) hK hKU
  exact ⟨C, fun n x hx => norm_iteratedFDeriv_zero.ge.trans (hC n x hx)⟩

variable {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ F'] in
/-- In dimension four the product of families bounded to the orders `k` and `l` is bounded to
every order `r` with `r ≤ k`, `r ≤ l` and `r + 4 ≤ k + l`. -/
theorem IsBddSobolev.bilinear_of_le (hU : IsOpen U) (hE : Module.finrank ℝ E = 4) {r k l : ℕ}
    (hrk : r ≤ k) (hrl : r ≤ l) (hr : r + 4 ≤ k + l) {u : α → E → F} {w : α → E → F'}
    (hu : IsBddSobolev μ b U k u) (hw : IsBddSobolev μ b U l w)
    {B : E → F →L[ℝ] F' →L[ℝ] G} (hB : ContDiffOn ℝ ∞ B U) :
    IsBddSobolev μ b U r fun n x => B x (u n x) (w n x) := by
  have hcard : Fintype.card ι = 4 := by rw [← Module.finrank_eq_card_basis b, hE]
  have base : ∀ {k l : ℕ} {u : α → E → F} {w : α → E → F'} {B : E → F →L[ℝ] F' →L[ℝ] G},
      4 ≤ k + l → IsBddSobolev μ b U k u → IsBddSobolev μ b U l w → ContDiffOn ℝ ∞ B U →
      IsLocBdd μ 2 U fun n x => B x (u n x) (w n x) := by
    intro k l u w B hr hu hw hB
    have hc := fun n => (hB.continuousOn.clm_apply (hu.contDiffOn n).continuousOn).clm_apply
      (hw.contDiffOn n).continuousOn
    rcases Nat.eq_zero_or_pos k with hk | hk
    · refine hu.isLocBdd.of_norm_le hc fun K hK hKU => ?_
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G)
        (hB.continuousOn.mono hKU)
      obtain ⟨N, hN⟩ := hw.exists_norm_le_of_le hU (by omega) hK hKU
      refine ⟨M * N, fun n x hx => ((B x).le_opNorm₂ _ _).trans ?_⟩
      have hM0 := (norm_nonneg _).trans (hM x hx)
      calc ‖B x‖ * ‖u n x‖ * ‖w n x‖ ≤ M * ‖u n x‖ * N := by
            gcongr
            · exact hM x hx
            · exact hN n x hx
        _ = _ := by ring
    rcases Nat.eq_zero_or_pos l with hl | hl
    · refine hw.isLocBdd.of_norm_le hc fun K hK hKU => ?_
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (E := F →L[ℝ] F' →L[ℝ] G)
        (hB.continuousOn.mono hKU)
      obtain ⟨N, hN⟩ := hu.exists_norm_le_of_le hU (by omega) hK hKU
      refine ⟨M * N, fun n x hx => ((B x).le_opNorm₂ _ _).trans ?_⟩
      gcongr
      · exact (norm_nonneg _).trans (hM x hx)
      · exact hM x hx
      · exact hN n x hx
    exact ((hu.mono hk).isLocBdd_four hU hE).bilinear ((hw.mono hl).isLocBdd_four hU hE)
      hB.continuousOn
  induction r generalizing k l u w B with
  | zero =>
    exact ⟨fun n => (hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n),
      base hr hu hw hB⟩
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    refine ⟨⟨fun n => (hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n),
      base (by omega) hu hw hB⟩, fun i => ?_⟩
    refine (((ih (k := k + 1) (l := l + 1) (by omega) (by omega) (by omega) hu hw
        (contDiffOn_fderiv_apply hU hB (b i))).add hU
      (ih (k := k) (l := l + 1) (by omega) (by omega) (by omega) (hu.deriv i) hw hB)).add hU
      (ih (k := k + 1) (l := l) (by omega) (by omega) (by omega) hu (hw.deriv i) hB)).congr hU
      fun n x hx => ?_
    rw [fderiv_clm_apply_on hU (hB.clm_apply (hu.contDiffOn n)) (hw.contDiffOn n) hx,
      fderiv_clm_apply_on hU hB (hu.contDiffOn n) hx]
    simp [add_assoc]

end DiracSystem
