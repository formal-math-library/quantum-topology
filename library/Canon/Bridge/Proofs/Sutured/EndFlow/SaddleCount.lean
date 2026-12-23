/-
The Euler characteristics of the two ends of a pair and the indices of its zeros.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Origins
import Canon.Bridge.Proofs.Sutured.EndFlow.SublevelEuler
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerFlowEnds
import Canon.Lemmas.Sutured.SideDeformation

/-!
# The saddle count of a pair on a sutured manifold

Let the ends `-1` and `1` of the height of a pair be `R₋` and `R₊`.  The manifold has the Euler
characteristic of `R₋` increased by the alternating count of the zeros by index, and, reading the
pair backwards, that of `R₊` decreased by it.  So a balanced sutured manifold has as many zeros of
index one as of index two when there are no others.

## Main results

* `Sutured.EndFlow.IsEndPair.hasFiniteEuler_height`: a sublevel set from the bottom end.
* `Sutured.EndFlow.IsEndPair.hasFiniteEuler_space`: the manifold from one end.
* `Sutured.EndFlow.IsEndPair.eulerCharacteristic_rPlus`: the two ends.
* `Sutured.EndFlow.IsEndPair.card_one_eq_card_two`: balanced, with saddles only.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module HandleCalculus AlgebraicTopology
open Canon.MorseDynamics Canon.FlowAttractor

noncomputable section

namespace Sutured.EndFlow

/-- The contracted coordinates of a linear zero of index `i ≤ n` in the forward direction are the
first `i`. -/
theorem finrank_contracted {n i : ℕ} (hi : i ≤ n) : finrank ℝ (Contracted n i 1) = i := by
  show finrank ℝ ({l : Fin n // ¬Canon.morseSign i l = 1} → ℝ) = i
  rw [Module.finrank_fintype_fun_eq_card]
  have h : ∀ l : Fin n, ¬ Canon.morseSign i l = 1 ↔ (l : ℕ) < i := fun l => by
    rw [Canon.morseSign]
    split_ifs with hl
    · exact iff_of_true (by norm_num) hl
    · simp [hl]
  rw [Fintype.card_subtype, Finset.filter_congr fun l _ => h l, ← Finset.card_range i]
  refine Finset.card_bij (fun l _ => (l : ℕ)) (fun l hl => by simpa using hl)
    (fun a _ b _ h => Fin.ext h) fun b hb => ⟨⟨b, ?_⟩, by simpa using hb, rfl⟩
  exact (Finset.mem_range.1 hb).trans_le hi

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The Euler characteristic of a sublevel set from that of the bottom end. -/
theorem IsEndPair.hasFiniteEuler_height (h : IsEndPair ι v f) {σ : ℝ} {R : Set M}
    (hR : γ.IsSide σ R) (hend : ∀ q, f q = -1 ↔ q ∈ R) (ind : P → ℕ)
    (hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y)) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1) (hne : ∀ y, pullField ι v y = 0 → f (ι y) ≠ c) :
    HasFiniteEuler {q | f q ≤ c} (eulerCharacteristic R +
      ∑ y ∈ h.finite_zero.toFinset.filter (fun y => f (ι y) < c), (-1) ^ ind y) := by
  classical
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hinc : Θ.Increases f := fun q => (em (v q = 0)).imp (hF.eq_self h) (hF.strictMono_height h)
  have hfixed : ∀ q, (∀ t, Θ t q = q) → v q = 0 := fun q hq => by_contra fun hv => by
    have := hF.strictMono_height h hv (show (0 : ℝ) < 1 from one_pos)
    simp [hq] at this
  have hf : Continuous f := h.contMDiff_height.continuous
  let J := {y : P // y ∈ h.finite_zero.toFinset.filter fun y => f (ι y) < c}
  have hJ : ∀ j : J, pullField ι v j.1 = 0 := fun j =>
    h.finite_zero.mem_toFinset.1 (Finset.mem_filter.1 j.2).1
  have hψ : ∀ j : J, Nonempty (LinearRestPoint Θ (ι j.1) (Expanded 3 (ind j.1) 1)
      (Contracted 3 (ind j.1) 1)) := fun j => by
    obtain ⟨χ, hχ⟩ := (hind _ (hJ j)).exists_chart
    obtain ⟨r, hr, hsub⟩ := Canon.exists_coordBox_subset
      (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
    exact ⟨mapRestPoint (a := directedFlow hF.isFlowOf 1)
      h.isInteriorModel.isOpenEmbedding (fun t y => by simp [hF.map_flow])
      (linearRestPoint hχ hF.isFlowOf h.contMDiff_pull (Or.inl rfl) (half_pos hr)
        (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub))⟩
  let ψ := fun j => (hψ j).some
  obtain ⟨l, hl, hlle⟩ := ((insert c (Finset.univ.image fun j : J => f (ι j.1))
    ).finite_toSet.isCompact).exists_forall_le' (f := fun x : ℝ => x) continuousOn_id (a := -1)
      fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hc.1
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
          exact (_root_.abs_lt.1 (h.abs_lt j.1)).1
  obtain ⟨a, ha, hal⟩ := exists_between hl
  have hac : a < c := hal.trans_le (hlle c (Finset.mem_insert_self _ _))
  have hlevel : ∀ j : J, f (ι j.1) ∈ Ioo a c := fun j =>
    ⟨hal.trans_le (hlle _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))), (Finset.mem_filter.1 j.2).2⟩
  have hfix : ∀ z, (∀ t, Θ t z = z) → f z ∈ Ioc (-1) c → ∃ j : J, ι j.1 = z :=
    fun z hz hfz => by
      obtain ⟨y, rfl, hy0⟩ := h.exists_of_eq_zero (hfixed z hz)
        (_root_.abs_lt.2 ⟨hfz.1, hfz.2.trans_lt hc.2⟩).ne
      exact ⟨⟨y, Finset.mem_filter.2
        ⟨h.finite_zero.mem_toFinset.2 hy0, hfz.2.lt_of_ne (hne y hy0)⟩⟩, rfl⟩
  -- the sublevel sets just above the bottom end
  obtain ⟨N, H, hN, hRN, h0, h1, hH⟩ := hR.exists_deformation
  obtain ⟨eb⟩ := hinc.nonempty_homotopyEquiv_bottom hf (E := R) (m := -1) (a := a)
    (fun q => ⟨fun hq => (hend q).1 (le_antisymm hq (_root_.abs_le.1 (h.abs_le q)).1),
      fun hq => ((hend q).2 hq).le⟩)
    ha (fun z hz hzf => by
      obtain ⟨j, rfl⟩ := hfix z hz ⟨hzf.1, hzf.2.trans hac.le⟩
      exact (hlevel j).1.not_ge hzf.2) hN hRN H h0 h1 hH
  obtain ⟨N₀, hN₀⟩ := hR.exists_isHomologyFinite
  have hlow : HasFiniteEuler {q | f q ≤ a} (eulerCharacteristic R) :=
    HasFiniteEuler.of_homotopyEquiv (⟨N₀, hN₀, rfl⟩ : HasFiniteEuler R _) eb.symm
  -- through the zeros
  have hup := hasFiniteEuler_sublevel (J := J) ψ hf hinc
    (h.isInteriorModel.isOpenEmbedding.injective.comp Subtype.val_injective) hac.le hlevel
    (fun z hz hzf => by
      obtain ⟨j, rfl⟩ := hfix z hz ⟨ha.trans_le hzf.1, hzf.2⟩
      exact mem_range_self j) hlow
  rwa [Finset.sum_congr rfl fun (j : J) _ => by rw [finrank_contracted (hind _ (hJ j)).1],
    Finset.sum_coe_sort (h.finite_zero.toFinset.filter fun y => f (ι y) < c)
      fun y => (-1 : ℤ) ^ ind y] at hup

/-- The Euler characteristic of the manifold from that of its bottom end. -/
theorem IsEndPair.hasFiniteEuler_space (h : IsEndPair ι v f) {σ : ℝ} {R : Set M}
    (hR : γ.IsSide σ R) (hend : ∀ q, f q = -1 ↔ q ∈ R) (ind : P → ℕ)
    (hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y)) :
    HasFiniteEuler M (eulerCharacteristic R + ∑ y ∈ h.finite_zero.toFinset, (-1) ^ ind y) := by
  classical
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hinc : Θ.Increases f := fun q => (em (v q = 0)).imp (hF.eq_self h) (hF.strictMono_height h)
  have hfixed : ∀ q, (∀ t, Θ t q = q) → v q = 0 := fun q hq => by_contra fun hv => by
    have := hF.strictMono_height h hv (show (0 : ℝ) < 1 from one_pos)
    simp [hq] at this
  have hf : Continuous f := h.contMDiff_height.continuous
  obtain ⟨l, hl, hlle⟩ := ((insert 0 (h.finite_zero.toFinset.image fun y => -f (ι y))
    ).finite_toSet.isCompact).exists_forall_le' (f := fun x : ℝ => x) continuousOn_id (a := -1)
      fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · norm_num
        · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
          exact neg_lt_neg (_root_.abs_lt.1 (h.abs_lt y)).2
  have hl0 : l ≤ 0 := hlle 0 (Finset.mem_insert_self _ _)
  obtain ⟨b, hlb, hb1⟩ := exists_between (show -l < 1 by linarith)
  have hlevel : ∀ y, pullField ι v y = 0 → f (ι y) < b := fun y hy => by
    have := hlle _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
      (h.finite_zero.mem_toFinset.2 hy)))
    linarith
  have hup := h.hasFiniteEuler_height hR hend ind hind (c := b) ⟨by linarith, hb1⟩
    fun y hy => (hlevel y hy).ne
  rw [Finset.filter_true_of_mem fun y hy => hlevel y (h.finite_zero.mem_toFinset.1 hy)] at hup
  -- up to the top end
  obtain ⟨K, hK0, hK1⟩ := exists_push_off_boundary M
  have hint : ∀ q ∈ (𝓡∂ 3).interior M, f q < 1 := fun q hq => by
    obtain ⟨y, rfl⟩ := h.isInteriorModel.range_eq.ge hq
    exact (_root_.abs_lt.1 (h.abs_lt y)).2
  obtain ⟨et⟩ := hinc.nonempty_homotopyEquiv_top hf hb1 (fun z hz hzf => by
    obtain ⟨y, rfl, hy⟩ := h.exists_of_eq_zero (hfixed z hz)
      (_root_.abs_lt.2 ⟨by linarith [hzf.1], hzf.2⟩).ne
    exact (hlevel y hy).not_ge hzf.1) K hK0 (fun x => hint _ (hK1 x 1 (by simp)))
    fun x t hx => by
      rcases eq_or_lt_of_le t.2.1 with ht | ht
      · rw [show t = 0 from Subtype.ext ht.symm, hK0]
        linarith
      · exact hint _ (hK1 x t ht)
  exact hup.of_homotopyEquiv et.symm

/-- **The two ends.** `χ(R₊) = χ(R₋) + 2 Σ (-1)^index` over the zeros of a pair from `R₋` to
`R₊`. -/
theorem IsEndPair.eulerCharacteristic_rPlus (h : IsEndPair ι v f)
    (hm : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hp : ∀ q, f q = 1 ↔ q ∈ γ.rPlus) (ind : P → ℕ)
    (hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y)) :
    eulerCharacteristic γ.rPlus =
      eulerCharacteristic γ.rMinus + 2 * ∑ y ∈ h.finite_zero.toFinset, (-1) ^ ind y := by
  have hpull : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => h.isInteriorModel.pullField_neg v y
  have h₁ := (h.hasFiniteEuler_space γ.isSide_rMinus hm ind hind).eq
  have h₂ := (h.neg.hasFiniteEuler_space γ.isSide_rPlus (fun q => by rw [neg_inj]; exact hp q)
    (fun y => 3 - ind y) fun y hy => by
      rw [hpull] at hy ⊢
      exact (hind y (neg_eq_zero.1 hy)).neg).eq
  have hZ : h.neg.finite_zero.toFinset = h.finite_zero.toFinset := by
    ext y
    simp [hpull]
  have hsum : ∑ y ∈ h.finite_zero.toFinset, (-1 : ℤ) ^ (3 - ind y) =
      -∑ y ∈ h.finite_zero.toFinset, (-1 : ℤ) ^ ind y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hle := (hind y (h.finite_zero.mem_toFinset.1 hy)).1
    interval_cases ind y <;> norm_num
  rw [hZ, hsum] at h₂
  linarith

/-- In a balanced sutured manifold a pair from `R₋` to `R₊` whose zeros have index one or two has
as many of the one as of the other. -/
theorem IsEndPair.card_one_eq_card_two (h : IsEndPair ι v f) (hγ : γ.IsBalanced)
    (hm : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hp : ∀ q, f q = 1 ↔ q ∈ γ.rPlus)
    (hsaddle : ∀ y, pullField ι v y = 0 →
      Canon.IsLinearZero (pullField ι v) y 1 ∨ Canon.IsLinearZero (pullField ι v) y 2) :
    {y | Canon.IsLinearZero (pullField ι v) y 1}.ncard =
      {y | Canon.IsLinearZero (pullField ι v) y 2}.ncard := by
  classical
  let ind : P → ℕ := fun y => if Canon.IsLinearZero (pullField ι v) y 1 then 1 else 2
  have hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y) :=
    fun y hy => by
      simp only [ind]
      split_ifs with h1
      · exact h1
      · exact (hsaddle y hy).resolve_left h1
  have hχ := h.eulerCharacteristic_rPlus hm hp ind hind
  rw [hγ.2.1] at hχ
  have hset : ∀ k, k = 1 ∨ k = 2 → {y | Canon.IsLinearZero (pullField ι v) y k} =
      ↑(h.finite_zero.toFinset.filter fun y => ind y = k) := fun k hk => by
    ext y
    simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun hy => ?_, fun hy => hy.2 ▸ hind y hy.1⟩
    have hy0 : pullField ι v y = 0 := by
      obtain ⟨χ, hχ⟩ := hy.exists_chart
      exact (hχ.eq_zero_iff hχ.mem_source).2 rfl
    exact ⟨hy0, (hind y hy0).unique hy⟩
  rw [hset 1 (.inl rfl), hset 2 (.inr rfl), Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h2 : (h.finite_zero.toFinset.filter fun y => ind y = 2) =
      h.finite_zero.toFinset.filter fun y => ¬ ind y = 1 := Finset.filter_congr fun y _ => by
    simp only [ind]; split_ifs <;> simp
  rw [h2]
  rw [← Finset.sum_filter_add_sum_filter_not h.finite_zero.toFinset (fun y => ind y = 1),
    Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun y hy => by
      rw [(Finset.mem_filter.1 hy).2, pow_one],
    Finset.sum_congr (s₁ := h.finite_zero.toFinset.filter fun y => ¬ ind y = 1) rfl
      (g := fun _ => (1 : ℤ)) fun y hy => by
      have := (Finset.mem_filter.1 (h2 ▸ hy)).2
      rw [this]; norm_num] at hχ
  simp at hχ
  omega

end Sutured.EndFlow

end
