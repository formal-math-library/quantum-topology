/-
The saddles above a regular middle level are counted by Euler characteristics.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.SaddleCount
import Canon.Lemmas.SingularHomology.FiniteIntersection

/-!
# The saddle count above a middle level

For a pair from `R₋` to `R₊` without zeros at height zero the band about the zero level deforms
onto that level along the orbits.  Inclusion–exclusion for the two sides then gives
`χ(R₊) = χ(f⁻¹ 0) + 2 Σ (-1)^index` over the zeros above it.  So if the level has the larger
Euler characteristic and all zeros are saddles, more of those above it have index one than two.

## Main results

* `Flow.Increases.deformsTo_level`: a band without fixed points deforms onto a level in it.
* `Sutured.EndFlow.IsEndPair.eulerCharacteristic_level`: the count above the level.
* `Sutured.EndFlow.IsEndPair.card_two_lt_card_one`: the strict inequality.
-/

open scoped Manifold ContDiff Topology
open Set Filter HandleCalculus AlgebraicTopology

noncomputable section

namespace Flow

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {φ : Flow ℝ X} {f : X → ℝ}

/-- A band without fixed points deforms along the orbits onto each level inside it. -/
theorem Increases.deformsTo_level (hφ : Increases φ f) (hf : Continuous f) {a b c : ℝ}
    (hc : c ∈ Ioo a b) (hfix : ∀ z, (∀ t, φ t z = z) → f z ∉ Icc a b) :
    DeformsTo {x | f x ∈ Ioo a b} {x | f x = c} := by
  have hrev : Increases φ.reverse fun x => -f x := fun x => (hφ x).imp
    (fun h t => by simpa using h (-t)) fun h s t hst => neg_lt_neg (h (neg_lt_neg hst))
  have hK : IsCompact (f ⁻¹' Icc a b) := (isClosed_Icc.preimage hf).isCompact
  set S : Set X := {x | f x ∈ Ioo a b}
  have hmono : ∀ x : S, StrictMono fun t => f (φ t x) := fun x =>
    (hφ x).resolve_left fun h => hfix x h (Ioo_subset_Icc_self x.2)
  have hex : ∀ x : S, ∃ τ, f (φ τ x) = c := fun x => by
    have hc' : Continuous fun t => f (φ t x) := by fun_prop
    obtain ⟨s, hs, hs'⟩ := hφ.exists_flow_notMem hf hK (fun z hz h => hfix z h hz) (x : X)
    obtain ⟨t, ht, ht'⟩ := hrev.exists_flow_notMem hf.neg hK
      (fun z hz h => hfix z (fun t => by simpa using h (-t)) hz) (x : X)
    have h0 : f (φ (-s) x) ≤ f x := hφ.le_self (by linarith) x
    have h1 : f x ≤ f (φ t x) := by
      simpa using neg_le_neg (hrev.le_self (show -t ≤ 0 by linarith) x)
    have hs'' : f (φ (-s) x) < a := not_le.1 fun h => hs' ⟨h, h0.trans x.2.2.le⟩
    have ht'' : b < f (φ t x) := not_le.1 fun h => ht' (by
      simpa using (show f (φ t x) ∈ Icc a b from ⟨x.2.1.le.trans h1, h⟩))
    exact mem_range_of_exists_le_of_exists_ge hc' ⟨-s, hs''.le.trans hc.1.le⟩
      ⟨t, hc.2.le.trans ht''.le⟩
  choose τ hτ using hex
  have hτc : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · have hcont : Continuous fun y : S => f (φ r (y : X)) := by fun_prop
      filter_upwards [(isOpen_Iio.preimage hcont).mem_nhds
        (show f (φ r x) < c from hτ x ▸ hmono x hr)] with y hy
      exact (hmono y).lt_iff_lt.1 (hy.trans_eq (hτ y).symm)
    · have hcont : Continuous fun y : S => f (φ r (y : X)) := by fun_prop
      filter_upwards [(isOpen_Ioi.preimage hcont).mem_nhds
        (show c < f (φ r x) from hτ x ▸ hmono x hr)] with y hy
      exact (hmono y).lt_iff_lt.1 ((hτ y).trans_lt hy)
  have hstay : ∀ (x : S) (s : unitInterval), φ ((s : ℝ) * τ x) x ∈ S := fun x s => by
    have h0 : f (φ 0 x) = f x := by simp
    have hs := s.2
    rcases le_total (τ x) 0 with h | h
    · have l1 := (hmono x).monotone (show τ x ≤ (s : ℝ) * τ x by nlinarith [hs.2])
      have l2 := (hmono x).monotone (show (s : ℝ) * τ x ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos hs.1 h)
      exact ⟨hc.1.trans_le ((hτ x).symm.trans_le l1), (l2.trans_eq h0).trans_lt x.2.2⟩
    · have l1 := (hmono x).monotone (show 0 ≤ (s : ℝ) * τ x from mul_nonneg hs.1 h)
      have l2 := (hmono x).monotone (show (s : ℝ) * τ x ≤ τ x by nlinarith [hs.2])
      exact ⟨x.2.1.trans_le (h0.symm.trans_le l1), (l2.trans_eq (hτ x)).trans_lt hc.2⟩
  refine ⟨fun x hx => show f x ∈ Ioo a b from (show f x = c from hx).symm ▸ hc,
    ⟨fun p => ⟨φ ((p.2 : ℝ) * τ p.1) p.1, hstay p.1 p.2⟩,
      Continuous.subtype_mk (by fun_prop) _⟩,
    fun x => Subtype.ext (by simp), fun x => ?_, fun x hx t => Subtype.ext ?_⟩
  · show f (φ (((1 : unitInterval) : ℝ) * τ x) x) = c
    rw [Set.Icc.coe_one, one_mul, hτ x]
  · have h0 : τ x = 0 := (hmono x).injective (by simp [hτ x, show f x = c from hx])
    simp [h0]

end Flow

namespace Sutured.EndFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace IsEndPair

/-- **The count above a level.** `χ(R₊) = χ(f⁻¹ 0) + 2 Σ (-1)^index` over the zeros of positive
height, if none has height zero. -/
theorem eulerCharacteristic_level (h : IsEndPair ι v f)
    (hm : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hp : ∀ q, f q = 1 ↔ q ∈ γ.rPlus) (ind : P → ℕ)
    (hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y))
    (hne : ∀ y, pullField ι v y = 0 → f (ι y) ≠ 0) :
    eulerCharacteristic γ.rPlus = eulerCharacteristic {q | f q = 0} +
      2 * ∑ y ∈ h.finite_zero.toFinset.filter (fun y => 0 < f (ι y)), (-1) ^ ind y := by
  classical
  obtain ⟨Θ, φ, hF⟩ := h.exists_isPairFlow
  have hinc : Θ.Increases f := fun q => (em (v q = 0)).imp (hF.eq_self h) (hF.strictMono_height h)
  have hf : Continuous f := h.contMDiff_height.continuous
  have hι := h.isInteriorModel
  have hn : pullField ι (fun q => -v q) = fun y => -pullField ι v y :=
    funext fun y => hι.pullField_neg v y
  -- a band without zeros
  obtain ⟨l, hl, hlle⟩ := ((insert (1 : ℝ) (h.finite_zero.toFinset.image fun y => |f (ι y)|)
    ).finite_toSet.isCompact).exists_forall_le' (f := fun x : ℝ => x) continuousOn_id (a := 0)
      fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact one_pos
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
          exact _root_.abs_pos.2 (hne y (h.finite_zero.mem_toFinset.1 hy))
  have hl1 : l ≤ 1 := hlle 1 (Finset.mem_insert_self _ _)
  obtain ⟨ε, hε, hεl⟩ := exists_between hl
  have hband : ∀ z, (∀ t, Θ t z = z) → f z ∉ Icc (-ε) ε := fun z hz hzf => by
    have hv : v z = 0 := by_contra fun hv => by
      have := hF.strictMono_height h hv (show (0 : ℝ) < 1 from one_pos)
      simp [hz] at this
    obtain ⟨y, rfl, hy⟩ := h.exists_of_eq_zero hv
      ((_root_.abs_le.2 hzf).trans_lt (hεl.trans_le hl1)).ne
    have := hlle _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (h.finite_zero.mem_toFinset.2 hy)))
    linarith [_root_.abs_le.2 hzf]
  -- the two sides
  have hzero : h.neg.finite_zero.toFinset = h.finite_zero.toFinset := by
    ext y
    simp [hn]
  have hlo := h.hasFiniteEuler_height γ.isSide_rMinus hm ind hind (c := 0)
    ⟨by norm_num, one_pos⟩ hne
  have hhi := h.neg.hasFiniteEuler_height γ.isSide_rPlus (fun q => by rw [neg_inj]; exact hp q)
    (fun y => 3 - ind y) (fun y hy => by
      rw [hn] at hy ⊢
      exact (hind y (neg_eq_zero.1 hy)).neg) (c := 0) ⟨by norm_num, one_pos⟩ fun y hy => by
      rw [hn] at hy
      simpa using hne y (neg_eq_zero.1 hy)
  have hM := h.hasFiniteEuler_space γ.isSide_rMinus hm ind hind
  rw [hzero] at hhi
  simp only [neg_lt_zero] at hhi
  -- their thickenings and the band
  have hU : DeformsTo {q | f q < ε} {q | f q ≤ 0} := by
    refine hinc.deformsTo_sublevel hf (fun q hq => (show f q ≤ 0 from hq).trans_lt hε)
      (fun q hq t ht => (hinc.le_self (by linarith) q).trans_lt hq) fun q hq h0 => ?_
    obtain ⟨t, ht, hout⟩ := hinc.exists_flow_notMem hf ((isClosed_Icc.preimage hf).isCompact)
      (fun z hz hfixed => hband z hfixed hz) q
    refine ⟨t, ht, ?_⟩
    have h1 : f (Θ (-t) q) < -ε := not_le.1 fun h1 =>
      hout ⟨h1, (hinc.le_self (by linarith) q).trans (show f q < ε from hq).le⟩
    linarith
  have hrev : Θ.reverse.Increases fun q => -f q := fun q => (hinc q).imp
    (fun h t => by simpa using h (-t)) fun h s t hst => neg_lt_neg (h (neg_lt_neg hst))
  have hV : DeformsTo {q | -ε < f q} {q | -f q ≤ 0} := by
    refine hrev.deformsTo_sublevel hf.neg
      (fun q hq => show -ε < f q by have : -f q ≤ 0 := hq; linarith)
      (fun q hq t ht => by
        have := hrev.le_self (show -t ≤ 0 by linarith) q
        show -ε < f (Θ.reverse (-t) q)
        linarith [show -ε < f q from hq])
      fun q hq h0 => ?_
    obtain ⟨t, ht, hout⟩ := hrev.exists_flow_notMem hf.neg
      ((isClosed_Icc.preimage hf).isCompact)
      (fun z hz hfixed => hband z (fun t => by simpa using hfixed (-t)) hz) q
    refine ⟨t, ht, ?_⟩
    have h2 := hrev.le_self (show -t ≤ 0 by linarith) q
    have h1 : ε < f (Θ.reverse (-t) q) := not_le.1 fun h1 =>
      hout ⟨by linarith [show -ε < f q from hq], h1⟩
    linarith
  have hW := hinc.deformsTo_level hf (c := 0) ⟨neg_lt_zero.2 hε, hε⟩ hband
  have hVo : IsOpen {q | -ε < f q} := isOpen_lt continuous_const hf
  have hUV : {q | f q < ε} ∪ {q | -ε < f q} = univ :=
    eq_univ_of_forall fun q => (lt_or_ge (f q) ε).imp id fun hq => show -ε < f q by linarith
  have hUo := isOpen_lt hf (continuous_const (y := ε))
  obtain ⟨N₁, hN₁, -⟩ := hU.hasFiniteEuler hlo
  obtain ⟨N₂, hN₂, -⟩ := hV.hasFiniteEuler hhi
  obtain ⟨N₃, hN₃, hMe⟩ := hM
  have hI := IsHomologyFinite.inter_of_cover
    (by rw [hUo.interior_eq, hVo.interior_eq, hUV])
    (hN₃.mono ((le_max_right N₂ N₃).trans (le_max_right N₁ _)))
    (hN₁.mono (le_max_left N₁ (max N₂ N₃)))
    (hN₂.mono ((le_max_left N₂ N₃).trans (le_max_right N₁ _)))
  obtain ⟨hsub, H, h0, h1, hfix⟩ := hW
  let eW := homotopyEquivOfDeformation hsub H h0 h1 hfix
  let eI : ↥({q | f q < ε} ∩ {q | -ε < f q}) ≃ₜ {q | f q ∈ Ioo (-ε) ε} :=
    Homeomorph.setCongr (Set.ext fun q => and_comm)
  have hzero₀ : HasFiniteEuler {q | f q = 0} (eulerCharacteristic {q | f q = 0}) :=
    ⟨_, (hI.of_homeomorph eI).of_homotopyEquiv eW, rfl⟩
  have hcover := HasFiniteEuler.of_cover hUo hVo hUV
    (hU.hasFiniteEuler hlo) (hV.hasFiniteEuler hhi)
    ((hzero₀.of_homotopyEquiv eW.symm).of_homeomorph eI)
  have heq := hcover.eq.symm.trans hMe
  have hsplit := Finset.sum_filter_add_sum_filter_not h.finite_zero.toFinset
    (fun y => f (ι y) < 0) fun y => (-1 : ℤ) ^ ind y
  rw [Finset.filter_congr (q := fun y => 0 < f (ι y)) fun y hy => not_lt.trans
    ⟨fun h0 => h0.lt_of_ne (hne y (h.finite_zero.mem_toFinset.1 hy)).symm, le_of_lt⟩] at hsplit
  have hsum : ∑ y ∈ h.finite_zero.toFinset.filter (fun y => 0 < f (ι y)), (-1 : ℤ) ^ (3 - ind y) =
      -∑ y ∈ h.finite_zero.toFinset.filter (fun y => 0 < f (ι y)), (-1 : ℤ) ^ ind y := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hle := (hind y (h.finite_zero.mem_toFinset.1 (Finset.mem_filter.1 hy).1)).1
    interval_cases ind y <;> norm_num
  rw [hsum] at heq
  linarith

/-- If all zeros are saddles, none at height zero, and the zero level has a larger Euler
characteristic than `R₊`, then more saddles above it have index one than two. -/
theorem card_two_lt_card_one (h : IsEndPair ι v f)
    (hm : ∀ q, f q = -1 ↔ q ∈ γ.rMinus) (hp : ∀ q, f q = 1 ↔ q ∈ γ.rPlus)
    (hsaddle : ∀ y, pullField ι v y = 0 →
      Canon.IsLinearZero (pullField ι v) y 1 ∨ Canon.IsLinearZero (pullField ι v) y 2)
    (hne : ∀ y, pullField ι v y = 0 → f (ι y) ≠ 0)
    (hχ : eulerCharacteristic γ.rPlus < eulerCharacteristic {q | f q = 0}) :
    {y | Canon.IsLinearZero (pullField ι v) y 2 ∧ 0 < f (ι y)}.ncard <
      {y | Canon.IsLinearZero (pullField ι v) y 1 ∧ 0 < f (ι y)}.ncard := by
  classical
  let ind : P → ℕ := fun y => if Canon.IsLinearZero (pullField ι v) y 1 then 1 else 2
  have hind : ∀ y, pullField ι v y = 0 → Canon.IsLinearZero (pullField ι v) y (ind y) :=
    fun y hy => by
      simp only [ind]
      split_ifs with h1
      · exact h1
      · exact (hsaddle y hy).resolve_left h1
  have heq := h.eulerCharacteristic_level hm hp ind hind hne
  set s := h.finite_zero.toFinset.filter fun y => 0 < f (ι y) with hs
  have hset : ∀ k, {y | Canon.IsLinearZero (pullField ι v) y k ∧ 0 < f (ι y)} =
      ↑(s.filter fun y => ind y = k) := fun k => by
    ext y
    simp only [hs, Finset.coe_filter, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    refine ⟨fun hy => ?_, fun hy => ⟨hy.2 ▸ hind y hy.1.1, hy.1.2⟩⟩
    have hy0 : pullField ι v y = 0 := by
      obtain ⟨χ, hχ⟩ := hy.1.exists_chart
      exact (hχ.eq_zero_iff hχ.mem_source).2 rfl
    exact ⟨⟨hy0, hy.2⟩, (hind y hy0).unique hy.1⟩
  rw [hset 1, hset 2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  have h2 : (s.filter fun y => ind y = 2) = s.filter fun y => ¬ ind y = 1 :=
    Finset.filter_congr fun y _ => by simp only [ind]; split_ifs <;> simp
  rw [h2]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun y => ind y = 1),
    Finset.sum_congr rfl (g := fun _ => (-1 : ℤ)) fun y hy => by
      rw [(Finset.mem_filter.1 hy).2, pow_one],
    Finset.sum_congr (s₁ := s.filter fun y => ¬ ind y = 1) rfl
      (g := fun _ => (1 : ℤ)) fun y hy => by
      have := (Finset.mem_filter.1 (h2 ▸ hy)).2
      rw [this]; norm_num] at heq
  simp at heq
  omega

end IsEndPair

end Sutured.EndFlow

end
