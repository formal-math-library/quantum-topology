/-
Colours of a plat read on paths of its exterior.
-/
import Canon.Lemmas.Braid.PlatExterior.Manifold
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.FundamentalGroup.CocyclePatch

/-!
# Colours on the exterior of the empty word

Colours of the places of a plat that are opposite on the two places of each pair give a cocycle on
the paths of the exterior of the empty word: it counts the crossings of the half planes that go up
from the cores of the tubes.  On a level map of a slice that carries cut page to the complement
of these half planes it is the lift of the colours applied to the value of the page.

## Main definitions

* `Braid.PlatExterior.sheetSet`: the complement of the half planes and the sheets around them.
* `Braid.PlatExterior.sheetColour`: the colours as functions on these sets.

## Main results

* `Braid.PlatExterior.exists_colourCocycle`: the cocycle.
* `Braid.PlatExterior.colourCocycle_map`: its values on level loops.
-/

noncomputable section

open Set Filter Topology MulOpposite

namespace Braid

namespace PlatExterior

open Straighten

variable {m r : ℕ} {N : Type*} [Group N]

/-- At `none` the complement of the half planes over the cores, at `some s` the sheet around one
of them. -/
def sheetSet (m r : ℕ) : Option (Fin m ⊕ Fin r) → Set (ℂ × ℝ)
  | none => {q | (∀ k : Fin m, ¬(q.1.re = k.val ∧ 0 ≤ q.1.im)) ∧
      ∀ i : Fin r, ¬(loopRadius m i q = 1 / 2 ∧ 0 ≤ q.1.im)}
  | some (.inl k) => {q | |q.1.re - k.val| < 1 / 4 ∧ 0 < q.1.im}
  | some (.inr i) => {q | |loopRadius m i q - 1 / 2| < 1 / 4 ∧ 0 < q.1.im}

/-- The colour of the side of a point with respect to a half plane.  A point of the half plane
counts as being to the right of it, so on the second leg of a pair as being outside. -/
def sheetColour (m r : ℕ) (c : ℕ → N) : Option (Fin m ⊕ Fin r) → ℂ × ℝ → Nᵐᵒᵖ
  | none, _ => 1
  | some (.inl k), q => op (if q.1.re < k.val then c k.val else 1)
  | some (.inr i), q => op (if 1 / 2 < loopRadius m i q ∨
      (loopRadius m i q = 1 / 2 ∧ pairCentre m i < q.1.re) then c (m + 2 * i.val) else 1)

/-- The distance from the core of a bent tube is continuous. -/
theorem continuous_loopRadius (i : ℕ) : Continuous (loopRadius m i) := by
  unfold loopRadius
  fun_prop

/-- The complements of the half planes and their neighbouring sheets are open. -/
theorem isOpen_sheetSet (s : Option (Fin m ⊕ Fin r)) : IsOpen (sheetSet m r s) := by
  have him : Continuous fun q : ℂ × ℝ => q.1.im := by fun_prop
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := by fun_prop
  rcases s with _ | k | i
  · have : sheetSet m r none = (⋂ k : Fin m, {q : ℂ × ℝ | q.1.re = (k.val : ℝ) ∧ 0 ≤ q.1.im}ᶜ) ∩
        ⋂ i : Fin r, {q : ℂ × ℝ | loopRadius m i q = 1 / 2 ∧ 0 ≤ q.1.im}ᶜ := by
      ext q
      simp [sheetSet]
    rw [this]
    exact (isOpen_iInter_of_finite fun k => ((isClosed_eq hre continuous_const).inter
      (isClosed_le continuous_const him)).isOpen_compl).inter (isOpen_iInter_of_finite fun i =>
        ((isClosed_eq (continuous_loopRadius _) continuous_const).inter
          (isClosed_le continuous_const him)).isOpen_compl)
  · exact (isOpen_lt (hre.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const him)
  · exact (isOpen_lt ((continuous_loopRadius _).sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_const him)

/-- The real part of a point of a sheet lies within `3 / 4` of the middle of its pair. -/
theorem abs_re_sub_pairCentre_lt {i : Fin r} {q : ℂ × ℝ}
    (hq : q ∈ sheetSet m r (some (.inr i))) : |q.1.re - pairCentre m i| < 3 / 4 := by
  have h : |q.1.re - pairCentre m i| ≤ loopRadius m i q :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith [(abs_lt.1 hq.1).2]

/-- The sheets are disjoint. -/
theorem sheetSet_disjoint {s t : Fin m ⊕ Fin r} (h : s ≠ t) {q : ℂ × ℝ}
    (hs : q ∈ sheetSet m r (some s)) : q ∉ sheetSet m r (some t) := by
  intro ht
  have key : ∀ {k : Fin m} {i : Fin r}, q ∈ sheetSet m r (some (.inl k)) →
      q ∉ sheetSet m r (some (.inr i)) := by
    intro k i hk hi
    have h1 := abs_lt.1 hk.1
    have h2 := abs_lt.1 (abs_re_sub_pairCentre_lt hi)
    have h3 : (k.val : ℝ) + 1 ≤ m := by exact_mod_cast k.isLt
    have h4 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    simp only [pairCentre] at h2
    linarith
  rcases s with k | i <;> rcases t with k' | i'
  · have h1 := abs_lt.1 hs.1
    have h2 := abs_lt.1 ht.1
    rcases lt_or_gt_of_ne (fun e : k.val = k'.val => h (congrArg Sum.inl (Fin.ext e))) with g | g
    · linarith [(by exact_mod_cast g : (k.val : ℝ) + 1 ≤ k'.val)]
    · linarith [(by exact_mod_cast g : (k'.val : ℝ) + 1 ≤ k.val)]
  · exact key hs ht
  · exact key ht hs
  · have h1 := abs_lt.1 (abs_re_sub_pairCentre_lt hs)
    have h2 := abs_lt.1 (abs_re_sub_pairCentre_lt ht)
    simp only [pairCentre] at h1 h2
    rcases lt_or_gt_of_ne (fun e : i.val = i'.val => h (congrArg Sum.inr (Fin.ext e))) with g | g
    · linarith [(by exact_mod_cast g : (i.val : ℝ) + 1 ≤ i'.val)]
    · linarith [(by exact_mod_cast g : (i'.val : ℝ) + 1 ≤ i.val)]

/-- The sets cover the exterior of the empty word. -/
theorem straight_subset_iUnion_sheetSet : straight m r ⊆ ⋃ s, sheetSet m r s := by
  intro q hq
  rw [mem_iUnion]
  by_cases h : q ∈ sheetSet m r none
  · exact ⟨none, h⟩
  · simp only [sheetSet, mem_ofPred_eq, not_and_or, not_forall] at h
    simp only [← not_and_or, not_not] at h
    rcases h with ⟨k, hre, him⟩ | ⟨i, hrad, him⟩
    · refine ⟨some (.inl k), by rw [hre, sub_self, abs_zero]; norm_num, lt_of_le_of_ne him fun h0 => ?_⟩
      have h1 := hq.2.2.1 k
      rw [show q.1 - (k.val : ℂ) = 0 from Complex.ext (by simp [hre]) (by simp [← h0]),
        norm_zero] at h1
      norm_num at h1
    · refine ⟨some (.inr i), by rw [hrad, sub_self, abs_zero]; norm_num,
        lt_of_le_of_ne him fun h0 => ?_⟩
      have h1 := hq.2.2.2 i
      rw [loopFun, hrad, ← h0] at h1
      norm_num at h1

/-- The quotient of two colour functions is locally constant. -/
theorem sheetColour_locallyConstant (c : ℕ → N) (s t : Option (Fin m ⊕ Fin r)) {q : ℂ × ℝ}
    (hq : q ∈ sheetSet m r s ∩ sheetSet m r t) :
    ∀ᶠ y in 𝓝 q, sheetColour m r c t y * (sheetColour m r c s y)⁻¹ =
      sheetColour m r c t q * (sheetColour m r c s q)⁻¹ := by
  have key : ∀ u : Fin m ⊕ Fin r, q ∈ sheetSet m r none → q ∈ sheetSet m r (some u) →
      ∀ᶠ y in 𝓝 q, sheetColour m r c (some u) y = sheetColour m r c (some u) q := by
    intro u h0 hu
    rcases u with k | i
    · have hne : q.1.re ≠ k.val := fun e => h0.1 k ⟨e, hu.2.le⟩
      have hc : Continuous fun y : ℂ × ℝ => y.1.re := by fun_prop
      rcases hne.lt_or_gt with g | g
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds g)] with y hy
        simp [sheetColour, g, hy]
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds g)] with y hy
        simp [sheetColour, not_lt.2 g.le, not_lt.2 hy.le]
    · have hne : loopRadius m i q ≠ 1 / 2 := fun e => h0.2 i ⟨e, hu.2.le⟩
      have hc := continuous_loopRadius (m := m) i.val
      rcases hne.lt_or_gt with g | g
      · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds g)] with y hy
        rw [sheetColour, sheetColour, if_neg (not_or.2 ⟨not_lt.2 g.le, fun e => g.ne e.1⟩),
          if_neg (not_or.2 ⟨not_lt.2 hy.le, fun e => hy.ne e.1⟩)]
      · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds g)] with y hy
        rw [sheetColour, sheetColour, if_pos (Or.inl g), if_pos (Or.inl hy)]
  rcases s with _ | s <;> rcases t with _ | t
  · exact Eventually.of_forall fun y => by simp [sheetColour]
  · filter_upwards [key t hq.1 hq.2] with y hy
    rw [hy]
    rfl
  · filter_upwards [key s hq.2 hq.1] with y hy
    rw [hy]
    rfl
  · rcases eq_or_ne s t with rfl | h
    · exact Eventually.of_forall fun y => by rw [mul_inv_cancel, mul_inv_cancel]
    · exact absurd hq.2 (sheetSet_disjoint h hq.1)

/-- The cocycle of colours on the exterior of the empty word. -/
theorem exists_colourCocycle (m r : ℕ) (c : ℕ → N) :
    ∃ Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ, VanKampen.IsCocycleOn (straight m r) Ψ ∧
      ∀ s {a b : ℂ × ℝ} (p : Path a b), (∀ t, p t ∈ sheetSet m r s) →
        Ψ _ _ p = (sheetColour m r c s a)⁻¹ * sheetColour m r c s b := by
  obtain ⟨Ψ, hΨ, hΨs⟩ := VanKampen.exists_isCocycleOn_iUnion (U := sheetSet m r) isOpen_sheetSet
    (sheetColour m r c) fun s t q hq => sheetColour_locallyConstant c s t hq
  exact ⟨Ψ, hΨ.mono straight_subset_iUnion_sheetSet, hΨs⟩

/-- The value on a loop pushed from a slice by a map that carries the cut page to the complement
of the half planes and each sheet into a sheet with the same colours. -/
theorem colourCocycle_map {n : ℕ} {c : ℕ → N} {Ψ : ∀ a b : ℂ × ℝ, Path a b → Nᵐᵒᵖ}
    (hΨ : VanKampen.IsCocycleOn (straight m r) Ψ)
    (hΨs : ∀ s {a b : ℂ × ℝ} (p : Path a b), (∀ t, p t ∈ sheetSet m r s) →
      Ψ _ _ p = (sheetColour m r c s a)⁻¹ * sheetColour m r c s b)
    {P : ∀ a b : ℂ, Path a b → (FreeGroup (Fin n))ᵐᵒᵖ}
    (hM : ∀ {a b d : ℂ} (p : Path a b) (q : Path b d), (∀ t, p t ∈ page n) →
      (∀ t, q t ∈ page n) → P _ _ (p.trans q) = P _ _ p * P _ _ q)
    (hH : ∀ {a b : ℂ} (p q : Path a b) (hp : ∀ t, p t ∈ page n) (hq : ∀ t, q t ∈ page n),
      (p.subtypeMk hp).Homotopic (q.subtypeMk hq) → P _ _ p = P _ _ q)
    (hC : ∀ {a b : ℂ} (p : Path a b), (∀ t, p t ∈ pageCut n) → P _ _ p = 1)
    (hS : ∀ (k : Fin n) {a b : ℂ} (p : Path a b), (∀ t, p t ∈ sheet n k) →
      P _ _ p = op (side k b * (side k a)⁻¹))
    (c' : Fin n → N) (σ : C(ℂ, ℂ × ℝ)) (hσ : MapsTo σ (slice n) (straight m r))
    (hcut : MapsTo σ (slice n ∩ pageCut n) (sheetSet m r none))
    (hsheet : ∀ k : Fin n, ∃ s K, MapsTo σ (slice n ∩ sheet n k) (sheetSet m r s) ∧
      ∀ z ∈ slice n ∩ sheet n k,
        sheetColour m r c s (σ z) = op (FreeGroup.lift c' (side k z) * K))
    {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ slice n) :
    Ψ _ _ (p.map σ.continuous) = op (FreeGroup.lift c' (P _ _ p).unop) := by
  have hsub : slice n ⊆ page n := fun z hz => ⟨by linarith [hz.1.1.2], fun k e => by
    have h := hz.2 k
    rw [e, sub_self, norm_zero] at h
    norm_num at h⟩
  let W : Option (Fin n) → Set ℂ := fun o => o.elim (pageCut n) (sheet n)
  have hW : ∀ o, IsOpen (W o) := by
    intro o
    rcases o with _ | k
    · have : W none = {z : ℂ | z.re < (n : ℝ)} ∩ ⋂ k : Fin n, {z : ℂ | z.re = (k.val : ℝ) ∧ 0 ≤ z.im}ᶜ := by
        ext z
        simp [W, pageCut]
      rw [this]
      exact (isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_iInter_of_finite
        fun k => ((isClosed_eq Complex.continuous_re continuous_const).inter
          (isClosed_le continuous_const Complex.continuous_im)).isOpen_compl)
    · exact (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)
  refine VanKampen.IsCocycleOn.eq_of_forall_mem (U := slice n)
    (Ψ := fun a b (q : Path a b) => Ψ _ _ (q.map σ.continuous))
    (Φ := fun a b (q : Path a b) => op (FreeGroup.lift c' (P _ _ q).unop)) hW
    ⟨fun {a b d} q q' hq hq' => ?_, fun {a b} q q' hq hq' h => ?_⟩
    ⟨fun {a b d} q q' hq hq' => ?_, fun {a b} q q' hq hq' h => ?_⟩ (fun z hz => ?_)
    (fun o {a b} q hq hqW => ?_) p hp
  · simp only [Path.map_trans]
    exact hΨ.1 _ _ (fun t => hσ (hq t)) fun t => hσ (hq' t)
  · refine hΨ.2 _ _ (fun t => hσ (hq t)) (fun t => hσ (hq' t)) ?_
    exact Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
      (h.map ⟨fun z : slice n => (⟨σ z.1, hσ z.2⟩ : straight m r), by fun_prop⟩)
  · simp only
    rw [hM q q' (fun t => hsub (hq t)) fun t => hsub (hq' t), unop_mul, map_mul, op_mul]
  · simp only
    rw [hH q q' (fun t => hsub (hq t)) (fun t => hsub (hq' t))
      (Path.Homotopic.of_forall_eq (fun t => rfl) (fun t => rfl)
        (h.map ⟨inclusion hsub, continuous_inclusion hsub⟩))]
  · rw [mem_iUnion]
    by_cases h : z ∈ pageCut n
    · exact ⟨none, h⟩
    · simp only [pageCut, mem_ofPred_eq, (hsub hz).1, true_and, not_forall, not_not] at h
      obtain ⟨k, hre, him⟩ := h
      refine ⟨some k, by rw [hre, sub_self, abs_zero]; norm_num, lt_of_le_of_ne him fun h0 => ?_⟩
      exact (hsub hz).2 k (Complex.ext (by simp [hre]) (by simp [← h0]))
  · rcases o with _ | k
    · rw [hΨs none _ fun t => hcut ⟨hq t, hqW t⟩, hC q hqW]
      simp [sheetColour]
    · obtain ⟨s, K, hs, hcol⟩ := hsheet k
      rw [hΨs s _ fun t => hs ⟨hq t, hqW t⟩, hS k q hqW]
      have ha := hcol a ⟨by simpa using hq 0, by simpa [W] using hqW 0⟩
      have hb := hcol b ⟨by simpa using hq 1, by simpa [W] using hqW 1⟩
      rw [ha, hb, ← op_inv, ← op_mul]
      simp [map_mul, map_inv, mul_assoc]

end PlatExterior

end Braid
