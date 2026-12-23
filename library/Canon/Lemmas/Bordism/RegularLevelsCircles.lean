/-
Regular levels of a connected Morse surface between two circles.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.RegularLevels

/-!
# Regular levels of a connected Morse surface between two circles

Let `f` be a normalised Morse function with distinct critical values on a connected
two-dimensional bordism from the circle to the circle.  The levels of a slicing of `f`, with the
two ends moved slightly inside, cut the surface into slabs with at most one critical point each;
the signed count of the critical points is minus twice the genus, and the circles of the levels
are joined through the slabs, as those of the slicing are.

## Main results

* `BordismB.IsMorseOn.exists_regular_levels_of_circles`: these levels.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- **The levels near the incoming circle.**  For every level `c ≥ 0` close to `0` the level set
of `c` is connected and not empty, and every point of it is joined to a point of the boundary
circle inside `f⁻¹ [0, c]`. -/
theorem IsMorseOn.exists_forall_isPreconnected_level_zero {N : ClosedOrientedManifold 1}
    {W : BordismB circle N} {f : W.carrier → ℝ} (hf : IsMorseOn W f 0 1) :
    ∃ ε > 0, ∀ c, 0 ≤ c → c < ε → IsPreconnected (f ⁻¹' {c}) ∧ (f ⁻¹' {c}).Nonempty ∧
      ∀ x, f x = c → ∃ y, f y = 0 ∧ y ∈ connectedComponentIn (f ⁻¹' Icc 0 c) x := by
  obtain ⟨ε, hε, h⟩ := hf.reverse.exists_forall_isPreconnected_level
  refine ⟨ε, hε, fun c hc hcε => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := h (1 - c) (by linarith) (by linarith)
  have e1 : ((fun x => 0 + 1 - f x) ⁻¹' {1 - c} : Set W.carrier) = f ⁻¹' {c} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, zero_add]
    constructor <;> intro h' <;> linarith
  have e2 : ((fun x => 0 + 1 - f x) ⁻¹' Icc (1 - c) 1 : Set W.carrier) = f ⁻¹' Icc 0 c := by
    ext x
    simp only [mem_preimage, zero_add]
    constructor <;> rintro ⟨h', h''⟩ <;> constructor <;> linarith
  refine ⟨e1 ▸ h1, e1 ▸ h2, fun x hx => ?_⟩
  obtain ⟨y, hy, hy'⟩ := h3 x (by rw [hx]; ring)
  exact ⟨y, by linarith, e2 ▸ hy'⟩

open Classical in
/-- **Regular levels of a connected Morse surface between two circles.**  Let `f` be a normalised
Morse function with distinct critical values on a connected bordism `W` from the circle to the
circle.  For every `δ > 0` there are levels `t 0 < ⋯ < t N`, the first below `δ` and the last
above `1 - δ`, which stay away from the critical values and from the ends by some `η > 0`, such
that each slab has one critical point `z i` or none, the signed count of the critical points is
minus twice the genus of `W`, and the circles of the levels are joined through the slabs, as in
`BordismB.IsMorseOn.exists_regular_levels`. -/
theorem IsMorseOn.exists_regular_levels_of_circles {W : BordismB circle circle}
    {f : W.carrier → ℝ} (hf : IsMorseOn W f 0 1) (hinj : InjOn f (criticalSet W f))
    [ConnectedSpace W.carrier] (x₀ : W.carrier) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (z : Fin N → W.carrier) (η : ℝ),
      StrictMono t ∧ 0 < η ∧ 0 < t 0 - η ∧ t 0 < δ ∧ 1 - δ < t (Fin.last N) ∧
      t (Fin.last N) + η < 1 ∧
      (∀ j, ∀ x ∈ criticalSet W f, f x ∉ Icc (t j - η) (t j + η)) ∧
      (∀ i : Fin N,
        (z i ∈ criticalSet W f ∧ f (z i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
          ∀ x ∈ criticalSet W f, f x ∈ Icc (t i.castSucc) (t i.succ) → x = z i) ∨
        (z i ∉ criticalSet W f ∧
          ∀ x ∈ criticalSet W f, f x ∉ Icc (t i.castSucc) (t i.succ))) ∧
      (∑ i : Fin N, (if z i ∈ criticalSet W f then
          (if Manifold.morseIndexB (𝓡∂ 2) f (z i) = 1 then (-1 : ℤ) else 1) else 0) =
        -2 * (genus W (ConnectedComponents.mk x₀) : ℤ)) ∧
      ∀ (n : Fin (N + 1) → ℕ) (C : ∀ j, Fin (n j) → Set W.carrier),
        (∀ j, Function.Injective (C j)) →
        (∀ j, Set.range (C j) =
          {A | ∃ x, f x = t j ∧ A = connectedComponentIn (f ⁻¹' {t j}) x}) →
        ∀ R : ∀ i : Fin N, Fin (n i.castSucc) → Fin (n i.succ) → Prop,
          (∀ i a b, R i a b → ∃ x ∈ C i.castSucc a, ∃ y ∈ C i.succ b,
            y ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x) →
          (∀ i a, (∃ b, R i a b) ∨ (z i ∈ criticalSet W f ∧
            Manifold.morseIndexB (𝓡∂ 2) f (z i) = 2 ∧ ∃ x ∈ C i.castSucc a,
              z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) x)) →
          (∀ i b, (∃ a, R i a b) ∨ (z i ∈ criticalSet W f ∧
            Manifold.morseIndexB (𝓡∂ 2) f (z i) = 0 ∧ ∃ y ∈ C i.succ b,
              z i ∈ connectedComponentIn (f ⁻¹' Icc (t i.castSucc) (t i.succ)) y)) →
          ∀ S : ∀ j, Fin (n j) → Bool,
            (∀ (i : Fin N) a b, R i a b → S i.castSucc a = S i.succ b) →
            ∀ j a j' a', S j a = S j' a' := by
  obtain ⟨F, rfl⟩ := hf.exists_adaptedMorseFunction hinj
  have hfin : Finite (ConnectedComponents circle.carrier) :=
    Nat.finite_of_card_ne_zero (by rw [card_connectedComponents_circle]; exact one_ne_zero)
  obtain ⟨s⟩ := F.nonempty_slicing
    (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
    (Finite.equivFinOfCardEq card_connectedComponents_circle).symm
  have hm : 0 < s.slabs := s.slabs_pos
  have hmono := s.strictMono_level
  have hlast : Fin.last s.slabs ≠ 0 := fun h => by
    have := congrArg Fin.val h
    simp at this
    omega
  -- the critical point of each slab
  obtain ⟨ybd, hybd⟩ : ∃ ybd : W.carrier, F.toFun ybd = 1 :=
    ⟨W.outCollar (halfLineMk 0, (1 : Circle)), hf.apply_outCollar_zero _⟩
  have hybdc : ybd ∉ criticalSet W F.toFun := fun h => by
    have := (F.apply_mem_Ioo_of_isCriticalPoint h).2
    rw [hybd] at this
    exact lt_irrefl _ this
  have hex : ∀ i : Fin s.slabs, ∃ x : W.carrier,
      (x ∈ criticalSet W F.toFun ∧ F.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
        ∀ y ∈ criticalSet W F.toFun, y ∈ s.slab i → y = x) ∨
      (x ∉ criticalSet W F.toFun ∧ ∀ y, y ∉ criticalSet W F.toFun) := by
    intro i
    rcases s.existsUnique_critical i with ⟨x, ⟨hx, hxI⟩, -⟩ | ⟨-, hno⟩
    · exact ⟨x, Or.inl ⟨hx, hxI, fun y hy hys =>
        s.eq_of_isCriticalPoint_of_mem_slab i hy hx hys (Ioo_subset_Icc_self hxI)⟩⟩
    · exact ⟨ybd, Or.inr ⟨hybdc, hno⟩⟩
  choose z hz using hex
  -- the distance of the critical values from the ends
  obtain ⟨r, hr, hrc⟩ : ∃ r > 0, ∀ x ∈ criticalSet W F.toFun,
      r < F.toFun x ∧ F.toFun x < 1 - r := by
    have hfinc := hf.finite_criticalSet.to_subtype
    have := Fintype.ofFinite (criticalSet W F.toFun)
    obtain ⟨r, hr, hr'⟩ := NormalBand.exists_pos_forall_le
      (fun x : criticalSet W F.toFun => min (F.toFun x) (1 - F.toFun x)) fun x =>
        lt_min (F.apply_mem_Ioo_of_isCriticalPoint x.2).1
          (sub_pos.2 (F.apply_mem_Ioo_of_isCriticalPoint x.2).2)
    refine ⟨r / 2, half_pos hr, fun x hx => ?_⟩
    have h1 := hr' ⟨x, hx⟩
    have h2 := min_le_left (F.toFun x) (1 - F.toFun x)
    have h3 := min_le_right (F.toFun x) (1 - F.toFun x)
    constructor <;> linarith
  obtain ⟨ε₀, hε₀, hlow⟩ := hf.exists_forall_isPreconnected_level_zero
  obtain ⟨ε₁, hε₁, hhigh⟩ := hf.exists_forall_isPreconnected_level
  obtain ⟨l₀, hl₀, hl₀'⟩ : ∃ l₀ > 0, ∀ j : Fin (s.slabs + 1),
      (j ≠ 0 → l₀ < s.level j) ∧ (j ≠ Fin.last s.slabs → s.level j < 1 - l₀) := by
    have hpos : ∀ j : Fin (s.slabs + 1), 0 < min (if j = 0 then 1 else s.level j)
        (if j = Fin.last s.slabs then 1 else 1 - s.level j) := by
      intro j
      refine lt_min ?_ ?_
      · split_ifs with h
        · exact one_pos
        · have := hmono (Fin.pos_iff_ne_zero.2 h)
          rwa [s.level_zero] at this
      · split_ifs with h
        · exact one_pos
        · have := hmono (Fin.lt_last_iff_ne_last.2 h)
          rw [s.level_last] at this
          linarith
    obtain ⟨l, hl, hl'⟩ := NormalBand.exists_pos_forall_le _ hpos
    refine ⟨l / 2, half_pos hl, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
    · have h1 := (hl' j).trans (min_le_left _ _)
      rw [if_neg h] at h1
      linarith
    · have h1 := (hl' j).trans (min_le_right _ _)
      rw [if_neg h] at h1
      linarith
  obtain ⟨c, hc, hcδ, hcr, hc₀, hc₁, hcl, hc2⟩ : ∃ c > 0,
      c < δ ∧ c ≤ r ∧ c < ε₀ ∧ c < ε₁ ∧ c ≤ l₀ ∧ c < 1 / 2 := by
    refine ⟨min (min (min δ r) (min ε₀ ε₁)) (min l₀ (1 / 2)) / 2, ?_, ?_⟩
    · positivity
    · have a1 := min_le_left (min (min δ r) (min ε₀ ε₁)) (min l₀ (1 / 2))
      have a2 := min_le_right (min (min δ r) (min ε₀ ε₁)) (min l₀ (1 / 2))
      have a3 := min_le_left (min δ r) (min ε₀ ε₁)
      have a4 := min_le_right (min δ r) (min ε₀ ε₁)
      have a5 := min_le_left δ r
      have a6 := min_le_right δ r
      have a7 := min_le_left ε₀ ε₁
      have a8 := min_le_right ε₀ ε₁
      have a9 := min_le_left l₀ (1 / 2 : ℝ)
      have a10 := min_le_right l₀ (1 / 2 : ℝ)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  -- the levels
  obtain ⟨t, ht⟩ : ∃ t : Fin (s.slabs + 1) → ℝ, t = fun j =>
      if j = 0 then c else if j = Fin.last s.slabs then 1 - c else s.level j := ⟨_, rfl⟩
  have ht0 : t 0 = c := by rw [ht]; simp
  have htl : t (Fin.last s.slabs) = 1 - c := by rw [ht]; simp [hlast]
  have htm : ∀ j : Fin (s.slabs + 1), j ≠ 0 → j ≠ Fin.last s.slabs → t j = s.level j :=
    fun j h0 hl => by rw [ht]; simp [h0, hl]
  have hne0 : ∀ i : Fin s.slabs, i.succ ≠ 0 := fun i => Fin.succ_ne_zero i
  have hnel : ∀ i : Fin s.slabs, i.castSucc ≠ Fin.last s.slabs := fun i =>
    (Fin.castSucc_lt_last i).ne
  -- the levels against those of the slicing
  have hbetween : ∀ i : Fin s.slabs, s.level i.castSucc ≤ t i.castSucc ∧
      t i.castSucc < t i.succ ∧ t i.succ ≤ s.level i.succ := by
    intro i
    have h12 := hmono (Fin.castSucc_lt_succ (i := i))
    have e1 : t i.castSucc = if i.castSucc = 0 then c else s.level i.castSucc := by
      rw [ht]; simp [hnel i]
    have e2 : t i.succ = if i.succ = Fin.last s.slabs then 1 - c else s.level i.succ := by
      rw [ht]; simp [hne0 i]
    have hs := (hl₀' i.succ).1 (hne0 i)
    have hcs := (hl₀' i.castSucc).2 (hnel i)
    rw [e1, e2]
    split_ifs with h0 hl hl
    · rw [h0, s.level_zero, hl, s.level_last]
      exact ⟨hc.le, by linarith, by linarith⟩
    · rw [h0, s.level_zero]
      exact ⟨hc.le, by linarith, le_rfl⟩
    · rw [hl, s.level_last]
      exact ⟨le_rfl, by linarith, by linarith⟩
    · exact ⟨le_rfl, h12, le_rfl⟩
  have htmono : StrictMono t := Fin.strictMono_iff_lt_succ.2 fun i => (hbetween i).2.1
  -- the distance of the levels from the critical values
  have hne : ∀ j, ∀ x ∈ criticalSet W F.toFun, F.toFun x ≠ t j := by
    intro j x hx
    obtain ⟨h1, h2⟩ := hrc x hx
    rw [ht]
    simp only
    split_ifs with h0 hl
    · exact (hcr.trans_lt h1).ne'
    · exact (h2.trans_le (by linarith)).ne
    · exact s.regular x hx j
  obtain ⟨η, hη, hηc, hηle⟩ : ∃ η > 0, η < c ∧
      ∀ j, ∀ x ∈ criticalSet W F.toFun, η < |F.toFun x - t j| := by
    have hfinc := hf.finite_criticalSet.to_subtype
    have := Fintype.ofFinite (criticalSet W F.toFun)
    obtain ⟨e, he, he'⟩ := NormalBand.exists_pos_forall_le
      (fun q : Fin (s.slabs + 1) × criticalSet W F.toFun => |F.toFun q.2 - t q.1|)
      fun q => abs_pos.2 (sub_ne_zero.2 (hne q.1 q.2 q.2.2))
    refine ⟨min e c / 2, by positivity, by linarith [min_le_right e c], fun j x hx => ?_⟩
    have := he' (j, ⟨x, hx⟩)
    simp only at this
    linarith [min_le_left e c]
  have hslab : ∀ i : Fin s.slabs,
      (z i ∈ criticalSet W F.toFun ∧ F.toFun (z i) ∈ Ioo (t i.castSucc) (t i.succ) ∧
        ∀ x ∈ criticalSet W F.toFun, F.toFun x ∈ Icc (t i.castSucc) (t i.succ) → x = z i) ∨
      (z i ∉ criticalSet W F.toFun ∧
        ∀ x ∈ criticalSet W F.toFun, F.toFun x ∉ Icc (t i.castSucc) (t i.succ)) := by
    intro i
    rcases hz i with ⟨hzc, hzI, huniq⟩ | ⟨hzc, hno⟩
    · refine Or.inl ⟨hzc, ?_, fun x hx hxI => huniq x hx
        ⟨(hbetween i).1.trans hxI.1, hxI.2.trans (hbetween i).2.2⟩⟩
      obtain ⟨h1, h2⟩ := hrc _ hzc
      rw [ht]
      simp only [hnel i, hne0 i, if_false]
      constructor
      · split_ifs
        · linarith
        · exact hzI.1
      · split_ifs
        · linarith
        · exact hzI.2
    · exact Or.inr ⟨hzc, fun x hx => absurd hx (hno x)⟩
  refine ⟨s.slabs, t, z, η, htmono, hη, by rw [ht0]; linarith, by rw [ht0]; exact hcδ,
    by rw [htl]; linarith, by rw [htl]; linarith, ?_, hslab, ?_, ?_⟩
  · intro j x hx hxI
    have h1 := hηle j x hx
    have h2 : |F.toFun x - t j| ≤ η := abs_le.2 ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    linarith
  · -- the signed count
    have hE := s.card_index_zero_add_card_index_two_sub_of_connected x₀
    have hcard : ∀ j : ℕ, Nat.card {i : Fin s.slabs //
        ∃ x, IsCriticalPoint (𝓡∂ 2) F.toFun x ∧
          F.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          morseIndexB (𝓡∂ 2) F.toFun x = j} =
        ∑ i : Fin s.slabs, if z i ∈ criticalSet W F.toFun ∧
          morseIndexB (𝓡∂ 2) F.toFun (z i) = j then 1 else 0 := by
      intro j
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiff : (∃ x, IsCriticalPoint (𝓡∂ 2) F.toFun x ∧
          F.toFun x ∈ Ioo (s.level i.castSucc) (s.level i.succ) ∧
          morseIndexB (𝓡∂ 2) F.toFun x = j) ↔
          z i ∈ criticalSet W F.toFun ∧ morseIndexB (𝓡∂ 2) F.toFun (z i) = j := by
        rcases hz i with ⟨hzc, hzI, huniq⟩ | ⟨hzc, hno⟩
        · refine ⟨fun ⟨x, hx, hxI, hxj⟩ => ⟨hzc, ?_⟩, fun h => ⟨z i, hzc, hzI, h.2⟩⟩
          rw [← huniq x hx (Ioo_subset_Icc_self hxI)]
          exact hxj
        · exact ⟨fun ⟨x, hx, _⟩ => absurd hx (hno x), fun h => absurd h.1 hzc⟩
      by_cases h : z i ∈ criticalSet W F.toFun ∧ morseIndexB (𝓡∂ 2) F.toFun (z i) = j
      · rw [if_pos h, if_pos (hiff.2 h)]
      · rw [if_neg h, if_neg (mt hiff.1 h)]
    have hterm : ∀ i, (if z i ∈ criticalSet W F.toFun then
        (if morseIndexB (𝓡∂ 2) F.toFun (z i) = 1 then (-1 : ℤ) else 1) else 0) =
        ((if z i ∈ criticalSet W F.toFun ∧ morseIndexB (𝓡∂ 2) F.toFun (z i) = 0 then 1 else 0 :
            ℕ) : ℤ) +
          ((if z i ∈ criticalSet W F.toFun ∧ morseIndexB (𝓡∂ 2) F.toFun (z i) = 2 then 1 else 0 :
            ℕ) : ℤ) -
          ((if z i ∈ criticalSet W F.toFun ∧ morseIndexB (𝓡∂ 2) F.toFun (z i) = 1 then 1 else 0 :
            ℕ) : ℤ) := by
      intro i
      by_cases hzc : z i ∈ criticalSet W F.toFun
      · obtain ⟨k, hk, hcase⟩ := s.exists_morseIndex_slab
          ⟨z i, F.nondegenerate _ hzc⟩ i
        rcases hz i with ⟨-, hzI, -⟩ | ⟨hzc', -⟩
        · have hki : morseIndexB (𝓡∂ 2) F.toFun (z i) = k := (hk _).1 ⟨z i, hzc, hzI, rfl⟩
          rcases hcase with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
            simp [hzc, hki, h]
        · exact absurd hzc hzc'
      · simp [hzc]
    rw [hcard 0, hcard 2, hcard 1] at hE
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    push_cast at hE ⊢
    linarith
  · -- the circles of the levels are joined
    intro n C hCinj hCrange R hR hleft hright S hS
    have hCmem : ∀ j (a : Fin (n j)), ∃ x, F.toFun x = t j ∧
        C j a = connectedComponentIn (F.toFun ⁻¹' {t j}) x := fun j a => by
      have h : C j a ∈ Set.range (C j) := mem_range_self a
      rw [hCrange j] at h
      exact h
    have hCne : ∀ j (a : Fin (n j)), ∃ x, x ∈ C j a := fun j a => by
      obtain ⟨x, hx, hxa⟩ := hCmem j a
      exact ⟨x, hxa ▸ mem_connectedComponentIn hx⟩
    have hCsub : ∀ j (a : Fin (n j)) x, x ∈ C j a → F.toFun x = t j := fun j a x hx => by
      obtain ⟨x', -, hx'⟩ := hCmem j a
      rw [hx'] at hx
      exact connectedComponentIn_subset (F.toFun ⁻¹' {t j}) x' hx
    have hCeq : ∀ j (a : Fin (n j)) x, x ∈ C j a →
        C j a = connectedComponentIn (F.toFun ⁻¹' {t j}) x := fun j a x hx => by
      obtain ⟨x', -, hx'⟩ := hCmem j a
      rw [hx'] at hx ⊢
      exact connectedComponentIn_eq hx
    have hunique : ∀ j, IsPreconnected (F.toFun ⁻¹' {t j}) → (F.toFun ⁻¹' {t j}).Nonempty →
        n j = 1 := by
      intro j hpre hne
      obtain ⟨x, hx⟩ := hne
      have hall : ∀ a, C j a = F.toFun ⁻¹' {t j} := fun a => by
        obtain ⟨y, hy, hya⟩ := hCmem j a
        rw [hya, hpre.connectedComponentIn hy]
      have hrng : connectedComponentIn (F.toFun ⁻¹' {t j}) x ∈ Set.range (C j) := by
        rw [hCrange j]
        exact ⟨x, hx, rfl⟩
      obtain ⟨a, -⟩ := hrng
      have h1 : Subsingleton (Fin (n j)) :=
        ⟨fun a b => hCinj j ((hall a).trans (hall b).symm)⟩
      have h2 : Fintype.card (Fin (n j)) = 1 :=
        le_antisymm (Fintype.card_le_one_iff_subsingleton.2 h1) (Fintype.card_pos_iff.2 ⟨a⟩)
      rwa [Fintype.card_fin] at h2
    -- the circles of the levels correspond to those of the slicing
    obtain ⟨A, hA⟩ : ∃ A : Fin (s.slabs + 1) → Set W.carrier, ∀ j, A j =
        F.toFun ⁻¹' Icc (min (t j) (s.level j)) (max (t j) (s.level j)) := ⟨_, fun _ => rfl⟩
    have hlevA : ∀ j, F.toFun ⁻¹' {t j} ⊆ A j ∧ F.toFun ⁻¹' {s.level j} ⊆ A j := fun j => by
      rw [hA]
      constructor <;> intro w (hw : F.toFun w = _) <;> rw [mem_preimage, hw]
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    have he : ∀ j, ∃ e : Fin (n j) ≃ Fin (s.count j), ∀ a, ∀ x ∈ C j a, ∀ y ∈ s.circle j (e a),
        y ∈ connectedComponentIn (A j) x := by
      intro j
      by_cases h0 : j = 0
      · subst h0
        obtain ⟨hpre, hne, hjoin⟩ := hlow c hc.le hc₀
        have hn : n 0 = 1 := hunique 0 (ht0 ▸ hpre) (ht0 ▸ hne)
        refine ⟨finCongr (hn.trans s.count_zero.symm), fun a x hx y hy => ?_⟩
        have hxt := hCsub 0 a x hx
        obtain ⟨y', hy', hyx⟩ := hjoin x (hxt.trans ht0)
        obtain ⟨d, hd⟩ := s.exists_mem_circle 0 (hy'.trans s.level_zero.symm)
        have hsub : Subsingleton (Fin (s.count 0)) := by
          rw [s.count_zero]; infer_instance
        rw [Subsingleton.elim d] at hd
        refine mem_connectedComponentIn_trans (connectedComponentIn_mono x ?_ hyx)
          ((s.isPreconnected_circle 0 _).subset_connectedComponentIn hd
            ((s.circle_subset_preimage 0 _).trans (hlevA 0).2) hy)
        rw [hA, ht0, s.level_zero, min_eq_right hc.le, max_eq_left hc.le]
      · by_cases hl : j = Fin.last s.slabs
        · subst hl
          obtain ⟨hpre, hne, hjoin, -⟩ := hhigh (1 - c) (by linarith) (by linarith)
          have hn : n (Fin.last s.slabs) = 1 := hunique _ (htl ▸ hpre) (htl ▸ hne)
          refine ⟨finCongr (hn.trans s.count_last.symm), fun a x hx y hy => ?_⟩
          have hxt := hCsub _ a x hx
          obtain ⟨y', hy', hyx⟩ := hjoin x (hxt.trans htl)
          obtain ⟨d, hd⟩ := s.exists_mem_circle _ (hy'.trans s.level_last.symm)
          have hsub : Subsingleton (Fin (s.count (Fin.last s.slabs))) := by
            rw [s.count_last]; infer_instance
          rw [Subsingleton.elim d] at hd
          refine mem_connectedComponentIn_trans (connectedComponentIn_mono x ?_ hyx)
            ((s.isPreconnected_circle _ _).subset_connectedComponentIn hd
              ((s.circle_subset_preimage _ _).trans (hlevA _).2) hy)
          rw [hA, htl, s.level_last, min_eq_left (by linarith), max_eq_right (by linarith)]
        · have htj := htm j h0 hl
          have hrange : Set.range (C j) = Set.range (s.circle j) := by
            rw [hCrange j, s.range_circle j, htj]
          refine ⟨(Equiv.ofInjective _ (hCinj j)).trans ((Equiv.setCongr hrange).trans
            (Equiv.ofInjective _ (s.injective_circle j)).symm), fun a x hx y hy => ?_⟩
          rw [Equiv.trans_apply, Equiv.trans_apply,
            Equiv.apply_ofInjective_symm (s.injective_circle j)] at hy
          have hy' : y ∈ C j a := hy
          refine (?_ : IsPreconnected (C j a)).subset_connectedComponentIn hx
            (fun w hw => (hlevA j).1 (hCsub j a w hw)) hy'
          rw [hCeq j a x hx]
          exact isPreconnected_connectedComponentIn
    choose e he using he
    have hAslab : ∀ i : Fin s.slabs, A i.castSucc ⊆ s.slab i ∧ A i.succ ⊆ s.slab i := by
      intro i
      obtain ⟨h1, h2, h3⟩ := hbetween i
      have h4 := hmono (Fin.castSucc_lt_succ (i := i))
      rw [hA, hA]
      constructor <;> intro w ⟨hw1, hw2⟩
      · exact ⟨(le_min h1 le_rfl).trans hw1, hw2.trans (max_le (h2.le.trans h3) h4.le)⟩
      · exact ⟨(le_min (h1.trans h2.le) h4.le).trans hw1, hw2.trans (max_le h3 le_rfl)⟩
    have hin : ∀ i a, ∀ x ∈ C (Fin.castSucc i) a,
        s.incoming i (e _ a) = connectedComponentIn (s.slab i) x := by
      intro i a x hx
      obtain ⟨u, hu⟩ := s.nonempty_circle i.castSucc (e _ a)
      rw [s.incoming_eq_connectedComponentIn i _ hu]
      exact (connectedComponentIn_eq
        (connectedComponentIn_mono x (hAslab i).1 (he _ a x hx u hu))).symm
    have hout : ∀ i a, ∀ x ∈ C (Fin.succ i) a,
        s.outgoing i (e _ a) = connectedComponentIn (s.slab i) x := by
      intro i a x hx
      obtain ⟨u, hu⟩ := s.nonempty_circle i.succ (e _ a)
      rw [s.outgoing_eq_connectedComponentIn i _ hu]
      exact (connectedComponentIn_eq
        (connectedComponentIn_mono x (hAslab i).2 (he _ a x hx u hu))).symm
    have hsub : ∀ i : Fin s.slabs, F.toFun ⁻¹' Icc (t i.castSucc) (t i.succ) ⊆ s.slab i :=
      fun i w hw => ⟨(hbetween i).1.trans hw.1, hw.2.trans (hbetween i).2.2⟩
    -- the choice read on the slicing
    have key := s.eq_of_relation (fun i d d' => R i ((e _).symm d) ((e _).symm d'))
      (fun i d d' h => by
        obtain ⟨x, hx, y, hy, hyx⟩ := hR i _ _ h
        rw [← (e _).apply_symm_apply d, ← (e _).apply_symm_apply d', hin i _ x hx, hout i _ y hy]
        exact connectedComponentIn_eq (connectedComponentIn_mono x (hsub i) hyx))
      (fun i d => by
        rcases hleft i ((e _).symm d) with ⟨b, hb⟩ | ⟨hzc, hidx, x, hx, hzx⟩
        · exact Or.inl ⟨e _ b, by rwa [Equiv.symm_apply_apply]⟩
        · refine Or.inr ⟨z i, hzc, hidx, ?_⟩
          rw [← (e _).apply_symm_apply d, hin i _ x hx]
          exact connectedComponentIn_mono x (hsub i) hzx)
      (fun i d => by
        rcases hright i ((e _).symm d) with ⟨a, ha⟩ | ⟨hzc, hidx, x, hx, hzx⟩
        · exact Or.inl ⟨e _ a, by rwa [Equiv.symm_apply_apply]⟩
        · refine Or.inr ⟨z i, hzc, hidx, ?_⟩
          rw [← (e _).apply_symm_apply d, hout i _ x hx]
          exact connectedComponentIn_mono x (hsub i) hzx)
      (fun j d => S j ((e j).symm d)) (fun i d d' h => hS i _ _ h)
    intro j a j' a'
    simpa using key j (e j a) j' (e j' a')

end BordismB
