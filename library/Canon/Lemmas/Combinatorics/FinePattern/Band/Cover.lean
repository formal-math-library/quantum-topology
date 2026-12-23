/-
The band along the boundary is covered by the squares.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Square

/-!
# Where the band lies

A square lies in the simplices at the fans of its two ends, its level is twice the weight off the
boundary, and the squares together are all points of the surface that are at least half on the
boundary.

## Main results

* `FinePattern.boundaryWeight`: the weight on the boundary.
* `FinePattern.Collar.boundaryWeight_square`: it is the level of a square.
* `FinePattern.Collar.square_carrier`: a square is in finitely many simplices.
* `FinePattern.Collar.exists_square_eq`: **the squares cover the band**.
-/

universe u w

noncomputable section

open Set

namespace FinePattern

variable {V : Type u} {X : Type w}

/-- The part of a weight on the vertices of a boundary. -/
def boundaryWeight (b : X → V) (y : V → ℝ) : ℝ := ∑ᶠ v, (range b).indicator y v

/-- On a simplex it is a finite sum. -/
theorem boundaryWeight_eq_sum (b : X → V) {t : Finset V} {y : V → ℝ} (hy : y ∈ weights t) :
    boundaryWeight b y = ∑ v ∈ t, (range b).indicator y v :=
  finsum_eq_sum_of_support_subset _ fun v hv => by
    by_contra h
    exact hv (by simp [hy.2.1 v (by simpa using h)])

/-- It is continuous on a simplex. -/
theorem continuousOn_boundaryWeight (b : X → V) (t : Finset V) :
    ContinuousOn (boundaryWeight b) (weights t) := by
  refine ContinuousOn.congr ?_ fun y hy => boundaryWeight_eq_sum b hy
  refine (continuous_finsetSum _ fun v _ => ?_).continuousOn
  by_cases hv : v ∈ range b
  · simpa [indicator_apply, hv] using continuous_apply v
  · simpa [indicator_apply, hv] using continuous_const

theorem single_mem_weights [DecidableEq V] {t : Finset V} {v : V} (hv : v ∈ t) :
    (Pi.single v 1 : V → ℝ) ∈ weights t :=
  ⟨fun w => by by_cases h : w = v <;> simp [h],
    fun w hw => Pi.single_eq_of_ne (fun (h : w = v) => hw (h ▸ hv)) _,
    by simp [Pi.single_apply, hv]⟩

namespace Collar

variable [DecidableEq V] {G : SimpleGraph V} {b : X → V} {σ : Equiv.Perm X} (B : Collar G b σ)
  (x : X)

/-- The level of a point of the band. -/
theorem boundaryWeight_cellPoint (a : ℝ × ℝ) :
    boundaryWeight b (B.cellPoint x a) = 1 - a.2 / 2 := by
  classical
  have hne := B.induced.apply_ne x
  have hbne : b x ≠ b (σ x) := fun e => hne (B.induced.injective e).symm
  rw [boundaryWeight, finsum_eq_sum_of_support_subset (s := {b x, b (σ x)}) _ fun v hv => ?_,
    Finset.sum_pair hbne, indicator_of_mem (mem_range_self x), indicator_of_mem
      (mem_range_self (σ x)), B.cellPoint_boundary, B.cellPoint_boundary]
  · simp only [if_true, if_neg hne, if_neg hne.symm]
    ring
  · by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      not_or] at h
    refine hv ?_
    by_cases hr : v ∈ range b
    · obtain ⟨y, rfl⟩ := hr
      rw [indicator_of_mem (mem_range_self y), B.cellPoint_boundary,
        if_neg fun e => h.1 (congrArg b e), if_neg fun e => h.2 (congrArg b e)]
      ring
    · rw [indicator_of_notMem hr]

/-- **The level of a point of a square** is twice its weight off the boundary. -/
theorem boundaryWeight_square {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    boundaryWeight b (B.square x z) = 1 - z.2 / 2 := by
  obtain ⟨a, -, -, e, h⟩ := B.exists_coord x hz
  rw [h, B.boundaryWeight_cellPoint, e]

/-- The vertices at the fans of the two ends of an edge. -/
def squareVertices : Finset V :=
  insert (b x) (insert (b (σ x))
    ((Finset.range ((B.fan x).len + 1)).image (B.fan x).vertex ∪
      (Finset.range ((B.fan (σ x)).len + 1)).image (B.fan (σ x)).vertex))

/-- A point of the band is in a simplex at its fans. -/
theorem cellPoint_carrier {a : ℝ × ℝ} (ha : a ∈ B.domain x) :
    ∃ t ∈ simplices (cliques G), t ⊆ B.squareVertices x ∧ B.cellPoint x a ∈ weights t := by
  obtain ⟨u, s⟩ := a
  obtain ⟨hu, hs⟩ := ha
  obtain ⟨hs₀, hs₁⟩ := B.start_mem x
  obtain ⟨hs₂, hs₃⟩ := B.start_mem (σ x)
  have hconv : ∀ {t : Finset V}, b x ∈ t ∨ B.turn x u = 1 → b (σ x) ∈ t ∨ B.turn x u = 0 →
      polygon (B.topVertex x) (B.topSteps x) (u - B.turn x u) ∈ weights t →
      B.cellPoint x (u, s) ∈ weights t := by
    intro t hx hσx htop
    obtain ⟨t₀, t₁⟩ := B.turn_mem x u
    refine convex_weights t ?_ htop (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
    rcases hx with hx | e
    · rcases hσx with hσx | e
      · exact convex_weights t (single_mem_weights hx) (single_mem_weights hσx) (by linarith) t₀
          (by ring)
      · simp only [e, sub_zero, one_smul, zero_smul, add_zero]
        exact single_mem_weights hx
    · rcases hσx with hσx | e'
      · simp only [e, sub_self, zero_smul, zero_add, one_smul]
        exact single_mem_weights hσx
      · linarith
  have hfan : ∀ y, ∀ i < (B.fan y).len, ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 →
      ({b y, (B.fan y).vertex i, (B.fan y).vertex (i + 1)} : Finset V) ∈ simplices (cliques G) ∧
      (1 - r) • Pi.single ((B.fan y).vertex i) (1 : ℝ) +
          r • Pi.single ((B.fan y).vertex (i + 1)) 1 ∈
        weights ({b y, (B.fan y).vertex i, (B.fan y).vertex (i + 1)} : Finset V) := by
    intro y i hi r hr
    refine ⟨.inl ⟨Finset.card_le_three, ?_⟩, convex_weights _ (single_mem_weights (by simp))
      (single_mem_weights (by simp)) (by linarith [hr.2]) hr.1 (by ring)⟩
    simp [SimpleGraph.isClique_insert, (B.fan y).adj_center hi.le, (B.fan y).adj_center hi,
      (B.fan y).adj i hi]
  rcases le_or_gt u (B.turnStep x : ℝ) with h₁ | h₁
  · have hlen : u + B.start x ≤ ((B.fan x).len - 1 : ℕ) := by
      have : (B.turnStep x : ℝ) + B.start x = ((B.fan x).len - 1 : ℕ) := by
        exact_mod_cast (show B.turnStep x + B.start x = (B.fan x).len - 1 by
          simp only [turnStep]; omega)
      linarith
    obtain ⟨i, hi, hi₁, hi₂⟩ := exists_step
      (add_nonneg hu.1 (Nat.cast_nonneg (α := ℝ) (B.start x))) hlen
    have hr : u + B.start x - i ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨ht, hmem⟩ := hfan x i (by omega) hr
    refine ⟨_, ht, ?_, hconv (.inl (by simp)) (.inr (B.turn_of_le x h₁)) ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [squareVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      rcases hv with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inr (.inl ⟨i, by omega, rfl⟩))
      · exact .inr (.inr (.inl ⟨i + 1, by omega, rfl⟩))
    · rwa [B.turn_of_le x h₁, sub_zero, B.top_eq_left x hu.1 h₁,
        polygon_eq (by omega) hi₁ hi₂ (hlen.trans (by exact_mod_cast Nat.sub_le _ _))]
  rcases le_or_gt (B.turnStep x + 1 : ℝ) u with h₂ | h₂
  · have hN : (B.topSteps x : ℝ) = B.turnStep x + (B.start (σ x) - 1 : ℕ) := by
      rw [topSteps, Nat.cast_add]
    set τ := u - 1 - B.turnStep x with hτ
    have hτ₁ : τ ≤ (B.start (σ x) - 1 : ℕ) := by linarith [hu.2]
    have hlen : τ + 1 ≤ ((B.fan (σ x)).len - 1 : ℕ) := by
      have : ((B.start (σ x) - 1 : ℕ) : ℝ) + 1 ≤ ((B.fan (σ x)).len - 1 : ℕ) := by
        exact_mod_cast (show B.start (σ x) - 1 + 1 ≤ (B.fan (σ x)).len - 1 by omega)
      linarith
    obtain ⟨i, hi, hi₁, hi₂⟩ := exists_step (t := τ + 1) (by linarith) hlen
    have hr : τ + 1 - i ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨ht, hmem⟩ := hfan (σ x) i (by omega) hr
    refine ⟨_, ht, ?_, hconv (.inr (B.turn_of_ge x h₂)) (.inl (by simp)) ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [squareVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      rcases hv with rfl | rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨i, by omega, rfl⟩))
      · exact .inr (.inr (.inr ⟨i + 1, by omega, rfl⟩))
    · rwa [B.turn_of_ge x h₂, show u - 1 = τ + B.turnStep x by rw [hτ]; ring,
        B.top_eq_right x (by linarith) hτ₁,
        polygon_eq (by omega) hi₁ hi₂ (hlen.trans (by exact_mod_cast Nat.sub_le _ _))]
  · have hapex : B.topVertex x (B.turnStep x) = (B.fan (σ x)).vertex 1 := by
      rw [B.topVertex_of_ge x le_rfl, Nat.sub_self]
    have hadj₁ : G.Adj (b x) ((B.fan (σ x)).vertex 1) := by
      rw [← B.fan_apex]; exact (B.fan x).adj_center (Nat.sub_le _ _)
    have hadj₂ : G.Adj (b (σ x)) ((B.fan (σ x)).vertex 1) :=
      (B.fan (σ x)).adj_center (by omega)
    have hadj : G.Adj (b x) (b (σ x)) := (B.induced.adj_iff _ _).2 (.inl rfl)
    refine ⟨{b x, b (σ x), (B.fan (σ x)).vertex 1}, .inl ⟨Finset.card_le_three, by
      simp [SimpleGraph.isClique_insert, hadj, hadj₁, hadj₂]⟩, ?_,
      hconv (.inl (by simp)) (.inl (by simp)) ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      simp only [squareVertices, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_range]
      rcases hv with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr ⟨1, by omega, rfl⟩))
    · rw [B.turn_of_mem x h₁.le h₂.le, sub_sub_cancel,
        polygon_eq (B.turnStep_le_topSteps x) le_rfl (by linarith)
          (by exact_mod_cast B.turnStep_le_topSteps x), sub_self, zero_smul, add_zero, sub_zero,
        one_smul, hapex]
      exact single_mem_weights (by simp)

/-- **A square is in finitely many simplices.** -/
theorem square_carrier {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ t ∈ simplices (cliques G), t ⊆ B.squareVertices x ∧ B.square x z ∈ weights t := by
  obtain ⟨a, ha, -, -, h⟩ := B.exists_coord x hz
  exact h ▸ B.cellPoint_carrier x ha

/-- A square is in the surface. -/
theorem square_mem_body {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    B.square x z ∈ body (cliques G) :=
  let ⟨_, ht, _, h⟩ := B.square_carrier x hz
  weights_subset_body ht h

/-- A simplex that a square reaches contains an end of its edge. -/
theorem end_mem_of_square_mem {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) {t : Finset V}
    (h : B.square x z ∈ weights t) : b x ∈ t ∨ b (σ x) ∈ t := by
  classical
  obtain ⟨⟨u, s⟩, ⟨-, hs⟩, -, -, e⟩ := B.exists_coord x hz
  rw [e] at h
  have hpos : 0 < 1 - s / 2 := by linarith [hs.2]
  have hne := B.induced.apply_ne x
  by_contra hn
  rw [not_or] at hn
  have h₁ := h.2.1 _ hn.1
  have h₂ := h.2.1 _ hn.2
  simp only [B.cellPoint_boundary, if_true, if_neg hne, if_neg hne.symm, mul_zero, mul_one,
    add_zero, zero_add] at h₁ h₂
  have := (mul_eq_zero.1 h₁).resolve_left hpos.ne'
  have := (mul_eq_zero.1 h₂).resolve_left hpos.ne'
  linarith

omit x in
/-- **The squares cover the band.** -/
theorem exists_square_eq {y : V → ℝ} (hy : y ∈ body (cliques G))
    (hb : 1 / 2 ≤ boundaryWeight b y) :
    ∃ x, ∃ z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1, B.square x z = y := by
  classical
  suffices ∃ x, ∃ a ∈ B.domain x, B.cellPoint x a = y by
    obtain ⟨x, a, ha, e⟩ := this
    exact ⟨x, B.coord x a, B.coord_mapsTo x ha, (B.square_coord x ha).trans e⟩
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
  obtain ⟨t', hsub, hyo⟩ := exists_openWeights hyt
  have hclique : G.IsClique (t' : Set V) := by
    rcases ht with ht | ht
    · exact ht.2.subset (Finset.coe_subset.2 hsub)
    · intro v hv w hw hne
      exact absurd (Finset.card_le_one.1 (by omega : t.card ≤ 1) v (hsub hv) w (hsub hw)) hne
  have hpos : ∀ v ∈ t', 0 < y v := hyo.2
  -- a vertex of the boundary in the support
  obtain ⟨x, hx⟩ : ∃ x, b x ∈ t' := by
    by_contra hn
    push Not at hn
    have h0 : ∀ v ∈ t', (range b).indicator y v = 0 := fun v hv =>
      indicator_of_notMem (show v ∉ range b from fun ⟨w, hw⟩ => hn w (hw ▸ hv)) _
    rw [boundaryWeight_eq_sum b hyo.1, Finset.sum_eq_zero h0] at hb
    norm_num at hb
  have hσ : ∀ w, b w ∈ t' → w ≠ x → w = σ x ∨ x = σ w := fun w hw hne =>
    (B.induced.adj_iff _ _).1 (hclique hx hw fun e => hne (B.induced.injective e).symm)
  have hsum : ∀ {T : Finset V}, t' ⊆ T → ∑ v ∈ T, y v = 1 := fun hT =>
    (Finset.sum_subset hT fun v _ hv => hyo.1.2.1 v hv).symm.trans hyo.1.2.2
  by_cases h2 : ∃ w, b w ∈ t' ∧ w ≠ x
  · -- over one edge, in its triangle
    obtain ⟨x, hx, hsx⟩ : ∃ x, b x ∈ t' ∧ b (σ x) ∈ t' := by
      obtain ⟨w, hw, hne⟩ := h2
      rcases hσ w hw hne with rfl | rfl
      · exact ⟨x, hx, hw⟩
      · exact ⟨w, hw, hx⟩
    clear h2 hσ
    obtain ⟨hs₂, hs₃⟩ := B.start_mem (σ x)
    set c := (B.fan (σ x)).vertex 1 with hc
    have hcr : c ∉ range b := (B.fan (σ x)).notMem_range B.induced one_pos (by omega)
    have hne := B.induced.apply_ne x
    have hbne : b x ≠ b (σ x) := fun e => hne (B.induced.injective e).symm
    have hcx : b x ≠ c := fun e => hcr ⟨x, e⟩
    have hcs : b (σ x) ≠ c := fun e => hcr ⟨σ x, e⟩
    have hadj₁ : G.Adj (b x) c := by
      rw [hc, ← B.fan_apex]; exact (B.fan x).adj_center (Nat.sub_le _ _)
    have hsub' : t' ⊆ {b x, b (σ x), c} := fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hn
      simp only [not_or] at hn
      exact hn.2.2 (encard_le_one_iff_subsingleton.1
        (encard_common_boundary B.induced B.surface x).le
        ⟨hclique hx hv (Ne.symm hn.1), hclique hsx hv (Ne.symm hn.2.1)⟩
        ⟨hadj₁, (B.fan (σ x)).adj_center (by omega)⟩)
    have hyT := weights_mono hsub' hyo.1
    have h1 := hsum hsub'
    rw [Finset.sum_insert (by simp [hbne, hcx]), Finset.sum_pair hcs] at h1
    rw [boundaryWeight_eq_sum b hyT, Finset.sum_insert (by simp [hbne, hcx]), Finset.sum_pair hcs,
      indicator_of_mem (mem_range_self x), indicator_of_mem (mem_range_self (σ x)),
      indicator_of_notMem hcr] at hb
    have hd : 0 < y (b x) + y (b (σ x)) := add_pos (hpos _ hx) (hpos _ hsx)
    set r := y (b (σ x)) / (y (b x) + y (b (σ x))) with hr
    have hr₀ : 0 ≤ r := div_nonneg (hyo.1.1 _) hd.le
    have hr₁ : r ≤ 1 := (div_le_one hd).2 (by linarith [hpos _ hx])
    have hk : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
    have hk₀ := Nat.cast_nonneg (α := ℝ) (B.turnStep x)
    refine ⟨x, (B.turnStep x + r, 2 * y c), ⟨⟨by linarith, by linarith⟩,
      by linarith [hyo.1.1 c], by linarith⟩, ?_⟩
    have ht : B.turn x (B.turnStep x + r) = r := by
      rw [B.turn_of_mem x (by linarith) (by linarith)]; ring
    have hdr : (y (b x) + y (b (σ x))) * r = y (b (σ x)) := by
      rw [hr, mul_div_cancel₀ _ hd.ne']
    rw [cellPoint]
    simp only [ht, add_sub_cancel_right,
      polygon_eq (B.turnStep_le_topSteps x) le_rfl (by linarith) hk, sub_self, zero_smul,
      add_zero, sub_zero, one_smul, B.topVertex_of_ge x le_rfl, Nat.sub_self, ← hc]
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h₁ : v = b x
    · subst h₁
      rw [if_pos rfl, if_neg hbne, if_neg hcx]
      linear_combination (r - 1) * h1 - hdr
    by_cases h₂ : v = b (σ x)
    · subst h₂
      rw [if_neg h₁, if_pos rfl, if_neg hcs]
      linear_combination -r * h1 + hdr
    by_cases h₃ : v = c
    · subst h₃
      rw [if_neg h₁, if_neg h₂, if_pos rfl]
      ring
    · rw [if_neg h₁, if_neg h₂, if_neg h₃, hyT.2.1 v (by simp [h₁, h₂, h₃])]
      ring
  · -- at one vertex, in a triangle of its fan
    push Not at h2
    obtain ⟨hs₀, hs₁⟩ := B.start_mem x
    have hinner : ∀ v ∈ t', v ≠ b x →
        ∃ i, 0 < i ∧ i < (B.fan x).len ∧ (B.fan x).vertex i = v := fun v hv hne =>
      (B.fan x).exists_inner (hclique hx hv (Ne.symm hne))
        fun ⟨w, hw⟩ => hne (hw ▸ congrArg b (h2 w (hw ▸ hv)))
    obtain ⟨i, hi₀, hi, hsub'⟩ : ∃ i, 0 < i ∧ i < (B.fan x).len ∧
        t' ⊆ {b x, (B.fan x).vertex i, (B.fan x).vertex (i + 1)} ∧
          (i + 1 < (B.fan x).len ∨ (B.fan x).vertex (i + 1) ∉ t') := by
      have hend : (B.fan x).vertex (B.fan x).len ∉ t' := fun h => by
        rw [(B.fan x).last] at h
        exact B.induced.apply_ne x (h2 _ h)
      by_cases he : ∃ v ∈ t', v ≠ b x
      swap
      · push Not at he
        refine ⟨(B.fan x).len - 1, by omega, by omega,
          fun v hv => by simp [he v hv], .inr ?_⟩
        rwa [show (B.fan x).len - 1 + 1 = (B.fan x).len by omega]
      obtain ⟨v, hv, hvne⟩ := he
      obtain ⟨i, hi₀, hi, rfl⟩ := hinner v hv hvne
      have hother : ∀ w ∈ t', w ≠ b x → ∃ j, 0 < j ∧ j < (B.fan x).len ∧
          (B.fan x).vertex j = w ∧ (j = i ∨ j = i + 1 ∨ i = j + 1) := fun w hw hne => by
        obtain ⟨j, hj₀, hj, rfl⟩ := hinner w hw hne
        refine ⟨j, hj₀, hj, rfl, ?_⟩
        rcases eq_or_ne j i with e | e
        · exact .inl e
        · exact .inr ((B.fan x).adj_imp i hi.le j hj.le (hclique hv hw fun e' =>
            e ((B.fan x).injOn (mem_Iic.2 hj.le) (mem_Iic.2 hi.le) e'.symm)))
      by_cases hdown : 0 < i - 1 ∧ (B.fan x).vertex (i - 1) ∈ t'
      · refine ⟨i - 1, hdown.1, by omega, fun w hw => ?_, .inl (by omega)⟩
        by_cases hne : w = b x
        · simp [hne]
        obtain ⟨j, hj₀, hj, rfl, rfl | rfl | e⟩ := hother w hw hne
        · simp [show j - 1 + 1 = j by omega]
        · exact absurd ((B.fan x).adj_imp _ (by omega) _ hj.le (hclique hdown.2 hw fun e' =>
            absurd ((B.fan x).injOn (mem_Iic.2 (by omega)) (mem_Iic.2 hj.le) e') (by omega)))
            (by omega)
        · simp [show i - 1 = j by omega]
      refine ⟨i, hi₀, hi, fun w hw => ?_, ?_⟩
      · by_cases hne : w = b x
        · simp [hne]
        obtain ⟨j, hj₀, hj, rfl, rfl | rfl | e⟩ := hother w hw hne
        · simp
        · simp
        · exact absurd ⟨by omega, (show i - 1 = j by omega) ▸ hw⟩ hdown
      · rcases (show i + 1 ≤ (B.fan x).len by omega).lt_or_eq with h | h
        · exact .inl h
        · exact .inr (h ▸ hend)
    obtain ⟨hsub', hlast⟩ := hsub'
    set c := (B.fan x).vertex i with hc
    set d := (B.fan x).vertex (i + 1) with hd
    have hdzero : i + 1 = (B.fan x).len → y d = 0 := fun e =>
      hyo.1.2.1 d (hlast.resolve_left (by omega))
    have hcd : c ≠ d := fun e =>
      absurd ((B.fan x).injOn (mem_Iic.2 hi.le) (mem_Iic.2 hi) e) (by omega)
    have hcx : b x ≠ c := ((B.fan x).adj_center hi.le).ne
    have hdx : b x ≠ d := ((B.fan x).adj_center hi).ne
    have hyT := weights_mono hsub' hyo.1
    have h1 := hsum hsub'
    rw [Finset.sum_insert (by simp [hcx, hdx]), Finset.sum_pair hcd] at h1
    have hd0 : (range b).indicator y d = 0 := by
      by_cases h : d ∈ range b
      · rw [indicator_of_mem h, hdzero]
        exact le_antisymm (Nat.succ_le_of_lt hi)
          (not_lt.1 fun h' => (B.fan x).notMem_range B.induced (Nat.succ_pos _) h' h)
      · exact indicator_of_notMem h _
    rw [boundaryWeight_eq_sum b hyT, Finset.sum_insert (by simp [hcx, hdx]), Finset.sum_pair hcd,
      indicator_of_mem (mem_range_self x),
      indicator_of_notMem ((B.fan x).notMem_range B.induced hi₀ hi), hd0] at hb
    have hc0 := hyo.1.1 c
    have hd0' := hyo.1.1 d
    set s := 2 * (y c + y d) with hs
    set τ : ℝ := i + if s = 0 then 0 else 2 * y d / s with hτ
    have hsd : (s / 2) * (τ - i) = y d := by
      simp only [hτ, add_sub_cancel_left]
      split_ifs with h
      · linarith
      · field_simp
    have hτ₁ : (i : ℝ) ≤ τ ∧ τ ≤ i + 1 := by
      simp only [hτ]
      split_ifs with h
      · simp
      · have : 0 < s := lt_of_le_of_ne (by linarith) (Ne.symm h)
        exact ⟨le_add_of_nonneg_right (div_nonneg (by linarith) this.le),
          by linarith [(div_le_one this).2 (show 2 * y d ≤ s by linarith)]⟩
    have hlen1 : τ ≤ ((B.fan x).len - 1 : ℕ) := by
      rcases (show i + 1 ≤ (B.fan x).len by omega).lt_or_eq with h | h
      · have : (i : ℝ) + 1 ≤ ((B.fan x).len - 1 : ℕ) := by
          exact_mod_cast (show i + 1 ≤ (B.fan x).len - 1 by omega)
        linarith [hτ₁.2]
      · have : τ = i := by simp [hτ, hdzero h]
        rw [this]
        exact_mod_cast (show i ≤ (B.fan x).len - 1 by omega)
    have hlen : τ ≤ (B.fan x).len := hlen1.trans (by exact_mod_cast Nat.sub_le _ _)
    have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi₀
    have hval : (1 - s / 2) • Pi.single (b x) (1 : ℝ) +
        (s / 2) • polygon (B.fan x).vertex (B.fan x).len τ = y := by
      rw [polygon_eq hi.le hτ₁.1 hτ₁.2 hlen, ← hc, ← hd]
      funext v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases h₁ : v = b x
      · subst h₁
        rw [if_pos rfl, if_neg hcx, if_neg hdx]
        linarith
      by_cases h₂ : v = c
      · subst h₂
        rw [if_neg h₁, if_pos rfl, if_neg hcd]
        linear_combination -hsd + hs / 2
      by_cases h₃ : v = d
      · subst h₃
        rw [if_neg h₁, if_neg h₂, if_pos rfl]
        linear_combination hsd
      · rw [if_neg h₁, if_neg h₂, if_neg h₃, hyT.2.1 v (by simp [h₁, h₂, h₃])]
        ring
    rcases le_or_gt (B.start x : ℝ) τ with hst | hst
    · have hk : (B.turnStep x : ℝ) + B.start x = ((B.fan x).len - 1 : ℕ) := by
        exact_mod_cast (show B.turnStep x + B.start x = (B.fan x).len - 1 by
          simp only [turnStep]; omega)
      have hkN : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
      refine ⟨x, (τ - B.start x, s), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      rw [cellPoint]
      simp only [B.turn_of_le x (show τ - B.start x ≤ B.turnStep x by linarith), sub_zero,
        one_smul, zero_smul, add_zero]
      rw [B.top_eq_left x (by linarith) (by linarith), sub_add_cancel, hval]
    · obtain ⟨x, rfl⟩ := σ.surjective x
      have hN : (B.topSteps x : ℝ) + 1 = B.turnStep x + B.start (σ x) := by
        rw [topSteps, Nat.cast_add, Nat.cast_sub hs₀]; simp; ring
      have hk₀ := Nat.cast_nonneg (α := ℝ) (B.turnStep x)
      refine ⟨x, (B.turnStep x + τ, s), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      rw [cellPoint]
      simp only [B.turn_of_ge x (show (B.turnStep x : ℝ) + 1 ≤ B.turnStep x + τ by linarith),
        sub_self, zero_smul, zero_add, one_smul]
      rw [show (B.turnStep x : ℝ) + τ - 1 = (τ - 1) + B.turnStep x by ring,
        B.top_eq_right x (by linarith) (by rw [Nat.cast_sub hs₀]; simp; linarith),
        sub_add_cancel, hval]

end Collar

end FinePattern

end
