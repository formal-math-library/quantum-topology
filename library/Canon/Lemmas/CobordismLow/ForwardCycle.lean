import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Oriented lines cannot enter a compact set for good

Let a space be covered by coherently oriented open arcs, and let a compact set be such that an arc
which has entered it stays in it.  Running along finitely many arcs from a point of the compact
set, one of them comes back, so a closed cycle of arcs is reached.  That cycle is open and closed,
hence contains the starting point together with the arc behind it.  So no point of the compact set
has points outside it arbitrarily close behind it.

## Main results

* `CobordismLow.mem_of_forward_arcs`: the points just behind lie in the compact set.
-/

open Set Filter Topology

namespace CobordismLow

/-- A finite cycle of arcs, each running on to the start of the next, covers an open set. -/
theorem isOpen_arc_cycle {T : Type*} [TopologicalSpace T] {φ : T → ℝ → T}
    (ho : ∀ p a b, -2 ≤ a → b ≤ 2 → IsOpen (φ p '' Ioo a b))
    (hcoh : ∀ p q, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, φ p x = φ q y →
      ∀ x' < x, ∃ y' < y, φ q '' Ioo y' y ⊆ φ p '' Ioo x' x)
    {N c : ℕ → T} {s : ℕ → ℝ} (hs : ∀ i, s i ∈ Ioo (-1 : ℝ) 1) (hφs : ∀ i, φ (c i) (s i) = N i)
    (hsucc : ∀ i, N (i + 1) = φ (c i) 1) {a e : ℕ} (hae : a < e) (hper : N a = N e) :
    IsOpen (⋃ i ∈ Ico a e, φ (c i) '' Icc (s i) 1) := by
  set Z : Set T := ⋃ i ∈ Ico a e, φ (c i) '' Icc (s i) 1
  -- a node of the cycle has its two sides in the cycle
  have hnode : ∀ i ∈ Ico a e, ∀ j ∈ Ico a e, N (j + 1) = N i → Z ∈ 𝓝 (N i) := by
    intro i hi j hj hji
    obtain ⟨y, hy, hyZ⟩ := hcoh (c j) (c i) 1 ⟨by norm_num, le_rfl⟩ (s i)
      (Ioo_subset_Icc_self (hs i)) (by rw [← hsucc, hji, hφs]) (s j) (hs j).2
    have hlow : max y (-2) < s i := max_lt hy (by linarith [(hs i).1])
    refine mem_of_superset ((ho (c i) (max y (-2)) 1 (le_max_right _ _) (by norm_num)).mem_nhds
      ⟨s i, ⟨hlow, (hs i).2⟩, hφs i⟩) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_cases hus : s i ≤ u
    · exact mem_iUnion₂.2 ⟨i, hi, u, ⟨hus, hu.2.le⟩, rfl⟩
    · obtain ⟨v, hv, hvu⟩ := hyZ ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, not_le.1 hus⟩, rfl⟩
      exact mem_iUnion₂.2 ⟨j, hj, v, Ioo_subset_Icc_self hv, hvu⟩
  refine isOpen_iff_mem_nhds.2 fun z hz ↦ ?_
  obtain ⟨l, hl, x, hx, rfl⟩ := mem_iUnion₂.1 hz
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rw [← hsucc]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hl.2) with h | h
    · have h' : l + 1 = e := h
      rw [h', ← hper]
      exact hnode a ⟨le_rfl, hae⟩ l hl (by rw [h', hper])
    · exact hnode (l + 1) ⟨hl.1.trans (Nat.le_succ l), h⟩ l hl rfl
  · rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [hφs]
      rcases eq_or_lt_of_le hl.1 with rfl | h
      · exact hnode _ hl (e - 1) ⟨Nat.le_sub_one_of_lt hae, by omega⟩
          (by rw [show e - 1 + 1 = e by omega, hper])
      · exact hnode l hl (l - 1) ⟨Nat.le_sub_one_of_lt h, by have := hl.2; omega⟩
          (by rw [show l - 1 + 1 = l by omega])
    · refine mem_of_superset ((ho (c l) (s l) 1 (by linarith [(hs l).1])
        (by norm_num)).mem_nhds ⟨x, ⟨hx0, hx1⟩, rfl⟩) ?_
      exact fun _ ⟨u, hu, hu'⟩ ↦ mem_iUnion₂.2 ⟨l, hl, u, Ioo_subset_Icc_self hu, hu'⟩

/-- In a space with coherently oriented arcs, a compact set that no arc leaves in the forward
direction contains the points just behind each of its points. -/
theorem mem_of_forward_arcs {T : Type*} [TopologicalSpace T] [T2Space T] {X : Set T}
    (hX : IsCompact X) (φ : T → ℝ → T) (h0 : ∀ p, φ p 0 = p)
    (hc : ∀ p, ContinuousOn (φ p) (Icc (-2) 2))
    (ho : ∀ p a b, -2 ≤ a → b ≤ 2 → IsOpen (φ p '' Ioo a b))
    (hcoh : ∀ p q, ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1, φ p x = φ q y →
      ∀ x' < x, ∃ y' < y, φ q '' Ioo y' y ⊆ φ p '' Ioo x' x)
    (hfwd : ∀ p, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc s 1, φ p s ∈ X → φ p s' ∈ X)
    {b : T} (hb : b ∈ X) : ∀ᶠ u in 𝓝[<] 0, φ b u ∈ X := by
  obtain ⟨F, hF⟩ := hX.elim_finite_subcover (fun p ↦ φ p '' Ioo (-1) 1)
    (fun p ↦ ho p _ _ (by norm_num) (by norm_num))
    fun p _ ↦ mem_iUnion.2 ⟨p, 0, by norm_num, h0 p⟩
  have hsel : ∀ x : T, ∃ p : F, x ∈ X → ∃ s ∈ Ioo (-1 : ℝ) 1, φ p s = x := by
    obtain ⟨p₀, hp₀, -⟩ := mem_iUnion₂.1 (hF hb)
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨p, hp, s, hs, e⟩ := mem_iUnion₂.1 (hF hx)
      exact ⟨⟨p, hp⟩, fun _ ↦ ⟨s, hs, e⟩⟩
    · exact ⟨⟨p₀, hp₀⟩, fun h ↦ absurd h hx⟩
  choose k hk using hsel
  let N : ℕ → T := fun i ↦ (fun x ↦ φ (k x) 1)^[i] b
  have hsucc : ∀ i, N (i + 1) = φ (k (N i)) 1 :=
    fun i ↦ Function.iterate_succ_apply' _ i b
  have hN : ∀ i, N i ∈ X := by
    intro i
    induction i with
    | zero => exact hb
    | succ i ih =>
      obtain ⟨s, hs, e⟩ := hk _ ih
      rw [hsucc]
      exact hfwd _ s (Ioo_subset_Icc_self hs) 1 ⟨hs.2.le, le_rfl⟩ (e.symm ▸ ih)
  choose s hs hφs using fun i ↦ hk _ (hN i)
  -- some arc comes back
  obtain ⟨a, e, hae, hper⟩ : ∃ a e, a < e ∧ N a = N e := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun i ↦ k (N i)
    have heq : N (i + 1) = N (j + 1) := by rw [hsucc, hsucc, h]
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact ⟨_, _, Nat.succ_lt_succ h', heq⟩
    · exact ⟨_, _, Nat.succ_lt_succ h', heq.symm⟩
  let seg : ℕ → Set T := fun i ↦ φ (k (N i)) '' Icc (s i) 1
  have hsub : ∀ i, Icc (s i) 1 ⊆ Icc (-2 : ℝ) 2 :=
    fun i ↦ Icc_subset_Icc (by linarith [(hs i).1]) (by norm_num)
  let Z : Set T := ⋃ i ∈ Ico a e, seg i
  have hleft : ∀ i, N i ∈ seg i := fun i ↦ ⟨s i, ⟨le_rfl, (hs i).2.le⟩, hφs i⟩
  have hopen : IsOpen Z := isOpen_arc_cycle ho hcoh (c := fun i ↦ k (N i)) hs hφs hsucc hae hper
  have hclosed : IsClosed Z := (finite_Ico a e).isClosed_biUnion fun l _ ↦
    (isCompact_Icc.image_of_continuousOn ((hc _).mono (hsub l))).isClosed
  -- the cycle contains the starting point
  have hback : ∀ d, N (a - d) ∈ Z := by
    intro d
    induction d with
    | zero => exact mem_iUnion₂.2 ⟨a, ⟨le_rfl, hae⟩, hleft a⟩
    | succ d ih =>
      rcases Nat.eq_zero_or_pos (a - d) with h | h
      · rwa [show a - (d + 1) = a - d by omega]
      · refine ((isPreconnected_Icc.image _ ((hc _).mono (hsub _))).subset_isClopen
          ⟨hclosed, hopen⟩ ⟨N (a - d), ?_, ih⟩) (hleft _)
        refine ⟨1, ⟨(hs _).2.le, le_rfl⟩, ?_⟩
        rw [← hsucc, show a - (d + 1) + 1 = a - d by omega]
  have hbZ : Z ∈ 𝓝 (φ b 0) := hopen.mem_nhds (by simpa [N, h0] using hback a)
  filter_upwards [nhdsWithin_le_nhds
    ((hc b).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)) hbZ)] with u hu
  obtain ⟨l, -, x, hx, e'⟩ := mem_iUnion₂.1 hu
  rw [← e']
  exact hfwd _ _ (Ioo_subset_Icc_self (hs l)) x hx ((hφs l).symm ▸ hN l)

end CobordismLow
