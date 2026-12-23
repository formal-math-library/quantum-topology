/-
The space between two levels cut along the expanded factors of the rest points.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.RestPointBox

/-!
# Boxes for a critical level

A height increases along a flow on a compact space and its fixed points between two levels are
linear rest points at one level.  There are disjoint boxes about them such that, in the points
that lie below a slightly higher level or flow forward into a box, the expanded factor of each box
is closed and invariant forwards, and the points outside all of them flow backwards below the
level.

## Main definitions

* `Sutured.EndFlow.levelSpace`: the points below a height or flowing forwards into a box.
* `Sutured.EndFlow.levelCut`: that space without the cores of some of the boxes.
* `Sutured.EndFlow.IsLevel`: the properties of the boxes and of the two nearby heights.

## Main results

* `Sutured.EndFlow.exists_isLevel`: such boxes exist.
* `Sutured.EndFlow.IsLevel.deformsTo_levelCut`: without all cores the space deforms onto a
  sublevel set below the level.
-/

open Set Filter Topology Metric HandleCalculus
open Canon.FlowAttractor

noncomputable section

namespace Sutured.EndFlow

variable {X : Type} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ} {J : Type} {p : J → X}
  {Eu Es : J → Type}
  [∀ j, NormedAddCommGroup (Eu j)] [∀ j, NormedSpace ℝ (Eu j)]
  [∀ j, NormedAddCommGroup (Es j)] [∀ j, NormedSpace ℝ (Es j)]
  (ψ : ∀ j, LinearRestPoint φ (p j) (Eu j) (Es j))

/-- The open box of radius `r j` at the rest point `p j`. -/
def openBox (r : J → ℝ) (j : J) : Set X := (ψ j).toFun '' (ball 0 (r j) ×ˢ ball 0 (r j))

/-- The closed disc of radius `r j` of the expanded factor at the rest point `p j`. -/
def boxCore (r : J → ℝ) (j : J) : Set X := (ψ j).toFun '' (closedBall 0 (r j) ×ˢ {0})

/-- The points below the height `top` and those that flow forwards into a box. -/
def levelSpace (f : X → ℝ) (r : J → ℝ) (top : ℝ) : Set X :=
  {x | f x < top} ∪ ⋃ j, {x | ∃ t, 0 ≤ t ∧ φ t x ∈ openBox ψ r j}

/-- The level space without the cores of the boxes that are not in `K`. -/
def levelCut (f : X → ℝ) (r : J → ℝ) (top : ℝ) (K : Finset J) : Set X :=
  levelSpace ψ f r top \ ⋃ j ∈ {j | j ∉ K}, boxCore ψ r j

/-- The boxes of radii `r` with sides of width `s` and the heights `bot < c < top` serve the
level `c` between `a` and `b`. -/
structure IsLevel (f : X → ℝ) (a b c : ℝ) (r s : J → ℝ) (top bot : ℝ) : Prop where
  le_bot : a ≤ bot
  bot_lt : bot < c
  lt_top : c < top
  top_le : top ≤ b
  pos : ∀ j, 0 < r j
  le_radius : ∀ j, r j ≤ (ψ j).radius
  pos' : ∀ j, 0 < s j
  le : ∀ j, s j ≤ r j
  box_le : ∀ j, ∀ z ∈ openBox ψ r j, f z ≤ b
  core_above : ∀ j, ∀ z ∈ boxCore ψ r j, c ≤ f z
  rim_notMem : ∀ j, ∀ a : Eu j, ‖a‖ = r j → (ψ j).toFun (a, 0) ∉ levelSpace ψ f r top
  disjoint_core : ∀ i j, i ≠ j → Disjoint (boxCore ψ r i) (openBox ψ r j)
  mem_core_or_exit : ∀ j, ∀ a : Eu j, ‖a‖ < r j → ∀ t, 0 ≤ t →
    φ t ((ψ j).toFun (a, 0)) ∈ boxCore ψ r j ∨
      ∃ a' : Eu j, ∃ t' : ℝ, 0 ≤ t' ∧ ‖a'‖ = r j ∧
        φ t ((ψ j).toFun (a, 0)) = φ t' ((ψ j).toFun (a', 0))
  side_below : ∀ j, ∀ a : Eu j, ∀ b' : Es j, ‖a‖ ≤ s j → ‖b'‖ = r j →
    f ((ψ j).toFun (a, b')) < bot

section

variable [T2Space X] [Fintype J]
  [∀ j, FiniteDimensional ℝ (Eu j)] [∀ j, FiniteDimensional ℝ (Es j)]

/-- Boxes for a level exist. -/
theorem exists_isLevel (hf : Continuous f) (hφ : φ.Increases f) {a b c : ℝ} (hac : a < c)
    (hcb : c < b) (hp : Function.Injective p) (hlevel : ∀ j, f (p j) = c)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∈ Icc a b → z ∈ range p) :
    ∃ r s top bot, IsLevel ψ f a b c r s top bot := by
  have := fun j => FiniteDimensional.proper ℝ (Eu j)
  have := fun j => FiniteDimensional.proper ℝ (Es j)
  obtain ⟨U₀, hU₀, hdisj⟩ := (finite_range p).t2_separation
  have hU : ∀ j, U₀ (p j) ∩ f ⁻¹' Ioo a b ∈ 𝓝 (p j) := fun j =>
    (((hU₀ (p j)).2.inter (isOpen_Ioo.preimage hf)).mem_nhds
      ⟨(hU₀ (p j)).1, by simp [hlevel, hac, hcb]⟩)
  have honly : ∀ j, ∀ z ∈ U₀ (p j) ∩ f ⁻¹' Ioo a b, (∀ t, φ t z = z) → z = p j := by
    rintro j z ⟨hz, hzf⟩ hzfix
    obtain ⟨i, rfl⟩ := hfix z hzfix (Ioo_subset_Icc_self hzf)
    by_contra hne
    exact (hdisj (mem_range_self i) (mem_range_self j) hne).le_bot ⟨(hU₀ _).1, hz⟩
  choose R m hexit hRU using fun j => exists_isExit (ψ j) hf hφ (hU j) (honly j)
  obtain ⟨m₀, hm₀, hm₀le⟩ := (finite_range m).isCompact.exists_forall_le'
    continuousOn_id (a := c) (by rintro _ ⟨j, rfl⟩; rw [← hlevel j]; exact (hexit j).lt_bound)
  choose r s hbox using fun j => exists_isBox (ψ j) hf hφ (hexit j)
    (m' := min m₀ b) (by rw [hlevel j]; exact lt_min hm₀ hcb)
    ((min_le_left _ _).trans (hm₀le _ (mem_range_self j)))
  have hbox' : ∀ j, openBox ψ r j ⊆ (ψ j).toFun '' (closedBall 0 (r j) ×ˢ closedBall 0 (r j)) :=
    fun j => image_mono (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hboxU : ∀ j, ∀ z ∈ openBox ψ r j, z ∈ U₀ (p j) := fun j z hz =>
    (hRU j (image_mono (Set.prod_mono (closedBall_subset_closedBall (hbox j).lt.le)
      (closedBall_subset_closedBall (hbox j).lt.le)) (hbox' j hz))).1
  have hsep : ∀ {i j}, i ≠ j → ∀ a, ‖a‖ ≤ R i → (ψ i).toFun (a, 0) ∉ openBox ψ r j :=
    fun {i j} hij a ha h => (hdisj (mem_range_self i) (mem_range_self j) (hp.ne hij)).le_bot
      ⟨(hRU i ⟨(a, 0), ⟨mem_closedBall_zero_iff.2 ha, mem_closedBall_self (hexit i).pos.le⟩,
        rfl⟩).1, hboxU j _ h⟩
  obtain ⟨u, hu, hule⟩ : ∃ u, c < u ∧ ∀ z ∈ ⋃ j, (fun a => (ψ j).toFun (a, 0)) '' sphere 0 (r j),
      u ≤ f z := (isCompact_iUnion fun j => (isCompact_sphere _ _).image
        (f := fun a => (ψ j).toFun (a, (0 : Es j)))
        ((ψ j).isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))).exists_forall_le'
          (f := f) hf.continuousOn (a := c)
      fun z hz => by
        obtain ⟨j, a, ha, rfl⟩ := mem_iUnion.1 hz
        rw [← hlevel j]
        exact (hbox j).rim_above a (mem_sphere_zero_iff_norm.1 ha)
  obtain ⟨l, hl, hlle⟩ : ∃ l, -c < l ∧ ∀ z ∈ ⋃ j, (ψ j).toFun ''
      (closedBall 0 (s j) ×ˢ sphere 0 (r j)), l ≤ -f z :=
    (isCompact_iUnion fun j => ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).image
      (ψ j).isOpenEmbedding.continuous).exists_forall_le' (f := fun z => -f z)
      hf.neg.continuousOn (a := -c) fun z hz => by
        obtain ⟨j, ⟨a, b'⟩, ⟨ha, hb'⟩, rfl⟩ := mem_iUnion.1 hz
        rw [← hlevel j, neg_lt_neg_iff]
        exact (hbox j).side_below a b' (mem_closedBall_zero_iff.1 ha)
          (mem_sphere_zero_iff_norm.1 hb')
  refine ⟨r, s, min u b, max a ((-l + c) / 2), le_max_left _ _, max_lt hac (by linarith),
    lt_min hu hcb, min_le_right _ _, fun j => (hbox j).pos, fun j => (hbox j).le_radius,
    fun j => (hbox j).pos', fun j => (hbox j).le,
    fun j z hz => ((hbox j).lt_bound z (hbox' j hz)).le.trans (min_le_right _ _),
    fun j z hz => ?_, fun j a ha h => ?_, fun i j hij => Set.disjoint_left.2 ?_,
    fun j a ha t ht => ?_, fun j a b' ha hb' => ?_⟩
  · obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩ := hz
    obtain rfl : b' = 0 := hb'
    rcases eq_or_ne a' 0 with rfl | hne
    · rw [Prod.mk_zero_zero, (ψ j).map_zero, hlevel]
    · rw [← hlevel j]
      exact ((hexit j).above a' ((mem_closedBall_zero_iff.1 ha').trans (hbox j).lt.le) hne).le
  · rcases h with h | h
    · exact absurd ((show f ((ψ j).toFun (a, 0)) < min u b from h).trans_le (min_le_left _ _))
        (not_lt.2 (hule _ (mem_iUnion.2 ⟨j, a, mem_sphere_zero_iff_norm.2 ha, rfl⟩)))
    · obtain ⟨i, t, ht, hi⟩ := mem_iUnion.1 h
      rcases (hbox j).rim_leaves a ha t ht with hhigh | ⟨a', hra, haR, he⟩
      · exact absurd hhigh (not_le.2 ((hbox i).lt_bound _ (hbox' i hi)))
      rw [he] at hi
      rcases eq_or_ne j i with rfl | hij
      · obtain ⟨⟨a'', b''⟩, ⟨ha'', -⟩, hee⟩ := hi
        have e := congrArg Prod.fst ((ψ j).isOpenEmbedding.injective hee)
        simp only at e
        rw [mem_ball_zero_iff, e] at ha''
        linarith
      · exact hsep hij a' haR hi
  · rintro _ ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩
    obtain rfl : b' = 0 := hb'
    exact hsep hij a' ((mem_closedBall_zero_iff.1 ha').trans (hbox i).lt.le)
  · rcases (hbox j).mem_core_or_exit ha ht with ⟨a', ha', he⟩ | h
    · exact .inl ⟨(a', 0), ⟨mem_closedBall_zero_iff.2 ha'.le, rfl⟩, he.symm⟩
    · exact .inr h
  · have := hlle _ (mem_iUnion.2 ⟨j, (a, b'), ⟨mem_closedBall_zero_iff.2 ha,
      mem_sphere_zero_iff_norm.2 hb'⟩, rfl⟩)
    exact lt_max_of_lt_right (by linarith)

end

variable {ψ} {a b c : ℝ} {r s : J → ℝ} {top bot : ℝ}

/-- The level space is open. -/
theorem isOpen_levelSpace (hf : Continuous f) : IsOpen (levelSpace ψ f r top) := by
  refine (isOpen_lt hf continuous_const).union (isOpen_iUnion fun j => ?_)
  rw [show {x | ∃ t, 0 ≤ t ∧ φ t x ∈ openBox ψ r j} =
      ⋃ t : {t : ℝ // 0 ≤ t}, φ t ⁻¹' openBox ψ r j by ext x; simp]
  exact isOpen_iUnion fun t =>
    (((ψ j).isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_ball)).preimage
      (φ.continuous_toFun _))

/-- The boxes lie in the level space. -/
theorem openBox_subset (j : J) : openBox ψ r j ⊆ levelSpace ψ f r top := fun x hx =>
  .inr (mem_iUnion.2 ⟨j, 0, le_rfl, by simpa using hx⟩)

/-- The level space is invariant backwards. -/
theorem flow_neg_mem_levelSpace (hφ : φ.Increases f) {x : X} (hx : x ∈ levelSpace ψ f r top)
    {t : ℝ} (ht : 0 ≤ t) : φ (-t) x ∈ levelSpace ψ f r top := by
  rcases hx with hx | hx
  · exact .inl ((hφ.le_self (by linarith) x).trans_lt hx)
  · obtain ⟨j, t', ht', hj⟩ := mem_iUnion.1 hx
    exact .inr (mem_iUnion.2 ⟨j, t' + t, add_nonneg ht' ht, by rw [← φ.map_add]; simpa using hj⟩)

variable (hL : IsLevel ψ f a b c r s top bot)
include hL

/-- The level space lies below the upper height. -/
theorem IsLevel.levelSpace_le (hφ : φ.Increases f) : levelSpace ψ f r top ⊆ {x | f x ≤ b} := by
  rintro x (hx | hx)
  · exact (show f x < top from hx).le.trans hL.top_le
  · obtain ⟨j, t, ht, hj⟩ := mem_iUnion.1 hx
    exact (hφ.self_le ht x).trans (hL.box_le j _ hj)

/-- In the level space a core lies in its box. -/
theorem IsLevel.mem_openBox_of_mem_core {j : J} {z : X} (hz : z ∈ boxCore ψ r j)
    (hz' : z ∈ levelSpace ψ f r top) : z ∈ openBox ψ r j := by
  obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, rfl⟩ := hz
  obtain rfl : b' = 0 := hb'
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 ha') with he | hlt
  · exact absurd hz' (hL.rim_notMem j a' he)
  · exact ⟨(a', 0), ⟨mem_ball_zero_iff.2 hlt, mem_ball_self (hL.pos j)⟩, rfl⟩

/-- In the level space a core is invariant forwards. -/
theorem IsLevel.mem_core_of_flow (hφ : φ.Increases f) {j : J} {x : X}
    (hx : x ∈ levelSpace ψ f r top) {t : ℝ} (ht : 0 ≤ t) (h : φ (-t) x ∈ boxCore ψ r j) :
    x ∈ boxCore ψ r j := by
  have hy := flow_neg_mem_levelSpace hφ hx ht
  obtain ⟨⟨a', b'⟩, ⟨ha', hb'⟩, he⟩ := h
  obtain rfl : b' = 0 := hb'
  rw [← he] at hy
  have hxe : φ t ((ψ j).toFun (a', 0)) = x := by
    rw [he, ← φ.map_add, add_neg_cancel, φ.map_zero_apply]
  have halt : ‖a'‖ < r j := lt_of_le_of_ne (mem_closedBall_zero_iff.1 ha') fun h =>
    hL.rim_notMem j a' h hy
  rcases hL.mem_core_or_exit j a' halt t ht with hin | ⟨a'', t', ht', ha'', he'⟩
  · rwa [hxe] at hin
  · refine absurd ?_ (hL.rim_notMem j a'' ha'')
    have h1 := flow_neg_mem_levelSpace hφ hx ht'
    rwa [← hxe, he', ← φ.map_add, neg_add_cancel, φ.map_zero_apply] at h1

variable [CompactSpace X]

/-- Without all the cores the level space deforms onto a sublevel set below the level. -/
theorem IsLevel.deformsTo_levelCut (hf : Continuous f) (hφ : φ.Increases f)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∈ Icc a b → z ∈ range p) :
    DeformsTo (levelCut ψ f r top ∅) {x | f x ≤ bot} := by
  refine hφ.deformsTo_sublevel hf (fun x hx => ?_) (fun x hx t ht => ?_) fun x hx hbx => ?_
  · refine ⟨.inl ((show f x ≤ bot from hx).trans_lt (hL.bot_lt.trans hL.lt_top)), fun hmem => ?_⟩
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hmem
    exact absurd ((hL.core_above j x hj).trans hx) (not_le.2 hL.bot_lt)
  · refine ⟨flow_neg_mem_levelSpace hφ hx.1 ht, fun hmem => hx.2 ?_⟩
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 hmem
    exact mem_iUnion₂.2 ⟨j, hj, hL.mem_core_of_flow hφ hx.1 ht hj'⟩
  · let N : J → Set X := fun j => (ψ j).toFun '' (ball 0 (s j) ×ˢ ball 0 (r j))
    have hNo : IsOpen (⋃ j, N j) := isOpen_iUnion fun j =>
      (ψ j).isOpenEmbedding.isOpenMap _ (isOpen_ball.prod isOpen_ball)
    have hK : IsCompact (f ⁻¹' Icc bot b \ ⋃ j, N j) :=
      ((isClosed_Icc.preimage hf).sdiff hNo).isCompact
    obtain ⟨t, ht, hout⟩ := hφ.exists_flow_notMem hf hK (fun z hz hzfix => by
      obtain ⟨j, rfl⟩ := hfix z hzfix ⟨hL.le_bot.trans hz.1.1, hz.1.2⟩
      exact hz.2 (mem_iUnion.2 ⟨j, 0, ⟨mem_ball_self (hL.pos' j), mem_ball_self (hL.pos j)⟩,
        (ψ j).map_zero⟩)) x
    by_cases hlow : f (φ (-t) x) < bot
    · exact ⟨t, ht, hlow⟩
    have hhigh : f (φ (-t) x) ≤ b :=
      (hφ.le_self (by linarith) x).trans (hL.levelSpace_le hφ hx.1)
    obtain ⟨j, ⟨a', b'⟩, ⟨ha, hb'⟩, he⟩ : ∃ j, φ (-t) x ∈ N j :=
      mem_iUnion.1 (by_contra fun hn => hout ⟨⟨not_lt.1 hlow, hhigh⟩, hn⟩)
    rw [mem_ball_zero_iff] at ha hb'
    have hb0 : 0 < ‖b'‖ := norm_pos_iff.2 fun h0 => hx.2 <| mem_iUnion₂.2 ⟨j, by simp,
      hL.mem_core_of_flow hφ hx.1 ht
        ⟨(a', b'), ⟨mem_closedBall_zero_iff.2 (ha.le.trans (hL.le j)), h0⟩, he⟩⟩
    have hs0 : 0 ≤ Real.log (r j / ‖b'‖) := Real.log_nonneg ((one_le_div hb0).2 hb'.le)
    have hexp : ‖b'‖ * Real.exp (Real.log (r j / ‖b'‖)) = r j := by
      rw [Real.exp_log (div_pos (hL.pos j) hb0), mul_div_cancel₀ _ hb0.ne']
    refine ⟨t + Real.log (r j / ‖b'‖), add_nonneg ht hs0, ?_⟩
    rw [neg_add_rev, φ.map_add, ← he, map_neg_flow (ψ j) hs0
      ((ha.le.trans (hL.le j)).trans (hL.le_radius j)) (hexp.le.trans (hL.le_radius j))]
    refine hL.side_below j _ _ ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg a')
        (Real.exp_le_one_iff.2 (by linarith))).trans ha.le
    · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp, mul_comm]
      exact hexp

end Sutured.EndFlow

end
