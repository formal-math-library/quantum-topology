/-
Graded discs under the state circles.
-/
import Canon.Knot.StateSurface.Proofs.Model.Curves
import Canon.Lemmas.Jordan.Components
import Canon.Lemmas.SkeinStructure.StateSurface.LiftHomeo

/-!
# Discs under the state circles

Under each state circle hangs the disc inside it, at the depth given by the sum of the distances to
the circles inside it, counted where a point is inside. Nested discs have different depths and
near its rim a disc has the depth of the distance to the state circles. For a low link the bands
meet these discs in the corner segments only, so together they are an all-`A` state surface.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.depth`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.surface`
* `SkeinStructure.StateSurface.BoxSystem.IsLow`

## Main results

* `SkeinStructure.StateSurface.BoxSystem.exists_isLow`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.isAllAStateSurface`
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- The points outside the open unit disc form a connected set. -/
theorem isPreconnected_compl_ball : IsPreconnected (ball (0 : ℂ) 1)ᶜ := by
  have h : (ball (0 : ℂ) 1)ᶜ = closure (closedBall (0 : ℂ) 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ one_ne_zero]
  rw [h]
  exact (Jordan.isPreconnected_compl_closedBall 0 1).closure

/-- The point over a point of the plane projects to it, at its height. -/
theorem lift_inj {p q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    lift p a = lift q b ↔ p = q ∧ a = b :=
  (liftHomeo.injective.eq_iff (a := (p, a)) (b := (q, b))).trans Prod.ext_iff

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The height `δ` is **low**: over the boxes the bands of this height are nearer to the plane
than their shadows are to the state circles. -/
def IsLow (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ (x : D.crossings) (p : ℝ × ℝ), |p.1| + |p.2| < 1 →
    δ * profile (|p.1| + |p.2|) < infDist (X.box x p) X.stateCurves

/-- There are low heights. -/
theorem exists_isLow : ∃ δ, X.IsLow δ := by
  classical
  have := Fintype.ofFinite D.crossings
  obtain ⟨C, hC, hCle⟩ := exists_profile_le
  obtain ⟨κ, hκ, hanti⟩ := X.antilipschitz
  set T : Set (ℝ × ℝ) := {p | |p.1| + |p.2| ≤ 1}
  have hTw : T ⊆ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 := fun p (hp : |p.1| + |p.2| ≤ 1) =>
    ⟨abs_lt.1 (by linarith [abs_nonneg p.2]), abs_lt.1 (by linarith [abs_nonneg p.1])⟩
  have hT : IsCompact T :=
    isCompact_wide.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
      (hTw.trans (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hc : ∀ x, ∃ c > 0, ∀ p ∈ T, ∀ q ∈ X.otherPart x, c ≤ dist (X.box x p) q := by
    intro x
    obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist (hT.image (X.continuous_box x))
      (X.isCompact_otherPart x).isClosed
      (disjoint_left.2 fun _ ⟨p, hp, e⟩ hq => X.disjoint_otherPart (hTw hp) (e ▸ hq))
    refine ⟨r, hr, fun p hp q hq => ?_⟩
    have h1 := h _ ⟨p, hp, rfl⟩ q hq
    rw [edist_nndist, ENNReal.coe_lt_coe] at h1
    exact le_of_lt (show (r : ℝ) < dist (X.box x p) q from h1)
  choose c hc0 hcle using hc
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c₀ > 0, ∀ x, c₀ ≤ c x := by
    rcases isEmpty_or_nonempty D.crossings with he | he
    · exact ⟨1, one_pos, fun x => isEmptyElim x⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty c,
        (Finset.lt_inf'_iff _).2 fun x _ => hc0 x, fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩
  set k := min c₀ (κ / 2)
  have hk : 0 < k := lt_min hc₀ (by linarith)
  refine ⟨k / (2 * C), by positivity, fun x p hp => ?_⟩
  set s := |p.1| + |p.2| with hsdef
  have hs : 0 ≤ s := by positivity
  have h1 := hCle s (by rw [abs_of_nonneg hs]; exact hp.le)
  rw [abs_of_nonneg hs] at h1
  have hle : k * (1 - s) ≤ infDist (X.box x p) X.stateCurves := by
    have hne : X.stateCurves.Nonempty := ⟨_, X.box_cornerPath_mem x (s := 1) (τ := 0) (Or.inl rfl)
      ⟨by norm_num, by norm_num⟩⟩
    refine (le_infDist hne).2 fun q hq => ?_
    have hpw : p ∈ wide := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hTw hp.le)
    have hpath : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ τ ∈ Ioo (-1 : ℝ) 2,
        k * (1 - s) ≤ dist (X.box x p) (X.box x (cornerPath σ τ)) := by
      intro σ hσ τ hτ
      have h2 := hanti x p hpw _ (cornerPath_mem_wide hσ (Ioo_subset_Icc_self hτ))
      have h3 := one_le_cornerPath (τ := τ) hσ
      have h4 : 1 - s ≤ 2 * ‖p - cornerPath σ τ‖ := by
        have a := norm_fst_le (p - cornerPath σ τ)
        have b := norm_snd_le (p - cornerPath σ τ)
        rw [Real.norm_eq_abs, Prod.fst_sub] at a
        rw [Real.norm_eq_abs, Prod.snd_sub] at b
        have a' := abs_sub_abs_le_abs_sub (cornerPath σ τ).1 p.1
        have b' := abs_sub_abs_le_abs_sub (cornerPath σ τ).2 p.2
        rw [abs_sub_comm] at a' b'
        linarith
      rw [dist_eq_norm]
      change κ * ‖p - cornerPath σ τ‖ ≤ ‖X.box x p - X.box x (cornerPath σ τ)‖ at h2
      nlinarith [min_le_right c₀ (κ / 2), norm_nonneg (p - cornerPath σ τ)]
    rcases X.stateCurves_subset x hq with (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) | h
    · exact hpath 1 (Or.inl rfl) τ hτ
    · exact hpath (-1) (Or.inr rfl) τ hτ
    · nlinarith [hcle x p hp.le q h, hc₀le x, min_le_left c₀ (κ / 2)]
  calc k / (2 * C) * profile s ≤ k / (2 * C) * (C * (1 - s)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = k * (1 - s) / 2 := by field_simp
    _ < k * (1 - s) := by nlinarith
    _ ≤ _ := hle

variable {X}

namespace StateDiscs

variable (S : X.StateDiscs)

/-- A state circle. -/
def circle (j : Fin S.count) : Set (EuclideanSpace ℝ (Fin 2)) := S.param j '' sphere 0 1

/-- The closed disc inside a state circle. -/
def disc (j : Fin S.count) : Set (EuclideanSpace ℝ (Fin 2)) := S.param j '' closedBall 0 1

/-- The open disc inside a state circle. -/
def openDisc (j : Fin S.count) : Set (EuclideanSpace ℝ (Fin 2)) := S.param j '' ball 0 1

open Classical in
/-- The distance to a circle, inside it. -/
def gap (j : Fin S.count) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if q ∈ S.openDisc j then infDist q (S.circle j) else 0

open Classical in
/-- The depth of a disc: the sum of the distances to the circles inside it. -/
def depth (j : Fin S.count) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ k, if S.disc k ⊆ S.disc j then S.gap k q else 0

/-- The disc that hangs under a state circle. -/
def discMap (j : Fin S.count) (z : closedBall (0 : ℂ) 1) : EuclideanSpace ℝ (Fin 3) :=
  lift (S.param j z) (-S.depth j (S.param j z))

/-- The discs and the bands of height `δ`. -/
def surface (δ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ j, Set.range (S.discMap j)) ∪
    ⋃ x, band (X.box x) (fun s => δ * profile s) (fun s => -(δ * profile s))

/-- A circle is the rim of its disc. -/
theorem disc_eq (j : Fin S.count) : S.disc j = S.openDisc j ∪ S.circle j := by
  rw [disc, openDisc, circle, ← image_union, ball_union_sphere]

/-- An open disc is in the closed one. -/
theorem openDisc_subset_disc (j : Fin S.count) : S.openDisc j ⊆ S.disc j :=
  image_mono ball_subset_closedBall

/-- A circle is in its disc. -/
theorem circle_subset_disc (j : Fin S.count) : S.circle j ⊆ S.disc j :=
  image_mono sphere_subset_closedBall

/-- A circle does not meet its open disc. -/
theorem disjoint_openDisc_circle (j : Fin S.count) : Disjoint (S.openDisc j) (S.circle j) :=
  (disjoint_image_iff (S.param j).injective).2
    (disjoint_left.2 fun z hz hz' => by
      rw [mem_ball] at hz
      rw [mem_sphere] at hz'
      linarith)

/-- An open disc is open. -/
theorem isOpen_openDisc (j : Fin S.count) : IsOpen (S.openDisc j) :=
  (S.param j).isOpenMap _ isOpen_ball

/-- A closed disc is compact. -/
theorem isCompact_disc (j : Fin S.count) : IsCompact (S.disc j) :=
  (isCompact_closedBall _ _).image (S.param j).continuous

/-- The frontier of an open disc is its circle. -/
theorem frontier_openDisc (j : Fin S.count) : frontier (S.openDisc j) = S.circle j := by
  rw [openDisc, ← (S.param j).image_frontier, frontier_ball _ one_ne_zero, circle]

/-- The circles are nonempty. -/
theorem nonempty_circle (j : Fin S.count) : (S.circle j).Nonempty :=
  ⟨_, 1, mem_sphere_zero_iff_norm.2 norm_one, rfl⟩

/-- The circles are in the state circles. -/
theorem circle_subset (j : Fin S.count) : S.circle j ⊆ X.stateCurves := fun _ h =>
  S.iUnion_eq ▸ mem_iUnion.2 ⟨j, h⟩

/-- The interior of a closed disc is the open disc. -/
theorem interior_disc (j : Fin S.count) : interior (S.disc j) = S.openDisc j := by
  rw [disc, ← (S.param j).image_interior, interior_closedBall _ one_ne_zero, openDisc]

/-- A preconnected set off a circle lies inside it or outside it. -/
theorem subset_openDisc_or (j : Fin S.count) {T : Set (EuclideanSpace ℝ (Fin 2))}
    (hT : IsPreconnected T) (hd : Disjoint T (S.circle j)) :
    T ⊆ S.openDisc j ∨ T ⊆ (S.disc j)ᶜ :=
  hT.subset_or_subset (S.isOpen_openDisc j) (S.isCompact_disc j).isClosed.isOpen_compl
    (disjoint_left.2 fun _ h h' => h' (S.openDisc_subset_disc j h))
    fun q hq => (em (q ∈ S.disc j)).imp
      (fun h => (S.disc_eq j ▸ h).resolve_right (disjoint_left.1 hd hq)) id

/-- The circles are connected. -/
theorem isPreconnected_circle (j : Fin S.count) : IsPreconnected (S.circle j) :=
  (isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 1).image _
    (S.param j).continuous.continuousOn

/-- A circle inside another has its disc inside it. -/
theorem disc_subset_openDisc {j k : Fin S.count} (h : S.circle k ⊆ S.openDisc j) :
    S.disc k ⊆ S.openDisc j := by
  have hd : Disjoint (S.param j '' (ball 0 1)ᶜ) (S.circle k) :=
    disjoint_left.2 fun _ hq hq' => by
      obtain ⟨z, hz, rfl⟩ := hq
      obtain ⟨w, hw, he⟩ := h hq'
      exact hz ((S.param j).injective he ▸ hw)
  rcases S.subset_openDisc_or k
    (isPreconnected_compl_ball.image _ (S.param j).continuous.continuousOn) hd with h1 | h1
  · refine absurd ?_ (NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2)))
    refine ((S.isCompact_disc j).union (S.isCompact_disc k)).isBounded.subset fun q _ => ?_
    obtain ⟨z, rfl⟩ := (S.param j).surjective q
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · exact Or.inl ⟨z, ball_subset_closedBall hz, rfl⟩
    · exact Or.inr (S.openDisc_subset_disc k (h1 ⟨z, hz, rfl⟩))
  · intro q hq
    obtain ⟨z, rfl⟩ := (S.param j).surjective q
    by_contra hz
    exact h1 ⟨z, fun hb => hz ⟨z, hb, rfl⟩, rfl⟩ hq

/-- Two discs are nested or disjoint. -/
theorem nested_or_disjoint {j k : Fin S.count} (hjk : j ≠ k) :
    S.disc k ⊆ S.openDisc j ∨ S.disc j ⊆ S.openDisc k ∨ Disjoint (S.disc j) (S.disc k) := by
  have hjd : Disjoint (S.circle j) (S.circle k) := S.disjoint hjk
  rcases S.subset_openDisc_or j (S.isPreconnected_circle k) hjd.symm with h | h
  · exact Or.inl (S.disc_subset_openDisc h)
  rcases S.subset_openDisc_or k (S.isPreconnected_circle j) hjd with h' | h'
  · exact Or.inr (Or.inl (S.disc_subset_openDisc h'))
  refine Or.inr (Or.inr ?_)
  have hd : Disjoint (S.disc j) (S.circle k) := disjoint_left.2 fun q hq hq' => h hq' hq
  rcases S.subset_openDisc_or k ((convex_closedBall 0 1).isPreconnected.image _
    (S.param j).continuous.continuousOn) hd with h1 | h1
  · obtain ⟨q, hq⟩ := S.nonempty_circle j
    exact absurd (S.openDisc_subset_disc k (h1 (S.circle_subset_disc j hq))) (h' hq)
  · exact disjoint_left.2 fun q hq hq' => h1 hq hq'

/-- The inside distance to a circle is continuous. -/
theorem continuous_gap (j : Fin S.count) : Continuous (S.gap j) := by
  classical
  show Continuous fun q => if q ∈ S.openDisc j then infDist q (S.circle j) else 0
  refine Continuous.if (fun q hq => ?_) (continuous_infDist_pt _) continuous_const
  exact infDist_zero_of_mem (S.frontier_openDisc j ▸ hq)

/-- The inside distance is not negative. -/
theorem gap_nonneg (j : Fin S.count) (q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ S.gap j q := by
  rw [gap]
  split_ifs
  exacts [infDist_nonneg, le_rfl]

/-- The depth is continuous. -/
theorem continuous_depth (j : Fin S.count) : Continuous (S.depth j) := by
  classical
  refine continuous_finsetSum _ fun k _ => ?_
  split_ifs
  exacts [S.continuous_gap k, continuous_const]

/-- The depth is not negative. -/
theorem depth_nonneg (j : Fin S.count) (q : EuclideanSpace ℝ (Fin 2)) : 0 ≤ S.depth j q :=
  Finset.sum_nonneg fun k _ => by
    split_ifs
    exacts [S.gap_nonneg k q, le_rfl]

/-- A disc inside another one is in its open disc or is the same. -/
theorem eq_or_subset_openDisc {j k : Fin S.count} (h : S.disc k ⊆ S.disc j) :
    k = j ∨ S.disc k ⊆ S.openDisc j := by
  rcases eq_or_ne j k with rfl | hjk
  · exact Or.inl rfl
  rcases S.nested_or_disjoint hjk with h' | h' | h'
  · exact Or.inr h'
  · obtain ⟨q, hq⟩ := S.nonempty_circle k
    have hj : q ∈ S.disc j := h (S.circle_subset_disc k hq)
    exact absurd hq (disjoint_left.1 (S.disjoint_openDisc_circle k) (h' hj))
  · obtain ⟨q, hq⟩ := S.nonempty_circle k
    have hk : q ∈ S.disc k := S.circle_subset_disc k hq
    exact absurd hk (disjoint_left.1 h' (h hk))

/-- Near a state circle its depth is the inside distance to it alone. -/
theorem eventually_depth_eq {j : Fin S.count} {q₀ : EuclideanSpace ℝ (Fin 2)}
    (h : q₀ ∈ S.circle j) : ∀ᶠ q in 𝓝 q₀, S.depth j q = S.gap j q := by
  classical
  have hev : ∀ᶠ q in 𝓝 q₀, ∀ k, S.disc k ⊆ S.disc j → k ≠ j → q ∉ S.disc k := by
    refine eventually_all.2 fun k => ?_
    by_cases hk : S.disc k ⊆ S.disc j ∧ k ≠ j
    · have hq₀ : q₀ ∉ S.disc k := fun hc => disjoint_left.1 (S.disjoint_openDisc_circle j)
        (((S.eq_or_subset_openDisc hk.1).resolve_left hk.2) hc) h
      filter_upwards [(S.isCompact_disc k).isClosed.isOpen_compl.mem_nhds hq₀] with q hq _ _
      exact hq
    · exact Filter.Eventually.of_forall fun q h1 h2 => absurd ⟨h1, h2⟩ hk
  filter_upwards [hev] with q hq
  rw [depth, Finset.sum_eq_single j ?_ (by simp)]
  · exact if_pos subset_rfl
  · intro k _ hk
    split_ifs with h1
    · rw [gap, if_neg fun h2 => hq k h1 hk (S.openDisc_subset_disc k h2)]
    · rfl

/-- On its circle a disc has depth zero. -/
theorem depth_eq_zero {j : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)} (h : q ∈ S.circle j) :
    S.depth j q = 0 := by
  rw [(S.eventually_depth_eq h).self_of_nhds, gap,
    if_neg fun hc => disjoint_left.1 (S.disjoint_openDisc_circle j) hc h]

/-- Inside, a disc is at least as deep as the distance to the state circles. -/
theorem infDist_le_depth {j : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)} (h : q ∈ S.openDisc j) :
    infDist q X.stateCurves ≤ S.depth j q := by
  classical
  refine le_trans (infDist_le_infDist_of_subset (S.circle_subset j) (S.nonempty_circle j)) ?_
  refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun k =>
    if S.disc k ⊆ S.disc j then S.gap k q else 0) (fun k _ => ?_) (Finset.mem_univ j))
  · simp only [subset_rfl, if_true, gap, if_pos h]
  · split_ifs
    exacts [S.gap_nonneg k q, le_rfl]

/-- Inside, the depth is positive. -/
theorem depth_pos {j : Fin S.count} {q : EuclideanSpace ℝ (Fin 2)} (h : q ∈ S.openDisc j) :
    0 < S.depth j q := by
  classical
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k =>
    if S.disc k ⊆ S.disc j then S.gap k q else 0) (fun k _ => ?_) (Finset.mem_univ j))
  · simp only [subset_rfl, if_true, gap, if_pos h]
    exact (((isCompact_sphere (0 : ℂ) 1).image (S.param j).continuous).isClosed
      |>.notMem_iff_infDist_pos (S.nonempty_circle j)).1
      (disjoint_left.1 (S.disjoint_openDisc_circle j) h)
  · split_ifs
    exacts [S.gap_nonneg k q, le_rfl]

/-- An inner disc is less deep. -/
theorem depth_lt {j k : Fin S.count} (h : S.disc k ⊆ S.openDisc j)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ S.disc k) : S.depth k q < S.depth j q := by
  classical
  have hjk : ¬ S.disc j ⊆ S.disc k := fun hc => by
    obtain ⟨w, hw⟩ := S.nonempty_circle j
    exact disjoint_left.1 (S.disjoint_openDisc_circle j) (h (hc (S.circle_subset_disc j hw))) hw
  refine Finset.sum_lt_sum (fun l _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · by_cases hl : S.disc l ⊆ S.disc k
    · rw [if_pos hl, if_pos (hl.trans (h.trans (S.openDisc_subset_disc j)))]
    · rw [if_neg hl]
      split_ifs
      exacts [S.gap_nonneg l q, le_rfl]
  · rw [if_neg hjk, if_pos subset_rfl, gap, if_pos (h hq)]
    exact (((isCompact_sphere (0 : ℂ) 1).image (S.param j).continuous).isClosed
      |>.notMem_iff_infDist_pos (S.nonempty_circle j)).1
      (disjoint_left.1 (S.disjoint_openDisc_circle j) (h hq))

/-- The discs with the bands of a low height are an all-`A` state surface of a link with these
boxes. -/
theorem isAllAStateSurface {δ : ℝ} (hδ : X.IsLow δ)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : D.IsProjectionOf L)
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) (fun s => δ * profile s)
      (fun s => -(δ * profile s))) :
    D.IsAllAStateSurface L (S.surface δ) := by
  refine ⟨hL, X.box, fun _ s => δ * profile s, fun _ s => -(δ * profile s), hbox,
    fun x y hxy => (X.disjoint_box hxy).mono (image_mono square_subset_wide)
      (image_mono square_subset_wide), fun p hp hout => ?_, S.count, S.discMap, fun j => ?_,
    fun j => ?_, fun j k hjk => disjoint_left.2 ?_, fun j z => ?_, ?_, fun j x => ?_, rfl⟩
  · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hp
    rw [← hL.1 i r] at hout
    rw [hflat i r hout]
    simp [lift]
  · have hc : Continuous (S.discMap j) := liftHomeo.continuous.comp
      (((S.param j).continuous.comp continuous_subtype_val).prodMk
        ((S.continuous_depth j).comp ((S.param j).continuous.comp continuous_subtype_val)).neg)
    exact (hc.isClosedEmbedding fun z w h =>
      Subtype.ext ((S.param j).injective (lift_inj.1 h).1)).isEmbedding
  · refine ⟨fun p => liftHomeo (S.param j p.1, p.2 - S.depth j (S.param j p.1)),
      liftHomeo.isOpenEmbedding.comp ?_, fun z => by simp [liftHomeo, discMap]⟩
    let sh : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) × ℝ :=
      { toFun := fun p => (S.param j p.1, p.2 - S.depth j (S.param j p.1))
        invFun := fun p => ((S.param j).symm p.1, p.2 + S.depth j p.1)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        continuous_toFun := ((S.param j).continuous.comp continuous_fst).prodMk
          (continuous_snd.sub
            ((S.continuous_depth j).comp ((S.param j).continuous.comp continuous_fst)))
        continuous_invFun := ((S.param j).symm.continuous.comp continuous_fst).prodMk
          (continuous_snd.add ((S.continuous_depth j).comp continuous_fst)) }
    exact sh.isOpenEmbedding
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    obtain ⟨he, hh⟩ := lift_inj.1 hw
    rw [he, neg_inj] at hh
    have hz : S.param j z ∈ S.disc j := ⟨z, z.2, rfl⟩
    have hz' : S.param j z ∈ S.disc k := he ▸ ⟨w, w.2, rfl⟩
    rcases S.nested_or_disjoint hjk with h | h | h
    · exact absurd hh (S.depth_lt h hz').ne
    · exact absurd hh (S.depth_lt h hz).ne'
    · exact disjoint_left.1 h hz hz'
  · have h2 : S.discMap j z 2 = -S.depth j (S.param j z) := by simp [discMap, lift]
    rw [h2]
    refine ⟨neg_nonpos.2 (S.depth_nonneg j _), fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have hball : (z : ℂ) ∈ ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hne)
      have := S.depth_pos (j := j) (q := S.param j z) ⟨_, hball, rfl⟩
      linarith
    · rw [S.depth_eq_zero ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩, neg_zero]
  · change (⋃ j, S.discMap j '' {z | ‖(z : ℂ)‖ = 1}) = (fun q => lift q 0) '' X.stateCurves
    rw [← S.iUnion_eq, image_iUnion]
    refine iUnion_congr fun j => ?_
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, by
        rw [discMap, S.depth_eq_zero ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, neg_zero]⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, by
        rw [discMap, S.depth_eq_zero ⟨z, hz, rfl⟩, neg_zero]⟩
  · rintro p ⟨⟨z, rfl⟩, s, hs, u, hu, he⟩
    obtain ⟨hq, hh⟩ := lift_inj.1 he
    set P : ℝ × ℝ := ((1 - u) * s, -(u * s)) with hP
    have hP1 : |P.1| + |P.2| = |s| := by
      rw [hP, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1]
      ring
    simp only [profile_neg] at hh
    rcases (abs_le.2 ⟨hs.1, hs.2⟩ : |s| ≤ 1).lt_or_eq with hlt | heq
    · exfalso
      have h1 := hδ.2 x P (hP1 ▸ hlt)
      rw [hP1, show profile |s| = profile s by
        rcases abs_choice s with e | e <;> rw [e]
        exact profile_neg s, ← hq] at h1
      have hnot : S.param j z ∉ X.stateCurves := fun hc => by
        rw [infDist_zero_of_mem hc] at h1
        nlinarith [mul_nonneg hδ.1.le (profile_nonneg s)]
      have hball : S.param j z ∈ S.openDisc j :=
        ((Set.ext_iff.1 (S.disc_eq j) _).1 ⟨z, z.2, rfl⟩).resolve_right
          fun hc => hnot (S.circle_subset j hc)
      have h2 := S.infDist_le_depth hball
      nlinarith [mul_nonneg hδ.1.le (profile_nonneg s), hu.2]
    · have hs1 : s = 1 ∨ s = -1 := eq_or_eq_neg_of_abs_eq heq
      refine ⟨X.box x P, ⟨P, ⟨s, u, hs1, hu, rfl⟩, rfl⟩, ?_⟩
      rw [profile_eq_zero heq.ge] at hh
      rw [discMap, lift_inj]
      exact ⟨hq.symm, by rw [hh]; ring⟩

end StateDiscs

end BoxSystem

end SkeinStructure.StateSurface
