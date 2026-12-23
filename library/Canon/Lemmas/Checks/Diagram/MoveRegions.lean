/-
The regions of the plane that the Reidemeister moves create, remove and turn over.
-/
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.Mesh
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The regions of the Reidemeister moves

In the pictures of the three Reidemeister moves in the book of Chmutov, Duzhin and Mostovoy, the
strands of the larger picture bound a region with one, two or three corners, and nothing else of
the diagram is to be seen there.  `Canon.Diagram.PlaneMoves` describes the moves without a picture,
by the crossings of the arcs in a round disc.  This file proves, with the Jordan curve theorem, that
the regions of the pictures are there and that they are empty.

## Main statements

* `ChecksMoveRegions.exists_monogon`: the loop of a kink bounds an empty region of the disc.
* `ChecksMoveRegions.exists_bigon`: the two strands of a second move bound an empty region of the
  disc.
* `ChecksMoveRegions.exists_triangle`: the three strands of a third move bound an empty region of
  the disc.
-/

open Set Metric Jordan

namespace ChecksMoveRegions

open Diagram Diagram.PlaneDiagram

variable {n : ℕ} {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A Jordan curve in an open disc of the plane bounds a region of this disc. -/
theorem exists_region {J : Set (EuclideanSpace ℝ (Fin 2))} (hJ : IsJordanCurve J)
    (hc : J ⊆ ball c r) : ∃ U ⊆ ball c r, IsOpen U ∧ IsConnected U ∧ frontier U = J := by
  let e : ℂ ≃ᵢ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toIsometryEquiv
  have hJc : IsClosed J := by
    obtain ⟨γ, hγ, -, rfl⟩ := hJ
    exact (isCompact_range hγ).isClosed
  have hK : IsJordanCurve (e ⁻¹' J) := by
    obtain ⟨γ, hγ, hinj, rfl⟩ := hJ
    refine ⟨e.symm ∘ γ, e.symm.continuous.comp hγ, e.symm.injective.comp hinj, ?_⟩
    rw [range_comp]
    exact e.symm.toEquiv.image_eq_preimage_symm _
  obtain ⟨s, hs, hJs⟩ := exists_lt_subset_ball hJc hc
  have hKs : e ⁻¹' J ⊆ closedBall (e.symm c) s := fun z hz => by
    have := ball_subset_closedBall (hJs hz)
    rwa [mem_closedBall, ← e.symm.dist_eq, e.symm_apply_apply] at this
  refine ⟨e '' inside (e ⁻¹' J), ?_, e.toHomeomorph.isOpenMap _ hK.isOpen_inside,
    hK.isConnected_inside.image _ e.continuous.continuousOn, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := inside_subset_closedBall hKs hz
    rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply] at this
    exact this.trans_lt hs
  · have := e.toHomeomorph.image_frontier (inside (e ⁻¹' J))
    rw [hK.frontier_inside] at this
    exact this.symm.trans (e.surjective.image_preimage J)

/-- Let the disc meet the diagram `D` in the arc `[a, b]` of the `i`-th circle, with its end points
on the boundary, and let `U` be a region of the disc whose boundary contains exactly the part of
this arc between `s` and `t`.  Then no point of the arc lies in `U`. -/
theorem notMem_region {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : U ⊆ ball c r) (hUo : IsOpen U)
    {i j : Fin n} {a b s t : ℝ} (ha : D i a ∉ ball c r) (hb : D i b ∉ ball c r)
    (hmem : ∀ v ∈ Icc a b, D i v ∈ frontier U ↔ v ∈ uIcc s t) {u : ℝ} (h : InArc i a b j u) :
    D j u ∉ U := by
  obtain ⟨rfl, k, hk⟩ := h
  intro hu
  rw [← (D.periodic' j).int_mul k u] at hu
  set v := u + k * (2 * Real.pi)
  have hvs : v ∉ uIcc s t := fun h => by
    have h1 := (hmem v (Ioo_subset_Icc_self hk)).2 h
    rw [hUo.frontier_eq] at h1
    exact h1.2 hu
  have key : ∀ w₁ w₂ : ℝ, v ∈ Icc w₁ w₂ → Icc w₁ w₂ ⊆ Icc a b →
      Disjoint (Icc w₁ w₂) (uIcc s t) → ∀ w ∈ Icc w₁ w₂, D j w ∈ ball c r := by
    intro w₁ w₂ hv hsub hdis w hw
    refine hU (((isPreconnected_Icc.image (D j)
      (D.contDiff' j).continuous.continuousOn).subset_of_closure_inter_subset
      hUo ⟨_, mem_image_of_mem _ hv, hu⟩ ?_) (mem_image_of_mem _ hw))
    rintro _ ⟨hx, w', hw', rfl⟩
    by_contra hcon
    exact hdis.le_bot ⟨hw', (hmem w' (hsub hw')).1 (hUo.frontier_eq ▸ ⟨hx, hcon⟩)⟩
  rcases lt_or_ge v (min s t) with h1 | h1
  · exact ha (key a v (right_mem_Icc.2 hk.1.le) (Icc_subset_Icc_right hk.2.le)
      (disjoint_left.2 fun w hw hw' => (hw'.1.trans hw.2).not_gt h1) _ (left_mem_Icc.2 hk.1.le))
  · have h2 : max s t < v := not_le.1 fun h => hvs ⟨h1, h⟩
    exact hb (key v b (left_mem_Icc.2 hk.2.le) (Icc_subset_Icc_left hk.1.le)
      (disjoint_left.2 fun w hw hw' => (hw.1.trans hw'.2).not_gt h2) _ (right_mem_Icc.2 hk.2.le))

variable {i j k : Fin n} {a b a' b' a'' b'' : ℝ}

/-- The part of an arc without double points between two of its points is an arc. -/
theorem isArc_image_uIcc (h : D.arcSelfMeet i a b = ∅) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hst : s ≠ t) : IsArc (D i '' uIcc s t) (D i s) (D i t) := by
  have hcont : Continuous (D i) := (D.contDiff' i).continuous
  have hinj : InjOn (D i) (uIcc s t) := fun v hv w hw =>
    eq_of_arcSelfMeet_eq_empty h (uIcc_subset_Icc hs ht hv) (uIcc_subset_Icc hs ht hw)
  rcases lt_or_gt_of_ne hst with h1 | h1
  · rw [uIcc_of_le h1.le] at hinj ⊢
    exact IsArc.of_Icc h1 hcont.continuousOn hinj
  · rw [uIcc_of_ge h1.le] at hinj ⊢
    exact (IsArc.of_Icc h1 hcont.continuousOn hinj).symm

/-- If two points of an arc with its ends on the boundary of the disc lie in the open disc, then
so does the part of the arc between them. -/
theorem image_uIcc_subset_ball (hball : ∀ v ∈ Ioo a b, D i v ∈ ball c r) (ha : D i a ∉ ball c r)
    (hb : D i b ∉ ball c r) {s t : ℝ} (hs : s ∈ Icc a b) (hs' : D i s ∈ ball c r)
    (ht : t ∈ Icc a b) (ht' : D i t ∈ ball c r) : D i '' uIcc s t ⊆ ball c r := by
  have key : ∀ v ∈ Icc a b, D i v ∈ ball c r → v ∈ Ioo a b := fun v hv hv' =>
    ⟨lt_of_le_of_ne hv.1 fun h => ha (h ▸ hv'), lt_of_le_of_ne hv.2 fun h => hb (h ▸ hv')⟩
  rintro _ ⟨v, hv, rfl⟩
  exact hball v (ordConnected_Ioo.uIcc_subset (key s hs hs') (key t ht ht') hv)

/-- The ends of an arc that meets another arc in finitely many points are not on the other open
arc. -/
theorem not_inArc_of_finite (h : (D.arcMeet i a b j a' b').Finite) (hab : a < b) {e : ℝ}
    (he : e = a ∨ e = b) : ¬ InArc j a' b' i e := by
  rintro ⟨rfl, m, hm⟩
  set τ : ℝ := m * (2 * Real.pi)
  have hinj : Function.Injective fun v : ℝ => (v, v + τ) := fun v w hvw => congrArg Prod.fst hvw
  have hfin : {v | v ∈ Icc a b ∧ v + τ ∈ Icc a' b'}.Finite :=
    (h.preimage hinj.injOn).subset fun v hv => ⟨hv.1, hv.2, ((D.periodic' i).int_mul m v).symm⟩
  rcases he with rfl | rfl
  · refine Icc_infinite (lt_min hab (show e < b' - τ by linarith [hm.2]))
      (hfin.subset fun v hv => ?_)
    have h1 := hv.2.trans (min_le_left _ _)
    have h2 := hv.2.trans (min_le_right _ _)
    exact ⟨⟨hv.1, h1⟩, by linarith [hm.1, hv.1], by linarith⟩
  · refine Icc_infinite (max_lt hab (show a' - τ < e by linarith [hm.1]))
      (hfin.subset fun v hv => ?_)
    have h1 := (le_max_left _ _).trans hv.1
    have h2 := (le_max_right _ _).trans hv.1
    exact ⟨⟨h1, hv.2⟩, by linarith, by linarith [hm.2, hv.2]⟩

/-- The crossings of two arcs do not depend on the order of the arcs. -/
theorem finite_arcMeet_swap (h : (D.arcMeet i a b j a' b').Finite) :
    (D.arcMeet j a' b' i a b).Finite :=
  (h.preimage Prod.swap_injective.injOn).subset fun _ hx => ⟨hx.2.1, hx.1, hx.2.2.symm⟩

/-- The ends of an arc without double points are not on the open arc. -/
theorem not_inArc_self (h : D.arcSelfMeet i a b = ∅) {e : ℝ} (he : e = a ∨ e = b) :
    ¬ InArc i a b i e := by
  have := lt_add_two_pi_of_arcSelfMeet_eq_empty h
  rcases he with rfl | rfl
  · exact not_inArc_left this
  · exact not_inArc_right this

/-- An interval with two different points is not a point. -/
theorem left_lt_right_of_ne {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≠ t) :
    a < b := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact hs.1.trans_lt (h.trans_le ht.2)
  · exact ht.1.trans_lt (h.trans_le hs.2)

/-- **The first move.**  The loop of a kink bounds a region of the disc of the move that contains no
point of the diagram. -/
theorem exists_monogon {s t : ℝ} (h : AddsKink D D' c r i a b s t) :
    ∃ U ⊆ ball c r, IsOpen U ∧ IsConnected U ∧ frontier U = D' i '' Icc s t ∧
      ∀ j u, D' j u ∉ U := by
  have hball := h.1.2.2.2
  have hself : ∀ v ∈ Icc a b, ∀ w ∈ Icc a b, v < w → D' i v = D' i w → v = s ∧ w = t :=
    fun v hv w hw hvw he => by
      have : (v, w) ∈ D'.arcSelfMeet i a b := ⟨hv, hw, hvw, he⟩
      rw [h.2.2] at this
      exact Prod.mk.injEq _ _ _ _ ▸ this
  have hlt := h.lt
  obtain ⟨hs, ht⟩ := h.mem_Ioo
  have hcont : Continuous (D' i) := (D'.contDiff' i).continuous
  obtain ⟨m, hsm, hmt⟩ := exists_between hlt
  have hsub : ∀ {v}, v ∈ Icc s t → v ∈ Icc a b := fun hv =>
    ⟨hs.1.le.trans hv.1, hv.2.trans ht.2.le⟩
  have hinj : ∀ {u w}, s ≤ u → w ≤ t → (s < u ∨ w < t) → InjOn (D' i) (Icc u w) := by
    intro u w hu hw huw v hv v' hv' he
    have h1 := hself v (hsub ⟨hu.trans hv.1, hv.2.trans hw⟩)
      v' (hsub ⟨hu.trans hv'.1, hv'.2.trans hw⟩)
    have h2 := hself v' (hsub ⟨hu.trans hv'.1, hv'.2.trans hw⟩)
      v (hsub ⟨hu.trans hv.1, hv.2.trans hw⟩)
    rcases lt_trichotomy v v' with h | h | h
    · obtain ⟨rfl, rfl⟩ := h1 h he
      exact absurd huw (by simp [hv.1, hv'.2])
    · exact h
    · obtain ⟨rfl, rfl⟩ := h2 h he.symm
      exact absurd huw (by simp [hv'.1, hv.2])
  have h₁ : IsArc (D' i '' Icc s m) (D' i s) (D' i m) :=
    IsArc.of_Icc hsm hcont.continuousOn (hinj le_rfl hmt.le (.inr hmt))
  have h₂ : IsArc (D' i '' Icc m t) (D' i m) (D' i s) := by
    rw [h.apply_eq]
    exact IsArc.of_Icc hmt hcont.continuousOn (hinj hsm.le le_rfl (.inl hsm))
  have hJ : IsJordanCurve (D' i '' Icc s t) := by
    rw [← Icc_union_Icc_eq_Icc hsm.le hmt.le, image_union]
    refine h₁.isJordanCurve_union h₂ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨⟨v, hv, rfl⟩, w, hw, he⟩
      rcases (hv.2.trans hw.1).eq_or_lt with rfl | h1
      · exact .inr (by rw [le_antisymm hv.2 hw.1]; rfl)
      · exact .inl (by rw [(hself v (hsub ⟨hv.1, hv.2.trans hmt.le⟩) w
          (hsub ⟨hsm.le.trans hw.1, hw.2⟩) h1 he.symm).1])
    · rintro _ (rfl | rfl)
      · exact ⟨h₁.left_mem, h₂.right_mem⟩
      · exact ⟨h₁.right_mem, h₂.left_mem⟩
  obtain ⟨U, hU, hUo, hUc, hfr⟩ := exists_region hJ (c := c) (r := r) <| by
    rintro _ ⟨v, hv, rfl⟩
    exact (hball i v).2 (inArc_of_mem ⟨hs.1.trans_le hv.1, hv.2.trans_lt ht.2⟩)
  refine ⟨U, hU, hUo, hUc, hfr, fun j u hu => notMem_region (s := s) (t := t) hU hUo
    (fun hb => not_inArc_left h.lt_add_two_pi ((hball i a).1 hb))
    (fun hb => not_inArc_right h.lt_add_two_pi ((hball i b).1 hb)) (fun v hv => ?_)
    ((hball j u).1 (hU hu)) hu⟩
  rw [hfr, uIcc_of_le hlt.le]
  refine ⟨?_, mem_image_of_mem _⟩
  rintro ⟨w, hw, he⟩
  rcases lt_trichotomy w v with h | h | h
  · rw [(hself w (hsub hw) v hv h he).2]
    exact right_mem_Icc.2 hlt.le
  · exact h ▸ hw
  · rw [(hself v hv w (hsub hw) h he.symm).1]
    exact left_mem_Icc.2 hlt.le

/-- **The second move.**  The two strands of a second move bound, between their two crossings, a
region of the disc of the move that contains no point of the diagram. -/
theorem exists_bigon {p q : ℝ × ℝ} (h : AddsBigon D D' c r i j a b a' b' p q) :
    ∃ U ⊆ ball c r, IsOpen U ∧ IsConnected U ∧
      frontier U = D' i '' uIcc p.1 q.1 ∪ D' j '' uIcc p.2 q.2 ∧ ∀ l u, D' l u ∉ U := by
  have hball := h.1.2.2.2
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  obtain ⟨-, -, -, -, hi, hj, hij, hlt, -, -⟩ := id h
  have hmeet : ∀ v ∈ Icc a b, ∀ w ∈ Icc a' b', D' i v = D' j w → (v, w) = p ∨ (v, w) = q :=
    fun v hv w hw he => hij.subset (show (v, w) ∈ D'.arcMeet i a b j a' b' from ⟨hv, hw, he⟩)
  have hfin : (D'.arcMeet i a b j a' b').Finite := hij ▸ toFinite {p, q}
  have hi' : ∀ e, e = a ∨ e = b → D' i e ∉ ball c r := fun e he hb =>
    ((hball i e).1 hb).elim (not_inArc_self hi he)
      (not_inArc_of_finite hfin (left_lt_right_of_ne hp.1 hq.1 hlt.ne) he)
  have hj' : ∀ e, e = a' ∨ e = b' → D' j e ∉ ball c r := fun e he hb =>
    ((hball j e).1 hb).elim (not_inArc_of_finite (finite_arcMeet_swap hfin)
      (left_lt_right_of_ne hp.2.1 hq.2.1 h.snd_ne) he) (not_inArc_self hj he)
  have hsi := uIcc_subset_Icc hp.1 hq.1
  have hsj := uIcc_subset_Icc hp.2.1 hq.2.1
  have h₁ := isArc_image_uIcc hi hp.1 hq.1 hlt.ne
  have h₂ : IsArc (D' j '' uIcc p.2 q.2) (D' i q.1) (D' i p.1) := by
    rw [hp.2.2, hq.2.2]
    exact (isArc_image_uIcc hj hp.2.1 hq.2.1 h.snd_ne).symm
  have hJ := h₁.isJordanCurve_union h₂ (Subset.antisymm
    (by
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, he⟩
      rcases hmeet v (hsi hv) w (hsj hw) he.symm with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl)
    (by
      rintro _ (rfl | rfl)
      · exact ⟨h₁.left_mem, h₂.right_mem⟩
      · exact ⟨h₁.right_mem, h₂.left_mem⟩))
  obtain ⟨U, hU, hUo, hUc, hfr⟩ := exists_region hJ (c := c) (r := r) (union_subset
    (image_uIcc_subset_ball (fun v hv => (hball i v).2 (.inl (inArc_of_mem hv)))
      (hi' a (.inl rfl)) (hi' b (.inr rfl)) hp.1 (h.apply_mem_ball hp) hq.1 (h.apply_mem_ball hq))
    (image_uIcc_subset_ball (fun v hv => (hball j v).2 (.inr (inArc_of_mem hv)))
      (hj' a' (.inl rfl)) (hj' b' (.inr rfl)) hp.2.1 (hp.2.2 ▸ h.apply_mem_ball hp) hq.2.1
      (hq.2.2 ▸ h.apply_mem_ball hq)))
  refine ⟨U, hU, hUo, hUc, hfr, fun l u hu => ?_⟩
  rcases (hball l u).1 (hU hu) with h1 | h1
  · refine notMem_region hU hUo (hi' a (.inl rfl)) (hi' b (.inr rfl))
      (s := p.1) (t := q.1) (fun v hv => ?_) h1 hu
    rw [hfr]
    refine ⟨?_, fun h => .inl (mem_image_of_mem _ h)⟩
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · exact eq_of_arcSelfMeet_eq_empty hi (hsi hw) hv he ▸ hw
    · rcases hmeet v hv w (hsj hw) he.symm with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
  · refine notMem_region hU hUo (hj' a' (.inl rfl)) (hj' b' (.inr rfl))
      (s := p.2) (t := q.2) (fun v hv => ?_) h1 hu
    rw [hfr]
    refine ⟨?_, fun h => .inr (mem_image_of_mem _ h)⟩
    rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · rcases hmeet w (hsi hw) v hv he with rfl | rfl
      · exact left_mem_uIcc
      · exact right_mem_uIcc
    · exact eq_of_arcSelfMeet_eq_empty hj (hsj hw) hv he ▸ hw

/-- **The third move.**  The three strands of a third move bound, between their three crossings, a
region of the disc of the move that contains no point of the diagram. -/
theorem exists_triangle {x y z x' y' z' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    ∃ U ⊆ ball c r, IsOpen U ∧ IsConnected U ∧
      frontier U = D i '' uIcc y.1 x.1 ∪ D j '' uIcc x.2 z.1 ∪ D k '' uIcc z.2 y.2 ∧
      ∀ l u, D l u ∉ U := by
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hz := h.2.1.mem_middle_bottom
  obtain ⟨⟨-, hball⟩, hi, hj, hk, hij, hik, hjk, -, -, -⟩ := h.2.1
  have mij : ∀ v ∈ Icc a b, ∀ w ∈ Icc a' b', D i v = D j w → (v, w) = x :=
    fun v hv w hw he => hij.subset (show (v, w) ∈ D.arcMeet i a b j a' b' from ⟨hv, hw, he⟩)
  have mik : ∀ v ∈ Icc a b, ∀ w ∈ Icc a'' b'', D i v = D k w → (v, w) = y :=
    fun v hv w hw he => hik.subset (show (v, w) ∈ D.arcMeet i a b k a'' b'' from ⟨hv, hw, he⟩)
  have mjk : ∀ v ∈ Icc a' b', ∀ w ∈ Icc a'' b'', D j v = D k w → (v, w) = z :=
    fun v hv w hw he => hjk.subset (show (v, w) ∈ D.arcMeet j a' b' k a'' b'' from ⟨hv, hw, he⟩)
  have fij : (D.arcMeet i a b j a' b').Finite := hij ▸ finite_singleton x
  have fik : (D.arcMeet i a b k a'' b'').Finite := hik ▸ finite_singleton y
  have fjk : (D.arcMeet j a' b' k a'' b'').Finite := hjk ▸ finite_singleton z
  have hi' : ∀ e, e = a ∨ e = b → D i e ∉ ball c r := fun e he hb => by
    have hab := left_lt_right_of_ne hx.1 hy.1 h.top_ne
    exact ((hball i e).1 hb).elim (not_inArc_self hi he) fun h1 =>
      h1.elim (not_inArc_of_finite fij hab he) (not_inArc_of_finite fik hab he)
  have hj' : ∀ e, e = a' ∨ e = b' → D j e ∉ ball c r := fun e he hb => by
    have hab := left_lt_right_of_ne hx.2.1 hz.1 h.middle_ne
    exact ((hball j e).1 hb).elim (not_inArc_of_finite (finite_arcMeet_swap fij) hab he) fun h1 =>
      h1.elim (not_inArc_self hj he) (not_inArc_of_finite fjk hab he)
  have hk' : ∀ e, e = a'' ∨ e = b'' → D k e ∉ ball c r := fun e he hb => by
    have hab := left_lt_right_of_ne hy.2.1 hz.2.1 h.bottom_ne
    exact ((hball k e).1 hb).elim (not_inArc_of_finite (finite_arcMeet_swap fik) hab he) fun h1 =>
      h1.elim (not_inArc_of_finite (finite_arcMeet_swap fjk) hab he) (not_inArc_self hk he)
  have si := uIcc_subset_Icc hy.1 hx.1
  have sj := uIcc_subset_Icc hx.2.1 hz.1
  have sk := uIcc_subset_Icc hz.2.1 hy.2.1
  have h₁ := isArc_image_uIcc hi hy.1 hx.1 h.top_ne.symm
  have h₂ := isArc_image_uIcc hj hx.2.1 hz.1 h.middle_ne
  have h₃ := isArc_image_uIcc hk hz.2.1 hy.2.1 h.bottom_ne.symm
  rw [← hx.2.2] at h₂
  rw [← hz.2.2, ← hy.2.2] at h₃
  have h₁₂ := h₁.union h₂ (Subset.antisymm
    (by
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, he⟩
      rw [← mij v (si hv) w (sj hw) he.symm]
      rfl)
    (singleton_subset_iff.2 ⟨h₁.right_mem, h₂.left_mem⟩))
  have hJ := h₁₂.isJordanCurve_union h₃ (Subset.antisymm
    (by
      rintro _ ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, w, hw, he⟩
      · rw [← mik v (si hv) w (sk hw) he.symm]
        exact .inl rfl
      · rw [← mjk v (sj hv) w (sk hw) he.symm]
        exact .inr rfl)
    (by
      rintro _ (rfl | rfl)
      · exact ⟨.inl h₁.left_mem, h₃.right_mem⟩
      · exact ⟨.inr h₂.right_mem, h₃.left_mem⟩))
  have bx := h.apply_top_middle_mem_ball
  have bY := h.apply_top_bottom_mem_ball
  have bz := h.apply_middle_bottom_mem_ball
  obtain ⟨U, hU, hUo, hUc, hfr⟩ := exists_region hJ (c := c) (r := r) (union_subset (union_subset
    (image_uIcc_subset_ball (fun v hv => (hball i v).2 (.inl (inArc_of_mem hv)))
      (hi' a (.inl rfl)) (hi' b (.inr rfl)) hy.1 bY hx.1 bx)
    (image_uIcc_subset_ball (fun v hv => (hball j v).2 (.inr (.inl (inArc_of_mem hv))))
      (hj' a' (.inl rfl)) (hj' b' (.inr rfl)) hx.2.1 (hx.2.2 ▸ bx) hz.1 bz))
    (image_uIcc_subset_ball (fun v hv => (hball k v).2 (.inr (.inr (inArc_of_mem hv))))
      (hk' a'' (.inl rfl)) (hk' b'' (.inr rfl)) hz.2.1 (hz.2.2 ▸ bz) hy.2.1 (hy.2.2 ▸ bY)))
  refine ⟨U, hU, hUo, hUc, hfr, fun l u hu => ?_⟩
  rcases (hball l u).1 (hU hu) with h1 | h1 | h1
  · refine notMem_region hU hUo (hi' a (.inl rfl)) (hi' b (.inr rfl))
      (s := y.1) (t := x.1) (fun v hv => ?_) h1 hu
    rw [hfr]
    refine ⟨?_, fun h => .inl (.inl (mem_image_of_mem _ h))⟩
    rintro ((⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨w, hw, he⟩)
    · exact eq_of_arcSelfMeet_eq_empty hi (si hw) hv he ▸ hw
    · rw [← mij v hv w (sj hw) he.symm]
      exact right_mem_uIcc
    · rw [← mik v hv w (sk hw) he.symm]
      exact left_mem_uIcc
  · refine notMem_region hU hUo (hj' a' (.inl rfl)) (hj' b' (.inr rfl))
      (s := x.2) (t := z.1) (fun v hv => ?_) h1 hu
    rw [hfr]
    refine ⟨?_, fun h => .inl (.inr (mem_image_of_mem _ h))⟩
    rintro ((⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨w, hw, he⟩)
    · rw [← mij w (si hw) v hv he]
      exact left_mem_uIcc
    · exact eq_of_arcSelfMeet_eq_empty hj (sj hw) hv he ▸ hw
    · rw [← mjk v hv w (sk hw) he.symm]
      exact right_mem_uIcc
  · refine notMem_region hU hUo (hk' a'' (.inl rfl)) (hk' b'' (.inr rfl))
      (s := z.2) (t := y.2) (fun v hv => ?_) h1 hu
    rw [hfr]
    refine ⟨?_, fun h => .inr (mem_image_of_mem _ h)⟩
    rintro ((⟨w, hw, he⟩ | ⟨w, hw, he⟩) | ⟨w, hw, he⟩)
    · rw [← mik w (si hw) v hv he]
      exact right_mem_uIcc
    · rw [← mjk w (sj hw) v hv he]
      exact left_mem_uIcc
    · exact eq_of_arcSelfMeet_eq_empty hk (sk hw) hv he ▸ hw

end ChecksMoveRegions
