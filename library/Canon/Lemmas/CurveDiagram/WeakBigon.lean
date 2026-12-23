/-
A weak bigon on the monogon, for the examples of loops of chains and of gons.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.GonExamples
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A weak bigon on the monogon

The monogon `CurveDiagram.monogonArc` is the circle of centre `1` and radius `1`, run once from
the marked point `2` back to it.  Its arc run forwards and then backwards is a weak `2`-chain,
with two corners at the marked point.  Each corner is rounded along a chord of the circle on
the left of the marked point, and the loop that results contracts away from the marked point.
The monogon has no `2`-chain, since its weak segments all cover the whole arc.

* The weak segments of the monogon (`CurveDiagram.endpoint_weakSegment_monogonArc`,
  `CurveDiagram.uIcc_weakSegment_monogonArc`, `CurveDiagram.not_isDisjoint_weakSegment_monogonArc`).
* Chords: a chord of a circle meets it at its two ends only
  (`CurveDiagram.eq_zero_or_eq_one_of_norm_linePath_sub`); the arc
  `CurveDiagram.chordTurnArc` at the marked point of the monogon along a chord, between any two
  weak segments; a corner rounded along a chord has no double point
  (`CurveDiagram.injective_corner_chord`).
* The weak `2`-chain `CurveDiagram.weakBigonChain`, the arcs `CurveDiagram.weakBigonArc` at its two
  corners, and the loop `CurveDiagram.weakBigonLoop`, which contracts away from the marked point
  (`CurveDiagram.exists_homotopy_weakBigonLoop`).
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### The weak segments of the monogon -/

/-- A weak segment of the monogon starts and ends at the ends of the arc of the monogon. -/
theorem endpoint_weakSegment_monogonArc (σ : monogonArc.WeakSegment) (e : Bool) :
    σ.endpoint e = 0 ∨ σ.endpoint e = 1 := by
  have key : ∀ s, monogonArc.IsSegmentEnd σ.comp s → s = 0 ∨ s = 1 := by
    rintro s (h | h)
    · rw [cross_monogonArc] at h
      exact h.elim
    · exact h.2
  cases e
  · exact key _ σ.isSegmentEnd_src
  · exact key _ σ.isSegmentEnd_tgt

/-- A weak segment of the monogon covers the whole arc of the monogon. -/
theorem uIcc_weakSegment_monogonArc (σ : monogonArc.WeakSegment) :
    uIcc σ.src σ.tgt = Icc 0 1 := by
  have hne := σ.src_ne_tgt
  rcases endpoint_weakSegment_monogonArc σ false with h | h <;>
    rcases endpoint_weakSegment_monogonArc σ true with h' | h' <;>
    change σ.src = _ at h <;> change σ.tgt = _ at h' <;> rw [h, h'] at hne ⊢
  · exact absurd rfl hne
  · exact uIcc_of_le zero_le_one
  · exact uIcc_of_ge zero_le_one
  · exact absurd rfl hne

/-- The two ends of a weak segment of the monogon lie over the marked point `2`. -/
theorem curve_endpoint_weakSegment_monogonArc (σ : monogonArc.WeakSegment) (e : Bool) :
    monogonArc.curve σ.comp (σ.endpoint e) = 2 := by
  rcases endpoint_weakSegment_monogonArc σ e with h | h <;> rw [h]
  · exact curve_monogonArc_zero _
  · exact curve_monogonArc_one _

/-- Any two weak segments of the monogon overlap: each of them covers the whole arc. -/
theorem not_isDisjoint_weakSegment_monogonArc (σ τ : monogonArc.WeakSegment) :
    ¬ σ.IsDisjoint τ := by
  have hc : ∀ c : Fin monogonArc.nA ⊕ Fin monogonArc.nL, c = .inl (0 : Fin 1) := by
    rintro (i | j)
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) i 0)
    · exact j.elim0
  rintro (h | h)
  · exact h ((hc _).trans (hc _).symm)
  · refine h σ.src left_mem_uIcc σ.src ?_ 0 (fun _ ↦ rfl) (by simp)
    rw [uIcc_weakSegment_monogonArc τ, ← uIcc_weakSegment_monogonArc σ]
    exact left_mem_uIcc

/-! ### Chords -/

/-- A chord of a circle meets the circle at its two ends only. -/
theorem eq_zero_or_eq_one_of_norm_linePath_sub {c p q : ℂ} {r : ℝ} (hp : ‖p - c‖ = r)
    (hq : ‖q - c‖ = r) (hpq : p ≠ q) {t : unitInterval} (h : ‖linePath p q t - c‖ = r) :
    t = 0 ∨ t = 1 := by
  by_contra hc
  rw [not_or] at hc
  have hr : r ≠ 0 := fun h0 ↦ hpq (by
    rw [h0, norm_eq_zero, sub_eq_zero] at hp hq
    rw [hp, hq])
  have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e ↦ hc.1 (Subtype.ext e.symm)
  have h1 : (0 : ℝ) < 1 - t := sub_pos.2 (lt_of_le_of_ne t.2.2 fun e ↦ hc.2 (Subtype.ext e))
  have hmem := strictConvex_closedBall ℝ c r (mem_closedBall_iff_norm.2 hp.le)
    (mem_closedBall_iff_norm.2 hq.le) hpq h1 h0 (sub_add_cancel 1 (t : ℝ))
  rw [interior_closedBall c hr, mem_ball_iff_norm] at hmem
  have e : linePath p q t = (1 - (t : ℝ)) • p + (t : ℝ) • q := by
    change p + (t : ℝ) • (q - p) = _
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [e] at h
  exact hmem.ne h

/-- The points of the arc of the monogon lie on the circle of centre `1` and radius `1`. -/
theorem norm_curve_monogonArc_sub (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) (s : ℝ) :
    ‖monogonArc.curve c s - 1‖ = 1 := by
  obtain ⟨u, -, hu⟩ := exists_curve_monogonArc c s
  rw [hu, add_sub_cancel_left, norm_exp_two_pi_I_mul]

/-- Strictly between its two ends the arc of the monogon has no double point. -/
theorem eq_of_curve_monogonArc_eq (c c' : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : monogonArc.curve c s = monogonArc.curve c' t) : s = t := by
  rw [curve_monogonArc c (Ioo_subset_Icc_self hs), curve_monogonArc c' (Ioo_subset_Icc_self ht)]
    at h
  exact exp_two_pi_I_mul_injOn_Ico (Ioo_subset_Ico_self hs) (Ioo_subset_Ico_self ht)
    (add_left_cancel h)

/-- A chord of the circle of the monogon between two of its points other than the marked point
stays in the closed disc of centre `2` and radius `2` and misses the marked point `2`. -/
theorem linePath_curve_monogonArc_mem (c c' : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (t : unitInterval) :
    linePath (monogonArc.curve c a) (monogonArc.curve c' b) t ∈ Metric.closedBall (2 : ℂ) 2 ∧
      linePath (monogonArc.curve c a) (monogonArc.curve c' b) t ≠ 2 := by
  have h := linePath_mem ((convex_closedBall (2 : ℂ) 2).inter (convex_halfSpace_re_lt 2))
    ⟨curve_monogonArc_mem_closedBall c a, re_curve_monogonArc_lt c ha⟩
    ⟨curve_monogonArc_mem_closedBall c' b, re_curve_monogonArc_lt c' hb⟩ t
  refine ⟨h.1, fun e ↦ ?_⟩
  have h2 : (linePath (monogonArc.curve c a) (monogonArc.curve c' b) t).re < 2 := h.2
  rw [e] at h2
  norm_num at h2

/-- The arc at the marked point of the monogon along a chord of its circle, between any two of
its weak segments and at any of their ends: it leaves the first weak segment at the parameter
`a` and reaches the second at the parameter `b`, inside the closed disc of centre `2` and
radius `2`. -/
noncomputable def chordTurnArc (σ τ : monogonArc.WeakSegment) (e₁ e₂ : Bool) (a b : ℝ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) : σ.TurnArc τ e₁ e₂ :=
  .mk (Metric.closedBall 2 2) a b (linePath _ _)
    ⟨isClosedDisc_closedBall 2 two_pos, by
      rw [curve_endpoint_weakSegment_monogonArc]
      exact Metric.closedBall_mem_nhds _ two_pos, by
      rw [curve_endpoint_weakSegment_monogonArc]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1,
      (curve_endpoint_weakSegment_monogonArc τ e₂).trans
        (curve_endpoint_weakSegment_monogonArc σ e₁).symm, by
      rw [uIcc_weakSegment_monogonArc]
      refine ⟨Ioo_subset_Icc_self ha, fun h ↦ ?_⟩
      rcases endpoint_weakSegment_monogonArc σ e₁ with h' | h' <;>
        rw [mem_singleton_iff.1 h] at ha <;> rw [h'] at ha
      · exact lt_irrefl _ ha.1
      · exact lt_irrefl _ ha.2, by
      rw [uIcc_weakSegment_monogonArc]
      refine ⟨Ioo_subset_Icc_self hb, fun h ↦ ?_⟩
      rcases endpoint_weakSegment_monogonArc τ e₂ with h' | h' <;>
        rw [mem_singleton_iff.1 h] at hb <;> rw [h'] at hb
      · exact lt_irrefl _ hb.1
      · exact lt_irrefl _ hb.2,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s, by
      rintro _ ⟨t, rfl⟩
      exact ⟨(linePath_curve_monogonArc_mem _ _ ha hb t).1, fun h ↦
        (linePath_curve_monogonArc_mem _ _ ha hb t).2 (Finset.mem_singleton.1 h)⟩⟩

/-- A corner on the monogon rounded along a chord has no double point: a stretch of the arc of
the monogon up to the parameter `a`, then the chord from the point of parameter `a` to the point
of parameter `b`, then a stretch of the arc from the parameter `b` on, when the two stretches
have no parameter in common. -/
theorem injective_corner_chord (c c' : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {a b a₀ b₀ : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hb₀ : b₀ ∈ Ioo (0 : ℝ) 1) (hne : a₀ ≠ a) (hne' : b ≠ b₀)
    (hd : Disjoint (uIcc a₀ a) (uIcc b b₀)) :
    Function.Injective ((monogonArc.strandPath c a₀ a).trans
      ((linePath (monogonArc.curve c a) (monogonArc.curve c' b)).trans
        (monogonArc.strandPath c' b b₀))) := by
  have hd' : ∀ x ∈ uIcc a₀ a, x ∉ uIcc b b₀ := fun x hx ↦ disjoint_left.1 hd hx
  have hA' : ∀ s : unitInterval, a₀ + s * (a - a₀) ∈ uIcc a₀ a := fun s ↦
    strandParam_mem (convex_uIcc a₀ a) left_mem_uIcc right_mem_uIcc s
  have hB' : ∀ t : unitInterval, b + t * (b₀ - b) ∈ uIcc b b₀ := fun t ↦
    strandParam_mem (convex_uIcc b b₀) left_mem_uIcc right_mem_uIcc t
  have hA : ∀ s : unitInterval, a₀ + s * (a - a₀) ∈ Ioo (0 : ℝ) 1 := fun s ↦
    strandParam_mem (convex_Ioo 0 1) ha₀ ha s
  have hB : ∀ t : unitInterval, b + t * (b₀ - b) ∈ Ioo (0 : ℝ) 1 := fun t ↦
    strandParam_mem (convex_Ioo 0 1) hb hb₀ t
  have hab : monogonArc.curve c a ≠ monogonArc.curve c' b := fun h ↦
    hd' a right_mem_uIcc (eq_of_curve_monogonArc_eq c c' ha hb h ▸ left_mem_uIcc)
  have hL := injective_linePath hab
  have hchord : ∀ (s : unitInterval) (z : ℂ), ‖z - 1‖ = 1 →
      linePath (monogonArc.curve c a) (monogonArc.curve c' b) s = z → s = 0 ∨ s = 1 :=
    fun s z hz h ↦ eq_zero_or_eq_one_of_norm_linePath_sub (norm_curve_monogonArc_sub c a)
      (norm_curve_monogonArc_sub c' b) hab (h ▸ hz)
  have hzero : ∀ t : unitInterval, b + t * (b₀ - b) = b → t = 0 := fun t h ↦
    Subtype.ext ((mul_eq_zero.1 (by linarith : (t : ℝ) * (b₀ - b) = 0)).resolve_right
      (sub_ne_zero.2 hne'.symm))
  have hone : ∀ s : unitInterval, a₀ + s * (a - a₀) = a → s = 1 := fun s h ↦
    Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (by
      change ((s : ℝ) - 1) * (a - a₀) = 0
      linarith)).resolve_right (sub_ne_zero.2 hne.symm)))
  refine injective_trans _ _ (injective_strandPath_monogonArc c ha₀ ha hne)
    (injective_trans _ _ hL (injective_strandPath_monogonArc c' hb hb₀ hne') fun s t h ↦ ?_)
    fun s t h ↦ ?_
  · rcases hchord s _ (norm_curve_monogonArc_sub c' _) h with rfl | rfl
    · rw [Path.source] at h
      have e := eq_of_curve_monogonArc_eq c c' ha (hB t) h
      exact absurd (e ▸ hB' t) (hd' a right_mem_uIcc)
    · rw [Path.target] at h
      exact ⟨rfl, hzero t (eq_of_curve_monogonArc_eq c' c' hb (hB t) h).symm⟩
  · rw [Path.trans_apply] at h
    split_ifs at h with ht
    · rcases hchord _ _ (norm_curve_monogonArc_sub c _) h.symm with e | e
      · rw [e, Path.source] at h
        have e' := congrArg Subtype.val e
        exact ⟨hone s (eq_of_curve_monogonArc_eq c c (hA s) ha h), Subtype.ext (by
          change 2 * (t : ℝ) = 0 at e'
          change (t : ℝ) = 0
          linarith)⟩
      · rw [e, Path.target] at h
        have e' := eq_of_curve_monogonArc_eq c c' (hA s) hb h
        exact absurd left_mem_uIcc (e' ▸ hd' _ (hA' s))
    · have e := eq_of_curve_monogonArc_eq c c' (hA s) (hB _) h
      exact absurd (hB' _) (e ▸ hd' _ (hA' s))

/-! ### The weak bigon -/

/-- The two weak segments of the weak bigon on the monogon: the arc of the monogon run forwards,
and the same arc run backwards. -/
noncomputable def weakBigonSeg : Fin 2 → monogonArc.WeakSegment :=
  ![monogonSeg, monogonSegRev]

/-- The arcs that round the two corners of the weak bigon on the monogon, along chords of the
circle.  Where the arc run forwards ends, the chord leads from the point of parameter `5 / 6`
to the point of parameter `11 / 12`; where the arc run backwards ends, the chord leads from the
point of parameter `1 / 6` to the point of parameter `1 / 12`. -/
noncomputable def weakBigonArc (i : Fin 2) :
    (weakBigonSeg i).TurnArc (weakBigonSeg (finRotate 2 i)) true false :=
  chordTurnArc _ _ true false (![5 / 6, 1 / 6] i) (![11 / 12, 1 / 12] i)
    (by fin_cases i <;> constructor <;> norm_num) (by fin_cases i <;> constructor <;> norm_num)

/-- The weak bigon on the monogon: the arc of the monogon run forwards and then backwards, as a
weak `2`-chain, with the turns of the two chords at its two corners. -/
noncomputable def weakBigonChain : monogonArc.WeakKChain 2 where
  seg := weakBigonSeg
  loop h := absurd h two_ne_zero
  junction i := (curve_endpoint_weakSegment_monogonArc (weakBigonSeg i) true).trans
    (curve_endpoint_weakSegment_monogonArc (weakBigonSeg (finRotate 2 i)) false).symm
  turn i _ := Quot.mk _ (weakBigonArc i)

/-- Along each weak segment of the weak bigon, the chord of the previous corner arrives before
the point where the chord of the next corner leaves. -/
theorem snd_weakBigonArc_mem (i : Fin 2) :
    (weakBigonArc ((finRotate 2).symm i)).snd ∈
      uIcc (weakBigonSeg i).src (weakBigonArc i).fst \ {(weakBigonArc i).fst} := by
  fin_cases i
  · change (1 / 12 : ℝ) ∈ uIcc (0 : ℝ) (5 / 6) \ {5 / 6}
    rw [uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · change (11 / 12 : ℝ) ∈ uIcc (1 : ℝ) (1 / 6) \ {1 / 6}
    rw [uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The two corners of the weak bigon are rounded along their chords without double point. -/
theorem exists_injective_corner_weakBigonArc (i : Fin 2) :
    ∃ c ∈ uIcc (weakBigonArc ((finRotate 2).symm i)).snd (weakBigonArc i).fst \
        {(weakBigonArc i).fst},
      ∃ d ∈ uIcc (weakBigonArc i).snd (weakBigonArc (finRotate 2 i)).fst \
          {(weakBigonArc i).snd},
        Function.Injective
          ((monogonArc.strandPath (weakBigonSeg i).comp c (weakBigonArc i).fst).trans
            ((weakBigonArc i).arc.trans (monogonArc.strandPath
              (weakBigonSeg (finRotate 2 i)).comp (weakBigonArc i).snd d))) := by
  fin_cases i
  · refine ⟨3 / 4, ?_, 7 / 8, ?_, injective_corner_chord _ _ (a := 5 / 6) (b := 11 / 12)
      (a₀ := 3 / 4) (b₀ := 7 / 8) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_⟩
    · change (3 / 4 : ℝ) ∈ uIcc (1 / 12 : ℝ) (5 / 6) \ {5 / 6}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · change (7 / 8 : ℝ) ∈ uIcc (11 / 12 : ℝ) (1 / 6) \ {11 / 12}
      rw [uIcc_of_ge (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · rw [uIcc_of_le (by norm_num), uIcc_of_ge (by norm_num)]
      exact disjoint_left.2 fun x hx hx' ↦ by
        have h1 := hx.2
        have h2 := hx'.1
        norm_num at h1 h2
        linarith
  · refine ⟨1 / 4, ?_, 1 / 8, ?_, injective_corner_chord _ _ (a := 1 / 6) (b := 1 / 12)
      (a₀ := 1 / 4) (b₀ := 1 / 8) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) ?_⟩
    · change (1 / 4 : ℝ) ∈ uIcc (11 / 12 : ℝ) (1 / 6) \ {1 / 6}
      rw [uIcc_of_ge (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · change (1 / 8 : ℝ) ∈ uIcc (1 / 12 : ℝ) (5 / 6) \ {1 / 12}
      rw [uIcc_of_le (by norm_num)]
      exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · rw [uIcc_of_ge (by norm_num), uIcc_of_le (by norm_num)]
      exact disjoint_left.2 fun x hx hx' ↦ by
        have h1 := hx.1
        have h2 := hx'.2
        norm_num at h1 h2
        linarith

/-- The discs of the arcs of the weak bigon contain no crossing: the monogon has none. -/
theorem cross_inter_nhd_weakBigonArc (i : Fin 2) :
    monogonArc.cross ∩ (weakBigonArc i).nhd ⊆
      {monogonArc.curve (weakBigonSeg i).comp (weakBigonSeg i).tgt} := by
  rw [cross_monogonArc, empty_inter]
  exact empty_subset _

/-- The loop of the weak bigon on the monogon: forwards along the circle from the parameter
`1 / 12` to the parameter `5 / 6`, along a chord to the point of parameter `11 / 12`, backwards
along the circle to the parameter `1 / 6`, and along a chord back to the point of parameter
`1 / 12`. -/
noncomputable def weakBigonLoop :
    Path (monogonArc.curve (weakBigonSeg 0).comp (weakBigonArc 1).snd)
      (monogonArc.curve (weakBigonSeg 0).comp (weakBigonArc 1).snd) :=
  ((monogonArc.strandPath (weakBigonSeg 0).comp (weakBigonArc 1).snd (weakBigonArc 0).fst).trans
    (weakBigonArc 0).arc).trans
      (((monogonArc.strandPath (weakBigonSeg 1).comp (weakBigonArc 0).snd
        (weakBigonArc 1).fst).trans (weakBigonArc 1).arc).cast rfl rfl)

/-- Between the parameters `1 / 12` and `11 / 12` the arc of the monogon lies on the left of
the line `re z = 1 + cos (π / 6)`. -/
theorem re_curve_monogonArc_le (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (1 / 12 : ℝ) (11 / 12)) :
    (monogonArc.curve c s).re ≤ 1 + Real.cos (Real.pi / 6) := by
  rw [re_curve_monogonArc c ⟨by linarith [hs.1], by linarith [hs.2]⟩, add_le_add_iff_left]
  rcases le_or_gt s (1 / 2) with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, hs.1])
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos, hs.2])

/-- The loop of the weak bigon lies on the left of the line `re z = 1 + cos (π / 6)`. -/
theorem re_weakBigonLoop_le (t : unitInterval) :
    (weakBigonLoop t).re ≤ 1 + Real.cos (Real.pi / 6) := by
  have h1 : (1 / 12 : ℝ) ∈ Icc (1 / 12 : ℝ) (11 / 12) := ⟨le_rfl, by norm_num⟩
  have h2 : (5 / 6 : ℝ) ∈ Icc (1 / 12 : ℝ) (11 / 12) := ⟨by norm_num, by norm_num⟩
  have h3 : (11 / 12 : ℝ) ∈ Icc (1 / 12 : ℝ) (11 / 12) := ⟨by norm_num, le_rfl⟩
  have h4 : (1 / 6 : ℝ) ∈ Icc (1 / 12 : ℝ) (11 / 12) := ⟨by norm_num, by norm_num⟩
  have hs : ∀ {a b : ℝ}, a ∈ Icc (1 / 12 : ℝ) (11 / 12) → b ∈ Icc (1 / 12 : ℝ) (11 / 12) →
      ∀ (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) (u : unitInterval),
        (monogonArc.strandPath c a b u).re ≤ 1 + Real.cos (Real.pi / 6) :=
    fun ha hb c u ↦ re_curve_monogonArc_le c (strandParam_mem (convex_Icc _ _) ha hb u)
  exact Path.trans_mem (s := {z : ℂ | z.re ≤ 1 + Real.cos (Real.pi / 6)})
    (Path.trans_mem (hs h1 h2 _) (linePath_mem (convex_halfSpace_re_le _)
      (re_curve_monogonArc_le _ h2) (re_curve_monogonArc_le _ h3)))
    (Path.trans_mem (hs h3 h4 _) (linePath_mem (convex_halfSpace_re_le _)
      (re_curve_monogonArc_le _ h4) (re_curve_monogonArc_le _ h1))) t

/-- The loop of the weak bigon contracts away from the marked point: it lies in a half plane on
the left of the marked point `2`. -/
theorem exists_homotopy_weakBigonLoop :
    ∃ F : Path.Homotopy weakBigonLoop (Path.refl _), ∀ q, F q ∉ ({2} : Finset ℂ) := by
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex
    (convex_halfSpace_re_le (1 + Real.cos (Real.pi / 6))) weakBigonLoop (Path.refl _)
    re_weakBigonLoop_le fun _ ↦ by simpa using re_weakBigonLoop_le 0
  refine ⟨F, fun q h ↦ ?_⟩
  have h3 : (F q).re ≤ 1 + Real.cos (Real.pi / 6) := hF q
  have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ))
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi) (by positivity)
  rw [Finset.mem_singleton.1 h, show (2 : ℂ).re = 2 from rfl] at h3
  rw [Real.cos_zero] at h4
  linarith

end CurveDiagram
