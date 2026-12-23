/-
Two spheres side by side and two spheres one inside the other.
-/
import Canon.Lemmas.BarNatan.Underlying.Functor
import Canon.Lemmas.BarNatan.Underlying.Spheres

/-!
# Two spheres side by side and two nested spheres

No isotopy of the cylinder carries two spheres side by side to two spheres one inside the other:
the part of the cylinder that can be reached from the top without crossing the spheres comes near
both spheres of the first pair, but only near the outer sphere of the second pair.  The two pairs
have the same underlying cobordism, so an embedded cobordism is more than its underlying cobordism.

## Main results

* `BarNatan.Underlying.not_boundaryIsotopic_nested`: the two pairs are not isotopic.
* `BarNatan.Underlying.not_faithful_forget`: they have the same image under `forget`.
-/

open Set Metric Topology Filter Function

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism EmbeddedCob3

/-- Two spheres side by side. -/
def sideBySide : Set (ℂ × ℝ) :=
  roundSphere (1 / 2, 1 / 2) (1 / 4) ∪ roundSphere (-1 / 2, 1 / 2) (1 / 4)

/-- Two spheres one inside the other. -/
def nested : Set (ℂ × ℝ) := roundSphere (0, 1 / 2) (1 / 4) ∪ roundSphere (0, 1 / 2) (1 / 8)

/-- A point of the sphere with radius `r` has at most the distance `r` from the vertical axis of the
sphere, and its height differs by at most `r` from the height of the centre. -/
theorem norm_le_of_mem_roundSphere {c p : ℂ × ℝ} {r : ℝ} (hr : 0 ≤ r) (hp : p ∈ roundSphere c r) :
    ‖p.1 - c.1‖ ≤ r ∧ -r ≤ p.2 - c.2 ∧ p.2 - c.2 ≤ r := by
  have hp : ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2 = r ^ 2 := hp
  exact ⟨(abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p.2 - c.2)]) hr).2,
    abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖p.1 - c.1‖]) hr⟩

/-- The square of the distance to the point `c`. -/
def sqDist (c p : ℂ × ℝ) : ℝ := ‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2

/-- The part of the cylinder outside the two spheres side by side. -/
def outside : Set (ℂ × ℝ) :=
  {p ∈ solidCylinder | 1 / 16 < sqDist (1 / 2, 1 / 2) p ∧ 1 / 16 < sqDist (-1 / 2, 1 / 2) p}

/-- The outside of the two spheres is connected. -/
theorem isPreconnected_outside : IsPreconnected outside := by
  have h1 : ∀ (c : ℂ) (p : ℂ × ℝ), 1 / 16 < (p.2 - 1 / 2) ^ 2 → 1 / 16 < sqDist (c, 1 / 2) p :=
    fun c p h => lt_add_of_nonneg_of_lt (sq_nonneg _) h
  have h0 : ∀ (c : ℂ) (t : ℝ), ‖c‖ = 1 / 2 → 1 / 16 < sqDist (c, 1 / 2) (0, t) := fun c t h => by
    show 1 / 16 < ‖0 - c‖ ^ 2 + (t - 1 / 2) ^ 2
    rw [zero_sub, norm_neg, h]
    nlinarith [sq_nonneg (t - 1 / 2)]
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn' : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  -- the two discs and the axis
  have hdisc : ∀ t : ℝ, t = 0 ∨ t = 1 → closedBall (0 : ℂ) 1 ×ˢ {t} ⊆ outside := by
    rintro t ht ⟨z, s⟩ ⟨hz, hs⟩
    obtain rfl : s = t := hs
    have h2 : 1 / 16 < (s - 1 / 2) ^ 2 := by rcases ht with rfl | rfl <;> norm_num
    exact ⟨⟨hz, by rcases ht with rfl | rfl <;> simp⟩, h1 _ _ h2, h1 _ _ h2⟩
  have haxis : {(0 : ℂ)} ×ˢ Icc (0 : ℝ) 1 ⊆ outside := by
    rintro ⟨_, t⟩ ⟨rfl, ht⟩
    exact ⟨⟨by simp, ht⟩, h0 _ t hn, h0 _ t hn'⟩
  have hpd : ∀ t : ℝ, IsPreconnected (closedBall (0 : ℂ) 1 ×ˢ {t}) := fun t =>
    (convex_closedBall _ _).isPreconnected.prod isPreconnected_singleton
  have hbase : IsPreconnected (closedBall (0 : ℂ) 1 ×ˢ {(1 : ℝ)} ∪ {(0 : ℂ)} ×ˢ Icc (0 : ℝ) 1 ∪
      closedBall (0 : ℂ) 1 ×ˢ {(0 : ℝ)}) := by
    refine IsPreconnected.union (0, 0) (Or.inr ⟨by simp, by simp⟩) ⟨by simp, by simp⟩
      (IsPreconnected.union (0, 1) ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ (hpd 1)
        (isPreconnected_singleton.prod isPreconnected_Icc)) (hpd 0)
  refine isPreconnected_of_forall (0, 1) fun p hp => ?_
  obtain ⟨⟨hz, ht0, ht1⟩, h2, h3⟩ := hp
  rcases le_total p.2 (1 / 2) with h | h
  · refine ⟨_ ∪ {p.1} ×ˢ Icc 0 p.2, union_subset (union_subset (union_subset (hdisc 1 (Or.inr rfl))
      haxis) (hdisc 0 (Or.inl rfl))) ?_, Or.inl (Or.inl (Or.inl ⟨by simp, rfl⟩)),
      Or.inr ⟨rfl, ht0, le_rfl⟩, IsPreconnected.union (p.1, 0) (Or.inr ⟨hz, rfl⟩)
        ⟨rfl, le_rfl, ht0⟩ hbase (isPreconnected_singleton.prod isPreconnected_Icc)⟩
    rintro ⟨_, t⟩ ⟨rfl, ht⟩
    refine ⟨⟨hz, ht.1, ht.2.trans ht1⟩, h2.trans_le ?_, h3.trans_le ?_⟩ <;>
      exact add_le_add_right (by nlinarith [ht.2]) _
  · refine ⟨_ ∪ {p.1} ×ˢ Icc p.2 1, union_subset (union_subset (union_subset (hdisc 1 (Or.inr rfl))
      haxis) (hdisc 0 (Or.inl rfl))) ?_, Or.inl (Or.inl (Or.inl ⟨by simp, rfl⟩)),
      Or.inr ⟨rfl, le_rfl, ht1⟩, IsPreconnected.union (p.1, 1) (Or.inl (Or.inl ⟨hz, rfl⟩))
        ⟨rfl, ht1, le_rfl⟩ hbase (isPreconnected_singleton.prod isPreconnected_Icc)⟩
    rintro ⟨_, t⟩ ⟨rfl, ht⟩
    refine ⟨⟨hz, ht0.trans ht.1, ht.2⟩, h2.trans_le ?_, h3.trans_le ?_⟩ <;>
      exact add_le_add_right (by nlinarith [ht.1]) _

/-- Every point of a sphere can be approached from outside. -/
theorem mem_closure_sqDist {c p : ℂ × ℝ} (h : sqDist c p = 1 / 16) :
    p ∈ closure {q | 1 / 16 < sqDist c q} := by
  have h1 : Tendsto (fun s : ℝ => p + s • (p - c)) (𝓝[>] 0) (𝓝 p) := by
    have h2 : Continuous fun s : ℝ => p + s • (p - c) := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 (eventually_mem_nhdsWithin.mono fun s hs => ?_)
  have hs : 0 < s := hs
  have h3 : p.1 + s • (p.1 - c.1) - c.1 = (1 + s) • (p.1 - c.1) := by module
  have h4 : sqDist c (p + s • (p - c)) = (1 + s) ^ 2 * sqDist c p := by
    show ‖p.1 + s • (p.1 - c.1) - c.1‖ ^ 2 + (p.2 + s * (p.2 - c.2) - c.2) ^ 2 =
      (1 + s) ^ 2 * (‖p.1 - c.1‖ ^ 2 + (p.2 - c.2) ^ 2)
    rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  show 1 / 16 < sqDist c (p + s • (p - c))
  rw [h4, h]
  nlinarith

/-- The two spheres side by side lie in the closure of their outside. -/
theorem sideBySide_subset_closure : sideBySide ⊆ closure outside := by
  have key : ∀ c c' : ℂ, ‖c‖ = 1 / 2 → ‖c - c'‖ = 1 → ∀ p ∈ roundSphere (c, 1 / 2) (1 / 4),
      p ∈ closure {q ∈ solidCylinder | 1 / 16 < sqDist (c, 1 / 2) q ∧
        1 / 16 < sqDist (c', 1 / 2) q} := fun c c' hc hcc p hp => by
    obtain ⟨h1, h2⟩ := norm_le_of_mem_roundSphere (by norm_num) hp
    have h3 : 3 / 4 ≤ ‖p.1 - c'‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub c p.1 c'
      rw [norm_sub_rev c p.1] at this
      linarith
    have h4 : ‖p.1‖ < 1 := by
      have := norm_sub_norm_le p.1 c
      linarith
    have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∩ {q | 1 / 16 < sqDist (c', 1 / 2) q}) :=
      (isOpen_ball.prod isOpen_Ioo).inter (isOpen_lt continuous_const
        (by unfold sqDist; fun_prop))
    refine closure_mono ?_ (hU.inter_closure ⟨⟨⟨mem_ball_zero_iff.2 h4, by linarith, by linarith⟩,
      ?_⟩, mem_closure_sqDist (hp.trans (by norm_num))⟩)
    · rintro q ⟨⟨⟨h5, h6⟩, h7⟩, h8⟩
      exact ⟨⟨ball_subset_closedBall h5, Ioo_subset_Icc_self h6⟩, h8, h7⟩
    · show 1 / 16 < ‖p.1 - c'‖ ^ 2 + (p.2 - 1 / 2) ^ 2
      nlinarith [sq_nonneg (p.2 - 1 / 2)]
  rintro p (hp | hp)
  · exact key _ _ (by norm_num) (by norm_num) p hp
  · exact closure_mono (fun q hq => (⟨hq.1, hq.2.2, hq.2.1⟩ : q ∈ outside))
      (key (-1 / 2) (1 / 2) (by norm_num) (by norm_num) p hp)

/-- **Two spheres side by side are not isotopic to two nested spheres.** -/
theorem not_boundaryIsotopic_nested : ¬ BoundaryIsotopic sideBySide nested := by
  rintro ⟨H, ε, hε, hH, hs, -, h1⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, -, -, -, hG⟩ := hs 1 one
  have hsub : outside ⊆ solidCylinder := fun p hp => hp.1
  have hside : sideBySide ⊆ solidCylinder := sideBySide_subset_closure.trans
    (closure_minimal hsub (isClosed_closedBall.prod isClosed_Icc))
  have hc : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun p : ℂ × ℝ => ((1 : ℝ), p)) (by fun_prop) fun p hp => ⟨one, hp⟩
  have hd : ContinuousOn (fun p => sqDist (0, 1 / 2) (H 1 p)) solidCylinder :=
    (by unfold sqDist; fun_prop : Continuous (sqDist (0, 1 / 2))).comp_continuousOn hc
  have htop : ((0 : ℂ), (1 : ℝ)) ∈ outside :=
    ⟨⟨by simp, by simp⟩, by norm_num [sqDist], by norm_num [sqDist]⟩
  -- the outside is mapped to the outside of the larger nested sphere
  have h2 : ∀ p ∈ outside, 1 / 16 < sqDist (0, 1 / 2) (H 1 p) := fun p hp => by
    by_contra hlt
    have h3 : H 1 (0, 1) = (0, 1) := (hG _ (hsub htop)).2.2.2 (Or.inr (by linarith))
    obtain ⟨q, hq, hq2⟩ := ((isPreconnected_outside.image _ (hd.mono hsub)).ordConnected.out
      (mem_image_of_mem _ hp) (mem_image_of_mem _ htop))
      ⟨not_lt.1 hlt, by simp only [h3]; norm_num [sqDist]⟩
    obtain ⟨r, hr, he⟩ := h1.ge (Or.inl (hq2.trans (by norm_num)) : H 1 q ∈ nested)
    have h4 : r = q := by rw [← (hG r (hside hr)).1, he, (hG q (hsub hq)).1]
    rcases h4 ▸ hr with h5 | h5
    · exact hq.2.1.ne' (h5.trans (by norm_num))
    · exact hq.2.2.ne' (h5.trans (by norm_num))
  obtain ⟨p, hp, he⟩ := h1.ge (Or.inr (by norm_num [roundSphere]) : ((0 : ℂ), (5 / 8 : ℝ)) ∈ nested)
  have h6 := ((hd p (hside hp)).mono hsub).mem_closure (t := Ici (1 / 16))
    (sideBySide_subset_closure hp) fun q hq => (h2 q hq).le
  rw [isClosed_Ici.closure_eq, he] at h6
  norm_num [sqDist] at h6

/-- A sphere with centre on the disc of height `1 / 2` that is small enough lies inside the
cylinder. -/
theorem roundSphere_subset {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) (hc : ‖c‖ ≤ 1 / 2) :
    roundSphere (c, 1 / 2) r ⊆ ball 0 1 ×ˢ Ioo 0 1 := fun p hp => by
  obtain ⟨h1, h2⟩ := norm_le_of_mem_roundSphere hr.le hp
  have h3 := norm_sub_norm_le p.1 c
  exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩

/-- **Abstract cobordisms do not know how a surface lies in the cylinder**: the functor `forget` is
not faithful, as two spheres side by side and two nested spheres have the same image. -/
theorem not_faithful_forget {b : Fin 0 → ℂ} {B : Set ℂ} (hb : StrictMono fun i => (b i).arg)
    (hB : range b = B) : ¬ (forget hb hB).Faithful := fun hf => by
  subst hB
  have hS : IsSmoothing (range b) ∅ := ⟨finite_range b, isCompact_empty, empty_subset _,
    fun _ h => h.elim, by simp [range_eq_empty]⟩
  have h0 : curtain (∅ : Set ℂ) = ∅ := empty_prod
  have hC := h0 ▸ isCobordism_curtain hS
  have hX := h0 ▸ isUnderlying_curtain (hb := hb) (hS := hS)
  have key : ∀ (c c' : ℂ) (r : ℝ), 0 < r → r ≤ 1 / 4 → ‖c‖ ≤ 1 / 2 → ‖c'‖ ≤ 1 / 2 →
      Disjoint (roundSphere (c, 1 / 2) (1 / 4)) (roundSphere (c', 1 / 2) r) → ∃ (h1 : _) (h2 : _),
        (forget hb rfl).map (homMk (S := of ∅ hS) (S' := of ∅ hS)
          (roundSphere (c, 1 / 2) (1 / 4) ∪ roundSphere (c', 1 / 2) r) h1 h2) =
          Cob3.homMk (((Cobordism.id _).addClosed 0).addClosed 0) := by
    intro c c' r hr hr' hc hc' hd
    have hs := roundSphere_subset (by norm_num) le_rfl hc
    have hs' := roundSphere_subset hr hr' hc'
    have h1 := isCobordism_union_roundSphere hC (by norm_num) hs (empty_disjoint _)
    have h2 := hX.union_roundSphere hC (by norm_num) hs (empty_disjoint _)
    rw [empty_union] at h1 h2
    exact ⟨isCobordism_union_roundSphere h1 hr hs' hd, isVertical_of_subset
      ((eulerCharacteristic_roundSphere _ (by norm_num)).1.union
        (eulerCharacteristic_roundSphere _ hr).1) (union_subset hs hs'),
      (forget_map_homMk_eq_iff hb rfl).2 (h2.union_roundSphere h1 hr hs' hd)⟩
  obtain ⟨h1, h2, h3⟩ := key (1 / 2) (-1 / 2) (1 / 4) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (disjoint_left.2 fun p hp hp' => by
      have h1 := (norm_le_of_mem_roundSphere (by norm_num) hp).1
      have h2 := (norm_le_of_mem_roundSphere (by norm_num) hp').1
      have h3 := norm_sub_le_norm_sub_add_norm_sub (1 / 2) p.1 (-1 / 2)
      rw [norm_sub_rev _ p.1] at h3
      norm_num at h1 h2 h3
      linarith)
  obtain ⟨h4, h5, h6⟩ := key 0 0 (1 / 8) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (disjoint_left.2 fun p hp hp' => by
      have h1 : ((1 : ℝ) / 4) ^ 2 = (1 / 8) ^ 2 := hp.symm.trans hp'
      norm_num at h1)
  exact not_boundaryIsotopic_nested (Quotient.exact (hf.map_injective (h3.trans h6.symm)))

end BarNatan.Underlying

end
