import Canon.Bridge.Proofs.CGP.Picture.OneWord.Matching
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CouponSquare
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceFamily

/-!
# Coordinates that grow along corresponding strands

Near each parameter one of the two coordinates of the plane grows, or falls, along a strand and
along the corresponding strand of an agreeing graph alike: the height where it has no strict
extremum, and at an extremum the horizontal coordinate, whose velocity is then not zero and has
one sign in the two graphs as the order at equal heights is the same. Next to a coupon the heights
leave its band.

## Main results

* `Canon.Skein.OneWord.Agrees.exists_window`
* `Canon.Skein.OneWord.eventually_outside`
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon.Skein.OneWord

open RibbonTangle (Space Tangle speed contDiffOn_curve periodic_curve sameParam_of_curve_eq
  speed_eq_derivWithin uniqueDiffOn_domain continuousOn_speed differential_coupon_of_flat
  window)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G G' : Tangle κ Coupon} {g : ℝ → ℝ} {a b a' b' : ℝ} {R : Set (Space × Space)}
  {C : Set (CouponPair κ Coupon)}

section Coordinates

/-- A coordinate along a strand has the coordinate of the velocity as derivative. -/
lemma hasDerivWithinAt_coord (G : Tangle κ Coupon) (e : G.Strand) (i : Fin 3) {t : ℝ}
    (ht : t ∈ G.domain e) :
    HasDerivWithinAt (fun u => G.curve e u i) (speed G e t i) (G.domain e) t := by
  have hd : HasDerivWithinAt (G.curve e) (speed G e t) (G.domain e) t := by
    rw [speed_eq_derivWithin]
    exact ((contDiffOn_curve G e).differentiableOn (by simp) t ht).hasDerivWithinAt
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hd

lemma continuousOn_coord (G : Tangle κ Coupon) (e : G.Strand) (i : Fin 3) :
    ContinuousOn (fun u => G.curve e u i) (G.domain e) := fun _ ht =>
  (hasDerivWithinAt_coord G e i ht).continuousWithinAt

lemma continuousOn_speed_coord (G : Tangle κ Coupon) (e : G.Strand) (i : Fin 3) :
    ContinuousOn (fun u => speed G e u i) (G.domain e) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn (continuousOn_speed G e)

lemma convex_domain (G : Tangle κ Coupon) (e : G.Strand) : Convex ℝ (G.domain e) := by
  rcases e with i | i
  exacts [convex_univ, convex_Icc _ _]

/-- Where a coordinate of the velocity, with a sign, is positive near a point, that coordinate
with that sign grows. -/
lemma exists_strictMonoOn_coord (G : Tangle κ Coupon) (e : G.Strand) (i : Fin 3) {ε t₀ : ℝ}
    (ht : t₀ ∈ G.domain e) (hpos : 0 < ε * speed G e t₀ i) :
    ∃ δ > 0, StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ)) ∧
      ∀ u ∈ G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ), 0 < ε * speed G e u i := by
  have hev : ∀ᶠ u in 𝓝[G.domain e] t₀, 0 < ε * speed G e u i :=
    (((continuousOn_speed_coord G e i) t₀ ht).const_smul ε).eventually (lt_mem_nhds hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  rw [Real.ball_eq_Ioo, inter_comm] at hball
  refine ⟨δ, hδ, ?_, hball⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => ε * speed G e u i)
    ((convex_domain G e).inter (convex_Ioo _ _))
    ((continuousOn_const.mul (continuousOn_coord G e i)).mono inter_subset_left)
    (fun u hu => ?_) fun u hu => hball (interior_subset hu)
  exact ((hasDerivWithinAt_coord G e i (interior_subset hu).1).const_mul ε).mono
    fun v hv => (interior_subset hv).1

/-- Along a strand a coordinate that grows, with a sign, has velocity of that sign. -/
lemma mul_speed_nonneg (G : Tangle κ Coupon) (e : G.Strand) (i : Fin 3) {ε c d : ℝ}
    (hmono : StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo c d)) {t : ℝ}
    (ht : t ∈ G.domain e ∩ Ioo c d) : 0 ≤ ε * speed G e t i := by
  have hd := ((hasDerivWithinAt_coord G e i ht.1).const_mul ε).mono
    (inter_subset_left (t := Ioo c d))
  have hu : UniqueDiffWithinAt ℝ (G.domain e ∩ Ioo c d) t :=
    (uniqueDiffOn_domain G e t ht.1).inter (Ioo_mem_nhds ht.2.1 ht.2.2)
  rw [← hd.derivWithin hu]
  exact hmono.monotoneOn.derivWithin_nonneg

/-- A continuous function without zeros on a convex set has one sign there. -/
lemma forall_pos_or_forall_neg {f : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) :
    (∀ x ∈ S, 0 < f x) ∨ ∀ x ∈ S, f x < 0 := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx, hx0⟩, y, hy, hy0⟩ := h
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hx hy hf ⟨hx0, hy0⟩
  exact h0 z hz hz0

/-- A function that grows on both sides of a point grows across it. -/
lemma strictMonoOn_of_sides {f : ℝ → ℝ} {l c r : ℝ} (h1 : StrictMonoOn f (Icc l c))
    (h2 : StrictMonoOn f (Icc c r)) : StrictMonoOn f (Icc l r) := by
  intro x hx y hy hxy
  rcases le_total y c with hy' | hy'
  · exact h1 ⟨hx.1, hxy.le.trans hy'⟩ ⟨hy.1, hy'⟩ hxy
  rcases le_total c x with hx' | hx'
  · exact h2 ⟨hx', hx.2⟩ ⟨hy', hy.2⟩ hxy
  rcases hx'.eq_or_lt with rfl | hx''
  · exact h2 (left_mem_Icc.2 (hy'.trans hy.2)) ⟨hy', hy.2⟩ hxy
  · exact (h1 ⟨hx.1, hx'⟩ (right_mem_Icc.2 (hx.1.trans hx')) hx'').trans_le
      (h2.monotoneOn (left_mem_Icc.2 (hy'.trans hy.2)) ⟨hy', hy.2⟩ hy')

/-- The velocity at an end on a flat coupon is vertical, into the coupon at the second end and out
of it at the first: with `σ` negative on the lower and positive on the upper side, `σ` times the
vertical velocity is positive at a first and negative at a second end. -/
lemma end_speed {i : Fin G.numEdges} {b : Fin 2} {c : Fin G.numCoupons} {q : Space} {r h : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hflat : EqOn (G.coupon c) (flatCoupon q r h) (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (he : G.curve (.inr i) ((b : ℕ) : ℝ) = G.coupon c p) :
    (p.2 = 0 ∨ p.2 = 1) ∧
      speed G (.inr i) ((b : ℕ) : ℝ) 0 = 0 ∧ speed G (.inr i) ((b : ℕ) : ℝ) 2 = 0 ∧
      0 < (1 - 2 * ((b : ℕ) : ℝ)) * (2 * p.2 - 1) * speed G (.inr i) ((b : ℕ) : ℝ) 1 ∧
      ∃ e : ℝ, 0 < r * e * ((1 - 2 * ((b : ℕ) : ℝ)) * (2 * p.2 - 1)) * -1 ∧
        ((G.edge i ((b : ℕ) : ℝ)).2 : Space) = (r * e) • EuclideanSpace.single 0 1 := by
  obtain ⟨i', b', port, hi, hb, hend, rfl⟩ :=
    G.exists_port_of_curve_eq_coupon (e := .inr i) (arcEnd_mem_Icc b) hp he
  obtain rfl := Sum.inr_injective hi
  obtain rfl : b = b' := Fin.ext (Nat.cast_injective hb)
  obtain ⟨-, hdir, -, α, e, hα, hαe, hv, hn⟩ := G.attached i b c port hend
  have hd : ∀ w : ℝ × ℝ, (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G.coupon c)
      ((G.label c).portPoint port) w : Space) = (r * w.1) • EuclideanSpace.single 0 1 +
        (h * w.2) • EuclideanSpace.single 1 1 :=
    differential_coupon_of_flat (fun p hp => hflat hp) hp
  have hv' : speed G (.inr i) ((b : ℕ) : ℝ) = (α * h) • EuclideanSpace.single 1 1 := by
    refine Eq.trans hv ?_
    rw [hd]
    simp [smul_smul]
  have hn' : ((G.edge i ((b : ℕ) : ℝ)).2 : Space) = (r * e) • EuclideanSpace.single 0 1 := by
    refine Eq.trans hn ?_
    rw [hd]
    simp [smul_smul, mul_comm]
    rfl
  have hσ : 0 < (1 - 2 * ((b : ℕ) : ℝ)) * (2 * ((G.label c).portPoint port).2 - 1) * α := by
    rcases port with j | j <;>
      simp only [CouponLabel.portPoint, CouponLabel.arrives, CouponLabel.portEnd, Sum.elim_inl,
        Sum.elim_inr] at hdir hα ⊢ <;>
      fin_cases b <;> simp at hdir <;> simp [hdir] at hα <;> norm_num <;> linarith
  refine ⟨by rcases port with j | j <;> simp [CouponLabel.portPoint], by simp [hv'],
    by simp [hv'], ?_,
    e, ?_, hn'⟩
  · rw [hv']
    simpa [mul_assoc] using mul_pos hσ hh
  · have he0 : (1 - 2 * ((b : ℕ) : ℝ)) * (2 * ((G.label c).portPoint port).2 - 1) * e < 0 := by
      by_contra! hle
      nlinarith [mul_neg_of_pos_of_neg hσ hαe, mul_nonneg (mul_self_nonneg α) hle]
    nlinarith

/-- Next to an end on a flat coupon the heights of an arc are outside the band of the coupon, on
the side of the end. -/
lemma eventually_outside {i : Fin G.numEdges} {b : Fin 2} {c : Fin G.numCoupons} {q : Space}
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h) (hflat : EqOn (G.coupon c) (flatCoupon q r h) (Icc 0 1))
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1)
    (he : G.curve (.inr i) ((b : ℕ) : ℝ) = G.coupon c p) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, t ≠ ((b : ℕ) : ℝ) → |t - ((b : ℕ) : ℝ)| < δ →
      0 < (2 * p.2 - 1) * (G.curve (.inr i) t 1 - (q 1 + h * p.2)) := by
  obtain ⟨hside, -, -, hpos, -⟩ := end_speed hr hh hflat hp he
  obtain ⟨δ, hδ, hmono, -⟩ := exists_strictMonoOn_coord G (.inr i) 1
    (ε := (1 - 2 * ((b : ℕ) : ℝ)) * (2 * p.2 - 1)) (arcEnd_mem_Icc b) hpos
  refine ⟨δ, hδ, fun t ht hne hlt => ?_⟩
  have hy : G.curve (.inr i) ((b : ℕ) : ℝ) 1 = q 1 + h * p.2 := by
    rw [he, hflat hp]; simp [flatCoupon]
  obtain ⟨h1, h2⟩ := abs_lt.1 hlt
  have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 ∩ Ioo (((b : ℕ) : ℝ) - δ) (((b : ℕ) : ℝ) + δ) :=
    ⟨arcEnd_mem_Icc b, by linarith, by linarith⟩
  have ht' : t ∈ Icc (0 : ℝ) 1 ∩ Ioo (((b : ℕ) : ℝ) - δ) (((b : ℕ) : ℝ) + δ) :=
    ⟨ht, by linarith, by linarith⟩
  fin_cases b
  · have h0 : (0 : ℝ) < t := ht.1.lt_of_ne (by simpa [eq_comm] using hne)
    have := hmono hb ht' (by simpa using h0)
    simp only [Nat.cast_zero] at this hy ⊢
    rw [hy] at this
    nlinarith
  · have h0 : t < (1 : ℝ) := ht.2.lt_of_ne (by simpa using hne)
    have := hmono ht' hb (by simpa using h0)
    simp only [Nat.cast_one] at this hy ⊢
    rw [hy] at this
    nlinarith

end Coordinates

section Correspondence

variable (hA : Agrees (RibbonPicture.ofGraph G) (RibbonPicture.ofGraph G') g a b a' b' R C)
include hA

lemma Agrees.speed_one_ne_zero_of_height {E : Set ℝ}
    (hdir : ∀ p ∈ R, p.1 1 ∉ E → ∀ d ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.proj = p.1 →
      ∀ d' ∈ (RibbonPicture.ofGraph G').ribbons, d'.framed.proj = p.2 →
        d.colour = d'.colour ∧ 0 < coord 1 d.direction * coord 1 d'.direction)
    {p : Space × Space} (hp : p ∈ R) (hE : p.1 1 ∉ E) :
    (∀ e t, t ∈ G.domain e → G.curve e t = p.1 → speed G e t 1 ≠ 0) ∧
      ∀ e t, t ∈ G'.domain e → G'.curve e t = p.2 → speed G' e t 1 ≠ 0 := by
  obtain ⟨⟨d, hd, hd1⟩, ⟨d', hd', hd2⟩, -, -⟩ := hA.mem p hp
  constructor <;> intro e t ht h
  · exact left_ne_zero_of_mul
      (hdir p hp hE _ ⟨e, t, ht, 1, one_pos, by rw [one_smul]⟩ h d' hd' hd2).2.ne'
  · exact right_ne_zero_of_mul
      (hdir p hp hE d hd hd1 _ ⟨e, t, ht, 1, one_pos, by rw [one_smul]⟩ h).2.ne'

/-- Only finitely many parameters in a period have horizontal velocity. -/
lemma Agrees.finite_critical (e : G.Strand) :
    {t ∈ G.domain e ∩ Ico 0 1 | speed G e t 1 = 0}.Finite := by
  obtain ⟨E, hE, hdir⟩ := hA.directed
  refine (hE.biUnion fun y _ => hA.finite_param_height e y).subset fun t ⟨ht, h0⟩ => ?_
  refine mem_biUnion (by_contra fun hE' => ?_) ⟨ht, rfl⟩
  obtain ⟨w, hw⟩ := hA.covered _ (mem_ribbonSet_ofGraph.2 ⟨e, t, ht.1, rfl⟩)
  exact (hA.speed_one_ne_zero_of_height hdir hw hE').1 e t ht.1 rfl h0

/-- Only finitely many parameters in a period have horizontal velocity in the second graph. -/
lemma Agrees.finite_critical' (e : G'.Strand) :
    {t ∈ G'.domain e ∩ Ico 0 1 | speed G' e t 1 = 0}.Finite := by
  obtain ⟨E, hE, hdir⟩ := hA.directed
  refine Finite.of_finite_image (f := G'.curve e) ?_ fun s hs t ht h => ?_
  · refine (hE.biUnion fun y _ => (hA.finite_level y).image Prod.snd).subset ?_
    rintro _ ⟨t, ⟨ht, h0⟩, rfl⟩
    obtain ⟨z, hz⟩ := hA.covered' _ (mem_ribbonSet_ofGraph.2 ⟨e, t, ht.1, rfl⟩)
    refine mem_biUnion (by_contra fun hE' => ?_) ⟨_, ⟨hz, rfl⟩, rfl⟩
    exact (hA.speed_one_ne_zero_of_height hdir hz hE').2 e t ht.1 rfl h0
  · obtain ⟨-, h⟩ := sameParam_of_curve_eq G' (a := (e, s)) (b := (e, t)) hs.1.1 ht.1.1 h
    rcases h with h | ⟨-, -, k, hk⟩
    · exact h
    · have e1 : (k : ℝ) < 1 := by linarith [ht.1.2.2, hs.1.2.1]
      have e2 : (-1 : ℝ) < k := by linarith [ht.1.2.1, hs.1.2.2]
      have a1 : k < 1 := by exact_mod_cast e1
      have a2 : -1 < k := by exact_mod_cast e2
      obtain rfl : k = 0 := by omega
      simpa using hk.symm

/-- At a horizontal point the velocity is horizontal and not zero. -/
lemma Agrees.speed_zero_ne_zero (e : G.Strand) {t : ℝ} (ht : t ∈ G.domain e)
    (h : speed G e t 1 = 0) : speed G e t 0 ≠ 0 := fun h0 => by
  have hd : 0 < speed G e t 0 * coord 1 (G.band e t) - speed G e t 1 * coord 0 (G.band e t) :=
    (hA.framed (G.band e t, ⟨G.curve e t, G.velocity e t⟩, G.strandColour e)
      ⟨e, t, ht, 1, one_pos, by rw [one_smul]⟩).2
  simp [h, h0] at hd

/-- At a horizontal point of the second graph the velocity is horizontal and not zero. -/
lemma Agrees.speed_zero_ne_zero' (e : G'.Strand) {t : ℝ} (ht : t ∈ G'.domain e)
    (h : speed G' e t 1 = 0) : speed G' e t 0 ≠ 0 := fun h0 => by
  have hd : 0 < speed G' e t 0 * coord 1 (G'.band e t) - speed G' e t 1 * coord 0 (G'.band e t) :=
    (hA.framed' (G'.band e t, ⟨G'.curve e t, G'.velocity e t⟩, G'.strandColour e)
      ⟨e, t, ht, 1, one_pos, by rw [one_smul]⟩).2
  simp [h, h0] at hd

omit hA in
/-- An increasing change of parameter along corresponding points takes an inner parameter to an
inner parameter. -/
lemma Matching.param_mem_interior (M : Matching G G' R C) {e : G.Strand} {t : ℝ}
    (ht : t ∈ interior (G.domain e)) :
    M.param e t ∈ interior (G'.domain (Sum.map M.eL M.eE e)) := by
  rcases e with i | i
  · simp [EmbeddedRibbonGraph.domain]
  · rw [show G.domain (.inr i) = Icc (0 : ℝ) 1 from rfl, interior_Icc] at ht
    show M.param _ t ∈ interior (Icc (0 : ℝ) 1)
    rw [interior_Icc]
    exact ⟨M.param_zero i ▸ M.strictMonoOn (.inr i) (left_mem_Icc.2 zero_le_one)
        (Ioo_subset_Icc_self ht) ht.1,
      M.param_one i ▸ M.strictMonoOn (.inr i) (Ioo_subset_Icc_self ht)
        (right_mem_Icc.2 zero_le_one) ht.2⟩

/-- Where the height grows along a strand, with a sign, it grows along the corresponding one near
the corresponding parameter. -/
lemma Agrees.strictMonoOn_height_image (M : Matching G G' R C) {e : G.Strand} {t₀ δ ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hδ : 0 < δ) (hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ G.domain e)
    (hmono : StrictMonoOn (fun u => ε * G.curve e u 1) (Icc (t₀ - δ) (t₀ + δ))) :
    StrictMonoOn (fun u => ε * G'.curve (Sum.map M.eL M.eE e) u 1)
        (Icc (M.param e (t₀ - δ)) (M.param e (t₀ + δ))) ∧
      M.param e (t₀ - δ) < M.param e t₀ ∧ M.param e t₀ < M.param e (t₀ + δ) := by
  have hψ := (M.continuousOn e).mono hsub
  have hm := (M.strictMonoOn e).mono hsub
  refine ⟨fun x hx y hy hxy => ?_, hm ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith), hm ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)⟩
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by linarith) hψ hx
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith) hψ hy
  have hst : s < t := lt_of_not_ge fun h => (hm.monotoneOn ht hs h).not_gt hxy
  obtain ⟨-, -, ys, es⟩ := hA.mem _ (M.pairs e s (hsub hs))
  obtain ⟨-, -, yt, et⟩ := hA.mem _ (M.pairs e t (hsub ht))
  have h := hmono hs ht hst
  dsimp only at h es et ⊢
  rw [es, et]
  rcases hε with rfl | rfl
  · simpa using hA.strictMonoOn ys yt (by simpa using h)
  · simpa using hA.strictMonoOn yt ys (by simpa using h)

/-- At an end both graphs run vertically, in one direction. -/
lemma Agrees.exists_window_end (hG : G.numEnds = 0) (M : Matching G G' R C) (i : Fin G.numEdges)
    (b : Fin 2) :
    ∃ ε δ : ℝ, 0 < δ ∧ ε ≠ 0 ∧
      StrictMonoOn (fun u => ε * G.curve (.inr i) u 1)
        (G.domain (.inr i) ∩ Ioo (((b : ℕ) : ℝ) - δ) (((b : ℕ) : ℝ) + δ)) ∧
      StrictMonoOn (fun u => ε * G'.curve (.inr (M.eE i)) u 1)
        (G'.domain (.inr (M.eE i)) ∩ Ioo (M.param (.inr i) ((b : ℕ) : ℝ) - δ)
          (M.param (.inr i) ((b : ℕ) : ℝ) + δ)) := by
  have ht₀ : ((b : ℕ) : ℝ) ∈ G.domain (.inr i) := arcEnd_mem_Icc b
  obtain ⟨⟨c, j⟩, hb⟩ := G.exists_endpoint_eq_inl hG (i, b)
  obtain ⟨d, hd, hl, h1, h2⟩ := M.coupon c
  have F := hA.fits d hd
  have hp := (G.label c).portPoint_mem j
  have hb1 : G.curve (.inr i) ((b : ℕ) : ℝ) = G.coupon c ((G.label c).portPoint j) :=
    (G.attached i b c j hb).2.2.1
  have hψb : M.param (.inr i) ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [M.param_zero, M.param_one]
  have hb2 : G'.curve (.inr (M.eE i)) ((b : ℕ) : ℝ) =
      G'.coupon (M.eC c) ((G.label c).portPoint j) := by
    have hR := M.pairs (.inr i) _ ht₀
    rw [Sum.map_inr, hψb, hb1, h1 hp] at hR
    rw [h2 hp]
    refine hA.right_unique hR ?_
    have : d.label = G.label c → (d.point ((G.label c).portPoint j),
        d.point' ((G.label c).portPoint j)) ∈ R := fun e => by
      obtain ⟨j', hj'⟩ : (G.label c).portPoint j ∈ range d.label.portPoint :=
        e.symm ▸ mem_range_self j
      rw [← hj']
      exact F.port j'
    exact this hl
  obtain ⟨-, -, -, hv, -⟩ := end_speed F.width_pos F.height_pos h1 hp hb1
  obtain ⟨-, -, -, hv', -⟩ := end_speed F.width'_pos F.height'_pos h2 hp hb2
  set ε := (1 - 2 * ((b : ℕ) : ℝ)) * (2 * ((G.label c).portPoint j).2 - 1)
  obtain ⟨δ, hδ, hm, -⟩ := exists_strictMonoOn_coord G (.inr i) 1 ht₀ hv
  obtain ⟨δ', hδ', hm', -⟩ := exists_strictMonoOn_coord G' (.inr (M.eE i)) 1
    (arcEnd_mem_Icc b) hv'
  refine ⟨ε, min δ δ', lt_min hδ hδ', left_ne_zero_of_mul hv.ne', hm.mono ?_, ?_⟩
  · exact inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind))
  · rw [hψb]
    exact hm'.mono (inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind)))

/-- Next to an inner parameter there is no other horizontal point on a strand. -/
lemma Agrees.exists_isolated (e : G.Strand) {t₀ : ℝ} (hint : t₀ ∈ interior (G.domain e)) :
    ∃ δ > 0, Icc (t₀ - δ) (t₀ + δ) ⊆ G.domain e ∧
      ∀ u ∈ Icc (t₀ - δ) (t₀ + δ), u ≠ t₀ → speed G e u 1 ≠ 0 := by
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hper : ∀ {k : ℤ}, e ∈ range Sum.inl ∨ k = 0 →
      ∀ u, speed G e (u + k) = speed G e u := fun {k} hk u => by
    rcases hk with ⟨i, rfl⟩ | rfl
    · simpa using (RibbonTangle.periodic_speed G i).int_mul k u
    · simp
  have hfin : {u ∈ Icc (t₀ - r / 2) (t₀ + r / 2) ∩ G.domain e | speed G e u 1 = 0}.Finite := by
    rcases e with i | i
    · refine ((finite_Icc ⌊t₀ - r / 2⌋ ⌊t₀ + r / 2⌋).biUnion fun k _ =>
        (hA.finite_critical (.inl i)).image fun u => u + (k : ℝ)).subset ?_
      rintro u ⟨⟨⟨hu1, hu2⟩, -⟩, hu0⟩
      refine mem_biUnion (x := ⌊u⌋) ⟨Int.floor_mono hu1, Int.floor_mono hu2⟩
        ⟨Int.fract u, ⟨⟨trivial, Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_⟩,
          Int.fract_add_floor u⟩
      rw [← hper (k := ⌊u⌋) (.inl ⟨i, rfl⟩) (Int.fract u), Int.fract_add_floor]
      exact hu0
    · refine ((hA.finite_critical (.inr i)).insert 1).subset ?_
      rintro u ⟨⟨-, hu⟩, hu0⟩
      rcases (show u ≤ 1 from hu.2).eq_or_lt with rfl | h
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨⟨hu, hu.1, h⟩, hu0⟩
  have hopen : (({u ∈ Icc (t₀ - r / 2) (t₀ + r / 2) ∩ G.domain e | speed G e u 1 = 0} \ {t₀})ᶜ ∩
      Ioo (t₀ - r / 2) (t₀ + r / 2)) ∈ 𝓝 t₀ :=
    inter_mem ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
      (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨δ, hδ, hδb⟩ := Metric.mem_nhds_iff.1 hopen
  refine ⟨δ / 2, half_pos hδ, fun u hu => hrsub ?_, fun u hu hne h0 => ?_⟩
  · have := (hδb (show u ∈ Metric.ball t₀ δ by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)).2
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · obtain ⟨hbad, hu'⟩ := hδb (show u ∈ Metric.ball t₀ δ by
      rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    refine hbad ⟨⟨⟨Ioo_subset_Icc_self hu', hrsub ?_⟩, h0⟩, hne⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩

/-- At an extremum of the height both strands run horizontally, in one direction. -/
lemma Agrees.speed_mul_pos (M : Matching G G' R C) (e : G.Strand) {t₀ δ ε : ℝ}
    (hint : t₀ ∈ interior (G.domain e)) (hδ : 0 < δ)
    (hδsub : Icc (t₀ - δ) (t₀ + δ) ⊆ G.domain e) (hε : ε = 1 ∨ ε = -1)
    (hml : StrictMonoOn (fun u => ε * G.curve e u 1) (Icc (t₀ - δ) t₀))
    (hmr : StrictMonoOn (fun u => -ε * G.curve e u 1) (Icc t₀ (t₀ + δ))) :
    0 < speed G e t₀ 0 * speed G' (Sum.map M.eL M.eE e) (M.param e t₀) 0 := by
  set e' := Sum.map M.eL M.eE e
  set ψ := M.param e
  have ht₀ : t₀ ∈ G.domain e := interior_subset hint
  have hint' : ψ t₀ ∈ interior (G'.domain e') := M.param_mem_interior hint
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  -- the velocity is horizontal in both graphs
  have hext : IsLocalMax (fun u => ε * G.curve e u 1) t₀ := by
    filter_upwards [Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ)] with u hu
    rcases le_total u t₀ with h | h
    · exact hml.monotoneOn ⟨hu.1.le, h⟩ (right_mem_Icc.2 (by linarith)) h
    · have := hmr.monotoneOn (left_mem_Icc.2 (by linarith)) ⟨h, hu.2.le⟩ h
      linarith
  have hv0 : speed G e t₀ 1 = 0 := by
    have := hext.hasDerivAt_eq_zero ((hasDerivAt_height hint).const_mul ε)
    exact (mul_eq_zero.1 this).resolve_left hε0
  have hψc : ContinuousOn ψ (Icc (t₀ - δ) (t₀ + δ)) := (M.continuousOn e).mono hδsub
  have hψm : StrictMonoOn ψ (Icc (t₀ - δ) (t₀ + δ)) := (M.strictMonoOn e).mono hδsub
  have hmem0 : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hext' : IsLocalMax (fun u => ε * G'.curve e' u 1) (ψ t₀) := by
    have hl := hψm ⟨le_rfl, by linarith⟩ hmem0 (by linarith)
    have hr' := hψm hmem0 ⟨by linarith, le_rfl⟩ (by linarith)
    filter_upwards [Ioo_mem_nhds hl hr'] with u hu
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (by linarith) hψc (Ioo_subset_Icc_self hu)
    obtain ⟨-, -, yt, et⟩ := hA.mem _ (M.pairs e t (hδsub ht))
    obtain ⟨-, -, y0, e0⟩ := hA.mem _ (M.pairs e t₀ ht₀)
    dsimp only at et e0
    have hle : ε * G.curve e t 1 ≤ ε * G.curve e t₀ 1 := by
      rcases le_total t t₀ with h | h
      · exact hml.monotoneOn ⟨ht.1, h⟩ (right_mem_Icc.2 (by linarith)) h
      · have := hmr.monotoneOn (left_mem_Icc.2 (by linarith)) ⟨h, ht.2⟩ h
        linarith
    show ε * G'.curve e' (ψ t) 1 ≤ ε * G'.curve e' (ψ t₀) 1
    rw [et, e0]
    rcases hε with rfl | rfl
    · simpa using hA.strictMonoOn.monotoneOn yt y0 (by simpa using hle)
    · simpa using hA.strictMonoOn.monotoneOn y0 yt (by simpa using hle)
  have hv0' : speed G' e' (ψ t₀) 1 = 0 := by
    have := hext'.hasDerivAt_eq_zero ((hasDerivAt_height hint').const_mul ε)
    exact (mul_eq_zero.1 this).resolve_left hε0
  have hx := hA.speed_zero_ne_zero e ht₀ hv0
  have hx' := hA.speed_zero_ne_zero' e' (interior_subset hint') hv0'
  obtain ⟨δ₁, hδ₁, hm₁, hp₁⟩ := exists_strictMonoOn_coord G e 0 ht₀
    (mul_self_pos.2 hx : 0 < speed G e t₀ 0 * speed G e t₀ 0)
  obtain ⟨δ₂, hδ₂, hm₂, hp₂⟩ := exists_strictMonoOn_coord G' e' 0 (interior_subset hint')
    (mul_self_pos.2 hx' : 0 < speed G' e' (ψ t₀) 0 * speed G' e' (ψ t₀) 0)
  -- two nearby parameters at one height order the horizontal velocities
  have hev : ∀ᶠ u in 𝓝 t₀, u ∈ Icc (t₀ - δ) (t₀ + δ) ∧ u ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) ∧
      ψ u ∈ Ioo (ψ t₀ - δ₂) (ψ t₀ + δ₂) := by
    have hc : ContinuousAt ψ t₀ := hψc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    filter_upwards [Icc_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ),
      Ioo_mem_nhds (sub_lt_self t₀ hδ₁) (lt_add_of_pos_right t₀ hδ₁),
      hc.eventually (Ioo_mem_nhds (sub_lt_self (ψ t₀) hδ₂) (lt_add_of_pos_right _ hδ₂))]
      with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨h, hh, hhb⟩ := Metric.eventually_nhds_iff.1 hev
  set w := h / 2 with hw2
  have hw : 0 < w := half_pos hh
  have hin : ∀ u ∈ Icc (t₀ - w) (t₀ + w), u ∈ Icc (t₀ - δ) (t₀ + δ) ∧
      u ∈ Ioo (t₀ - δ₁) (t₀ + δ₁) ∧ ψ u ∈ Ioo (ψ t₀ - δ₂) (ψ t₀ + δ₂) := fun u hu => hhb (by
    rw [Real.dist_eq]; exact abs_lt.2 ⟨by linarith [hu.1, hw2], by linarith [hu.2, hw2]⟩)
  have hwl := hin (t₀ - w) ⟨le_rfl, by linarith⟩
  have hwr := hin (t₀ + w) ⟨by linarith, le_rfl⟩
  set f := fun u => ε * G.curve e u 1
  have hl : f (t₀ - w) < f t₀ :=
    hml ⟨hwl.1.1, by linarith⟩ (right_mem_Icc.2 (by linarith)) (by linarith)
  have hr' : f (t₀ + w) < f t₀ := by
    have := hmr (left_mem_Icc.2 (by linarith)) ⟨by linarith, hwr.1.2⟩
      (show t₀ < t₀ + w by linarith)
    simp only [f]
    linarith
  have hfc : ContinuousOn f (Icc (t₀ - δ) (t₀ + δ)) :=
    (continuousOn_const.mul (continuousOn_coord G e 1)).mono hδsub
  set lev := max (f (t₀ - w)) (f (t₀ + w))
  have hlev : lev < f t₀ := max_lt hl hr'
  obtain ⟨u, hu, huf⟩ := intermediate_value_Icc (show t₀ - w ≤ t₀ by linarith)
    (hfc.mono (Icc_subset_Icc hwl.1.1 (by linarith)))
    (show lev ∈ Icc _ _ from ⟨le_max_left _ _, hlev.le⟩)
  obtain ⟨v, hv, hvf⟩ := intermediate_value_Icc' (show t₀ ≤ t₀ + w by linarith)
    (hfc.mono (Icc_subset_Icc (by linarith) hwr.1.2))
    (show lev ∈ Icc _ _ from ⟨le_max_right _ _, hlev.le⟩)
  have hu0 : u < t₀ := hu.2.lt_of_ne fun h => hlev.ne (by rw [← huf, h])
  have hv0 : t₀ < v := hv.1.lt_of_ne' fun h => hlev.ne (by rw [← hvf, h])
  have hu' := hin u ⟨hu.1, by linarith [hu.2]⟩
  have hv' := hin v ⟨by linarith [hv.1], hv.2⟩
  have heq : G.curve e u 1 = G.curve e v 1 := mul_left_cancel₀ hε0 (huf.trans hvf.symm)
  have hX := hm₁ ⟨hδsub hu'.1, hu'.2.1⟩ ⟨hδsub hv'.1, hv'.2.1⟩ (hu0.trans hv0)
  have hX' := hm₂ ⟨M.mapsTo e (hδsub hu'.1), hu'.2.2⟩ ⟨M.mapsTo e (hδsub hv'.1), hv'.2.2⟩
    (hψm hu'.1 hv'.1 (hu0.trans hv0))
  have hord := hA.order _ (M.pairs e u (hδsub hu'.1)) _ (M.pairs e v (hδsub hv'.1))
    (fun h => hX.ne (congrArg (fun p => speed G e t₀ 0 * (Prod.fst p : Space) 0) h)) heq
  dsimp only at hX hX' hord
  rcases hord with h | ⟨h, -⟩
  · rcases lt_or_gt_of_ne (mul_ne_zero hx hx') with hn | hn
    · exfalso
      nlinarith [mul_pos (sub_pos.2 hX) (sub_pos.2 hX')]
    · exact hn
  · rw [h] at hX
    exact absurd hX (lt_irrefl _)

/-- **Near each parameter a coordinate of the plane grows or falls alike along corresponding
strands.** -/
theorem Agrees.exists_window (hG : G.numEnds = 0) (M : Matching G G' R C) (e : G.Strand)
    {t₀ : ℝ}
    (ht₀ : t₀ ∈ G.domain e) :
    ∃ (i : Fin 3) (ε δ : ℝ), (i = 0 ∨ i = 1) ∧ 0 < δ ∧
      StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ)) ∧
      StrictMonoOn (fun u => ε * G'.curve (Sum.map M.eL M.eE e) u i)
        (G'.domain (Sum.map M.eL M.eE e) ∩ Ioo (M.param e t₀ - δ) (M.param e t₀ + δ)) ∧
      (i = 0 → ∀ u ∈ G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ), 0 < ε * speed G e u i) ∧
      (i = 0 → ∀ u ∈ G'.domain (Sum.map M.eL M.eE e) ∩ Ioo (M.param e t₀ - δ) (M.param e t₀ + δ),
        0 < ε * speed G' (Sum.map M.eL M.eE e) u i) ∧ ε ≠ 0 := by
  set e' := Sum.map M.eL M.eE e with he'
  set ψ := M.param e
  by_cases hint : t₀ ∈ interior (G.domain e)
  swap
  · -- at an end
    obtain ⟨i, b, rfl, rfl⟩ : ∃ (i : Fin G.numEdges) (b : Fin 2),
        e = .inr i ∧ t₀ = ((b : ℕ) : ℝ) := by
      rcases e with i | i
      · simp [EmbeddedRibbonGraph.domain] at hint
      rw [show G.domain (.inr i) = Icc (0 : ℝ) 1 from rfl, interior_Icc] at hint
      change t₀ ∈ Icc (0 : ℝ) 1 at ht₀
      rcases ht₀.1.eq_or_lt with h | h
      · exact ⟨i, 0, rfl, by simp [h]⟩
      · exact ⟨i, 1, rfl, by simpa using ht₀.2.eq_or_lt.resolve_right fun h' => hint ⟨h, h'⟩⟩
    obtain ⟨ε, δ, hδ, hε, h1, h2⟩ := hA.exists_window_end hG M i b
    exact ⟨1, ε, δ, .inr rfl, hδ, h1, h2, by simp, by simp, hε⟩
  -- the neighbourhood of an inner parameter
  obtain ⟨δ, hδ, hδsub, hzero⟩ := hA.exists_isolated e hint
  have hcont := (continuousOn_speed_coord G e 1).mono hδsub
  have hsign : ∀ l r' : ℝ, Ioo l r' ⊆ Icc (t₀ - δ) (t₀ + δ) → t₀ ∉ Ioo l r' →
      (∀ u ∈ Ioo l r', 0 < speed G e u 1) ∨ ∀ u ∈ Ioo l r', speed G e u 1 < 0 :=
    fun l r' hsub hnot => forall_pos_or_forall_neg isPreconnected_Ioo (hcont.mono hsub)
      fun u hu => hzero u (hsub hu) fun e => hnot (e ▸ hu)
  have hmono : ∀ l r' ε' : ℝ, Icc l r' ⊆ Icc (t₀ - δ) (t₀ + δ) →
      (∀ u ∈ Ioo l r', 0 < ε' * speed G e u 1) →
      StrictMonoOn (fun u => ε' * G.curve e u 1) (Icc l r') := fun l r' ε' hsub hpos =>
    strictMonoOn_of_hasDerivWithinAt_pos (f' := fun u => ε' * speed G e u 1) (convex_Icc _ _)
      ((continuousOn_const.mul (continuousOn_coord G e 1)).mono (hsub.trans hδsub))
      (fun u hu => by
        exact ((hasDerivWithinAt_coord G e 1 (hδsub (hsub (interior_subset hu)))).const_mul
          ε').mono fun v hv => hδsub (hsub (interior_subset hv)))
      (by rw [interior_Icc]; exact hpos)
  -- when the height grows, or falls, across the point
  have hA' : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      StrictMonoOn (fun u => ε * G.curve e u 1) (Icc (t₀ - δ) (t₀ + δ)) →
      ∃ (i : Fin 3) (ε δ : ℝ), (i = 0 ∨ i = 1) ∧ 0 < δ ∧
        StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ)) ∧
        StrictMonoOn (fun u => ε * G'.curve e' u i)
          (G'.domain e' ∩ Ioo (ψ t₀ - δ) (ψ t₀ + δ)) ∧
        (i = 0 → ∀ u ∈ G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ), 0 < ε * speed G e u i) ∧
        (i = 0 → ∀ u ∈ G'.domain e' ∩ Ioo (ψ t₀ - δ) (ψ t₀ + δ), 0 < ε * speed G' e' u i) ∧
        ε ≠ 0 := fun ε hε hm => by
    obtain ⟨hm', hl, hr'⟩ := hA.strictMonoOn_height_image M hε hδ hδsub hm
    refine ⟨1, ε, min δ (min (ψ t₀ - ψ (t₀ - δ)) (ψ (t₀ + δ) - ψ t₀)), .inr rfl,
      lt_min hδ (lt_min (sub_pos.2 hl) (sub_pos.2 hr')), hm.mono ?_, hm'.mono ?_, by simp,
      by simp, by rcases hε with rfl | rfl <;> norm_num⟩
    · exact inter_subset_right.trans (Ioo_subset_Icc_self.trans'
        (Ioo_subset_Ioo (by linarith [min_le_left δ (min (ψ t₀ - ψ (t₀ - δ))
          (ψ (t₀ + δ) - ψ t₀))]) (by linarith [min_le_left δ (min (ψ t₀ - ψ (t₀ - δ))
          (ψ (t₀ + δ) - ψ t₀))])))
    · refine inter_subset_right.trans (Ioo_subset_Icc_self.trans' (Ioo_subset_Ioo ?_ ?_))
      · linarith [(min_le_right δ (min (ψ t₀ - ψ (t₀ - δ)) (ψ (t₀ + δ) - ψ t₀))).trans
          (min_le_left _ _)]
      · linarith [(min_le_right δ (min (ψ t₀ - ψ (t₀ - δ)) (ψ (t₀ + δ) - ψ t₀))).trans
          (min_le_right _ _)]
  have hL : Ioo (t₀ - δ) t₀ ⊆ Icc (t₀ - δ) (t₀ + δ) :=
    fun u hu => ⟨hu.1.le, by linarith [hu.2]⟩
  have hR : Ioo t₀ (t₀ + δ) ⊆ Icc (t₀ - δ) (t₀ + δ) :=
    fun u hu => ⟨by linarith [hu.1], hu.2.le⟩
  have hL' : Icc (t₀ - δ) t₀ ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc_right (by linarith)
  have hR' : Icc t₀ (t₀ + δ) ⊆ Icc (t₀ - δ) (t₀ + δ) := Icc_subset_Icc_left (by linarith)
  -- otherwise it is an extremum
  obtain ⟨ε, hε, hml, hmr⟩ | hdone : (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      StrictMonoOn (fun u => ε * G.curve e u 1) (Icc (t₀ - δ) t₀) ∧
      StrictMonoOn (fun u => -ε * G.curve e u 1) (Icc t₀ (t₀ + δ))) ∨ _ := by
    rcases hsign _ _ hL (fun h => lt_irrefl _ h.2) with h1 | h1 <;>
      rcases hsign _ _ hR (fun h => lt_irrefl _ h.1) with h2 | h2
    · exact .inr (hA' 1 (.inl rfl) (strictMonoOn_of_sides
        (hmono _ _ 1 hL' fun u hu => by linarith [h1 u hu])
        (hmono _ _ 1 hR' fun u hu => by linarith [h2 u hu])))
    · exact .inl ⟨1, .inl rfl, hmono _ _ 1 hL' fun u hu => by linarith [h1 u hu],
        hmono _ _ (-1) hR' fun u hu => by linarith [h2 u hu]⟩
    · exact .inl ⟨-1, .inr rfl, hmono _ _ (-1) hL' fun u hu => by linarith [h1 u hu],
        hmono _ _ (- -1) hR' fun u hu => by linarith [h2 u hu]⟩
    · exact .inr (hA' (-1) (.inr rfl) (strictMonoOn_of_sides
        (hmono _ _ (-1) hL' fun u hu => by linarith [h1 u hu])
        (hmono _ _ (-1) hR' fun u hu => by linarith [h2 u hu])))
  swap
  · exact hdone
  have hsame := hA.speed_mul_pos M e hint hδ hδsub hε hml hmr
  have hint' : ψ t₀ ∈ interior (G'.domain e') := M.param_mem_interior hint
  have hx := left_ne_zero_of_mul hsame.ne'
  have hx' := right_ne_zero_of_mul hsame.ne'
  obtain ⟨δ₁, hδ₁, hm₁, hp₁⟩ := exists_strictMonoOn_coord G e 0 ht₀
    (mul_self_pos.2 hx : 0 < speed G e t₀ 0 * speed G e t₀ 0)
  obtain ⟨δ₂, hδ₂, hm₂, hp₂⟩ := exists_strictMonoOn_coord G' e' 0 (interior_subset hint')
    (mul_self_pos.2 hx' : 0 < speed G' e' (ψ t₀) 0 * speed G' e' (ψ t₀) 0)
  refine ⟨0, speed G e t₀ 0, min δ₁ δ₂, .inl rfl, lt_min hδ₁ hδ₂, hm₁.mono ?_, ?_,
    fun _ u hu => hp₁ u ⟨hu.1, ?_⟩, fun _ u hu => ?_, hx⟩
  · exact inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind))
  · intro x hx₁ y hy₁ hxy
    have := hm₂ (inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind)) hx₁)
      (inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind)) hy₁) hxy
    dsimp only at this ⊢
    rcases lt_or_gt_of_ne hx' with hn | hn
    · have : speed G e t₀ 0 < 0 := by nlinarith
      nlinarith
    · have : 0 < speed G e t₀ 0 := by nlinarith
      nlinarith
  · exact Ioo_subset_Ioo (by grind) (by grind) hu.2
  · have h := hp₂ u (inter_subset_inter_right _ (Ioo_subset_Ioo (by grind) (by grind)) hu)
    rcases lt_or_gt_of_ne hx' with hn | hn
    · have : speed G e t₀ 0 < 0 := by nlinarith
      nlinarith
    · have : 0 < speed G e t₀ 0 := by nlinarith
      nlinarith

end Correspondence

end Canon.Skein.OneWord

end
