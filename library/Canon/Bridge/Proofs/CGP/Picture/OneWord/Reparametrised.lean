import Canon.Bridge.Proofs.CGP.Picture.OneWord.Reparam
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Windows
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Stability
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Straight segments between graphs with agreeing pictures

Along changes of parameter that are uniformly near the matching ones, the straight segments
between corresponding strands and coupons of two graphs with agreeing pictures are embedded
strands that meet coupons at their places only and have an immersed projection, provided that no
two parameters with horizontal velocities are identified.

## Main definitions

* `Canon.Skein.OneWord.Matching.IsReparam`, `Canon.Skein.OneWord.Matching.blendPoint`,
  `Canon.Skein.OneWord.Matching.blendSpeed`, `Canon.Skein.OneWord.Matching.blendCoupon`

## Main results

* `Canon.Skein.OneWord.Agrees.exists_reparam`
-/

noncomputable section

open Set Function Filter
open scoped Manifold Topology ContDiff

namespace Canon.Skein.OneWord

open RibbonTangle (Space Tangle speed SameParam contDiffOn_curve periodic_curve periodic_speed
  sameParam_of_curve_eq shiftSet unit_subset_domain exists_shift_mem_unit apply_sub_shift
  sameParam_of_shift)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G G' : Tangle κ Coupon} {g : ℝ → ℝ} {a b a' b' : ℝ} {R : Set (Space × Space)}
  {C : Set (CouponPair κ Coupon)}

namespace Matching

variable (M : Matching G G' R C)

/-- The strand of the second graph for one of the first. -/
abbrev strand : G.Strand → G'.Strand := Sum.map M.eL M.eE

/-- Smooth increasing parameters of the strands of the second graph. -/
structure IsReparam (ρ : G.Strand → ℝ → ℝ) : Prop where
  smooth : ∀ e, ContDiff ℝ ∞ (ρ e)
  deriv_pos : ∀ e t, 0 < deriv (ρ e) t
  add_one : ∀ i t, ρ (.inl i) (t + 1) = ρ (.inl i) t + 1
  map_zero : ∀ i, ρ (.inr i) 0 = 0
  map_one : ∀ i, ρ (.inr i) 1 = 1
  surjective : ∀ i, Surjective (ρ (.inr i))

/-- The parameters are within `η` of the matching ones. -/
def IsNear (η : ℝ) (ρ : G.Strand → ℝ → ℝ) : Prop :=
  ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, |ρ e t - M.param e t| < η

/-- The points on the segment between corresponding strands. -/
def blendPoint (ρ : G.Strand → ℝ → ℝ) (s : ℝ) (e : G.Strand) (t : ℝ) : Space :=
  G.curve e t + s • (G'.curve (M.strand e) (ρ e t) - G.curve e t)

/-- The velocities on the segment between corresponding strands. -/
def blendSpeed (ρ : G.Strand → ℝ → ℝ) (s : ℝ) (e : G.Strand) (t : ℝ) : Space :=
  speed G e t + s • (deriv (ρ e) t • speed G' (M.strand e) (ρ e t) - speed G e t)

/-- The points on the segment between corresponding coupons. -/
def blendCoupon (s : ℝ) (c : Fin G.numCoupons) (p : ℝ × ℝ) : Space :=
  G.coupon c p + s • (G'.coupon (M.eC c) p - G.coupon c p)

variable {M} {ρ : G.Strand → ℝ → ℝ}

lemma blendPoint_apply (s : ℝ) (e : G.Strand) (t : ℝ) (i : Fin 3) :
    M.blendPoint ρ s e t i =
      (1 - s) * G.curve e t i + s * G'.curve (M.strand e) (ρ e t) i := by
  simp [blendPoint]; ring

lemma blendSpeed_apply (s : ℝ) (e : G.Strand) (t : ℝ) (i : Fin 3) :
    M.blendSpeed ρ s e t i =
      (1 - s) * speed G e t i + s * deriv (ρ e) t * speed G' (M.strand e) (ρ e t) i := by
  simp [blendSpeed]; ring

lemma blendCoupon_apply (s : ℝ) (c : Fin G.numCoupons) (p : ℝ × ℝ) (i : Fin 3) :
    M.blendCoupon s c p i = (1 - s) * G.coupon c p i + s * G'.coupon (M.eC c) p i := by
  simp [blendCoupon]; ring

lemma IsReparam.strictMono (hρ : IsReparam ρ) (e : G.Strand) : StrictMono (ρ e) :=
  strictMono_of_deriv_pos (hρ.deriv_pos e)

lemma IsReparam.deriv_add_one (hρ : IsReparam ρ) (i : Fin G.numLoops) (t : ℝ) :
    deriv (ρ (.inl i)) (t + 1) = deriv (ρ (.inl i)) t := by
  rw [← deriv_comp_add_const (f := ρ (.inl i)) (a := 1), funext (hρ.add_one i),
    deriv_add_const]

lemma IsReparam.mapsTo (hρ : IsReparam ρ) (e : G.Strand) :
    MapsTo (ρ e) (G.domain e) (G'.domain (M.strand e)) := by
  rcases e with i | i
  · exact fun _ _ => trivial
  · intro t ht
    show ρ _ t ∈ Icc (0 : ℝ) 1
    exact ⟨hρ.map_zero i ▸ (hρ.strictMono _).monotone ht.1,
      hρ.map_one i ▸ (hρ.strictMono _).monotone ht.2⟩

lemma IsReparam.periodic_blendPoint (hρ : IsReparam ρ) (s : ℝ) (i : Fin G.numLoops) :
    Periodic (M.blendPoint ρ s (.inl i)) 1 := fun t => by
  simp only [blendPoint, hρ.add_one]
  rw [periodic_curve G i t,
    show G'.curve (M.strand (.inl i)) (ρ (.inl i) t + 1) = _ from periodic_curve G' (M.eL i) _]
  rfl

lemma IsReparam.periodic_blendSpeed (hρ : IsReparam ρ) (s : ℝ) (i : Fin G.numLoops) :
    Periodic (M.blendSpeed ρ s (.inl i)) 1 := fun t => by
  simp only [blendSpeed, hρ.add_one, hρ.deriv_add_one]
  rw [periodic_speed G i t,
    show speed G' (M.strand (.inl i)) (ρ (.inl i) t + 1) = _ from periodic_speed G' (M.eL i) _]
  rfl

lemma IsNear.of_mem_domain (hρ : IsReparam ρ) {η : ℝ} (hn : M.IsNear η ρ) (e : G.Strand) {t : ℝ}
    (ht : t ∈ G.domain e) : |ρ e t - M.param e t| < η := by
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  have h := hn e _ hk'
  rwa [show ρ e (t - k) - M.param e (t - k) = ρ e t - M.param e t from
    apply_sub_shift (g := fun e u => ρ e u - M.param e u)
      (fun i u => by simp [hρ.add_one, M.add_one]) hk t] at h

/-- An inner parameter has an inner new parameter. -/
lemma IsReparam.mem_Ioo (hρ : IsReparam ρ) (i : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : ρ (.inr i) t ∈ Ioo (0 : ℝ) 1 :=
  ⟨hρ.map_zero i ▸ hρ.strictMono _ ht.1, hρ.map_one i ▸ hρ.strictMono _ ht.2⟩

end Matching

variable (hA : Agrees (RibbonPicture.ofGraph G) (RibbonPicture.ofGraph G') g a b a' b' R C)
  (hG : G.numEnds = 0) (M : Matching G G' R C)

include hA hG in
/-- Around every parameter one coordinate of the plane grows or falls along both strands, uniformly
in the parameters near the matching ones. -/
lemma Agrees.exists_eventually_window (e : G.Strand) : ∃ w > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ,
    Matching.IsReparam ρ → M.IsNear η ρ → ∀ t ∈ Icc (0 : ℝ) 1, ∃ (i : Fin 3) (ε : ℝ),
      (i = 0 ∨ i = 1) ∧ ε ≠ 0 ∧
      StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo (t - w) (t + w)) ∧
      StrictMonoOn (fun u => ε * G'.curve (M.strand e) (ρ e u) i)
        (G.domain e ∩ Ioo (t - w) (t + w)) ∧
      ∀ u ∈ G.domain e ∩ Ioo (t - w) (t + w), 0 ≤ ε * speed G e u i ∧
        0 ≤ ε * speed G' (M.strand e) (ρ e u) i ∧
        (i = 0 → 0 < ε * speed G e u i ∧ 0 < ε * speed G' (M.strand e) (ρ e u) i) := by
  have hex : ∀ t₀ : ℝ, t₀ ∈ Icc (0 : ℝ) 1 → ∃ (i : Fin 3) (ε δ δ' : ℝ), (i = 0 ∨ i = 1) ∧
      0 < δ ∧ 0 < δ' ∧ δ' ≤ δ ∧ ε ≠ 0 ∧
      StrictMonoOn (fun u => ε * G.curve e u i) (G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ)) ∧
      StrictMonoOn (fun u => ε * G'.curve (M.strand e) u i)
        (G'.domain (M.strand e) ∩ Ioo (M.param e t₀ - δ) (M.param e t₀ + δ)) ∧
      (i = 0 → ∀ u ∈ G.domain e ∩ Ioo (t₀ - δ) (t₀ + δ), 0 < ε * speed G e u i) ∧
      (i = 0 → ∀ u ∈ G'.domain (M.strand e) ∩ Ioo (M.param e t₀ - δ) (M.param e t₀ + δ),
        0 < ε * speed G' (M.strand e) u i) ∧
      ∀ u ∈ G.domain e ∩ Ioo (t₀ - δ') (t₀ + δ'),
        |M.param e u - M.param e t₀| < δ / 2 := fun t₀ ht₀ => by
    have hd := unit_subset_domain G e ht₀
    obtain ⟨i, ε, δ, hi, hδ, h1, h2, h3, h4, hε⟩ := hA.exists_window hG M e hd
    obtain ⟨δ', hδ', h5⟩ := Metric.continuousOn_iff.1 (M.continuousOn e) t₀ hd (δ / 2)
      (half_pos hδ)
    refine ⟨i, ε, δ, min δ δ', hi, hδ, lt_min hδ hδ', min_le_left _ _, hε, h1, h2, h3, h4,
      fun u hu => ?_⟩
    have := h5 u hu.1 (by
      rw [Real.dist_eq]
      exact abs_lt.2 ⟨by linarith [hu.2.1, min_le_right δ δ'],
        by linarith [hu.2.2, min_le_right δ δ']⟩)
    rwa [Real.dist_eq] at this
  choose i ε δ δ' hi hδ hδ' hle hε h1 h2 h3 h4 h5 using hex
  obtain ⟨s, hs⟩ := isCompact_Icc.elim_finite_subcover
    (fun t₀ : Icc (0 : ℝ) 1 => Metric.ball (t₀ : ℝ) (δ' t₀ t₀.2))
    (fun _ => Metric.isOpen_ball)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hδ' t ht)⟩
  obtain ⟨w, hw, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (c := fun t₀ : {x // x ∈ s} => Metric.ball ((t₀ : Icc (0 : ℝ) 1) : ℝ) (δ' _ t₀.1.2))
    (fun _ => Metric.isOpen_ball) (fun t ht => by
      obtain ⟨t₀, ht₀, h⟩ := mem_iUnion₂.1 (hs ht)
      exact mem_iUnion.2 ⟨⟨t₀, ht₀⟩, h⟩)
  refine ⟨w, hw, ?_⟩
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t₀ ∈ s, η < δ (t₀ : Icc (0 : ℝ) 1) t₀.2 / 2 :=
    (eventually_all_finset s).2 fun t₀ _ =>
      nhdsWithin_le_nhds (gt_mem_nhds (half_pos (hδ t₀ t₀.2)))
  filter_upwards [hev] with η hη ρ hρ hn t ht
  obtain ⟨⟨⟨t₀, ht₀⟩, ht₀s⟩, hsub⟩ := hball t ht
  simp only [Real.ball_eq_Ioo] at hsub
  have hsub' : G.domain e ∩ Ioo (t - w) (t + w) ⊆
      G.domain e ∩ Ioo (t₀ - δ' t₀ ht₀) (t₀ + δ' t₀ ht₀) := inter_subset_inter_right _ hsub
  have hsub'' : G.domain e ∩ Ioo (t - w) (t + w) ⊆
      G.domain e ∩ Ioo (t₀ - δ t₀ ht₀) (t₀ + δ t₀ ht₀) := hsub'.trans (inter_subset_inter_right _
        (Ioo_subset_Ioo (by linarith [hle t₀ ht₀]) (by linarith [hle t₀ ht₀])))
  have hmaps : MapsTo (ρ e) (G.domain e ∩ Ioo (t - w) (t + w))
      (G'.domain (M.strand e) ∩
        Ioo (M.param e t₀ - δ t₀ ht₀) (M.param e t₀ + δ t₀ ht₀)) := fun u hu => by
    have ha := abs_lt.1 (hn.of_mem_domain hρ e hu.1)
    have hb := abs_lt.1 (h5 t₀ ht₀ u (hsub' hu))
    have hc : η < δ t₀ ht₀ / 2 := hη ⟨t₀, ht₀⟩ ht₀s
    exact ⟨hρ.mapsTo e hu.1, by linarith, by linarith⟩
  refine ⟨i t₀ ht₀, ε t₀ ht₀, hi t₀ ht₀, hε t₀ ht₀, (h1 t₀ ht₀).mono hsub'',
    fun x hx y hy hxy => h2 t₀ ht₀ (hmaps hx) (hmaps hy) (hρ.strictMono e hxy),
    fun u hu => ⟨mul_speed_nonneg G e _ (h1 t₀ ht₀) (hsub'' hu),
      mul_speed_nonneg G' _ _ (h2 t₀ ht₀) (hmaps hu),
      fun h => ⟨h3 t₀ ht₀ h u (hsub'' hu), h4 t₀ ht₀ h _ (hmaps hu)⟩⟩⟩

/-- Parameters near the matching ones give nearly the same points of the second graph. -/
lemma eventually_curve_near (e : G.Strand) {ν : ℝ} (hν : 0 < ν) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ,
    Matching.IsReparam ρ → M.IsNear η ρ → ∀ t ∈ Icc (0 : ℝ) 1,
      ‖G'.curve (M.strand e) (ρ e t) - G'.curve (M.strand e) (M.param e t)‖ < ν := by
  have hψ : ContinuousOn (M.param e) (Icc 0 1) :=
    (M.continuousOn e).mono (unit_subset_domain G e)
  obtain ⟨r, hr⟩ := (isCompact_Icc.image_of_continuousOn hψ).isBounded.subset_closedBall 0
  have hclosed : IsClosed (G'.domain (M.strand e)) := by
    rcases e with i | i
    exacts [isClosed_univ, isClosed_Icc]
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (((isCompact_closedBall (0 : ℝ) (r + 1)).inter_right hclosed).uniformContinuousOn_of_continuous
      ((contDiffOn_curve G' (M.strand e)).continuousOn.mono inter_subset_right)) ν hν
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with η hη ρ hρ hn t ht
  have h := hn e t ht
  have hψt := hr (mem_image_of_mem _ ht)
  have hd := unit_subset_domain G e ht
  rw [← dist_eq_norm]
  refine hu _ ⟨?_, hρ.mapsTo e hd⟩ _ ⟨?_, M.mapsTo e hd⟩ ?_
  · simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hψt ⊢
    calc |ρ e t| = |(ρ e t - M.param e t) + M.param e t| := by rw [sub_add_cancel]
      _ ≤ |ρ e t - M.param e t| + |M.param e t| := abs_add_le _ _
      _ ≤ r + 1 := by linarith [hη.2.trans_le (min_le_right δ 1)]
  · simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hψt ⊢
    linarith
  · rw [Real.dist_eq]
    exact h.trans (hη.2.trans_le (min_le_left _ _))

/-- The segment of two points of a height on one side of two others stays on that side. -/
lemma blend_side {s x x' z z' σ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < σ * (x - z))
    (h' : 0 < σ * (x' - z')) : 0 < σ * (((1 - s) * x + s * x') - ((1 - s) * z + s * z')) := by
  rcases hs.1.eq_or_lt with rfl | hs0
  · simpa using h
  · nlinarith [mul_pos hs0 h', mul_nonneg (sub_nonneg.2 hs.2) h.le]

/-- Segments between two pairs of numbers in one order do not meet. -/
lemma blend_ne {s x x' z z' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 < (x - z) * (x' - z')) :
    (1 - s) * x + s * x' ≠ (1 - s) * z + s * z' := fun e => by
  have := blend_side (σ := x - z) hs (mul_self_pos.2 (left_ne_zero_of_mul h.ne')) h
  rw [e, sub_self, mul_zero] at this
  exact lt_irrefl _ this

include hA in
/-- The segments between corresponding points at different parameters stay apart. -/
lemma Agrees.segment_ne {e e' : G.Strand} {t u : ℝ} (ht : t ∈ G.domain e) (hu : u ∈ G.domain e')
    (hne : ¬SameParam G (e, t) (e', u)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    M.blendPoint M.param s e t ≠ M.blendPoint M.param s e' u := by
  intro h
  have hp := M.pairs e t ht
  have hq := M.pairs e' u hu
  obtain ⟨-, -, y1, e1⟩ := hA.mem _ hp
  obtain ⟨-, -, y2, e2⟩ := hA.mem _ hq
  have hc : ∀ i, (1 - s) * G.curve e t i + s * G'.curve (M.strand e) (M.param e t) i =
      (1 - s) * G.curve e' u i + s * G'.curve (M.strand e') (M.param e' u) i := fun i => by
    rw [← Matching.blendPoint_apply, ← Matching.blendPoint_apply, h]
  have hy : G.curve e t 1 = G.curve e' u 1 := by
    by_contra hne
    have key := hc 1
    dsimp only at e1 e2
    rw [e1, e2] at key
    refine blend_ne hs ?_ key
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (hA.strictMonoOn y1 y2 h))
    · exact mul_pos (sub_pos.2 h) (sub_pos.2 (hA.strictMonoOn y2 y1 h))
  have hne' : G.curve e t ≠ G.curve e' u := fun h =>
    hne (sameParam_of_curve_eq G (a := (e, t)) (b := (e', u)) ht hu h)
  have key : ∀ i, 0 < (G.curve e' u i - G.curve e t i) *
      (G'.curve (M.strand e') (M.param e' u) i - G'.curve (M.strand e) (M.param e t) i) →
      False := fun i hpos => blend_ne hs hpos (hc i).symm
  rcases hA.order _ hp _ hq (fun h => hne' (congrArg Prod.fst h)) hy with h | ⟨-, -, h⟩
  exacts [key 0 h, key 2 h]

/-- The segments between corresponding strands are continuous. -/
lemma continuousOn_segment (e : G.Strand) :
    ContinuousOn (fun p : ℝ × ℝ => M.blendPoint M.param p.1 e p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  have hd : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, p.2 ∈ G.domain e :=
    fun p hp => unit_subset_domain G e hp.2
  have h1 : ContinuousOn (fun p : ℝ × ℝ => G.curve e p.2) (univ ×ˢ Icc (0 : ℝ) 1) :=
    (contDiffOn_curve G e).continuousOn.comp continuousOn_snd hd
  exact h1.add (continuousOn_fst.smul (((contDiffOn_curve G' _).continuousOn.comp
    ((M.continuousOn e).comp continuousOn_snd hd) fun p hp => M.mapsTo e (hd p hp)).sub h1))

include hA in
/-- Segments to near parameters from compactly many different points stay apart. -/
lemma Agrees.eventually_apart (e e' : G.Strand) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hsub : K ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hne : ∀ r ∈ K, ¬SameParam G (e, r.1) (e', r.2)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ, Matching.IsReparam ρ → M.IsNear η ρ → ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ r ∈ K, M.blendPoint ρ s e r.1 ≠ M.blendPoint ρ s e' r.2 := by
  set S : Set (ℝ × (ℝ × ℝ)) := Icc (0 : ℝ) 1 ×ˢ K
  set f : ℝ × (ℝ × ℝ) → Space := fun p =>
    M.blendPoint M.param p.1 e p.2.1 - M.blendPoint M.param p.1 e' p.2.2 with hfdef
  have m1 : MapsTo (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.1)) S (univ ×ˢ Icc (0 : ℝ) 1) :=
    fun p hp => mk_mem_prod (mem_univ _) (hsub hp.2).1
  have m2 : MapsTo (fun p : ℝ × (ℝ × ℝ) => (p.1, p.2.2)) S (univ ×ˢ Icc (0 : ℝ) 1) :=
    fun p hp => mk_mem_prod (mem_univ _) (hsub hp.2).2
  have hc : ContinuousOn f S := by
    have c1 := (continuousOn_segment M e).comp (Continuous.continuousOn (by fun_prop)) m1
    have c2 := (continuousOn_segment M e').comp (Continuous.continuousOn (by fun_prop)) m2
    exact c1.sub c2
  have hp : ∀ p ∈ S, 0 < ‖f p‖ := fun p hp => norm_pos_iff.2 (sub_ne_zero.2 (hA.segment_ne M
    (unit_subset_domain G e (hsub hp.2).1) (unit_subset_domain G e' (hsub hp.2).2)
    (hne p.2 hp.2) hp.1))
  have hS : IsCompact S := isCompact_Icc.prod hK
  obtain ⟨μ, hμ, hμle⟩ := hS.exists_forall_le' hc.norm (a := 0) hp
  filter_upwards [eventually_curve_near M e (half_pos hμ),
    eventually_curve_near M e' (half_pos hμ)] with η h1 h2 ρ hρ hn s hs r hr he
  have := hμle (s, r) ⟨hs, hr⟩
  simp only [hfdef] at this
  have e1 : M.blendPoint M.param s e r.1 - M.blendPoint M.param s e' r.2 =
      s • ((G'.curve (M.strand e') (ρ e' r.2) - G'.curve (M.strand e') (M.param e' r.2)) -
        (G'.curve (M.strand e) (ρ e r.1) - G'.curve (M.strand e) (M.param e r.1))) := by
    simp only [Matching.blendPoint] at he ⊢
    linear_combination (norm := module) he
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1] at this
  have ha := h1 ρ hρ hn r.1 (hsub hr).1
  have hb := h2 ρ hρ hn r.2 (hsub hr).2
  nlinarith [norm_sub_le (G'.curve (M.strand e') (ρ e' r.2) -
      G'.curve (M.strand e') (M.param e' r.2))
    (G'.curve (M.strand e) (ρ e r.1) - G'.curve (M.strand e) (M.param e r.1)), hs.2, hs.1,
    norm_nonneg ((G'.curve (M.strand e') (ρ e' r.2) -
      G'.curve (M.strand e') (M.param e' r.2)) -
      (G'.curve (M.strand e) (ρ e r.1) - G'.curve (M.strand e) (M.param e r.1)))]

include hA hG in
/-- Segments to near parameters are embedded. -/
lemma Agrees.eventually_injective : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ, Matching.IsReparam ρ →
    M.IsNear η ρ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b : G.Strand × ℝ, a.2 ∈ G.domain a.1 →
      b.2 ∈ G.domain b.1 → M.blendPoint ρ s a.1 a.2 = M.blendPoint ρ s b.1 b.2 →
        SameParam G a b := by
  choose w hw hwin using hA.exists_eventually_window hG M
  let K : G.Strand → G.Strand → Set (ℝ × ℝ) := fun e e' => Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∩
    {q | e = e' → ∀ k ∈ shiftSet G e, w e ≤ |q.2 - q.1 - (k : ℝ)|}
  have key : ∀ q : G.Strand × G.Strand, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ, Matching.IsReparam ρ →
      M.IsNear η ρ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ r ∈ K q.1 q.2,
        M.blendPoint ρ s q.1 r.1 ≠ M.blendPoint ρ s q.2 r.2 := by
    rintro ⟨e, e'⟩
    refine hA.eventually_apart M e e' ?_ inter_subset_left fun r hr hsame => ?_
    · refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
      by_cases he : e = e'
      · simp only [he, forall_true_left, ofPred_forall]
        exact isClosed_iInter fun k => isClosed_iInter fun _ =>
          isClosed_le continuous_const (by fun_prop)
      · simp [he]
    · obtain ⟨rfl, k, hk, hk'⟩ := hsame.exists_shift
      have := hr.2 rfl k hk
      rw [hk', add_sub_cancel_left, sub_self, abs_zero] at this
      linarith [hw e]
  filter_upwards [eventually_all.2 key, eventually_all.2 hwin] with η hfar hnear ρ hρ hn s hs
  rintro ⟨e, x⟩ ⟨e', y⟩ hx hy he
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e hx
  obtain ⟨l, hl, hl'⟩ := exists_shift_mem_unit G e' hy
  have hper := hρ.periodic_blendPoint (M := M) s
  have he' : M.blendPoint ρ s e (x - k) = M.blendPoint ρ s e' (y - l) := by
    rw [apply_sub_shift hper hk, apply_sub_shift hper hl]
    exact he
  by_cases hK : (x - (k : ℝ), y - (l : ℝ)) ∈ K e e'
  · exact absurd he' (hfar (e, e') ρ hρ hn s hs _ hK)
  simp only [K, mem_inter_iff, mem_prod, hk', hl', and_self, true_and, mem_ofPred_eq,
    Classical.not_imp, not_forall, not_le] at hK
  obtain ⟨rfl, m, hm, hlt⟩ := hK
  obtain ⟨i, ε, -, -, h1, h2, -⟩ := hnear e ρ hρ hn (x - k) hk'
  have hzd : y - l - m ∈ G.domain e := by
    rcases e with j | j
    · trivial
    · obtain rfl : m = 0 := hm
      simpa using unit_subset_domain G (.inr j) hl'
  have hz : y - l - m ∈ G.domain e ∩ Ioo (x - k - w e) (x - k + w e) := by
    obtain ⟨p, q⟩ := abs_lt.1 hlt
    exact ⟨hzd, by linarith, by linarith⟩
  have hx' : x - (k : ℝ) ∈ G.domain e ∩ Ioo (x - k - w e) (x - k + w e) :=
    ⟨unit_subset_domain G e hk', by linarith [hw e], by linarith [hw e]⟩
  have he'' : M.blendPoint ρ s e (x - k) = M.blendPoint ρ s e (y - l - m) :=
    he'.trans (apply_sub_shift hper hm (y - l)).symm
  have hstrict : StrictMonoOn (fun u => ε * M.blendPoint ρ s e u i)
      (G.domain e ∩ Ioo (x - k - w e) (x - k + w e)) := fun u hu v hv huv => by
    have a1 := h1 hu hv huv
    have a2 := h2 hu hv huv
    simp only [Matching.blendPoint_apply] at a1 a2 ⊢
    rcases hs.1.eq_or_lt with rfl | hs0 <;> nlinarith [hs.2]
  have heq : x - (k : ℝ) = y - l - m := hstrict.injOn hx' hz (by simp only [he''])
  have hshift : l + m - k ∈ shiftSet G e := by
    rcases e with j | j
    · trivial
    · obtain rfl : k = 0 := hk
      obtain rfl : l = 0 := hl
      obtain rfl : m = 0 := hm
      rfl
  exact sameParam_of_shift hshift (by push_cast; linarith)

include hA hG in
/-- Segments to near parameters have an immersed projection if no two horizontal points are
identified. -/
lemma Agrees.eventually_immersed : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ ρ, Matching.IsReparam ρ →
    M.IsNear η ρ → (∀ e, ∀ t ∈ Icc (0 : ℝ) 1, speed G e t 1 = 0 →
      speed G' (M.strand e) (ρ e t) 1 ≠ 0) →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ e, ∀ t ∈ G.domain e,
      M.blendSpeed ρ s e t 0 ≠ 0 ∨ M.blendSpeed ρ s e t 1 ≠ 0 := by
  choose w hw hwin using hA.exists_eventually_window hG M
  filter_upwards [eventually_all.2 hwin] with η hη ρ hρ hn havoid s hs e t ht
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e ht
  rw [← apply_sub_shift (hρ.periodic_blendSpeed (M := M) s) hk]
  generalize ht' : t - (k : ℝ) = u at hk'
  have hu : u ∈ G.domain e := unit_subset_domain G e hk'
  have hd := hρ.deriv_pos e u
  simp only [Matching.blendSpeed_apply]
  rcases hs.1.eq_or_lt with rfl | hs0
  · by_cases h1 : speed G e u 1 = 0
    · exact .inl (by simpa using hA.speed_zero_ne_zero e hu h1)
    · exact .inr (by simpa using h1)
  rcases hs.2.eq_or_lt with rfl | hs1
  · by_cases h1 : speed G' (M.strand e) (ρ e u) 1 = 0
    · exact .inl (by simpa [hd.ne'] using
        hA.speed_zero_ne_zero' (M.strand e) (hρ.mapsTo e hu) h1)
    · exact .inr (by simpa [hd.ne'] using h1)
  obtain ⟨i, ε, hi, hε, -, -, h⟩ := hη e ρ hρ hn u hk'
  obtain ⟨p, p', p0⟩ := h u ⟨hu, by linarith [hw e], by linarith [hw e]⟩
  have hsum : 0 < ε * ((1 - s) * speed G e u i +
      s * deriv (ρ e) u * speed G' (M.strand e) (ρ e u) i) := by
    have hpos : 0 < ε * speed G e u i ∨ 0 < ε * speed G' (M.strand e) (ρ e u) i := by
      rcases hi with rfl | rfl
      · exact .inl (p0 rfl).1
      · rcases p.eq_or_lt with h0 | h0
        · refine .inr (p'.lt_of_ne' (mul_ne_zero hε (havoid e u hk' ?_)))
          exact (mul_eq_zero.1 h0.symm).resolve_left hε
        · exact .inl h0
    have hs' : 0 < s * deriv (ρ e) u := mul_pos hs0 hd
    rcases hpos with h0 | h0
    · nlinarith [mul_pos (sub_pos.2 hs1) h0, mul_nonneg hs'.le p']
    · nlinarith [mul_nonneg (sub_pos.2 hs1).le p, mul_pos hs' h0]
  have hne := right_ne_zero_of_mul hsum.ne'
  rcases hi with rfl | rfl
  exacts [.inl hne, .inr hne]

include hA in
/-- An end of an arc on a coupon is at the corresponding end on the corresponding coupon. -/
lemma Agrees.end_eq {i : Fin G.numEdges} {b : Fin 2} {c : Fin G.numCoupons}
    {j : (G.label c).Port} (hb : G.endpoint (i, b) = Sum.inl ⟨c, j⟩) :
    G'.curve (.inr (M.eE i)) ((b : ℕ) : ℝ) = G'.coupon (M.eC c) ((G.label c).portPoint j) := by
  obtain ⟨d, hd, hl, h1, h2⟩ := M.coupon c
  have hp := (G.label c).portPoint_mem j
  have hR := M.pairs (.inr i) _ (arcEnd_mem_Icc b)
  have hψb : M.param (.inr i) ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
    fin_cases b <;> simp [M.param_zero, M.param_one]
  rw [Sum.map_inr, hψb, show G.curve (.inr i) ((b : ℕ) : ℝ) = _ from (G.attached i b c j hb).2.2.1,
    h1 hp] at hR
  obtain ⟨j', hj'⟩ : (G.label c).portPoint j ∈ range d.label.portPoint :=
    hl.symm ▸ mem_range_self j
  rw [h2 hp]
  refine hA.right_unique hR ?_
  rw [← hj']
  exact (hA.fits d hd).port j'

include hA in
/-- Segments to near parameters meet the segments of the coupons at their ends only. -/
lemma Agrees.eventually_avoids (e : G.Strand) (c : Fin G.numCoupons) : ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ ρ, Matching.IsReparam ρ → M.IsNear η ρ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ interior (G.domain e),
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, M.blendPoint ρ s e t ≠ M.blendCoupon s c p := by
  obtain ⟨d, hd, hl, h1, h2⟩ := M.coupon c
  have F := hA.fits d hd
  -- neighbourhoods of the ends that are attached to the coupon
  obtain ⟨δ, hδ, hout⟩ : ∃ δ > 0, ∀ (i : Fin G.numEdges) (bb : Fin 2) (p : ℝ × ℝ),
      p ∈ Icc (0 : ℝ × ℝ) 1 → e = .inr i → G.curve (.inr i) ((bb : ℕ) : ℝ) = G.coupon c p →
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ ((bb : ℕ) : ℝ) → |t - ((bb : ℕ) : ℝ)| < δ →
        0 < (2 * p.2 - 1) * (G.curve (.inr i) t 1 - (d.corner 1 + d.height * p.2))) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, t ≠ ((bb : ℕ) : ℝ) → |t - ((bb : ℕ) : ℝ)| < δ →
        0 < (2 * p.2 - 1) * (G'.curve (.inr (M.eE i)) t 1 - (d.corner' 1 + d.height' * p.2))) ∧
      (p.2 = 0 ∨ p.2 = 1) := by
    rcases e with i | i
    · exact ⟨1, one_pos, fun _ _ _ _ h => by simp at h⟩
    have hb : ∀ bb : Fin 2, ∃ δ > 0, ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ × ℝ) 1 →
        G.curve (.inr i) ((bb : ℕ) : ℝ) = G.coupon c p →
        (∀ t ∈ Icc (0 : ℝ) 1, t ≠ ((bb : ℕ) : ℝ) → |t - ((bb : ℕ) : ℝ)| < δ →
          0 < (2 * p.2 - 1) * (G.curve (.inr i) t 1 - (d.corner 1 + d.height * p.2))) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, t ≠ ((bb : ℕ) : ℝ) → |t - ((bb : ℕ) : ℝ)| < δ →
          0 < (2 * p.2 - 1) *
            (G'.curve (.inr (M.eE i)) t 1 - (d.corner' 1 + d.height' * p.2))) ∧
        (p.2 = 0 ∨ p.2 = 1) := fun bb => by
      by_cases h : ∃ p ∈ Icc (0 : ℝ × ℝ) 1, G.curve (.inr i) ((bb : ℕ) : ℝ) = G.coupon c p
      swap
      · exact ⟨1, one_pos, fun p hp e => absurd ⟨p, hp, e⟩ h⟩
      obtain ⟨p, hp, hpe⟩ := h
      obtain ⟨i', b', port, hi, hbb, hend, rfl⟩ :=
        G.exists_port_of_curve_eq_coupon (e := .inr i) (arcEnd_mem_Icc bb) hp hpe
      obtain rfl := Sum.inr_injective hi
      obtain rfl : bb = b' := Fin.ext (Nat.cast_injective hbb)
      obtain ⟨δ₁, hδ₁, o1⟩ := eventually_outside F.width_pos F.height_pos h1 hp hpe
      obtain ⟨δ₂, hδ₂, o2⟩ :=
        eventually_outside F.width'_pos F.height'_pos h2 hp (hA.end_eq M hend)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq hqe => ?_⟩
      obtain rfl : q = (G.label c).portPoint port := congrArg Prod.snd
        (G.injOn_coupon (x₁ := (c, q)) (x₂ := (c, _)) hq hp (hqe.symm.trans hpe))
      exact ⟨fun t ht hne hlt => o1 t ht hne (hlt.trans_le (min_le_left _ _)),
        fun t ht hne hlt => o2 t ht hne (hlt.trans_le (min_le_right _ _)),
        (end_speed F.width_pos F.height_pos h1 hp hpe).1⟩
    choose δ hδ h using hb
    refine ⟨min (δ 0) (δ 1), lt_min (hδ 0) (hδ 1), fun i' bb p hp hi he => ?_⟩
    obtain rfl := Sum.inr_injective hi
    obtain ⟨o1, o2, o3⟩ := h bb p hp he
    have hle : min (δ 0) (δ 1) ≤ δ bb := by fin_cases bb <;> simp
    exact ⟨fun t ht hne hlt => o1 t ht hne (hlt.trans_le hle),
      fun t ht hne hlt => o2 t ht hne (hlt.trans_le hle), o3⟩
  obtain ⟨r, hr, hrδ, hψr⟩ : ∃ r > 0, r ≤ δ ∧ ∀ i, e = .inr i → ∀ bb : Fin 2,
      ∀ t ∈ Icc (0 : ℝ) 1, |t - ((bb : ℕ) : ℝ)| < r →
        |M.param (.inr i) t - ((bb : ℕ) : ℝ)| < δ / 2 := by
    rcases e with i | i
    · exact ⟨δ, hδ, le_rfl, fun i h => by simp at h⟩
    have hc : ∀ bb : Fin 2, ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - ((bb : ℕ) : ℝ)| < r →
        |M.param (.inr i) t - ((bb : ℕ) : ℝ)| < δ / 2 := fun bb => by
      obtain ⟨r, hr, h⟩ := Metric.continuousOn_iff.1 (M.continuousOn (.inr i)) _
        (arcEnd_mem_Icc bb) (δ / 2) (half_pos hδ)
      refine ⟨r, hr, fun t ht hlt => ?_⟩
      have := h t ht (by rwa [Real.dist_eq])
      rwa [Real.dist_eq, show M.param (.inr i) ((bb : ℕ) : ℝ) = ((bb : ℕ) : ℝ) by
        fin_cases bb <;> simp [M.param_zero, M.param_one]] at this
    choose r hr h using hc
    refine ⟨min δ (min (r 0) (r 1)), lt_min hδ (lt_min (hr 0) (hr 1)), min_le_left _ _, ?_⟩
    intro i' hi bb t ht hlt
    obtain rfl := Sum.inr_injective hi
    refine h bb t ht (hlt.trans_le ((min_le_right _ _).trans ?_))
    fin_cases bb <;> simp
  -- elsewhere the exact segments avoid the coupon
  let Z : Set ℝ := {t | ∀ i (bb : Fin 2), e = .inr i →
    (∃ p ∈ Icc (0 : ℝ × ℝ) 1, G.curve (.inr i) ((bb : ℕ) : ℝ) = G.coupon c p) →
      r ≤ |t - ((bb : ℕ) : ℝ)|}
  have hZ : IsClosed Z := by
    simp only [Z, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun bb => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ∩ Z) ×ˢ Icc (0 : ℝ × ℝ) 1)) :=
    isCompact_Icc.prod ((isCompact_Icc.inter_right hZ).prod isCompact_Icc)
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × (ℝ × ℝ)) =>
      M.blendPoint M.param q.1 e q.2.1 - M.blendCoupon q.1 c q.2.2)
      (Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ∩ Z) ×ˢ Icc (0 : ℝ × ℝ) 1)) := by
    have hm : MapsTo (fun q : ℝ × (ℝ × (ℝ × ℝ)) => q.2.1)
        (Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ∩ Z) ×ˢ Icc (0 : ℝ × ℝ) 1)) (G.domain e) :=
      fun q hq => unit_subset_domain G e hq.2.1.1
    have h1' := (contDiffOn_curve G e).continuousOn.comp
      (Continuous.continuousOn (by fun_prop)) hm
    have h2' := (contDiffOn_curve G' (M.strand e)).continuousOn.comp
      ((M.continuousOn e).comp (Continuous.continuousOn (by fun_prop)) hm)
      fun q hq => M.mapsTo e (hm hq)
    have c1 : Continuous fun q : ℝ × (ℝ × (ℝ × ℝ)) => G.coupon c q.2.2 :=
      (contMDiff_iff_contDiff.1 (G.smooth_coupon c)).continuous.comp (by fun_prop)
    have c2 : Continuous fun q : ℝ × (ℝ × (ℝ × ℝ)) => G'.coupon (M.eC c) q.2.2 :=
      (contMDiff_iff_contDiff.1 (G'.smooth_coupon (M.eC c))).continuous.comp (by fun_prop)
    exact (h1'.add (continuousOn_fst.smul (h2'.sub h1'))).sub
      (c1.continuousOn.add (continuousOn_fst.smul (c2.continuousOn.sub c1.continuousOn)))
  have hpos : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ ((Icc (0 : ℝ) 1 ∩ Z) ×ˢ Icc (0 : ℝ × ℝ) 1),
      M.blendPoint M.param q.1 e q.2.1 - M.blendCoupon q.1 c q.2.2 ≠ 0 := by
    rintro ⟨s, t, p⟩ ⟨hs, ⟨ht, htZ⟩, hp⟩ h
    rw [sub_eq_zero] at h
    have hd' := unit_subset_domain G e ht
    have hR := M.pairs e t hd'
    obtain ⟨-, -, hy, he⟩ := hA.mem _ hR
    dsimp only at hy he
    have hc : ∀ i, (1 - s) * G.curve e t i + s * G'.curve (M.strand e) (M.param e t) i =
        (1 - s) * d.point p i + s * d.point' p i := fun i => by
      rw [← h1 hp, ← h2 hp, ← Matching.blendPoint_apply, ← Matching.blendCoupon_apply]
      exact congrArg (fun z : Space => z i) h
    have hp2 : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
    have hq : d.corner 1 + d.height * p.2 ∈ Icc a b := by
      constructor <;> nlinarith [F.lt_left, F.lt_right, F.height_pos, hp2.1, hp2.2]
    have hband : G.curve e t 1 ∈ d.band := by
      have k := hc 1
      simp [flatCoupon] at k
      rw [he, ← F.map_height p.2 hp2] at k
      have : G.curve e t 1 = d.corner 1 + d.height * p.2 := by
        rcases lt_trichotomy (G.curve e t 1) (d.corner 1 + d.height * p.2) with h | h | h
        · have := hA.strictMonoOn hy hq h
          rcases hs.1.eq_or_lt with rfl | hs0 <;> nlinarith [hs.2]
        · exact h
        · have := hA.strictMonoOn hq hy h
          rcases hs.1.eq_or_lt with rfl | hs0 <;> nlinarith [hs.2]
      rw [this]
      constructor <;> nlinarith [hp2.1, hp2.2, F.height_pos]
    have k0 := hc 0
    simp [flatCoupon] at k0
    have hp10 : 0 ≤ p.1 := hp.1.1
    have hp11 : p.1 ≤ 1 := hp.2.1
    rcases F.side _ hR hband with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨j, hj, -⟩
    · have := blend_side (σ := -1) hs (x := G.curve e t 0) (z := d.corner 0 + d.width * p.1)
        (x' := G'.curve (M.strand e) (M.param e t) 0) (z' := d.corner' 0 + d.width' * p.1)
        (by nlinarith [mul_nonneg F.width_pos.le hp10])
        (by nlinarith [mul_nonneg F.width'_pos.le hp10])
      linarith
    · have := blend_side (σ := 1) hs (x := G.curve e t 0) (z := d.corner 0 + d.width * p.1)
        (x' := G'.curve (M.strand e) (M.param e t) 0) (z' := d.corner' 0 + d.width' * p.1)
        (by nlinarith [mul_le_mul_of_nonneg_left hp11 F.width_pos.le])
        (by nlinarith [mul_le_mul_of_nonneg_left hp11 F.width'_pos.le])
      linarith
    · have hjm := d.label.portPoint_mem j
      change G.curve e t = _ at hj
      rw [← h1 hjm] at hj
      obtain ⟨i, bb, port, rfl, rfl, hend, -⟩ := G.exists_port_of_curve_eq_coupon hd' hjm hj
      have := htZ i bb rfl ⟨_, hjm, hj⟩
      simp at this
      linarith
  obtain ⟨μ, hμ, hμle⟩ := hK.exists_forall_le' hcont.norm (a := 0)
    fun q hq => norm_pos_iff.2 (hpos q hq)
  filter_upwards [eventually_curve_near M e hμ, Ioo_mem_nhdsGT (half_pos hδ)]
    with η hη hηδ ρ hρ hn s hs t ht p hp he
  obtain ⟨k, hk, hk'⟩ := exists_shift_mem_unit G e (interior_subset ht)
  have he' : M.blendPoint ρ s e (t - k) = M.blendCoupon s c p := by
    rw [apply_sub_shift (hρ.periodic_blendPoint s) hk, he]
  by_cases hZt : t - (k : ℝ) ∈ Z
  · have := hμle (s, t - k, p) ⟨hs, ⟨hk', hZt⟩, hp⟩
    have e1 : M.blendPoint M.param s e (t - k) - M.blendCoupon s c p =
        s • (G'.curve (M.strand e) (M.param e (t - k)) -
          G'.curve (M.strand e) (ρ e (t - k))) := by
      rw [← he']
      simp only [Matching.blendPoint]
      module
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, norm_sub_rev] at this
    nlinarith [hη ρ hρ hn _ hk', hs.2, hs.1,
      norm_nonneg (G'.curve (M.strand e) (ρ e (t - k)) -
        G'.curve (M.strand e) (M.param e (t - k)))]
  simp only [Z, mem_ofPred_eq, not_forall, not_le, exists_prop] at hZt
  obtain ⟨i, bb, rfl, ⟨q, hq, hqe⟩, hlt⟩ := hZt
  obtain rfl : k = 0 := hk
  simp only [Int.cast_zero, sub_zero] at hlt hk' he'
  rw [show G.domain (.inr i) = Icc (0 : ℝ) 1 from rfl, interior_Icc] at ht
  have hne : t ≠ ((bb : ℕ) : ℝ) := by
    fin_cases bb
    · simpa using ht.1.ne'
    · simpa using ht.2.ne
  obtain ⟨o1, o2, hside⟩ := hout i bb q hq rfl hqe
  have hρt := hρ.mem_Ioo i ht
  have hne' : ρ (.inr i) t ≠ ((bb : ℕ) : ℝ) := by
    fin_cases bb
    · simpa using hρt.1.ne'
    · simpa using hρt.2.ne
  have hlt' : |ρ (.inr i) t - ((bb : ℕ) : ℝ)| < δ := by
    have h1 := hn (.inr i) t hk'
    have h2 := hψr i rfl bb t hk' hlt
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith [hηδ.2]
  have hs' := blend_side (σ := 2 * q.2 - 1) hs (o1 t hk' hne (hlt.trans_le hrδ))
    (o2 _ (Ioo_subset_Icc_self hρt) hne' hlt')
  have k1 : M.blendPoint ρ s (.inr i) t 1 = M.blendCoupon s c p 1 := by rw [he']
  rw [Matching.blendPoint_apply, Matching.blendCoupon_apply, h1 hp, h2 hp] at k1
  simp [flatCoupon] at k1
  have hH : 0 ≤ (1 - s) * d.height + s * d.height' := by
    nlinarith [hs.1, hs.2, F.height_pos, F.height'_pos]
  rcases hside with h | h <;> simp only [h] at hs' <;> nlinarith [hp.1.2, hp.2.2,
    mul_nonneg hH (show (0 : ℝ) ≤ p.2 from hp.1.2),
    mul_nonneg hH (show (0 : ℝ) ≤ 1 - p.2 from sub_nonneg.2 hp.2.2)]

include hA hG in
/-- **There are parameters near the matching ones along which the segments between two graphs with
agreeing pictures are embedded, have immersed projections and meet coupons at their ends only.** -/
theorem Agrees.exists_reparam : ∃ ρ, Matching.IsReparam ρ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ a b : G.Strand × ℝ, a.2 ∈ G.domain a.1 → b.2 ∈ G.domain b.1 →
      M.blendPoint ρ s a.1 a.2 = M.blendPoint ρ s b.1 b.2 → SameParam G a b) ∧
    (∀ e, ∀ t ∈ G.domain e, M.blendSpeed ρ s e t 0 ≠ 0 ∨ M.blendSpeed ρ s e t 1 ≠ 0) ∧
    ∀ e, ∀ t ∈ interior (G.domain e), ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
      M.blendPoint ρ s e t ≠ M.blendCoupon s c p := by
  have hav : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ (e : G.Strand) (c : Fin G.numCoupons),
      ∀ ρ, Matching.IsReparam ρ → M.IsNear η ρ → ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t ∈ interior (G.domain e), ∀ p ∈ Icc (0 : ℝ × ℝ) 1,
          M.blendPoint ρ s e t ≠ M.blendCoupon s c p :=
    eventually_all.2 fun e => eventually_all.2 fun c => hA.eventually_avoids M e c
  obtain ⟨η, ⟨⟨hinj, himm⟩, havd⟩, hη⟩ := ((((hA.eventually_injective hG M).and
    (hA.eventually_immersed hG M)).and hav).and self_mem_nhdsWithin).exists
  have hη' : (0 : ℝ) < η := hη
  have hmem : ∀ {H : Tangle κ Coupon} (e : H.Strand), Icc (0 : ℝ) 1 ⊆ H.domain e :=
    fun e => unit_subset_domain _ e
  -- the horizontal parameters of the second graph
  have hbad : ∀ e' : G'.Strand, {u ∈ G'.domain e' | speed G' e' u 1 = 0}.Countable := fun e' => by
    refine ((countable_iUnion fun k : ℤ =>
      ((hA.finite_critical' e').countable.image fun u => u + (k : ℝ))).union
        (countable_singleton 1)).mono ?_
    rintro u ⟨hu, h0⟩
    rcases e' with i | i
    · refine .inl (mem_iUnion.2 ⟨⌊u⌋, Int.fract u, ⟨⟨trivial, Int.fract_nonneg u,
        Int.fract_lt_one u⟩, ?_⟩, Int.fract_add_floor u⟩)
      have hp := (periodic_speed G' i).sub_int_mul_eq (x := u) ⌊u⌋
      rw [mul_one] at hp
      rw [Int.fract, hp]
      exact h0
    · rcases (show u ≤ 1 from hu.2).eq_or_lt with rfl | h
      · exact .inr rfl
      · exact .inl (mem_iUnion.2 ⟨0, u, ⟨⟨hu, hu.1, h⟩, h0⟩, by simp⟩)
  have hend : ∀ (i : Fin G.numEdges) (bb : Fin 2),
      speed G (.inr i) ((bb : ℕ) : ℝ) 1 ≠ 0 := fun i bb => by
    obtain ⟨⟨c, j⟩, hb⟩ := G.exists_endpoint_eq_inl hG (i, bb)
    obtain ⟨d, hd, -, h1, -⟩ := M.coupon c
    obtain ⟨-, -, -, hv, -⟩ := end_speed (hA.fits d hd).width_pos (hA.fits d hd).height_pos h1
      ((G.label c).portPoint_mem j) (G.attached i bb c j hb).2.2.1
    exact right_ne_zero_of_mul hv.ne'
  have hL : ∀ i : Fin G.numLoops, ∃ φ : CircleReparam,
      (∀ t ∈ Icc (0 : ℝ) 1, |φ.toFun t - M.param (.inl i) t| < η) ∧
      ∀ t ∈ {t ∈ Icc (0 : ℝ) 1 | speed G (.inl i) t 1 = 0},
        φ.toFun t ∉ {u ∈ G'.domain (M.strand (.inl i)) | speed G' (M.strand (.inl i)) u 1 = 0} :=
    fun i => exists_circleReparam_near ((M.continuousOn _).mono (subset_univ _))
      ((M.strictMonoOn _).mono (subset_univ _)) (by simpa using M.add_one i 0) hη'
      ((((hA.finite_critical (.inl i)).insert 1).countable).mono fun t ⟨ht, h0⟩ => by
        rcases ht.2.eq_or_lt with rfl | h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨⟨trivial, ht.1, h⟩, h0⟩) (hbad _)
  have hE : ∀ i : Fin G.numEdges, ∃ φ : IntervalReparam,
      (∀ t ∈ Icc (0 : ℝ) 1, |φ.toFun t - M.param (.inr i) t| < η) ∧
      ∀ t ∈ {t ∈ Icc (0 : ℝ) 1 | speed G (.inr i) t 1 = 0},
        φ.toFun t ∉ {u ∈ G'.domain (M.strand (.inr i)) | speed G' (M.strand (.inr i)) u 1 = 0} :=
    fun i => exists_intervalReparam_near (M.continuousOn (.inr i)) (M.strictMonoOn (.inr i))
      (M.param_zero i) (M.param_one i) hη'
      ((((hA.finite_critical (.inr i)).insert 1).countable).mono fun t ⟨ht, h0⟩ => by
        rcases ht.2.eq_or_lt with rfl | h
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨⟨ht, ht.1, h⟩, h0⟩)
      (fun t ⟨ht, h0⟩ => ⟨ht.1.lt_of_ne fun h => hend i 0 (by simpa [← h] using h0),
        ht.2.lt_of_ne fun h => hend i 1 (by simpa [h] using h0)⟩) (hbad _)
  choose φL hnL havL using hL
  choose φE hnE havE using hE
  let ρ : G.Strand → ℝ → ℝ := Sum.elim (fun i => (φL i).toFun) fun i => (φE i).toFun
  have hρ : Matching.IsReparam ρ :=
    { smooth := fun e => by rcases e with i | i; exacts [(φL i).smooth, (φE i).smooth]
      deriv_pos := fun e => by rcases e with i | i; exacts [(φL i).deriv_pos, (φE i).deriv_pos]
      add_one := fun i => (φL i).map_add_one
      map_zero := fun i => (φE i).map_zero
      map_one := fun i => (φE i).map_one
      surjective := fun i => (φE i).surjective }
  have hnear : M.IsNear η ρ := fun e => by
    rcases e with i | i
    exacts [hnL i, hnE i]
  refine ⟨ρ, hρ, fun s hs => ⟨hinj ρ hρ hnear s hs, himm ρ hρ hnear ?_ s hs,
    fun e t ht c p hp => havd e c ρ hρ hnear s hs t ht p hp⟩⟩
  intro e t ht h0 h0'
  have hd := hρ.mapsTo (M := M) e (hmem e ht)
  rcases e with i | i
  exacts [havL i t ⟨ht, h0⟩ ⟨hd, h0'⟩, havE i t ⟨ht, h0⟩ ⟨hd, h0'⟩]

end Canon.Skein.OneWord

end
