/-
The complement of the open handlebody in a presentation deforms onto the closing piece.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.HollowCopy
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Opening
import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap

/-!
# The complement of the open handlebody

A copy of a hollowed trace and a closed set meet in the boundary of the copy and cover the space.
Off the interior of the hollow ball and the handles over a disc about `z₀` the space then deforms
onto the closed set: each handle is pushed away from `z₀` along the Möbius radii of the disc.

## Main definitions

* `Kirby.discPush`.

## Main results

* `Kirby.IsHollowCopy.exists_retraction_compl`.
-/

open Set Metric Topology Function Filter
open scoped unitInterval ComplexConjugate
open Canon (discShift)

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The push of the disc from `z₀` to the circle along the images of the radii. -/
def discPush (z₀ : ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  discShift (-z₀) ((1 - s + s / ‖discShift z₀ z‖) • discShift z₀ z)

/-- The denominator of the automorphism does not vanish on the closed disc. -/
theorem one_sub_conj_mul_ne_zero_of_le {z₀ z : ℂ} (h₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj z₀ * z ≠ 0 := fun h => by
  have h1 : ‖conj z₀ * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg z₀, norm_nonneg z]

/-- The automorphism keeps the closed disc and its circle. -/
theorem norm_discShift {z₀ z : ℂ} (h₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖discShift z₀ z‖ ≤ 1 ∧ (‖z‖ = 1 → ‖discShift z₀ z‖ = 1) ∧
      (‖discShift z₀ z‖ = 1 → ‖z‖ = 1) := by
  have hd : 0 < ‖1 - conj z₀ * z‖ := norm_pos_iff.2 (one_sub_conj_mul_ne_zero_of_le h₀ hz)
  have key : ‖1 - conj z₀ * z‖ ^ 2 - ‖z - z₀‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖z₀‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
      Complex.conj_im]
    ring
  have hz0 : 0 < 1 - ‖z₀‖ ^ 2 := by nlinarith [norm_nonneg z₀]
  rw [discShift, norm_div, div_le_one hd, div_eq_one_iff_eq hd.ne']
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [mul_nonneg (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z]) hz0.le,
      norm_nonneg (z - z₀)]
  · rw [h] at key
    nlinarith [norm_nonneg (z - z₀)]
  · rw [h, sub_self, eq_comm, mul_eq_zero] at key
    nlinarith [key.resolve_right hz0.ne', norm_nonneg z]

/-- The automorphisms of opposite parameters are inverse. -/
theorem discShift_neg_discShift {z₀ z : ℂ} (h₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) :
    discShift (-z₀) (discShift z₀ z) = z := by
  have h1 := one_sub_conj_mul_ne_zero_of_le h₀ hz
  have h2 : (1 : ℂ) - conj z₀ * z₀ ≠ 0 := one_sub_conj_mul_ne_zero_of_le h₀ h₀.le
  simp only [discShift, map_neg, neg_mul, sub_neg_eq_add]
  rw [div_add' _ _ _ h1, mul_div_assoc', one_add_div h1, div_div_div_cancel_right₀ h1, div_eq_iff]
  · ring
  · contrapose! h2
    linear_combination h2

/-- The automorphism sends a point off `z₀` off the centre. -/
theorem discShift_ne_zero {z₀ z : ℂ} (h₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ z₀) :
    discShift z₀ z ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 hne) (one_sub_conj_mul_ne_zero_of_le h₀ hz)

/-- The push stays in the disc, starts at the point, ends on the circle and fixes the circle. -/
theorem discPush_spec {z₀ z : ℂ} (h₀ : ‖z₀‖ < 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ z₀) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖discPush z₀ s z‖ ≤ 1 ∧ discPush z₀ 0 z = z ∧ ‖discPush z₀ 1 z‖ = 1 ∧
      (‖z‖ = 1 → discPush z₀ s z = z) := by
  obtain ⟨hle, heq, -⟩ := norm_discShift h₀ hz
  have hn : 0 < ‖discShift z₀ z‖ := norm_pos_iff.2 (discShift_ne_zero h₀ hz hne)
  have hneg : ‖-z₀‖ < 1 := by rwa [norm_neg]
  have hsc : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 →
      ‖(1 - r + r / ‖discShift z₀ z‖) • discShift z₀ z‖ = (1 - r) * ‖discShift z₀ z‖ + r :=
    fun r hr => by
      rw [norm_smul_of_nonneg (by have := hr.1; have := hr.2; positivity), add_mul,
        div_mul_cancel₀ _ hn.ne']
  refine ⟨(norm_discShift hneg ?_).1, ?_, (norm_discShift hneg ?_).2.1 ?_, fun h1 => ?_⟩
  · rw [hsc s hs]
    nlinarith [hs.1, hs.2]
  · simp [discPush, discShift_neg_discShift h₀ hz]
  · rw [hsc 1 ⟨zero_le_one, le_rfl⟩]
    simp
  · rw [hsc 1 ⟨zero_le_one, le_rfl⟩]
    simp
  · rw [discPush, heq h1, div_one, sub_add_cancel, one_smul, discShift_neg_discShift h₀ hz]

/-- The push is continuous off `z₀`. -/
theorem continuousOn_discPush {z₀ : ℂ} (h₀ : ‖z₀‖ < 1) :
    ContinuousOn (fun p : ℝ × ℂ => discPush z₀ p.1 p.2)
      {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 1 ∧ p.2 ≠ z₀} := by
  have hc : ∀ w : ℂ, ‖w‖ < 1 → ContinuousOn (discShift w) {z | ‖z‖ ≤ 1} := fun w hw =>
    (continuousOn_id.sub continuousOn_const).div
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun z hz => one_sub_conj_mul_ne_zero_of_le hw hz
  have h1 : ContinuousOn (fun p : ℝ × ℂ => discShift z₀ p.2)
      {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ ≤ 1 ∧ p.2 ≠ z₀} :=
    (hc z₀ h₀).comp continuousOn_snd fun p hp => hp.2.1
  refine (hc (-z₀) (by rwa [norm_neg])).comp
    (((continuousOn_const.sub continuousOn_fst).add (continuousOn_fst.div h1.norm fun p hp =>
      norm_ne_zero_iff.2 (discShift_ne_zero h₀ hp.2.1 hp.2.2))).smul h1) fun p hp => ?_
  have hn : 0 < ‖discShift z₀ p.2‖ := norm_pos_iff.2 (discShift_ne_zero h₀ hp.2.1 hp.2.2)
  show ‖(1 - p.1 + p.1 / ‖discShift z₀ p.2‖) • discShift z₀ p.2‖ ≤ 1
  rw [norm_smul_of_nonneg (by have := hp.1.1; have := hp.1.2; positivity), add_mul,
    div_mul_cancel₀ _ hn.ne']
  nlinarith [hp.1.1, hp.1.2, (norm_discShift h₀ hp.2.1).1]

variable {m : ℕ} {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {S : Set ℂ} {ε : ℝ}
  {W : Type*} [TopologicalSpace W]
  {φ : Trace.hollow t S ε → W} {g : E4 → W} {η : Fin m → ℂ × ℂ → W} {z₀ : ℂ}

namespace IsHollowCopy

variable {C : Set W}

/-- A point of a handle in the closed set lies over the circle of the second disc. -/
theorem norm_snd_eq_one_of_mem (hc : IsHollowCopy t S ε φ g η)
    (hoff : ∀ j p, ∀ a ∈ S, ε < ‖secondCoord (t j p : E4) - a‖)
    (hin : range φ ∩ C = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε})
    {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (hqC : η j q ∈ C) : ‖q.2‖ = 1 := by
  obtain ⟨x, hx, hxe⟩ : η j q ∈ φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε} :=
    hin ▸ ⟨⟨_, (hc.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)).symm⟩, hqC⟩
  have hxv : (x : Trace t) = Trace.handle t j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩) :=
    congrArg Subtype.val (hc.isClosedEmbedding.injective
      (hxe.trans (hc.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))))
  change (x : Trace t) ∈ Trace.hollowBoundary t S ε at hx
  rw [hxv] at hx
  rcases hx.2 with (⟨p, hp, hpe⟩ | hb) | ⟨p, ⟨a, ha, hpa⟩, hpe⟩
  · obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff t).1 hpe
    rw [Trace.attach_of_norm_eq_one t (q := (j, (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))) h1] at h2
    by_contra hne
    exact hp j _ _ (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.2) hne)
      (Subtype.ext (congrArg Subtype.val h2).symm)
  · obtain ⟨i, p, hp, hpe⟩ := mem_iUnion.1 hb
    obtain ⟨-, rfl⟩ := Trace.handle_injective t hc.attach_injective hpe
    exact hp
  · obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff t).1 hpe
    rw [Trace.attach_of_norm_eq_one t (q := (j, (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩))) h1] at h2
    rw [h2] at hpa
    exact absurd hpa (hoff j _ a ha).ne'

/-- The points of a handle over the circle of the second disc lie in the closed set. -/
theorem handle_mem_of_norm_snd (hc : IsHollowCopy t S ε φ g η)
    (hin : range φ ∩ C = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε})
    {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
    (h1 : ‖q.2‖ = 1) : η j q ∈ C := by
  have hmem : φ ⟨_, hc.handle_mem_hollow j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)⟩ ∈ range φ ∩ C :=
    hin.symm ▸ mem_image_of_mem φ
      ⟨hc.handle_mem_hollow j _, Or.inl (Or.inr (mem_iUnion.2 ⟨j, _, h1, rfl⟩))⟩
  rw [← hc.map_handle j (⟨q.1, hq.1⟩, ⟨q.2, hq.2⟩)] at hmem
  exact hmem.2

/-- A point off the interior of the hollow ball and off the handles over the disc about `z₀` is a
point of the closed set or of a handle over the rest of the disc. -/
theorem mem_or_exists_handle (hc : IsHollowCopy t S ε φ g η) (hS : S.Finite) (hεpos : 0 < ε)
    (hun : range φ ∪ C = univ)
    (hin : range φ ∩ C = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε}) {r : ℝ} {x : W}
    (hx : x ∉ g '' interior (hollowBall S ε) ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ r)) :
    x ∈ C ∨ ∃ j, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ (closedBall (0 : ℂ) 1 \ ball z₀ r), η j q = x := by
  have hint := Straightening.interior_hollowBall hS hεpos
  have hball : ∀ p ∈ hollowBall S ε, p ∉ interior (hollowBall S ε) →
      ‖p‖ = 1 ∨ ∃ a ∈ S, ‖secondCoord p - a‖ = ε := fun p hp hp' => by
    by_contra hno
    rw [not_or, not_exists] at hno
    exact hp' (hint.symm.subset
      ⟨hp.1.lt_of_ne hno.1, fun a ha => (hp.2 a ha).lt_of_ne fun he => hno.2 a ⟨ha, he.symm⟩⟩)
  by_cases hxC : x ∈ C
  · exact Or.inl hxC
  have hxφ : x ∈ range φ := (eq_univ_iff_forall.1 hun x).resolve_right hxC
  rw [hc.range_eq] at hxφ
  refine Or.inr ?_
  rcases hxφ with ⟨p, hp, rfl⟩ | hx'
  · have hp' : p ∉ interior (hollowBall S ε) := fun h => hx (Or.inl ⟨p, h, rfl⟩)
    have hpb : Trace.ball t ⟨p, mem_closedBall_zero_iff.2 hp.1⟩ ∉
        Trace.hollowBoundary t S ε := fun hb => hxC (by
      have : φ ⟨_, ball_mem_hollow ⟨p, hp⟩⟩ ∈ range φ ∩ C := hin.symm ▸ mem_image_of_mem φ hb
      rw [← hc.map_ball ⟨p, hp⟩] at this
      exact this.2)
    rcases hball p hp hp' with h1 | h1
    · have hex : (⟨p, mem_sphere_zero_iff_norm.2 h1⟩ : S3) ∉ Trace.exterior t := fun h =>
        hpb ⟨ball_mem_hollow ⟨p, hp⟩, Or.inl (Or.inl ⟨_, h, rfl⟩)⟩
      simp only [Trace.exterior, mem_ofPred_eq, not_forall, not_not] at hex
      obtain ⟨j, u, z, hz1, he⟩ := hex
      have hq : ((u : ℂ), (z : ℂ)) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
        ⟨mem_closedBall_zero_iff.2 u.norm_coe.le, z.2⟩
      have hgp : g p = η j ((u : ℂ), (z : ℂ)) :=
        (hc.ball_eq_handle hp hq).2 ⟨u.norm_coe, (congrArg Subtype.val he).symm⟩
      refine ⟨j, _, ⟨hq.1, hq.2, fun hzb => hx (Or.inr (mem_iUnion.2
        ⟨j, _, ⟨hq.1, hzb⟩, hgp.symm⟩))⟩, hgp.symm⟩
    · obtain ⟨a, ha, he⟩ := h1
      exact absurd ⟨ball_mem_hollow ⟨p, hp⟩, Or.inr ⟨_, ⟨a, ha, he⟩, rfl⟩⟩ hpb
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx'
    exact ⟨j, q, ⟨hq.1, hq.2, fun hzb => hx (Or.inr (mem_iUnion.2
      ⟨j, q, ⟨hq.1, hzb⟩, rfl⟩))⟩, rfl⟩

/-- The handles over the rest of the disc avoid the interior of the hollow ball and the handles
over the disc about `z₀`. -/
theorem handle_notMem (hc : IsHollowCopy t S ε φ g η) {r : ℝ} (hz : ‖z₀‖ + r ≤ 1) {j : Fin m}
    {q : ℂ × ℂ} (hq : q ∈ closedBall (0 : ℂ) 1 ×ˢ (closedBall (0 : ℂ) 1 \ ball z₀ r)) :
    η j q ∉ g '' interior (hollowBall S ε) ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ r) := by
  rintro (⟨p, hp, he⟩ | h)
  · obtain ⟨h1, h2⟩ := (hc.ball_eq_handle (interior_subset hp) ⟨hq.1, hq.2.1⟩).1 he
    have := mem_ball_zero_iff.1 (interior_hollowBall_subset_ball _ _ hp)
    rw [h2, mem_sphere_zero_iff_norm.1 (t j _).2] at this
    exact lt_irrefl _ this
  · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    have hp' : p ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 :=
      ⟨hp.1, mem_closedBall_zero_iff.2 (by
      have := norm_le_insert' p.2 z₀
      linarith [mem_ball_iff_norm.1 hp.2])⟩
    exact hq.2.2 ((hc.handle_eq hp' ⟨hq.1, hq.2.1⟩ he).2 ▸ hp.2)

/-- The closed set avoids the interior of the hollow ball and the handles over the disc about
`z₀`. -/
theorem notMem_of_mem (hc : IsHollowCopy t S ε φ g η) (hS : S.Finite) (hεpos : 0 < ε)
    (hoff : ∀ j p, ∀ a ∈ S, ε < ‖secondCoord (t j p : E4) - a‖)
    (hin : range φ ∩ C = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε}) {r : ℝ}
    (hz : ‖z₀‖ + r ≤ 1) {x : W} (hxC : x ∈ C) :
    x ∉ g '' interior (hollowBall S ε) ∪ ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ r) := by
  have hint := Straightening.interior_hollowBall hS hεpos
  have hp1 : ∀ j (p : Circle × closedBall (0 : ℂ) 1), ‖(t j p : E4)‖ = 1 := fun j p =>
    mem_sphere_zero_iff_norm.1 (t j p).2
  rintro (⟨p, hp, rfl⟩ | h)
  · obtain ⟨x, hx, hxe⟩ : g p ∈ φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε} :=
      hin ▸ ⟨⟨_, (hc.map_ball ⟨p, interior_subset hp⟩).symm⟩, hxC⟩
    have hxv : (x : Trace t) = Trace.ball t _ := congrArg Subtype.val
      (hc.isClosedEmbedding.injective (hxe.trans (hc.map_ball ⟨p, interior_subset hp⟩)))
    change (x : Trace t) ∈ Trace.hollowBoundary t S ε at hx
    rw [hxv] at hx
    obtain ⟨hn, hd⟩ := hint.subset hp
    rcases hx.2 with (⟨y, -, hye⟩ | hb) | ⟨y, ⟨a, ha, hya⟩, hye⟩
    · have h1 := congrArg (fun q => ‖(Subtype.val q : E4)‖) (Trace.ball_injective t hye)
      exact hn.ne (h1.symm.trans (mem_sphere_zero_iff_norm.1 y.2))
    · obtain ⟨i, y, -, hye⟩ := mem_iUnion.1 hb
      obtain ⟨h1, h2⟩ := (Trace.ball_eq_handle_iff_exists t).1 hye.symm
      exact hn.ne ((congrArg norm h2).trans (hp1 i _))
    · have h1 := congrArg Subtype.val (Trace.ball_injective t hye)
      rw [h1] at hya
      exact (hd a ha).ne' hya
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 h
    have hq' : ‖q.2‖ < 1 := by
      have := norm_le_insert' q.2 z₀
      linarith [mem_ball_iff_norm.1 hq.2]
    exact hq'.ne (hc.norm_snd_eq_one_of_mem hoff hin (q := q)
      ⟨hq.1, mem_closedBall_zero_iff.2 hq'.le⟩ hxC)

/-- The push of a handle is continuous off the centre of the push. -/
theorem continuousOn_handle_discPush (hc : IsHollowCopy t S ε φ g η) (h₀ : ‖z₀‖ < 1) (j : Fin m) :
    ContinuousOn (fun p : ℝ × ℂ × ℂ => η j (p.2.1, discPush z₀ p.1 p.2.2))
      {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2.1‖ ≤ 1 ∧ ‖p.2.2‖ ≤ 1 ∧ p.2.2 ≠ z₀} :=
  (hc.continuousOn_handle j).comp (f := fun p : ℝ × ℂ × ℂ => (p.2.1, discPush z₀ p.1 p.2.2))
    (continuous_snd.fst.continuousOn.prodMk
      ((continuousOn_discPush h₀).comp (f := fun p : ℝ × ℂ × ℂ => (p.1, p.2.2))
        (continuous_fst.prodMk continuous_snd.snd).continuousOn fun _ hp =>
          ⟨hp.1, hp.2.2.1, hp.2.2.2⟩))
    fun _ hp => ⟨mem_closedBall_zero_iff.2 hp.2.1,
      mem_closedBall_zero_iff.2 (discPush_spec h₀ hp.2.2.1 hp.2.2.2 hp.1).1⟩

/-- Off the interior of the hollow ball and the handles over a disc about `z₀` the space is closed
and deforms onto a closed set that meets the copy in its boundary and covers the rest. -/
theorem exists_retraction_compl [T2Space W] [CompactSpace W] (hc : IsHollowCopy t S ε φ g η)
    (hS : S.Finite) (hεpos : 0 < ε)
    (hoff : ∀ j p, ∀ a ∈ S, ε < ‖secondCoord (t j p : E4) - a‖)
    (hC : IsClosed C) (hun : range φ ∪ C = univ)
    (hin : range φ ∩ C = φ '' {x | (x : Trace t) ∈ Trace.hollowBoundary t S ε})
    {r : ℝ} (hr : 0 < r) (hz : ‖z₀‖ + r ≤ 1) :
    let Γ : Set W := (g '' interior (hollowBall S ε) ∪
      ⋃ j, η j '' (closedBall 0 1 ×ˢ ball z₀ r))ᶜ
    IsClosed Γ ∧ ∃ ρ : C(Γ, C), (∀ x : Γ, (x : W) ∈ C → (ρ x : W) = x) ∧
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(C, W)).comp ρ).Homotopic
        ⟨Subtype.val, continuous_subtype_val⟩ := by
  intro Γ
  have h₀ : ‖z₀‖ < 1 := by linarith
  set A : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ (closedBall 0 1 \ ball z₀ r)
  have hA : ∀ q ∈ A, q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 ∧ q.2 ≠ z₀ :=
    fun q hq => ⟨⟨hq.1, hq.2.1⟩, fun he => hq.2.2 (he.symm ▸ mem_ball_self hr)⟩
  have hcover : ∀ x ∈ Γ, x ∈ C ∨ ∃ j, ∃ q ∈ A, η j q = x :=
    fun x hx => hc.mem_or_exists_handle hS hεpos hun hin hx
  have hAΓ : ∀ j, ∀ q ∈ A, η j q ∈ Γ := fun j q hq => hc.handle_notMem hz hq
  have hCΓ : ∀ x ∈ C, x ∈ Γ := fun x hx => hc.notMem_of_mem hS hεpos hoff hin hz hx
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC.isCompact
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).diff isOpen_ball))
  let Y := C ⊕ Fin m × A
  let π : Y → Γ := Sum.elim (fun x => ⟨x, hCΓ x x.2⟩) fun y => ⟨η y.1 y.2, hAΓ _ _ y.2.2⟩
  have hπ : Continuous π := continuous_sum_dom.2 ⟨continuous_subtype_val.subtype_mk _,
    continuous_prod_of_discrete_left.2 fun j =>
      ((hc.continuousOn_handle j).comp_continuous continuous_subtype_val
        fun q => (hA _ q.2).1).subtype_mk _⟩
  let G : I × Y → W := fun p => Sum.elim (fun x : C => (x : W))
    (fun y : Fin m × A => η y.1 ((y.2 : ℂ × ℂ).1, discPush z₀ p.1 (y.2 : ℂ × ℂ).2)) p.2
  have hG : Continuous G := by
    rw [← (Homeomorph.prodSumDistrib (X := I) (Y := C) (Z := Fin m × A)).symm.comp_continuous_iff']
    refine continuous_sum_dom.2 ⟨continuous_subtype_val.comp continuous_snd, ?_⟩
    have h : ∀ j, Continuous fun p : I × A =>
        η j ((p.2 : ℂ × ℂ).1, discPush z₀ p.1 (p.2 : ℂ × ℂ).2) := fun j =>
      (hc.continuousOn_handle_discPush h₀ j).comp_continuous
        (f := fun p : I × A => ((p.1 : ℝ), (p.2 : ℂ × ℂ)))
        (by fun_prop) fun p => ⟨p.1.2, mem_closedBall_zero_iff.1 (hA _ p.2.2).1.1,
          mem_closedBall_zero_iff.1 (hA _ p.2.2).1.2, (hA _ p.2.2).2⟩
    have h' : Continuous fun q : Fin m × I × A =>
        η q.1 ((q.2.2 : ℂ × ℂ).1, discPush z₀ q.2.1 (q.2.2 : ℂ × ℂ).2) :=
      continuous_prod_of_discrete_left.2 h
    exact h'.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have hfac : ∀ s y y', π y = π y' → G (s, y) = G (s, y') := by
    have key : ∀ (s : I) (x : C) (y : Fin m × A),
        π (Sum.inl x) = π (Sum.inr y) → G (s, Sum.inl x) = G (s, Sum.inr y) := by
      intro s x y he
      have he' : (x : W) = η y.1 y.2 := congrArg Subtype.val he
      have h1 := hc.norm_snd_eq_one_of_mem hoff hin (j := y.1) (q := y.2) (hA _ y.2.2).1 (he' ▸ x.2)
      show (x : W) = η y.1 _
      rw [(discPush_spec h₀ h1.le (hA _ y.2.2).2 s.2).2.2.2 h1, he']
    rintro s (x | y) (x' | y') he
    · exact congrArg (Subtype.val ∘ fun z : Γ => z) he
    · exact key s x y' he
    · exact (key s x' y he.symm).symm
    · obtain ⟨h1, h2⟩ := hc.handle_eq (hA _ y.2.2).1 (hA _ y'.2.2).1 (congrArg Subtype.val he)
      show η y.1 _ = η y'.1 _
      rw [h1, h2]
  have hΓcl : IsClosed Γ := by
    rw [show Γ = Subtype.val '' range π from ?_]
    · exact ((isCompact_range hπ).image continuous_subtype_val).isClosed
    · refine subset_antisymm (fun x hx => ?_) fun x ⟨z, _, hz⟩ => hz ▸ z.2
      rcases hcover x hx with h | ⟨j, q, hq, rfl⟩
      · exact ⟨⟨x, hx⟩, ⟨Sum.inl ⟨x, h⟩, rfl⟩, rfl⟩
      · exact ⟨⟨_, hx⟩, ⟨Sum.inr (j, ⟨q, hq⟩), rfl⟩, rfl⟩
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓcl.isCompact
  let P : C(I × Y, I × Γ) := ⟨Prod.map id π, continuous_id.prodMap hπ⟩
  have hquot : IsQuotientMap P :=
    (continuous_id.prodMap hπ).isClosedMap.isQuotientMap (continuous_id.prodMap hπ) fun ⟨s, x⟩ => by
      rcases hcover x x.2 with h | ⟨j, q, hq, he⟩
      · exact ⟨(s, Sum.inl ⟨x, h⟩), rfl⟩
      · exact ⟨(s, Sum.inr (j, ⟨q, hq⟩)), Prod.ext rfl (Subtype.ext he)⟩
  have hFT : FactorsThrough (⟨G, hG⟩ : C(I × Y, W)) P := by
    rintro ⟨s, y⟩ ⟨s', y'⟩ he
    obtain ⟨rfl, he'⟩ := Prod.ext_iff.1 he
    exact hfac s y y' he'
  set H := hquot.lift ⟨G, hG⟩ hFT
  have hH : ∀ s y, H (s, π y) = G (s, y) := fun s y =>
    DFunLike.congr_fun (hquot.lift_comp ⟨G, hG⟩ hFT) (s, y)
  have hsurj : ∀ x : Γ, ∃ y, π y = x := fun x => by
    rcases hcover x x.2 with h | ⟨j, q, hq, he⟩
    exacts [⟨Sum.inl ⟨x, h⟩, rfl⟩, ⟨Sum.inr (j, ⟨q, hq⟩), Subtype.ext he⟩]
  have hone : ∀ x : Γ, H (1, x) ∈ C := fun x => by
    obtain ⟨y, rfl⟩ := hsurj x
    rw [hH]
    rcases y with x | y
    · exact x.2
    · obtain ⟨h1, -, h3, -⟩ := discPush_spec h₀ (mem_closedBall_zero_iff.1 (hA _ y.2.2).1.2)
        (hA _ y.2.2).2 (s := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
      exact hc.handle_mem_of_norm_snd hin (q := (_, _))
        ⟨(hA _ y.2.2).1.1, mem_closedBall_zero_iff.2 h1⟩ h3
  refine ⟨hΓcl, ⟨fun x => ⟨H (1, x), hone x⟩, (H.continuous.comp (continuous_const.prodMk
    continuous_id)).subtype_mk _⟩, fun x hx => ?_, ?_⟩
  · show H (1, x) = x
    exact hH 1 (Sum.inl ⟨x, hx⟩)
  · refine ContinuousMap.Homotopic.symm
      ⟨{ toContinuousMap := H, map_zero_left := fun x => ?_, map_one_left := fun x => rfl }⟩
    show H (0, x) = x
    obtain ⟨y, rfl⟩ := hsurj x
    rw [hH]
    rcases y with x | y
    · rfl
    · exact congrArg (fun z => η y.1 (_, z)) (discPush_spec h₀
        (mem_closedBall_zero_iff.1 (hA _ y.2.2).1.2) (hA _ y.2.2).2
        (s := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩).2.1

end IsHollowCopy

end Kirby

end
