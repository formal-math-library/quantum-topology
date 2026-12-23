/-
Deformations of the networks of the prescription into triangulations.
-/
import Canon.Lemmas.DefectTQFT.FRS.Proofs.Triangulation.BulkMover
import Canon.Lemmas.DefectTQFT.FRS.Proofs.Triangulation.CouponBalls
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.CouponFamily

/-!
# The deformation of a network into its triangulation

A network of the prescription is deformed so that its coupons shrink to points, those on the
boundary and at bulk insertions to their own.

## Main results

* `DefectTQFT.FRS.Network.IsFRS.exists_isFitting`: the deformation.
-/

open CategoryTheory Set Filter Metric Function
open RibbonGraphB (unitSquare)
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- Beyond the unit ball the weight decreases until it vanishes. -/
theorem strictAntiOn_shrinkWeight {R : ℝ} (hR : 1 < R) :
    StrictAntiOn (shrinkWeight R) (Icc 1 R) := by
  have h : ∀ r ∈ Icc 1 R, shrinkWeight R r = (R - r) / (R - 1) := fun r hr => by
    have h1 : 0 < R - 1 := by linarith
    rw [shrinkWeight, min_eq_right ((div_le_one h1).2 (by linarith [hr.1])),
      max_eq_right (div_nonneg (by linarith [hr.2]) h1.le)]
  intro r hr r' hr' hrr'
  rw [h r hr, h r' hr']
  exact div_lt_div_of_pos_right (by linarith) (by linarith)

namespace Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {d : X.carrier → ℝ} {π : X.carrier → X.carrier} {G : Fin N.graph.coupons → ℝ × ℝ → X.carrier}
  {R : Fin N.graph.coupons → ℝ} {a : Fin N.graph.coupons → ℝ × ℝ}

/-- The deformation which shrinks the coupons inside given balls. -/
theorem IsCouponFamily.exists_isFitting (h : N.IsCouponFamily d π G R a)
    (hb : ∀ c b, N.kind c = .bulkField b → a c = 0 ∧ ∃ O, N.IsCouponParam c (1 / 2) O (G c))
    (hA : N.IsAssembled) {height : X.carrier → ℝ} (hP : N.IsPlacedIn height) (hd : IsCollar d π) :
    ∃ H, N.IsFitting d π H := by
  have hG := h.isBallFamily
  -- the collar is pushed off outside the balls of the inner coupons
  obtain ⟨u, hu, hu0, hui, hus, hub, huK⟩ := hd.exists_pushOff X.orientation
    (K := ⋃ c, ⋃ (_ : ¬ N.IsOuter c), G c '' closedBall 0 (R c))
    (isClosed_iUnion_of_finite fun c => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_closedBall _ _).image_of_continuousOn (hG.continuousOn c)).isClosed) (by
        intro x hx
        obtain ⟨c, hc, q, hq, rfl⟩ := mem_iUnion₂.1 hx
        exact h.inner c hc q hq)
  have huG : ∀ c b, N.kind c = .bulkField b → ∀ q ∈ closedBall 0 (R c), ∀ s ∈ Icc (0 : ℝ) 1,
      u s (G c q) = G c q := fun c b hc q hq s hs => by
    refine huK s hs _ (mem_iUnion₂.2 ⟨c, ?_, mem_image_of_mem _ hq⟩)
    rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> simp [hc] at hy
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the coupons of the bulk fields
  choose f hf hfu using hA.2.1
  choose O hO using fun b => (hb (f b) b (hf b)).2
  have ha : ∀ b, a (f b) = 0 := fun b => (hb (f b) b (hf b)).1
  have hS : ∀ b z, ‖z‖ ≤ R (f b) → u 1 (shrinkMap G R a 1 (G (f b) z)) =
      G (f b) ((1 - shrinkWeight (R (f b)) ‖z‖) • z) := fun b z hz => by
    have hz' := mem_closedBall_zero_iff.2 hz
    rw [hG.shrinkMap_apply hz', huG _ b (hf b) _ (hG.shrinkMap_mem h.norm_le hI hz') 1 hI, ha,
      shrinkBall, one_mul, zero_sub, smul_neg, sub_smul, one_smul, sub_eq_add_neg]
  obtain ⟨M, hM, hMb, hM0, hMd, hMG, hMU, hMg⟩ := exists_bulkMover hA hP hf hO
    (fun b => hG.one_lt (f b)) (fun b => (continuous_shrinkWeight _).continuousOn)
    (fun b => shrinkWeight_of_le_one (hG.one_lt (f b)) le_rfl)
    (fun b => strictAntiOn_shrinkWeight (hG.one_lt (f b)))
    (S := fun x => u 1 (shrinkMap G R a 1 x)) hS
  refine ⟨threefold u M (shrinkMap G R a), h.isShrinking hd hu hu0 hui hus
    (fun x hx => (hub x hx).1) hM.continuousOn hM0 (fun s _ => hMb s) (hMd 1),
    fun c y hy => h.exists_track hd hub hM0 (fun s _ => hMd s) hy,
    fun c b hc q hq => ?_, fun b => ?_, fun b r r' hr hr' => ?_⟩
  · obtain rfl : c = f b := hfu b c hc
    obtain ⟨z, hz, hzq⟩ := (h.image (f b)).symm ▸ mem_image_of_mem (N.plaque (f b)) hq
    rw [mem_closedBall_zero_iff] at hz
    have h1 := hS b z (hz.trans (hG.one_lt _).le)
    rw [shrinkWeight_of_le_one (hG.one_lt _) hz, sub_self, zero_smul] at h1
    rw [threefold_one, ← hzq, h1, hMG]
  · obtain ⟨U, hU, hUh, hUb, hUv, hUp, hUM⟩ := hMU b
    refine ⟨U, hU, hUh, hUb, hUv, fun c hc s hs => ?_⟩
    obtain rfl : c = f b := hfu b c hc
    rintro _ ⟨x, hx, rfl⟩
    have hfix : ∀ y ∈ N.plaque (f b) '' unitSquare, ∀ s ∈ Icc (0 : ℝ) 1, u s y = y := by
      intro y hy s hs
      obtain ⟨z, hz, rfl⟩ := (h.image (f b)).symm ▸ hy
      exact huG _ b hc z (closedBall_subset_closedBall (hG.one_lt _).le hz) s hs
    rcases le_total s (1 / 3) with h1 | h1
    · rw [threefold_of_le h1, hfix x hx _ ⟨by linarith [hs.1], by linarith⟩]
      exact hUp hx
    rcases le_total s (2 / 3) with h2 | h2
    · rw [threefold_of_mem hM0 ⟨h1, h2⟩, hfix x hx 1 hI]
      exact hUM _ (hUp hx)
    · have hs' : 3 * s - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      have h3 : shrinkMap G R a (3 * s - 2) x ∈ N.plaque (f b) '' unitSquare := by
        obtain ⟨z, hz, rfl⟩ := (h.image (f b)).symm ▸ hx
        rw [← h.image, hG.shrinkMap_apply (closedBall_subset_closedBall (hG.one_lt _).le hz)]
        exact mem_image_of_mem _ (mem_closedBall_zero_iff.2
          (norm_shrinkBall_le (h.norm_le _) hs' le_rfl (mem_closedBall_zero_iff.1 hz)))
      rw [threefold_of_ge hG.shrinkMap_zero h2, hfix _ h3 1 hI]
      exact hUM _ (hUp h3)
  · obtain ⟨c, hc, hl⟩ := hr'
    obtain rfl : c = f b := hfu b c hc
    simpa only [threefold_one] using hMg b r r' hr hl

/-- **The deformation of a network into its triangulation.** -/
theorem IsFRS.exists_isFitting {D : Double X} (hN : N.IsFRS D) (hd : IsCollar d π)
    (hs : N.IsShiftedBoundary d π) : ∃ H, N.IsFitting d π H := by
  obtain ⟨G, R, a, h, -, hO⟩ := exists_isCouponFamily D hN.1 hN.2.1 hd hs
    (fun _ => isOpen_univ) fun _ => subset_univ _
  refine h.exists_isFitting (fun c b hc => ?_) hN.1 hN.2.1 hd
  obtain ⟨ha, O, hO, -⟩ := hO c (by rintro (⟨y, hy⟩ | ⟨y, hy⟩) <;> simp [hc] at hy)
  exact ⟨ha, O, hO⟩

end Network

end DefectTQFT.FRS

end
