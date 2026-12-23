/-
The halves of the surface in the surface of the last stage.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.CappedGroup
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.StrandArcs
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves

/-!
# The halves in the surface of the last stage

With all strands filled the surface of the stage is two parts, each a half of the surface with
discs at its circles.

## Main results

* `CyclicSurgery.Split.DoubledHalves.exists_halfParts`
-/

open Set Function Metric Topology Real
open scoped NNReal

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

open TubedPosition.SolidParam

variable {M W : Type} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace W] [T2Space W]
  {S : Split M} (H : S.DoubledHalves) {P : TubedPosition W} (E : P.SolidParam) {j : M → W}
  (hnum : P.num = S.num) (hj : IsEmbedding j) (hsurf : P.surface = j '' S.surface)
  (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))

omit [CompactSpace M] in
/-- The halves are apart. -/
theorem disjoint_half {b b' : Bool} (h : b ≠ b') : Disjoint (H.half b) (H.half b') := by
  cases b <;> cases b' <;> simp_all [H.disjoint, H.disjoint.symm]

include hnum hj hsurf hpos in
/-- **The two parts.** -/
theorem exists_halfParts :
    ∃ C : Bool → Set W, (∀ b, C b ⊆ E.stageSurface (negAngles P.num)) ∧ (∀ b, IsClosed (C b)) ∧
      (∀ b, IsClosed (E.stageSurface (negAngles P.num) \ C b)) ∧
      (∀ b, j '' H.half b =
        C b \ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num))) ∧
      (∀ b, Disjoint (C b) (C !b)) ∧ (∀ b, C b ∪ C (!b) = E.stageSurface (negAngles P.num)) ∧
      ∀ b (k : ℕ), E.hat (0, Circle.exp (π * k / P.num)) ∈ C b ↔ decide (Odd k) = b := by
  have hcaps : ∀ θ, θ ∈ caps P (negAngles P.num) ↔ ∃ k : ℕ, θ = Circle.exp (π * k / P.num) := by
    refine fun θ => ⟨fun h => ?_, ?_⟩
    · rw [← strandArcs_range P.num_pos, mem_caps_strandArcs] at h
      exact ⟨_, h.choose_spec.2⟩
    · rintro ⟨k, rfl⟩
      have h0 : ((Circle.exp (π * k / P.num) : ℂ) ^ P.num).im = 0 := by
        rw [im_exp_pow_angle P.num_pos, mul_comm, sin_nat_mul_pi]
      exact ⟨h0.le, h0⟩
  have hcirc : ∀ (k : ℕ) (u : Circle),
      E.hat ((u : ℂ), Circle.exp (π * k / P.num)) = j (S.circle k u) := fun k u => by
    rw [hat_rim E hpos, hnum]
    rfl
  let Θ : Bool → Set Circle := fun b =>
    {θ | ∃ k : ℕ, decide (Odd k) = b ∧ θ = Circle.exp (π * k / P.num)}
  have hΘ : ∀ {b b' : Bool} {θ}, θ ∈ Θ b → θ ∈ Θ b' → b = b' := by
    rintro b b' _ ⟨k, rfl, rfl⟩ ⟨k', rfl, e⟩
    by_contra hne
    refine disjoint_left.1 (H.disjoint_half hne) (H.circle_mem k 1) ?_
    rw [show S.circle k 1 = S.circle k' 1 from hj.injective ((hcirc k 1).symm.trans
      (e ▸ hcirc k' 1))]
    exact H.circle_mem k' 1
  let C : Bool → Set W := fun b =>
    j '' H.half b ∪ E.hat '' (closedBall 0 1 ×ˢ Θ b)
  have hball : ∀ {b m}, m ∈ H.half b →
      j m ∉ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num)) := by
    rintro b m hm ⟨⟨z, θ⟩, ⟨hz, -⟩, e⟩
    have h1 : E.hat (z, θ) ∈ P.surface := by
      rw [e, hsurf]
      exact mem_image_of_mem j (H.half_subset_surface b hm)
    exact ((E.hat_mem_surface _).1 h1).1.not_gt (mem_ball_zero_iff.1 hz)
  have hrim : ∀ {b z θ}, θ ∈ Θ b → ‖z‖ = 1 → E.hat (z, θ) ∈ j '' H.half b := by
    rintro b z _ ⟨k, rfl, rfl⟩ hz
    exact ⟨_, H.circle_mem k ⟨z, mem_sphere_zero_iff_norm.2 hz⟩,
      (hcirc k ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).symm⟩
  have hdiff : ∀ b, j '' H.half b = C b \ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num)) := by
    refine fun b => Subset.antisymm (fun y hy => ⟨.inl hy, ?_⟩) ?_
    · obtain ⟨m, hm, rfl⟩ := hy
      exact hball hm
    · rintro y ⟨hy | ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩, hyb⟩
      · exact hy
      rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
      · exact absurd ⟨(z, θ), ⟨mem_ball_zero_iff.2 h, (hcaps θ).2 ⟨_, hθ.choose_spec.2⟩⟩, rfl⟩ hyb
      · exact hrim hθ h
  have hdis : ∀ b, Disjoint (C b) (C !b) := fun b => disjoint_left.2 fun y hy hy' => by
    by_cases hyb : y ∈ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num))
    · obtain ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩ := hyb
      have key : ∀ b', E.hat (z, θ) ∈ C b' → θ ∈ Θ b' := by
        rintro b' (⟨m, hm, e⟩ | ⟨q, hq, e⟩)
        · exact absurd ⟨(z, θ), ⟨hz, hθ⟩, e.symm⟩ (hball hm)
        · obtain rfl := E.isOpenEmbedding_hat.injective e
          exact hq.2
      exact absurd (hΘ (key b hy) (key _ hy')) (by simp)
    · obtain ⟨m, hm, rfl⟩ := (hdiff b).ge ⟨hy, hyb⟩
      obtain ⟨m', hm', e⟩ := (hdiff (!b)).ge ⟨hy', hyb⟩
      exact disjoint_left.1 (H.disjoint_half (by simp)) hm (hj.injective e ▸ hm')
  have hun : ∀ b, C b ∪ C (!b) = E.stageSurface (negAngles P.num) := by
    refine fun b => Subset.antisymm ?_ fun y hy => ?_
    · suffices ∀ b, C b ⊆ E.stageSurface (negAngles P.num) from union_subset (this b) (this _)
      rintro b _ (⟨m, hm, rfl⟩ | ⟨⟨z, θ⟩, ⟨-, hθ⟩, rfl⟩)
      · exact E.surface_subset_stageSurface
          (hsurf ▸ mem_image_of_mem j (H.half_subset_surface b hm))
      · exact E.hat_cap_mem_stageSurface ((hcaps θ).2 ⟨_, hθ.choose_spec.2⟩) z
    · by_cases hyb : y ∈ E.hat '' (ball 0 1 ×ˢ caps P (negAngles P.num))
      · obtain ⟨⟨z, θ⟩, ⟨hz, hθ⟩, rfl⟩ := hyb
        obtain ⟨k, rfl⟩ := (hcaps θ).1 hθ
        have := mem_image_of_mem E.hat
          (show (z, Circle.exp (π * k / P.num)) ∈ closedBall 0 1 ×ˢ Θ (decide (Odd k)) from
            ⟨ball_subset_closedBall hz, k, rfl, rfl⟩)
        rcases eq_or_ne (decide (Odd k)) b with e | e
        · exact .inl (.inr (e ▸ this))
        · exact .inr (.inr (Bool.eq_not.2 e ▸ this))
      · have h := (E.stageSurface_diff_balls (negAngles P.num)).le ⟨hy, hyb⟩
        simp only [Set.sdiff_self, TubedPosition.SolidParam.band, prod_empty, image_empty,
          union_empty, hsurf, ← H.union, image_union] at h
        cases b <;> rcases h with h | h
        exacts [.inr (.inl h), .inl (.inl h), .inl (.inl h), .inr (.inl h)]
  have hclosed : ∀ b, IsClosed (C b) := fun b =>
    (((H.isClosed b).isCompact.image hj.continuous).union
      (((isCompact_closedBall 0 1).prod (((finite_caps (P := P) (negAngles P.num)).subset
        fun θ hθ => (hcaps θ).2 ⟨_, hθ.choose_spec.2⟩).isCompact)).image
          E.isOpenEmbedding_hat.continuous)).isClosed
  refine ⟨C, fun b => hun b ▸ subset_union_left, hclosed, fun b => ?_, hdiff, hdis, hun,
    fun b k => ⟨?_, fun h => .inr (mem_image_of_mem _ ⟨mem_closedBall_self zero_le_one, k, h, rfl⟩)⟩⟩
  · rw [← hun b, union_sdiff_left, sdiff_eq_left.2 (hdis b).symm]
    exact hclosed _
  · rintro (⟨m, hm, e⟩ | ⟨⟨z, θ⟩, ⟨-, hθ⟩, e⟩)
    · exact absurd ⟨(0, _), ⟨mem_ball_self one_pos, (hcaps _).2 ⟨k, rfl⟩⟩, e.symm⟩ (hball hm)
    · obtain rfl : θ = Circle.exp (π * k / P.num) :=
        congrArg Prod.snd (E.isOpenEmbedding_hat.injective e)
      exact hΘ (b := decide (Odd k)) ⟨k, rfl, rfl⟩ hθ

end CyclicSurgery.Split.DoubledHalves

end
