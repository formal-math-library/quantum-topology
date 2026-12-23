/-
The ribbons at a coupon which is shrunk to a point.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.CouponParam
import Canon.Lemmas.DefectTQFT.FRS.Triangulation.ShrunkArc

/-!
# Ribbons at a shrunk coupon

When a coupon is shrunk to a point, one ribbon at its bottom and one at its top become, near this
point, one arc which meets each horizontal line of the coupon at most once.

## Main results

* `DefectTQFT.FRS.Network.IsCouponParam.exists_arc`: the arc.
-/

open CategoryTheory Set Filter
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network.IsCouponParam

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {c : Fin N.graph.coupons} {x₀ : ℝ} {O : Set (ℝ × ℝ)} {G : ℝ × ℝ → X.carrier}
  (h : N.IsCouponParam c x₀ O G)
include h

/-- An attached ribbon in the slice is near its base a graph over the height. -/
theorem exists_shortStub {r : Fin N.graph.ribbons} {e top : Bool}
    (hl : (r, e) ∈ N.graph.legs c top) (hr : ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).2 = 0) :
    ∃ f : ℝ → ℝ, Continuous f ∧ |f (outward top)| < 1 ∧ ∃ ε > 0,
      ∀ b, b * outward top ∈ Icc 1 (1 + ε) → (f b, b) ∈ O ∧
        ∃ s ∈ Ico (0 : ℝ) (1 / 2), G (f b, b) = (N.strand r (level e - outward e * s)).1 := by
  obtain ⟨x, f, σ, ε, hx, -, hσ1, hε, hf, hfx, hp, -, hb⟩ := h.exists_stub hl
  have ho : outward top * outward top = 1 := by cases top <;> norm_num [outward]
  have hT : ∀ s ∈ Icc (0 : ℝ) 1, level e - outward e * s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    cases e <;> simp [level, outward, hs.1, hs.2]
  -- the later part of the ribbon is away from the base
  set K : Set X.carrier := (fun s => (N.strand r (level e - outward e * s)).1) '' Icc (1 / 2) 1
  have hI : Icc (1 / 2 : ℝ) 1 ⊆ Icc 0 1 := Icc_subset_Icc_left (by norm_num)
  have hK : IsClosed K := (isCompact_Icc.image_of_continuousOn
    ((N.continuousOn_fst_strand r).comp (by fun_prop) fun s hs => hT s (hI hs))).isClosed
  have hO : (f (outward top), outward top) ∈ O := (hb _ (by rw [ho]; exact ⟨le_rfl, by linarith⟩)).1
  have hpK : G (f (outward top), outward top) ∉ K := by
    rintro ⟨s, hs, hse⟩
    rw [hfx, ← hp] at hse
    have h0 : level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc e
    have h1 := (N.strand_injective r r _ (hT s (hI hs)) _ h0
      (Prod.ext hse (by rw [hr _ (hT s (hI hs)), hr _ h0]))).2
    have h2 : outward e * s = 0 := by linarith
    have h3 : outward e ≠ 0 := by cases e <;> norm_num [outward]
    linarith [hs.1, (mul_eq_zero.1 h2).resolve_left h3]
  have hG : ContinuousAt (fun b => G (f b, b)) (outward top) :=
    ContinuousAt.comp (f := fun b => (f b, b))
      (h.smooth.contMDiffAt (h.isOpen.mem_nhds hO)).continuousAt
      (hf.continuous.prodMk continuous_id).continuousAt
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 (hG.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hpK))
  refine ⟨f, hf.continuous, by rw [hfx, abs_lt]; exact hx, min ε (δ / 2),
    lt_min hε (half_pos hδ), fun b hbo => ?_⟩
  obtain ⟨hbO, s, hs, hse⟩ := hb b ⟨hbo.1, hbo.2.trans (by linarith [min_le_left ε (δ / 2)])⟩
  refine ⟨hbO, s, ⟨hs.1, not_le.1 fun hs' => ?_⟩, hse⟩
  have hbn : b ∈ Metric.ball (outward top) δ := by
    have h1 : |b - outward top| = b * outward top - 1 := by
      have h2 : b - outward top = (b * outward top - 1) * outward top := by
        linear_combination -b * ho
      have h3 : |outward top| = 1 := by cases top <;> norm_num [outward]
      rw [h2, abs_mul, h3, mul_one, abs_of_nonneg (by linarith [hbo.1])]
    rw [Metric.mem_ball, Real.dist_eq, h1]
    linarith [hbo.2, min_le_right ε (δ / 2)]
  exact hδs hbn ⟨s, ⟨hs', hs.2.trans hσ1⟩, hse.symm⟩

/-- **The arc at a shrunk coupon.**  The map `S` shrinks the coupon to its centre: in the
coordinates `G` it multiplies points by a factor which vanishes on the coupon and increases outside.
The images of a ribbon `m` at the bottom and a ribbon `t` at the top are there the lower and the
upper part of an arc `γ`. -/
theorem exists_arc {m t : Fin N.graph.ribbons} (hm : (m, true) ∈ N.graph.legs c false)
    (ht : (t, false) ∈ N.graph.legs c true) (hm0 : ∀ s ∈ Icc (0 : ℝ) 1, (N.strand m s).2 = 0)
    (ht0 : ∀ s ∈ Icc (0 : ℝ) 1, (N.strand t s).2 = 0) {w : ℝ → ℝ} {R : ℝ} (hR : 1 < R)
    (hw : ContinuousOn w (Icc 1 R)) (hw1 : w 1 = 1) (hwa : StrictAntiOn w (Icc 1 R))
    {S : X.carrier → X.carrier} (hS : ∀ z, ‖z‖ ≤ R → S (G z) = G ((1 - w ‖z‖) • z)) :
    ∃ δ > 0, ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc (-δ) δ) ∧ γ 0 = 0 ∧
      StrictMonoOn (fun u => (γ u).2) (Icc (-δ) δ) ∧ (∀ u ∈ Icc (-δ) δ, ‖γ u‖ ≤ 1) ∧
      (∀ u ∈ Icc 0 δ, ∃ s ∈ Ico (0 : ℝ) (1 / 2), S (N.strand t s).1 = G (γ u)) ∧
      ∀ u ∈ Icc (-δ) 0, ∃ s ∈ Ioc (1 / 2 : ℝ) 1, S (N.strand m s).1 = G (γ u) := by
  obtain ⟨f, hf, hf1, ε, hε, hfG⟩ := h.exists_shortStub ht ht0
  obtain ⟨g, hg, hg1, ε', hε', hgG⟩ := h.exists_shortStub hm hm0
  obtain ⟨δ, hδ, γ, hγ, hγ0, hγm, hγ1, hγf, hγg⟩ :=
    exists_shrunkArc hR hw hw1 hwa hf hg hf1 hg1 (lt_min hε hε')
  have hδε : δ ≤ ε ∧ δ ≤ ε' := le_min_iff.1 hδ.2
  refine ⟨δ, hδ.1, γ, hγ, hγ0, hγm, hγ1, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨-, s, hs, hse⟩ := hfG (1 + u) (by
      simp only [outward, if_true, mul_one]
      exact ⟨by linarith [hu.1], by linarith [hu.2, hδε.1]⟩)
    obtain ⟨hn, hγu⟩ := hγf u hu
    refine ⟨s, hs, ?_⟩
    rw [hγu, ← hS _ hn, hse]
    simp [level, outward]
  · obtain ⟨-, s, hs, hse⟩ := hgG (-1 + u) (by
      simp only [outward, Bool.false_eq_true, if_false]
      exact ⟨by linarith [hu.2], by linarith [hu.1, hδε.2]⟩)
    obtain ⟨hn, hγu⟩ := hγg u hu
    refine ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    rw [hγu, ← hS _ hn, hse]
    simp [level, outward]

end DefectTQFT.FRS.Network.IsCouponParam

end
