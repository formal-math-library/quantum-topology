import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CircleFamily
import Canon.Bridge.Proofs.ShadowStateSum.RowSurgery.Layout

/-!
# The solid tori of the triangles

The piece of a triangle is a disc times a circle.  Its boundary torus is seen in the pictures of
the blocks along the arcs of the component: the segments of the boundary circle of the disc go to
the places along the arcs and the circles to the angles round them.  When the angle turns as often
as the framing says, new coordinates on the piece make it the solid torus that the surgery link
asks for.

## Main definitions

* `Canon.ShadowRow.RowData.IsTorusBoundary`: how the boundary tori lie in the pictures.

## Main results

* `Canon.ShadowRow.RowData.exists_torus`: the solid tori.
-/

noncomputable section

open Set Metric Function Topology
open scoped Real

namespace Canon.ShadowRow

open CraneYetter

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A number of turns on an interval of length one, whole at both ends, is that of a loop of the
circle that is trivial off the interval of a part where it varies. -/
theorem exists_turnLoop {lo hi : ℝ} (hlh : lo ≤ hi) (hhl : hi ≤ lo + 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc lo hi)) (h₀ : f lo = 0) {n : ℤ} (h₁ : f hi = n) :
    ∃ (T : Circle → Circle) (τ : ℝ → ℝ), Continuous T ∧ Continuous τ ∧
      (∀ t, τ (t + 1) = τ t + n) ∧
      (∀ t, T (Circle.exp (2 * π * t)) = Circle.exp (2 * π * τ t)) ∧
      (∀ t ∈ Icc lo hi, T (Circle.exp (2 * π * t)) = Circle.exp (2 * π * f t)) ∧
      ∀ z, z ∉ (fun t => Circle.exp (2 * π * t)) '' Ioo lo hi → T z = 1 := by
  let g : ℝ → ℝ := fun x => f (min (lo + x) hi)
  have hg : ContinuousOn g (Icc 0 1) := hf.comp (by fun_prop) fun x hx =>
    ⟨le_min (by linarith [hx.1]) hlh, min_le_right _ _⟩
  have hg0 : g 0 = 0 := by simp only [g, add_zero, min_eq_left hlh, h₀]
  have hg1 : g 1 = n := by simp only [g, min_eq_right hhl, h₁]
  let τ : ℝ → ℝ := fun t =>
    ((fun x => g x - n * x) ∘ Int.fract) (t - lo) + n * (t - lo)
  have hτ : Continuous τ := by
    have := ContinuousOn.comp_fract'' (f := fun x => g x - (n : ℝ) * x)
      (hg.sub (by fun_prop : Continuous fun x => (n : ℝ) * x).continuousOn)
      (by simp [hg0, hg1])
    exact (this.comp (continuous_id.sub continuous_const)).add (by fun_prop)
  have hper : ∀ t, τ (t + 1) = τ t + n := fun t => by
    simp only [τ, comp_apply, add_sub_right_comm t 1 lo, Int.fract_add_one]
    ring
  have hexp : ∀ t, Circle.exp (2 * π * τ t) =
      Circle.exp (2 * π * g (Int.fract (t - lo))) := fun t => by
    simp only [τ, comp_apply]
    rw [show g (Int.fract (t - lo)) - n * Int.fract (t - lo) + n * (t - lo) =
      g (Int.fract (t - lo)) + ((n * ⌊t - lo⌋ : ℤ) : ℝ) by
        rw [Int.fract]; push_cast; ring, mul_add, Circle.exp_add, exp_turns_intCast, mul_one]
  have hTexp : ∀ t, Circle.exp (2 * π * τ (Complex.arg (Circle.exp (2 * π * t) : ℂ) / (2 * π))) =
      Circle.exp (2 * π * τ t) := fun t => by
    obtain ⟨k, hk⟩ := exists_int_of_exp_turns_eq
      (x := Complex.arg (Circle.exp (2 * π * t) : ℂ) / (2 * π)) (y := t)
      (by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg])
    rw [hexp, hexp, hk, add_sub_right_comm, Int.fract_add_intCast]
  refine ⟨fun z => Circle.exp (2 * π * τ (Complex.arg z / (2 * π))), τ, ?_, hτ, hper, hTexp,
    fun t ht => ?_, fun z hz => ?_⟩
  · have hq : IsQuotientMap Circle.exp :=
      isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
        Circle.exp_surjective
    refine hq.continuous_iff.2 ?_
    have : (fun z : Circle => Circle.exp (2 * π * τ (Complex.arg z / (2 * π)))) ∘ Circle.exp =
        fun v => Circle.exp (2 * π * τ (v / (2 * π))) := funext fun v => by
      simpa [comp_apply, mul_div_cancel₀] using hTexp (v / (2 * π))
    rw [this]
    fun_prop
  · refine (hTexp t).trans ?_
    rw [hexp]
    rcases (show t ≤ lo + 1 from ht.2.trans hhl).eq_or_lt with h | h
    · obtain rfl : t = hi := le_antisymm ht.2 (by linarith)
      rw [show t - lo = 1 by linarith, Int.fract_one, hg0, h₁, exp_turns_intCast]
      simp
    · rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩]
      simp only [g, add_sub_cancel, min_eq_left ht.2]
  · obtain ⟨t, rfl⟩ := exists_exp_turns z
    refine (hTexp t).trans ?_
    rw [hexp]
    have hfr := Int.fract_nonneg (t - lo)
    rcases le_or_gt hi (lo + Int.fract (t - lo)) with h | h
    · simp only [g, min_eq_right h, h₁, exp_turns_intCast]
    · rcases hfr.eq_or_lt with h' | h'
      · rw [← h', hg0]
        simp
      · refine absurd ⟨lo + Int.fract (t - lo), ⟨by linarith, h⟩, ?_⟩ hz
        show Circle.exp (2 * π * (lo + Int.fract (t - lo))) = _
        rw [show lo + Int.fract (t - lo) = t + ((-⌊t - lo⌋ : ℤ) : ℝ) by
          rw [Int.fract]; push_cast; ring, mul_add, Circle.exp_add, exp_turns_intCast, mul_one]

namespace RowData

variable {ν σ τ : Type} (R : RowData ν σ τ) {Y : Type} [TopologicalSpace Y]

/-- How the boundary tori of the pieces of the triangles lie in the pictures: in the coordinates
`chart`, the segment from `lo` to `hi` of the boundary of the disc goes by `place` to the places
along an arc, and the circle over a point to the angles `A` round it, which turn along the boundary
as often as the framing says. -/
structure IsTorusBoundary (picture : ν → Y → SphereThree) (region : ν → Set Y)
    (rim : ν → Fin 10 → Set Y) (angle : ν → Fin 10 → Y → Circle) (chart : τ → ℂ × Circle → Y)
    (lo hi : ν → Fin 10 → ℝ) (place : ν → Fin 10 → ℝ → ℝ) (A : τ → Circle × Circle → Circle) :
    Prop where
  continuousOn_chart : ∀ Δ, ContinuousOn (chart Δ) (closedBall 0 1 ×ˢ univ)
  chart_eq_imp : ∀ Δ Δ', ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
    ∀ p' ∈ closedBall (0 : ℂ) 1 ×ˢ (univ : Set Circle),
      chart Δ p = chart Δ' p' → Δ = Δ' ∧ p = p'
  exists_region : ∀ Δ (z : ℂ) b, ‖z‖ = 1 → ∃ ξ, chart Δ (z, b) ∈ region ξ
  segment : ∀ ξ, ∀ a ∈ R.usedArcs ξ, lo ξ a ≤ hi ξ a ∧ hi ξ a ≤ lo ξ a + 1 ∧
    ContinuousOn (place ξ a) (Icc (lo ξ a) (hi ξ a)) ∧ place ξ a (lo ξ a) ≤ 1 / 4 ∧
    3 / 4 ≤ place ξ a (hi ξ a)
  segment_disjoint : ∀ ξ, ∀ a ∈ R.usedArcs ξ, ∀ η, ∀ b ∈ R.usedArcs η,
    R.arcLabel ξ a = R.arcLabel η b → (ξ, a) ≠ (η, b) →
      Disjoint ((fun t => Circle.exp (2 * π * t)) '' Icc (lo ξ a) (hi ξ a))
        ((fun t => Circle.exp (2 * π * t)) '' Ioo (lo η b) (hi η b))
  chart_region : ∀ ξ Δ (z : ℂ) b, ‖z‖ ≤ 1 → chart Δ (z, b) ∈ region ξ →
    ∃ a ∈ R.usedArcs ξ, R.arcLabel ξ a = Δ ∧ chart Δ (z, b) ∈ rim ξ a ∧
      ∃ t ∈ Icc (lo ξ a) (hi ξ a), z = Circle.exp (2 * π * t) ∧
        angle ξ a (chart Δ (z, b)) = A Δ (Circle.exp (2 * π * t), b) ∧
        ∀ s : ℝ, picture ξ (chart Δ (z, b)) = toSphereThree (ribbonTube ((R.pattern ξ).arcs.arc a)
          (s, (angle ξ a (chart Δ (z, b)) : ℂ))) → place ξ a t = s
  continuous_angle : ∀ Δ, Continuous (A Δ)
  injective_angle : ∀ Δ z, Injective fun b => A Δ (z, b)
  turning : ∀ Δ, ∃ α : ℝ → ℝ, Continuous α ∧
    (∀ t, Circle.exp (2 * π * α t) = A Δ (Circle.exp (2 * π * t), 1)) ∧
    ∀ t, α (t + 1) = α t + R.framing Δ

variable [DecidableEq ν] {picture : ν → Y → SphereThree} {region : ν → Set Y}
  {rim : ν → Fin 10 → Set Y} {angle : ν → Fin 10 → Y → Circle} {chart : τ → ℂ × Circle → Y}
  {lo hi : ν → Fin 10 → ℝ} {place : ν → Fin 10 → ℝ → ℝ} {A : τ → Circle × Circle → Circle}

/-- **The solid tori.** For the angles of the turns of the labels the pieces of the triangles have
coordinates of solid tori whose meridional angle is, at the rims, the angle less that turn. -/
theorem exists_torus
    (h : R.IsTorusBoundary picture region rim angle chart lo hi place A) {θ : τ → ℝ → ℝ}
    (hθ : ∀ Δ, Continuous (θ Δ) ∧ (∀ s ≤ 1 / 4, θ Δ s = 0) ∧
      ∀ s, 3 / 4 ≤ s → θ Δ s = R.framing Δ) :
    ∃ torus : τ → Circle × ℂ → Y,
      (∀ Δ, ContinuousOn (torus Δ) {p | ‖p.2‖ ≤ 1}) ∧
      (∀ Δ Δ', ∀ p ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1}, ∀ p' ∈ {p : Circle × ℂ | ‖p.2‖ ≤ 1},
        torus Δ p = torus Δ' p' → Δ = Δ' ∧ p = p') ∧
      (∀ Δ p, ‖(p : Circle × ℂ).2‖ = 1 → ∃ ξ, torus Δ p ∈ region ξ) ∧
      (∀ ξ Δ p, ‖(p : Circle × ℂ).2‖ ≤ 1 → torus Δ p ∈ region ξ →
        ‖p.2‖ = 1 ∧ ∃ a ∈ R.usedArcs ξ, R.arcLabel ξ a = Δ ∧ torus Δ p ∈ rim ξ a ∧ ∀ s : ℝ,
          picture ξ (torus Δ p) = toSphereThree (ribbonTube ((R.pattern ξ).arcs.arc a)
              (s, (angle ξ a (torus Δ p) : ℂ))) →
            angle ξ a (torus Δ p) = R.turnAlong θ ξ a s * p.1) ∧
      ∀ Δ, torus Δ '' {p | ‖p.2‖ ≤ 1} = chart Δ '' (closedBall 0 1 ×ˢ univ) := by
  classical
  have loop := fun Δ => exists_turnLoop (h.segment _ _ (R.turningArc_spec Δ).1).1
    (h.segment _ _ (R.turningArc_spec Δ).1).2.1
    (f := fun t => θ Δ (place (R.turningArc Δ).1 (R.turningArc Δ).2 t))
    ((hθ Δ).1.comp_continuousOn (h.segment _ _ (R.turningArc_spec Δ).1).2.2.1)
    ((hθ Δ).2.1 _ (h.segment _ _ (R.turningArc_spec Δ).1).2.2.2.1)
    ((hθ Δ).2.2 _ (h.segment _ _ (R.turningArc_spec Δ).1).2.2.2.2)
  choose T u hT hu hup hTu hTf hT1 using loop
  choose α hα hαe hαp using h.turning
  have ext := fun Δ => exists_discExtension (G := fun p => (T Δ p.1)⁻¹ * A Δ p)
    (((hT Δ).comp continuous_fst).inv.mul (h.continuous_angle Δ))
    (fun z => (mul_right_injective (T Δ z)⁻¹).comp (h.injective_angle Δ z))
    (φ := fun t => α Δ t - u Δ t) ((hα Δ).sub (hu Δ))
    (fun t => by
      show _ = (T Δ (Circle.exp (2 * π * t)))⁻¹ * A Δ (Circle.exp (2 * π * t), 1)
      rw [hTu, ← hαe, mul_sub, Circle.exp_sub, div_eq_inv_mul])
    (fun t => by simp only [hαp, hup]; ring)
  choose F hF hFb hFG using ext
  let back : τ → ℂ → Circle → Circle := fun Δ z => invFun fun b => F Δ (z, b)
  have hback : ∀ Δ z, ‖z‖ ≤ 1 → ∀ c, F Δ (z, back Δ z c) = c := fun Δ z hz c =>
    rightInverse_invFun (hFb Δ z (mem_closedBall_zero_iff.2 hz)).2 c
  have hback' : ∀ Δ z, ‖z‖ ≤ 1 → ∀ b, back Δ z (F Δ (z, b)) = b := fun Δ z hz b =>
    leftInverse_invFun (hFb Δ z (mem_closedBall_zero_iff.2 hz)).1 b
  refine ⟨fun Δ p => chart Δ (p.2, back Δ p.2 p.1), fun Δ => ?_, fun Δ Δ' p hp p' hp' e => ?_,
    fun Δ p hp => h.exists_region Δ _ _ hp, fun ξ Δ p hp hmem => ?_, fun Δ => ?_⟩
  · have himage : (fun q : ℂ × Circle => (F Δ q, q.1)) '' (closedBall 0 1 ×ˢ univ) =
        {p : Circle × ℂ | ‖p.2‖ ≤ 1} := by
      refine Subset.antisymm (image_subset_iff.2 fun q hq => mem_closedBall_zero_iff.1 hq.1)
        fun p hp => ?_
      exact ⟨(p.2, back Δ p.2 p.1), ⟨mem_closedBall_zero_iff.2 hp, trivial⟩,
        Prod.ext (hback Δ p.2 hp p.1) rfl⟩
    rw [← himage]
    refine continuousOn_image_of_isCompact ((isCompact_closedBall _ _).prod isCompact_univ)
      ((hF Δ).prodMk continuous_fst.continuousOn) ((h.continuousOn_chart Δ).congr fun q hq => ?_)
    show chart Δ (q.1, back Δ q.1 (F Δ (q.1, q.2))) = _
    rw [hback' Δ q.1 (mem_closedBall_zero_iff.1 hq.1)]
  · obtain ⟨rfl, e'⟩ := h.chart_eq_imp Δ Δ' (p.2, _) ⟨mem_closedBall_zero_iff.2 hp, trivial⟩
      (p'.2, _) ⟨mem_closedBall_zero_iff.2 hp', trivial⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e'
    refine ⟨rfl, Prod.ext ?_ e₁⟩
    rw [← hback Δ p.2 hp p.1, e₂, e₁, hback Δ p'.2 hp' p'.1]
  · obtain ⟨a, ha, hlab, hrim, t, ht, hz, hang, hpl⟩ := h.chart_region ξ Δ _ _ hp hmem
    refine ⟨by rw [hz, Circle.norm_coe], a, ha, hlab, hrim, fun s hs => ?_⟩
    have hc := hback Δ p.2 hp p.1
    rw [hz, hFG, ← hz] at hc
    rw [hang, show A Δ _ = T Δ (Circle.exp (2 * π * t)) * p.1 from inv_mul_eq_iff_eq_mul.1 hc]
    congr 1
    -- the loop at the place is the turn
    obtain ⟨hspec, -⟩ := R.turningArc_spec Δ
    by_cases hturn : R.turningArc Δ = (ξ, a)
    · have hT' := hTf Δ t (by rw [hturn]; exact ht)
      rw [hT', hturn, turnAlong, hlab, if_pos hturn, hpl s hs]
    · rw [turnAlong, hlab, if_neg hturn]
      exact hT1 Δ _ (disjoint_left.1 (h.segment_disjoint ξ a ha _ _ hspec
        (hlab.trans (R.turningArc_spec Δ).2.symm) (Ne.symm hturn)) ⟨t, ht, rfl⟩)
  · refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_) ?_
    · exact mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 hp, trivial⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(F Δ q, q.1), mem_closedBall_zero_iff.1 hq.1, ?_⟩
      show chart Δ (q.1, back Δ q.1 (F Δ (q.1, q.2))) = _
      rw [hback' Δ q.1 (mem_closedBall_zero_iff.1 hq.1)]

end RowData

end Canon.ShadowRow

end
