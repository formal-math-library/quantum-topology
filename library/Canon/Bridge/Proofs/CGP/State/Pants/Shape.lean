/-
The move of space that takes the round pants to themselves before their reflection.
-/
import Canon.Bridge.Proofs.CGP.State.Pants.Lift
import Canon.Bridge.Proofs.CGP.State.Pants.Track
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsSlice

/-!
# The move of the pants

The turns in the three shells followed by the lift of the first axis form one positive
diffeomorphism of space. It keeps the region of the round pants, is the move of the spheres on
its three faces, raises the first axis inside the region into the open upper half of the plane
`y = 0`, fixes the vertical rays above and below the centres and moves nothing high inside, where
the coupon and the bends of the pants are.

## Main definitions

* `CGP.PantsMoves.IsPantsMove F`: what is used of the move.

## Main results

* `CGP.PantsMoves.exists_pantsMove`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace CGP.PantsMoves

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Canon.RoundPants (region leftCentre rightCentre axisMirror)

/-- The south pole of every sphere about the origin stays in the family. -/
theorem turnFamily_bottom (t : ℝ) : turnFamily t !₂[0, 0, -1] = !₂[0, 0, -1] := by
  have hv : ∀ a : ℝ, verticalScale a (!₂[0, 0, -1] : E3) = a • !₂[0, 0, -1] := fun a ↦ by
    ext i
    fin_cases i <;> simp [verticalScale]
  have hn : ‖(!₂[0, 0, -1] : E3)‖ = 1 := SphereAdaptor.norm_eq_one_iff.2 (by simp)
  have hm : axisMirror (!₂[0, 0, -1] : E3) = !₂[0, 0, -1] := by
    ext i
    fin_cases i <;> simp [axisMirror]
  have hr : ∀ θ, Canon.rotateVertical θ (!₂[0, 0, -1] : E3) = !₂[0, 0, -1] := fun θ ↦ by
    ext i
    fin_cases i <;> simp [Canon.rotateVertical]
  rw [turnFamily_apply, hv, norm_smul, hn, mul_one, Real.norm_of_nonneg (stretchFactor_pos t).le,
    smul_smul, inv_mul_cancel₀ (stretchFactor_pos t).ne']
  simp only [one_smul, hm, hr, SphereAdaptor.spaceTurn_bottom]

theorem sphereBump_pos {ρ w : ℝ} (hw : 0 < w) (hρ : w < ρ) {s : ℝ} (hs : |s - ρ| < w) :
    0 < sphereBump ρ w (s ^ 2) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  refine mul_pos (smoothTransition.pos_of_pos ?_) (smoothTransition.pos_of_pos ?_) <;>
    refine div_pos ?_ ?_ <;> nlinarith

theorem seenFromLeft_id : SeenFromLeft (-EuclideanSpace.single 0 1) (-EuclideanSpace.single 1 1) :=
  ⟨by simp, Or.inl (by simp)⟩

theorem seenFromLeft_id_vertical :
    SeenFromLeft (EuclideanSpace.single 2 1) (-EuclideanSpace.single 1 1) :=
  ⟨by simp, Or.inl (by simp)⟩


/-- The two facts about norms that separate the three shells. -/
private theorem norm_bounds {p c : E3} (hc : ‖c‖ = 2) :
    ‖p‖ ≤ ‖p - c‖ + 2 ∧ ‖p - c‖ ≥ ‖p‖ - 2 := by
  constructor <;> linarith [norm_le_insert' p c, norm_sub_norm_le p c]

private theorem norm_sq_three (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

private theorem norm_sub_centre_sq (p : E3) (a : ℝ) :
    ‖p - !₂[a, 0, 0]‖ ^ 2 = (p 0 - a) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [norm_sq_three]
  simp

private theorem mem_region {p : E3} :
    p ∈ region ↔ ‖p‖ ≤ 4 ∧ 1 ≤ ‖p - !₂[-2, 0, 0]‖ ∧ 1 ≤ ‖p - !₂[2, 0, 0]‖ := by
  simp [region, leftCentre, rightCentre, dist_eq_norm]

private theorem mem_region_of_tube {p : E3} (h : p 1 ^ 2 + p 2 ^ 2 ≤ 2 / 5) (hx : p 0 ∈ liftSet) :
    p ∈ region := by
  refine mem_region.2 ⟨?_, ?_, ?_⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [norm_sq_three]
    rcases hx with e | ⟨-, e⟩ <;> nlinarith
  all_goals
    refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
    rw [norm_sub_centre_sq]
    rcases hx with e | ⟨e, e'⟩ <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]



/-- What is used of the turns in the three shells. -/
private structure IsTurn (Φ : E3 → E3) : Prop where
  near : ∀ c : E3, c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0] → ∀ p : E3, ‖p - c‖ ≤ 3 / 2 →
    Φ p = Canon.shellMove c turnFamily (sphereBump 1 (3 / 10)) p
  far : ∀ p : E3, 7 / 2 ≤ ‖p‖ →
    Φ p = Canon.shellMove 0 turnFamily (sphereBump 4 (3 / 10)) p
  idle : ∀ p : E3, 13 / 10 ≤ ‖p - !₂[-2, 0, 0]‖ → 13 / 10 ≤ ‖p - !₂[2, 0, 0]‖ →
    ‖p‖ ≤ 37 / 10 → Φ p = p

/-- What is used of the lift. -/
private structure IsLift (Λ : E3 → E3) (g : E3 → ℝ) : Prop where
  eq : ∀ p, Λ p = p + g p • EuclideanSpace.single 2 1
  smooth : ContDiff ℝ ∞ g
  bounds : ∀ p, 0 ≤ g p ∧ g p ≤ 1 / 20
  zero : ∀ p : E3, ¬(p 1 ^ 2 + p 2 ^ 2 < 1 / 4 ∧ p 0 ∈ liftSet) → g p = 0
  pos : ∀ p : E3, p 1 = 0 → p 2 = 0 → p 0 ∈ liftSet → 0 < g p
  slope : ∀ p, |fderiv ℝ g p (EuclideanSpace.single 2 1)| ≤ 1 / 2

/-- A positive diffeomorphism of space that keeps the region of the round pants, is the move of the
spheres near its three faces, lifts the first axis into the upper half of the plane, keeps the
ribbons along it and above the centres seen from the left, and fixes what is high inside and a
tree below that joins the three south poles. -/
structure IsPantsMove (F : E3 ≃ₘ[ℝ] E3) : Prop where
  positive :
    Canon.IsOrientationPreserving (Canon.standardOrientation 3) (Canon.standardOrientation 3) F
  image_region : F '' region = region
  apply_small : ∀ c : E3, c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0] → ∀ s : ℝ, |s - 1| ≤ 1 / 20 →
    ∀ u : E3, ‖u‖ = 1 → F (c + s • u) = c + s • turnFamily 1 u
  apply_large : ∀ s : ℝ, |s - 4| ≤ 1 / 20 → ∀ u : E3, ‖u‖ = 1 →
    F (s • u) = s • turnFamily 1 u
  apply_high : ∀ p : E3, 13 / 10 < p 2 → ‖p‖ < 37 / 10 → F p = p
  axis : ∀ x : ℝ, |x| ≤ 4 → 1 ≤ |x + 2| → 1 ≤ |x - 2| →
    F (x • EuclideanSpace.single 0 1) 1 = 0 ∧ 0 < F (x • EuclideanSpace.single 0 1) 2 ∧
      SeenFromLeft (-fderiv ℝ F (x • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
        (-fderiv ℝ F (x • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1))
  above : ∀ c : E3, c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0] → ∀ d ∈ Ico (1 : ℝ) (3 / 2),
    F (c + d • EuclideanSpace.single 2 1) = c + d • EuclideanSpace.single 2 1 ∧
      fderiv ℝ F (c + d • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
        EuclideanSpace.single 2 1 ∧
      SeenFromLeft (EuclideanSpace.single 2 1)
        (-fderiv ℝ F (c + d • EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1))
  vertical : ∀ d ∈ Icc (2 : ℝ) 4,
    F (d • EuclideanSpace.single 2 1) = d • EuclideanSpace.single 2 1 ∧
      fderiv ℝ F (d • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
        EuclideanSpace.single 2 1 ∧
      SeenFromLeft (EuclideanSpace.single 2 1)
        (-fderiv ℝ F (d • EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1))
  below : ∀ c : E3, c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0] → ∀ d ∈ Icc (1 : ℝ) 2,
    F (c + d • !₂[0, 0, -1]) = c + d • !₂[0, 0, -1]
  below_middle : ∀ x ∈ Icc (-2 : ℝ) 2, F !₂[x, 0, -2] = !₂[x, 0, -2]
  below_large : ∀ d ∈ Icc (2 : ℝ) 4, F (d • !₂[0, 0, -1]) = d • !₂[0, 0, -1]

private theorem norm_centre {c : E3} (hc : c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) : ‖c‖ = 2 := by
  rcases hc with rfl | rfl <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

private theorem four_le_norm_sub (p : E3) : 4 ≤ ‖p - !₂[-2, 0, 0]‖ + ‖p - !₂[2, 0, 0]‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (!₂[-2, 0, 0] : E3) p !₂[2, 0, 0]
  rw [norm_sub_rev (!₂[-2, 0, 0] : E3) p, show ‖(!₂[-2, 0, 0] : E3) - !₂[2, 0, 0]‖ = 4 by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
    rw [show (16 : ℝ) = 4 * 4 by norm_num, Real.sqrt_mul_self (by norm_num)]] at h
  exact h

private theorem norm_smul_single (i : Fin 3) (x : ℝ) :
    ‖x • (EuclideanSpace.single i 1 : E3)‖ = |x| := by simp [norm_smul]

private theorem norm_smul_first_sub (x a : ℝ) :
    ‖x • (EuclideanSpace.single 0 1 : E3) - !₂[a, 0, 0]‖ = |x - a| := by
  rw [show x • (EuclideanSpace.single 0 1 : E3) - !₂[a, 0, 0] =
      (x - a) • EuclideanSpace.single 0 1 by
    ext i; fin_cases i <;> simp, norm_smul_single]

private theorem norm_smul_bottom (d : ℝ) : ‖d • (!₂[0, 0, -1] : E3)‖ = |d| := by
  rw [norm_smul, show ‖(!₂[0, 0, -1] : E3)‖ = 1 from SphereAdaptor.norm_eq_one_iff.2 (by simp),
    mul_one, Real.norm_eq_abs]

private theorem contDiff_shell (c : E3) {ρ w : ℝ} (hw : 0 < w) (hρ : w < ρ) :
    ContDiff ℝ ∞ (Canon.shellMove c turnFamily (sphereBump ρ w)) :=
  Canon.contDiff_shellMove turnFamily_zero contDiffAt_turnFamily contDiff_sphereBump
    ((eventually_le_nhds (pow_pos (sub_pos.2 hρ) 2)).mono fun _ ↦ sphereBump_of_le hw hρ)

variable {Φ Λ : E3 → E3} {g : E3 → ℝ}

private theorem IsTurn.eventually_near (hT : IsTurn Φ) {c p : E3}
    (hc : c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) (hp : ‖p - c‖ < 3 / 2) :
    Φ =ᶠ[𝓝 p] Canon.shellMove c turnFamily (sphereBump 1 (3 / 10)) :=
  ((continuous_id.sub continuous_const).norm.continuousAt.eventually
    (eventually_lt_nhds hp)).mono fun q hq ↦ hT.near c hc q hq.le

private theorem IsTurn.eventually_far (hT : IsTurn Φ) {p : E3} (hp : 7 / 2 < ‖p‖) :
    Φ =ᶠ[𝓝 p] Canon.shellMove 0 turnFamily (sphereBump 4 (3 / 10)) :=
  (continuous_norm.continuousAt.eventually (eventually_gt_nhds hp)).mono fun q hq ↦ hT.far q hq.le

private theorem IsTurn.eventually_idle (hT : IsTurn Φ) {p : E3}
    (a : 13 / 10 < ‖p - !₂[-2, 0, 0]‖) (b : 13 / 10 < ‖p - !₂[2, 0, 0]‖) (c : ‖p‖ < 37 / 10) :
    Φ =ᶠ[𝓝 p] id := by
  filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually
    (eventually_gt_nhds a), (continuous_id.sub continuous_const).norm.continuousAt.eventually
    (eventually_gt_nhds b), continuous_norm.continuousAt.eventually (eventually_lt_nhds c)]
    with q h1 h2 h3 using hT.idle q h1.le h2.le h3.le

private theorem IsTurn.mem_region_iff (hT : IsTurn Φ) (p : E3) :
    Φ p ∈ region ↔ p ∈ region := by

  by_cases hp : ‖p‖ < 7 / 2
  · by_cases hc : ∃ c, (c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) ∧ ‖p - c‖ ≤ 3 / 2
    · obtain ⟨c, hc, hpc⟩ := hc
      have hn : ‖Φ p - c‖ = ‖p - c‖ := by
        rw [hT.near c hc p hpc, Canon.norm_shellMove_sub norm_turnFamily]
      have a := norm_bounds (p := p) (norm_centre hc)
      have b := norm_bounds (p := Φ p) (norm_centre hc)
      rw [mem_region, mem_region]
      have s := four_le_norm_sub p
      have s' := four_le_norm_sub (Φ p)
      rcases hc with rfl | rfl <;> constructor <;> rintro ⟨h1, h2, h3⟩ <;>
        refine ⟨?_, ?_, ?_⟩ <;> linarith [a.1, b.1]
    · push Not at hc
      rw [hT.idle p (by linarith [hc _ (Or.inl rfl)]) (by linarith [hc _ (Or.inr rfl)])
        (by linarith)]
  · rw [not_lt] at hp
    have hn : ‖Φ p‖ = ‖p‖ := by
      have := Canon.norm_shellMove_sub (c := (0 : E3)) (f := sphereBump 4 (3 / 10))
        norm_turnFamily p
      rw [← hT.far p hp, sub_zero, sub_zero] at this
      exact this
    rw [mem_region, mem_region, hn]
    have := (norm_bounds (p := p) (norm_centre (Or.inl rfl))).2
    have := (norm_bounds (p := p) (norm_centre (Or.inr rfl))).2
    have := (norm_bounds (p := Φ p) (norm_centre (Or.inl rfl))).2
    have := (norm_bounds (p := Φ p) (norm_centre (Or.inr rfl))).2
    constructor <;> rintro ⟨h1, -, -⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> linarith

private theorem IsLift.apply_of_far (hK : IsLift Λ g) (p : E3) (hp : 1 / 4 ≤ p 1 ^ 2 + p 2 ^ 2) :
    Λ p = p := by
  rw [hK.eq, hK.zero p fun h ↦ by linarith [h.1], zero_smul, add_zero]

private theorem IsLift.mem_region_iff (hK : IsLift Λ g) (p : E3) :
    Λ p ∈ region ↔ p ∈ region := by
  by_cases hp : p 1 ^ 2 + p 2 ^ 2 < 1 / 4 ∧ p 0 ∈ liftSet
  · refine iff_of_true (mem_region_of_tube ?_ ?_) (mem_region_of_tube (by linarith [hp.1]) hp.2)
    · obtain ⟨h0, h1⟩ := hK.bounds p
      simp [hK.eq]
      have hz : p 2 ≤ 1 / 2 := by nlinarith [hp.1, sq_nonneg (p 1)]
      nlinarith [hp.1, mul_le_mul_of_nonneg_right hz h0]
    · simpa [hK.eq] using hp.2
  · rw [hK.eq, hK.zero p hp, zero_smul, add_zero]

/-- On the plane the lift keeps ribbons seen from the left. -/
private theorem IsLift.seenFromLeft (hK : IsLift Λ g) {q T ν : E3} (h : SeenFromLeft T ν) :
    SeenFromLeft (T + fderiv ℝ g q T • EuclideanSpace.single 2 1)
      (ν + fderiv ℝ g q ν • EuclideanSpace.single 2 1) := by
  obtain ⟨hT, hν⟩ := h
  refine ⟨by simp [hT], hν.imp (fun h ↦ by simpa using h) fun ⟨h1, h2⟩ ↦ ⟨by simp [h1], ?_⟩⟩
  have hsplit : ∀ v : E3, v 1 = 0 → fderiv ℝ g q v =
      v 0 * fderiv ℝ g q (EuclideanSpace.single 0 1) +
        v 2 * fderiv ℝ g q (EuclideanSpace.single 2 1) := fun v hv ↦ by
    conv_lhs => rw [show v = v 0 • EuclideanSpace.single 0 1 + v 2 • EuclideanSpace.single 2 1 by
      ext i; fin_cases i <;> simp [hv]]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hpos : 0 < 1 + fderiv ℝ g q (EuclideanSpace.single 2 1) := by
    linarith [(abs_le.1 (hK.slope q)).1]
  simp [hsplit T hT, hsplit ν h1]
  nlinarith [mul_pos hpos h2]

variable {F : E3 → E3} (hT : IsTurn Φ) (hK : IsLift Λ g) (hF : ∀ p, F p = Λ (Φ p))
include hT hK hF

omit hT in
private theorem fderiv_move (p : E3) {S : E3 → E3} (hS : ContDiff ℝ ∞ S) (he : Φ =ᶠ[𝓝 p] S)
    (v : E3) : fderiv ℝ F p v =
      fderiv ℝ S p v + fderiv ℝ g (S p) (fderiv ℝ S p v) • EuclideanSpace.single 2 1 := by
  have hSd := ((hS.differentiable (by simp)) p).hasFDerivAt
  have hd : HasFDerivAt (fun q ↦ S q + g (S q) • (EuclideanSpace.single 2 1 : E3))
      (fderiv ℝ S p + ((fderiv ℝ g (S p)).comp (fderiv ℝ S p)).smulRight
        (EuclideanSpace.single 2 1 : E3)) p :=
    hSd.add (((hK.smooth.differentiable (by simp) (S p)).hasFDerivAt.comp p hSd).smul_const _)
  rw [(hd.congr_of_eventuallyEq (he.mono fun q hq ↦ by rw [hF, hK.eq, hq])).fderiv]
  rfl

omit hT in
private theorem fderiv_move_of_far (p : E3) {S : E3 → E3} (hS : ContDiff ℝ ∞ S)
    (he : Φ =ᶠ[𝓝 p] S) (hp : 1 / 4 < S p 1 ^ 2 + S p 2 ^ 2) : fderiv ℝ F p = fderiv ℝ S p := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  have hc : ContinuousAt (fun q ↦ S q 1 ^ 2 + S q 2 ^ 2) p := by
    have := hS.continuous
    fun_prop
  filter_upwards [he, hc.eventually (eventually_gt_nhds hp)] with q hq hq'
  rw [hF, hq, hK.apply_of_far _ hq'.le]

private theorem move_small (c : E3) (hc : c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) (s : ℝ)
    (hs : |s - 1| ≤ 1 / 20) (u : E3) (hu : ‖u‖ = 1) :
    F (c + s • u) = c + s • turnFamily 1 u := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  have hs0 : 0 < s := by linarith
  have hn : ‖c + s • u - c‖ = s := by
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg hs0.le]
  have hn' : ‖c + s • turnFamily 1 u - c‖ = s := by
    rw [add_sub_cancel_left, norm_smul, norm_turnFamily, hu, mul_one,
      Real.norm_of_nonneg hs0.le]
  rw [hF, hT.near c hc _ (by rw [hn]; linarith), Canon.shellMove_add, norm_smul, hu, mul_one,
    Real.norm_of_nonneg hs0.le, sphereBump_sq_of_abs_sub_le (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩), turnFamily_smul hs0, hK.eq, hK.zero, zero_smul, add_zero]
  rintro ⟨hq, hx⟩
  have hsq : s ^ 2 ≤ (21 / 20) ^ 2 := pow_le_pow_left₀ hs0.le (by linarith) 2
  rcases hc with rfl | rfl <;>
    · have := norm_sub_centre_sq (_ + s • turnFamily 1 u) _ |>.symm.trans (congrArg (· ^ 2) hn')
      rcases hx with e | ⟨e, e'⟩ <;> simp at this e hq ⊢ <;> nlinarith

private theorem move_large (s : ℝ) (hs : |s - 4| ≤ 1 / 20) (u : E3) (hu : ‖u‖ = 1) :
    F (s • u) = s • turnFamily 1 u := by
  obtain ⟨hs₁, hs₂⟩ := abs_le.1 hs
  have hs0 : 0 < s := by linarith
  have hn : ‖s • u‖ = s := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs0.le]
  have hn' : ‖s • turnFamily 1 u‖ = s := by
    rw [norm_smul, norm_turnFamily, hu, mul_one, Real.norm_of_nonneg hs0.le]
  rw [hF, hT.far _ (by rw [hn]; linarith), ← zero_add (s • u), Canon.shellMove_add, hn,
    sphereBump_sq_of_abs_sub_le (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩), turnFamily_smul hs0, zero_add, hK.eq, hK.zero, zero_smul,
    add_zero]
  rintro ⟨hq, hx⟩
  have := norm_sq_three (s • turnFamily 1 u)
  rw [hn'] at this
  have hsq : (79 / 20) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  rcases hx with e | ⟨e, e'⟩ <;> nlinarith

private theorem move_high (p : E3) (hz : 13 / 10 < p 2) (hn : ‖p‖ < 37 / 10) : F p = p := by
  have hd : ∀ a : ℝ, 13 / 10 ≤ ‖p - !₂[a, 0, 0]‖ := fun a ↦ by
    refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_centre_sq]
    nlinarith [sq_nonneg (p 0 - a), sq_nonneg (p 1)]
  rw [hF, hT.idle p (hd _) (hd _) hn.le, hK.apply_of_far]
  nlinarith [sq_nonneg (p 1)]

private theorem move_axis (x : ℝ) (hx : |x| ≤ 4) (hx₁ : 1 ≤ |x + 2|) (hx₂ : 1 ≤ |x - 2|) :
    F (x • EuclideanSpace.single 0 1) 1 = 0 ∧ 0 < F (x • EuclideanSpace.single 0 1) 2 ∧
      SeenFromLeft (-fderiv ℝ F (x • EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1))
        (-fderiv ℝ F (x • EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) := by
  set e₀ : E3 := EuclideanSpace.single 0 1
  set p : E3 := x • e₀ with hp
  have hp1 : p 1 = 0 := by simp [p, e₀]
  have main : ∀ (c : E3) (f : ℝ → ℝ) (d : ℝ), ContDiff ℝ ∞ f → c 1 = 0 → c 2 = 0 → d ≠ 0 →
      c + d • e₀ = p → ContDiff ℝ ∞ (Canon.shellMove c turnFamily f) →
      Φ =ᶠ[𝓝 p] Canon.shellMove c turnFamily f → (0 < f (d ^ 2) ∨ (Φ p = p ∧ x ∈ liftSet)) →
      F p 1 = 0 ∧ 0 < F p 2 ∧
        SeenFromLeft (-fderiv ℝ F p e₀) (-fderiv ℝ F p (EuclideanSpace.single 1 1)) := by
    intro c f d hf hc₁ hc₂ hd hcd hS he hpos
    obtain ⟨h1, h2, h3, h4⟩ := seenFromLeft_axis hf hc₁ hc₂ hd
    rw [hcd] at h1 h2 h3 h4
    have hv : Φ p = Canon.shellMove c turnFamily f p := he.self_of_nhds
    refine ⟨by simp [hF, hK.eq, hv, h1], ?_, ?_⟩
    · simp [hF, hK.eq, hv]
      rcases hpos with h | ⟨h, hl⟩
      · linarith [h3 h, (hK.bounds (Canon.shellMove c turnFamily f p)).1]
      · rw [hv] at h
        rw [h]
        simp [p, e₀]
        exact hK.pos _ (by simp) (by simp) (by simpa using hl)
    · have := hK.seenFromLeft (q := Canon.shellMove c turnFamily f p) h4
      rw [map_neg, map_neg, neg_smul, neg_smul, ← neg_add, ← neg_add, ← fderiv_move hK hF p hS he,
        ← fderiv_move hK hF p hS he] at this
      exact this
  have hxa : |x| = x ∨ |x| = -x := abs_choice x
  by_cases ho : 7 / 2 < |x|
  · have hx0 : x ≠ 0 := abs_ne_zero.1 (by linarith)
    refine main 0 (sphereBump 4 (3 / 10)) x contDiff_sphereBump (by simp) (by simp) hx0 (zero_add _)
      (contDiff_shell 0 (by norm_num) (by norm_num)) (hT.eventually_far (by rwa [hp, norm_smul_single])) ?_
    by_cases h : 37 / 10 < |x|
    · left
      rw [← sq_abs]
      exact sphereBump_pos (by norm_num) (by norm_num) (abs_lt.2 ⟨by linarith, by linarith⟩)
    · right
      refine ⟨?_, Or.inr ⟨?_, ?_⟩⟩
      · refine hT.idle p ?_ ?_ (by rw [hp, norm_smul_single]; linarith) <;> rw [hp, norm_smul_first_sub] <;>
          rcases hxa with e | e <;> rw [e] at h ho <;>
            linarith [le_abs_self (x - -2), neg_abs_le (x - -2), le_abs_self (x - 2),
              neg_abs_le (x - 2)]
      · rw [← sq_abs x]; exact pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
      · rw [← sq_abs x]; exact pow_lt_pow_left₀ (by linarith) (abs_nonneg _) two_ne_zero
  rw [not_lt] at ho
  have side : ∀ a : ℝ, a = -2 ∨ a = 2 → |x - a| < 3 / 2 → 1 ≤ |x - a| →
      F p 1 = 0 ∧ 0 < F p 2 ∧
        SeenFromLeft (-fderiv ℝ F p e₀) (-fderiv ℝ F p (EuclideanSpace.single 1 1)) := by
    intro a ha hlt hge
    have hc : (!₂[a, 0, 0] : E3) = !₂[-2, 0, 0] ∨ (!₂[a, 0, 0] : E3) = !₂[2, 0, 0] := by
      rcases ha with rfl | rfl <;> simp
    refine main !₂[a, 0, 0] (sphereBump 1 (3 / 10)) (x - a) contDiff_sphereBump (by simp) (by simp)
      (abs_ne_zero.1 (by linarith)) ?_ (contDiff_shell _ (by norm_num) (by norm_num))
      (hT.eventually_near hc (by rwa [hp, norm_smul_first_sub])) ?_
    · ext i; fin_cases i <;> simp [p, e₀]
    by_cases h : |x - a| < 13 / 10
    · left
      rw [← sq_abs]
      exact sphereBump_pos (by norm_num) (by norm_num) (abs_lt.2 ⟨by linarith, by linarith⟩)
    · right
      rw [not_lt] at h
      have hother : 13 / 10 ≤ |x - -a| := by
        rcases ha with rfl | rfl <;>
          linarith [abs_sub_le (-2 : ℝ) x 2, abs_sub_comm x (-2), abs_sub_comm x 2,
            show |(-2 : ℝ) - 2| = 4 by norm_num]
      refine ⟨hT.idle p ?_ ?_ (by rw [hp, norm_smul_single]; linarith), ?_⟩
      · rw [hp, norm_smul_first_sub]; rcases ha with rfl | rfl <;> simp at hother h ⊢ <;> assumption
      · rw [hp, norm_smul_first_sub]; rcases ha with rfl | rfl <;> simp at hother h ⊢ <;> assumption
      · obtain ⟨l₁, l₂⟩ := abs_lt.1 hlt
        rcases ha with rfl | rfl <;> rcases le_abs.1 h with e | e <;>
          first
            | exact Or.inl (by nlinarith)
            | exact Or.inr ⟨by nlinarith, by nlinarith⟩
  by_cases hl₁ : |x + 2| < 3 / 2
  · exact side (-2) (Or.inl rfl) (by simpa using hl₁) (by simpa using hx₁)
  by_cases hr₁ : |x - 2| < 3 / 2
  · exact side 2 (Or.inr rfl) hr₁ hx₂
  rw [not_lt] at hl₁ hr₁
  have he := hT.eventually_idle (p := p) (by rw [hp, norm_smul_first_sub, sub_neg_eq_add]; linarith) (by rw [hp, norm_smul_first_sub]; linarith)
    (by rw [hp, norm_smul_single]; linarith)
  refine ⟨?_, ?_, ?_⟩
  · simp [hF, hK.eq, he.self_of_nhds, p, e₀]
  · simp [hF, hK.eq, he.self_of_nhds, p, e₀]
    refine hK.pos _ (by simp) (by simp) ?_
    simp
    rcases le_abs.1 hl₁ with a | a <;> rcases le_abs.1 hr₁ with b | b <;>
      first
        | exact Or.inl (by nlinarith)
        | exact Or.inr ⟨by nlinarith [abs_le.1 ho], by nlinarith [abs_le.1 ho]⟩
  · have := hK.seenFromLeft (q := p) seenFromLeft_id
    rw [map_neg, map_neg, neg_smul, neg_smul, ← neg_add, ← neg_add] at this
    rw [fderiv_move hK hF p contDiff_id he, fderiv_move hK hF p contDiff_id he]
    simpa [fderiv_id] using this

private theorem move_above (c : E3) (hc : c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) (d : ℝ)
    (hd : d ∈ Ico (1 : ℝ) (3 / 2)) :
    F (c + d • EuclideanSpace.single 2 1) = c + d • EuclideanSpace.single 2 1 ∧
      fderiv ℝ F (c + d • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
        EuclideanSpace.single 2 1 ∧
      SeenFromLeft (EuclideanSpace.single 2 1)
        (-fderiv ℝ F (c + d • EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)) := by
  set p := c + d • (EuclideanSpace.single 2 1 : E3) with hp
  have hd0 : 0 < d := by linarith [hd.1]
  have hn : ‖p - c‖ = d := by rw [hp, add_sub_cancel_left, norm_smul_single, abs_of_pos hd0]
  have hc2 : c 2 = 0 := by rcases hc with rfl | rfl <;> simp
  have he := hT.eventually_near hc (by rw [hn]; exact hd.2)
  obtain ⟨hv, hs⟩ := seenFromLeft_vertical (c := c) contDiff_sphereBump hd0
  have hS := contDiff_shell c (show (0 : ℝ) < 3 / 10 by norm_num) (show (3 / 10 : ℝ) < 1 by norm_num)
  have hq : 1 / 4 < p 1 ^ 2 + p 2 ^ 2 := by
    simp [p, hc2]
    nlinarith [hd.1, sq_nonneg (c 1)]
  have hD := fderiv_move_of_far hK hF p hS he (by rw [hv]; exact hq)
  refine ⟨?_, ?_, by rw [hD]; exact hs⟩
  · rw [hF, he.self_of_nhds, hv, hK.apply_of_far _ hq.le]
  · rw [hD]
    refine ((hS.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq d
      (show HasDerivAt (fun u : ℝ ↦ c + u • (EuclideanSpace.single 2 1 : E3))
          (EuclideanSpace.single 2 1) d by
        simpa using ((hasDerivAt_id d).smul_const
          (EuclideanSpace.single 2 1 : E3)).const_add c) rfl).unique ?_
    refine (show HasDerivAt (fun u : ℝ ↦ c + u • (EuclideanSpace.single 2 1 : E3))
      (EuclideanSpace.single 2 1) d by
        simpa using ((hasDerivAt_id d).smul_const
          (EuclideanSpace.single 2 1 : E3)).const_add c).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hd0] with u hu
    exact (seenFromLeft_vertical (c := c) contDiff_sphereBump hu).1

private theorem move_vertical (d : ℝ) (hd : d ∈ Icc (2 : ℝ) 4) :
    F (d • EuclideanSpace.single 2 1) = d • EuclideanSpace.single 2 1 ∧
      fderiv ℝ F (d • EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) =
        EuclideanSpace.single 2 1 ∧
      SeenFromLeft (EuclideanSpace.single 2 1)
        (-fderiv ℝ F (d • EuclideanSpace.single 2 1) (EuclideanSpace.single 1 1)) := by
  set p := d • (EuclideanSpace.single 2 1 : E3) with hp
  have hd0 : 0 < d := by linarith [hd.1]
  have hn : ‖p‖ = d := by rw [hp, norm_smul_single, abs_of_pos hd0]
  have hq : 1 / 4 < p 1 ^ 2 + p 2 ^ 2 := by
    simp [p]
    nlinarith [hd.1]
  by_cases ho : 7 / 2 < d
  · have he := hT.eventually_far (by rwa [hn])
    obtain ⟨hv, hs⟩ := seenFromLeft_vertical (c := (0 : E3)) contDiff_sphereBump hd0
    rw [zero_add] at hv hs
    have hS := contDiff_shell 0 (show (0 : ℝ) < 3 / 10 by norm_num) (show (3 / 10 : ℝ) < 4 by norm_num)
    have hD := fderiv_move_of_far hK hF p hS he (by rw [hv]; exact hq)
    refine ⟨by rw [hF, he.self_of_nhds, hv, hK.apply_of_far _ hq.le], ?_, by rw [hD]; exact hs⟩
    rw [hD]
    refine ((hS.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq d
      (by simpa using (hasDerivAt_id d).smul_const (EuclideanSpace.single 2 1 : E3)) rfl).unique ?_
    refine (show HasDerivAt (fun u : ℝ ↦ u • (EuclideanSpace.single 2 1 : E3))
      (EuclideanSpace.single 2 1) d by
        simpa using (hasDerivAt_id d).smul_const
          (EuclideanSpace.single 2 1 : E3)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hd0] with u hu
    simpa using (seenFromLeft_vertical (c := (0 : E3)) contDiff_sphereBump hu).1
  · rw [not_lt] at ho
    have hdist : ∀ a : ℝ, 13 / 10 < ‖p - !₂[a, 0, 0]‖ := fun a ↦ by
      refine (pow_lt_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
      rw [norm_sub_centre_sq]
      simp [p]
      nlinarith [hd.1]
    have he := hT.eventually_idle (hdist _) (hdist _) (by rw [hn]; linarith)
    have hD := fderiv_move_of_far hK hF p contDiff_id he hq
    refine ⟨by rw [hF, he.self_of_nhds, id, hK.apply_of_far _ hq.le], by rw [hD]; simp [fderiv_id], ?_⟩
    rw [hD]
    simpa [fderiv_id] using seenFromLeft_id_vertical

private theorem move_below (c : E3) (hc : c = !₂[-2, 0, 0] ∨ c = !₂[2, 0, 0]) (d : ℝ) (hd : d ∈ Icc (1 : ℝ) 2) :
    F (c + d • !₂[0, 0, -1]) = c + d • !₂[0, 0, -1] := by
  set p := c + d • (!₂[0, 0, -1] : E3) with hp
  have hd0 : 0 < d := by linarith [hd.1]
  have hc2 : c 2 = 0 := by rcases hc with rfl | rfl <;> simp
  rw [hF]
  have hΦp : Φ p = p := by
    by_cases h : d ≤ 3 / 2
    · rw [hT.near c hc p (by rw [hp, add_sub_cancel_left, norm_smul_bottom, abs_of_pos hd0]; exact h), hp,
        Canon.shellMove_add, turnFamily_smul hd0, turnFamily_bottom]
    · rw [not_le] at h
      have hbound : ∀ a : ℝ, 13 / 10 ≤ ‖p - !₂[a, 0, 0]‖ := fun a ↦ by
        refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
        rw [norm_sub_centre_sq]
        simp [p, hc2]
        nlinarith [sq_nonneg (c 0 - a), sq_nonneg (c 1)]
      refine hT.idle p (hbound _) (hbound _) ?_
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
      rw [norm_sq_three]
      rcases hc with rfl | rfl <;> simp [p] <;> nlinarith [hd.2]
  rw [hΦp, hK.apply_of_far]
  simp [p, hc2]
  nlinarith [hd.1, sq_nonneg (c 1)]

private theorem move_below_middle (x : ℝ) (hx : x ∈ Icc (-2 : ℝ) 2) : F !₂[x, 0, -2] = !₂[x, 0, -2] := by
  have hbound : ∀ a : ℝ, 13 / 10 ≤ ‖(!₂[x, 0, -2] : E3) - !₂[a, 0, 0]‖ := fun a ↦ by
    refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_centre_sq]
    simp
    nlinarith [sq_nonneg (x - a)]
  rw [hF, hT.idle _ (hbound _) (hbound _) ?_, hK.apply_of_far _ (by simp; norm_num)]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
  rw [norm_sq_three]
  simp
  nlinarith [hx.1, hx.2]

private theorem move_below_large (d : ℝ) (hd : d ∈ Icc (2 : ℝ) 4) :
    F (d • !₂[0, 0, -1]) = d • !₂[0, 0, -1] := by
  have hd0 : 0 < d := by linarith [hd.1]
  set p := d • (!₂[0, 0, -1] : E3) with hp
  rw [hF]
  have hΦp : Φ p = p := by
    by_cases h : 7 / 2 ≤ d
    · rw [hT.far p (by rwa [hp, norm_smul_bottom, abs_of_pos hd0])]
      conv_lhs => rw [← zero_add p]
      rw [Canon.shellMove_add, zero_add, hp, turnFamily_smul hd0, turnFamily_bottom]
    · rw [not_le] at h
      have hbound : ∀ a : ℝ, 13 / 10 ≤ ‖p - !₂[a, 0, 0]‖ := fun a ↦ by
        refine (pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero).1 ?_
        rw [norm_sub_centre_sq]
        simp [p]
        nlinarith [sq_nonneg a, hd.1]
      exact hT.idle p (hbound _) (hbound _) (by rw [hp, norm_smul_bottom, abs_of_pos hd0]; linarith)
  rw [hΦp, hK.apply_of_far]
  simp [p]
  nlinarith [hd.1]

omit hT hK hF in
/-- **The move of the pants exists.** -/
theorem exists_pantsMove : ∃ F : E3 ≃ₘ[ℝ] E3, IsPantsMove F := by
  obtain ⟨Φ, oΦ, hLR, hO, hfix⟩ := exists_pantsTurn
  obtain ⟨Λ, g, oΛ, hΛ, hgs, hg01, hg0, hgpos, -, hgz⟩ := exists_axisLift
  have hT : IsTurn Φ := ⟨hLR, hO, fun p a b c ↦ hfix p (Or.inr a) (Or.inr b) (Or.inl c)⟩
  have hK : IsLift Λ g := ⟨hΛ, hgs, hg01, hg0, hgpos, hgz⟩
  have hF : ∀ p, (Φ.trans Λ) p = Λ (Φ p) := fun _ ↦ rfl
  refine ⟨Φ.trans Λ, oΛ.comp oΦ (Λ.mdifferentiable (by simp)) (Φ.mdifferentiable (by simp)),
    Subset.antisymm ?_ fun q hq ↦ ⟨(Φ.trans Λ).symm q, ?_, (Φ.trans Λ).apply_symm_apply q⟩,
    move_small hT hK hF, move_large hT hK hF, move_high hT hK hF, move_axis hT hK hF,
    move_above hT hK hF, move_vertical hT hK hF, move_below hT hK hF, move_below_middle hT hK hF,
    move_below_large hT hK hF⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hK.mem_region_iff _).2 ((hT.mem_region_iff _).2 hp)
  · have := hq
    rw [← (Φ.trans Λ).apply_symm_apply q, hF] at this
    exact (hT.mem_region_iff _).1 ((hK.mem_region_iff _).1 this)

end CGP.PantsMoves

end
