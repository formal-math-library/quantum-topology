/-
The chart in space of the ribbons coloured by the modules `σ` and of the coupon of the pants.
-/
import Canon.Lemmas.CGP.Pants.Chart
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The chart of the three ribbons at the coupon of the pants

In the drawing of the pants from `Ŝ_k ⊔ Ŝ_l` to `Ŝ_{k+l}` the ribbons coloured by `σ^k`, `σ^l`
and `σ^{k+l}` and the coupon form a tree in the plane of second coordinate `1/8` of the cube.
A map of space carries it affinely onto the tree of the figure of the pants and is radial
around the centres of the three spheres near the three ends of the tree.

## Main definitions and results

* `CGP.Pants.sigmaArcL`, `CGP.Pants.sigmaArcR`, `CGP.Pants.sigmaArcT`, `CGP.Pants.sigmaPlaque`:
  the tree; `CGP.Pants.sigmaTree`: its points.
* `CGP.Pants.sigmaSpace`: the map, with its values and derivative along the tree.
* `CGP.Pants.exists_sigmaNhd`: a neighbourhood of the tree on which the map is an
  orientation-preserving embedding into the interior of the region above the height `1/2`.
-/

open scoped ContDiff Topology
open RibbonGraphB Set Filter

noncomputable section

namespace CGP.Pants

/-! ### The tree -/

/-- The ribbon from the bottom face over `(1/4, 1/8)` to the lower base of the coupon. -/
def sigmaArcL (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4 + 3 / 16 * smoothStep (1 / 3) (2 / 3) s, 1 / 8, s / 3)

/-- The ribbon from the bottom face over `(3/4, 1/8)` to the lower base of the coupon. -/
def sigmaArcR (s : ℝ) : ℝ × ℝ × ℝ :=
  (3 / 4 - 3 / 16 * smoothStep (1 / 3) (2 / 3) s, 1 / 8, s / 3)

/-- The ribbon from the upper base of the coupon to the top face over `(1/2, 1/8)`. -/
def sigmaArcT (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 8, 2 / 3 + s / 3)

/-- The square of the coupon, between the heights `1/3` and `2/3`. -/
def sigmaPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 8 + q.1 / 4, 1 / 8, 1 / 3 + q.2 / 3)

/-- The points of the tree. -/
def sigmaTree : Set (ℝ × ℝ × ℝ) :=
  sigmaArcL '' Icc 0 1 ∪ sigmaArcR '' Icc 0 1 ∪ sigmaArcT '' Icc 0 1 ∪
    sigmaPlaque '' unitSquare

/-- The arcs of the tree are smooth. -/
theorem contDiff_sigmaArcs :
    ContDiff ℝ ∞ sigmaArcL ∧ ContDiff ℝ ∞ sigmaArcR ∧ ContDiff ℝ ∞ sigmaArcT := by
  have h : ContDiff ℝ ∞ (smoothStep (1 / 3) (2 / 3)) := contDiff_smoothStep _ _
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul h)).prodMk
      (contDiff_const.prodMk (contDiff_id.div_const _))
  · exact (contDiff_const.sub (contDiff_const.mul h)).prodMk
      (contDiff_const.prodMk (contDiff_id.div_const _))
  · unfold sigmaArcT
    fun_prop

/-- The square of the coupon is smooth. -/
theorem contDiff_sigmaPlaque : ContDiff ℝ ∞ sigmaPlaque := by
  unfold sigmaPlaque
  fun_prop

/-- The tree is compact. -/
theorem isCompact_sigmaTree : IsCompact sigmaTree := by
  obtain ⟨hL, hR, hT⟩ := contDiff_sigmaArcs
  exact (((isCompact_Icc.image hL.continuous).union (isCompact_Icc.image hR.continuous)).union
    (isCompact_Icc.image hT.continuous)).union
      ((isCompact_Icc.prod isCompact_Icc).image contDiff_sigmaPlaque.continuous)

/-- A point of the tree has second coordinate `1/8` and height in `[0, 1]`, and it is in the
middle part, or under a foot, or under the head of the tree. -/
theorem sigmaTree_cases {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaTree) :
    p.2.1 = 1 / 8 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 1 ∧ 1 / 4 ≤ p.1 ∧ p.1 ≤ 3 / 4 ∧
      ((1 / 9 < p.2.2 ∧ p.2.2 < 11 / 12) ∨
        (p.2.2 ≤ 1 / 9 ∧ (p.1 = 1 / 4 ∨ p.1 = 3 / 4)) ∨
        (11 / 12 ≤ p.2.2 ∧ p.1 = 1 / 2)) := by
  rcases hp with ((⟨s, ⟨h0, h1⟩, rfl⟩ | ⟨s, ⟨h0, h1⟩, rfl⟩) | ⟨s, ⟨h0, h1⟩, rfl⟩) |
    ⟨q, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
  · have ha := smoothStep_nonneg (1 / 3) (2 / 3) s
    have hb := smoothStep_le_one (1 / 3) (2 / 3) s
    simp only [sigmaArcL]
    refine ⟨trivial, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases le_or_gt s (1 / 3) with h | h
    · exact Or.inr (Or.inl ⟨by linarith,
        Or.inl (by rw [smoothStep_of_le (by norm_num) h]; ring)⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
  · have ha := smoothStep_nonneg (1 / 3) (2 / 3) s
    have hb := smoothStep_le_one (1 / 3) (2 / 3) s
    simp only [sigmaArcR]
    refine ⟨trivial, by linarith, by linarith, by linarith, by linarith, ?_⟩
    rcases le_or_gt s (1 / 3) with h | h
    · exact Or.inr (Or.inl ⟨by linarith,
        Or.inr (by rw [smoothStep_of_le (by norm_num) h]; ring)⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
  · simp only [sigmaArcT]
    refine ⟨trivial, by linarith, by linarith, by norm_num, by norm_num, ?_⟩
    rcases lt_or_ge (2 / 3 + s / 3) (11 / 12) with h | h
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr (Or.inr ⟨h, trivial⟩)
  · simp only [sigmaPlaque]
    exact ⟨trivial, by linarith, by linarith, by linarith, by linarith,
      Or.inl ⟨by linarith, by linarith⟩⟩

/-- Above the height `1/3` the tree is the coupon, up to the height `2/3`, and the middle line. -/
theorem sigmaTree_high {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaTree) :
    p.2.2 ≤ 1 / 3 ∨ (p.2.2 ≤ 2 / 3 ∧ 3 / 8 ≤ p.1 ∧ p.1 ≤ 5 / 8) ∨ p.1 = 1 / 2 := by
  rcases hp with ((⟨s, ⟨h0, h1⟩, rfl⟩ | ⟨s, ⟨h0, h1⟩, rfl⟩) | ⟨s, ⟨h0, h1⟩, rfl⟩) |
    ⟨q, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
  · exact Or.inl (by simp only [sigmaArcL]; linarith)
  · exact Or.inl (by simp only [sigmaArcR]; linarith)
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (by simp only [sigmaPlaque]; refine ⟨?_, ?_, ?_⟩ <;> linarith))

/-! ### The map to space -/

/-- The first coordinate in space of a point of first coordinate `x` of the cube. -/
def sigmaX (x : ℝ) : ℝ :=
  8 * x - 4

/-- The height in space of a point of height `z` of the cube. -/
def sigmaZ (z : ℝ) : ℝ :=
  1 + 3 * z

/-- The centre of the incoming sphere under a point of first coordinate `X`: `-2` for `X ≤ -1`,
`2` for `X ≥ 1`. -/
def sigmaCentre (X : ℝ) : ℝ :=
  -2 + 4 * smoothStep (-1) 1 X

/-- The weight of the radial coordinates of the incoming spheres: `1` up to the height `7/6` of
space and `0` from `5/4` on. -/
def sigmaLow (Z : ℝ) : ℝ :=
  1 - smoothStep (7 / 6) (5 / 4) Z

/-- The weight of the radial coordinates of the outgoing sphere: `0` up to the height `15/4` of
space and `1` from `31/8` on. -/
def sigmaHigh (Z : ℝ) : ℝ :=
  smoothStep (15 / 4) (31 / 8) Z

/-- The map to space: `(x, y, z)` goes to the point of height `1 + 3 z` over
`(8 x - 4, y - 1/8)`, bent into radial coordinates around the centres of the three spheres near
the bottom and the top. -/
def sigmaSpace (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (sigmaX p.1 + (sigmaZ p.2.2 - 1) * sigmaLow (sigmaZ p.2.2) *
      (sigmaX p.1 - sigmaCentre (sigmaX p.1)) +
      (sigmaZ p.2.2 / 4 - 1) * sigmaHigh (sigmaZ p.2.2) * sigmaX p.1,
    (p.2.1 - 1 / 8) * (1 + (sigmaZ p.2.2 - 1) * sigmaLow (sigmaZ p.2.2) +
      (sigmaZ p.2.2 / 4 - 1) * sigmaHigh (sigmaZ p.2.2)),
    sigmaZ p.2.2 *
      Real.sqrt (1 - ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 + (p.2.1 - 1 / 8) ^ 2) *
        sigmaLow (sigmaZ p.2.2)) *
      Real.sqrt (1 - ((sigmaX p.1 ^ 2 + (p.2.1 - 1 / 8) ^ 2) / 16) *
        sigmaHigh (sigmaZ p.2.2)))

/-- The weight of the lower radial coordinates vanishes from the height `5/4` of space on. -/
theorem sigmaLow_of_ge {z : ℝ} (h : 1 / 12 ≤ z) : sigmaLow (sigmaZ z) = 0 := by
  rw [sigmaLow, smoothStep_of_ge (by norm_num) (by rw [sigmaZ]; linarith), sub_self]

/-- The weight of the lower radial coordinates is `1` near the bottom. -/
theorem sigmaLow_of_le {z : ℝ} (h : z ≤ 1 / 18) : sigmaLow (sigmaZ z) = 1 := by
  rw [sigmaLow, smoothStep_of_le (by norm_num) (by rw [sigmaZ]; linarith), sub_zero]

/-- The weight of the upper radial coordinates vanishes up to the height `15/4` of space. -/
theorem sigmaHigh_of_le {z : ℝ} (h : z ≤ 11 / 12) : sigmaHigh (sigmaZ z) = 0 := by
  rw [sigmaHigh, smoothStep_of_le (by norm_num) (by rw [sigmaZ]; linarith)]

/-- The weight of the upper radial coordinates is `1` near the top. -/
theorem sigmaHigh_of_ge {z : ℝ} (h : 23 / 24 ≤ z) : sigmaHigh (sigmaZ z) = 1 := by
  rw [sigmaHigh, smoothStep_of_ge (by norm_num) (by rw [sigmaZ]; linarith)]

/-- The centre under the left third of the drawing and under the right third. -/
theorem sigmaCentre_eq {x : ℝ} :
    (x ≤ 3 / 8 → sigmaCentre (sigmaX x) = -2) ∧ (5 / 8 ≤ x → sigmaCentre (sigmaX x) = 2) := by
  constructor <;> intro h
  · rw [sigmaCentre, smoothStep_of_le (by norm_num) (by rw [sigmaX]; linarith)]
    norm_num
  · rw [sigmaCentre, smoothStep_of_ge (by norm_num) (by rw [sigmaX]; linarith)]
    norm_num

/-- Above the middle of a left foot the offset from the centre, weighted, vanishes, and likewise
under the middle of the head: at a point of the tree both weighted offsets are `0`. -/
theorem sigmaTree_offsets {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaTree) :
    sigmaLow (sigmaZ p.2.2) * (sigmaX p.1 - sigmaCentre (sigmaX p.1)) = 0 ∧
      sigmaHigh (sigmaZ p.2.2) * sigmaX p.1 = 0 := by
  obtain ⟨-, -, -, -, -, h | ⟨h, hx⟩ | ⟨h, hx⟩⟩ := sigmaTree_cases hp
  · rw [sigmaLow_of_ge (by linarith), sigmaHigh_of_le (by linarith)]
    simp
  · rw [sigmaHigh_of_le (by linarith)]
    refine ⟨?_, zero_mul _⟩
    rcases hx with hx | hx <;> rw [hx]
    · rw [sigmaCentre_eq.1 (by norm_num)]
      norm_num [sigmaX]
    · rw [sigmaCentre_eq.2 (by norm_num)]
      norm_num [sigmaX]
  · rw [sigmaLow_of_ge (by linarith), hx]
    norm_num [sigmaX]

/-- On the tree the map is affine. -/
theorem sigmaSpace_tree {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaTree) :
    sigmaSpace p = (8 * p.1 - 4, 0, 1 + 3 * p.2.2) := by
  obtain ⟨h1, h2⟩ := sigmaTree_offsets hp
  have hy := (sigmaTree_cases hp).1
  have e1 : ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 + (p.2.1 - 1 / 8) ^ 2) *
      sigmaLow (sigmaZ p.2.2) = 0 := by
    rw [hy]
    linear_combination (sigmaX p.1 - sigmaCentre (sigmaX p.1)) * h1
  have e2 : (sigmaX p.1 ^ 2 + (p.2.1 - 1 / 8) ^ 2) / 16 * sigmaHigh (sigmaZ p.2.2) = 0 := by
    rw [hy]
    linear_combination sigmaX p.1 / 16 * h2
  simp only [sigmaSpace, e1, e2, sub_zero, Real.sqrt_one, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show sigmaX p.1 + _ + _ = 8 * p.1 - 4
    rw [mul_assoc, h1, mul_assoc, h2, sigmaX]
    ring
  · simp [hy]

/-- The set where the two square roots of the map have positive arguments. -/
def sigmaDomain : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < 1 - ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 + (p.2.1 - 1 / 8) ^ 2) *
        sigmaLow (sigmaZ p.2.2) ∧
      0 < 1 - ((sigmaX p.1 ^ 2 + (p.2.1 - 1 / 8) ^ 2) / 16) * sigmaHigh (sigmaZ p.2.2)}

/-- The profiles of the map are smooth functions of the point. -/
theorem contDiff_sigmaProfiles :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaX p.1) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaCentre (sigmaX p.1)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaZ p.2.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaLow (sigmaZ p.2.2)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaHigh (sigmaZ p.2.2)) := by
  have hX : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaX p.1) := by unfold sigmaX; fun_prop
  have hZ : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => sigmaZ p.2.2) := by unfold sigmaZ; fun_prop
  exact ⟨hX, contDiff_const.add (contDiff_const.mul ((contDiff_smoothStep _ _).comp hX)), hZ,
    contDiff_const.sub ((contDiff_smoothStep _ _).comp hZ), (contDiff_smoothStep _ _).comp hZ⟩

/-- The arguments of the two square roots are smooth. -/
theorem contDiff_sigmaRoots :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 +
        (p.2.1 - 1 / 8) ^ 2) * sigmaLow (sigmaZ p.2.2)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => 1 - ((sigmaX p.1 ^ 2 + (p.2.1 - 1 / 8) ^ 2) / 16) *
        sigmaHigh (sigmaZ p.2.2)) := by
  obtain ⟨hX, hC, -, hl, hh⟩ := contDiff_sigmaProfiles
  have hY : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1 - 1 / 8) := by fun_prop
  exact ⟨contDiff_const.sub ((((hX.sub hC).pow 2).add (hY.pow 2)).mul hl),
    contDiff_const.sub ((((hX.pow 2).add (hY.pow 2)).div_const 16).mul hh)⟩

/-- The domain is open, it contains the tree, and the map is smooth on it. -/
theorem sigmaDomain_spec :
    IsOpen sigmaDomain ∧ sigmaTree ⊆ sigmaDomain ∧ ContDiffOn ℝ ∞ sigmaSpace sigmaDomain := by
  obtain ⟨hX, hC, hZ, hl, hh⟩ := contDiff_sigmaProfiles
  obtain ⟨hr1, hr2⟩ := contDiff_sigmaRoots
  refine ⟨(isOpen_lt continuous_const hr1.continuous).inter
    (isOpen_lt continuous_const hr2.continuous), fun p hp => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := sigmaTree_offsets hp
    have hy := (sigmaTree_cases hp).1
    constructor
    · have e : ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 + (p.2.1 - 1 / 8) ^ 2) *
          sigmaLow (sigmaZ p.2.2) = 0 := by
        rw [hy]
        linear_combination (sigmaX p.1 - sigmaCentre (sigmaX p.1)) * h1
      rw [e]
      norm_num
    · have e : (sigmaX p.1 ^ 2 + (p.2.1 - 1 / 8) ^ 2) / 16 * sigmaHigh (sigmaZ p.2.2) = 0 := by
        rw [hy]
        linear_combination sigmaX p.1 / 16 * h2
      rw [e]
      norm_num
  · intro p hp
    refine ContDiffAt.contDiffWithinAt ?_
    have hY : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => p.2.1 - 1 / 8) := by fun_prop
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact ((hX.add (((hZ.sub contDiff_const).mul hl).mul (hX.sub hC))).add
        ((((hZ.div_const 4).sub contDiff_const).mul hh).mul hX)).contDiffAt
    · exact (hY.mul ((contDiff_const.add ((hZ.sub contDiff_const).mul hl)).add
        (((hZ.div_const 4).sub contDiff_const).mul hh))).contDiffAt
    · exact (hZ.contDiffAt.mul (hr1.contDiffAt.sqrt hp.1.ne')).mul
        (hr2.contDiffAt.sqrt hp.2.ne')

/-- **The derivative of the map along the tree is diagonal, with positive entries.** -/
theorem fderiv_sigmaSpace_tree {p : ℝ × ℝ × ℝ} (hp : p ∈ sigmaTree) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      fderiv ℝ sigmaSpace p (1, 0, 0) = (a, 0, 0) ∧
      fderiv ℝ sigmaSpace p (0, 1, 0) = (0, b, 0) ∧
      fderiv ℝ sigmaSpace p (0, 0, 1) = (0, 0, 3) := by
  obtain ⟨hy, hz0, hz1, -, -, hcase⟩ := sigmaTree_cases hp
  obtain ⟨h1, h2⟩ := sigmaTree_offsets hp
  have hd : HasFDerivAt sigmaSpace (fderiv ℝ sigmaSpace p) p :=
    ((sigmaDomain_spec.2.2.contDiffAt (sigmaDomain_spec.1.mem_nhds
      (sigmaDomain_spec.2.1 hp))).differentiableAt (by simp)).hasFDerivAt
  have hline : ∀ (v d : ℝ × ℝ × ℝ), HasDerivAt (fun t : ℝ => sigmaSpace (p + t • v)) d 0 →
      fderiv ℝ sigmaSpace p v = d := by
    intro v d h
    have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    exact (hd.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h
  set w := sigmaLow (sigmaZ p.2.2) with hw
  set w' := sigmaHigh (sigmaZ p.2.2) with hw'
  set Z := sigmaZ p.2.2 with hZ
  have hwb : 0 ≤ w ∧ w ≤ 1 := by
    constructor <;> rw [hw, sigmaLow] <;>
      linarith [smoothStep_nonneg (7 / 6) (5 / 4) Z, smoothStep_le_one (7 / 6) (5 / 4) Z]
  have hwb' : 0 ≤ w' ∧ w' ≤ 1 := ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
  have hZ1 : 1 ≤ Z ∧ Z ≤ 4 := by constructor <;> rw [hZ, sigmaZ] <;> linarith
  have hpos : 0 < 1 + (Z - 1) * w + (Z / 4 - 1) * w' := by
    have h3 : 0 ≤ (Z - 1) * w := mul_nonneg (by linarith [hZ1.1]) hwb.1
    have h4 : -(3 / 4) ≤ (Z / 4 - 1) * w' := by nlinarith [hZ1.1, hZ1.2, hwb'.1, hwb'.2]
    linarith
  refine ⟨8 * (1 + (Z - 1) * w + (Z / 4 - 1) * w'), 1 + (Z - 1) * w + (Z / 4 - 1) * w',
    by positivity, hpos, hline _ _ ?_, hline _ _ ?_, hline _ _ ?_⟩
  · -- along the first coordinate
    obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, w * (sigmaX p.1 - c) = 0 ∧
        ∀ᶠ t : ℝ in 𝓝 0, w * sigmaCentre (sigmaX (p.1 + t)) = w * c := by
      rcases hcase with h | ⟨-, hx⟩ | ⟨h, -⟩
      · have h0 : w = 0 := sigmaLow_of_ge (by linarith)
        exact ⟨0, by simp [h0], by simp [h0]⟩
      · rcases hx with hx | hx
        · refine ⟨-2, by rw [hx]; norm_num [sigmaX], ?_⟩
          filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
          rw [sigmaCentre_eq.1 (by rw [hx]; linarith [ht.out])]
        · refine ⟨2, by rw [hx]; norm_num [sigmaX], ?_⟩
          filter_upwards [Ioi_mem_nhds (show (-1 / 8 : ℝ) < 0 by norm_num)] with t ht
          rw [sigmaCentre_eq.2 (by rw [hx]; linarith [ht.out])]
      · have h0 : w = 0 := sigmaLow_of_ge (by linarith)
        exact ⟨0, by simp [h0], by simp [h0]⟩
    have hX : HasDerivAt (fun t : ℝ => sigmaX (p.1 + t)) 8 0 := by
      have h := (((hasDerivAt_id (0 : ℝ)).const_add p.1).const_mul 8).sub_const 4
      simpa [sigmaX] using h
    have hA : HasDerivAt (fun t : ℝ => sigmaX (p.1 + t) + (Z - 1) * (w * sigmaX (p.1 + t) - w * c)
        + (Z / 4 - 1) * w' * sigmaX (p.1 + t)) (8 * (1 + (Z - 1) * w + (Z / 4 - 1) * w')) 0 := by
      refine ((hX.add (((hX.const_mul w).sub_const (w * c)).const_mul (Z - 1))).add
        (hX.const_mul ((Z / 4 - 1) * w'))).congr_deriv ?_
      ring
    have hr1 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - w * (sigmaX (p.1 + t) - c) ^ 2)) 0 0 := by
      have h := ((((hX.sub_const c).pow 2).const_mul w).const_sub 1).sqrt (by
        simp only [Pi.pow_apply, add_zero]
        rw [sq, ← mul_assoc, hc1]
        norm_num)
      refine h.congr_deriv ?_
      simp only [add_zero]
      have : w * ((2 : ℕ) * (sigmaX p.1 - c) ^ (2 - 1) * 8) = 0 := by
        push_cast
        linear_combination (16 : ℝ) * hc1
      rw [this]
      simp
    have hr2 : HasDerivAt (fun t : ℝ => Real.sqrt (1 - w' / 16 * sigmaX (p.1 + t) ^ 2)) 0 0 := by
      have h := (((hX.pow 2).const_mul (w' / 16)).const_sub 1).sqrt (by
        simp only [Pi.pow_apply, add_zero]
        have : w' / 16 * sigmaX p.1 ^ 2 = 0 := by linear_combination sigmaX p.1 / 16 * h2
        rw [this]
        norm_num)
      refine h.congr_deriv ?_
      simp only [add_zero]
      have : w' / 16 * ((2 : ℕ) * sigmaX p.1 ^ (2 - 1) * 8) = 0 := by
        push_cast
        linear_combination h2
      rw [this]
      simp
    have hC : HasDerivAt (fun t : ℝ => Z * Real.sqrt (1 - w * (sigmaX (p.1 + t) - c) ^ 2) *
        Real.sqrt (1 - w' / 16 * sigmaX (p.1 + t) ^ 2)) 0 0 :=
      ((hr1.const_mul Z).mul hr2).congr_deriv (by simp)
    refine (hA.prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hC)).congr_of_eventuallyEq ?_
    filter_upwards [hc2] with t ht
    simp only [sigmaSpace, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, hy, sub_self]
    simp only [← hZ, ← hw, ← hw']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      linear_combination -(Z - 1) * ht
    · simp
    · simp only
      have hsq : w * sigmaCentre (sigmaX (p.1 + t)) * sigmaCentre (sigmaX (p.1 + t)) = w * c * c := by
        rcases eq_or_ne w 0 with h0 | h0
        · simp [h0]
        · rw [mul_left_cancel₀ h0 ht]
      congr 2
      · congr 1
        linear_combination (2 : ℝ) * sigmaX (p.1 + t) * ht - hsq
      · ring
  · -- along the second coordinate
    have hA : HasDerivAt (fun t : ℝ => t * (1 + (Z - 1) * w + (Z / 4 - 1) * w'))
        (1 + (Z - 1) * w + (Z / 4 - 1) * w') 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (1 + (Z - 1) * w + (Z / 4 - 1) * w')
    have hr : ∀ m : ℝ, HasDerivAt (fun t : ℝ => Real.sqrt (1 - m * t ^ 2)) 0 0 := fun m => by
      have h := ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul m).const_sub 1).sqrt (by simp)
      simpa using h
    have hC : HasDerivAt (fun t : ℝ => Z * Real.sqrt (1 - w * t ^ 2) *
        Real.sqrt (1 - w' / 16 * t ^ 2)) 0 0 :=
      (((hr w).const_mul Z).mul (hr (w' / 16))).congr_deriv (by simp)
    refine ((hasDerivAt_const (0 : ℝ) (sigmaX p.1)).prodMk (hA.prodMk hC)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp only [sigmaSpace, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, hy]
    simp only [← hZ, ← hw, ← hw']
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      linear_combination (Z - 1) * h1 + (Z / 4 - 1) * h2
    · simp only
      ring
    · simp only
      congr 2
      · congr 1
        linear_combination -(sigmaX p.1 - sigmaCentre (sigmaX p.1)) * h1
      · linear_combination -(sigmaX p.1 / 16) * h2
  · -- along the third coordinate
    have key : ∀ᶠ t : ℝ in 𝓝 0,
        sigmaLow (sigmaZ (p.2.2 + t)) * (sigmaX p.1 - sigmaCentre (sigmaX p.1)) = 0 ∧
        sigmaHigh (sigmaZ (p.2.2 + t)) * sigmaX p.1 = 0 := by
      rcases hcase with ⟨ha, hb⟩ | ⟨h, hx⟩ | ⟨h, hx⟩
      · filter_upwards [Ioi_mem_nhds (show (1 / 12 : ℝ) - p.2.2 < 0 by linarith),
          Iio_mem_nhds (show (0 : ℝ) < 11 / 12 - p.2.2 by linarith)] with t ht ht'
        rw [sigmaLow_of_ge (by linarith [ht.out]), sigmaHigh_of_le (by linarith [ht'.out])]
        simp
      · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
        rw [sigmaHigh_of_le (by linarith [ht.out]), zero_mul]
        refine ⟨?_, rfl⟩
        rcases hx with hx | hx <;> rw [hx]
        · rw [sigmaCentre_eq.1 (by norm_num)]
          norm_num [sigmaX]
        · rw [sigmaCentre_eq.2 (by norm_num)]
          norm_num [sigmaX]
      · filter_upwards [Ioi_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
        rw [sigmaLow_of_ge (by linarith [ht.out]), hx]
        norm_num [sigmaX]
    have hA : HasDerivAt (fun t : ℝ => sigmaZ (p.2.2 + t)) 3 0 := by
      simpa [sigmaZ] using (((hasDerivAt_id (0 : ℝ)).const_add p.2.2).const_mul 3).const_add 1
    refine ((hasDerivAt_const (0 : ℝ) (sigmaX p.1)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hA)).congr_of_eventuallyEq ?_
    filter_upwards [key] with t ht
    obtain ⟨k1, k2⟩ := ht
    simp only [sigmaSpace, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero, hy, sub_self]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      linear_combination (sigmaZ (p.2.2 + t) - 1) * k1 + (sigmaZ (p.2.2 + t) / 4 - 1) * k2
    · simp
    · simp only
      have e1 : ((sigmaX p.1 - sigmaCentre (sigmaX p.1)) ^ 2 + 0 ^ 2) *
          sigmaLow (sigmaZ (p.2.2 + t)) = 0 := by
        linear_combination (sigmaX p.1 - sigmaCentre (sigmaX p.1)) * k1
      have e2 : (sigmaX p.1 ^ 2 + 0 ^ 2) / 16 * sigmaHigh (sigmaZ (p.2.2 + t)) = 0 := by
        linear_combination sigmaX p.1 / 16 * k2
      rw [e1, e2, sub_zero, Real.sqrt_one, mul_one, mul_one]

/-- Near the left end of the tree the map has its values in the interior of the region. -/
theorem sigmaSpace_mem_endLeft {q : ℝ × ℝ} {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 32)
    (h1 : |q.1 - 1 / 4| < 1 / 32) (h2 : |q.2 - 1 / 8| < 1 / 32)
    (hd : (q.1, q.2, u / 3) ∈ sigmaDomain) :
    (sigmaSpace (q.1, q.2, u / 3)).1 ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, u / 3)).1 + 2) ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, u / 3)).1 - 2) ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 := by
  obtain ⟨hr, -⟩ := hd
  have hq := abs_lt.1 h1
  have hq2 := abs_lt.1 h2
  rw [sigmaCentre_eq.1 (by linarith), sigmaLow_of_le (by linarith), mul_one] at hr
  show _ ∧ _ ∧ _
  simp only [sigmaSpace, sigmaCentre_eq.1 (show q.1 ≤ 3 / 8 by linarith),
    sigmaLow_of_le (show u / 3 ≤ 1 / 18 by linarith),
    sigmaHigh_of_le (show u / 3 ≤ 11 / 12 by linarith)]
  simp only [mul_one, mul_zero, sub_zero, Real.sqrt_one, sigmaX, sigmaZ] at hr ⊢
  set a := 8 * q.1 - 4 with ha
  set b := q.2 - 1 / 8 with hb
  set R := Real.sqrt (1 - ((a - -2) ^ 2 + b ^ 2)) with hR'
  have hR2 : R ^ 2 = 1 - ((a - -2) ^ 2 + b ^ 2) := Real.sq_sqrt hr.le
  have hm1 : (1 + u) * (a + 2) ≤ 1 / 2 ∧ -(1 / 2) ≤ (1 + u) * (a + 2) := by
    constructor <;> nlinarith
  have hs1 : 1 < (1 + u) ^ 2 ∧ (1 + u) ^ 2 < 2 := by constructor <;> nlinarith
  refine ⟨lt_of_eq_of_lt (b := 4 - 4 * ((1 + u) * (a + 2)) + (1 + u) ^ 2) ?_ (by linarith),
    lt_of_lt_of_eq (b := (1 + u) ^ 2) hs1.1 ?_,
    lt_of_lt_of_eq (b := 16 - 8 * ((1 + u) * (a + 2)) + (1 + u) ^ 2) (by linarith) ?_⟩
  · linear_combination (1 + u) ^ 2 * hR2
  · linear_combination -(1 + u) ^ 2 * hR2
  · linear_combination -(1 + u) ^ 2 * hR2

/-- Near the right end of the tree the map has its values in the interior of the region. -/
theorem sigmaSpace_mem_endRight {q : ℝ × ℝ} {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 32)
    (h1 : |q.1 - 3 / 4| < 1 / 32) (h2 : |q.2 - 1 / 8| < 1 / 32)
    (hd : (q.1, q.2, u / 3) ∈ sigmaDomain) :
    (sigmaSpace (q.1, q.2, u / 3)).1 ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, u / 3)).1 + 2) ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, u / 3)).1 - 2) ^ 2 + (sigmaSpace (q.1, q.2, u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, u / 3)).2.2 ^ 2 := by
  obtain ⟨hr, -⟩ := hd
  have hq := abs_lt.1 h1
  have hq2 := abs_lt.1 h2
  rw [sigmaCentre_eq.2 (by linarith), sigmaLow_of_le (by linarith), mul_one] at hr
  show _ ∧ _ ∧ _
  simp only [sigmaSpace, sigmaCentre_eq.2 (show 5 / 8 ≤ q.1 by linarith),
    sigmaLow_of_le (show u / 3 ≤ 1 / 18 by linarith),
    sigmaHigh_of_le (show u / 3 ≤ 11 / 12 by linarith)]
  simp only [mul_one, mul_zero, sub_zero, Real.sqrt_one, sigmaX, sigmaZ] at hr ⊢
  set a := 8 * q.1 - 4 with ha
  set b := q.2 - 1 / 8 with hb
  set R := Real.sqrt (1 - ((a - 2) ^ 2 + b ^ 2)) with hR'
  have hR2 : R ^ 2 = 1 - ((a - 2) ^ 2 + b ^ 2) := Real.sq_sqrt hr.le
  have hm1 : (1 + u) * (a - 2) ≤ 1 / 2 ∧ -(1 / 2) ≤ (1 + u) * (a - 2) := by
    constructor <;> nlinarith
  have hs1 : 1 < (1 + u) ^ 2 ∧ (1 + u) ^ 2 < 2 := by constructor <;> nlinarith
  refine ⟨lt_of_eq_of_lt (b := 4 + 4 * ((1 + u) * (a - 2)) + (1 + u) ^ 2) ?_ (by linarith),
    lt_of_lt_of_eq (b := 16 + 8 * ((1 + u) * (a - 2)) + (1 + u) ^ 2) (by linarith) ?_,
    lt_of_lt_of_eq (b := (1 + u) ^ 2) hs1.1 ?_⟩
  · linear_combination (1 + u) ^ 2 * hR2
  · linear_combination -(1 + u) ^ 2 * hR2
  · linear_combination -(1 + u) ^ 2 * hR2

/-- Near the top end of the tree the map has its values in the interior of the region. -/
theorem sigmaSpace_mem_endTop {q : ℝ × ℝ} {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 32)
    (h1 : |q.1 - 1 / 2| < 1 / 32) (h2 : |q.2 - 1 / 8| < 1 / 32)
    (hd : (q.1, q.2, 1 - u / 3) ∈ sigmaDomain) :
    (sigmaSpace (q.1, q.2, 1 - u / 3)).1 ^ 2 + (sigmaSpace (q.1, q.2, 1 - u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, 1 - u / 3)).2.2 ^ 2 < 4 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, 1 - u / 3)).1 + 2) ^ 2 + (sigmaSpace (q.1, q.2, 1 - u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, 1 - u / 3)).2.2 ^ 2 ∧
      1 < ((sigmaSpace (q.1, q.2, 1 - u / 3)).1 - 2) ^ 2 + (sigmaSpace (q.1, q.2, 1 - u / 3)).2.1 ^ 2 +
        (sigmaSpace (q.1, q.2, 1 - u / 3)).2.2 ^ 2 := by
  obtain ⟨-, hr⟩ := hd
  have hq := abs_lt.1 h1
  have hq2 := abs_lt.1 h2
  rw [sigmaHigh_of_ge (by linarith), mul_one] at hr
  show _ ∧ _ ∧ _
  simp only [sigmaSpace, sigmaLow_of_ge (show 1 / 12 ≤ 1 - u / 3 by linarith),
    sigmaHigh_of_ge (show 23 / 24 ≤ 1 - u / 3 by linarith)]
  simp only [mul_one, mul_zero, zero_mul, sub_zero, add_zero, Real.sqrt_one, sigmaX, sigmaZ]
    at hr ⊢
  set a := 8 * q.1 - 4 with ha
  set b := q.2 - 1 / 8 with hb
  set R := Real.sqrt (1 - (a ^ 2 + b ^ 2) / 16) with hR'
  have hR2 : R ^ 2 = 1 - (a ^ 2 + b ^ 2) / 16 := Real.sq_sqrt hr.le
  have hm1 : (4 - u) / 4 * a ≤ 1 / 2 ∧ -(1 / 2) ≤ (4 - u) / 4 * a := by
    constructor <;> nlinarith
  have hs1 : 14 < (4 - u) ^ 2 ∧ (4 - u) ^ 2 < 16 := by constructor <;> nlinarith
  refine ⟨lt_of_eq_of_lt (b := (4 - u) ^ 2) ?_ (by linarith [hs1.2]),
    lt_of_lt_of_eq (b := 4 + 4 * ((4 - u) / 4 * a) + (4 - u) ^ 2) (by linarith) ?_,
    lt_of_lt_of_eq (b := 4 - 4 * ((4 - u) / 4 * a) + (4 - u) ^ 2) (by linarith) ?_⟩
  · linear_combination (4 - u) ^ 2 * hR2
  · linear_combination -(4 - u) ^ 2 * hR2
  · linear_combination -(4 - u) ^ 2 * hR2

/-- **A neighbourhood of the tree.**  There is an open set which contains the tree except its
ends on the faces of the cube, and points over the three ends at all small distances from the
faces, on which the map is smooth, injective, of positive Jacobian, with values in the interior
of the region of the pants above the height `1/2`. -/
theorem exists_sigmaNhd :
    ∃ N : Set (ℝ × ℝ × ℝ), IsOpen N ∧ ContDiffOn ℝ ∞ sigmaSpace N ∧ InjOn sigmaSpace N ∧
      (∀ p ∈ sigmaTree, 0 < p.2.2 → p.2.2 < 1 → p ∈ N) ∧
      (∀ p ∈ N, p.2.1 < 1 / 4 ∧
        0 < det3 (fderiv ℝ sigmaSpace p (1, 0, 0)) (fderiv ℝ sigmaSpace p (0, 1, 0))
          (fderiv ℝ sigmaSpace p (0, 0, 1)) ∧
        (sigmaSpace p).1 ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 < 4 ^ 2 ∧
        1 < ((sigmaSpace p).1 + 2) ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 ∧
        1 < ((sigmaSpace p).1 - 2) ^ 2 + (sigmaSpace p).2.1 ^ 2 + (sigmaSpace p).2.2 ^ 2 ∧
        1 / 2 < (sigmaSpace p).2.2) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 32 ∧ ∀ q : ℝ × ℝ, ∀ u ∈ Ioo (0 : ℝ) ε,
        (|q.1 - 1 / 4| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, u / 3) ∈ N) ∧
        (|q.1 - 3 / 4| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, u / 3) ∈ N) ∧
        (|q.1 - 1 / 2| < ε → |q.2 - 1 / 8| < ε → (q.1, q.2, 1 - u / 3) ∈ N) := by
  obtain ⟨hDo, hTD, hs⟩ := sigmaDomain_spec
  -- local injectivity
  have hdiag : ∀ p ∈ sigmaTree, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ v : ℝ × ℝ × ℝ,
      fderiv ℝ sigmaSpace p v = (a * v.1, b * v.2.1, 3 * v.2.2) := by
    intro p hp
    obtain ⟨a, b, ha, hb, e1, e2, e3⟩ := fderiv_sigmaSpace_tree hp
    refine ⟨a, b, ha, hb, fun v => ?_⟩
    have hv : v = v.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + v.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_add, map_smul, map_smul, map_smul, e1, e2, e3]
    ext <;> simp [mul_comm]
  have hat : ∀ p ∈ sigmaDomain, ContDiffAt ℝ ∞ sigmaSpace p := fun p hp =>
    hs.contDiffAt (hDo.mem_nhds hp)
  have hloc : ∀ p ∈ sigmaTree, ∃ u ∈ 𝓝 p, InjOn sigmaSpace u := by
    intro p hp
    obtain ⟨a, b, ha, hb, he⟩ := hdiag p hp
    have hinj : Function.Injective (fderiv ℝ sigmaSpace p).toLinearMap := by
      intro v v' h
      have h' : ((a * v.1, b * v.2.1, 3 * v.2.2) : ℝ × ℝ × ℝ) =
          (a * v'.1, b * v'.2.1, 3 * v'.2.2) := by
        rw [← he, ← he]
        exact h
      simp only [Prod.mk.injEq, mul_eq_mul_left_iff, ha.ne', hb.ne', or_false] at h'
      norm_num at h'
      exact Prod.ext h'.1 (Prod.ext h'.2.1 h'.2.2)
    let e := (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
    have hF : HasFDerivAt sigmaSpace (e : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) p := by
      refine ((hat p (hTD hp)).differentiableAt (by simp)).hasFDerivAt.congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => rfl
    exact ⟨_, ((hat p (hTD hp)).toOpenPartialHomeomorph sigmaSpace hF (by simp)).open_source.mem_nhds
      (ContDiffAt.mem_toOpenPartialHomeomorph_source _ hF _),
      ((hat p (hTD hp)).toOpenPartialHomeomorph sigmaSpace hF (by simp)).injOn⟩
  have hinjT : InjOn sigmaSpace sigmaTree := by
    intro p hp q hq h
    rw [sigmaSpace_tree hp, sigmaSpace_tree hq] at h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by linarith [h.1])
      (Prod.ext ((sigmaTree_cases hp).1.trans (sigmaTree_cases hq).1.symm) (by linarith [h.2.2]))
  obtain ⟨V, hVo, hTV, hVi⟩ := hinjT.exists_isOpen_superset isCompact_sigmaTree
    (fun p hp => (hat p (hTD hp)).continuousAt) hloc
  -- the open conditions
  let J : ℝ × ℝ × ℝ → ℝ := fun p => det3 (fderiv ℝ sigmaSpace p (1, 0, 0))
    (fderiv ℝ sigmaSpace p (0, 1, 0)) (fderiv ℝ sigmaSpace p (0, 0, 1))
  have hJ : ContinuousOn J sigmaDomain := by
    have hc := hs.continuousOn_fderiv_of_isOpen hDo (by simp)
    have hv : ∀ v : ℝ × ℝ × ℝ, ContinuousOn (fun p => fderiv ℝ sigmaSpace p v) sigmaDomain :=
      fun v => hc.clm_apply continuousOn_const
    have hd : Continuous fun x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        det3 x.1 x.2.1 x.2.2 := by
      unfold det3
      fun_prop
    exact hd.comp_continuousOn ((hv _).prodMk ((hv _).prodMk (hv _)))
  let N₁ : Set (ℝ × ℝ × ℝ) := V ∩ (sigmaDomain ∩ J ⁻¹' Ioi 0) ∩
    (sigmaDomain ∩ sigmaSpace ⁻¹' {q | 1 / 2 < q.2.2}) ∩
    {p | p.2.1 < 1 / 4}
  let inside : Set (ℝ × ℝ × ℝ) :=
    sigmaDomain ∩ sigmaSpace ⁻¹' {q | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 4 ^ 2 ∧
      1 < (q.1 + 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ∧ 1 < (q.1 - 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2}
  let N : Set (ℝ × ℝ × ℝ) := N₁ ∩ inside
  have hN₁ : IsOpen N₁ := by
    refine ((hVo.inter (hJ.isOpen_inter_preimage hDo isOpen_Ioi)).inter
      (hs.continuousOn.isOpen_inter_preimage hDo (isOpen_lt continuous_const (by fun_prop)))).inter
        (isOpen_lt (by fun_prop) continuous_const)
  have hin : IsOpen inside := by
    have c0 : Continuous fun q : ℝ × ℝ × ℝ => q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by fun_prop
    have c1 : Continuous fun q : ℝ × ℝ × ℝ => (q.1 + 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by
      fun_prop
    have c2 : Continuous fun q : ℝ × ℝ × ℝ => (q.1 - 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by
      fun_prop
    exact hs.continuousOn.isOpen_inter_preimage hDo
      ((isOpen_lt c0 continuous_const).inter
        ((isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)))
  have hT₁ : sigmaTree ⊆ N₁ := by
    intro p hp
    obtain ⟨a, b, ha, hb, he⟩ := hdiag p hp
    obtain ⟨hy, hz0, -⟩ := sigmaTree_cases hp
    refine ⟨⟨⟨hTV hp, hTD hp, ?_⟩, hTD hp, ?_⟩, ?_⟩
    · show 0 < det3 _ _ _
      rw [he, he, he]
      simp only [det3]
      nlinarith [mul_pos ha hb]
    · show 1 / 2 < (sigmaSpace p).2.2
      rw [sigmaSpace_tree hp]
      simp only
      linarith
    · show p.2.1 < 1 / 4
      rw [hy]
      norm_num
  have hTin : ∀ p ∈ sigmaTree, 0 < p.2.2 → p.2.2 < 1 → p ∈ inside := by
    intro p hp h0 h1
    obtain ⟨-, -, -, ha, hb, -⟩ := sigmaTree_cases hp
    refine ⟨hTD hp, ?_⟩
    show _ ∧ _ ∧ _
    rw [sigmaSpace_tree hp]
    simp only
    refine ⟨?_, by nlinarith, by nlinarith⟩
    rcases sigmaTree_high hp with h | ⟨h, h', h''⟩ | h
    · nlinarith
    · nlinarith
    · rw [h]; nlinarith
  refine ⟨N, hN₁.inter hin, hs.mono fun p hp => hp.2.1, hVi.mono fun p hp => hp.1.1.1.1,
    fun p hp h0 h1 => ⟨hT₁ hp, hTin p hp h0 h1⟩, fun p hp => ?_, ?_⟩
  · exact ⟨hp.1.2, hp.1.1.1.2.2, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, hp.1.1.2.2⟩
  -- the three ends
  have hbox : ∀ p₀ ∈ sigmaTree, ∃ ε > (0 : ℝ), ∀ p : ℝ × ℝ × ℝ,
      |p.1 - p₀.1| < ε → |p.2.1 - p₀.2.1| < ε → |p.2.2 - p₀.2.2| < ε → p ∈ N₁ := by
    intro p₀ hp₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hN₁ p₀ (hT₁ hp₀)
    refine ⟨ε, hε, fun p h1 h2 h3 => hball ?_⟩
    simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
    exact ⟨h1, h2, h3⟩
  have eL : sigmaArcL 0 = (1 / 4, 1 / 8, 0) := by
    rw [sigmaArcL, smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  have eR : sigmaArcR 0 = (3 / 4, 1 / 8, 0) := by
    rw [sigmaArcR, smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  have eT : sigmaArcT 1 = (1 / 2, 1 / 8, 1) := by
    rw [sigmaArcT]
    norm_num
  obtain ⟨εL, hεL, hL⟩ := hbox (1 / 4, 1 / 8, 0)
    (eL ▸ Or.inl (Or.inl (Or.inl ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)))
  obtain ⟨εR, hεR, hR⟩ := hbox (3 / 4, 1 / 8, 0)
    (eR ▸ Or.inl (Or.inl (Or.inr ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩)))
  obtain ⟨εT, hεT, hT⟩ := hbox (1 / 2, 1 / 8, 1)
    (eT ▸ Or.inl (Or.inr ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩))
  refine ⟨min (min εL εR) (min εT (1 / 32)), by positivity,
    (min_le_right _ _).trans (min_le_right _ _), fun q u ⟨hu0, hu1⟩ => ?_⟩
  simp only [lt_min_iff] at hu1 ⊢
  obtain ⟨⟨huL, huR⟩, huT, hu⟩ := hu1
  refine ⟨fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · have hm := hL (q.1, q.2, u / 3) h1.1.1 h2.1.1 (by
      show |u / 3 - 0| < εL
      rw [abs_of_pos (by linarith)]
      linarith)
    exact ⟨hm, hm.1.2.1, sigmaSpace_mem_endLeft hu0 hu h1.2.2 h2.2.2 hm.1.2.1⟩
  · have hm := hR (q.1, q.2, u / 3) h1.1.2 h2.1.2 (by
      show |u / 3 - 0| < εR
      rw [abs_of_pos (by linarith)]
      linarith)
    exact ⟨hm, hm.1.2.1, sigmaSpace_mem_endRight hu0 hu h1.2.2 h2.2.2 hm.1.2.1⟩
  · have hm := hT (q.1, q.2, 1 - u / 3) h1.2.1 h2.2.1 (by
      show |1 - u / 3 - 1| < εT
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)]
      linarith)
    exact ⟨hm, hm.1.2.1, sigmaSpace_mem_endTop hu0 hu h1.2.2 h2.2.2 hm.1.2.1⟩

end CGP.Pants
