/-
The half disc of a cut bridge, as an oriented square, is joined to the standard disc.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.DiscSqueeze
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscChart

/-!
# The square of a half disc

Half of a cut bridge at a level `t` is read as a square by `y` and `e (x - o)`, with `z` as the
height coordinate, where `o` is any origin and `e` points from the middle `cᵢ` of the slab to its
rim. The part over `y > 0` of the slab and a margin has then one critical point of the last time,
the minimum of the chart of the half disc; so every oriented square with this member is joined to
the standard disc.

## Main definitions

* `FusionFieldTheory.Handles.Tower.IsHalfDisc`, `FusionFieldTheory.Handles.Tower.IsHalfDiscGrid`:
  the data of a half disc and the intervals that suit it.
* `FusionFieldTheory.Handles.Tower.halfDiscSet`: the member.

## Main results

* `FusionFieldTheory.Handles.Tower.squareLinear_mem_verticalTangent`: the directions of the level
  are tangent to the square.
* `FusionFieldTheory.Handles.Tower.surjectsOntoTimesFrom_of_partial`: where the level varies along
  the slice, its square submerses onto the last time.
* `FusionFieldTheory.Handles.Tower.π₀_mk_eq_orientedDisc_of_halfDisc`: **the square of a half disc
  is joined to the standard disc.**
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open Surface.StandardModel
open CobordismLow.Opens (fieldBord)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.RotationSphere (discIndex)
open scoped Topology ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ}

/-- A point of space in the coordinates of the square of a half slab. -/
def squarePoint (o e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (![q 2], ![q 1, e * (q 0 - o)])

/-- The linear part of the coordinates of the square of a half slab. -/
def squareLinear (e : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
  (ContinuousLinearMap.pi ![EuclideanSpace.proj (2 : Fin 3)]).prod
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (1 : Fin 3),
      e • EuclideanSpace.proj (0 : Fin 3)])

/-- The coordinates of the linear part. -/
theorem squareLinear_apply (e : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    squareLinear e v = (![v 2], ![v 1, e * v 0]) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases j <;> rfl

/-- The coordinates of the square are affine. -/
theorem squarePoint_eq (o e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    squarePoint o e q = squareLinear e q + (0, ![0, -(e * o)]) := by
  simp [squarePoint, squareLinear_apply, sub_eq_add_neg]
  ring

/-- The derivative of the coordinates of the square. -/
theorem hasFDerivAt_squarePoint (o e : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (squarePoint o e) (squareLinear e) q := by
  rw [show squarePoint o e = fun q => squareLinear e q + (0, ![0, -(e * o)]) from
    funext (squarePoint_eq o e)]
  exact (squareLinear e).hasFDerivAt.add_const _

/-- The directions of a regular level are tangent to a member that holds the level near the
point. -/
theorem squareLinear_mem_verticalTangent {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ContDiff ℝ ∞ T) {o e t : ℝ} {l : ℕ} {M : Set (Point 2 l)}
    (hN : ∀ p ∈ M, ∀ j, 1 ≤ j → p.1.1 j = 0) {q : EuclideanSpace ℝ (Fin 3)}
    {s : Canon.TopologicalSimplex l} (ht : T q = t)
    (hM : ∀ᶠ q' in 𝓝 q, T q' = t → inclPoint 1 (squarePoint o e q', s) ∈ M)
    (hne : fderiv ℝ T q ≠ 0) {v : EuclideanSpace ℝ (Fin 3)} (hv : fderiv ℝ T q v = 0) :
    inclLinear 2 1 (squareLinear e v) ∈
      verticalTangent M (inclPoint 1 (squarePoint o e q, s)) := by
  set d := fderiv ℝ T q
  have hd : HasStrictFDerivAt T d q := hT.contDiffAt.hasStrictFDerivAt (by simp)
  have hr : d.range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective_of_ne_zero fun h0 => hne (ContinuousLinearMap.coe_injective h0))
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun r =>
    hd.implicitFunction T d hr (T q) (r • (⟨v, hv⟩ : d.ker))
  have hγ₀ : γ 0 = q := by
    simp only [γ, zero_smul]
    exact hd.implicitFunction_apply_image hr
  have hline : HasDerivAt (fun r : ℝ => r • (⟨v, hv⟩ : d.ker)) ⟨v, hv⟩ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨v, hv⟩ : d.ker)
  have hγ : HasDerivAt γ v 0 :=
    (hd.to_implicitFunction hr).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ _).symm
  have hlevel : ∀ᶠ r in 𝓝 (0 : ℝ), T (γ r) = T q := by
    refine (Tendsto.prodMk_nhds tendsto_const_nhds ?_).eventually (hd.map_implicitFunction_eq hr)
    simpa using hline.continuousAt.tendsto
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), inclPoint 1 (squarePoint o e (γ r), s) ∈ M := by
    filter_upwards [hlevel, hγ.continuousAt.eventually (hγ₀.symm ▸ hM)] with r h₁ h₂
    exact h₂ (h₁.trans ht)
  have hcomp : HasDerivAt (fun r => squarePoint o e (γ r)) (squareLinear e v) 0 :=
    (hasFDerivAt_squarePoint o e q).comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
  have hcone : squareLinear e v ∈
      tangentConeAt ℝ {w | (w, s) ∈ inclPoint 1 ⁻¹' M} (squarePoint o e q) := by
    have h1 : (1 : ℝ) ∈
        tangentConeAt ℝ {r | inclPoint 1 (squarePoint o e (γ r), s) ∈ M} 0 := by
      rw [tangentConeAt_of_mem_nhds hev]
      trivial
    have hmaps := hcomp.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone h1
    simp only [hγ₀] at hmaps
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hmaps
    exact tangentConeAt_mono (image_subset_iff.2 fun r hr => hr) hmaps
  rw [verticalTangent_inclPoint hN]
  exact Submodule.mem_map_of_mem (Submodule.subset_span hcone)

/-- Where the level varies along the slice of the first two coordinates of the square, a member
that holds the level near the point submerses onto the last time there. -/
theorem surjectsOntoTimesFrom_of_partial {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ContDiff ℝ ∞ T) {o e t : ℝ} (he : e ≠ 0) {l : ℕ} {M : Set (Point 2 l)}
    (hN : ∀ p ∈ M, ∀ j, 1 ≤ j → p.1.1 j = 0) {q : EuclideanSpace ℝ (Fin 3)}
    {s : Canon.TopologicalSimplex l} (ht : T q = t)
    (hM : ∀ᶠ q' in 𝓝 q, T q' = t → inclPoint 1 (squarePoint o e q', s) ∈ M)
    (h : fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0) :
    SurjectsOntoTimesFrom (verticalTangent M (inclPoint 1 (squarePoint o e q, s))) 1 := by
  set d := fderiv ℝ T q
  obtain ⟨v, hv, hv₀⟩ : ∃ v, d v = 0 ∧ v 0 = 1 := by
    obtain ⟨j, hj₀, hj⟩ : ∃ j : Fin 3, j ≠ 0 ∧ d (EuclideanSpace.single j 1) ≠ 0 := by
      rcases h with h | h
      exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
    refine ⟨EuclideanSpace.single 0 1 + (-(d (EuclideanSpace.single 0 1) /
      d (EuclideanSpace.single j 1))) • EuclideanSpace.single j 1, ?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul]
      field_simp
      ring
    · simp [hj₀.symm]
  have hne : d ≠ 0 := fun h0 => by simp [h0] at h
  intro w
  refine ⟨(w 1 / e) • inclLinear 2 1 (squareLinear e v), Submodule.smul_mem _ _
    (squareLinear_mem_verticalTangent hT hN ht hM hne hv), ?_⟩
  intro j hj
  obtain rfl : j = 1 := by omega
  simp [inclLinear, squareLinear_apply, hv₀, he]

/-- The data of a half of a cut bridge at a level `t` with a margin `η` past the rim, as given by
`exists_levels` and `exists_margin`: a point where the level has no derivative along the slice,
descends along `e x` and is convex, the lowest and the only such point of the half slab. -/
structure IsHalfDisc (g : ℕ) (lam : Fin g → ℝ) (i : Fin g) (t e x₀ y₀ η : ℝ) : Prop where
  lam_nonneg : ∀ j, 0 ≤ lam j
  sign : e = 1 ∨ e = -1
  mem_slab : e * (x₀ - centre g i) ∈ Ioo 0 (halfWidth g)
  above : halfWidth g < y₀
  level : height g lam !₂[x₀, y₀, 0] = t
  partial_y : fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 1 1) = 0
  partial_z : fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 2 1) = 0
  descends : e * fderiv ℝ (height g lam) !₂[x₀, y₀, 0] (EuclideanSpace.single 0 1) < 0
  convex : 0 < deriv (deriv fun s => height g lam !₂[x₀, s, 0]) y₀
  half : ∀ q : EuclideanSpace ℝ (Fin 3),
    e * (q 0 - centre g i) ∈ Icc 0 (halfWidth g) → 0 < q 1 →
      (height g lam q ≤ t → e * x₀ ≤ e * q 0) ∧
      (height g lam q = t → fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0 → q = !₂[x₀, y₀, 0])
  slice : ∀ q : EuclideanSpace ℝ (Fin 3), |(|q 0 - centre g i|) - halfWidth g| ≤ η →
    height g lam q = t → fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
      fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0
  region : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0 - centre g i| ≤ halfWidth g + η →
    height g lam q = t → halfWidth g < |q 1| ∧ |q 1| < 2

/-- Intervals that suit a half disc with critical point at `d` from the origin `o` of the last
time: the points of the level over `y > 0` in their box begin at the middle and reach at most `η`
past the rim, none is over the intervals of the first time, and the critical point is between
those of the last. -/
structure IsHalfDiscGrid (g : ℕ) (lam : Fin g → ℝ) (i : Fin g) (t o e d η : ℝ) {l : ℕ}
    (I : IntervalGrid (fun _ : Fin 2 => 1) l) : Prop where
  low_y : ∀ s, (I 0).hi 0 s ≤ halfWidth g
  high_y : ∀ s, 2 ≤ (I 0).lo 1 s
  low : ∀ s, (I 1).hi 0 s < d
  high : ∀ s, d < (I 1).lo 1 s
  margin : ∀ s, (I 1).hi 1 s ≤ e * (centre g i - o) + (halfWidth g + η)
  middle : ∀ q s, height g lam q = t → 0 < q 1 →
    (I 1).lo 0 s < e * (q 0 - o) → 0 ≤ e * (q 0 - centre g i)

/-- The points of a level over `y > 0` in a box, in the coordinates of the square. -/
def halfDiscSet (g : ℕ) (lam : Fin g → ℝ) (t o e : ℝ) {l : ℕ}
    (I : IntervalGrid (fun _ : Fin 2 => 1) l) : Set (Point 2 l) :=
  {p | timeParam p ∈ I.box ∧
    ∃ q, height g lam q = t ∧ 0 < q 1 ∧ p.1 = inclLinear 2 1 (squarePoint o e q)}

variable {lam : Fin g → ℝ} {i : Fin g} {t o e x₀ y₀ η : ℝ} {l : ℕ}
  {I : IntervalGrid (fun _ : Fin 2 => 1) l}

/-- The members have no height but the first. -/
theorem halfDiscSet_height_eq_zero {p : Point 2 l} (hp : p ∈ halfDiscSet g lam t o e I) (j : ℕ)
    (hj : 1 ≤ j) : p.1.1 j = 0 := by
  obtain ⟨-, q, -, -, hq⟩ := hp
  simp [hq, inclLinear, Nat.one_le_iff_ne_zero.1 hj]

/-- Near a point of the member the level is in it. -/
theorem eventually_mem_halfDiscSet {q : EuclideanSpace ℝ (Fin 3)} {s : Canon.TopologicalSimplex l}
    (hq : 0 < q 1) (hbox : timeParam (inclPoint 1 (squarePoint o e q, s)) ∈ I.box) :
    ∀ᶠ q' in 𝓝 q, height g lam q' = t →
      inclPoint 1 (squarePoint o e q', s) ∈ halfDiscSet g lam t o e I := by
  have hcont : Continuous fun q' => timeParam (inclPoint 1 (squarePoint o e q', s) : Point 2 l) :=
    continuous_timeParam.comp ((continuous_inclPoint 1).comp
      ((continuous_iff_continuousAt.2 fun q' =>
        (hasFDerivAt_squarePoint o e q').continuousAt).prodMk continuous_const))
  filter_upwards [hcont.continuousAt.eventually_mem (I.isOpen_box.mem_nhds hbox),
    (show Continuous fun q' : EuclideanSpace ℝ (Fin 3) => q' 1 by
      fun_prop).continuousAt.eventually (eventually_gt_nhds hq)] with q' hb hpos hq'
  rw [inclPoint_eq] at hb ⊢
  exact ⟨hb, q', hq', hpos, rfl⟩

/-- The distance from the middle in the direction of the half. -/
theorem IsHalfDisc.abs_eq (h : IsHalfDisc g lam i t e x₀ y₀ η) {d : ℝ} (hd : 0 ≤ e * d) :
    |d| = e * d := by
  rcases h.sign with rfl | rfl
  · rw [one_mul] at hd ⊢
    exact abs_of_nonneg hd
  · rw [neg_one_mul] at hd ⊢
    exact abs_of_nonpos (neg_nonneg.1 hd)

/-- **The points of the member.** They lie strictly between the intervals of the first time and
above the low one of the last. -/
theorem IsHalfDisc.exists_point (h : IsHalfDisc g lam i t e x₀ y₀ η)
    (hI : IsHalfDiscGrid g lam i t o e (e * (x₀ - o)) η I) {p : Point 2 l}
    (hp : p ∈ halfDiscSet g lam t o e I) :
    ∃ q, height g lam q = t ∧ 0 < q 1 ∧ inclPoint 1 (squarePoint o e q, p.2) = p ∧
      halfWidth g < q 1 ∧ q 1 < 2 ∧
      (I 1).hi 0 p.2 < e * (q 0 - o) ∧ 0 ≤ e * (q 0 - centre g i) ∧
      |q 0 - centre g i| ≤ halfWidth g + η := by
  obtain ⟨hbox, q, hq, hq₁, hpq⟩ := hp
  have h₁ := hbox 1
  simp only [timeParam, hpq] at h₁
  change e * (q 0 - o) ∈ Ioo _ _ at h₁
  have h₀ := hI.middle q p.2 hq hq₁ h₁.1
  have habs : |q 0 - centre g i| ≤ halfWidth g + η :=
    (h.abs_eq h₀).le.trans (by linarith [show e * (q 0 - o) < (I 1).hi 1 p.2 from h₁.2, hI.margin p.2])
  obtain ⟨ha, hb⟩ := h.region q habs hq
  rw [abs_of_pos hq₁] at ha hb
  refine ⟨q, hq, hq₁, by rw [inclPoint_eq]; exact Prod.ext hpq.symm rfl, ha, hb,
    (hI.low p.2).trans_le ?_, h₀, habs⟩
  rcases le_or_gt (e * (q 0 - centre g i)) (halfWidth g) with hle | hgt
  · linarith [(h.half q ⟨h₀, hle⟩ hq₁).1 hq.le]
  · linarith [h.mem_slab.2]

/-- The one point of the member without derivative along the slice. -/
theorem IsHalfDisc.eq_of_partial_eq_zero (h : IsHalfDisc g lam i t e x₀ y₀ η)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : height g lam q = t) (hq₁ : 0 < q 1)
    (h₀ : 0 ≤ e * (q 0 - centre g i)) (habs : |q 0 - centre g i| ≤ halfWidth g + η)
    (hy : fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0)
    (hz : fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0) : q = !₂[x₀, y₀, 0] := by
  rcases le_or_gt (e * (q 0 - centre g i)) (halfWidth g) with hle | hgt
  · exact (h.half q ⟨h₀, hle⟩ hq₁).2 hq hy hz
  · rw [h.abs_eq h₀] at habs
    rcases h.slice q (by rw [h.abs_eq h₀, abs_le]; constructor <;> linarith) hq with h' | h'
    exacts [absurd hy h', absurd hz h']

variable (z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌)

/-- **The square of a half disc is joined to the standard disc**: every oriented square whose
member is the part of the level over `y > 0` in suitable intervals. -/
theorem π₀_mk_eq_orientedDisc_of_halfDisc (h : IsHalfDisc g lam i t e x₀ y₀ η)
    (hI : IsHalfDiscGrid g lam i t o e (e * (x₀ - o)) η z.1.intervals)
    (htotal : z.1.total = halfDiscSet g lam t o e z.1.intervals) :
    SSet.π₀.mk z = SSet.π₀.mk orientedDisc := by
  have hee : e * e = 1 := by rcases h.sign with rfl | rfl <;> ring
  have he₀ : e ≠ 0 := fun h => by simp [h] at hee
  let pt : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  have hs : ∀ s : Canon.TopologicalSimplex (⦋0⦌ : SimplexCategory).len, s = pt := fun s =>
    Subsingleton.elim (α := Canon.TopologicalSimplex 0) s pt
  -- the chart
  obtain ⟨U, X, hU, hpU, hXs, hX₀, hX', hX'', hXt, -⟩ := exists_halfDisc_chart h.lam_nonneg
    (le_of_lt (by rw [h.abs_eq h.mem_slab.1.le]; exact h.mem_slab.2)) h.above h.level h.partial_y
    h.partial_z h.descends h.convex
  let π : (Fin 2 → ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
      (ContinuousLinearMap.proj 1)
  let ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ) × (Fin 2 → ℝ) :=
    fun y => squarePoint o e (graphPoint (π y, X (π y)))
  have hψ₁ : ∀ y, (ψ y).2 1 = e * (X (π y) - o) := fun y => by
    simp [ψ, squarePoint, graphPoint_apply]
  have hψ₀ : ∀ y, (ψ y).2 0 = y 0 ∧ (ψ y).1 0 = y 1 := fun y => by
    simp [ψ, π, squarePoint, graphPoint_apply]
  let D := π ⁻¹' U ∩ (fun y => (y 0, e * (X (π y) - o))) ⁻¹'
    (Ioo (max 0 ((z.1.intervals 0).lo 0 pt)) ((z.1.intervals 0).hi 1 pt) ×ˢ
      Ioo ((z.1.intervals 1).lo 0 pt) ((z.1.intervals 1).hi 1 pt))
  have hXd : ∀ y ∈ π ⁻¹' U, ContDiffAt ℝ ∞ (fun y => X (π y)) y := fun y hy =>
    (hXs.contDiffAt (hU.mem_nhds hy)).comp y π.contDiff.contDiffAt
  have hD : IsOpen D := by
    refine ContinuousOn.isOpen_inter_preimage (fun y hy => ?_) (hU.preimage π.continuous)
      (isOpen_Ioo.prod isOpen_Ioo)
    exact ((continuous_apply 0).continuousAt.prodMk
      (((hXd y hy).continuousAt.sub continuousAt_const).const_mul e)).continuousWithinAt
  let y₁ : Fin 2 → ℝ := ![y₀, 0]
  have hπ₁ : π y₁ = (y₀, 0) := by simp [π, y₁]
  have hψy : squarePoint o e !₂[x₀, y₀, 0] = ψ y₁ := by
    simp [ψ, hπ₁, hX₀, graphPoint_apply]
  have hy₁ : y₁ ∈ D := by
    refine ⟨show π y₁ ∈ U by rwa [hπ₁], ?_⟩
    have hd : e * (x₀ - o) < (z.1.intervals 1).hi 1 pt :=
      (hI.high pt).trans ((z.1.intervals 1).lo_lt_hi 1 pt)
    have hslab := h.region !₂[x₀, y₀, 0] (show |x₀ - centre g i| ≤ halfWidth g + η from
      (h.abs_eq h.mem_slab.1.le).le.trans (by linarith [hI.margin pt])) h.level
    have hy₂ : y₀ < 2 := lt_of_abs_lt hslab.2
    have := (z.1.intervals 0).lo_lt_hi 0 pt
    have := (z.1.intervals 0).lo_lt_hi 1 pt
    have := (z.1.intervals 1).lo_lt_hi 0 pt
    have := halfWidth_pos i
    have hy₀' : y₁ 0 = y₀ := rfl
    simp only [mem_preimage, hπ₁, hX₀, Set.mem_prod, mem_Ioo, max_lt_iff, hy₀']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, hd⟩ <;>
      linarith [hI.low_y pt, hI.high_y pt, hI.low pt, h.above]
  have hmem : ∀ y ∈ D, ∀ s, inclPoint 1 (ψ y, s) ∈ z.1.total := by
    rintro y ⟨hyU, hy0, hy1⟩ s
    rw [inclPoint_eq]
    rw [htotal]
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      graphPoint (π y, X (π y)), ?_, ?_, rfl⟩
    · simp only [timeParam]
      rw [hs s]
      change (ψ y).2 0 ∈ Ioo _ _
      rw [(hψ₀ y).1]
      exact ⟨(le_max_right _ _).trans_lt hy0.1, hy0.2⟩
    · simp only [timeParam]
      rw [hs s]
      change (ψ y).2 1 ∈ Ioo _ _
      rwa [hψ₁]
    · rw [graphPoint_apply]
      exact hXt _ hyU
    · simpa [graphPoint_apply, π] using (le_max_left _ _).trans_lt hy0.1
  have hψd : ∀ y ∈ π ⁻¹' U, HasFDerivAt ψ ((squareLinear e).comp (graphPoint.comp
      (π.prod ((fderiv ℝ X (π y)).comp π)))) y := fun y hy =>
    (hasFDerivAt_squarePoint o e _).comp y (graphPoint.hasFDerivAt.comp y
      (π.hasFDerivAt.prodMk (((hXs.contDiffAt (hU.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.comp y π.hasFDerivAt)))
  have hψs : ContDiffOn ℝ ∞ ψ D := fun y hy => by
    have h : ContDiffAt ℝ ∞ ψ y := by
      simp only [ψ, squarePoint_eq]
      exact (((squareLinear e).comp graphPoint).contDiff.contDiffAt.comp y
        (π.contDiff.contDiffAt.prodMk (hXd y hy.1))).add contDiffAt_const
    exact h.contDiffWithinAt
  have hinj : InjOn ψ D := fun y _ w _ h => by
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · rw [← (hψ₀ y).1, h, (hψ₀ w).1]
    · rw [← (hψ₀ y).2, h, (hψ₀ w).2]
  have himm : ∀ y ∈ D, Function.Injective (fderiv ℝ ψ y) := fun y hy v w h => by
    rw [(hψd y hy.1).fderiv] at h
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [squareLinear_apply, graphPoint_apply, π] using congrArg (fun u => u.2 0) h
    · simpa [squareLinear_apply, graphPoint_apply, π] using congrArg (fun u => u.1 0) h
  have hlast : (fun y => (ψ y).2 1) = fun y => e * (X (π y) - o) := funext hψ₁
  have hfirstd : ∀ y ∈ π ⁻¹' U, fderiv ℝ (fun y => e * (X (π y) - o)) y =
      e • (fderiv ℝ X (π y)).comp π := fun y hy =>
    ((((hXs.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.comp y
      π.hasFDerivAt).sub_const _ |>.const_mul e).fderiv
  have hcrit : fderiv ℝ (fun y => (ψ y).2 1) y₁ = 0 := by
    rw [hlast, hfirstd _ hy₁.1, hπ₁, hX']
    simp
  have hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ fun y => (ψ y).2 1) y₁ v v := fun v hv => by
    have hXX : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) (π y₁)) (π y₁) :=
      (((hXs.contDiffAt (hU.mem_nhds hy₁.1)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    have h : HasFDerivAt (fun y => e • (fderiv ℝ X (π y)).comp π) _ y₁ :=
      (((hXX.comp y₁ π.hasFDerivAt)).clm_comp (hasFDerivAt_const π y₁)).const_smul e
    have heq : fderiv ℝ (fun y => e * (X (π y) - o)) =ᶠ[𝓝 y₁]
        fun y => e • (fderiv ℝ X (π y)).comp π :=
      eventually_of_mem ((hU.preimage π.continuous).mem_nhds hy₁.1) hfirstd
    rw [hlast, heq.fderiv_eq, h.fderiv]
    have hπv : π v ≠ 0 := fun h0 => hv (funext (Fin.forall_fin_two.2
      ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩))
    simpa [hπ₁] using hX'' _ hπv
  -- the one critical point
  refine π₀_mk_eq_orientedDisc_of_minimum z hD hψs hinj himm hmem hy₁ hcrit hpos
    (fun p hp hns => ?_) (fun p hp => ?_) (fun p hp => ?_)
  all_goals
    rw [htotal] at hp
    obtain ⟨q, hq, hq₁, hpq, hay, hy₂, hlow, h₀, habs⟩ := h.exists_point hI hp
    rw [← hpq]
  · by_cases hd : fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) = 0 ∧
        fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) = 0
    · rw [inclPoint_eq, h.eq_of_partial_eq_zero hq hq₁ h₀ habs hd.1 hd.2, hψy]
    · refine absurd ?_ hns
      rw [htotal, ← hpq]
      exact surjectsOntoTimesFrom_of_partial (contDiff_height h.lam_nonneg) he₀
        (fun p' hp' => halfDiscSet_height_eq_zero hp') hq
        (eventually_mem_halfDiscSet hq₁ (hpq.symm ▸ hp.1)) (not_and_or.1 hd)
  · change CobordismLow.Sites.IsBetween _ (q 1) p.2
    refine Fin.forall_fin_two.2 ⟨fun hj => ?_, fun hj => ?_⟩
    · linarith [hj.2, hI.low_y p.2]
    · linarith [hj.1, hI.high_y p.2]
  · exact hlow

end FusionFieldTheory.Handles.Tower
