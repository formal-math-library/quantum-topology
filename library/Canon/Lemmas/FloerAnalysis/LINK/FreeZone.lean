/-
The chart of the zone of a small free pair and the field on it.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeNeckModel
import Canon.Lemmas.FloerAnalysis.LINK.FreeTwist
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairLift
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPath

/-!
# The zone of a small free pair

The zone consists of the tuples with one point `a` about `t ^ 10 ≤ ‖a‖ ≤ 2 t ^ 10`, one point
`w` about `t ^ 32 ≤ ‖w‖ ≤ t ^ 28` and the others far from the disc.  Its chart is that of the
zone of a long neck, `w` being read through the translation chart of the torus at one point,
whose differential is the identity.

## Main definitions

* `FloerAnalysis.Link.freeZoneChart`, `FloerAnalysis.Link.freeCore`: the chart and its core.
* `FloerAnalysis.Link.freeField`: the twist cut off by the others and by `‖w‖`.
* `FloerAnalysis.Link.freeBase`, `FloerAnalysis.Link.freePath`: the two paths.

## Main results

* `FloerAnalysis.Link.IsFreeInput.freePath_formula`: the path at an ordered tuple of the zone.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open FloerAnalysis.Stab

/-- The translation chart of the torus has the identity as differential. -/
theorem planeDeriv_torusChart {y : AngleTorus} (hy : y ∈ (AngleTorus.chart torusCenter).source)
    (v : ℂ) : Stab.planeDeriv (AngleTorus.chart torusCenter) y v = v := by
  refine Eq.trans ?_ (trivializationAt_torus_apply (⟨y, v⟩ : TangentBundle 𝓘(ℝ, ℂ) AngleTorus) hy)
  have h : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : AngleTorus → Type _)
      torusCenter).continuousLinearMapAt ℝ y =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) torusCenter) y :=
    TangentBundle.continuousLinearMapAt_trivializationAt hy
  exact (ContinuousLinearMap.ext_iff.1 h.symm v).trans
    ((trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ) : AngleTorus → Type _)
      torusCenter).continuousLinearMapAt_apply_of_mem ℝ hy v)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1) (t : ℝ)

/-! ### The pieces -/

/-- The coordinate on the annulus of the first point of the zone. -/
def zoneAnnulus : OpenPartialHomeomorph X ℂ :=
  (c.coord 0).trans (OpenPartialHomeomorph.ofSet {ζ : ℂ | t ^ 10 / 2 < ‖ζ‖ ∧ ‖ζ‖ < 3 * t ^ 10}
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))

/-- The second point of the zone, read through the chart of the torus. -/
def zonePoint : OpenPartialHomeomorph AngleTorus X :=
  ((AngleTorus.chart torusCenter).trans
    (OpenPartialHomeomorph.ofSet {u : ℂ | t ^ 32 / 2 < ‖u‖ ∧ ‖u‖ < 2 * t ^ 28}
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)))).trans (c.coord 0).symm

omit [RiemannSurface X] in
/-- The coordinate on the annulus is holomorphic both ways. -/
theorem contMDiffOn_zoneAnnulus :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (zoneAnnulus c t) (zoneAnnulus c t).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (zoneAnnulus c t).symm (zoneAnnulus c t).target :=
  ⟨(contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0)).mono inter_subset_left,
    (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)).mono fun _ hz => hz.2⟩

omit [RiemannSurface X] in
/-- The second point is holomorphic in the chart both ways. -/
theorem contMDiffOn_zonePoint :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (zonePoint c t) (zonePoint c t).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (zonePoint c t).symm (zonePoint c t).target := by
  have hT : AngleTorus.chart torusCenter ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω AngleTorus :=
    IsManifold.chart_mem_maximalAtlas torusCenter
  exact ⟨(contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0)).comp
      ((contMDiffOn_of_mem_maximalAtlas hT).mono fun _ hy => hy.1.1) fun _ hy => hy.2,
    (contMDiffOn_symm_of_mem_maximalAtlas hT).comp
      ((contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0)).mono fun _ hz => hz.1) fun _ hz => hz.2.2⟩

omit [RiemannSurface X] in
/-- An outer piece is holomorphic both ways. -/
theorem contMDiffOn_coordOuter (ρ : ℝ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (coordOuter c ρ) (coordOuter c ρ).source ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (coordOuter c ρ).symm (coordOuter c ρ).target :=
  ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn⟩

omit [RiemannSurface X] in
/-- An outer piece has the identity as differential. -/
theorem planeDeriv_coordOuter (ρ : ℝ) (x : X) (v : ℂ) : Stab.planeDeriv (coordOuter c ρ) x v = v :=
  ContinuousLinearMap.ext_iff.1 (mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := x)) v

omit [RiemannSurface X] in
/-- The derivatives of the coordinate and of its inverse undo each other. -/
theorem planeDeriv_coord_inverse {x : X} (hx : x ∈ (c.coord 0).source) :
    (∀ v : ℂ, Stab.planeDeriv (c.coord 0).symm (c.coord 0 x) (Stab.planeDeriv (c.coord 0) x v) = v) ∧
      ∀ v : ℂ, Stab.planeDeriv (c.coord 0) x (Stab.planeDeriv (c.coord 0).symm (c.coord 0 x) v) = v :=
  chartDeriv_inverse (IM := 𝓘(ℝ, ℂ))
    (contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (c.coord_mem 0)))
    (contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0))) hx

variable {c}

/-- A point that is not in the closed disc is in the outer piece. -/
theorem mem_coordOuter (hc : (c.coord 0).target = ball 0 4) {ρ : ℝ} (hρ : ρ < 4) {a : X}
    (ha : a ∈ (c.coord 0).source → ρ < ‖c.coord 0 a‖) : a ∈ (coordOuter c ρ).target := by
  intro hcl
  have hsub : closedBall (0 : ℂ) ρ ⊆ (c.coord 0).target := hc ▸ closedBall_subset_ball hρ
  have hclosed : IsClosed ((c.coord 0).symm '' closedBall 0 ρ) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((c.coord 0).continuousOn_symm.mono hsub)).isClosed
  obtain ⟨w, hw, rfl⟩ := closure_minimal (fun x hx => show x ∈ (c.coord 0).symm '' closedBall 0 ρ
    from ⟨c.coord 0 x, ball_subset_closedBall hx.2, (c.coord 0).left_inv hx.1⟩) hclosed hcl
  have := ha ((c.coord 0).map_target (hsub hw))
  rw [(c.coord 0).right_inv (hsub hw)] at this
  exact (mem_closedBall_zero_iff.1 hw).not_gt this

omit [RiemannSurface X] in
/-- A point of an outer piece is not in the open disc. -/
theorem le_norm_of_mem_coordOuter {ρ : ℝ} {a : X} (ha : a ∈ (coordOuter c ρ).target)
    (has : a ∈ (c.coord 0).source) : ρ ≤ ‖c.coord 0 a‖ :=
  le_of_not_gt fun h => Set.disjoint_left.1 (disjoint_coordOuter_coordDisc c ρ) ha
    ⟨has, mem_ball_zero_iff.2 h⟩

variable (c)

/-- The part for the other points: off the disc of radius two. -/
def zoneOthers : Set X := (closure (coordDisc c 2))ᶜ

omit [RiemannSurface X] in
/-- It is open. -/
theorem isOpen_zoneOthers : IsOpen (zoneOthers c) := isClosed_closure.isOpen_compl

variable {t} (ht : 0 < t) (ht2 : t < 1 / 2)

include ht ht2 in
/-- Powers of a small parameter decrease. -/
theorem pow_ordering {a b : ℕ} (hab : a < b) : 2 * t ^ b < t ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h1 : t ^ k ≤ 1 := pow_le_one₀ ht.le (by linarith)
  have h2 := pow_pos ht a
  rw [pow_succ, pow_add]
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h2.le ht.le)]

include ht ht2 in
/-- The others are off the annulus. -/
theorem disjoint_zoneOthers_zoneAnnulus :
    Disjoint (OpenPartialHomeomorph.ofSet (zoneOthers c) (isOpen_zoneOthers c)).target
      (zoneAnnulus c t).source :=
  disjoint_left.2 fun x hx ⟨hxs, hxr⟩ => hx (subset_closure ⟨hxs, mem_ball_zero_iff.2 (by
    have h2 : ‖c.coord 0 x‖ < 3 * t ^ 10 := hxr.2
    linarith [pow_ordering ht ht2 (show 0 < 10 by norm_num), pow_zero t, pow_pos ht 10])⟩)

variable [Nonempty X] {m : ℕ}

/-- The chart of the zone. -/
abbrev freeZoneChart :
    OpenPartialHomeomorph (SymmetricProductSpace X m × (ℂ × AngleTorus))
      (SymmetricProductSpace X (m + 1 + 1)) :=
  zoneChart (coordOuter c (t ^ 27)) (isOpen_coordDisc c (t ^ 27))
    (disjoint_coordOuter_coordDisc c (t ^ 27)) (zoneAnnulus c t) (isOpen_zoneOthers c)
    (disjoint_zoneOthers_zoneAnnulus c ht ht2) (zonePoint c t)

/-- The twist on the zone, cut off by the other points and by the norm of `w`. -/
def freeField (t : ℝ) (χ₃ : SymmetricProductSpace X m → ℝ)
    (q : SymmetricProductSpace X m × (ℂ × AngleTorus)) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  (χ₃ q.1 * freeKappa t ‖AngleTorus.chart torusCenter q.2.2‖) •
    pairTwist (freeBeta t) (q.2.1, AngleTorus.chart torusCenter q.2.2)

/-- The split path of the disc `‖ζ‖ < t ^ 6`. -/
abbrev freeBase (t : ℝ) (χ : X → ℝ) {d : ℕ}
    (J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace X (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y :=
  splitPath (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
    (disjoint_coordOuter_coordDisc c (t ^ 6)) χ J

/-- **The path of a small free pair**: the split path twisted on the zone. -/
def freePath (χ : X → ℝ) (χ₃ : SymmetricProductSpace X m → ℝ)
    (J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x) :
    ℝ → ∀ y : SymmetricProductSpace X (m + 1 + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y :=
  zonePath (coordOuter c (t ^ 27)) (isOpen_coordDisc c (t ^ 27))
    (disjoint_coordOuter_coordDisc c (t ^ 27)) (zoneAnnulus c t) (isOpen_zoneOthers c)
    (disjoint_zoneOthers_zoneAnnulus c ht ht2) (zonePoint c t) (freeBase c t χ J)
    (freeField t χ₃)

/-- The core of the zone: the others in `K₃`, `a` and `w` in the closed annuli of the cut-offs. -/
def freeCore (t : ℝ) (K₃ : Set (SymmetricProductSpace X m)) :
    Set (SymmetricProductSpace X m × (ℂ × AngleTorus)) :=
  K₃ ×ˢ ({ζ : ℂ | t ^ 10 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * t ^ 10} ×ˢ
    ((AngleTorus.chart torusCenter).symm '' {u : ℂ | t ^ 32 ≤ ‖u‖ ∧ ‖u‖ ≤ t ^ 28}))

/-- The data of a zone: the disc has radius four, the parameter is small and `χ₃` is a cut-off of
the other points that vanishes off a compact set of tuples of distinct points far away. -/
structure IsFreeInput (t : ℝ) (χ₃ : SymmetricProductSpace X m → ℝ)
    (K₃ : Set (SymmetricProductSpace X m)) : Prop where
  /-- The image of the coordinate. -/
  target : (c.coord 0).target = ball 0 4
  /-- The parameter is positive. -/
  pos : 0 < t
  /-- It is less than one half. -/
  lt_half : t < 1 / 2
  /-- The cut-off is smooth. -/
  contMDiff_others : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃
  /-- It lies between zero and one. -/
  others_mem : ∀ x, χ₃ x ∈ Icc (0 : ℝ) 1
  /-- It vanishes off the compact set. -/
  others_eq_zero : ∀ x ∉ K₃, χ₃ x = 0
  /-- The set is compact. -/
  isCompact : IsCompact K₃
  /-- Its tuples have distinct points. -/
  nodup : ∀ x ∈ K₃, (points x).Nodup
  /-- Their points are outside the disc of radius three. -/
  far : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ (c.coord 0).source → 3 < ‖c.coord 0 a‖

namespace IsFreeInput

variable {c} {χ₃ : SymmetricProductSpace X m → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)} (h : IsFreeInput c t χ₃ K₃)
include h

/-- The others of a tuple of the compact set are in the part for them. -/
theorem mem_zoneOthers {x : SymmetricProductSpace X m} (hx : x ∈ K₃) {a : X} (ha : a ∈ points x) :
    a ∈ zoneOthers c :=
  mem_coordOuter h.target (by norm_num) fun has => by linarith [h.far x hx a ha has]

/-- **The domain of the chart of the zone.** -/
theorem mem_source_iff {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} :
    q ∈ (freeZoneChart c h.pos h.lt_half).source ↔ (∀ a ∈ points q.1, a ∈ zoneOthers c) ∧
      (t ^ 10 / 2 < ‖q.2.1‖ ∧ ‖q.2.1‖ < 3 * t ^ 10) ∧
      q.2.2 ∈ (AngleTorus.chart torusCenter).source ∧
      (t ^ 32 / 2 < ‖AngleTorus.chart torusCenter q.2.2‖ ∧
        ‖AngleTorus.chart torusCenter q.2.2‖ < 2 * t ^ 28) := by
  refine (mem_zoneChart_source _ _ _ _ _ _ _).trans ?_
  have hp := fun a b (hab : a < b) => pow_ordering h.pos h.lt_half (a := a) (b := b) hab
  constructor
  · rintro ⟨hx, hζ, -, ⟨⟨hy, hu⟩, -⟩, -⟩
    exact ⟨fun a ha => (hx a ha).1, hζ.1, hy, hu⟩
  · rintro ⟨hx, hζ, hy, hu⟩
    have hzero := pow_zero t
    have hζt : q.2.1 ∈ (c.coord 0).target := by
      rw [h.target, mem_ball_zero_iff]; linarith [hp 0 10 (by norm_num), hζ.2]
    have hut : AngleTorus.chart torusCenter q.2.2 ∈ (c.coord 0).target := by
      rw [h.target, mem_ball_zero_iff]; linarith [hp 0 28 (by norm_num), hu.2]
    refine ⟨fun a ha => ⟨hx a ha, mem_coordOuter h.target ?_ fun has => ?_⟩, ⟨hζ, hζt⟩,
      mem_coordOuter h.target ?_ fun has => ?_, ⟨⟨hy, hu⟩, hut⟩, ?_⟩
    · linarith [hp 0 27 (by norm_num)]
    · linarith [le_norm_of_mem_coordOuter (ρ := 2) (hx a ha) has, hp 0 27 (by norm_num)]
    · linarith [hp 0 27 (by norm_num)]
    · show t ^ 27 < ‖c.coord 0 ((c.coord 0).symm q.2.1)‖
      rw [(c.coord 0).right_inv hζt]
      linarith [hp 11 27 (by norm_num), hp 10 11 (by norm_num), hζ.1]
    · refine ⟨(c.coord 0).map_target hut, mem_ball_zero_iff.2 ?_⟩
      show ‖c.coord 0 ((c.coord 0).symm (AngleTorus.chart torusCenter q.2.2))‖ < t ^ 27
      rw [(c.coord 0).right_inv hut]
      linarith [hp 27 28 (by norm_num), hu.2]

/-- The points of a value of the chart, and the values of the coordinate at the two of them. -/
theorem points_eq {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) :
    ∃ b ∈ (c.coord 0).source, ∃ a ∈ (c.coord 0).source,
      c.coord 0 b = AngleTorus.chart torusCenter q.2.2 ∧ c.coord 0 a = q.2.1 ∧
      points (freeZoneChart c h.pos h.lt_half q) = b ::ₘ a ::ₘ points q.1 := by
  obtain ⟨-, hζ, -, hy, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
  refine ⟨_, (c.coord 0).map_target hy.2, _, (c.coord 0).map_target hζ.2,
    (c.coord 0).right_inv hy.2, (c.coord 0).right_inv hζ.2, ?_⟩
  rw [points_zoneChart]
  show _ ::ₘ _ ::ₘ Multiset.map id _ = _
  rw [Multiset.map_id]
  rfl

/-- The core lies in the domain. -/
theorem core_subset : freeCore t K₃ ⊆ (freeZoneChart c h.pos h.lt_half).source := by
  rintro ⟨x, ζ, _⟩ ⟨hx, ⟨hζ₁, hζ₂⟩, u, ⟨hu₁, hu₂⟩, rfl⟩
  have hp := fun a b (hab : a < b) => pow_ordering h.pos h.lt_half (a := a) (b := b) hab
  have hu1 : ‖u‖ < 1 := by linarith [hp 0 28 (by norm_num), pow_zero t, pow_pos h.pos 28]
  have hut : u ∈ (AngleTorus.chart torusCenter).target :=
    ⟨abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hu1.trans (by linarith [Real.pi_gt_three]))),
      abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hu1.trans (by linarith [Real.pi_gt_three])))⟩
  refine (h.mem_source_iff).2 ⟨fun a => h.mem_zoneOthers hx, ⟨?_, ?_⟩,
    (AngleTorus.chart torusCenter).map_target hut, ?_⟩
  · linarith [pow_pos h.pos 10]
  · linarith [pow_pos h.pos 10]
  · rw [show ((AngleTorus.chart torusCenter) ((AngleTorus.chart torusCenter).symm u)) = u from
      (AngleTorus.chart torusCenter).right_inv hut]
    exact ⟨by linarith [pow_pos h.pos 32], by linarith [pow_pos h.pos 28]⟩

/-- The core is compact. -/
theorem isCompact_core : IsCompact (freeCore t K₃) := by
  have hK : ∀ a b : ℝ, IsCompact {u : ℂ | a ≤ ‖u‖ ∧ ‖u‖ ≤ b} := fun a b =>
    (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun u hu => mem_closedBall_zero_iff.2 hu.2
  refine h.isCompact.prod ((hK _ _).prod ((hK _ _).image_of_continuousOn
    ((AngleTorus.chart torusCenter).continuousOn_symm.mono fun u hu => ?_)))
  have hu1 : ‖u‖ < 1 := by
    linarith [hu.2, pow_ordering h.pos h.lt_half (show 0 < 28 by norm_num), pow_zero t,
      pow_pos h.pos 28]
  exact ⟨abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hu1.trans (by linarith [Real.pi_gt_three]))),
    abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hu1.trans (by linarith [Real.pi_gt_three])))⟩

/-- Two coordinates of the zone have the second small against the first. -/
theorem small_of_mem {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) :
    freeBeta t ‖q.2.1‖ ∈ Icc (0 : ℝ) 1 ∧
      2 * ‖AngleTorus.chart torusCenter q.2.2‖ ≤ ‖q.2.1‖ ∧ q.2.1 ≠ 0 := by
  obtain ⟨-, ⟨h1, -⟩, -, -, h2⟩ := (h.mem_source_iff).1 hq
  refine ⟨freeBeta_mem _ _, ?_, norm_pos_iff.1 (by linarith [pow_pos h.pos 10])⟩
  linarith [pow_ordering h.pos h.lt_half (show 27 < 28 by norm_num),
    pow_ordering h.pos h.lt_half (show 26 < 27 by norm_num),
    pow_ordering h.pos h.lt_half (show 10 < 26 by norm_num), pow_pos h.pos 28]

/-- The field is bounded by the derivative of the cut-off times `t ^ 28`. -/
theorem norm_field_le {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) {B : ℝ}
    (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10) :
    ‖freeField t χ₃ q‖ ≤ 4 * B * t ^ 18 := by
  obtain ⟨hβ, hw, ha⟩ := h.small_of_mem hq
  obtain ⟨-, -, -, -, h2⟩ := (h.mem_source_iff).1 hq
  have hB0 : 0 ≤ B / t ^ 10 := (abs_nonneg _).trans (hB 0)
  rw [freeField, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (h.others_mem _).1 (freeKappa_mem _ _).1)]
  refine (mul_le_of_le_one_left (norm_nonneg (pairTwist (freeBeta t) _))
    (mul_le_one₀ (h.others_mem _).2 (freeKappa_mem _ _).1 (freeKappa_mem _ _).2)).trans ?_
  refine (norm_pairTwist_le (q := (q.2.1, AngleTorus.chart torusCenter q.2.2)) hβ hw ha).trans ?_
  calc 2 * |deriv (freeBeta t) ‖q.2.1‖| * ‖AngleTorus.chart torusCenter q.2.2‖
      ≤ 2 * (B / t ^ 10) * (2 * t ^ 28) := by
        gcongr
        exact hB _
    _ = 4 * B * t ^ 18 := by
        have := (pow_pos h.pos 10).ne'
        field_simp
        ring

/-- Off the core the field is zero. -/
theorem field_eq_zero {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) (hqK : q ∉ freeCore t K₃) :
    freeField t χ₃ q = 0 := by
  have ht1 : t < 1 := by linarith [h.lt_half]
  by_cases hx : q.1 ∈ K₃
  swap
  · rw [freeField, h.others_eq_zero _ hx, zero_mul]
    exact zero_smul ℝ (pairTwist (freeBeta t) _)
  by_cases hζ : ‖q.2.1‖ ∈ Icc (t ^ 10) (2 * t ^ 10)
  swap
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [freeField, pairTwist_apply, deriv_freeBeta_eq_zero h.pos hζ]
  by_cases hu : ‖AngleTorus.chart torusCenter q.2.2‖ ∈ Ioo (t ^ 32) (t ^ 28)
  · exact absurd ⟨hx, hζ, _, ⟨hu.1.le, hu.2.le⟩,
      (AngleTorus.chart torusCenter).left_inv ((h.mem_source_iff).1 hq).2.2.1⟩ hqK
  · rw [freeField, freeKappa_eq_zero h.pos ht1 hu, mul_zero]
    exact zero_smul ℝ (pairTwist (freeBeta t) _)

/-- The field is smooth on the domain. -/
theorem contMDiffOn_field :
    ContMDiffOn (zoneModel m) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞ (freeField t χ₃)
      (freeZoneChart c h.pos h.lt_half).source := by
  intro q hq
  obtain ⟨hβ, hw, ha⟩ := h.small_of_mem hq
  obtain ⟨-, -, hy, hu, -⟩ := (h.mem_source_iff).1 hq
  have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (AngleTorus.chart torusCenter) q.2.2 :=
    (contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (IsManifold.chart_mem_maximalAtlas torusCenter))).contMDiffAt
        ((AngleTorus.chart torusCenter).open_source.mem_nhds hy)
  have hu' : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℂ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        AngleTorus.chart torusCenter q.2.2) q :=
    hchart.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)
  have h₁ : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℝ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => χ₃ q.1) q :=
    h.contMDiff_others.contMDiffAt.comp q contMDiffAt_fst
  have h₂ : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℝ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        freeKappa t ‖AngleTorus.chart torusCenter q.2.2‖) q :=
    ContMDiffAt.comp q (g := fun u : ℂ => freeKappa t ‖u‖)
      (f := fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        AngleTorus.chart torusCenter q.2.2)
      (ContDiffAt.contMDiffAt (ContDiffAt.comp (AngleTorus.chart torusCenter q.2.2)
        (g := freeKappa t) (f := fun u : ℂ => ‖u‖) (contDiff_freeKappa t).contDiffAt
        (contDiffAt_norm ℝ (norm_pos_iff.1 (by linarith [pow_pos h.pos 32]))))) hu'
  have h₃ : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℂ × ℂ →L[ℝ] ℂ × ℂ) ∞
      (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        pairTwist (freeBeta t) (q.2.1, AngleTorus.chart torusCenter q.2.2)) q := by
    have hP : ContDiffAt ℝ ∞ (pairTwist (freeBeta t))
        ((q.2.1, AngleTorus.chart torusCenter q.2.2) : ℂ × ℂ) :=
      contDiffAt_pairTwist (q := (q.2.1, AngleTorus.chart torusCenter q.2.2))
        (contDiff_freeBeta t) hβ hw ha
    have ha' : ContMDiffAt (zoneModel m) 𝓘(ℝ, ℂ) ∞
        (fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) => q.2.1) q :=
      contMDiffAt_fst.comp q contMDiffAt_snd
    exact ContDiffAt.comp_contMDiffAt (x := q)
      (f := fun q : SymmetricProductSpace X m × (ℂ × AngleTorus) =>
        (q.2.1, AngleTorus.chart torusCenter q.2.2)) hP (ha'.prodMk_space hu')
  exact ((h₁.mul h₂).smul h₃).contMDiffWithinAt

/-- The frame of the second point of the zone is that of the coordinate. -/
theorem planeDeriv_zonePoint {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) (v : ℂ) :
    Stab.planeDeriv (zonePoint c t) q.2.2 v =
      Stab.planeDeriv (c.coord 0).symm (AngleTorus.chart torusCenter q.2.2) v := by
  obtain ⟨-, -, -, ⟨⟨hy, -⟩, hut⟩, -⟩ := (mem_zoneChart_source _ _ _ _ _ _ _).1 hq
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.coord 0).symm
      (AngleTorus.chart torusCenter q.2.2) :=
    ((contMDiffOn_real (contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem 0))).mdifferentiableOn
      (by simp)).mdifferentiableAt ((c.coord 0).open_target.mem_nhds hut)
  have hch : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (AngleTorus.chart torusCenter) q.2.2 :=
    ((contMDiffOn_real (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
      (IsManifold.chart_mem_maximalAtlas torusCenter))).mdifferentiableOn
      (by simp)).mdifferentiableAt ((AngleTorus.chart torusCenter).open_source.mem_nhds hy)
  have e := ContinuousLinearMap.ext_iff.1 (mfderiv_comp q.2.2 hsymm hch) v
  refine e.trans ?_
  show Stab.planeDeriv (c.coord 0).symm _ (Stab.planeDeriv (AngleTorus.chart torusCenter) q.2.2 v) = _
  rw [planeDeriv_torusChart hy]

set_option maxHeartbeats 1000000 in
/-- **The path at an ordered tuple of the zone**: `i` on the others and the conjugate of `i` by
the field on the two coordinates. -/
theorem freePath_formula {χ : X → ℝ}
    {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
    (s : ℝ) {p : Fin (m + 1 + 1) → X} {j : Fin (m + 1 + 1)} {i : Fin (m + 1)}
    (hr : SymmetricProductSpace.mk (fun k => p (j.succAbove (i.succAbove k))) ∈ K₃)
    (hi : p (j.succAbove i) ∈ (c.coord 0).source) (hj : p j ∈ (c.coord 0).source)
    (hni : ‖c.coord 0 (p (j.succAbove i))‖ ∈ Icc (t ^ 10) (2 * t ^ 10))
    (hnj : ‖c.coord 0 (p j)‖ ∈ Icc (t ^ 32) (t ^ 28)) (v w : Fin (m + 1 + 1) → ℂ)
    (hw : freePath c h.pos h.lt_half χ χ₃ J s (SymmetricProductSpace.mk p) (mkDeriv p v) =
      mkDeriv p w) :
    (∀ k, w (j.succAbove (i.succAbove k)) = Complex.I * v (j.succAbove (i.succAbove k))) ∧
      (Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (w (j.succAbove i)),
          Stab.planeDeriv (c.coord 0) (p j) (w j)) =
        conjI ((χ₃ (SymmetricProductSpace.mk fun k => p (j.succAbove (i.succAbove k))) *
            freeKappa t ‖c.coord 0 (p j)‖) •
            pairTwist (freeBeta t) (c.coord 0 (p (j.succAbove i)), c.coord 0 (p j)))
          (Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (v (j.succAbove i)),
            Stab.planeDeriv (c.coord 0) (p j) (v j)) := by
  set r : Fin m → X := fun k => p (j.succAbove (i.succAbove k)) with hrdef
  set ζ := c.coord 0 (p (j.succAbove i)) with hζdef
  set u := c.coord 0 (p j) with hudef
  set y := (AngleTorus.chart torusCenter).symm u with hydef
  have hqK : (SymmetricProductSpace.mk r, (ζ, y)) ∈ freeCore t K₃ :=
    ⟨hr, hni, u, hnj, rfl⟩
  set q : SymmetricProductSpace X m × (ℂ × AngleTorus) := (SymmetricProductSpace.mk r, (ζ, y))
  have hq : q ∈ (freeZoneChart c h.pos h.lt_half).source := h.core_subset hqK
  have hcu : AngleTorus.chart torusCenter y = u := by
    refine (AngleTorus.chart torusCenter).right_inv ?_
    have hu1 : ‖u‖ < 1 := by
      linarith [hnj.2, pow_ordering h.pos h.lt_half (show 0 < 28 by norm_num), pow_zero t,
        pow_pos h.pos 28]
    exact ⟨abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt
        (hu1.trans (by linarith [Real.pi_gt_three]))),
      abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt
        (hu1.trans (by linarith [Real.pi_gt_three])))⟩
  -- the permutation
  let e : Fin (m + 1 + 1) → Fin (m + 1 + 1) :=
    Fin.cons j fun k => j.succAbove ((Fin.cons i i.succAbove : Fin (m + 1) → Fin (m + 1)) k)
  have he : Function.Injective e := Fin.cons_injective_iff.2
    ⟨by rintro ⟨k, hk⟩; exact Fin.succAbove_ne j _ hk,
      Fin.succAbove_right_injective.comp (Fin.cons_injective_iff.2
        ⟨by rintro ⟨k, hk⟩; exact Fin.succAbove_ne i _ hk, Fin.succAbove_right_injective⟩)⟩
  let σ : Equiv.Perm (Fin (m + 1 + 1)) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 he)
  have hτy : zonePoint c t y = p j := by
    show (c.coord 0).symm (AngleTorus.chart torusCenter y) = _
    rw [hcu, hudef, (c.coord 0).left_inv hj]
  have hφζ : (zoneAnnulus c t).symm ζ = p (j.succAbove i) := (c.coord 0).left_inv hi
  set p' : Fin (m + 1 + 1) → X := Fin.cons (zonePoint c t y)
    fun k => coordOuter c (t ^ 27) ((Fin.cons ((zoneAnnulus c t).symm ζ) r : Fin (m + 1) → X) k)
    with hp'
  have hpp : p' = p ∘ σ := by
    funext k
    refine Fin.cases hτy (fun k => Fin.cases hφζ (fun k => rfl) k) k
  let Z := freeZoneChart (m := m) c h.pos h.lt_half
  obtain ⟨hf, hf'⟩ := contMDiffOn_coordOuter c (t ^ 27)
  obtain ⟨hφ, hφ'⟩ := contMDiffOn_zoneAnnulus c t
  obtain ⟨hτ, hτ'⟩ := contMDiffOn_zonePoint c t
  -- vectors in the frames
  let L : (Fin m → ℂ) → ℂ × ℂ → (Fin (m + 1 + 1) → ℂ) := fun v₀ b =>
    Fin.cons (Stab.planeDeriv (zonePoint c t) y b.2) fun k =>
      Stab.planeDeriv (coordOuter c (t ^ 27))
        ((Fin.cons ((zoneAnnulus c t).symm ζ) r : Fin (m + 1) → X) k)
        ((Fin.cons (Stab.planeDeriv (zoneAnnulus c t).symm ζ b.1) v₀ : Fin (m + 1) → ℂ) k)
  have hmk : ∀ v₀ b, mkDeriv p' (L v₀ b) = zoneDeriv _ _ _ _ _ _ _ q (mkDeriv r v₀, b) :=
    fun v₀ b => mkDeriv_zoneChart _ _ _ _ _ _ _ hf hf' hφ' hτ hq v₀ b.1 b.2
  have hL : ∀ v₀ b, L v₀ b 0 = Stab.planeDeriv (c.coord 0).symm u b.2 ∧
      L v₀ b (Fin.succ 0) = Stab.planeDeriv (c.coord 0).symm ζ b.1 ∧
      ∀ k : Fin m, L v₀ b k.succ.succ = v₀ k := fun v₀ b => by
    refine ⟨?_, ?_, fun k => ?_⟩
    · show Stab.planeDeriv (zonePoint c t) y b.2 = _
      exact hcu ▸ h.planeDeriv_zonePoint hq b.2
    · simp only [L, Fin.cons_succ, Fin.cons_zero, planeDeriv_coordOuter]
      rfl
    · simp only [L, Fin.cons_succ, planeDeriv_coordOuter]
  have hv : v ∘ σ = L (fun k => v (j.succAbove (i.succAbove k)))
      (Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (v (j.succAbove i)),
        Stab.planeDeriv (c.coord 0) (p j) (v j)) := by
    funext k
    obtain ⟨h0, h1, h2⟩ := hL (fun k => v (j.succAbove (i.succAbove k)))
      (Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (v (j.succAbove i)),
        Stab.planeDeriv (c.coord 0) (p j) (v j))
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => (h2 k).symm) k) k
    · exact ((planeDeriv_coord_inverse c hj).1 (v j)).symm.trans h0.symm
    · exact ((planeDeriv_coord_inverse c hi).1 (v (j.succAbove i))).symm.trans h1.symm
  have hZq : Z q = SymmetricProductSpace.mk p := by
    show gluePoint _ (gluePoint (OpenPartialHomeomorph.ofSet (zoneOthers c) (isOpen_zoneOthers c))
      (SymmetricProductSpace.mk r, (zoneAnnulus c t).symm ζ), zonePoint c t y) = _
    rw [gluePoint_mk, gluePoint_mk]
    exact (mk_eq_mk_iff p' p).2 ⟨σ.symm, by rw [hpp]; funext k; simp⟩
  have hp'inj : Function.Injective p' := by
    have := nodup_points_zoneChart _ _ _ _ _ _ _ (K := {q}) (singleton_subset_iff.2 hq)
      (by rintro _ rfl; exact h.nodup _ hr) (mem_singleton q)
    rw [show freeZoneChart c h.pos h.lt_half q = _ from hZq, nodup_points_mk] at this
    rw [hpp]
    exact this.comp σ.injective
  rw [← mkDeriv_comp_perm σ p v, ← mkDeriv_comp_perm σ p w, ← hpp, hv, hmk, ← hZq,
    freePath, zonePath_apply _ _ _ _ _ _ _ hf hf' hφ hφ' hτ hτ' s hq, ← mkDeriv_smul_I, ← hmk] at hw
  have hw' := (bijective_mkDeriv hp'inj).1 hw
  set M := freeField t χ₃ q with hM
  have hMeq : M = (χ₃ (SymmetricProductSpace.mk r) * freeKappa t ‖u‖) •
      pairTwist (freeBeta t) (ζ, u) := by
    rw [hM, freeField]
    simp only [q, hcu]
  rw [← hMeq]
  obtain ⟨h0, h1, h2⟩ := hL (Complex.I • fun k => v (j.succAbove (i.succAbove k)))
    (conjI M (Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (v (j.succAbove i)),
      Stab.planeDeriv (c.coord 0) (p j) (v j)))
  have g0 := (congrFun hw' 0).symm.trans h0
  have g1 := (congrFun hw' (Fin.succ 0)).symm.trans h1
  refine ⟨fun k => ((congrFun hw' k.succ.succ).symm.trans (h2 k)), Prod.ext ?_ ?_⟩
  · show Stab.planeDeriv (c.coord 0) (p (j.succAbove i)) (w (j.succAbove i)) = _
    rw [show w (j.succAbove i) = _ from g1]
    exact (planeDeriv_coord_inverse c hi).2 _
  · show Stab.planeDeriv (c.coord 0) (p j) (w j) = _
    rw [show w j = _ from g0]
    exact (planeDeriv_coord_inverse c hj).2 _

end IsFreeInput

end FloerAnalysis.Link

end
