/-
Closed discs of the plane.
-/
import Canon.Skein.Diagram.Curve
import Canon.Lemmas.Diagram.WitnessKink
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Closed discs of the plane

A closed disc of the plane (`CurveDiagram.IsClosedDisc`) is the image of the closed unit disc of
the complex numbers under an embedding.

## Main results

* `Diagram.isClosedDisc_image_closedBall`: the image of the closed unit disc of the plane under a
  homeomorphism of the plane is a closed disc.
* `Diagram.isClosedDisc_closedBall`: a round disc of positive radius is a closed disc, and
  `Diagram.pos_of_isClosedDisc_closedBall`: a round disc that is a closed disc has positive radius.
* `Diagram.isClosedDisc_of_convex`: a compact convex set with an interior point is a closed disc.
* `Diagram.IsClosedDisc.isCompact`, `Diagram.IsClosedDisc.isConnected`: a closed disc is compact
  and connected; `Diagram.not_isClosedDisc_union_singleton`: a closed set with a further point
  added is not a closed disc.
* `Diagram.Witness.cutDisc`: the round disc of the kink example cut by the line `x = 2`, a closed
  disc that is not round (`Diagram.Witness.isClosedDisc_cutDisc`,
  `Diagram.Witness.cutDisc_ne_closedBall`) and contains the same points of the kinked circles as
  the round disc (`Diagram.Witness.kinkDiagram_mem_cutDisc_iff`,
  `Diagram.Witness.kinkDiagram_mem_interior_cutDisc_iff`).
* `Diagram.Witness.kinkDiagram_inner_deriv_ne_zero`: the boundary circle of the disc of the kink
  example is transversal to the kinked circles.
* `Diagram.Witness.kinkDiagram_mem_union_iff`, `Diagram.Witness.kinkDiagram_mem_interior_union_iff`:
  the round disc of the kink example with the point `(10, 0)` added, a set that is not a closed
  disc, contains the same points of the kinked circles as the round disc.
-/

open Set Topology

noncomputable section

namespace Diagram

/-- The image of the closed unit disc of the plane under a homeomorphism of the plane is a closed
disc. -/
theorem isClosedDisc_image_closedBall (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) :
    CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2))
      (h '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine ⟨fun z => h (Complex.orthonormalBasisOneI.repr z.1),
    h.isEmbedding.comp (Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp
      IsEmbedding.subtypeVal), ?_⟩
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have hz := z.2
    rw [mem_closedBall_zero_iff] at hz ⊢
    rwa [LinearIsometryEquiv.norm_map]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨Complex.orthonormalBasisOneI.repr.symm q, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff] at hq ⊢
      rwa [LinearIsometryEquiv.norm_map]
    · simp only [LinearIsometryEquiv.apply_symm_apply]

/-- A round disc of positive radius is a closed disc. -/
theorem isClosedDisc_closedBall (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) (Metric.closedBall c r) := by
  have h := isClosedDisc_image_closedBall
    ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c))
  have e : ((Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft c)) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = Metric.closedBall c r := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [mem_closedBall_zero_iff] at hq
      simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft,
        Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
    · intro hp
      rw [Metric.mem_closedBall, dist_eq_norm] at hp
      refine ⟨r⁻¹ • (p - c), ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
          inv_mul_le_iff₀ hr]
        linarith
      · simp only [Homeomorph.trans_apply, Homeomorph.smulOfNeZero_apply, Homeomorph.coe_addLeft,
          smul_inv_smul₀ hr.ne', add_sub_cancel]
  rwa [e] at h

/-- A compact convex set of the plane with an interior point is a closed disc. -/
theorem isClosedDisc_of_convex {s : Set (EuclideanSpace ℝ (Fin 2))} (hc : Convex ℝ s)
    (hs : IsCompact s) (hne : (interior s).Nonempty) :
    CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) s := by
  obtain ⟨h, -, h2, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hs.isBounded
  have e : h.symm '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = s := by
    rw [← h2, hs.isClosed.closure_eq]
    exact h.toEquiv.symm_image_image s
  rw [← e]
  exact isClosedDisc_image_closedBall h.symm

/-- The closed unit disc of the complex numbers is compact. -/
instance compactSpace_closedBall : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)

/-- The closed unit disc of the complex numbers is connected. -/
instance connectedSpace_closedBall : ConnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
  isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

/-- A closed disc is compact. -/
theorem isCompact_of_isClosedDisc {K : Set (EuclideanSpace ℝ (Fin 2))}
    (h : CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) K) : IsCompact K := by
  obtain ⟨e, he, rfl⟩ := h
  exact isCompact_range he.continuous

/-- A closed disc is connected. -/
theorem isConnected_of_isClosedDisc {K : Set (EuclideanSpace ℝ (Fin 2))}
    (h : CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) K) : IsConnected K := by
  obtain ⟨e, he, rfl⟩ := h
  exact isConnected_range he.continuous

/-- A closed disc has two different points. -/
theorem exists_ne_of_isClosedDisc {K : Set (EuclideanSpace ℝ (Fin 2))}
    (h : CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) K) : ∃ p ∈ K, ∃ q ∈ K, p ≠ q := by
  obtain ⟨e, he, rfl⟩ := h
  refine ⟨e ⟨0, Metric.mem_closedBall_self zero_le_one⟩, mem_range_self _,
    e ⟨1, by simp⟩, mem_range_self _, fun hpq => ?_⟩
  have := congrArg Subtype.val (he.injective hpq)
  simp at this

/-- A round disc that is a closed disc has positive radius. -/
theorem pos_of_isClosedDisc_closedBall {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h : CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) (Metric.closedBall c r)) : 0 < r := by
  obtain ⟨p, hp, q, hq, hpq⟩ := exists_ne_of_isClosedDisc h
  by_contra hr
  rw [not_lt] at hr
  rw [Metric.mem_closedBall] at hp hq
  have h1 : dist p c = 0 := le_antisymm (hp.trans hr) dist_nonneg
  have h2 : dist q c = 0 := le_antisymm (hq.trans hr) dist_nonneg
  exact hpq ((dist_eq_zero.1 h1).trans (dist_eq_zero.1 h2).symm)

/-- A closed set of the plane with one further point added is not a closed disc: it is not
connected. -/
theorem not_isClosedDisc_union_singleton {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K)
    (hne : K.Nonempty) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ K) :
    ¬ CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) (K ∪ {q}) := by
  intro h
  have hconn := (isConnected_of_isClosedDisc h).isPreconnected
  obtain ⟨p, hp⟩ := hne
  have hsub : K ∪ {q} ⊆ {q}ᶜ ∪ Kᶜ := by
    rintro x (hx | hx)
    · exact Or.inl fun hxq => hq (mem_singleton_iff.1 hxq ▸ hx)
    · exact Or.inr fun hxK => hq (mem_singleton_iff.1 hx ▸ hxK)
  obtain ⟨x, hx, hx1, hx2⟩ := hconn _ _ isClosed_singleton.isOpen_compl hK.isOpen_compl hsub
    ⟨p, Or.inl hp, fun hpq => hq (mem_singleton_iff.1 hpq ▸ hp)⟩
    ⟨q, Or.inr rfl, hq⟩
  rcases hx with hx | hx
  · exact hx2 hx
  · exact hx1 hx

/-- A point other than `q` is an interior point of a set with `q` added exactly if it is an
interior point of the set. -/
theorem mem_interior_union_singleton_iff {K : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    p ∈ interior (K ∪ {q}) ↔ p ∈ interior K := by
  constructor
  · intro h
    obtain ⟨U, hU, hUo, hpU⟩ := mem_interior.1 h
    refine mem_interior.2 ⟨U \ {q}, ?_, hUo.sdiff isClosed_singleton, hpU, hpq⟩
    rintro x ⟨hx, hxq⟩
    rcases hU hx with hxK | hxq'
    · exact hxK
    · exact absurd hxq' hxq
  · exact fun h => interior_mono subset_union_left h

namespace Witness

/-- The round disc of the kink example cut by the vertical line `x = 2`: the part of the closed
disc with centre `kinkCentre` and radius `197/100` on which the first coordinate is at most
`2`. -/
def cutDisc : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall kinkCentre (197 / 100) ∩ {p | p 0 ≤ 2}

/-- The cut disc is a closed disc. -/
theorem isClosedDisc_cutDisc : CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) cutDisc := by
  have hcl : IsClosed {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 2} :=
    isClosed_le ((EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const
  have hcv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 2} := by
    intro x hx y hy a b ha hb hab
    change x 0 ≤ 2 at hx
    change y 0 ≤ 2 at hy
    change a * x 0 + b * y 0 ≤ 2
    nlinarith
  refine isClosedDisc_of_convex ((convex_closedBall _ _).inter hcv)
    ((isCompact_closedBall _ _).inter_right hcl) ⟨kinkCentre, ?_⟩
  refine mem_interior.2 ⟨Metric.ball kinkCentre 1, fun p hp => ⟨?_, ?_⟩, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩
  · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hp)
  · have h1 : |p 0 - kinkCentre 0| ≤ ‖p - kinkCentre‖ := by
      simpa using PiLp.norm_apply_le (p - kinkCentre) (0 : Fin 2)
    have h2 : ‖p - kinkCentre‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hp
    have h3 : kinkCentre 0 = 99 / 100 := by simp [kinkCentre]
    change p 0 ≤ 2
    have := (abs_le.1 (h1.trans h2.le)).2
    linarith

/-- The cut disc is not a round disc. -/
theorem cutDisc_ne_closedBall (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    cutDisc ≠ Metric.closedBall c r := by
  intro h
  have hp : (!₂[99 / 100, 197 / 100] : EuclideanSpace ℝ (Fin 2)) ∈ cutDisc := by
    refine ⟨?_, show (99 / 100 : ℝ) ≤ 2 by norm_num⟩
    rw [kinkCentre, mk_mem_closedBall_iff (by norm_num)]
    norm_num
  have hq : (!₂[99 / 100, -(197 / 100)] : EuclideanSpace ℝ (Fin 2)) ∈ cutDisc := by
    refine ⟨?_, show (99 / 100 : ℝ) ≤ 2 by norm_num⟩
    rw [kinkCentre, mk_mem_closedBall_iff (by norm_num)]
    norm_num
  rw [h] at hp hq
  have hd : dist (!₂[99 / 100, 197 / 100] : EuclideanSpace ℝ (Fin 2))
      !₂[99 / 100, -(197 / 100)] = 197 / 50 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, Real.dist_eq]
    rw [show |(0 : ℝ)| ^ 2 + |(197 / 100 : ℝ) - -(197 / 100)| ^ 2 = (197 / 50) ^ 2 by
      rw [sq_abs, sq_abs]; norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hr : 197 / 100 ≤ r := by
    have := dist_triangle_right (!₂[99 / 100, 197 / 100] : EuclideanSpace ℝ (Fin 2))
      !₂[99 / 100, -(197 / 100)] c
    rw [Metric.mem_closedBall] at hp hq
    linarith
  have hr0 : 0 ≤ r := le_trans (by norm_num) hr
  have hright : c + r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ cutDisc := by
    rw [h, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr0]
    simp
  have hleft : c - r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ cutDisc := by
    rw [h, Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr0]
    simp
  have h1 : c 0 + r ≤ 2 := by
    have := hright.2
    simpa using this
  have h2 : -(49 / 50) ≤ c 0 - r := by
    have h3 := hleft.1
    rw [Metric.mem_closedBall, dist_eq_norm] at h3
    have h4 : |(c - r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) 0 - kinkCentre 0| ≤
        ‖c - r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - kinkCentre‖ := by
      simpa using PiLp.norm_apply_le
        (c - r • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) - kinkCentre) (0 : Fin 2)
    have h5 : kinkCentre 0 = 99 / 100 := by simp [kinkCentre]
    have h6 := (abs_le.1 (h4.trans h3)).1
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, if_true,
      smul_eq_mul, mul_one, h5] at h6
    linarith
  linarith

section

variable (a b r₁ r₂ : Bool) (i : Fin 1)

/-- The first coordinate of a point of a kinked circle is at most `1`. -/
theorem kinkDiagram_apply_zero_le (u : ℝ) : kinkDiagram a b r₁ r₂ i u 0 ≤ 1 := by
  rw [kinkDiagram_apply]
  have h1 : |kinkProfile a b (Real.sin u)| ≤ 1 :=
    abs_kinkProfile_le_one a b ⟨Real.neg_one_le_sin u, Real.sin_le_one u⟩
  have h2 : |Real.cos u| ≤ 1 := Real.abs_cos_le_one u
  have h3 : |Real.cos u * kinkProfile a b (Real.sin u)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h2 (abs_nonneg _) h1
  simpa using (abs_le.1 h3).2

/-- A kinked circle meets the cut disc exactly in the closed arc. -/
theorem kinkDiagram_mem_cutDisc_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ cutDisc ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc := by
  rw [← kinkDiagram_mem_closedBall_iff a b r₁ r₂ i u]
  exact ⟨fun h => h.1, fun h => ⟨h, le_trans (kinkDiagram_apply_zero_le a b r₁ r₂ i u)
    (by norm_num)⟩⟩

/-- A kinked circle meets the interior of the cut disc exactly in the open arc. -/
theorem kinkDiagram_mem_interior_cutDisc_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ interior cutDisc ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  rw [← kinkDiagram_mem_ball_iff a b r₁ r₂ i u]
  have hop : IsOpen {p : EuclideanSpace ℝ (Fin 2) | p 0 < 2} :=
    isOpen_lt ((EuclideanSpace.proj (0 : Fin 2)).continuous) continuous_const
  constructor
  · intro h
    have h1 : kinkDiagram a b r₁ r₂ i u ∈ interior (Metric.closedBall kinkCentre (197 / 100)) :=
      interior_mono inter_subset_left h
    rwa [interior_closedBall _ (by norm_num)] at h1
  · intro h
    refine mem_interior.2
      ⟨Metric.ball kinkCentre (197 / 100) ∩ {p : EuclideanSpace ℝ (Fin 2) | p 0 < 2},
      fun p hp => ⟨Metric.ball_subset_closedBall hp.1, le_of_lt (show p 0 < 2 from hp.2)⟩,
      Metric.isOpen_ball.inter hop, h,
      lt_of_le_of_lt (kinkDiagram_apply_zero_le a b r₁ r₂ i u) (by norm_num)⟩

/-- Where a kinked circle meets the boundary circle of the disc of the kink example, its tangent
vector is not orthogonal to the radius of the boundary circle: the two circles are transversal. -/
theorem kinkDiagram_inner_deriv_ne_zero {u : ℝ}
    (hu : kinkDiagram a b r₁ r₂ i u ∈ Metric.sphere kinkCentre (197 / 100)) :
    inner ℝ (kinkDiagram a b r₁ r₂ i u - kinkCentre) (deriv (kinkDiagram a b r₁ r₂ i) u) ≠ 0 := by
  have h1 : -24 / 25 ≤ Real.cos u :=
    (exists_mem_Icc_kinkArc_iff u).1
      ((kinkDiagram_mem_closedBall_iff a b r₁ r₂ i u).1 (Metric.sphere_subset_closedBall hu))
  have h2 : ¬ -24 / 25 < Real.cos u := fun h =>
    (Metric.mem_ball.1 ((kinkDiagram_mem_ball_iff a b r₁ r₂ i u).2
      ((exists_mem_Ioo_kinkArc_iff u).2 h))).ne (Metric.mem_sphere.1 hu)
  have hc : Real.cos u = -24 / 25 := le_antisymm (not_lt.1 h2) h1
  have hs : Real.sin u ^ 2 = (7 / 25) ^ 2 := by
    have := Real.sin_sq_add_cos_sq u
    rw [hc] at this
    linarith
  have hs' : |Real.sin u| = 7 / 25 := by
    rw [← abs_of_nonneg (show (0 : ℝ) ≤ 7 / 25 by norm_num)]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).1 hs
  have hlt : |Real.sin u| < 3 / 10 := by rw [hs']; norm_num
  have hφ : kinkProfile a b (Real.sin u) = 1 := kinkProfile_of_abs_le a b hlt.le
  have hd : deriv (kinkProfile a b) (Real.sin u) = 0 := by
    have he : kinkProfile a b =ᶠ[nhds (Real.sin u)] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (abs_lt.1 hlt).1 (abs_lt.1 hlt).2] with w hw
      exact kinkProfile_of_abs_le a b (abs_le.2 ⟨hw.1.le, hw.2.le⟩)
    rw [he.deriv_eq, deriv_const]
  have hder : deriv (kinkDiagram a b r₁ r₂ i) u = !₂[-Real.sin u, Real.cos u] := by
    have h := deriv_profCurve (contDiff_kinkProfile a b) u
    rw [hφ, hd] at h
    rw [show -Real.sin u = -Real.sin u * 1 + Real.cos u * (0 * Real.cos u) by ring]
    exact h
  have hs0 : Real.sin u ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  rw [hder, kinkDiagram_apply, hφ, kinkCentre, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    RCLike.inner_apply, conj_trivial]
  intro h
  apply hs0
  linear_combination (100 / 99 : ℝ) * h

/-- No point of a kinked circle is the point `(10, 0)`. -/
theorem kinkDiagram_ne_far (u : ℝ) : kinkDiagram a b r₁ r₂ i u ≠ !₂[10, 0] := by
  intro h
  have h1 := kinkDiagram_apply_zero_le a b r₁ r₂ i u
  rw [h] at h1
  norm_num at h1

/-- The point `(10, 0)` is not in the round disc of the kink example. -/
theorem far_notMem_closedBall :
    (!₂[10, 0] : EuclideanSpace ℝ (Fin 2)) ∉ Metric.closedBall kinkCentre (197 / 100) := by
  rw [kinkCentre, mk_mem_closedBall_iff (by norm_num)]
  norm_num

/-- A kinked circle meets the round disc of the kink example with the point `(10, 0)` added
exactly in the closed arc. -/
theorem kinkDiagram_mem_union_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈ Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]} ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Icc (-kinkArc) kinkArc := by
  rw [← kinkDiagram_mem_closedBall_iff a b r₁ r₂ i u]
  exact ⟨fun h => h.resolve_right (kinkDiagram_ne_far a b r₁ r₂ i u), Or.inl⟩

/-- A kinked circle meets the interior of the round disc of the kink example with the point
`(10, 0)` added exactly in the open arc. -/
theorem kinkDiagram_mem_interior_union_iff (u : ℝ) :
    kinkDiagram a b r₁ r₂ i u ∈
        interior (Metric.closedBall kinkCentre (197 / 100) ∪ {!₂[10, 0]}) ↔
      ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Set.Ioo (-kinkArc) kinkArc := by
  rw [mem_interior_union_singleton_iff (kinkDiagram_ne_far a b r₁ r₂ i u),
    interior_closedBall _ (by norm_num)]
  exact kinkDiagram_mem_ball_iff a b r₁ r₂ i u

end

end Witness

end Diagram
