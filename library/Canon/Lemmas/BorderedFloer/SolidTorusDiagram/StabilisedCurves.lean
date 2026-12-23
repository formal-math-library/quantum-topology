/-
The curves of a diagram of the solid torus with an α-circle.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusDiagram.StabilisedCut

/-!
# The curves of the stabilised diagram

The surface between the drilled inner torus and the collar with the tunnel is the old surface away
from the tunnel, and its wall near it.  The β-circles cross the loops as before, and the α-circle in
one point of the wall.

## Main definitions

* `BorderedFloer.BorderedDiagramTest.stabilisedSurface`: the surface.
* `BorderedFloer.BorderedDiagramTest.stabilisedA`, `BorderedFloer.BorderedDiagramTest.stabilisedB`:
  the unions of the curves.

## Main results

* `BorderedFloer.BorderedDiagramTest.stabilised_transverse`: the crossings.
-/

open Set Topology Metric

namespace BorderedFloer.BorderedDiagramTest

open SolidTorus

noncomputable section

/-- A chart of a set is one of another set that agrees with it near the source. -/
theorem exists_chart_of_inter_eq {M : Type*} [TopologicalSpace M] {S S' W : Set M} (hW : IsOpen W)
    (h : S ∩ W = S' ∩ W) (c : OpenPartialHomeomorph S ℂ) (hc : ∀ x ∈ c.source, (x : M) ∈ W)
    (h0 : c.source.Nonempty) : ∃ c' : OpenPartialHomeomorph S' ℂ, c'.target = c.target ∧
      (∀ z ∈ c.target, ((c'.symm z : S') : M) = c.symm z) ∧
      ((↑) '' c'.source : Set M) = (↑) '' c.source := by
  have hmem : ∀ x : c.source, (x : M) ∈ S' := fun x =>
    (h.subset ⟨x.1.2, hc x x.2⟩).1
  let k : c.source → S' := fun x => ⟨x, hmem x⟩
  have hk : IsOpenEmbedding k := by
    refine ⟨(IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict S' hmem, ?_⟩
    obtain ⟨O, hO, hcO⟩ := isOpen_induced_iff.1 c.open_source
    convert (hO.inter hW).preimage (continuous_subtype_val (p := (· ∈ S'))) using 1
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨hcO.ge y.2, hc y y.2⟩
    · rintro ⟨h1, h2⟩
      have h3 : (x : M) ∈ S := (h.ge ⟨x.2, h2⟩).1
      exact ⟨⟨⟨x, h3⟩, hcO.le h1⟩, rfl⟩
  have : Nonempty c.source := h0.to_subtype
  let s : TopologicalSpace.Opens S := ⟨c.source, c.open_source⟩
  have hs : Nonempty s := this
  have ht : (c.subtypeRestr hs).target = c.target := by
    refine subset_antisymm (c.subtypeRestr_target_subset hs) fun z hz => ?_
    have := c.map_subtype_source hs (x := ⟨c.symm z, c.map_target hz⟩) (c.map_target hz)
    rwa [c.right_inv hz] at this
  let c' := (hk.toOpenPartialHomeomorph k).symm.trans (c.subtypeRestr hs)
  have ht' : c'.target = c.target := by
    rw [← ht]
    simp [c']
  have hv : ∀ z ∈ c.target, ((c'.symm z : S') : M) = c.symm z := fun z hz =>
    congrArg Subtype.val (c.subtypeRestr_symm_apply hs (ht.ge hz))
  refine ⟨c', ht', hv, ?_⟩
  rw [← c'.symm_image_target_eq_source, ← c.symm_image_target_eq_source, ht', image_image,
    image_image]
  exact image_congr hv

/-- A crossing chart depends only on the surface and the curves near the crossing. -/
theorem exists_isCrossingChart_of_inter_eq {M : Type*} [TopologicalSpace M]
    {S S' A A' B B' W : Set M} {y : M} {c : OpenPartialHomeomorph S ℂ}
    (hc : Manifold3.IsCrossingChart S A B y c) (hW : IsOpen W) (hy : y ∈ W) (hS : S ∩ W = S' ∩ W)
    (hA : A ∩ W = A' ∩ W) (hB : B ∩ W = B' ∩ W) :
    ∃ c', Manifold3.IsCrossingChart S' A' B' y c' := by
  obtain ⟨ht, h0, hc⟩ := hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (c.symm.isOpen_inter_preimage (hW.preimage continuous_subtype_val)) 0
    ⟨ht.ge (mem_ball_self one_pos), show ((c.symm 0 : S) : M) ∈ W from h0.symm ▸ hy⟩
  let sc : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((ε⁻¹ : ℝ) : ℂ) (by exact_mod_cast (inv_ne_zero hε.ne'))
  have hs : ∀ z, sc.symm z = (ε : ℂ) * z := fun z => by simp [sc, Homeomorph.mulLeft₀]
  have hsb : ∀ z ∈ ball (0 : ℂ) 1, sc.symm z ∈ ball (0 : ℂ) ε := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε hz
  let c₁ := ((c.transHomeomorph sc).symm.restrOpen (ball 0 1) isOpen_ball).symm
  have ht₁ : c₁.target = ball 0 1 := inter_eq_right.2 fun z hz => (hball (hsb z hz)).1
  have hsymm : ∀ z, c₁.symm z = c.symm (sc.symm z) := fun z => rfl
  have hW₁ : ∀ x ∈ c₁.source, (x : M) ∈ W := fun x hx => by
    have hx' := c₁.map_source hx
    rw [ht₁] at hx'
    have h1 : ((c.symm (sc.symm (c₁ x)) : S) : M) ∈ W := (hball (hsb _ hx')).2
    rwa [← hsymm, c₁.left_inv hx] at h1
  obtain ⟨c', ht', hv, -⟩ := exists_chart_of_inter_eq hW hS c₁ hW₁
    ⟨c₁.symm 0, c₁.map_target (ht₁.ge (mem_ball_self one_pos))⟩
  rw [ht₁] at ht' hv
  refine ⟨c', ht', ?_, fun z hz => ?_⟩
  · rw [hv 0 (mem_ball_self one_pos), hsymm, hs, mul_zero, h0]
  · have h1 : ((c₁.symm z : S) : M) ∈ W := hW₁ _ (c₁.map_target (ht₁.ge hz))
    have h2 := hc (sc.symm z) (ht.le (hball (hsb z hz)).1)
    have hA' := (Set.ext_iff.1 hA) ((c₁.symm z : S) : M)
    have hB' := (Set.ext_iff.1 hB) ((c₁.symm z : S) : M)
    simp only [mem_inter_iff, h1, and_true] at hA' hB'
    rw [hv z hz, ← hA', ← hB', hsymm, h2.1, h2.2, hs]
    simp [hε.ne']

/-! ### The surface and the curves in coordinates -/

/-- The surface of the stabilised diagram. -/
abbrev stabilisedSurface : Set Space := joinedCollar ∩ drilledCore

/-- The union of the α-circle and the loops. -/
abbrev stabilisedA : Set Space := (⋃ i, range (stabilisedAlpha i)) ∪ ⋃ s, range (solidLoop s)

/-- The union of the β-circles. -/
abbrev stabilisedB : Set Space := ⋃ j, range (stabilisedBeta j)

/-- Away from the tunnel the surface is the old one. -/
theorem mem_stabilisedSurface_far {p : Space} (h : 1 / 4 < ‖ringCoord p - 1‖) :
    p ∈ stabilisedSurface ↔ p ∈ surface := by
  simp only [joinedCollar, drilledCore, mem_inter_iff, mem_ofPred_eq, h.le, not_le.2 h, and_true,
    or_false]

/-- The loops keep away from the tunnel. -/
theorem far_solidLoop (s : Fin 2) (u : Circle) : 5 / 8 ≤ ‖ringCoord (solidLoop s u) - 1‖ :=
  far_annulus s (u, 0)

theorem mem_range_alpha (p : Space) : p ∈ ⋃ i, range (stabilisedAlpha i) ↔
    ‖ringCoord p - 1‖ = 1 / 4 ∧ ordinate p = 0 := by
  simp only [mem_iUnion, exists_const, mem_range, stabilisedAlpha]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨h1, h2, -⟩ := coords_tunnelDisc (Circle.norm_coe u).le
    rw [h1, h2, add_sub_cancel_left, norm_div, Circle.norm_coe, Complex.norm_ofNat]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨4 * (ringCoord p - 1), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
    · rw [norm_mul, h1, Complex.norm_ofNat]
      norm_num
    · change ringPoint (1 + 4 * (ringCoord p - 1) / 4) 0 = p
      rw [← h2, show 1 + 4 * (ringCoord p - 1) / 4 = ringCoord p by ring,
        ringPoint_ringCoord (abs_lt.1 (abscissa_tunnel h1.le)).1.le]

theorem mem_range_beta_zero (p : Space) :
    p ∈ range (stabilisedBeta 0) ↔ p ∈ stabilisedSurface ∧ p.2 = -1 := by
  have hfar : p.2 = -1 → 1 / 4 < ‖ringCoord p - 1‖ := fun h => by
    by_contra! h1
    have := (near_tunnel (h1.trans_lt (by norm_num))).2
    rw [h] at this
    norm_num at this
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(mem_stabilisedSurface_far (hfar rfl)).2 ?_, rfl⟩
    exact ((solidBeta_spec 0).2 ⟨u, rfl⟩).1
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := (mem_stabilisedSurface_far (hfar h2)).1 h1
    exact ⟨⟨p.1, mem_sphere_zero_iff_norm.2 (le_antisymm h4 h3)⟩,
      Prod.ext (Subtype.ext (by simp [stabilisedBeta, solidBeta, meridian, polar])) h2.symm⟩

theorem mem_range_beta_one (p : Space) :
    p ∈ range (stabilisedBeta 1) ↔ p ∈ stabilisedSurface ∧ p.2 = 1 ∧ abscissa p ≤ -7 / 11 := by
  obtain ⟨-, h1, h2, h3⟩ := sideDisc_spec
  constructor
  · rintro ⟨u, rfl⟩
    have hu := Circle.norm_coe u
    rw [← h3 ⟨u, mem_closedBall_zero_iff.2 hu.le⟩ u rfl]
    refine ⟨⟨(h2 _).2 hu, h1 ⟨_, rfl⟩⟩, rfl, ?_⟩
    obtain ⟨h4, -, h5, -⟩ := coords_sideDisc hu.le
    rw [sideDisc, h5]
    linarith [(abs_le.1 h4).2]
  · rintro ⟨⟨h4, h5⟩, h6, h7⟩
    obtain ⟨h8, h9⟩ := (mem_core_iff p).1.1 h5.1
    let q : ℂ := ⟨(11 * abscissa p + 9) / 2, ordinate p⟩
    have hq : ‖toSquare.symm q‖ ≤ 1 := by
      rw [← supNorm_toSquare, toSquare.apply_symm_apply, supNorm_apply]
      have h10 := (abs_le.1 h8).1
      exact max_le (abs_le.2 ⟨by simp only [q]; linarith, by simp only [q]; linarith⟩) h9
    have hp : sideDisc ⟨toSquare.symm q, mem_closedBall_zero_iff.2 hq⟩ = p := by
      simp only [sideDisc, toSquare.apply_symm_apply, q]
      rw [show (2 * ((11 * abscissa p + 9) / 2) - 9) / 11 = abscissa p by ring, ← h6,
        boxPoint_coords]
    have h10 := (h2 _).1 (hp.symm ▸ h4)
    exact ⟨⟨toSquare.symm q, mem_sphere_zero_iff_norm.2 h10⟩, (h3 _ _ rfl).symm.trans hp⟩

/-! ### The crossing on the wall of the tunnel -/

/-- The point of the wall of the tunnel in the direction `-e^{i x}` at the height `y`, cut off at
the mouths. -/
def wallPoint (z : ℂ) : Space := ringPoint (1 + (-Circle.exp z.re : ℂ) / 4) (max (-1) (min 1 z.im))

theorem coords_wallPoint (z : ℂ) : ringCoord (wallPoint z) = 1 + (-Circle.exp z.re : ℂ) / 4 ∧
    ordinate (wallPoint z) = max (-1) (min 1 z.im) := by
  have h : ‖(-Circle.exp z.re : ℂ)‖ ≤ 1 := by rw [norm_neg, Circle.norm_coe]
  have hy : |max (-1) (min 1 z.im)| ≤ 1 :=
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  obtain ⟨h1, h2, -⟩ := near_one h
  exact ⟨ringCoord_ringPoint (by linarith) (by linarith) (by linarith),
    (abscissa_ringPoint (by linarith) (by linarith) (by linarith)).2⟩

theorem wallPoint_mem (z : ℂ) : wallPoint z ∈ stabilisedSurface := by
  obtain ⟨h1, h2⟩ := coords_wallPoint z
  have h3 : ‖ringCoord (wallPoint z) - 1‖ = 1 / 4 := by
    rw [h1, add_sub_cancel_left, norm_div, norm_neg, Circle.norm_coe, Complex.norm_ofNat]
  refine ⟨Or.inr h3.le, (mem_core_iff _).1.2 ⟨(abscissa_tunnel h3.le).le, ?_⟩, h3.ge⟩
  rw [h2]
  exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_wallPoint : Continuous wallPoint :=
  continuousOn_univ.1 (continuousOn_ringPoint (by fun_prop) (by fun_prop) fun z _ =>
    (near_one (by rw [norm_neg, Circle.norm_coe])).2.2)

/-- The coordinates on the wall of the tunnel. -/
def wallCoord (p : Space) : ℂ := ⟨(4 * (1 - ringCoord p)).arg, ordinate p⟩

theorem wallCoord_wallPoint {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : wallCoord (wallPoint z) = z := by
  obtain ⟨h1, h2⟩ := coords_wallPoint z
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
  refine Complex.ext ?_ ?_
  · change (4 * (1 - ringCoord (wallPoint z))).arg = z.re
    rw [h1, show 4 * (1 - (1 + (-Circle.exp z.re : ℂ) / 4)) = Circle.exp z.re by ring,
      Circle.arg_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
  · change ordinate (wallPoint z) = z.im
    rw [h2, min_eq_right a4.le, max_eq_right a3.le]

theorem isOpen_slit : IsOpen {p : Space | 4 * (1 - ringCoord p) ∈ Complex.slitPlane} :=
  Complex.isOpen_slitPlane.preimage
    (continuous_const.mul (continuous_const.sub continuous_ringCoord))

theorem continuousOn_wallCoord :
    ContinuousOn wallCoord {p | 4 * (1 - ringCoord p) ∈ Complex.slitPlane} := by
  have h : ContinuousOn (fun p => (4 * (1 - ringCoord p)).arg)
      {p | 4 * (1 - ringCoord p) ∈ Complex.slitPlane} := fun p hp =>
    ContinuousAt.continuousWithinAt <|
      (Complex.continuousAt_arg hp).comp (f := fun p => 4 * (1 - ringCoord p))
        (continuous_const.mul (continuous_const.sub continuous_ringCoord)).continuousAt
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
    (h.prodMk continuous_ordinate.continuousOn)

/-- The chart of the surface on the wall of the tunnel. -/
def wallChart : OpenPartialHomeomorph stabilisedSurface ℂ where
  toFun p := wallCoord p
  invFun z := ⟨wallPoint z, wallPoint_mem z⟩
  source := {p | (p : Space) ∉ collar ∧ 4 * (1 - ringCoord p) ∈ Complex.slitPlane ∧
    ‖wallCoord p‖ < 1}
  target := ball 0 1
  map_source' p hp := mem_ball_zero_iff.2 hp.2.2
  map_target' z hz := by
    obtain ⟨h1, h2⟩ := coords_wallPoint z
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
    have h3 : ‖ringCoord (wallPoint z) - 1‖ ≤ 1 / 4 := by
      rw [h1, add_sub_cancel_left, norm_div, norm_neg, Circle.norm_coe, Complex.norm_ofNat]
    have h4 := wallCoord_wallPoint hz
    refine ⟨fun h => ?_, Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
    · rcases (mem_core_iff _).2.1 h with h | h
      · exact absurd (abscissa_tunnel h3) (not_lt.2 h)
      · rw [h2, min_eq_right a4.le, max_eq_right a3.le] at h
        exact absurd (abs_lt.2 ⟨a3, a4⟩) (not_lt.2 h)
    · have : z.re = Real.pi := (congrArg Complex.re h4).symm.trans h
      linarith [Real.pi_gt_three]
    · have : ‖(Circle.exp z.re : ℂ)‖ = 0 := by
        rw [norm_eq_zero, ← h]
        change _ = 4 * (1 - ringCoord (wallPoint z))
        rw [h1]
        ring
      rw [Circle.norm_coe] at this
      exact one_ne_zero this
    · change ‖wallCoord (wallPoint z)‖ < 1
      rw [h4]
      exact mem_ball_zero_iff.1 hz
  left_inv' p hp := by
    obtain ⟨h1, h2, -⟩ := hp
    have h3 : ‖ringCoord p - 1‖ = 1 / 4 := le_antisymm (p.2.1.resolve_left h1) p.2.2.2
    have h4 : ‖4 * (1 - ringCoord p)‖ = 1 := by
      rw [norm_mul, norm_sub_rev, h3, Complex.norm_ofNat]
      norm_num
    rw [(mem_core_iff _).2, not_or, not_le, not_le, abs_lt, abs_lt] at h1
    have h5 := Complex.norm_mul_exp_arg_mul_I (4 * (1 - ringCoord p))
    rw [h4, Complex.ofReal_one, one_mul] at h5
    refine Subtype.ext ?_
    change ringPoint (1 + (-Circle.exp (4 * (1 - ringCoord p)).arg : ℂ) / 4)
      (max (-1) (min 1 (ordinate p))) = p
    rw [min_eq_right h1.2.2.le, max_eq_right h1.2.1.le, Circle.coe_exp, h5,
      show 1 + -(4 * (1 - ringCoord p)) / 4 = ringCoord p by ring, ringPoint_ringCoord h1.1.1.le]
  right_inv' z hz := wallCoord_wallPoint hz
  open_source := by
    have h1 : IsClosed collar := isClosed_le continuous_const (by fun_prop)
    have h2 := continuousOn_wallCoord.isOpen_inter_preimage isOpen_slit
      (isOpen_ball (x := (0 : ℂ)) (ε := 1))
    convert (h1.isOpen_compl.inter h2).preimage
      (continuous_subtype_val (p := (· ∈ stabilisedSurface))) using 1
    ext p
    simp
  open_target := isOpen_ball
  continuousOn_toFun := continuousOn_wallCoord.comp continuous_subtype_val.continuousOn
    fun p hp => hp.2.1
  continuousOn_invFun := (continuous_wallPoint.subtype_mk wallPoint_mem).continuousOn

/-! ### Transversality -/

theorem mem_stabilisedA (p : Space) : p ∈ stabilisedA ↔
    (‖ringCoord p - 1‖ = 1 / 4 ∧ ordinate p = 0) ∨ ∃ s, p ∈ range (solidLoop s) := by
  rw [stabilisedA, mem_union, mem_range_alpha, mem_iUnion]

theorem mem_stabilisedB (p : Space) : p ∈ stabilisedB ↔
    p ∈ stabilisedSurface ∧ (p.2 = -1 ∨ p.2 = 1 ∧ abscissa p ≤ -7 / 11) := by
  rw [stabilisedB, mem_iUnion, Fin.exists_fin_two, mem_range_beta_zero, mem_range_beta_one]
  tauto

/-- Where the second β-circle is, there are no loops. -/
theorem notMem_loop {p : Space} (h1 : p.2 = 1) (h2 : abscissa p < 0) (s : Fin 2) :
    p ∉ range (solidLoop s) := by
  rintro ⟨u, rfl⟩
  refine absurd (abscissa_nonneg ?_) (not_le.2 h2)
  fin_cases s
  · simp [solidLoop, annulus, polar, radius]
  · have h3 : u⁻¹ = 1 := h1
    simp [solidLoop, annulus, polar, radius, inv_eq_one.1 h3]

theorem isCrossingChart_wall : Manifold3.IsCrossingChart stabilisedSurface stabilisedA stabilisedB
    (wallPoint 0) wallChart := by
  refine ⟨rfl, rfl, fun z hz => ?_⟩
  change (wallPoint z ∈ _ ↔ _) ∧ (wallPoint z ∈ _ ↔ _)
  obtain ⟨h1, h2⟩ := coords_wallPoint z
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := abs_re_im_lt hz
  have h3 : ‖ringCoord (wallPoint z) - 1‖ = 1 / 4 := by
    rw [h1, add_sub_cancel_left, norm_div, norm_neg, Circle.norm_coe, Complex.norm_ofNat]
  have hloop : ¬ ∃ s, wallPoint z ∈ range (solidLoop s) := fun ⟨s, u, hu⟩ => by
    have := far_solidLoop s u
    rw [hu, h3] at this
    norm_num at this
  rw [min_eq_right a4.le, max_eq_right a3.le] at h2
  rw [mem_stabilisedA, mem_stabilisedB, or_iff_left hloop, h2]
  refine ⟨and_iff_right h3, ?_⟩
  have h4 : (4 * (1 - ringCoord (wallPoint z))).arg = z.re :=
    congrArg Complex.re (wallCoord_wallPoint hz)
  have hx := abs_lt.1 (abscissa_tunnel h3.le)
  have hr := ringRadius_eq hx.1.le
  constructor
  · rintro ⟨-, h5 | ⟨h5, h6⟩⟩
    · have := (near_tunnel (h3.le.trans_lt (by norm_num))).2
      rw [h5] at this
      norm_num at this
    · rw [← h4, ringCoord, h5, hr, Circle.coe_one, mul_one]
      rw [show 4 * (1 - (((13 + 11 * abscissa (wallPoint z)) / 8 : ℝ) : ℂ)) =
        ((4 * (1 - (13 + 11 * abscissa (wallPoint z)) / 8) : ℝ) : ℂ) by push_cast; ring]
      exact Complex.arg_ofReal_of_nonneg (by linarith)
  · intro h5
    rw [h5, Circle.exp_zero, Circle.coe_one, show 1 + (-1 : ℂ) / 4 = ((3 / 4 : ℝ) : ℂ) by
      push_cast; ring] at h1
    have h6 : ringRadius (abscissa (wallPoint z)) = 3 / 4 := by
      rw [← norm_ringCoord, h1, Complex.norm_real]
      norm_num
    refine ⟨wallPoint_mem z, Or.inr ⟨Circle.ext ?_, by linarith⟩⟩
    rw [ringCoord, h6] at h1
    rw [Circle.coe_one]
    exact mul_left_cancel₀ (by norm_num) (h1.trans (mul_one _).symm)

/-- The β-circles cross the α-circle and the loops transversely. -/
theorem stabilised_transverse : ∀ y ∈ stabilisedA ∩ stabilisedB,
    ∃ c, Manifold3.IsCrossingChart stabilisedSurface stabilisedA stabilisedB y c := by
  rintro y ⟨hA, hB⟩
  rcases ((mem_stabilisedB y).1 hB).2 with h | ⟨h1, h2⟩
  · -- on the first β-circle everything is as before
    have hW : IsOpen {p : Space | (p.2 : ℂ).re < 0} := isOpen_lt (by fun_prop) continuous_const
    have hfar : ∀ p ∈ {p : Space | (p.2 : ℂ).re < 0}, 5 / 8 ≤ ‖ringCoord p - 1‖ := fun p hp => by
      by_contra! h
      exact absurd (near_tunnel h).2 (not_lt.2 (le_of_lt hp))
    have hyW : y ∈ {p : Space | (p.2 : ℂ).re < 0} := by simp [h]
    have hS : surface ∩ {p : Space | (p.2 : ℂ).re < 0} =
        stabilisedSurface ∩ {p : Space | (p.2 : ℂ).re < 0} := by
      ext p
      exact and_congr_left fun hp => (mem_stabilisedSurface_far (by linarith [hfar p hp])).symm
    have hA' : solidA ∩ {p : Space | (p.2 : ℂ).re < 0} =
        stabilisedA ∩ {p : Space | (p.2 : ℂ).re < 0} := by
      ext p
      refine and_congr_left fun hp => ?_
      rw [mem_stabilisedA, or_iff_right fun h => by linarith [hfar p hp, h.1]]
      simp [solidA]
    have hB' : solidB ∩ {p : Space | (p.2 : ℂ).re < 0} =
        stabilisedB ∩ {p : Space | (p.2 : ℂ).re < 0} := by
      ext p
      refine and_congr_left fun hp => ?_
      have h1 : p ∉ range (stabilisedBeta 1) := fun h => by
        have h2 := ((mem_range_beta_one p).1 h).2.1
        have h3 : (p.2 : ℂ).re < 0 := hp
        rw [h2] at h3
        norm_num at h3
      have h2 : range (stabilisedBeta 0) = range (solidBeta 0) :=
        congrArg range (funext fun u => if_pos rfl)
      rw [solidB, mem_iUnion, stabilisedB, mem_iUnion, Fin.exists_fin_two, or_iff_left h1, h2]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩
    obtain ⟨c, hc⟩ := solid_transverse y ⟨(hA'.ge ⟨hA, hyW⟩).1, (hB'.ge ⟨hB, hyW⟩).1⟩
    exact exists_isCrossingChart_of_inter_eq hc hW hyW hS hA' hB'
  · -- the second one meets only the α-circle, in one point
    obtain ⟨h3, h4⟩ := ((mem_stabilisedA y).1 hA).resolve_right fun ⟨s, hs⟩ =>
      notMem_loop h1 (by linarith) s hs
    have hx := ringRadius_eq (abs_lt.1 (abscissa_tunnel h3.le)).1.le
    have h5 : ringCoord y = ((ringRadius (abscissa y) : ℝ) : ℂ) := by
      rw [ringCoord, h1, Circle.coe_one, mul_one]
    have h6 : ringRadius (abscissa y) = 3 / 4 := by
      rw [h5, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith)] at h3
      linarith
    have h7 : wallPoint 0 = y := by
      rw [← ringPoint_ringCoord (abs_lt.1 (abscissa_tunnel h3.le)).1.le, h4, h5, h6, wallPoint]
      congr 1
      · simp
        norm_num
      · simp
    exact ⟨wallChart, h7 ▸ isCrossingChart_wall⟩

end

end BorderedFloer.BorderedDiagramTest
