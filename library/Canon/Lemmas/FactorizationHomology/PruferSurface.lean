/-
The Prüfer surface with boundary: a Hausdorff surface that is not paracompact.
-/
import Canon.Lemmas.FactorizationHomology.Orthant
import Canon.Manifold.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.Paracompact

/-!
# The Prüfer surface with boundary

Above each real number `a` a boundary line is attached to the open upper half-plane, in such a
way that the closed half-plane with coordinates `(u, v)` is embedded by `(u, v) ↦ (a + u * v, v)`
for `v > 0`.  The result is a smooth Hausdorff surface with boundary, with an orientation.  It is
separable and it has uncountably many boundary lines, so it is not
paracompact.

## Main definitions and results

* `FactorizationHomology.PruferSurface`: the surface, with its topology and its smooth atlas.
* `FactorizationHomology.PruferSurface.orientation`: its orientation, for a given orientation of
  the plane.
* `FactorizationHomology.PruferSurface.not_paracompactSpace`: it is not paracompact.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FactorizationHomology

/-- The points of the Prüfer surface: the points of the open upper half-plane, and a line of
boundary points for every real number. -/
inductive PruferSurface : Type
  /-- A point of the open upper half-plane. -/
  | upper (p : {p : ℝ × ℝ // 0 < p.2})
  /-- The point with coordinate `u` on the boundary line above `a`. -/
  | edge (a u : ℝ)

namespace PruferSurface

/-- The closed half-plane with coordinates `(u, v)`, `v ≥ 0`. -/
abbrev Half : Type := Orthant ({1} : Finset (Fin 2))

theorem half_nonneg (x : Half) : 0 ≤ x.val 1 :=
  x.2 1 (Finset.mem_singleton_self 1)

/-- The point `(u, v)` of the closed half-plane, for `v` replaced by `max v 0`. -/
def half (u v : ℝ) : Half :=
  ⟨!₂[u, max v 0], fun i hi => by
    rw [Finset.mem_singleton.1 hi]
    simp⟩

theorem val_half {u v : ℝ} (hv : 0 ≤ v) : (half u v).val = !₂[u, v] := by
  show !₂[u, max v 0] = _
  rw [max_eq_left hv]

theorem continuous_half : Continuous fun p : ℝ × ℝ => half p.1 p.2 :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    · simpa using continuous_fst
    · simpa using continuous_snd.max continuous_const)) _

theorem half_ext {x y : Half} (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1) : x = y :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)

instance : Nonempty Half := ⟨half 0 0⟩

theorem continuous_coord (i : Fin 2) : Continuous fun x : Half => x.val i :=
  (PiLp.continuous_apply 2 _ i).comp Orthant.continuous_val

/-- The embedding of the closed half-plane whose boundary is the line above `a`. -/
def chart (a : ℝ) (x : Half) : PruferSurface :=
  if h : 0 < x.val 1 then upper ⟨(a + x.val 0 * x.val 1, x.val 1), h⟩ else edge a (x.val 0)

theorem chart_of_pos (a : ℝ) {x : Half} (h : 0 < x.val 1) :
    chart a x = upper ⟨(a + x.val 0 * x.val 1, x.val 1), h⟩ :=
  dif_pos h

theorem chart_of_nonpos (a : ℝ) {x : Half} (h : ¬ 0 < x.val 1) : chart a x = edge a (x.val 0) :=
  dif_neg h

theorem chart_half_zero (a u : ℝ) : chart a (half u 0) = edge a u := by
  rw [chart_of_nonpos a (by simp [val_half]), val_half le_rfl]
  simp

instance : TopologicalSpace PruferSurface :=
  ⨆ a : ℝ, TopologicalSpace.coinduced (chart a) inferInstance

theorem isOpen_iff {s : Set PruferSurface} : IsOpen s ↔ ∀ a, IsOpen (chart a ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem continuous_chart (a : ℝ) : Continuous (chart a) :=
  continuous_def.2 fun _ hs => isOpen_iff.1 hs a

theorem chart_injective (a : ℝ) : Function.Injective (chart a) := by
  intro x y h
  by_cases hx : 0 < x.val 1 <;> by_cases hy : 0 < y.val 1
  · simp only [chart_of_pos a hx, chart_of_pos a hy, upper.injEq, Subtype.mk.injEq,
      Prod.mk.injEq, add_right_inj] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact half_ext (mul_right_cancel₀ hy.ne' h1) h2
  · simp [chart_of_pos a hx, chart_of_nonpos a hy] at h
  · simp [chart_of_nonpos a hx, chart_of_pos a hy] at h
  · simp only [chart_of_nonpos a hx, chart_of_nonpos a hy, edge.injEq, true_and] at h
    exact half_ext h (by linarith [half_nonneg x, half_nonneg y, not_lt.1 hx, not_lt.1 hy])

/-- For `v > 0`, the point with coordinates `(u, v)` in the half-plane of `b` has in that of `a`
the first coordinate `u + (b - a) / v`. -/
def shift (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[y 0 + c / y 1, y 1]

/-- The same change of coordinates on the half-plane. -/
def shiftHalf (c : ℝ) (x : Half) : Half := half (x.val 0 + c / x.val 1) (x.val 1)

theorem chart_shiftHalf (a b : ℝ) {x : Half} (hx : 0 < x.val 1) :
    chart a (shiftHalf (b - a) x) = chart b x := by
  have h : (shiftHalf (b - a) x).val = !₂[x.val 0 + (b - a) / x.val 1, x.val 1] :=
    val_half hx.le
  have h' : 0 < (shiftHalf (b - a) x).val 1 := by simpa [h] using hx
  rw [chart_of_pos a h', chart_of_pos b hx]
  simp only [h, upper.injEq, Subtype.mk.injEq, Prod.mk.injEq]
  constructor
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    ring
  · simp

theorem pos_of_chart_eq {a b : ℝ} {x y : Half} (hab : a ≠ b) (h : chart a x = chart b y) :
    0 < y.val 1 := by
  by_contra hy
  rw [chart_of_nonpos b hy] at h
  by_cases hx : 0 < x.val 1
  · simp [chart_of_pos a hx] at h
  · exact hab (by simpa using (by simpa [chart_of_nonpos a hx] using h : a = b ∧ _).1)

theorem eq_shiftHalf_of_chart_eq {a b : ℝ} {x y : Half} (hab : a ≠ b)
    (h : chart a x = chart b y) : x = shiftHalf (b - a) y :=
  chart_injective a (h.trans (chart_shiftHalf a b (pos_of_chart_eq hab h)).symm)

theorem isOpenMap_chart (a : ℝ) : IsOpenMap (chart a) := by
  intro U hU
  rw [isOpen_iff]
  intro b
  rcases eq_or_ne a b with rfl | hab
  · rwa [(chart_injective a).preimage_image]
  have h : chart b ⁻¹' (chart a '' U) = {y : Half | 0 < y.val 1} ∩ shiftHalf (b - a) ⁻¹' U := by
    ext y
    refine ⟨?_, fun ⟨hy, hU⟩ => ⟨_, hU, chart_shiftHalf a b hy⟩⟩
    rintro ⟨x, hx, hxy⟩
    refine ⟨pos_of_chart_eq hab hxy, ?_⟩
    rwa [mem_preimage, ← eq_shiftHalf_of_chart_eq hab hxy]
  rw [h]
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_lt continuous_const (continuous_coord 1)) hU
  exact continuous_half.comp_continuousOn
    (((continuous_coord 0).continuousOn.add
      (continuousOn_const.div (continuous_coord 1).continuousOn
      fun x hx => ne_of_gt hx)).prodMk (continuous_coord 1).continuousOn)

theorem isOpenEmbedding_chart (a : ℝ) : Topology.IsOpenEmbedding (chart a) :=
  .of_continuous_injective_isOpenMap (continuous_chart a) (chart_injective a) (isOpenMap_chart a)

/-- The index of a half-plane that contains a given point. -/
def index : PruferSurface → ℝ
  | upper _ => 0
  | edge a _ => a

theorem mem_range_chart_index (p : PruferSurface) : p ∈ range (chart (index p)) := by
  rcases p with ⟨⟨⟨x, y⟩, hy⟩⟩ | ⟨a, u⟩
  · refine ⟨half (x / y) y, ?_⟩
    have hy' : (0 : ℝ) < y := hy
    have hv : (half (x / y) y).val = !₂[x / y, y] := val_half hy'.le
    have h : 0 < (half (x / y) y).val 1 := by simpa [hv] using hy'
    rw [chart_of_pos _ h]
    simp [hv, index, hy'.ne']
  · exact ⟨half u 0, chart_half_zero a u⟩

/-- The half-plane above `a`, as a chart of the surface. -/
def chartInv (a : ℝ) : OpenPartialHomeomorph PruferSurface Half :=
  ((isOpenEmbedding_chart a).toOpenPartialHomeomorph (chart a)).symm

theorem chartInv_source (a : ℝ) : (chartInv a).source = range (chart a) := by
  simp [chartInv]

theorem chartInv_symm_apply (a : ℝ) (x : Half) : (chartInv a).symm x = chart a x := by
  simp [chartInv]

theorem chartInv_chart (a : ℝ) (x : Half) : chartInv a (chart a x) = x := by
  have := (chartInv a).right_inv (x := x) (by simp [chartInv])
  rwa [chartInv_symm_apply] at this

instance : ChartedSpace Half PruferSurface where
  atlas := range chartInv
  chartAt p := chartInv (index p)
  mem_chart_source p := by
    rw [chartInv_source]
    exact mem_range_chart_index p
  chart_mem_atlas p := mem_range_self _

/-- The change of coordinates from the half-plane of `b` to that of `a`, in the plane. -/
theorem transition_apply {a b : ℝ} (hab : a ≠ b) {x : Half} (hx : chart b x ∈ range (chart a)) :
    0 < x.val 1 ∧ (chartInv a (chart b x)).val = shift (b - a) x.val := by
  obtain ⟨z, hz⟩ := hx
  refine ⟨pos_of_chart_eq hab hz, ?_⟩
  rw [← hz, chartInv_chart, eq_shiftHalf_of_chart_eq hab hz]
  exact val_half (half_nonneg x)

theorem contDiffOn_shift (c : ℝ) : ContDiffOn ℝ ∞ (shift c) {y | y 1 ≠ 0} := by
  refine PiLp.contDiff_toLp.comp_contDiffOn (contDiffOn_pi.2 fun i => ?_)
  have hp (j : Fin 2) : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => y j) {y | y 1 ≠ 0} :=
    (contDiff_piLp_apply (p := 2)).contDiffOn
  fin_cases i
  · simpa using (hp 0).add (contDiffOn_const.div (hp 1) fun y hy => hy)
  · simpa using hp 1

instance : IsManifold (orthantCorners ({1} : Finset (Fin 2))) ∞ PruferSurface := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨b, rfl⟩ := he
  obtain ⟨a, rfl⟩ := he'
  set I := orthantCorners ({1} : Finset (Fin 2))
  have hsrc : ∀ y ∈ I.symm ⁻¹' ((chartInv b).symm ≫ₕ chartInv a).source ∩ range I,
      (I.symm y).val = y ∧ chart b (I.symm y) ∈ range (chart a) := fun y hy =>
    ⟨I.right_inv hy.2, by
      have h := hy.1
      simp only [OpenPartialHomeomorph.trans_source, mem_preimage, mem_inter_iff,
        chartInv_source, chartInv_symm_apply] at h
      exact h.2⟩
  rcases eq_or_ne a b with rfl | hab
  · refine contDiff_id.contDiffOn.congr fun y hy => ?_
    show (chartInv a ((chartInv a).symm (I.symm y))).val = y
    rw [chartInv_symm_apply, chartInv_chart, (hsrc y hy).1]
  · refine ((contDiffOn_shift (b - a)).mono fun y hy => ?_).congr fun y hy => ?_
    · have h := (transition_apply hab (hsrc y hy).2).1
      rw [(hsrc y hy).1] at h
      exact h.ne'
    · show (chartInv a ((chartInv b).symm (I.symm y))).val = _
      rw [chartInv_symm_apply, (transition_apply hab (hsrc y hy).2).2, (hsrc y hy).1]

/-- The continuous map onto the closed upper half-plane that forgets the boundary coordinate. -/
def proj : PruferSurface → ℝ × ℝ
  | upper p => p.1
  | edge a _ => (a, 0)

theorem proj_chart (a : ℝ) (x : Half) :
    proj (chart a x) = (a + x.val 0 * x.val 1, x.val 1) := by
  by_cases hx : 0 < x.val 1
  · rw [chart_of_pos a hx, proj]
  · rw [chart_of_nonpos a hx, proj, le_antisymm (not_lt.1 hx) (half_nonneg x)]
    simp

theorem continuous_proj : Continuous proj :=
  continuous_def.2 fun s hs => isOpen_iff.2 fun a => by
    have h : Continuous (proj ∘ chart a) := by
      rw [show proj ∘ chart a = _ from funext (proj_chart a)]
      exact (continuous_const.add ((continuous_coord 0).mul (continuous_coord 1))).prodMk
        (continuous_coord 1)
    exact h.isOpen_preimage s hs

instance : T2Space PruferSurface := by
  refine ⟨fun p q hpq => ?_⟩
  by_cases h : proj p = proj q
  · have hedge : index p = index q := by
      rcases p with p | ⟨a, u⟩ <;> rcases q with q | ⟨b, w⟩
      · rfl
      · exact absurd (congr_arg Prod.snd h) (ne_of_gt p.2)
      · exact absurd (congr_arg Prod.snd h).symm (ne_of_gt q.2)
      · exact congr_arg Prod.fst h
    obtain ⟨x, hx⟩ := mem_range_chart_index p
    obtain ⟨y, hy⟩ := hedge ▸ mem_range_chart_index q
    have : T2Space Half :=
      (orthantCorners ({1} : Finset (Fin 2))).isClosedEmbedding.isEmbedding.t2Space
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ :=
      t2_separation (show x ≠ y from fun e => hpq (hx.symm.trans (e ▸ hy)))
    exact ⟨_, _, isOpenMap_chart _ _ hU, isOpenMap_chart _ _ hV, ⟨x, hxU, hx⟩, ⟨y, hyV, hy⟩,
      disjoint_image_of_injective (chart_injective _) hUV⟩
  · exact separated_by_continuous continuous_proj h

instance : SeparableSpace PruferSurface := by
  have : SecondCountableTopology Half :=
    (orthantCorners ({1} : Finset (Fin 2))).isClosedEmbedding.isEmbedding.secondCountableTopology
  obtain ⟨s, hsc, hs⟩ := exists_countable_dense Half
  refine ⟨chart 0 '' s, hsc.image _, dense_iff_inter_open.2 fun U hU hne => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨x, hx⟩ := mem_range_chart_index p
  have hc : Continuous fun t : ℝ => chart (index p) (half (x.val 0) (x.val 1 + t)) :=
    (continuous_chart _).comp
      (continuous_half.comp (continuous_const.prodMk (continuous_const.add continuous_id)))
  have hhalf : half (x.val 0) (x.val 1) = x :=
    half_ext (by rw [val_half (half_nonneg x)]; rfl) (by rw [val_half (half_nonneg x)]; rfl)
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, chart (index p) (half (x.val 0) (x.val 1 + t)) ∈ U := by
    refine hc.continuousAt.preimage_mem_nhds (hU.mem_nhds ?_)
    simpa only [add_zero, hhalf, hx] using hp
  obtain ⟨t, htU, ht⟩ := ((hmem.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hpos : 0 < (half (x.val 0) (x.val 1 + t)).val 1 := by
    have := half_nonneg x
    rw [val_half (by linarith)]
    simp
    linarith
  have hne' : (chart 0 ⁻¹' U).Nonempty := ⟨shiftHalf (index p - 0) (half _ _), by
    rw [mem_preimage, chart_shiftHalf 0 _ hpos]
    exact htU⟩
  obtain ⟨z, hz, hzs⟩ := hs.inter_open_nonempty _ (hU.preimage (continuous_chart 0)) hne'
  exact ⟨chart 0 z, hz, mem_image_of_mem _ hzs⟩

/-- The Prüfer surface is not paracompact: a locally finite family of open sets in a separable
space has only countably many non-empty members, and there are uncountably many boundary
lines. -/
theorem not_paracompactSpace : ¬ ParacompactSpace PruferSurface := fun h => by
  obtain ⟨v, hv, hcover, hfin, hsub⟩ := precise_refinement (fun a => range (chart a))
    (fun a => (isOpenEmbedding_chart a).isOpen_range)
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨index p, mem_range_chart_index p⟩)
  obtain ⟨d, hdc, hd⟩ := exists_countable_dense PruferSurface
  have hne (a : ℝ) : (v a).Nonempty := by
    have ha : edge a 0 ∈ ⋃ b, v b := hcover ▸ mem_univ _
    obtain ⟨b, hb⟩ := mem_iUnion.1 ha
    obtain ⟨x, hx⟩ := hsub b hb
    by_cases hx1 : 0 < x.val 1
    · simp [chart_of_pos b hx1] at hx
    · simp only [chart_of_nonpos b hx1, edge.injEq] at hx
      exact hx.1 ▸ ⟨_, hb⟩
  refine not_countable_univ (α := ℝ) ((hdc.biUnion fun p _ =>
    (hfin.point_finite p).countable).mono fun a _ => ?_)
  obtain ⟨p, hpv, hpd⟩ := hd.inter_open_nonempty _ (hv a) (hne a)
  exact mem_biUnion hpd hpv

/-- The shear `v ↦ v + (k * v 1) • e₀` of the plane. -/
def shear (k : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := v + (k * v 1) • EuclideanSpace.single 0 1
  map_add' v w := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  map_smul' r v := by
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  invFun v := v - (k * v 1) • EuclideanSpace.single 0 1
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp

theorem det_shear_pos (k : ℝ) :
    0 < LinearMap.det (shear k : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have h : shear k = (shear (k / 2)).trans (shear (k / 2)) := by
    ext v i
    fin_cases i <;> simp [shear]; ring
  rw [h, LinearEquiv.coe_trans, LinearMap.det_comp]
  exact mul_self_pos.2 (LinearEquiv.isUnit_det' (shear (k / 2))).ne_zero

/-- The derivative of a change of coordinates is a shear. -/
theorem hasFDerivAt_shift (c : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y 1 ≠ 0) :
    HasFDerivAt (shift c) ((shear (-(c / y 1 ^ 2))).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) y := by
  have hf : shift c = fun y : EuclideanSpace ℝ (Fin 2) =>
      y + (c * (y 1)⁻¹) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext y
    ext i
    fin_cases i <;> simp [shift, div_eq_mul_inv]
  rw [hf]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have h2 := (hasFDerivAt_id y).add
    (((hasDerivAt_inv hy).comp_hasFDerivAt y h1).const_mul c |>.smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  refine h2.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [shear]; ring

/-- The coordinate change between the preferred charts at two points has positive determinant. -/
theorem exists_tangentCoordChange_eq {x₀ x : PruferSurface}
    (hx : x ∈ range (chart (index x₀))) :
    ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      (∀ v, A v = tangentCoordChange (orthantCorners ({1} : Finset (Fin 2))) x x₀ x v) ∧
        0 < LinearMap.det (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  set I := orthantCorners ({1} : Finset (Fin 2))
  obtain ⟨z, hz⟩ := mem_range_chart_index x
  have hpt : extChartAt I x x = z.val := by
    show (chartInv (index x) x).val = z.val
    conv_lhs => arg 1; arg 2; rw [← hz]
    rw [chartInv_chart]
  have hfun : ∀ y, (extChartAt I x₀ ∘ (extChartAt I x).symm) y =
      (chartInv (index x₀) (chart (index x) (I.symm y))).val := fun y => by
    show (chartInv (index x₀) ((chartInv (index x)).symm (I.symm y))).val = _
    rw [chartInv_symm_apply]
  have hmem : z.val ∈ range I := mem_range_self z
  have huniq := I.uniqueDiffOn z.val hmem
  rw [tangentCoordChange_def, hpt]
  rcases eq_or_ne (index x₀) (index x) with hab | hab
  · refine ⟨LinearEquiv.refl ℝ _, fun v => ?_, by simp⟩
    have h : fderivWithin ℝ (extChartAt I x₀ ∘ (extChartAt I x).symm) (range I) z.val =
        ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivWithinAt_id z.val (range I)).congr
        (fun y hy => by rw [hfun, hab, chartInv_chart]; exact I.right_inv hy)
        (by rw [hfun, hab, chartInv_chart]; exact I.right_inv hmem)).fderivWithin huniq
    rw [h]
    rfl
  · have hpos : 0 < z.val 1 := (transition_apply hab (hz.symm ▸ hx)).1
    refine ⟨shear (-((index x - index x₀) / z.val 1 ^ 2)), fun v => ?_, det_shear_pos _⟩
    have h : HasFDerivAt (extChartAt I x₀ ∘ (extChartAt I x).symm) _ z.val :=
      (hasFDerivAt_shift (index x - index x₀) hpos.ne').congr_of_eventuallyEq <| by
        filter_upwards [(isOpen_lt continuous_const
          (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mem_nhds hpos] with y hy
        have hy' : y ∈ range I := by
          rw [range_orthantCorners]
          intro i hi
          rw [Finset.mem_singleton.1 hi]
          exact le_of_lt hy
        have hval : (I.symm y).val = y := I.right_inv hy'
        have hy1 : 0 < (I.symm y).val 1 := by rw [hval]; exact hy
        rw [hfun, (transition_apply hab
          ⟨_, chart_shiftHalf (index x₀) (index x) hy1⟩).2, hval]
    rw [h.hasFDerivWithinAt.fderivWithin huniq]
    rfl

/-- The orientation of the Prüfer surface that is the orientation `o` of the plane in every
preferred chart. -/
def orientation
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    Manifold.Orientation (orthantCorners ({1} : Finset (Fin 2))) PruferSurface where
  toFun _ := o
  locally_const x₀ := by
    filter_upwards [(isOpenEmbedding_chart (index x₀)).isOpen_range.mem_nhds
      (mem_range_chart_index x₀)] with x hx
    obtain ⟨A, hA, hdet⟩ := exists_tangentCoordChange_eq hx
    exact ⟨A, hA, (_root_.Orientation.map_eq_iff_det_pos o A (Fintype.card_fin _)).2 hdet⟩

end PruferSurface

end FactorizationHomology
