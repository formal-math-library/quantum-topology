/-
Replacing a plane clasper with three arms by basic claspers.
-/
import Canon.Lemmas.ComplementaryLemmas.Clasper.ThinBasic
import Canon.Lemmas.ComplementaryLemmas.Clasper.ThreeArms

/-!
# Replacing a clasper with a node or a box

The disc of a plane clasper with three arms is replaced by the three linked leaves of its picture.
Each arm then becomes a basic clasper: the image of the thin copy of the model under a map of space
which lays the first leaf and the beginning of the edge as the picture asks and is affine outside
the disc.

## Main definitions

* `ComplementaryLemmas.ThreeArms.ArmMap`: such a map of space.
* `ComplementaryLemmas.ThreeArms.replacement`: the replacement of the clasper by three basic claspers.
-/

noncomputable section

open Set unitInterval Clasper
open scoped Manifold ContDiff

namespace ComplementaryLemmas.ThreeArms

open ThinClasper

/-- `ℂ × ℝ` has real dimension `3`, as an instance inside this namespace. -/
local instance fact_finrank : Fact (Module.finrank ℝ (ℂ × ℝ) = 3) := ⟨PlaneClasper.finrank_eq_three⟩

/-- The first leaf of the thin copy of the model. -/
def ring : Set (ℝ × ℝ × ℝ) :=
  {v | v.2.2 = 0 ∧ 81 / 100 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ v.1 ^ 2 + v.2.1 ^ 2 ≤ 1}

/-- The edge of the thin copy of the model, longer by `K`. -/
def bar (K : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {v | v.2.2 = 0 ∧ |v.2.1| ≤ 1 / 4 ∧ 1 / 2 ≤ v.1 ∧ v.1 ≤ 7 / 2 + K ∧
      1 ≤ v.1 ^ 2 + v.2.1 ^ 2 ∧ 1 ≤ (v.1 - (4 + K)) ^ 2 + v.2.1 ^ 2}

/-- A map of space which lays the thin copy of the model of a basic clasper along an arm `A`: its
first leaf becomes `L`, its edge becomes `E` over the disc, and outside the disc it is affine. -/
structure ArmMap (A : Arm) (L E : Set (ℂ × ℝ)) where
  /-- The map of space. -/
  toFun : C(ℝ × ℝ × ℝ, ℂ × ℝ)
  /-- It is injective near the leaves and the edge. -/
  injOn : InjOn toFun (thin A.ext '' BasicClasper.model)
  /-- How it leans across the surface, outside the disc. -/
  slope : ℂ
  /-- The first leaf ends before the edge of the disc. -/
  near : A.shift + A.long ≤ 5 / 2
  /-- Outside the disc it is affine. -/
  far_eq : ∀ v : ℝ × ℝ × ℝ, 5 / 2 ≤ A.shift + A.long * v.1 → toFun v =
    (A.dir * (((A.shift + A.long * v.1 : ℝ) : ℂ) +
      ((A.side + A.wide * v.2.1 : ℝ) : ℂ) * Complex.I) + v.2.2 * slope, v.2.2)
  /-- The first leaf. -/
  leaf_eq : toFun '' ring = L
  /-- The first leaf lies over the disc. -/
  leaf_subset : L ⊆ nodeModel
  /-- The edge over the disc. -/
  edge_eq : toFun '' bar A.ext ∩ nodeModel = E
  /-- The first part of the edge lies over the disc. -/
  mem_nodeModel : ∀ v ∈ bar A.ext, A.shift + A.long * v.1 ≤ 5 / 2 → toFun v ∈ nodeModel

namespace ArmMap

variable {A : Arm} {L E : Set (ℂ × ℝ)} (Φ : ArmMap A L E)

/-- The basic clasper along the arm. -/
def basic : BasicClasper 𝓘(ℝ, ℂ × ℝ) PlaneClasper.orientation :=
  ThinClasper.basic A.ext_nonneg Φ.toFun Φ.injOn
    (p := A.dir * ((A.shift : ℂ) + (A.side : ℂ) * Complex.I)) (a := A.dir * (A.long : ℂ))
    (b := A.dir * ((A.wide : ℂ) * Complex.I)) (c := Φ.slope) (by
      have h := PlaneClasper.norm_sq_eq_re_sq_add_im_sq A.dir
      rw [A.norm_dir] at h
      simp
      have := mul_pos A.long_pos A.wide_pos
      nlinarith) fun v hv => by
      have h1 := mul_le_mul_of_nonneg_left hv A.long_pos.le
      have h2 := A.far
      have h3 := A.long_pos
      rw [Φ.far_eq v (by nlinarith)]
      refine Prod.ext ?_ rfl
      push_cast
      ring

/-- The neighbourhood of the basic clasper along the arm. -/
theorem nbhd_basic : Φ.basic.nbhd = Φ.toFun '' (thin A.ext '' BasicClasper.model) := basic_nbhd ..

/-- The first leaf of the basic clasper along the arm. -/
theorem leaf_zero_basic : Φ.basic.leaf 0 = L := (basic_leaf_zero ..).trans Φ.leaf_eq

/-- The edge of the basic clasper along the arm. -/
theorem edge_basic : Φ.basic.edge = Φ.toFun '' bar A.ext := basic_edge ..

/-- Outside the disc the surface stays in the plane. -/
theorem apply_flat {a c : ℝ} (h : 5 / 2 ≤ A.shift + A.long * a) :
    Φ.toFun (a, c, 0) = A.pt (A.shift + A.long * a) (A.side + A.wide * c) := by
  refine (Φ.far_eq (a, c, 0) h).trans (Prod.ext ?_ rfl)
  show _ + ((0 : ℝ) : ℂ) * _ = _
  rw [Complex.ofReal_zero, zero_mul, add_zero]
  rfl

/-- The second leaf of the basic clasper is the leaf of the arm. -/
theorem leaf_one_basic : Φ.basic.leaf 1 = A.leaf '' ConstituentKind.leaf.model := by
  refine (basic_leaf_one ..).trans ?_
  have hf := A.far
  have hl := A.long_pos
  ext y
  constructor
  · rintro ⟨⟨a, c, n⟩, ⟨hn, h1, h2⟩, rfl⟩
    have hn : n = 0 := hn
    subst hn
    have ha : -1 ≤ a - (4 + A.ext) := by nlinarith [sq_nonneg c]
    refine ⟨⟨a - (4 + A.ext), c⟩, ?_, ?_⟩
    · have h := PlaneClasper.norm_sq_eq_re_sq_add_im_sq ⟨a - (4 + A.ext), c⟩
      have h0 := norm_nonneg (⟨a - (4 + A.ext), c⟩ : ℂ)
      constructor <;> nlinarith
    · rw [Φ.apply_flat (by nlinarith)]
      unfold Arm.leaf
      congr 2
      ring
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    have h := PlaneClasper.norm_sq_eq_re_sq_add_im_sq z
    have h3 := A.far_le h2
    refine ⟨(4 + A.ext + z.re, z.im, 0), ⟨rfl, ?_, ?_⟩, Φ.apply_flat (by linarith)⟩
    · show _ ≤ (4 + A.ext + z.re - (4 + A.ext)) ^ 2 + z.im ^ 2
      nlinarith
    · show (4 + A.ext + z.re - (4 + A.ext)) ^ 2 + z.im ^ 2 ≤ _
      nlinarith [norm_nonneg z]

/-- The band of the arm belongs to the edge of the basic clasper. -/
theorem band_mem_edge (p : I × I) : A.band.toFun p ∈ Φ.basic.edge := by
  have h1 := A.start_bounds p.2.2
  have h2 := A.start_lt_stop p.2.2
  have hl := A.long_pos
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  have ht0 := p.2.2.1
  have ht1 := p.2.2.2
  set a : ℝ := A.start p.2 + p.1 * (A.stop p.2 - A.start p.2) with ha
  have ha1 : 5 / 2 ≤ a := by nlinarith
  have ha2 : a ≤ A.stop p.2 := by nlinarith
  set v : ℝ := (a - A.shift) / A.long with hv
  have hv1 : A.shift + A.long * v = a := by
    rw [hv, mul_div_cancel₀ _ hl.ne']
    ring
  set c : ℝ := ((p.2 : ℝ) - 1 / 2) / 2 with hc
  have hc1 : |c| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hc2 : c ^ 2 ≤ 1 / 16 := by nlinarith [abs_le.1 hc1]
  have hr := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by linarith)
  have hr0 := Real.sqrt_nonneg (1 - c ^ 2)
  have hr1 : 1 / 2 ≤ √(1 - c ^ 2) := by nlinarith
  have hn := Φ.near
  have hv2 : 1 ≤ v := by
    by_contra hlt
    push Not at hlt
    nlinarith
  have hv3 : v ≤ 4 + A.ext - √(1 - c ^ 2) := by
    have h3 : A.shift + A.long * v ≤ A.shift + A.long * (4 + A.ext - √(1 - c ^ 2)) := by
      rw [hv1]
      exact ha2
    exact le_of_mul_le_mul_left (by linarith) hl
  rw [edge_basic]
  refine ⟨(v, c, 0), ⟨rfl, hc1, by show 1 / 2 ≤ v; linarith, by show v ≤ _; linarith, ?_, ?_⟩, ?_⟩
  · show 1 ≤ v ^ 2 + c ^ 2
    nlinarith [sq_nonneg c]
  · show 1 ≤ (v - (4 + A.ext)) ^ 2 + c ^ 2
    nlinarith
  · rw [Φ.apply_flat (by rw [hv1]; exact ha1), hv1, Arm.band_apply]
    rfl

/-- Outside the neighbourhood of the disc the edge of the basic clasper belongs to the band. -/
theorem mem_band_of_notMem {y : ℂ × ℝ} (hy : y ∈ Φ.basic.edge) (h : y ∉ nodeModel) :
    y ∈ range A.band.toFun := by
  rw [edge_basic] at hy
  obtain ⟨⟨v, c, n⟩, hb, rfl⟩ := hy
  have hfar : 5 / 2 < A.shift + A.long * v := not_le.1 fun h' => h (Φ.mem_nodeModel _ hb h')
  obtain ⟨hn, hc, -, hv1, -, hv2⟩ := hb
  have hn : n = 0 := hn
  subst hn
  have hl := A.long_pos
  have hc : |c| ≤ 1 / 4 := hc
  have hv1 : v ≤ 7 / 2 + A.ext := hv1
  have hv2 : 1 ≤ (v - (4 + A.ext)) ^ 2 + c ^ 2 := hv2
  have hc1 := abs_le.1 hc
  rw [Φ.apply_flat hfar.le] at h ⊢
  set t : I := ⟨2 * c + 1 / 2, by linarith, by linarith⟩ with ht
  have hct : ((t : ℝ) - 1 / 2) / 2 = c := by
    show (2 * c + 1 / 2 - 1 / 2) / 2 = c
    ring
  have hcr : A.cross t = A.side + A.wide * c := by rw [Arm.cross, hct]
  have h2 := A.start_lt_stop t.2
  have h3 := A.start_sq t.2
  have hc2 : c ^ 2 ≤ 1 / 16 := by nlinarith
  have hr := Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by linarith)
  have hr0 := Real.sqrt_nonneg (1 - c ^ 2)
  have hstop : A.shift + A.long * v ≤ A.stop t := by
    rw [Arm.stop, hct]
    have : v ≤ 4 + A.ext - √(1 - c ^ 2) := by
      by_contra hlt
      push Not at hlt
      nlinarith
    have := mul_le_mul_of_nonneg_left this hl.le
    linarith
  have hstart : A.start t ≤ A.shift + A.long * v := by
    by_contra hlt
    push Not at hlt
    refine h ⟨?_, by show |(0 : ℝ)| ≤ 3; norm_num⟩
    have h4 := A.norm_pt_sq (A.shift + A.long * v) (A.side + A.wide * c)
    rw [← hcr] at h4 ⊢
    nlinarith [norm_nonneg (A.pt (A.shift + A.long * v) (A.cross t)).1]
  have hd : 0 < A.stop t - A.start t := by linarith
  refine ⟨(⟨(A.shift + A.long * v - A.start t) / (A.stop t - A.start t),
    div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, t), ?_⟩
  rw [Arm.band_apply]
  show A.pt (A.start t + (A.shift + A.long * v - A.start t) / (A.stop t - A.start t) *
    (A.stop t - A.start t)) (A.cross t) = _
  rw [div_mul_cancel₀ _ hd.ne', hcr]
  congr 1
  ring

include Φ in
/-- Where the band leaves the disc it belongs to the picture of the edge. -/
theorem band_zero_mem (t : I) : A.band.toFun (0, t) ∈ E ∩ {p | ‖p.1‖ = 3} := by
  have h1 : A.band.toFun (0, t) = A.pt (A.start t) (A.cross t) := by
    rw [Arm.band_apply]
    simp
  have h2 := A.norm_pt_sq (A.start t) (A.cross t)
  rw [A.start_sq t.2] at h2
  have h3 : ‖(A.band.toFun (0, t)).1‖ = 3 := by
    rw [h1]
    nlinarith [norm_nonneg (A.pt (A.start t) (A.cross t)).1]
  refine ⟨?_, h3⟩
  rw [← Φ.edge_eq, ← edge_basic]
  refine ⟨Φ.band_mem_edge _, h3.le, ?_⟩
  rw [h1]
  show |(0 : ℝ)| ≤ 3
  norm_num

end ArmMap

/-- The neighbourhood of the disc, as a map into space. -/
def inclusion : C(nodeModel, ℂ × ℝ) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The image of the neighbourhood of the disc. -/
theorem range_inclusion : range inclusion = nodeModel := Subtype.range_coe

/-- The image of a part of the neighbourhood of the disc. -/
theorem inclusion_image (S : Set (ℂ × ℝ)) : inclusion '' ((↑) ⁻¹' S) = nodeModel ∩ S :=
  Subtype.image_preimage_coe _ _

/-- The ends of the arms at the disc. -/
def ends : {x : Fin 3 × Bool // target x = 0} ≃ Fin 3 where
  toFun x := x.1.1
  invFun e := ⟨(e, false), rfl⟩
  left_inv := by
    rintro ⟨⟨e, b⟩, h⟩
    cases b
    · rfl
    · exact absurd h (Fin.succ_ne_zero e)
  right_inv _ := rfl

variable {A : Fin 3 → Arm} {L E : Fin 3 → Set (ℂ × ℝ)} (Φ : ∀ e, ArmMap (A e) (L e) (E e))

/-- Over the disc the basic claspers of the arms show the given picture. -/
theorem picture (x : {x : Fin 3 × Bool // target x = 0}) :
    (∀ t, (A x.1.1).band.toFun (if x.1.2 then 1 else 0, t) ∈
      inclusion '' ((↑) ⁻¹' (E (ends x) ∩ {p | ‖p.1‖ = 3}))) ∧
    (Φ x.1.1).basic.leaf (if x.1.2 then 1 else 0) = inclusion '' ((↑) ⁻¹' L (ends x)) ∧
    (Φ x.1.1).basic.edge ∩ range inclusion = ⋃ (y : {x : Fin 3 × Bool // target x = 0})
      (_ : y.1.1 = x.1.1), inclusion '' ((↑) ⁻¹' E (ends y)) := by
  obtain ⟨e, rfl⟩ := ends.symm.surjective x
  have hE : E e ⊆ nodeModel := by
    rw [← (Φ e).edge_eq]
    exact inter_subset_right
  refine ⟨fun t => ?_, ?_, ?_⟩
  · have h := (Φ e).band_zero_mem t
    rw [inclusion_image]
    exact ⟨hE h.1, h⟩
  · rw [inclusion_image]
    exact (Φ e).leaf_zero_basic.trans (inter_eq_self_of_subset_right (Φ e).leaf_subset).symm
  · have h1 : (Φ e).basic.edge ∩ range inclusion = E e := by
      rw [(Φ e).edge_basic, range_inclusion, (Φ e).edge_eq]
    refine h1.trans (Subset.antisymm (fun y hy => ?_) (iUnion₂_subset fun y hy => ?_))
    · refine mem_iUnion₂.2 ⟨ends.symm e, rfl, ?_⟩
      rw [inclusion_image]
      exact ⟨hE hy, hy⟩
    · rw [inclusion_image, show ends y = e from hy]
      exact inter_subset_right

variable (hA : Pairwise fun e e' => Disjoint (A e).region (A e').region) {κ : ConstituentKind}
  (hκ : κ = .node ∨ κ = .box)
  (hΦ : Pairwise fun e e' => Disjoint ((Φ e).toFun '' (thin (A e).ext '' BasicClasper.model))
    ((Φ e').toFun '' (thin (A e').ext '' BasicClasper.model)))
  (hn : κ = .node → L = borromeanLeaf ∧ E = borromeanEdge)
  (hb : κ = .box → L = boxLeaf ∧ E = boxEdge)

include hκ in
/-- The model of a node and of a box is the closed unit disc. -/
theorem model_eq : κ.model = Metric.closedBall 0 1 := by
  rcases hκ with rfl | rfl <;> rfl

/-- The only node or box is the disc. -/
theorem eq_zero_of_kind {c : Fin 4} (h : kind κ c = .node ∨ kind κ c = .box) : c = 0 := by
  revert h
  refine Fin.cases (fun _ => rfl) (fun e h => ?_) c
  rcases h with h | h
  · exact absurd (show ConstituentKind.leaf = .node from h) (by decide)
  · exact absurd (show ConstituentKind.leaf = .box from h) (by decide)

/-- The replacement of a plane clasper with three arms by three basic claspers. -/
def replacement : (clasper hA κ hκ).BasicReplacement PlaneClasper.orientation where
  nbhd := univ
  surface_subset := by rw [interior_univ]; exact subset_univ _
  basic e := (Φ e).basic
  nbhd_subset _ := subset_univ _
  disjoint e e' h := (hΦ h).mono (Φ e).nbhd_basic.le (Φ e').nbhd_basic.le
  basic_ne_link _ _ x := isEmptyElim x
  nodeChart _ _ := inclusion
  nodeChart_injective _ _ := Subtype.val_injective
  nodeChart_mem c h f hf := by
    have h := mem_orientedCharts_of_affine (β := inclusion.comp f) (p := 0) (a := 1)
      (b := Complex.I) (c := 0) (k := 1) one_pos (by simp) fun q => by
        refine (hf q).trans (Prod.ext ?_ (mul_one _).symm)
        simp
    exact ⟨_, h, SkeinCube.mem_isotopicBalls_self (SkeinCube.isTameBall_of_mem_orientedCharts _ h)⟩
  nodeChart_piece c h := by
    obtain rfl := eq_zero_of_kind h
    refine (inclusion_image {p | p.2 = 0}).trans ?_
    ext ⟨w, n⟩
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      have h2 : n = 0 := h2
      subst h2
      have h1 : ‖w‖ ≤ 3 := h1
      refine ⟨⟨w / 3, ?_⟩, Prod.ext (mul_div_cancel₀ _ three_ne_zero) rfl⟩
      show w / 3 ∈ κ.model
      rw [model_eq hκ, mem_closedBall_zero_iff, norm_div, Complex.norm_ofNat]
      linarith
    · rintro ⟨⟨z, hz⟩, h1⟩
      have hz : z ∈ κ.model := hz
      rw [model_eq hκ, mem_closedBall_zero_iff] at hz
      have h1 : ((3 : ℂ) * z, (0 : ℝ)) = (w, n) := h1
      rw [← h1]
      refine ⟨⟨?_, by show |(0 : ℝ)| ≤ 3; norm_num⟩, rfl⟩
      show ‖(3 : ℂ) * z‖ ≤ 3
      rw [norm_mul, Complex.norm_ofNat]
      linarith
  range_nodeChart_subset _ _ := subset_univ _
  nodeChart_ne_link _ _ _ x := isEmptyElim x
  nodeChart_disjoint c h c' h' hne :=
    absurd ((eq_zero_of_kind h).trans (eq_zero_of_kind h').symm) hne
  nodeChart_inter_surface c h := by
    obtain rfl := eq_zero_of_kind h
    rintro y ⟨hy, h1 | h1⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 h1
      revert hc
      refine Fin.cases .inl (fun e hc => ?_) c
      obtain ⟨z, hz⟩ := hc
      have h2 : 3 < ‖y.1‖ := by
        rw [← hz]
        exact (A e).three_lt_norm_leaf z.2.2
      rw [range_inclusion] at hy
      exact absurd hy.1 (not_le.2 h2)
    · obtain ⟨e, he⟩ := mem_iUnion.1 h1
      exact .inr (mem_iUnion.2 ⟨⟨(e, false), rfl⟩, he⟩)
  edge_mem e s t _ := (Φ e).band_mem_edge (s, t)
  edge_subset e y hy := by
    by_cases h : y ∈ nodeModel
    · refine .inr (mem_iUnion.2 ⟨false, .inr (mem_iUnion.2 ⟨hκ, ?_⟩)⟩)
      rw [range_inclusion]
      exact h
    · exact .inl ((Φ e).mem_band_of_notMem hy h)
  leaf_eq e b h := by
    cases b
    · exact absurd h (show κ ≠ .leaf by rcases hκ with rfl | rfl <;> decide)
    · refine (Φ e).leaf_one_basic.trans ?_
      ext y
      exact ⟨fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩, fun ⟨z, h⟩ => ⟨z, z.2, h⟩⟩
  diskLeaf_eq e b h := by
    cases b
    · exact absurd h (show κ ≠ .diskLeaf by rcases hκ with rfl | rfl <;> decide)
    · exact absurd (show ConstituentKind.leaf = .diskLeaf from h) (by decide)
  node_eq c h := by
    obtain rfl := eq_zero_of_kind (.inl h)
    obtain ⟨rfl, rfl⟩ := hn h
    exact ⟨ends, picture Φ⟩
  box_eq c h := by
    obtain rfl := eq_zero_of_kind (.inr h)
    obtain ⟨rfl, rfl⟩ := hb h
    exact ⟨ends, rfl, picture Φ⟩

end ComplementaryLemmas.ThreeArms
