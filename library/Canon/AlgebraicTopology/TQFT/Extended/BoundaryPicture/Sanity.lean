import Canon.AlgebraicTopology.TQFT.Extended.BoundaryPicture
import Mathlib.CategoryTheory.Adjunction.Unique
import Canon.Lemmas.Bordism.Corners.ColoredSquare
import Mathlib.Topology.LocallyConstant.Basic

open Matrix unitInterval CategoryTheory Set Real
open scoped ContDiff

noncomputable section

universe u v w

namespace Bordism

open OrthoFramedPoints OrthoFramedArcs ColoredFramedArcs
open scoped Topology

/-- `b_+ : ∅⁰ → +` is a 1-morphism of `Bord^fr_{2,B}` for a boundary theory `1 → τ≤2F`: at its
coloured end `t = 0`, `f₂ = +d/dt` is the inward normal.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem boundaryArcPos_isColoredFramed : boundaryArcPos.IsColoredFramed fun _ _ => false := by
  rintro i (_ | _) h
  · simp [boundaryArcPos, rotationPath, rotationMatrix]
  · simp [boundaryArcPos] at h

/-- `b_+` is not coloured by a boundary theory `τ≤2F → 1`: its `f₂` is not the outward normal.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem not_boundaryArcPos_isColoredFramed_outward :
    ¬ boundaryArcPos.IsColoredFramed fun _ _ => true := by
  intro h
  have h0 : boundaryArcPos.frame () 0 = 1 := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [boundaryArcPos, rotationPath, rotationMatrix])
  have := (h () false rfl).2
  norm_num [h0] at this

/-- Strata on `ℝ` with one corner `0`, coloured, bounding the coloured edge `(0, ∞)`: a coloured
corner needs no constancy partner.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem exists_coloredStrata_single_colored_corner :
    ∃ S : ColoredStrata ℝ, S.corners = {0} ∧ S.coloredCorners = {0} :=
  ⟨{ edges := Ioi 0, corners := {0}, coloredEdges := Ioi 0, coloredCorners := {0}
     coloredEdges_subset := subset_rfl
     isClopen_coloredEdges := by rw [Subtype.coe_preimage_self]; exact isClopen_univ
     coloredCorners_eq := by
      rw [closure_Ioi, singleton_inter_of_mem (Set.mem_Ici.2 le_rfl)]
     exists_homeomorph_Ico := fun y hy => by
      rw [mem_singleton_iff.1 hy]
      have h : Iio (1 : ℝ) ∩ (Ioi 0 ∪ {0}) = Ico 0 1 := by
        rw [Ioi_union_left, inter_comm, Ici_inter_Iio]
      exact ⟨Iio 1, isOpen_Iio, by norm_num, Homeomorph.setCongr h, fun _ => rfl⟩
     arrows := fun y => if y = 0 then [false] else []
     arrows_interior := fun _ hy => if_neg fun h => hy (Or.inr h)
     arrows_colored := fun _ hy => if_neg (ne_of_gt hy)
     length_arrows_edges := fun _ hy => (hy.2 hy.1).elim
     arrows_coloredCorners := fun y hy => by rw [mem_singleton_iff.1 hy, if_pos rfl]; rfl
     length_arrows_corners := fun _ hy => (hy.2 hy.1).elim
     constancy :=
      { swap := fun c => (c.2.2 c.2.1).elim, swap_swap := fun c => (c.2.2 c.2.1).elim
        swap_ne := fun c => (c.2.2 c.2.1).elim, path := fun c => (c.2.2 c.2.1).elim
        path_zero := fun c => (c.2.2 c.2.1).elim, path_swap := fun c => (c.2.2 c.2.1).elim
        path_mem := fun c => (c.2.2 c.2.1).elim, path_injective := fun c => (c.2.2 c.2.1).elim
        arrows_path := fun c => (c.2.2 c.2.1).elim }
     head_arrows_swap := fun c => (c.2.2 c.2.1).elim
     eventually_arrows := fun _ _ =>
      eventually_nhdsWithin_of_forall fun _ hz => (hz.1.2 hz.1.1).elim }, rfl, rfl⟩

/-- No strata on `ℝ` have a single uncoloured corner: it would need a constancy partner.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem not_exists_coloredStrata_single_uncolored_corner :
    ¬ ∃ S : ColoredStrata ℝ, S.corners = {0} ∧ S.coloredCorners = ∅ := by
  rintro ⟨S, h1, h2⟩
  let c : ↥(S.corners \ S.coloredCorners) := ⟨0, by rw [h1, h2]; simp⟩
  have hm : ((S.constancy.swap c : ℝ) : ℝ) ∈ ({0} : Set ℝ) :=
    (Set.ext_iff.1 h1 _).1 (S.constancy.swap c).2.1
  exact S.constancy.swap_ne c (Subtype.ext hm)

/-- No strata on `ℝ` colour a single point `1/2` in the middle of the edge `(0, ∞)`: the coloured
edges are a union of components of the edges, not a point inside one.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem not_exists_coloredStrata_point_colored_edge :
    ¬ ∃ S : ColoredStrata ℝ, S.edges = Ioi 0 ∧ S.coloredEdges = {1 / 2} := by
  rintro ⟨S, he, hc⟩
  have : PreconnectedSpace S.edges :=
    isPreconnected_iff_preconnectedSpace.1 (he ▸ isPreconnected_Ioi)
  rcases isClopen_iff.1 S.isClopen_coloredEdges with h | h
  · have hm : (⟨1 / 2, by rw [he]; norm_num⟩ : S.edges) ∈ ((↑) ⁻¹' S.coloredEdges : Set S.edges) :=
      by rw [mem_preimage, hc]; rfl
    rw [h] at hm
    exact hm
  · have hm : (⟨1, by rw [he]; norm_num⟩ : S.edges) ∈ ((↑) ⁻¹' S.coloredEdges : Set S.edges) := by
      rw [h]; trivial
    rw [mem_preimage, hc, mem_singleton_iff] at hm
    norm_num at hm

/-- A coloured corner carries exactly one arrow of time: no strata on `ℝ` with the coloured corner
`0` carry no arrow at `0`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem not_exists_coloredStrata_colored_corner_no_arrow :
    ¬ ∃ S : ColoredStrata ℝ, S.corners = {0} ∧ S.coloredCorners = {0} ∧ S.arrows 0 = [] := by
  rintro ⟨S, -, h2, h3⟩
  have h := S.arrows_coloredCorners 0 (by rw [h2]; rfl)
  rw [h3] at h
  exact absurd h (by decide)

/-- The corner `0` of `ℝ` bounding two coloured edges `(-∞, 0)` and `(0, ∞)` (the all-coloured
corner, in one dimension) is no coloured corner: near `0` the coloured part `ℝ` is not `[0, 1)`
with `0` at its end.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem not_exists_coloredStrata_two_colored_edges :
    ¬ ∃ S : ColoredStrata ℝ, S.corners = {0} ∧ S.coloredEdges = {0}ᶜ := by
  rintro ⟨S, hc, he⟩
  have hcc : S.coloredCorners = {0} := by
    rw [S.coloredCorners_eq, hc, he, closure_compl_singleton, inter_univ]
  obtain ⟨U, hU, h0U, e, he0⟩ := S.exists_homeomorph_Ico 0 (by rw [hcc]; rfl)
  have hT : ∀ x ∈ U, x ∈ U ∩ (S.coloredEdges ∪ S.coloredCorners) := fun x hx => by
    refine ⟨hx, ?_⟩
    rw [he, hcc]
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · exact Or.inl hx0
  let g : Ioo (0 : ℝ) 1 → ℝ := fun r => (e.symm ⟨r, r.2.1.le, r.2.2⟩ : ℝ)
  have hg : Continuous g := continuous_subtype_val.comp (e.symm.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _))
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hmem : ∀ x ∈ U, x ≠ 0 → x ∈ range g := fun x hx hx0 => by
    have hr : (e ⟨x, hT x hx⟩ : ℝ) ≠ 0 := fun h => hx0 (congrArg Subtype.val
      (e.injective (Subtype.ext (h.trans (he0 (hT 0 h0U)).symm))))
    exact ⟨⟨e ⟨x, hT x hx⟩, lt_of_le_of_ne (e _).2.1 (Ne.symm hr), (e _).2.2⟩,
      congrArg Subtype.val (e.symm_apply_apply ⟨x, hT x hx⟩)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU 0 h0U
  have ha : -(ε / 2) ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have hb : ε / 2 ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith)
  have h0 : (0 : ℝ) ∈ range g := (isPreconnected_range hg).Icc_subset
    (hmem _ ha (neg_ne_zero.2 (half_pos hε).ne')) (hmem _ hb (half_pos hε).ne')
    (show (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) from ⟨by linarith, by linarith⟩)
  obtain ⟨r, hr⟩ := h0
  have h1 : e.symm ⟨r, r.2.1.le, r.2.2⟩ = ⟨0, hT 0 h0U⟩ := Subtype.ext hr
  have h2 := congrArg (fun z => (e z : ℝ)) h1
  simp only [Homeomorph.apply_symm_apply] at h2
  rw [he0 (hT 0 h0U)] at h2
  exact r.2.1.ne' h2

/-- The empty 2-morphism of `Bord^fr_{2,B}`. -/
def emptyColoredSurface (b : Bool) : ColoredSurface b where
  carrier := Empty
  charted := ChartedSpace.empty _ _
  isManifold := by
    let _ := ChartedSpace.empty (EuclideanQuadrant 2) Empty; exact IsManifold.empty ∞
  strata :=
    { edges := ∅, corners := ∅, coloredEdges := ∅, coloredCorners := ∅
      coloredEdges_subset := subset_rfl
      isClopen_coloredEdges := by rw [preimage_empty]; exact isClopen_empty
      coloredCorners_eq := (empty_inter _).symm
      exists_homeomorph_Ico := fun y => y.elim
      arrows := fun _ => [], arrows_interior := fun y => y.elim, arrows_colored := fun y => y.elim
      length_arrows_edges := fun y => y.elim, arrows_coloredCorners := fun y => y.elim
      length_arrows_corners := fun y => y.elim
      constancy :=
      { swap := fun c => c.1.elim, swap_swap := fun c => c.1.elim, swap_ne := fun c => c.1.elim
        path := fun c => c.1.elim, path_zero := fun c => c.1.elim, path_swap := fun c => c.1.elim
        path_mem := fun c => c.1.elim, path_injective := fun c => c.1.elim
        arrows_path := fun c => c.1.elim }
      head_arrows_swap := fun c => c.1.elim, eventually_arrows := fun y => y.elim }
  corners_eq := Set.ext fun y => y.elim
  edges_eq := Set.ext fun y => y.elim
  frame := fun _ y => y.elim
  continuous_frame := fun _ =>
    ⟨fun s _ => by rw [Set.eq_empty_of_isEmpty (_ ⁻¹' s)]; exact isOpen_empty⟩
  linearIndependent_frame := fun y => y.elim
  frame_colored := fun y => y.elim

/-- The empty surface is a 2-morphism of `Bord^fr_{2,B}` (for either colouring convention).
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem nonempty_coloredSurface (b : Bool) : Nonempty (ColoredSurface b) :=
  ⟨emptyColoredSurface b⟩

/-- No 2-morphism of `Bord^fr_{2,B}` is the (non-compact) model quadrant itself.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem ColoredSurface.isEmpty_homeomorph_quadrant (b : Bool) (S : ColoredSurface b) :
    IsEmpty (S.carrier ≃ₜ EuclideanQuadrant 2) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_range ((PiLp.continuous_apply 2 _ 0).comp
    (continuous_subtype_val.comp e.continuous))).bddAbove
  have h := hM ⟨e.symm ⟨WithLp.toLp 2 fun _ => |M| + 1,
    fun _ => (by positivity : (0 : ℝ) ≤ |M| + 1)⟩, rfl⟩
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply, PiLp.toLp_apply] at h
  linarith [le_abs_self M]

/-- The empty 2-morphism of `Bord^fr_{2,B}` for a boundary theory `1 → τ≤2F` (`f₂` inward): the
degenerate witness of `ColoredSurface`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
def emptyColoredSurfaceInward : ColoredSurface false :=
  emptyColoredSurface false

namespace BoundaryPicture

/-- The corners of the square `I × I`. -/
def squareCorners : Set (I × I) := {y | (y.1 = 0 ∨ y.1 = 1) ∧ (y.2 = 0 ∨ y.2 = 1)}

/-- The corners on the coloured side `{0} × I`. -/
def squareColoredCorners : Set (I × I) := {y | y.1 = 0 ∧ (y.2 = 0 ∨ y.2 = 1)}

/-- The open edges of the square `I × I`. -/
def squareEdges : Set (I × I) := {y | y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1} \ squareCorners

/-- The uncoloured corners `(1, 0)`, `(1, 1)`. -/
abbrev SquareUncolored := ↥(squareCorners \ squareColoredCorners)

/-- An uncoloured corner of the square lies on `{1} × I`, at `s = 0` or `s = 1`. -/
theorem squareUncolored_spec (c : SquareUncolored) : c.1.1 = 1 ∧ (c.1.2 = 0 ∨ c.1.2 = 1) := by
  obtain ⟨_, ⟨h1 | h1, h2⟩, h3⟩ := c
  · exact absurd ⟨h1, h2⟩ h3
  · exact ⟨h1, h2⟩

/-- Two uncoloured corners with the same `s` coordinate are equal. -/
theorem squareUncolored_ext {c c' : SquareUncolored} (h : c.1.2 = c'.1.2) : c = c' :=
  Subtype.ext (Prod.ext ((squareUncolored_spec c).1.trans (squareUncolored_spec c').1.symm) h)

/-- The constancy involution `(1, 0) ↔ (1, 1)`. -/
def squareSwap (c : SquareUncolored) : SquareUncolored :=
  ⟨(1, σ c.1.2), by
    refine ⟨⟨Or.inr rfl, ?_⟩, fun h => one_ne_zero h.1⟩
    rcases (squareUncolored_spec c).2 with h | h <;> simp [h]⟩

/-- The constancy path along `{1} × I`, from `c` to `squareSwap c`. -/
def squarePath (c : SquareUncolored) : C(I, I × I) :=
  if c.1.2 = 0 then ⟨fun t => (1, t), by fun_prop⟩ else ⟨fun t => (1, σ t), by fun_prop⟩

/-- The constancy path of `c` runs up `{1} × I` from `(1, 0)`, down it from `(1, 1)`. -/
theorem squarePath_apply (c : SquareUncolored) (t : I) :
    squarePath c t = (1, if c.1.2 = 0 then t else σ t) := by
  unfold squarePath; split_ifs <;> rfl

/-- Every point of `{1} × I` is on an edge or is an uncoloured corner. -/
theorem one_mem_squareEdges_union (u : I) :
    ((1 : I), u) ∈ squareEdges ∪ squareCorners \ squareColoredCorners := by
  by_cases hu : u = 0 ∨ u = 1
  · exact Or.inr ⟨⟨Or.inr rfl, hu⟩, fun h => one_ne_zero h.1⟩
  · exact Or.inl ⟨Or.inr (Or.inl rfl), fun h => hu h.2⟩

/-- Arrows of time on `I × I`: inward on the bottom side, outward on the top side and on the
constancy edge `{1} × I`; both at the corners `(1, 0)` and `(1, 1)`. -/
def squareArrows (y : I × I) : List Bool :=
  (if y.2 = 0 then [false] else if y.2 = 1 then [true] else []) ++ if y.1 = 1 then [true] else []

/-- The arrows of time of the square on its horizontal sides. -/
theorem squareArrows_of_ne {t : I} (h : t ≠ 1) :
    squareArrows (t, 0) = [false] ∧ squareArrows (t, 1) = [true] := by
  simp [squareArrows, h]

/-- On the constancy edge `{1} × I` the square has one arrow of time, which is outward. -/
theorem squareArrows_one {s : I} (h0 : s ≠ 0) (h1 : s ≠ 1) : squareArrows (1, s) = [true] := by
  simp [squareArrows, h0, h1]

/-- The constancy paths of the square fill its side `{1} × I`. -/
theorem iUnion_range_squarePath : ⋃ c, range (squarePath c) = {y | y.1 = 1} := by
  refine subset_antisymm (iUnion_subset fun c => ?_) fun y hy => mem_iUnion.2
    ⟨⟨(1, 0), ⟨Or.inr rfl, Or.inl rfl⟩, fun h => one_ne_zero h.1⟩, y.2, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [squarePath_apply]
    rfl
  · rw [squarePath_apply, if_pos rfl]
    exact Prod.ext (Eq.symm hy) rfl

/-- The coloured side `{0} × I` near the end `φ⁻¹ 0`, as `[0, 1)` by `(0, s) ↦ φ s`. -/
def squareEnd (φ : I ≃ₜ I) :
    ↥({p : I × I | (φ p.2 : ℝ) < 1} ∩ {p | p.1 = 0}) ≃ₜ Ico (0 : ℝ) 1 where
  toFun p := ⟨φ p.1.2, (φ p.1.2).2.1, p.2.1⟩
  invFun r := ⟨((0 : I), φ.symm ⟨r, r.2.1, r.2.2.le⟩), by
    change ((φ (φ.symm ⟨r, r.2.1, r.2.2.le⟩) : I) : ℝ) < 1
    rw [Homeomorph.apply_symm_apply]; exact r.2.2, rfl⟩
  left_inv p := Subtype.ext (Prod.ext p.2.2.symm
    ((congrArg φ.symm (Subtype.ext rfl)).trans (φ.symm_apply_apply _)))
  right_inv r := Subtype.ext (by simp)
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
    (φ.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
  continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk
    (φ.symm.continuous.comp (Continuous.subtype_mk continuous_subtype_val _))) _

/-- The coloured edge and the coloured corners of the square make up its side `{0} × I`. -/
theorem squareColored_union :
    {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} ∪ squareColoredCorners = {p | p.1 = 0} := by
  ext ⟨t, s⟩
  simp only [squareColoredCorners, mem_union, mem_ofPred_eq]
  by_cases h0 : s = 0 <;> by_cases h1 : s = 1 <;> simp [h0, h1]

/-- The end `(0, φ⁻¹ 0)` of the coloured side has a neighbourhood in it homeomorphic to
`[0, 1)`, the end going to `0`. -/
theorem squareEnd_exists (φ : I ≃ₜ I) (y : I × I) (h2 : φ y.2 = 0) :
    ∃ U : Set (I × I), IsOpen U ∧ y ∈ U ∧
      ∃ e : ↥(U ∩ ({y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} ∪ squareColoredCorners)) ≃ₜ
        Ico (0 : ℝ) 1,
        ∀ hy : y ∈ U ∩ ({y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} ∪ squareColoredCorners),
          (e ⟨y, hy⟩ : ℝ) = 0 := by
  refine ⟨{p : I × I | (φ p.2 : ℝ) < 1},
    isOpen_lt (continuous_subtype_val.comp (φ.continuous.comp continuous_snd)) continuous_const,
    by simp [h2], (Homeomorph.setCongr (by rw [squareColored_union])).trans (squareEnd φ),
    fun _ => ?_⟩
  change ((φ y.2 : I) : ℝ) = 0
  rw [h2]; rfl

/-- The closure of the coloured edge `{0} × (0, 1)` is the side `{0} × I`. -/
theorem closure_squareColoredEdges :
    closure {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} = {0} ×ˢ univ := by
  have : {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} = {0} ×ˢ Ioo 0 1 := by
    ext y; simp [unitInterval.pos_iff_ne_zero, unitInterval.lt_one_iff_ne_one]
  rw [this, closure_prod_eq, closure_singleton, closure_Ioo zero_ne_one]
  ext y; simp only [mem_prod, mem_Icc, mem_univ, and_true]
  exact and_iff_left ⟨unitInterval.nonneg', unitInterval.le_one'⟩

end BoundaryPicture

open BoundaryPicture in
/-- The strata of the square `Y = I × I` (coordinates `(t, s)`) of the square meant as the
identity of `b_+ : ∅⁰ → +` (our model, not drawn in §2.1.6): the edge `{0} × (0, 1)` coloured
by `β` with its two corners (`(0, 0)` incoming, `(0, 1)` outgoing, each the end of `{0} × I`),
the bottom edge incoming and the top edge outgoing, and the constancy edge `{1} × I` (the `+`
end times `I`) joining the uncoloured corners `(1, 0)` and `(1, 1)`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
def squareColoredStrata : ColoredStrata (I × I) where
  edges := squareEdges
  corners := squareCorners
  coloredEdges := {y | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1}
  coloredCorners := squareColoredCorners
  coloredEdges_subset := by
    rintro ⟨t, s⟩ ⟨rfl, h0, h1⟩
    exact ⟨Or.inl rfl, fun h => h.2.elim h0 h1⟩
  isClopen_coloredEdges := by
    have hc : ((↑) ⁻¹' {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} : Set squareEdges) =
        (↑) ⁻¹' {y : I × I | y.1 = 0} := by
      ext ⟨⟨t, s⟩, hy⟩
      simp only [mem_preimage, mem_ofPred_eq]
      exact ⟨And.left, fun ht => ⟨ht, fun hs => hy.2 ⟨Or.inl ht, Or.inl hs⟩,
        fun hs => hy.2 ⟨Or.inl ht, Or.inr hs⟩⟩⟩
    have ho : ((↑) ⁻¹' {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} : Set squareEdges) =
        (↑) ⁻¹' {y : I × I | y.1 ≠ 1 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} := by
      ext ⟨⟨t, s⟩, hy⟩
      simp only [mem_preimage, mem_ofPred_eq]
      refine ⟨fun ⟨ht, hs⟩ => ⟨by rw [ht]; exact zero_ne_one, hs⟩,
        fun ⟨ht, hs0, hs1⟩ => ⟨?_, hs0, hs1⟩⟩
      rcases hy.1 with h | h | h | h
      exacts [h, (ht h).elim, (hs0 h).elim, (hs1 h).elim]
    refine ⟨?_, ?_⟩
    · rw [hc]
      exact (isClosed_eq continuous_fst continuous_const).preimage continuous_subtype_val
    · rw [ho]
      exact ((isOpen_ne_fun continuous_fst continuous_const).inter
        ((isOpen_ne_fun continuous_snd continuous_const).inter
          (isOpen_ne_fun continuous_snd continuous_const))).preimage continuous_subtype_val
  coloredCorners_eq := by
    rw [closure_squareColoredEdges]
    ext ⟨t, s⟩
    simp only [squareColoredCorners, squareCorners, mem_ofPred_eq, mem_inter_iff, mem_prod,
      mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun ⟨ht, hs⟩ => ⟨⟨Or.inl ht, hs⟩, ht⟩, fun ⟨⟨_, hs⟩, ht⟩ => ⟨ht, hs⟩⟩
  exists_homeomorph_Ico := by
    rintro ⟨t, s⟩ ⟨-, hs | hs⟩
    · exact squareEnd_exists (Homeomorph.refl I) _ hs
    · exact squareEnd_exists unitInterval.symmHomeomorph _
        (by simpa [unitInterval.symmHomeomorph] using hs)
  arrows := squareArrows
  arrows_interior := by
    rintro ⟨t, s⟩ h
    have h' : ¬ (t = 0 ∨ t = 1 ∨ s = 0 ∨ s = 1) := fun h' => h (by
      by_cases hc : (t, s) ∈ squareCorners
      exacts [Or.inr hc, Or.inl ⟨h', hc⟩])
    simp only [not_or] at h'
    simp [squareArrows, h']
  arrows_colored := by
    rintro ⟨t, s⟩ ⟨rfl, h0, h1⟩; simp [squareArrows, h0, h1]
  length_arrows_edges := by
    rintro ⟨t, s⟩ ⟨⟨h, hc⟩, hn⟩
    simp only [squareCorners, mem_ofPred_eq] at h hc hn
    by_cases ht : t = 1
    · have hs : ¬ (s = 0 ∨ s = 1) := fun hs => hc ⟨Or.inr ht, hs⟩
      simp only [not_or] at hs
      simp [squareArrows, ht, hs]
    · have hs : s = 0 ∨ s = 1 := by tauto
      rcases hs with rfl | rfl <;> simp [squareArrows, ht]
  arrows_coloredCorners := by
    rintro ⟨t, s⟩ ⟨rfl, rfl | rfl⟩ <;> simp [squareArrows]
  length_arrows_corners := by
    rintro y hy
    obtain ⟨h1, h2⟩ := squareUncolored_spec ⟨y, hy⟩
    simp only at h1 h2
    rcases h2 with h2 | h2 <;> simp [squareArrows, h1, h2]
  constancy :=
    { swap := squareSwap
      swap_swap := fun c => squareUncolored_ext (unitInterval.symm_symm _)
      swap_ne := fun c h => by
        have h' := congrArg (fun y : SquareUncolored => y.1.2) h
        rcases (squareUncolored_spec c).2 with hc | hc <;> simp [squareSwap, hc] at h'
      path := squarePath
      path_zero := fun c => by
        obtain ⟨h1, h2⟩ := squareUncolored_spec c
        rw [squarePath_apply]
        rcases h2 with h | h <;> simp [h, h1, Prod.ext_iff]
      path_swap := fun c t => by
        rw [squarePath_apply, squarePath_apply]
        rcases (squareUncolored_spec c).2 with h | h <;> simp [squareSwap, h]
      path_mem := fun c t => by
        rw [squarePath_apply]; exact one_mem_squareEdges_union _
      path_injective := fun c c' t t' h => by
        rw [squarePath_apply, squarePath_apply, Prod.ext_iff] at h
        rcases (squareUncolored_spec c).2 with hc | hc <;>
          rcases (squareUncolored_spec c').2 with hc' | hc' <;>
          simp only [hc, hc', if_true, if_false, one_ne_zero] at h
        · exact Or.inl ⟨squareUncolored_ext (hc'.trans hc.symm), h.2.symm⟩
        · refine Or.inr ⟨squareUncolored_ext (by simp [squareSwap, hc, hc']), ?_⟩
          rw [h.2, unitInterval.symm_symm]
        · refine Or.inr ⟨squareUncolored_ext (by simp [squareSwap, hc, hc']), h.2.symm⟩
        · exact Or.inl ⟨squareUncolored_ext (hc'.trans hc.symm),
            by simpa using congrArg σ h.2.symm⟩
      arrows_path := fun c t => by
        have h1 := (squareUncolored_spec c).1
        obtain ⟨⟨a, b⟩, hc⟩ := c
        simp only at h1; subst h1
        simp [squarePath_apply, squareArrows] }
  head_arrows_swap := fun c => by
    obtain ⟨h1, h2⟩ := squareUncolored_spec c
    rcases h2 with h2 | h2 <;> simp [squareSwap, squareArrows, h1, h2]
  eventually_arrows := by
    rintro ⟨t, s⟩ hy
    have hU : ∀ z ∈ (squareEdges \ {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1}) \
        ⋃ c, range (squarePath c), z.1 ≠ 1 ∧ (z.2 = 0 ∨ z.2 = 1) := by
      rintro ⟨a, b⟩ ⟨⟨⟨h, hc⟩, hn⟩, h1⟩
      rw [iUnion_range_squarePath] at h1
      simp only [squareCorners, mem_ofPred_eq] at h hc hn h1
      exact ⟨h1, by tauto⟩
    have hne : ∀ u : I, s ≠ u → ∀ᶠ z : I × I in
        𝓝[(squareEdges \ {y : I × I | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1}) \
          ⋃ c, range (squarePath c)] (t, s), z.2 ≠ u := fun u hu =>
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hu)
    by_cases h0 : s = 0
    · filter_upwards [self_mem_nhdsWithin, hne 1 (h0 ▸ zero_ne_one)] with z hz hz1
      obtain ⟨h1, h2⟩ := hU z hz
      simp [squareArrows, h0, h1, h2.resolve_right hz1]
    by_cases h1 : s = 1
    · filter_upwards [self_mem_nhdsWithin, hne 0 h0] with z hz hz0
      obtain ⟨h2, h3⟩ := hU z hz
      simp [squareArrows, h1, h2, h3.resolve_left hz0]
    · filter_upwards [self_mem_nhdsWithin, hne 0 h0, hne 1 h1] with z hz hz0 hz1
      exact ((hU z hz).2.elim hz0 hz1).elim

/-- The uncoloured corners of `squareColoredStrata` are exactly `(1, 0)` and `(1, 1)`: they come
in one pair.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredStrata_uncolored_corners :
    squareColoredStrata.corners \ squareColoredStrata.coloredCorners =
      {((1 : I), (0 : I)), ((1 : I), (1 : I))} := by
  ext ⟨t, s⟩
  constructor
  · intro hc
    obtain ⟨h1, h2⟩ := BoundaryPicture.squareUncolored_spec ⟨(t, s), hc⟩
    change t = 1 at h1
    change s = 0 ∨ s = 1 at h2
    rcases h2 with h2 | h2
    · exact Or.inl (Prod.ext h1 h2)
    · exact Or.inr (Prod.ext h1 h2)
  · rintro (h | h) <;> rw [h]
    · exact ⟨⟨Or.inr rfl, Or.inl rfl⟩, fun h => one_ne_zero h.1⟩
    · exact ⟨⟨Or.inr rfl, Or.inr rfl⟩, fun h => one_ne_zero h.1⟩

/-- The constancy involution of `squareColoredStrata` exchanges the two uncoloured corners
`(1, 0)` and `(1, 1)`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredStrata_swap
    (c : ↥(squareColoredStrata.corners \ squareColoredStrata.coloredCorners)) :
    ((c : I × I) = ((1 : I), (0 : I)) →
        (squareColoredStrata.constancy.swap c : I × I) = ((1 : I), (1 : I))) ∧
      ((c : I × I) = ((1 : I), (1 : I)) →
        (squareColoredStrata.constancy.swap c : I × I) = ((1 : I), (0 : I))) := by
  change ((c : I × I) = ((1 : I), (0 : I)) → ((1 : I), σ (c : I × I).2) = ((1 : I), (1 : I))) ∧
    ((c : I × I) = ((1 : I), (1 : I)) → ((1 : I), σ (c : I × I).2) = ((1 : I), (0 : I)))
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [h]
  · exact Prod.ext rfl unitInterval.symm_zero
  · exact Prod.ext rfl unitInterval.symm_one

/-- The coloured edge of `squareColoredStrata` is neither empty nor all of the edges: `(0, 1/2)`
is coloured, and `(1, 1/2)` lies on an edge and is not coloured.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredStrata_coloredEdges_proper :
    (((0 : I), (⟨1 / 2, by constructor <;> norm_num⟩ : I)) : I × I) ∈
        squareColoredStrata.coloredEdges ∧
      (((1 : I), (⟨1 / 2, by constructor <;> norm_num⟩ : I)) : I × I) ∈
        squareColoredStrata.edges \ squareColoredStrata.coloredEdges := by
  have h0 : (⟨1 / 2, by constructor <;> norm_num⟩ : I) ≠ 0 := fun h => by
    norm_num [Subtype.ext_iff] at h
  have h1 : (⟨1 / 2, by constructor <;> norm_num⟩ : I) ≠ 1 := fun h => by
    norm_num [Subtype.ext_iff] at h
  exact ⟨⟨rfl, h0, h1⟩, ⟨Or.inr (Or.inl rfl), fun h => h.2.elim h0 h1⟩,
    fun h => one_ne_zero h.1⟩

/-- The arrows of time of `squareColoredStrata`: incoming at `(1/2, 0)` on the bottom edge,
outgoing at `(1/2, 1)` on the top edge.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredStrata_arrows :
    squareColoredStrata.arrows ((⟨1 / 2, by constructor <;> norm_num⟩ : I), (0 : I)) =
        [false] ∧
      squareColoredStrata.arrows ((⟨1 / 2, by constructor <;> norm_num⟩ : I), (1 : I)) =
        [true] := by
  exact BoundaryPicture.squareArrows_of_ne fun h => by norm_num [Subtype.ext_iff] at h

/-- The coloured corners of `squareColoredStrata` carry one arrow of time each: incoming at
`(0, 0)`, outgoing at `(0, 1)`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredStrata_coloredCorners_arrows :
    squareColoredStrata.arrows ((0 : I), (0 : I)) = [false] ∧
      squareColoredStrata.arrows ((0 : I), (1 : I)) = [true] := by
  simp [squareColoredStrata, BoundaryPicture.squareArrows]

/-- The uncoloured corners of `squareColoredStrata` carry two arrows of time each: the first one is
inward at `(1, 0)` and outward at `(1, 1)`, as it runs along the constancy edge between them, and
the second one is outward at both, as on that edge. -/
theorem squareColoredStrata_uncolored_corners_arrows :
    squareColoredStrata.arrows ((1 : I), (0 : I)) = [false, true] ∧
      squareColoredStrata.arrows ((1 : I), (1 : I)) = [true, true] ∧
      squareColoredStrata.arrows ((1 : I), (⟨1 / 2, by constructor <;> norm_num⟩ : I)) = [true] := by
  refine ⟨?_, ?_, BoundaryPicture.squareArrows_one (fun h => ?_) fun h => ?_⟩
  · simp [squareColoredStrata, BoundaryPicture.squareArrows]
  · simp [squareColoredStrata, BoundaryPicture.squareArrows]
  · norm_num [Subtype.ext_iff] at h
  · norm_num [Subtype.ext_iff] at h

/-- **What fails.**  The square with its left side coloured and no coloured corner: a corner that
bounds a coloured edge is coloured. -/
theorem not_exists_coloredStrata_uncolored_square : ¬∃ S : ColoredStrata (I × I),
    S.corners = BoundaryPicture.squareCorners ∧
      S.coloredEdges = {y | y.1 = 0 ∧ y.2 ≠ 0 ∧ y.2 ≠ 1} ∧ S.coloredCorners = ∅ := by
  rintro ⟨S, hc, he, h0⟩
  have h := S.coloredCorners_eq
  rw [hc, he, h0, BoundaryPicture.closure_squareColoredEdges] at h
  exact (h.symm.subset ⟨⟨Or.inl rfl, Or.inl rfl⟩, rfl, trivial⟩ : ((0 : I), (0 : I)) ∈ (∅ : Set _))

/-- Either arrow of time may lie on an uncoloured edge: strata on `ℝ` with the edge `(0, ∞)`, which
is incoming for `b = false` and outgoing for `b = true`. -/
theorem exists_coloredStrata_edge (b : Bool) :
    ∃ S : ColoredStrata ℝ, S.edges = Ioi 0 ∧ S.coloredEdges = ∅ ∧ S.corners = ∅ ∧
      S.arrows 1 = [b] :=
  ⟨{ edges := Ioi 0, corners := ∅, coloredEdges := ∅, coloredCorners := ∅
     coloredEdges_subset := empty_subset _
     isClopen_coloredEdges := isClopen_empty
     coloredCorners_eq := (empty_inter _).symm
     exists_homeomorph_Ico := fun _ hy => hy.elim
     arrows := fun y => if 0 < y then [b] else []
     arrows_interior := fun _ hy => if_neg fun h => hy (Or.inl h)
     arrows_colored := fun _ hy => hy.elim
     length_arrows_edges := fun y hy => by rw [if_pos (show (0 : ℝ) < y from hy.1)]; rfl
     arrows_coloredCorners := fun _ hy => hy.elim
     length_arrows_corners := fun _ hy => hy.1.elim
     constancy :=
      { swap := fun c => c.2.1.elim, swap_swap := fun c => c.2.1.elim
        swap_ne := fun c => c.2.1.elim, path := fun c => c.2.1.elim
        path_zero := fun c => c.2.1.elim, path_swap := fun c => c.2.1.elim
        path_mem := fun c => c.2.1.elim, path_injective := fun c => c.2.1.elim
        arrows_path := fun c => c.2.1.elim }
     head_arrows_swap := fun c => c.2.1.elim
     eventually_arrows := fun y hy => eventually_nhdsWithin_of_forall fun z hz => by
      rw [if_pos (show (0 : ℝ) < z from hz.1.1),
        if_pos (show (0 : ℝ) < y from (hy.resolve_right id).1)]; rfl },
    rfl, rfl, rfl, if_pos one_pos⟩

/-- The arrow of time is constant along an uncoloured edge, here `(0, ∞)`: the edge is incoming or
outgoing as a whole. -/
theorem coloredStrata_arrows_eq (S : ColoredStrata ℝ) (he : S.edges = Ioi 0)
    (hc : S.coloredEdges = ∅) (hv : S.corners = ∅) {y : ℝ} (hy : 0 < y) :
    S.arrows y = S.arrows 1 := by
  have hU : (S.edges \ S.coloredEdges) \ ⋃ c, range (S.constancy.path c) = Ioi 0 := by
    have : IsEmpty ↥(S.corners \ S.coloredCorners) := by
      rw [hv, empty_sdiff]; exact Set.isEmpty_coe_sort.2 rfl
    rw [iUnion_of_empty, sdiff_empty, hc, sdiff_empty, he]
  have hl : IsLocallyConstant fun z : Ioi (0 : ℝ) => S.arrows z := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
    have hz : (z : ℝ) ∈ S.edges \ S.coloredEdges := by
      rw [he, hc, sdiff_empty]; exact z.2
    have h := S.eventually_arrows z (Or.inl hz)
    rw [hU, List.take_of_length_le (S.length_arrows_edges z hz).le] at h
    exact (eventually_nhds_subtype_iff _ _ _).2 h
  have : PreconnectedSpace (Ioi (0 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact hl.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨1, mem_Ioi.2 one_pos⟩

/-- The new picture's frame vector `f₁` (the row `inr 0`) is `∂_s`, the direction `1` of `I`,
whatever `F` is.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
theorem newPictureFrame_inr_zero (F : orthogonalGroup (Fin 2) ℝ) (c : Fin 1 ⊕ Fin 2) :
    (newPictureFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inr 0) c =
      if c = .inr 0 then 1 else 0 := by
  rcases c with c | c <;> fin_cases c <;>
    simp [newPictureFrame, inflateFrame, submatrix_apply, Equiv.swap_apply_def]

/-- The frame vectors `f₀` and `f₂` of the new picture are tangent to `X`: they have no component
in the direction `1` of `I`.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
theorem newPictureFrame_apply_inr_zero (F : orthogonalGroup (Fin 2) ℝ) :
    (newPictureFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inl 0) (.inr 0) = 0 ∧
      (newPictureFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inr 1) (.inr 0) = 0 := by
  simp [newPictureFrame, inflateFrame, submatrix_apply, Equiv.swap_apply_def]

/-- The directions `0` and `2` of the new picture carry the framing `F` of `X`: there `f₀` has the
coordinates of the first vector of `F`, and `f₂` those of the second.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
theorem newPictureFrame_directions (F : orthogonalGroup (Fin 2) ℝ) :
    let N := (newPictureFrame F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
    let G := (F : Matrix (Fin 2) (Fin 2) ℝ)
    N (.inl 0) (.inl 0) = G 0 0 ∧ N (.inl 0) (.inr 1) = G 0 1 ∧ N (.inr 1) (.inl 0) = G 1 0 ∧
      N (.inr 1) (.inr 1) = G 1 1 := by
  simp [newPictureFrame, inflateFrame, submatrix_apply, Equiv.swap_apply_def]

/-- The new picture `I × (+)` carries the standard 3-framing.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
theorem posPoint_newPicture (s : I) : posPoint.newPicture () s = 1 :=
  Subtype.ext (by
    simp [OrthoFramedPoints.newPicture, posPoint, newPictureFrame, inflateFrame, fromBlocks_one])

/-- The new picture `I × A` is constant along `I`: its framing at `(s, t)` does not depend on `s`.
Catalogue: qt-con-the-new-picture-i-for-depicting-a-natural-transformation. -/
theorem OrthoFramedArcs.newPicture_const (A : OrthoFramedArcs (Fin 2)) (i : A.ι) (s s' t : I) :
    A.newPicture i (s, t) = A.newPicture i (s', t) :=
  rfl

/-- Step (1) sends the frame `(f₀, f₁, f₂)` to `(f₀, -f₂, f₁)`, row by row.
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
theorem rotateFrame_one (F : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) (c : Fin 1 ⊕ Fin 2) :
    let G := (F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
    let R := (rotateFrame F 1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
    R (.inl 0) c = G (.inl 0) c ∧ R (.inr 0) c = -G (.inr 1) c ∧ R (.inr 1) c = G (.inr 0) c := by
  simp [rotateFrame, quarterTurn, inflateFrame, Matrix.mul_apply, Fintype.sum_sum_type,
    Fin.sum_univ_two]

/-- Step (3) undoes step (1): `rotateFrame (rotateFrame F 1) (-1) = F`.
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
theorem rotateFrame_neg_one_rotateFrame_one (F : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) :
    rotateFrame (rotateFrame F 1) (-1) = F := by
  have h : inflateFrame quarterTurn⁻¹ * inflateFrame quarterTurn = 1 := Subtype.ext (by
    simp [inflateFrame, fromBlocks_multiply, fromBlocks_one])
  simp [rotateFrame, ← mul_assoc, h]

/-- Step (3) sends the frame `(f₀, f₁, f₂)` to `(f₀, f₂, -f₁)`, row by row.
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
theorem rotateFrame_neg_one (F : orthogonalGroup (Fin 1 ⊕ Fin 2) ℝ) (c : Fin 1 ⊕ Fin 2) :
    let G := (F : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
    let R := (rotateFrame F (-1) : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ)
    R (.inl 0) c = G (.inl 0) c ∧ R (.inr 0) c = G (.inr 1) c ∧ R (.inr 1) c = -G (.inr 0) c := by
  have h := rotateFrame_one (rotateFrame F (-1)) c
  have h1 : rotateFrame (rotateFrame F (-1)) 1 = F := by
    have h : inflateFrame quarterTurn * inflateFrame quarterTurn⁻¹ = 1 := Subtype.ext (by
      simp [inflateFrame, fromBlocks_multiply, fromBlocks_one])
    simp [rotateFrame, ← mul_assoc, h]
  rw [h1] at h
  exact ⟨h.1.symm, h.2.2.symm, (neg_eq_iff_eq_neg.2 h.2.1).symm⟩

/-- After step (1) the frame vector `f₂` of the new picture is `∂_s`: it is the inward normal at the
end `s = 0` of `I`, as a boundary theory `1 → τ≤2F` asks of a coloured boundary.
Catalogue: qt-con-algorithm-converting-the-new-picture-i-x-into-a-morphism-of. -/
theorem rotateFrame_newPictureFrame_one (F : orthogonalGroup (Fin 2) ℝ) (c : Fin 1 ⊕ Fin 2) :
    (rotateFrame (newPictureFrame F) 1 : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 2) ℝ) (.inr 1) c =
      if c = .inr 0 then 1 else 0 :=
  ((rotateFrame_one (newPictureFrame F) c).2.2).trans (newPictureFrame_inr_zero F c)

/-- The Figure-17 arc is coloured by `β` (inward, `t = 0`) and by `β^R` (outward, `t = 1`).
Catalogue: qt-con-dimensional-reduction. -/
theorem reductionArc_isColoredFramed : reductionArc.IsColoredFramed fun _ b => b := by
  rintro i (_ | _) _ <;> simp [reductionArc, rotationPath, rotationMatrix]

/-- The 2-framing of the Figure-17 arc is induced by its 1-framing: `f₂ = d/dt` all along.
Catalogue: qt-con-dimensional-reduction. -/
theorem reductionArc_frame (s : I) : reductionArc.frame () s = 1 :=
  Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [reductionArc, rotationPath, rotationMatrix])

/-- The Figure-17 arc is not coloured by `β` at both ends.
Catalogue: qt-con-dimensional-reduction. -/
theorem not_reductionArc_isColoredFramed_inward :
    ¬ reductionArc.IsColoredFramed fun _ _ => false := by
  intro h
  have := (h () true rfl).2
  norm_num [reductionArc_frame 1] at this

/-- The 3-framing of `P × L` is `F_p` on `P`'s directions and `d/dt` on `L`'s.
Catalogue: qt-con-dimensional-reduction. -/
theorem reductionProduct_frame (P : OrthoFramedPoints (Fin 2)) (p : P.carrier) (s : I)
    (i j : Fin 2) :
    (P.reductionProduct.frame p s : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (.inl i) (.inl j) =
        (P.frame p : Matrix (Fin 2) (Fin 2) ℝ) i j ∧
      (P.reductionProduct.frame p s : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) (.inr 0) (.inr 0)
        = 1 := by
  simp [OrthoFramedPoints.reductionProduct]

end Bordism

namespace CategoryTheory.Bicategory

/-- A bicategorical adjunction `f ⊣ fR` gives `postcomp z f ⊣ postcomp z fR`. -/
def postcompAdj {B : Type u} [Bicategory.{w, v} B] {x y : B} {f : x ⟶ y} {fR : y ⟶ x}
    (adj : Bicategory.Adjunction f fR) (z : B) : postcomp z f ⊣ postcomp z fR where
  unit :=
    { app g := (ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv
      naturality g g' φ := by
        show φ ≫ (ρ_ g').inv ≫ g' ◁ adj.unit ≫ (α_ _ _ _).inv =
          ((ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv) ≫ φ ▷ f ▷ fR
        simp only [Category.assoc, ← associator_inv_naturality_left, whisker_exchange_assoc,
          rightUnitor_inv_naturality_assoc] }
  counit :=
    { app h := (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom
      naturality h h' φ := by
        show (φ ▷ fR) ▷ f ≫ (α_ _ _ _).hom ≫ h' ◁ adj.counit ≫ (ρ_ h').hom =
          ((α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom) ≫ φ
        simp only [Category.assoc, associator_naturality_left_assoc,
          ← whisker_exchange_assoc, rightUnitor_naturality] }
  left_triangle_components g := by
    show ((ρ_ g).inv ≫ g ◁ adj.unit ≫ (α_ _ _ _).inv) ▷ f ≫ (α_ _ _ _).hom ≫
      (g ≫ f) ◁ adj.counit ≫ (ρ_ (g ≫ f)).hom = 𝟙 _
    calc _ = (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 _) f).hom ≫ g ◁ leftZigzag adj.unit adj.counit ≫
          (α_ g f (𝟙 _)).inv ≫ (ρ_ (g ≫ f)).hom := by
            simp only [leftZigzag]; bicategory
      _ = (ρ_ g).inv ▷ f ≫ (α_ g (𝟙 _) f).hom ≫ g ◁ ((λ_ _).hom ≫ (ρ_ _).inv) ≫
          (α_ g f (𝟙 _)).inv ≫ (ρ_ (g ≫ f)).hom := by rw [adj.left_triangle]
      _ = _ := by bicategory
  right_triangle_components h := by
    show ((ρ_ (h ≫ fR)).inv ≫ (h ≫ fR) ◁ adj.unit ≫ (α_ _ _ _).inv) ≫
      ((α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom) ▷ fR = 𝟙 _
    calc _ = (ρ_ (h ≫ fR)).inv ≫ (α_ h fR (𝟙 _)).hom ≫ h ◁ rightZigzag adj.unit adj.counit ≫
          (α_ h (𝟙 _) fR).inv ≫ (ρ_ h).hom ▷ fR := by
            simp only [rightZigzag]; bicategory
      _ = (ρ_ (h ≫ fR)).inv ≫ (α_ h fR (𝟙 _)).hom ≫ h ◁ ((ρ_ _).hom ≫ (λ_ _).inv) ≫
          (α_ h (𝟙 _) fR).inv ≫ (ρ_ h).hom ▷ fR := by rw [adj.right_triangle]
      _ = _ := by bicategory

/-- For `β(+) ⊣ β^R(+)`, `Φ ≅ β(+) ≫ β^R(+)`: `Φ = F̃(b_+ ≫ b_+^R)` (the composite `β^R ∘ β`).
Catalogue: qt-def-the-tensor-category. -/
theorem nonempty_boundaryTensorCategory_iso {M : Type u} [Bicategory.{w, v} M] {x y : M}
    {β : x ⟶ y} {βR : y ⟶ x} (adj : Bicategory.Adjunction β βR) [(postcomp x β).IsLeftAdjoint] :
    Nonempty ((boundaryTensorCategory β).X ≅ β ≫ βR) :=
  ⟨((CategoryTheory.Adjunction.ofIsLeftAdjoint _).rightAdjointUniq (postcompAdj adj x)).app β⟩

/-- The trivial boundary `𝟙 : 1 → 1` has `Φ ≅ 𝟙`, the unit algebra.
Catalogue: qt-def-the-tensor-category. -/
theorem nonempty_boundaryTensorCategory_id_iso {M : Type u} [Bicategory.{w, v} M] (x : M)
    [(postcomp x (𝟙 x)).IsLeftAdjoint] : Nonempty ((boundaryTensorCategory (𝟙 x)).X ≅ 𝟙 x) :=
  ⟨(CategoryTheory.Adjunction.rightAdjointUniq (CategoryTheory.Adjunction.ofIsLeftAdjoint _)
    (CategoryTheory.Adjunction.id.ofNatIsoLeft
      (NatIso.ofComponents (fun g : x ⟶ x => (ρ_ g).symm) (fun η => rightUnitor_inv_naturality η) :
        𝟭 (x ⟶ x) ≅ postcomp x (𝟙 x)))).app (𝟙 x)⟩

end CategoryTheory.Bicategory

namespace Bordism

/-- A 2-morphism of `Bord^fr_{2,B}` for a boundary theory `1 → τ≤2F`, meant in prose as the
identity of `b_+ : ∅⁰ → +` (`ColoredSurface` records no source or target, so this is not stated
in Lean; not compared here with `boundaryArcPos`; `I × b_+` is our name, not the new picture of
§2.1.7): the square `Y = I × I` (coordinates `(t, s)`, `t` along `b_+`), charted on the
quadrant `ℝ²₊` by `(t, s) ↦ (t or 1 - t, s or 1 - s)`, with the strata `squareColoredStrata`
(the edge `{0} × (0, 1)` coloured by `β`, bottom edge incoming, top edge outgoing, constancy edge
`{1} × I`), framed by `(f₁, f₂) = (∂s, ∂t)`.
The square is not Figure 7 and is not drawn in §2.1.6. It meets the conditions of
Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.6, unnumbered, printed page 13,
pdf page 13, on the framing at a coloured boundary point (stated there for 1-morphisms): the
frame is adapted to the coloured edge, with one vector tangent to it and one inward normal.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
def squareColoredSurface : ColoredSurface false where
  carrier := I × I
  charted := ColoredSquareModel.squareCharted
  isManifold := ColoredSquareModel.squareIsManifold
  strata := squareColoredStrata
  corners_eq := ColoredSquareModel.squareCorners_eq
  edges_eq := ColoredSquareModel.squareEdges_eq
  frame := ColoredSquareModel.squareFrame
  continuous_frame := ColoredSquareModel.continuous_squareFrame
  linearIndependent_frame := ColoredSquareModel.linearIndependent_squareFrame
  frame_colored := ColoredSquareModel.squareFrame_colored

/-- The corner `(0, 0)` bounds the coloured edge and is coloured; the corner `(1, 0)` is not
coloured, so the constancy data of `squareColoredSurface` is not vacuous.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredSurface_corners :
    (((0 : I), (0 : I)) : I × I) ∈ squareColoredSurface.strata.coloredCorners ∧
      (((1 : I), (0 : I)) : I × I) ∈
        squareColoredSurface.strata.corners \ squareColoredSurface.strata.coloredCorners :=
  ⟨⟨rfl, Or.inl rfl⟩, ⟨⟨Or.inr rfl, Or.inl rfl⟩, fun h => one_ne_zero h.1⟩⟩

/-- The point `(0, 1/2)` lies on the coloured edge of `squareColoredSurface`.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredSurface_mem_coloredEdges :
    (((0 : I), (⟨1 / 2, by constructor <;> norm_num⟩ : I)) : I × I) ∈
      squareColoredSurface.strata.coloredEdges :=
  ⟨rfl, fun h => by norm_num [Subtype.ext_iff] at h,
    fun h => by norm_num [Subtype.ext_iff] at h⟩

/-- The coloured-frame clause at the term, with exact values (the source states no theorem about
2-morphisms on p. 13): at every coloured point, in the chart at that
point, the coloured edge is where the first coordinate vanishes, `f₁` is tangent to it (and not
zero) and `f₂ = (1, 0)` is the unit inward normal.
See more: Freed–Teleman, Gapped boundary theories in three dimensions, §2.1.6, printed page 13,
pdf page 13, the framing condition at coloured boundary points (printed for coloured boundary
points of 1-morphisms).
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredSurface_frame_tangent_inward :
    ∀ y ∈ squareColoredSurface.strata.coloredEdges,
      (extChartAt (modelWithCornersEuclideanQuadrant 2) y y) 0 = 0 ∧
        (extChartAt (modelWithCornersEuclideanQuadrant 2) y y) 1 ≠ 0 ∧
          squareColoredSurface.frame 0 y 0 = 0 ∧ squareColoredSurface.frame 0 y 1 ≠ 0 ∧
            squareColoredSurface.frame 1 y 0 = 1 ∧ squareColoredSurface.frame 1 y 1 = 0 :=
  ColoredSquareModel.squareFrame_colored_exact

/-- A failing competitor: the same surface, strata and frame do not satisfy the coloured-edge
clause for a boundary theory `τ≤2F → 1` (`outward = true`), since `f₂` points inward.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredSurface_not_frame_colored_outward :
    ¬ ∀ y ∈ squareColoredSurface.strata.coloredEdges, ∃ k,
      (extChartAt (modelWithCornersEuclideanQuadrant 2) y y) k = 0 ∧
        squareColoredSurface.frame 0 y k = 0 ∧
          if (true : Bool) then squareColoredSurface.frame 1 y k < 0
          else 0 < squareColoredSurface.frame 1 y k := by
  intro h
  obtain ⟨k, hk, -, hlt⟩ := h _ squareColoredSurface_mem_coloredEdges
  rw [if_pos rfl] at hlt
  exact ColoredSquareModel.squareFrame_not_outward _ squareColoredSurface_mem_coloredEdges k hk
    hlt

/-- Against the empty term only (the separation that bites on the frame is
`squareColoredSurface_not_frame_colored_outward`): `squareColoredSurface` has a coloured point,
while the surface of `emptyColoredSurfaceInward` is empty (`IsEmpty Empty` unfolded), and the
square has an uncoloured corner.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem squareColoredSurface_ne_emptyColoredSurfaceInward :
    squareColoredSurface.strata.coloredEdges.Nonempty ∧
      IsEmpty emptyColoredSurfaceInward.carrier ∧
        (squareColoredSurface.strata.corners \
          squareColoredSurface.strata.coloredCorners).Nonempty :=
  ⟨⟨_, squareColoredSurface_mem_coloredEdges⟩, inferInstanceAs (IsEmpty Empty),
    ⟨_, squareColoredSurface_corners.2⟩⟩

/-- A 2-morphism for a boundary theory `1 → τ≤2F` has a coloured edge on which `f₂` is inward
in every coordinate that vanishes there.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem exists_coloredSurface_inward :
    ∃ S : ColoredSurface false, S.strata.coloredEdges.Nonempty ∧
      ∀ y ∈ S.strata.coloredEdges, ∀ k,
        (extChartAt (modelWithCornersEuclideanQuadrant 2) y y : EuclideanSpace ℝ (Fin 2)) k = 0 →
          0 < S.frame 1 y k := by
  refine ⟨squareColoredSurface, ⟨_, squareColoredSurface_mem_coloredEdges⟩, fun y hy k hk => ?_⟩
  obtain ⟨-, h1, -, -, h2, -⟩ := squareColoredSurface_frame_tangent_inward y hy
  fin_cases k
  · exact lt_of_lt_of_eq one_pos h2.symm
  · exact absurd hk h1

open ColoredSquareModel in
attribute [local instance] ColoredSquareModel.squareCharted ColoredSquareModel.squareIsManifold in
/-- The framing `(∂s, -∂t)` of the square is continuous. -/
theorem continuous_squareFrame_neg :
    Continuous fun y => (⟨y, -squareFrame 1 y⟩ : TangentBundle Q2 (I × I)) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hs := (chartAt (EuclideanQuadrant 2) x₀).open_source
  refine ((continuousOn_frame x₀ (-squareFrame 1 x₀)).congr fun x hx => ?_).continuousAt
    (hs.mem_nhds (mem_chart_source _ x₀))
  have h : (trivializationAt E2 (TangentSpace Q2) x₀).symm x (-squareFrame 1 x₀) =
      -squareFrame 1 x := by
    rw [← squareFrame_eq x₀ 1 hx, frame_apply hx, frame_apply hx, map_neg]
  rw [h]

open ColoredSquareModel in
/-- A 2-morphism for a boundary theory `τ≤2F → 1`: the square with the framing `(∂s, -∂t)`. -/
def squareColoredSurfaceOutward : ColoredSurface true where
  carrier := I × I
  charted := squareCharted
  isManifold := squareIsManifold
  strata := squareColoredStrata
  corners_eq := squareCorners_eq
  edges_eq := squareEdges_eq
  frame j y := if j = 0 then squareFrame 0 y else -squareFrame 1 y
  continuous_frame j := by
    fin_cases j
    · exact continuous_squareFrame 0
    · exact continuous_squareFrame_neg
  linearIndependent_frame y := by
    have h := (linearIndependent_squareFrame y).units_smul ![(1 : ℝˣ), -1]
    convert h using 1
    funext j
    fin_cases j <;> simp
  frame_colored y hy := by
    obtain ⟨h0, -, h1, -, h2, -⟩ := squareFrame_colored_exact y hy
    exact ⟨0, h0, h1, by simp [h2]⟩

open ColoredSquareModel in
/-- A 2-morphism for a boundary theory `τ≤2F → 1` has a coloured edge on which `f₂` is outward
in every coordinate that vanishes there.
Catalogue: qt-con-the-bordism-2-category-bordfr-2-b-colored-by-a-boundary-theo. -/
theorem exists_coloredSurface_outward :
    ∃ S : ColoredSurface true, S.strata.coloredEdges.Nonempty ∧
      ∀ y ∈ S.strata.coloredEdges, ∀ k,
        (extChartAt (modelWithCornersEuclideanQuadrant 2) y y : EuclideanSpace ℝ (Fin 2)) k = 0 →
          S.frame 1 y k < 0 := by
  refine ⟨squareColoredSurfaceOutward, ⟨_, squareColoredSurface_mem_coloredEdges⟩,
    fun y hy k hk => ?_⟩
  obtain ⟨-, h1, -, -, h2, -⟩ := squareFrame_colored_exact y hy
  fin_cases k
  · change -(squareFrame 1 y 0) < 0
    rw [h2]; norm_num
  · exact absurd hk h1

end Bordism
