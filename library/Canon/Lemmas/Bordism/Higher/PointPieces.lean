import Canon.Bordism.Higher.ChiralValue
import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.FactorizationHomology.FramingGraph

/-!
# The pieces of the point are cubes

The point is the open cube `(0, 1)^n` with its standard framing, so the part of the point over
a box is the box.  The increasing affine map from the standard cube onto a box inside `[0, 1]^n`
is then a framed embedding of the cube onto this part, and it has an inverse.  This identifies,
naturally in the grid, the pieces of the point for a grid in the standard cube, moved to
`[0, 1]^n`, with the cubes of the grid.

## Main definitions and results

* `HigherBord.PBordFrGamma.mem_pieceGraph_point`: the part of the point over a set.
* `HigherBord.PBordFrGamma.cubeToBox`, `HigherBord.PBordFrGamma.boxToCube`: the two framed
  embeddings between the cube and the part of the point over a box.
* `HigherBord.PBordFrGamma.halfGrid`: the functor that moves a grid in the standard cube to
  `[0, 1]^n`.
* `HigherBord.PBordFrGamma.toCubesIsoPieces`: the natural isomorphism from the cubes of a grid
  to the pieces of the point for the moved grid.
-/

universe w

open CategoryTheory Opposite InfinityCat FactorizationHomology Topology
open scoped Simplicial ContDiff unitInterval

noncomputable section

namespace HigherBord

namespace PBordFrGamma

variable {n : ℕ}

/-- The part of the point over a set `B` is the part of `ℝ^n`, placed at the origin of `ℝ^∞`
with its standard framing, over the intersection of `B` with the open unit cube. -/
theorem mem_pieceGraph_point (B : Set (Fin n → ℝ)) (g : Inf n × Inf n × (Fin n → ℝ)) :
    g ∈ pieceGraph (K := fun _ => ⦋0⦌) (point n) B ↔
      g ∈ FrGraph.lin 1 ∧ g.1.2 ∈ B ∧ ∀ i, 0 < g.1.2 i ∧ g.1.2 i < 1 := by
  obtain ⟨y, u, v⟩ := g
  rw [FrGraph.mem_lin_iff]
  constructor
  · rintro ⟨z, hz, hB, hg⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_point_graph n z).1 hz
    cases hg
    refine ⟨⟨h1, h3, ?_⟩, hB, h2⟩
    rw [h4]
    rfl
  · rintro ⟨⟨h1, h3, h4⟩, hB, h2⟩
    refine ⟨(((y.1, y.2, ExtSimplex.vertex 0), u), ⟨PUnit.unit, WithLp.toLp 2 u.2⟩),
      (mem_point_graph n _).2 ⟨h1, h2, h3, rfl⟩, hB, ?_⟩
    rw [h4]
    rfl

section Box

variable {lo hi : Fin n → ℝ}

/-- A box inside `[0, 1]^n` lies in the standard cube. -/
theorem neg_one_le_lo (h : ∀ d, 0 ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1) (d : Fin n) :
    (-1 : ℝ) ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1 :=
  ⟨by linarith [(h d).1], (h d).2⟩

/-- The rectilinear map of the standard cube onto the box `∏ (lo d, hi d)`. -/
abbrev boxRect (lo hi : Fin n → ℝ) : RectMap n := RectMap.rel lo hi (fun _ => -1) fun _ => 1

theorem affine_boxRect (h : ∀ d, 0 ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1) (y : Fin n → ℝ) :
    (boxRect lo hi).affine y = RectMap.boxChart lo hi y := by
  have := RectMap.boxChart_rel (neg_one_le_lo h) y
  rw [← this]
  funext d
  simp [RectMap.boxChart]

/-- The image of the standard cube under the rectilinear map onto a box is the box. -/
theorem affine_boxRect_mem_iff (h : ∀ d, 0 ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1) (y : Fin n → ℝ) :
    (∀ d, lo d < (boxRect lo hi).affine y d ∧ (boxRect lo hi).affine y d < hi d) ↔
      y ∈ Cube n := by
  rw [affine_boxRect h]
  refine ⟨fun hy d => abs_lt.2 ?_, fun hy d => RectMap.boxChart_mem (fun d => (h d).2.1) hy d⟩
  have := (h d).2.1
  obtain ⟨h1, h2⟩ := hy d
  simp only [RectMap.boxChart] at h1 h2
  constructor <;> nlinarith

variable (h : ∀ d, 0 ≤ lo d ∧ lo d < hi d ∧ hi d ≤ 1)

/-- The standard cube and the points of the part of the point over a box. -/
def boxHomeomorph :
    Fin 1 × Cube n ≃ₜ
      (pieceGraph (K := fun _ => ⦋0⦌) (point n) {y | ∀ d, lo d < y d ∧ y d < hi d}).support where
  toFun p := ⟨(0, (boxRect lo hi).affine p.2.1), 0, 0,
    (mem_pieceGraph_point _ _).2 ⟨⟨rfl, rfl, (map_zero _).symm⟩,
      (affine_boxRect_mem_iff h _).2 p.2.2, fun d => by
        obtain ⟨h1, h2⟩ := (affine_boxRect_mem_iff h _).2 p.2.2 d
        exact ⟨lt_of_le_of_lt (h d).1 h1, lt_of_lt_of_le h2 (h d).2.2⟩⟩⟩
  invFun y := (0, ⟨(boxRect lo hi).affineHomeomorph.symm y.1.2,
    (affine_boxRect_mem_iff h _).1 (by
      change ∀ d, lo d < (boxRect lo hi).affineHomeomorph _ d ∧
        (boxRect lo hi).affineHomeomorph _ d < hi d
      rw [Homeomorph.apply_symm_apply]
      exact snd_mem_of_mem_support _ y.2)⟩)
  left_inv p := Prod.ext (Subsingleton.elim _ _)
    (Subtype.ext ((boxRect lo hi).affineHomeomorph.symm_apply_apply _))
  right_inv y := Subtype.ext (Prod.ext (by
      obtain ⟨_, _, hy⟩ := y.2
      exact ((mem_pieceGraph_point _ _).1 hy).1.1.symm)
    ((boxRect lo hi).affineHomeomorph.apply_symm_apply _))
  continuous_toFun := Continuous.subtype_mk (continuous_const.prodMk
    ((boxRect lo hi).affineHomeomorph.continuous.comp
      (continuous_subtype_val.comp continuous_snd))) _
  continuous_invFun := continuous_const.prodMk (Continuous.subtype_mk
    ((boxRect lo hi).affineHomeomorph.symm.continuous.comp
      (continuous_snd.comp continuous_subtype_val)) _)

variable (hB : IsOpen ({y | ∀ d, lo d < y d ∧ y d < hi d} : Set (Fin n → ℝ)))

/-- The path of diagonal matrices from the identity to the differential of the map onto a box,
or, with the time reversed in sign, of its inverse. -/
def boxPath {X : Type*} [TopologicalSpace X] (lo hi : Fin n → ℝ) (a : ℝ → ℝ) (ha : Continuous a) :
    C(X × I, GLn n) :=
  ⟨fun p => (boxRect lo hi).twist (a p.2), RectMap.continuous_twist.comp
    (continuous_const.prodMk (ha.comp (continuous_subtype_val.comp continuous_snd)))⟩

theorem isEmb1_boxHomeomorph :
    IsEmb1 (Sum.inl 1) (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) hB))
      ⟨boxHomeomorph h, (boxHomeomorph h).continuous⟩
      (boxPath lo hi id continuous_id) := by
  refine isEmb1_inl_iff.2 ⟨(boxHomeomorph h).isOpenEmbedding, fun _ => RectMap.twist_zero _,
    fun c => ⟨0, linChart (boxRect lo hi), (contDiff_linChart _).contDiffOn,
      fun y => ⟨(toInf_zero (linChart (boxRect lo hi) y.1)).symm, fun v => ?_⟩⟩⟩
  rw [toInf_zero, (hasFDerivAt_linChart _ y.1).fderiv]
  refine (mem_pieceGraph_point _ _).2 ⟨⟨rfl, rfl, ?_⟩,
    (affine_boxRect_mem_iff h _).2 y.2, fun d => ?_⟩
  · exact funext fun d => RectMap.twist_apply_one _ v d
  · obtain ⟨h1, h2⟩ := (affine_boxRect_mem_iff h _).2 y.2 d
    exact ⟨lt_of_le_of_lt (h d).1 h1, lt_of_lt_of_le h2 (h d).2.2⟩

theorem isEmb1_boxHomeomorph_symm :
    IsEmb1 (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) hB)) (Sum.inl 1)
      ⟨(boxHomeomorph h).symm, (boxHomeomorph h).symm.continuous⟩
      (boxPath lo hi (fun t => -t) continuous_neg) := by
  refine ⟨(boxHomeomorph h).symm.isOpenEmbedding,
    fun _ => by
      change (boxRect lo hi).twist (-(0 : ℝ)) = 1
      rw [neg_zero, RectMap.twist_zero],
    fun r U f g hU hf hg => ?_⟩
  let ρ := boxRect lo hi
  let s : (Fin n → ℝ) → Fin n → ℝ := ρ.affineHomeomorph.symm
  have hs : ∀ x, HasFDerivAt s (RectMap.diagCLM fun i => (ρ.scale i)⁻¹) x := fun x => by
    have e : s = fun y => RectMap.diagCLM (fun i => (ρ.scale i)⁻¹) y +
        fun i => -(ρ.shift i / ρ.scale i) := by
      funext y i
      change (y i - ρ.shift i) / ρ.scale i = (ρ.scale i)⁻¹ * y i + -(ρ.shift i / ρ.scale i)
      ring
    rw [e]
    exact (RectMap.diagCLM _).hasFDerivAt.add_const _
  have hs' : ContDiff ℝ ∞ s := contDiff_pi.2 fun i =>
    ((contDiff_apply ℝ ℝ i).sub contDiff_const).div_const _
  have hd : ∀ y ∈ U, HasFDerivAt (fun y => ((fun _ : Fin 1 => (0 : ℝ)), s (f y).2))
      ((0 : (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)).prod
        ((RectMap.diagCLM fun i => (ρ.scale i)⁻¹).comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (fderiv ℝ f y)))) y := fun y hy =>
    (hasFDerivAt_const _ y).prodMk ((hs _).comp y
      ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt.snd)
  refine ⟨1, fun y => (fun _ => 0, s (f y).2),
    contDiffOn_const.prodMk (hs'.comp_contDiffOn hf.snd), fun y => ?_⟩
  have hx : ((g y : Inf n)).2 = (f y).2 := (congrArg Prod.snd (hg y) :)
  refine ⟨?_, fun v w hw => ?_⟩
  · change toInf 1 n ((fun _ => (((0 : Fin 1) : ℕ) : ℝ)), s (g y : Inf n).2) = _
    rw [hx]
    simp
  · have hw2 : w = (fderiv ℝ f y v).2 := ((mem_pieceGraph_point _ _).1 hw).1.2.2
    refine ⟨(boxHomeomorph h).symm (g y),
      RectMap.diagCLM (fun i => (ρ.scale i)⁻¹) (fderiv ℝ f y v).2, ?_⟩
    rw [(hd y y.2).fderiv, hw2]
    refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
    change ρ.scale i ^ (-((1 : I) : ℝ)) * (fderiv ℝ f y v).2 i = (ρ.scale i)⁻¹ * _
    rw [show ((1 : I) : ℝ) = 1 from rfl, Real.rpow_neg_one]
    rfl

/-- The cube embedded onto the part of the point over a box by the increasing affine map. -/
def cubeToBox :
    Emb1 (Sum.inl 1 : Piece n)
      (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) hB)) :=
  ⟨(⟨boxHomeomorph h, (boxHomeomorph h).continuous⟩, boxPath lo hi id continuous_id),
    isEmb1_boxHomeomorph h hB⟩

/-- The part of the point over a box embedded onto the cube. -/
def boxToCube :
    Emb1 (Sum.inr (pieceManifold (K := fun _ => ⦋0⦌) (point n) hB) : Piece n) (Sum.inl 1) :=
  ⟨(⟨(boxHomeomorph h).symm, (boxHomeomorph h).symm.continuous⟩,
      boxPath lo hi (fun t => -t) continuous_neg), isEmb1_boxHomeomorph_symm h hB⟩

theorem twist_mul_twist_neg (ρ : RectMap n) (t : ℝ) : ρ.twist t * ρ.twist (-t) = 1 :=
  Units.ext ((RectMap.diagCLM_mul _ _).trans (RectMap.diagCLM_eq_one fun i => by
    simp only [Pi.mul_apply]
    rw [← Real.rpow_add (ρ.scale_pos i)]
    simp))

theorem boxToCube_comp_cubeToBox : (boxToCube h hB).comp (cubeToBox h hB) = Emb1.id _ :=
  Emb1.ext (ContinuousMap.ext (boxHomeomorph h).symm_apply_apply)
    (ContinuousMap.ext fun p => by
      have := twist_mul_twist_neg (boxRect lo hi) (-(p.2 : ℝ))
      rw [neg_neg] at this
      exact this)

theorem cubeToBox_comp_boxToCube : (cubeToBox h hB).comp (boxToCube h hB) = Emb1.id _ :=
  Emb1.ext (ContinuousMap.ext (boxHomeomorph h).apply_symm_apply)
    (ContinuousMap.ext fun p => twist_mul_twist_neg (boxRect lo hi) (p.2 : ℝ))

end Box

/-- The grid in `[0, 1]^n` that a grid in the standard cube becomes under `y ↦ (y + 1) / 2`. -/
def halfGridObj (g : CubeGrid.{w} n) :
    Grid.{w} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n)) :=
  ⟨⟨g.over, (fun d l => (g.lo d l + 1) / 2, fun d l => (g.hi d l + 1) / 2)⟩,
    fun d l => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := g.2.1 d l
      change (0 : ℝ) < _ ∧ _ < (1 : ℝ) ∧ (0 : ℝ) < _ ∧ _ < (1 : ℝ) ∧ _
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
    fun d l l' hl => by
      have := g.2.2 d l l' hl
      change (g.1.2.2 d l + 1) / 2 < (g.1.2.1 d l' + 1) / 2
      linarith⟩

/-- The functor that moves the grids in the standard cube to the interval of the point. -/
def halfGrid : CubeGrid.{w} n ⥤
    Grid.{w} (fun _ : Fin n => ⦋0⦌) (leftEnd (K := fun _ => ⦋0⦌) (point n))
      (rightEnd (K := fun _ => ⦋0⦌) (point n)) where
  obj := halfGridObj
  map {g g'} f := ⟨f.1, fun d l l' hl => by
    obtain ⟨h1, h2⟩ := f.2 d l l' hl
    change (g'.lo d l' + 1) / 2 ≤ (g.lo d l + 1) / 2 ∧
      (g.hi d l + 1) / 2 ≤ (g'.hi d l' + 1) / 2
    constructor <;> linarith⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem halfGrid_comp_toOver :
    (halfGrid.{w} (n := n) ⋙ Grid.toOver : CubeGrid.{w} n ⥤ _) = Grid.toOver := rfl

theorem halfGrid_box_le (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) (d : Fin n) :
    0 ≤ (halfGridObj g).cellLo i d ∧ (halfGridObj g).cellLo i d < (halfGridObj g).cellHi i d ∧
      (halfGridObj g).cellHi i d ≤ 1 :=
  ⟨((halfGridObj g).2.1 d _).1.le, (halfGridObj g).lo_lt_hi d _,
    ((halfGridObj g).2.1 d _).2.2.2.1.le⟩

theorem halfGrid_cellLo (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) (d : Fin n) :
    (halfGridObj g).cellLo i d = (g.cellLo i d + 1) / 2 := rfl

theorem halfGrid_cellHi (g : CubeGrid.{w} n) (i : Fin (DeltaN.numCells g.shape)) (d : Fin n) :
    (halfGridObj g).cellHi i d = (g.cellHi i d + 1) / 2 := rfl

theorem boxRect_comp {g g' : CubeGrid.{w} n} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {i' : Fin (DeltaN.numCells g'.shape)}
    (hi : Grid.cells.map f i = some i') :
    boxRect ((halfGridObj g).cellLo i) ((halfGridObj g).cellHi i) =
      (boxRect ((halfGridObj g').cellLo i') ((halfGridObj g').cellHi i')).comp
        (RectMap.rel (g.cellLo i) (g.cellHi i) (g'.cellLo i') (g'.cellHi i')) := by
  have hc := CubeGrid.rel_cond f hi
  have hH : ∀ d, (halfGridObj g').cellLo i' d ≤ (halfGridObj g).cellLo i d ∧
      (halfGridObj g).cellLo i d < (halfGridObj g).cellHi i d ∧
      (halfGridObj g).cellHi i d ≤ (halfGridObj g').cellHi i' d :=
    fun d => ⟨(Grid.le_of_cells (halfGrid.map f) hi d).1, (halfGrid_box_le g i d).2.1,
      (Grid.le_of_cells (halfGrid.map f) hi d).2⟩
  unfold boxRect
  rw [RectMap.rel_comp hH (neg_one_le_lo (halfGrid_box_le g' i'))]
  congr 1
  refine RectMap.ext (funext fun d => ?_) (funext fun d => ?_) <;>
    [rw [RectMap.rel_scale hH, RectMap.rel_scale hc];
      rw [RectMap.rel_shift hH, RectMap.rel_shift hc]] <;>
  · have := g'.cellLo_lt_cellHi i' d
    simp only [halfGrid_cellLo, halfGrid_cellHi]
    rw [div_eq_div_iff (by intro h0; linarith) (by intro h0; linarith)]
    ring

/-- The cubes of a grid in the standard cube onto the pieces of the point for the moved grid. -/
def cubesToPieces (g : CubeGrid.{w} n) :
    (CubeGrid.toCubes.{w} n).obj g ⟶
      (pieces (K := fun _ => ⦋0⦌) (point n)).obj (halfGridObj g) :=
  (⟨fun i => Sum.inr ⟨i, cubeToBox (halfGrid_box_le g i) ((halfGridObj g).isOpen_box i)⟩,
    fun i i' j e e' hne h1 h2 => absurd (by
      have a := congrArg Sigma.fst (Sum.inr_injective h1)
      have b := congrArg Sigma.fst (Sum.inr_injective h2)
      exact a.trans b.symm) hne⟩ :
    FrFam.Hom ((CubeGrid.toCubes.{w} n).obj g)
      ((pieces (K := fun _ => ⦋0⦌) (point n)).obj (halfGridObj g)))

/-- The pieces of the point for a moved grid onto the cubes of the grid. -/
def piecesToCubes (g : CubeGrid.{w} n) :
    (pieces (K := fun _ => ⦋0⦌) (point n)).obj (halfGridObj g) ⟶
      (CubeGrid.toCubes.{w} n).obj g :=
  (⟨fun i => Sum.inr ⟨i, boxToCube (halfGrid_box_le g i) ((halfGridObj g).isOpen_box i)⟩,
    fun i i' j e e' hne h1 h2 => absurd (by
      have a := congrArg Sigma.fst (Sum.inr_injective h1)
      have b := congrArg Sigma.fst (Sum.inr_injective h2)
      exact a.trans b.symm) hne⟩ :
    FrFam.Hom ((pieces (K := fun _ => ⦋0⦌) (point n)).obj (halfGridObj g))
      ((CubeGrid.toCubes.{w} n).obj g))

/-- The natural isomorphism from the cubes of a grid in the standard cube to the pieces of the
point for the moved grid. -/
def toCubesIsoPieces :
    CubeGrid.toCubes.{w} n ≅ halfGrid ⋙ pieces (K := fun _ => ⦋0⦌) (point n) :=
  NatIso.ofComponents (fun g => ⟨cubesToPieces g, piecesToCubes g,
    Subtype.ext (funext fun i =>
      congrArg (fun e => (Sum.inr ⟨i, e⟩ :
          FrFam.Slot (Sum.inl 1 : Piece n) (CubeGrid.cubes g)))
        (boxToCube_comp_cubeToBox (halfGrid_box_le g i) ((halfGridObj g).isOpen_box i))),
    Subtype.ext (funext fun i =>
      congrArg (fun e => (Sum.inr ⟨i, e⟩ :
          FrFam.Slot _ (pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g))))
        (cubeToBox_comp_boxToCube (halfGrid_box_le g i) ((halfGridObj g).isOpen_box i)))⟩)
            fun {g g'} f => Subtype.ext (funext fun i => by
    change FrFam.Slot.comp (cubesToPieces g').1
        (FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i)
          fun i' => some (CubeGrid.boxEmb g g' i i')) =
      FrFam.Slot.comp (piecesMap (K := fun _ => ⦋0⦌) (point n) (halfGrid.map f)).1
        (Sum.inr ⟨i, cubeToBox (halfGrid_box_le g i) ((halfGridObj g).isOpen_box i)⟩)
    cases hi : Grid.cells.map f i with
    | none =>
      refine Eq.trans ?_ (FrFam.Slot.comp_inr_inl
          (Y := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g))
        (Z := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g'))
        _ i _ (u := PUnit.unit) ?_).symm
      · rfl
      · change FrFam.Slot.ofOption (Y := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g'))
          (Grid.cells.map f i) _ = _
        rw [hi]
        rfl
    | some i' =>
      obtain ⟨e, he⟩ := exists_incl?_eq_some (K := fun _ => ⦋0⦌) (point n) (halfGrid.map f) hi
      have hs : (piecesMap (K := fun _ => ⦋0⦌) (point n) (halfGrid.map f)).1 i =
          Sum.inr ⟨i', e⟩ := by
        change FrFam.Slot.ofOption (Y := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g'))
          (Grid.cells.map f i) _ = _
        rw [hi]
        exact FrFam.Slot.ofOption_some_of_eq_some he
      refine Eq.trans ?_ (FrFam.Slot.comp_inr_inr
          (Y := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g))
        (Z := pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g'))
        _ i _ hs).symm
      refine (FrFam.Slot.comp_inr_inr (Y := CubeGrid.cubes g') _ i' (CubeGrid.boxEmb g g' i i')
        rfl).trans ?_
      refine congrArg (fun e => (Sum.inr ⟨i', e⟩ :
          FrFam.Slot _ (pieceFam (K := fun _ => ⦋0⦌) (point n) (halfGridObj g')))) (Emb1.ext
        (ContinuousMap.ext fun p => Subtype.ext ?_) (ContinuousMap.ext fun p => ?_))
      · refine Eq.trans ?_ (Emb1.incl?_map_coe he _).symm
        refine Prod.ext rfl ?_
        change (boxRect _ _).affine ((RectMap.rel _ _ _ _).affine p.2.1) = _
        rw [← RectMap.affine_comp, ← boxRect_comp f hi]
        rfl
      · rw [Emb1.incl?_eq_some (pieceGraph_mono _ (Grid.box_subset (halfGrid.map f) hi))
          (isOpenEmbedding_inclusion _ (Grid.box_subset (halfGrid.map f) hi)
            ((halfGridObj g).isOpen_box i))] at he
        obtain rfl := Option.some_injective _ he
        change (boxRect _ _).twist (p.2 : ℝ) * (RectMap.rel _ _ _ _).twist (p.2 : ℝ) =
          1 * (boxRect _ _).twist (p.2 : ℝ)
        rw [← RectMap.twist_comp, ← boxRect_comp f hi, one_mul])

theorem index_toCubesIsoPieces (g : CubeGrid.{w} n) :
    FrFam.Hom.index (toCubesIsoPieces.hom.app g) = fun i => some i := rfl

end PBordFrGamma

end HigherBord
