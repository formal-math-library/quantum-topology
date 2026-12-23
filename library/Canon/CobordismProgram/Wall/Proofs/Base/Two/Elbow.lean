import Canon.CobordismLow.DimensionOne.Proofs.Pairing.PairingClass
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.ExchangePath
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Regrid
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Transfer
import Canon.CobordismProgram.Wall.Proofs.Base.Cover
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Circle

/-!
# The elbow on the wall in dimension one

The turned start of the upper hemisphere meets the wall at its turn.  Moved three fifths along the
first position it crosses at time four fifths, and a cut between seven eighths and fifteen
sixteenths separates the crossing from the turn.  Below the cut it is two legs, labelled zero for
the one off the wall and one for the one crossing it; above, it is off the wall.

## Main definitions

* `CobordismProgram.Walls.elbowStart`, `elbowMoved`: the turned half circle and the moved one.
* `CobordismProgram.Walls.elbowCut`: the moved one with the cut.
* `CobordismProgram.Walls.elbowLegs`: the two legs below the cut.

## Main results

* `CobordismProgram.Walls.π₀_mk_elbowMoved`: moving keeps the component.
* `CobordismProgram.Walls.map_vertexIndex_elbowCut`: without the cut it is the moved elbow.
* `CobordismProgram.Walls.map_labelsIndex_elbowLegs`: the legs together are the lower piece.
* `CobordismProgram.Walls.mem_inBothHalves_elbowTop`, `mem_inBothHalves_elbowLegEnds`,
  `mem_inBothHalves_elbowEnds`: what lies off the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.DimensionOne (Index vertexIndex labelsIndex)
open CobordismLow.Opens (value fieldBord fieldBord_map_apply)
open CobordismLow.Sites (IsRegridding regrid mem_total_regridFamily_iff)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values (boxLen upperMember value_upperMember_mem value_upperMember_zero
  mem_total_upperMember sphereCoords_sphereIncl)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

section General

variable {k : ℕ}

/-- Constant intervals. -/
def staticGrid (lo hi : Fin (k + 1) → ℝ) (hlt : ∀ j, lo j < hi j) (hlo : Monotone lo)
    (hhi : Monotone hi) : MovingGrid I fun _ : Fin 1 ↦ k where
  lo _ j := ContinuousMap.const _ (lo j)
  hi _ j := ContinuousMap.const _ (hi j)
  lo_lt_hi _ j _ := hlt j
  monotone_lo _ _ := hlo
  monotone_hi _ _ := hhi

variable {d : CobordismLow.Local.Index 1} {l : SimplexCategoryᵒᵖ}

/-- A point of the plane is its position and its time. -/
theorem eq_planePoint_iff {x t : ℝ} {e : Ambient 1} :
    e = planePoint x t ↔ e.1 = Pi.single 0 x ∧ e.2 0 = t :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ Prod.ext h₁ (funext fun r ↦ by
    rw [Subsingleton.elim (α := Fin 1) r 0]; exact h₂)⟩

/-- The box of intervals in one direction. -/
theorem mem_box_iff {m : ℕ} {J : IntervalGrid (fun _ : Fin 1 ↦ k) m}
    {q : (Fin 1 → ℝ) × Canon.TopologicalSimplex m} :
    q ∈ J.box ↔ q.1 0 ∈ Ioo ((J 0).lo 0 q.2) ((J 0).hi (Fin.last k) q.2) :=
  ⟨fun h ↦ h 0, fun h r ↦ by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    exact h⟩

/-- The points of a reindexing keeping the parameters. -/
theorem mem_part_reindex_self {D : FieldType 1} {m m' : ℕ} {k₀ k₁ : Fin 1 → ℕ} {a : SimplexCategory}
    {ρ : StructuredFamily (fieldStructure D) m k₀ a} {φ : Fin m → Option (Fin m')}
    {γ : ∀ r, Fin (k₁ r + 1) →o Fin (k₀ r + 1)} {β : Fin m'} {p : Point 1 a.len} :
    p ∈ (ρ.reindex φ γ (𝟙 a)).family.part β ↔
      timeParam p ∈ (ρ.family.intervals.reindex γ (𝟙 a)).box ∧
        ∃ β', φ β' = some β ∧ p ∈ ρ.family.part β' := by
  change (_ ∧ ∃ β', _ ∧ (p.1, Canon.TopologicalSimplex.map (𝟙 a) p.2) ∈ _) ↔ _
  simp only [Canon.TopologicalSimplex.map_id]
  rfl

/-- A point of a reindexing keeping the parameters is in a part sent to a label, over the box. -/
theorem exists_of_mem_total_reindex_self {D : FieldType 1} {m m' : ℕ} {k₀ k₁ : Fin 1 → ℕ}
    {a : SimplexCategory} {ρ : StructuredFamily (fieldStructure D) m k₀ a}
    {φ : Fin m → Option (Fin m')} {γ : ∀ r, Fin (k₁ r + 1) →o Fin (k₀ r + 1)} {p : Point 1 a.len}
    (hp : p ∈ (ρ.reindex φ γ (𝟙 a)).family.total) :
    timeParam p ∈ (ρ.family.intervals.reindex γ (𝟙 a)).box ∧
      ∃ β' β, φ β' = some β ∧ p ∈ ρ.family.part β' := by
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hp
  obtain ⟨hbox, β', hφ, h⟩ := mem_part_reindex_self.1 hβ
  exact ⟨hbox, β', β, hφ, h⟩

/-- A point of the image of a wall under a change of index. -/
theorem exists_of_mem_total_map {d' : CobordismLow.Local.Index 1} {L : SimplexCategory}
    (u : d ⟶ d') (x : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj d).obj (op L))
    (q : ((((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map u).app (op L) x).1 :
      StructuredFamily (fieldStructure (slicedType 1)) (Bridge.toCanonGamma.obj d'.1).card
        (fun i ↦ (d'.2.unop i).len) L).family.total) :
    timeParam q.1 ∈ ((x.1 : StructuredFamily (fieldStructure (slicedType 1))
        (Bridge.toCanonGamma.obj d.1).card
        (fun i ↦ (d.2.unop i).len) L).family.intervals.reindex
          (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 L)).box ∧
      ∃ β' β, (Bridge.toCanonGamma.map u.1).toFun β' = some β ∧
        q.1 ∈ (x.1 : StructuredFamily (fieldStructure (slicedType 1))
          (Bridge.toCanonGamma.obj d.1).card (fun i ↦ (d.2.unop i).len) L).family.part β' :=
  exists_of_mem_total_reindex_self ((congrArg
    (fun ρ : StructuredFamily (fieldStructure (slicedType 1)) _ _ L ↦ ρ.family.total)
    (fieldBord_map_apply u x.1)).le q.2)

/-- Walls of the upper half without points on the wall lie in both halves. -/
theorem mem_inBothHalves_of_ne {x : ((fieldBord (slicedType 1)).obj d).obj l}
    (hx : (slicedWallSubOn (InWallHalf (k := 0) 1)).Mem x)
    (h : ∀ p : (x : StructuredFamily (fieldStructure (slicedType 1)) _ _ _).family.total,
      wallCoord p.1.1 ≠ 0) :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem x :=
  ⟨hx.1, hx.2.1, fun q ↦ ⟨hx.2.2 q, Or.inl (h q)⟩⟩

end General

/-- On the circle away from the turn the height is not one. -/
theorem sq_lt_of_lt {x t : ℝ} (h : x * x + t * t = 1) (h₁ : -(1 / 2) < t) (h₂ : t < 1) : x ≠ 0 := by
  rintro rfl
  nlinarith

/-- The tangent of the moved circle. -/
theorem mem_verticalTangent_circleFamily {a : SimplexCategory}
    {c : C(Canon.TopologicalSimplex a.len, ℝ)} {p : Point 1 a.len}
    (hp : p ∈ (circleFamily c).family.total) (h : p.1.1 0 - c p.2 ≠ 0) :
    planePoint (-(p.1.2 0)) (p.1.1 0 - c p.2) ∈
      verticalTangent (circleFamily c).family.total p := by
  have hadm := ((circleFamily c).str :
    TangentField (slicedType 1) (circleFamily c).family.total).isAdmissible ⟨p, hp⟩
  have hm : (value (circleFamily c) ⟨p, hp⟩).1 0 ∈
      verticalTangent (circleFamily c).family.total p :=
    hadm.1.le (Submodule.subset_span (mem_range_self _))
  rw [value_circleFamily] at hm
  simp only [circleValue, lineTuple, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  simpa [inv_smul_smul₀ h] using Submodule.smul_mem _ (p.1.1 0 - c p.2)⁻¹ hm

section Elements

/-- The turned circle moved by a constant is in the upper half of the sliced walls. -/
theorem circleFamily_const_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (3 / 5)) :
    (slicedWallSubOn (InWallHalf (k := 0) 1)).Mem (d := Index.mk 1 1) (l := op ⦋0⦌)
      (circleFamily (a := ⦋0⦌) (ContinuousMap.const _ r)) :=
  circleFamily_mem (d := Index.mk 1 1) (l := op ⦋0⦌) (φ := some) (γ := fun _ ↦ OrderHom.id)
    (ContinuousMap.const _ r) (fun _ ↦ hr) (StructuredFamily.reindex_id _).symm

/-- The start of the upper hemisphere is in the upper half and turns. -/
theorem upperMember_mem_turnable :
    (CobordismLow.Local.Sub.inter (CobordismGeneral.Values.halfSub 0 1) (turnableSub 0)).Mem
      (d := Index.mk 1 1) (l := op ⦋0⦌)
      (upperMember (a := ⦋0⦌) (n := 0) (ContinuousMap.const _ 0)) := by
  refine ⟨fun p ↦ value_upperMember_mem _ p, trivial, fun p hx ↦ ?_⟩
  let q : (upperMember (a := ⦋0⦌) (n := 0) (ContinuousMap.const _ 0)).family.total := p
  obtain ⟨b, hb, -, he⟩ := (mem_total_upperMember _ _).1 q.2
  obtain ⟨h₁, h₂⟩ := value_upperMember_zero (ContinuousMap.const _ 0) q rfl
  rw [he, sphereCoords_sphereIncl] at h₁ h₂
  have hx0 : q.1.1.1 0 = 0 := hx
  rw [he, sphereIncl_zero] at hx0
  have hb0 : b 0 = 0 := by simpa [planePoint] using hx0
  refine ⟨(congrFun h₂ (0 : Fin 2)).trans hb0, 1, one_pos, ?_⟩
  refine (congrFun h₁ (0 : Fin 2)).trans ?_
  rw [CobordismGeneral.Values.sphereTuple, sphereIncl_zero]
  simp [planePoint, hb0]
  rfl

/-- **The turned start of the upper hemisphere.** -/
def elbowStart : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
  ((turnHalf 0 1).app (Index.mk 1 1)).app (op ⦋0⦌)
    ⟨upperMember (a := ⦋0⦌) (n := 0) (ContinuousMap.const _ 0), upperMember_mem_turnable⟩

/-- It is the circle not moved. -/
theorem elbowStart_val : elbowStart.1 = circleFamily (a := ⦋0⦌) (ContinuousMap.const _ 0) := by
  refine Eq.trans ?_ (translate_eq_self _ _ fun _ ↦ rfl).symm
  rfl

/-- **The elbow moved three fifths along the first position.** -/
def elbowMoved : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
  ⟨circleFamily (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5)),
    circleFamily_const_mem ⟨by norm_num, le_rfl⟩⟩

/-- The path of the moved circles. -/
def elbowPath : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 1 1)) _⦋1⦌ :=
  ⟨circleFamily (a := ⦋1⦌) ⟨fun s ↦ 3 / 5 * (share s : ℝ),
      continuous_const.mul (continuous_subtype_val.comp share.continuous)⟩,
    circleFamily_mem (d := Index.mk 1 1) (l := op ⦋1⦌) (φ := some) (γ := fun _ ↦ OrderHom.id) _
      (fun s ↦ ⟨mul_nonneg (by norm_num) (share s).2.1,
        mul_le_of_le_one_right (by norm_num) (share s).2.2⟩) (StructuredFamily.reindex_id _).symm⟩

/-- Moved circles are natural in the simplex of parameters. -/
theorem circleFamily_reindex {a b : SimplexCategory} (c : C(Canon.TopologicalSimplex b.len, ℝ))
    (f : a ⟶ b) :
    (circleFamily c).reindex some (fun _ ↦ OrderHom.id) f =
      circleFamily (c.comp (Canon.TopologicalSimplex.map f)) := by
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · funext r
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_) <;>
    · obtain ⟨a₀, a₁, a₂, a₃⟩ := intervals_circleFamily c (Canon.TopologicalSimplex.map f s)
      obtain ⟨b₀, b₁, b₂, b₃⟩ := intervals_circleFamily
        (c.comp (Canon.TopologicalSimplex.map f)) s
      fin_cases j
      · first
          | exact a₀.trans b₀.symm
          | exact a₁.trans b₁.symm
      · first
          | exact a₂.trans b₂.symm
          | exact a₃.trans b₃.symm
  · obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) β 0
    constructor
    · rintro ⟨-, β', -, hp⟩
      obtain rfl : β' = 0 := Subsingleton.elim (α := Fin 1) β' 0
      exact (CobordismGeneral.Values.mem_total_iff_mem_part _ _).1 (mem_total_circleFamily.2
        ((mem_total_circleFamily (c := c)).1 (BordismFamily.mem_total_of_mem_part _ hp)))
    · intro hp
      obtain ⟨hlo, hhi⟩ := ((circleFamily _).family.isBordismFamily 0).mem_box p hp 0
      refine ⟨fun r ↦ ?_, 0, rfl, (CobordismGeneral.Values.mem_total_iff_mem_part _ _).1
        (mem_total_circleFamily.2
          ((mem_total_circleFamily (c := c.comp (Canon.TopologicalSimplex.map f))).1
            (BordismFamily.mem_total_of_mem_part _ hp)))⟩
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      obtain ⟨a₀, -, -, a₃⟩ := intervals_circleFamily c (Canon.TopologicalSimplex.map f p.2)
      obtain ⟨b₀, -, -, b₃⟩ := intervals_circleFamily (c.comp (Canon.TopologicalSimplex.map f)) p.2
      exact ⟨(a₀.trans b₀.symm).trans_lt hlo, hhi.trans_le (a₃.trans b₃.symm).ge⟩
  · refine Eq.trans ?_ (value_circleFamily ⟨p, hp'⟩).symm
    exact value_circleFamily (c := c)
      (CobordismLow.Opens.basePoint (circleFamily c) some (fun _ ↦ OrderHom.id) f ⟨p, hp⟩)

/-- **Moving keeps the component.** -/
theorem π₀_mk_elbowMoved : SSet.π₀.mk elbowMoved = SSet.π₀.mk elbowStart := by
  refine (SSet.π₀.sound (SSet.Edge.mk (x₀ := elbowStart) (x₁ := elbowMoved) elbowPath ?_ ?_)).symm
  · refine Subtype.ext ((circleFamily_reindex _ _).trans (Eq.trans ?_ elbowStart_val.symm))
    refine congrArg circleFamily (ContinuousMap.ext fun x ↦ ?_)
    simp [CobordismLow.Sites.BirthPath.share_map_δ]
  · refine Subtype.ext ((circleFamily_reindex _ _).trans ?_)
    refine congrArg circleFamily (ContinuousMap.ext fun x ↦ ?_)
    simp [CobordismLow.Sites.BirthPath.share_map_δ]

/-- The intervals of the cut elbow. -/
def cutIntervals : MovingGrid I fun _ : Fin 1 ↦ 2 :=
  staticGrid ![-(1 / 2), 7 / 8, 2] ![1 / 2, 15 / 16, 3]
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> norm_num)

/-- The moved circle is regular over the cut intervals. -/
theorem isRegridding_elbow :
    IsRegridding (circleFamily (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5))) (ContinuousMap.id _)
      (cutIntervals.grid (ContinuousMap.const _ 0)) where
  span i s := by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨e₀, -, -, e₃⟩ := intervals_circleFamily
      (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5)) s
    exact ⟨e₀.le, e₃.ge⟩
  regular p _ hp i j hj := by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨x, t, h, hlt, he⟩ := mem_total_circleFamily.1 hp
    have ht : p.1.2 0 = t := by rw [he]; rfl
    have hx : p.1.1 0 - 3 / 5 = x := by rw [he]; simp [planePoint]
    have hx0 : x ≠ 0 := sq_lt_of_lt h hlt (by
      by_contra hle
      push Not at hle
      have : t = 1 := le_antisymm (by nlinarith) hle
      rw [ht, this] at hj
      fin_cases j <;> simp [cutIntervals, staticGrid, MovingGrid.grid] at hj <;>
        linarith [hj.1, hj.2])
    have hu := mem_verticalTangent_circleFamily hp (by simpa [hx] using hx0)
    intro w
    refine ⟨_, Submodule.smul_mem _ (w 0 / x) hu, fun i' _ ↦ ?_⟩
    obtain rfl : i' = 0 := Subsingleton.elim (α := Fin 1) i' 0
    simp [planePoint, hx, hx0]

/-- The moved circle with the cut. -/
abbrev elbowCutFamily :
    StructuredFamily (fieldStructure (slicedType 1)) 1 (fun _ : Fin 1 ↦ 2) ⦋0⦌ :=
  regrid isRegridding_elbow

/-- **The cut elbow.** -/
def elbowCut : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 1 2)) _⦋0⦌ :=
  ⟨elbowCutFamily, by
    obtain ⟨htr, hin, hK⟩ := circleFamily_const_mem (r := 3 / 5) ⟨by norm_num, le_rfl⟩
    have hmem : ∀ p : Point 1 0, p ∈ elbowCutFamily.family.total →
        p ∈ (circleFamily (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5))).family.total :=
      fun p hp ↦ ((mem_total_regridFamily_iff isRegridding_elbow).1 hp).2
    refine ⟨fun p hp h0 ↦ ?_, fun q hq ↦ hin ⟨q.1, hmem q.1 q.2⟩ hq,
      fun q ↦ hK ⟨q.1, hmem q.1 q.2⟩⟩
    have hv := (elbowCutFamily.str :
      TangentField (slicedType 1) elbowCutFamily.family.total).isAdmissible ⟨p, hp⟩
    refine ⟨⟨_, hv.1.le (Submodule.subset_span (mem_range_self (Fin.last 1))),
      (hin ⟨p, hmem p hp⟩ h0).ne'⟩, fun i j hj ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    obtain ⟨x, t, h, hlt, he⟩ := mem_total_circleFamily.1 (hmem p hp)
    exfalso
    rw [he] at h0 hj
    simp [planePoint, wallCoord] at h0
    obtain rfl : x = -(3 / 5) := by linarith
    fin_cases j <;>
      simp [cutIntervals, staticGrid, MovingGrid.grid, elbowCutFamily, regrid,
        CobordismLow.Sites.regridFamily, planePoint] at hj <;>
      nlinarith [hj.1, hj.2]⟩

end Elements

section Faces

/-- The root of one minus the square. -/
def circleRoot (t : ℝ) : ℝ := Real.sqrt (1 - t * t)

/-- The sides of the two legs. -/
def legSide : Fin 2 → ℝ := ![1, -1]

/-- The velocity of a leg by its first position. -/
theorem velocity_eq_planePoint {m k : ℕ} (L : Legs m k) {i : Fin m} {q : (Fin 1 → ℝ) × I}
    (hq : q.1 ∈ L.grid.span q.2) {d : ℝ} (hd : wallCoord (L.velocity i q) = d) :
    L.velocity i q = planePoint d 1 := by
  refine Prod.ext (funext fun r ↦ ?_) (L.velocity_snd hq)
  rcases eq_or_ne r 0 with rfl | hr
  · exact hd.trans (by simp [planePoint])
  · simp [planePoint, Legs.velocity, inclLinear, hr]

/-- The root is positive over the times of legs. -/
theorem circleRoot_pos {t : ℝ} (h : t ∈ legRange) : 0 < circleRoot t :=
  Real.sqrt_pos.2 (by nlinarith [h.1, h.2])

/-- The square of the root. -/
theorem circleRoot_mul_self {t : ℝ} (h : t ∈ legRange) :
    circleRoot t * circleRoot t = 1 - t * t :=
  Real.mul_self_sqrt (by nlinarith [h.1, h.2])

/-- The derivative of the root. -/
theorem hasDerivAt_circleRoot {t : ℝ} (h : t ∈ legRange) :
    HasDerivAt circleRoot (-t / circleRoot t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u * u) (-(2 * t)) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_sub 1).congr_deriv (by simp; ring)
  have hne : (1 : ℝ) - t * t ≠ 0 :=
    (show (0 : ℝ) < 1 - t * t by nlinarith [h.1, h.2]).ne'
  refine (h1.sqrt hne).congr_deriv ?_
  change -(2 * t) / (2 * circleRoot t) = _
  rw [neg_div, neg_div, mul_div_mul_left _ _ two_ne_zero]

/-- The root is smooth over the times of legs. -/
theorem contDiffOn_circleRoot : ContDiffOn ℝ (⊤ : ℕ∞) circleRoot legRange :=
  (contDiff_const.sub (contDiff_id.mul contDiff_id)).contDiffOn.sqrt fun t ht ↦ by
    simp only [id_eq]
    exact (show (0 : ℝ) < 1 - t * t by nlinarith [ht.1, ht.2]).ne'

/-- The sides are units. -/
theorem legSide_mul_self (i : Fin 2) : legSide i * legSide i = 1 := by
  fin_cases i <;> simp [legSide]

/-- The intervals of the legs. -/
def legsIntervals : MovingGrid I fun _ : Fin 1 ↦ 1 :=
  staticGrid ![-(1 / 2), 7 / 8] ![1 / 2, 15 / 16]
    (fun j ↦ by fin_cases j <;> norm_num)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢; norm_num)

/-- The times inside the intervals of the legs. -/
theorem mem_span_legsIntervals {s : I} {t : Fin 1 → ℝ} :
    t ∈ legsIntervals.span s ↔ t 0 ∈ Ioo (-(1 / 2) : ℝ) (15 / 16) := by
  refine ⟨fun h ↦ ?_, fun h r ↦ ?_⟩
  · have := h 0
    simpa [legsIntervals, staticGrid] using this
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    simpa [legsIntervals, staticGrid] using h

/-- **The graphs of the two legs with the values of the circle.** -/
def elbowGraphs : Legs 2 1 where
  grid := legsIntervals
  span_subset s t ht := by
    have := mem_span_legsIntervals.1 ht
    exact ⟨this.1, this.2.trans (by norm_num)⟩
  height i q := 3 / 5 + legSide i * circleRoot q.1
  contDiffOn_height i := contDiffOn_const.add (contDiffOn_const.mul
    (contDiffOn_circleRoot.comp contDiff_fst.contDiffOn fun q hq ↦ hq.1))
  bounded_height i := (Metric.isBounded_Icc (-1 : ℝ) 2).subset (by
    rintro _ ⟨q, hq, rfl⟩
    have h0 := (circleRoot_pos hq.1).le
    have h2 := circleRoot_mul_self hq.1
    have h1 : circleRoot q.1 ≤ 1 := by nlinarith [mul_self_nonneg q.1]
    fin_cases i <;> simp [legSide] <;> constructor <;> linarith)
  injective_height q hq i j h := by
    have h0 := circleRoot_pos hq.1
    fin_cases i <;> fin_cases j <;> simp [legSide] at h ⊢ <;> linarith
  dir i q := ![q.1, legSide i * circleRoot q.1]
  continuousOn_dir i := continuousOn_pi.2 fun j ↦ by
    fin_cases j
    · exact continuous_fst.continuousOn
    · exact continuousOn_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_fst.mul continuous_fst))).continuousOn
  dir_ne_zero i q hq e :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (legSide_mul_self i)) (circleRoot_pos hq.1).ne'
      (congrFun e 1)
  scale i q := -(legSide i * circleRoot q.1)
  continuousOn_scale i := (continuousOn_const.mul (Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_fst.mul continuous_fst))).continuousOn).neg
  scale_ne_zero i q hq := neg_ne_zero.2
    (mul_ne_zero (left_ne_zero_of_mul_eq_one (legSide_mul_self i)) (circleRoot_pos hq.1).ne')

/-- The velocity of a leg. -/
theorem wallCoord_velocity_elbowGraphs (i : Fin 2) {t : Fin 1 → ℝ} {s : I}
    (ht : t ∈ legsIntervals.span s) :
    wallCoord (elbowGraphs.velocity i (t, s)) = legSide i * (-(t 0) / circleRoot (t 0)) :=
  elbowGraphs.wallCoord_velocity (q := (t, s)) ht
    (((hasDerivAt_circleRoot (elbowGraphs.span_subset s t ht)).const_mul (legSide i)).const_add
      (3 / 5))

/-- **The values of the legs are those of the circle.** -/
theorem patchValue_elbowGraphs (i : Fin 2) {t : Fin 1 → ℝ} {s : I}
    (ht : t ∈ legsIntervals.span s) :
    elbowGraphs.patchValue i (t, s) = circleValue (legSide i * circleRoot (t 0)) (t 0) := by
  have hr := (circleRoot_pos (elbowGraphs.span_subset s t ht)).ne'
  have hs := legSide_mul_self i
  have hu := velocity_eq_planePoint elbowGraphs (i := i) (q := (t, s)) ht
    (wallCoord_velocity_elbowGraphs i ht)
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change lineTuple ![t 0, legSide i * circleRoot (t 0)] (-(legSide i * circleRoot (t 0)))
      (elbowGraphs.velocity i (t, s)) j =
    lineTuple ![t 0, legSide i * circleRoot (t 0)] (-1)
      (planePoint (-(t 0)) (legSide i * circleRoot (t 0))) j
  rw [hu]
  fin_cases j <;> refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · rcases eq_or_ne r 0 with rfl | hr'
    · simp [lineTuple, planePoint]
      field_simp
      linear_combination (-(t 0) * legSide i) * hs
    · simp [lineTuple, planePoint, hr']
  · simp [lineTuple, planePoint]
  · rcases eq_or_ne r 0 with rfl | hr'
    · simp [lineTuple, planePoint]
      field_simp
      linear_combination (t 0 * t 0) * hs
    · simp [lineTuple, planePoint, hr']
  · simp [lineTuple, planePoint]
    ring

/-- **The two legs below the cut.** -/
def elbowLegs : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 2 1)) _⦋0⦌ :=
  ⟨elbowGraphs.member (a := ⦋0⦌) (ContinuousMap.const _ 0),
    elbowGraphs.member_mem (d := Index.mk 2 1) (l := op ⦋0⦌) (φ := some)
      (γ := fun _ ↦ OrderHom.id) _ (StructuredFamily.reindex_id _).symm
      (fun i t s ht h0 ↦ by
        have hr := elbowGraphs.span_subset s t ht
        have h0' : 3 / 5 + legSide i * circleRoot (t 0) = 0 := h0
        have hpos := circleRoot_pos hr
        have hsq := circleRoot_mul_self hr
        obtain rfl : i = 1 := by
          fin_cases i
          · simp [legSide] at h0'
            linarith
          · rfl
        simp [legSide] at h0'
        have hroot : circleRoot (t 0) = 3 / 5 := by linarith
        rw [hroot] at hsq
        have ht45 : t 0 = 4 / 5 := by nlinarith [hr.1, hr.2]
        refine ⟨fun j hj ↦ ?_, ?_⟩
        · fin_cases j <;>
            simp [elbowGraphs, legsIntervals, staticGrid, ht45] at hj <;>
            linarith [hj.1, hj.2]
        · rw [wallCoord_velocity_elbowGraphs 1 ht]
          change 0 < -(legSide 1 * circleRoot (t 0)) * t 0 *
            (legSide 1 * (-(t 0) / circleRoot (t 0)))
          rw [hroot, ht45]
          simp [legSide]
          norm_num)
      fun i t s ht ↦ by
        have hr := elbowGraphs.span_subset s t ht
        rw [inWallHalf_iff]
        by_cases h0 : 0 < t 0
        · exact Or.inl (show 0 < 1 * t 0 by linarith)
        refine Or.inr (Or.inr ⟨fun e ↦ ?_, mul_ne_zero
          (left_ne_zero_of_mul_eq_one (legSide_mul_self i)) (circleRoot_pos hr).ne'⟩)
        have e' : 3 / 5 + legSide i * circleRoot (t 0) = 0 := e
        have hsq := circleRoot_mul_self hr
        have hpos := circleRoot_pos hr
        fin_cases i <;> simp [legSide] at e' <;> nlinarith [hr.1]⟩

/-- **Without the cut it is the moved elbow.** -/
theorem map_vertexIndex_elbowCut :
    (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
      (vertexIndex 1 (SimplexCategory.δ (1 : Fin 3)))).app (op ⦋0⦌) elbowCut) = elbowMoved := by
  refine Subtype.ext ((fieldBord_map_apply _ _).trans ?_)
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · funext r
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_) <;>
    · obtain ⟨a₀, a₁, a₂, a₃⟩ := intervals_circleFamily
        (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5)) x
      fin_cases j
      · first
          | exact a₀.symm
          | exact a₁.symm
      · first
          | exact a₂.symm
          | exact a₃.symm
  · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
    refine mem_part_reindex_self.trans ⟨?_, fun h ↦ ?_⟩
    · rintro ⟨-, β', -, -, hp⟩
      obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β' 0
      exact hp
    · have hbox := mem_box_iff.1
        (((circleFamily (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5))).family.isBordismFamily
          0).mem_box p h)
      obtain ⟨a₀, -, -, a₃⟩ := intervals_circleFamily
        (a := ⦋0⦌) (ContinuousMap.const _ (3 / 5)) p.2
      have hbox' : p.1.2 0 ∈ Ioo (-(1 / 2) : ℝ) 3 := a₀ ▸ a₃ ▸ hbox
      exact ⟨mem_box_iff.2 hbox', ⟨0, Nat.one_pos⟩, rfl, mem_box_iff.2 hbox', h⟩
  · refine Eq.trans ?_ (value_circleFamily
      (c := ContinuousMap.const (Canon.TopologicalSimplex 0) (3 / 5)) ⟨p, hp'⟩).symm
    let y := CobordismLow.Opens.basePoint elbowCutFamily _ _ _ ⟨p, hp⟩
    exact value_circleFamily (c := ContinuousMap.const (Canon.TopologicalSimplex 0) (3 / 5))
      ⟨y.1, ((mem_total_regridFamily_iff isRegridding_elbow).1 y.2).2⟩

/-- **The legs together are the piece below the cut.** -/
theorem map_labelsIndex_elbowLegs :
    ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
      (labelsIndex (SegalGamma.ofFun (m' := 1) ![1, 1]) 1)).app (op ⦋0⦌) elbowLegs =
    ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
      (vertexIndex 1 (SimplexCategory.δ (2 : Fin 3)))).app (op ⦋0⦌) elbowCut := by
  refine Subtype.ext ((fieldBord_map_apply _ _).trans (Eq.trans ?_ (fieldBord_map_apply _ _).symm))
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · funext r
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
      (funext fun j ↦ funext fun x ↦ ?_) <;> fin_cases j <;> rfl
  · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
    refine mem_part_reindex_self.trans (Iff.trans ?_ mem_part_reindex_self.symm)
    refine ⟨?_, ?_⟩
    · rintro ⟨hbox, (i : Fin 2), -, hi⟩
      obtain ⟨ht, hx⟩ := (elbowGraphs.mem_part_member _).1 hi
      have hr := elbowGraphs.span_subset _ _ ht
      have hbox' : p.1.2 0 ∈ Ioo (-(1 / 2) : ℝ) (15 / 16) := mem_span_legsIntervals.1 ht
      refine ⟨mem_box_iff.2 hbox', ⟨0, Nat.one_pos⟩, rfl,
        mem_box_iff.2 ⟨hbox'.1, hbox'.2.trans (show (15 / 16 : ℝ) < 3 by norm_num)⟩,
        (CobordismGeneral.Values.mem_total_iff_mem_part _ _).1 ((mem_total_circleFamily
          (c := ContinuousMap.const (Canon.TopologicalSimplex 0) (3 / 5))).2
          ⟨legSide i * circleRoot (p.1.2 0), p.1.2 0, ?_, hr.1, eq_planePoint_iff.2 ⟨?_, rfl⟩⟩)⟩
      · rw [mul_mul_mul_comm, legSide_mul_self, one_mul, circleRoot_mul_self hr]
        ring
      · exact hx.trans (congrArg (Pi.single 0) (add_comm _ _))
    · rintro ⟨hbox, β', -, -, hp⟩
      have hbox' : p.1.2 0 ∈ Ioo (-(1 / 2) : ℝ) (15 / 16) := mem_box_iff.1 hbox
      obtain ⟨x, t, h, -, he⟩ := mem_total_circleFamily.1
        (BordismFamily.mem_total_of_mem_part _ hp)
      obtain ⟨hx, rfl⟩ := eq_planePoint_iff.1 he
      have hr : p.1.2 0 ∈ legRange := ⟨hbox'.1, hbox'.2.trans (by norm_num)⟩
      have hpos := circleRoot_pos hr
      have hsq := circleRoot_mul_self hr
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, x = legSide i * circleRoot (p.1.2 0) := by
        rcases mul_self_eq_mul_self_iff.1 (show x * x = circleRoot (p.1.2 0) * circleRoot (p.1.2 0)
          by linarith) with e | e
        · exact ⟨0, by simp [legSide, e]⟩
        · exact ⟨1, by simp [legSide, e]⟩
      refine ⟨mem_box_iff.2 hbox', i, ?_, (elbowGraphs.mem_part_member _).2
        ⟨mem_span_legsIntervals.2 hbox', hx.trans (congrArg (Pi.single 0) (add_comm _ _))⟩⟩
      fin_cases i <;> rfl
  · let y := CobordismLow.Opens.basePoint
      (elbowGraphs.member (a := ⦋0⦌) (ContinuousMap.const _ 0)) _ _ _ ⟨p, hp⟩
    let y' := CobordismLow.Opens.basePoint elbowCutFamily _ _ _ ⟨p, hp'⟩
    obtain ⟨hu, i, hi⟩ := (elbowGraphs.mem_total_member _).1 y.2
    refine ((elbowGraphs.value_member _ y hi).trans (patchValue_elbowGraphs i hu)).trans ?_
    refine Eq.trans ?_ (value_circleFamily
      (c := ContinuousMap.const (Canon.TopologicalSimplex 0) (3 / 5))
      ⟨y'.1, ((mem_total_regridFamily_iff isRegridding_elbow).1 y'.2).2⟩).symm
    have hx : p.1.1 = Pi.single 0 (3 / 5 + legSide i * circleRoot (p.1.2 0)) := hi
    change circleValue (legSide i * circleRoot (p.1.2 0)) (p.1.2 0) =
      circleValue (p.1.1 0 - 3 / 5) (p.1.2 0)
    rw [hx]
    simp

/-- The piece above the cut is off the wall. -/
theorem mem_inBothHalves_elbowTop :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem
      (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3)))).app (op ⦋0⦌) elbowCut).1 := by
  refine mem_inBothHalves_of_ne (Subtype.coe_prop _) fun q h0 ↦ ?_
  obtain ⟨hbox, β', -, -, hp⟩ := exists_of_mem_total_map
    (vertexIndex 1 (SimplexCategory.δ (0 : Fin 3))) elbowCut q
  have ht : q.1.1.2 0 ∈ Ioo (7 / 8 : ℝ) 3 := mem_box_iff.1 hbox
  obtain ⟨x, t, h, -, he⟩ := mem_total_circleFamily.1 (BordismFamily.mem_total_of_mem_part _ hp.2)
  rw [he] at h0 ht
  simp [planePoint, wallCoord] at h0 ht
  nlinarith [ht.1]

/-- The ends of the legs are off the wall. -/
theorem mem_inBothHalves_elbowLegEnds (i : Fin 2) :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem
      (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌) elbowLegs).1 := by
  refine mem_inBothHalves_of_ne (Subtype.coe_prop _) fun q h0 ↦ ?_
  obtain ⟨hbox, (j : Fin 2), -, -, hp⟩ := exists_of_mem_total_map
    (vertexIndex 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) elbowLegs q
  obtain ⟨hu, hx⟩ := (elbowGraphs.mem_part_member _).1 hp
  have hr := elbowGraphs.span_subset _ _ hu
  have hsq := circleRoot_mul_self hr
  have hpos := circleRoot_pos hr
  have h0' : 3 / 5 + legSide j * circleRoot (q.1.1.2 0) = 0 := by
    have := h0
    rwa [wallCoord, hx, Pi.single_eq_same] at this
  obtain rfl : j = 1 := by
    fin_cases j
    · simp [legSide] at h0'
      linarith
    · rfl
  simp [legSide] at h0'
  rw [show circleRoot (q.1.1.2 0) = 3 / 5 by linarith] at hsq
  have ht45 : q.1.1.2 0 = 4 / 5 := by nlinarith [hr.1, hr.2]
  fin_cases i
  · have hb : q.1.1.2 0 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := mem_box_iff.1 hbox
    linarith [hb.2]
  · have hb : q.1.1.2 0 ∈ Ioo (7 / 8 : ℝ) (15 / 16) := mem_box_iff.1 hbox
    linarith [hb.1]

/-- The ends of the elbows on the way are off the wall. -/
theorem mem_inBothHalves_circleEnds {L : SimplexCategory}
    (x : ((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.obj (Index.mk 1 1)).obj (op L))
    (c : C(Canon.TopologicalSimplex L.len, ℝ)) (hc : ∀ s, c s ∈ Icc (0 : ℝ) (3 / 5))
    (hx : x.1 = circleFamily c) (i : Fin 2) :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem
      (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op L) x).1 := by
  refine mem_inBothHalves_of_ne (Subtype.coe_prop _) fun q h0 ↦ ?_
  obtain ⟨hbox, β', -, -, hp⟩ := exists_of_mem_total_map
    (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) x q
  rw [hx] at hbox hp
  obtain ⟨e₀, e₁, e₂, e₃⟩ := intervals_circleFamily c q.1.2
  obtain ⟨x', t, h, ht', he⟩ := mem_total_circleFamily.1
    (BordismFamily.mem_total_of_mem_part _ hp)
  have hb := mem_box_iff.1 hbox
  simp only [IntervalGrid.reindex, IntervalFamily.reindex, Canon.TopologicalSimplex.map_id] at hb
  have ht : q.1.1.2 0 = t := by rw [he]; rfl
  have hcx := hc q.1.2
  rw [he] at h0
  simp [planePoint, wallCoord] at h0
  fin_cases i
  · have hb' : t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ht ▸ (e₀ ▸ e₁ ▸ hb)
    nlinarith [hb'.1, hb'.2, hcx.1, hcx.2]
  · have hb' : t ∈ Ioo (2 : ℝ) 3 := ht ▸ (e₂ ▸ e₃ ▸ hb)
    nlinarith [hb'.1]

/-- The ends of the moved elbow are off the wall. -/
theorem mem_inBothHalves_elbowEnds (i : Fin 2) :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem
      (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).app (op ⦋0⦌) elbowMoved).1 :=
  mem_inBothHalves_circleEnds elbowMoved (ContinuousMap.const _ (3 / 5))
    (fun _ ↦ ⟨by norm_num, le_rfl⟩) rfl i

/-- The leg labelled zero is off the wall. -/
theorem mem_inBothHalves_fallingLeg :
    (slicedWallSubOn (InBothHalves (k := 0))).Mem
      (((slicedWallSubOn (InWallHalf (k := 0) 1)).toDiagram.map
        (labelsIndex (SegalGamma.segalMorphism 2 0) 1)).app (op ⦋0⦌) elbowLegs).1 := by
  refine mem_inBothHalves_of_ne (Subtype.coe_prop _) fun q h0 ↦ ?_
  obtain ⟨-, (j : Fin 2), β, hβ, hp⟩ := exists_of_mem_total_map
    (labelsIndex (SegalGamma.segalMorphism 2 0) 1) elbowLegs q
  obtain ⟨hu, hx⟩ := (elbowGraphs.mem_part_member _).1 hp
  have hpos := circleRoot_pos (elbowGraphs.span_subset _ _ hu)
  obtain rfl : j = 0 := by
    rw [Bridge.toCanonGamma_map_segalMorphism] at hβ
    by_contra hne
    exact Option.some_ne_none β (hβ.symm.trans (if_neg hne))
  have h0' : 3 / 5 + legSide 0 * circleRoot (q.1.1.2 0) = 0 := by
    have := h0
    rwa [wallCoord, hx, Pi.single_eq_same] at this
  simp [legSide] at h0'
  linarith

/-- The falling leg off the wall. -/
def fallingLeg : ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
  ⟨_, mem_inBothHalves_fallingLeg⟩

/-- The piece above the cut, off the wall. -/
def elbowTop : ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
  ⟨_, mem_inBothHalves_elbowTop⟩

/-- The points where the legs meet the piece above the cut. -/
def elbowPoints (i : Fin 2) :
    ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 2 0)) _⦋0⦌ :=
  ⟨_, mem_inBothHalves_elbowLegEnds i⟩

end Faces

end CobordismProgram.Walls
