import Canon.HigherFusion.Ribbon.Tube
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The tube of one full turn

The cell of one point has the gap square `(-1, 1)²` in the first two directions and one interval
in the last.  Over the simplex `[0, 1]` of parameters the square can be turned once around its
centre: a tube from the constant family of this cell to the cell, which is the identity at both
ends.  Taking preimages under it turns every configuration in the square, and every framing,
once counterclockwise, so it gives the twist of a ribbon category.

The square is turned through its diffeomorphism with the plane given by `tan (π u / 2)` in each
coordinate, so the turn fixes the centre and its derivative there is the rotation.

## Main definitions

* `HigherFusion.squareCell l`: the cell of one point, constant over the `l`-simplex.
* `HigherFusion.fullTurn`: the tube of one full turn.
-/

open scoped ContDiff Matrix Real

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- The cell of one point, constant over the extended `l`-simplex: two standard intervals in each
of the first two directions and one in the last. -/
def squareCell (l : ℕ) : Cell :=
  ⟨l, ![1, 1, 0], fun _ => HigherTangle.standardIntervals _ l, fun _ _ _ h _ =>
    (Cell.standard ![1, 1, 0]).separated _ h (ExtSimplex.vertex 0)⟩

/-- Over the point it is the standard cell. -/
theorem squareCell_zero : squareCell 0 = Cell.standard ![1, 1, 0] :=
  rfl

/-- In either of the first two directions the box without the intervals is the gap `(-1, 1)`. -/
theorem mem_gap_iff (u : ℝ) :
    ((-3 < u ∧ u < 3) ∧ ¬(-3 ≤ u ∧ u ≤ -1) ∧ ¬(1 ≤ u ∧ u ≤ 3)) ↔ u ∈ Set.Ioo (-1 : ℝ) 1 := by
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    constructor
    · by_contra k; exact c ⟨a.le, not_lt.1 k⟩
    · by_contra k; exact d ⟨not_lt.1 k, b.le⟩
  · rintro ⟨a, b⟩
    exact ⟨⟨by linarith, by linarith⟩, fun h => absurd h.2 (not_le.2 a),
      fun h => absurd h.1 (not_le.2 b)⟩

/-- The box of the cell of one point. -/
theorem mem_box_squareCell {l : ℕ} {x : SpacePoint l} :
    x ∈ boxFamily (squareCell l).I ↔
      x.1 0 ∈ Set.Ioo (-3 : ℝ) 3 ∧ x.1 1 ∈ Set.Ioo (-3 : ℝ) 3 ∧
        x.1 2 ∈ Set.Ioo (-3 : ℝ) (-1) := by
  have e : ∀ i, x ∈ {y : SpacePoint l | 4 * ((0 : ℕ) : ℝ) - 3 < y.1 i ∧
      y.1 i < 4 * ((![1, 1, 0] i : ℕ) : ℝ) - 1} ↔
      (HigherTangle.standardIntervals (![1, 1, 0] i) l).a 0 x.2 < x.1 i ∧
        x.1 i < (HigherTangle.standardIntervals (![1, 1, 0] i) l).b (Fin.last _) x.2 :=
    fun i => Iff.rfl
  change (∀ i, _) ↔ _
  refine Iff.trans (forall_congr' fun i => (e i).symm) ?_
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Set.mem_Ioo]
  norm_num [show (![1, 1, 0] : Fin 3 → ℕ) 2 = 0 from rfl]

/-- Two intervals meet a line in `[-3, -1]` and `[1, 3]`. -/
theorem exists_standardIntervals_one {l : ℕ} (u : ℝ) (s : ExtSimplex l) :
    (∃ j, (HigherTangle.standardIntervals 1 l).a j s ≤ u ∧
        u ≤ (HigherTangle.standardIntervals 1 l).b j s) ↔
      (-3 ≤ u ∧ u ≤ -1) ∨ (1 ≤ u ∧ u ≤ 3) := by
  rw [Fin.exists_fin_two]
  norm_num [HigherTangle.standardIntervals]

/-- The strand region of the cell of one point is the open square `(-1, 1)²` times the open
interval of the last direction. -/
theorem mem_tubeSpace_squareCell {l : ℕ} {x : SpacePoint l} :
    x ∈ (squareCell l).tubeSpace ↔
      x.1 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.1 1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.1 2 ∈ Set.Ioo (-3 : ℝ) (-1) := by
  have e0 : (squareCell l).InSlab 0 x ↔ _ := exists_standardIntervals_one (x.1 0) x.2
  have e1 : (squareCell l).InSlab 1 x ↔ _ := exists_standardIntervals_one (x.1 1) x.2
  rw [← mem_gap_iff (x.1 0), ← mem_gap_iff (x.1 1)]
  refine ⟨fun h => ?_, fun h => ⟨mem_box_squareCell.2 ⟨h.1.1, h.2.1.1, h.2.2⟩, ?_, ?_⟩⟩
  · obtain ⟨hb, h0, h1⟩ := h
    obtain ⟨b0, b1, b2⟩ := mem_box_squareCell.1 hb
    rw [e0, not_or] at h0
    rw [e1, not_or] at h1
    exact ⟨⟨b0, h0⟩, ⟨b1, h1⟩, b2⟩
  · rw [e0, not_or]
    exact h.1.2
  · rw [e1, not_or]
    exact h.2.1.2

/-- The coordinate of the plane of a coordinate of the square. -/
def squareToPlane (u : ℝ) : ℝ :=
  Real.tan (π / 2 * u)

/-- The coordinate of the square of a coordinate of the plane. -/
def planeToSquare (v : ℝ) : ℝ :=
  2 / π * Real.arctan v

/-- The derivative of the coordinate of the square at a coordinate of the plane. -/
def planeToSquareDeriv (v : ℝ) : ℝ :=
  2 / π * (1 / (1 + v ^ 2))

/-- The derivative of the coordinate of the plane at a coordinate of the square. -/
def squareToPlaneDeriv (u : ℝ) : ℝ :=
  π / 2 * (1 / Real.cos (π / 2 * u) ^ 2)

/-- The cosine is positive over the square. -/
theorem cos_pos_of_mem_square {u : ℝ} (h : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < Real.cos (π / 2 * u) :=
  Real.cos_pos_of_mem_Ioo ⟨by nlinarith [h.1, Real.pi_pos], by nlinarith [h.2, Real.pi_pos]⟩

/-- Coordinates of the plane land in the square. -/
theorem planeToSquare_mem (v : ℝ) : planeToSquare v ∈ Set.Ioo (-1 : ℝ) 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan v
  have h2 := Real.arctan_lt_pi_div_two v
  have hp := Real.pi_pos
  unfold planeToSquare
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hp]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hp]; linarith

/-- The two changes of coordinate are inverse on the square. -/
theorem planeToSquare_squareToPlane {u : ℝ} (h : u ∈ Set.Ioo (-1 : ℝ) 1) :
    planeToSquare (squareToPlane u) = u := by
  unfold planeToSquare squareToPlane
  rw [Real.arctan_tan (by nlinarith [h.1, Real.pi_pos]) (by nlinarith [h.2, Real.pi_pos])]
  field_simp

/-- The two changes of coordinate are inverse on the plane. -/
theorem squareToPlane_planeToSquare (v : ℝ) : squareToPlane (planeToSquare v) = v := by
  unfold planeToSquare squareToPlane
  rw [show π / 2 * (2 / π * Real.arctan v) = Real.arctan v by field_simp, Real.tan_arctan]

/-- The derivative of the coordinate of the square is positive. -/
theorem planeToSquareDeriv_pos (v : ℝ) : 0 < planeToSquareDeriv v := by
  unfold planeToSquareDeriv
  positivity

/-- The derivative of the coordinate of the plane is positive on the square. -/
theorem squareToPlaneDeriv_pos {u : ℝ} (h : u ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < squareToPlaneDeriv u := by
  have := cos_pos_of_mem_square h
  unfold squareToPlaneDeriv
  positivity

/-- The angle by which the plane coordinates are turned at a parameter: no turn at the vertex
`0`, minus one turn at the vertex `1`. -/
def turnAngle (s : ExtSimplex 1) : ℝ :=
  -(2 * π * s.1 1)

/-- The two plane coordinates of a point of the square after the turn at a parameter. -/
def turnedPlane (x : Fin 3 → ℝ) (α : ℝ) : Fin 2 → ℝ :=
  ![Real.cos α * squareToPlane (x 0) - Real.sin α * squareToPlane (x 1),
    Real.sin α * squareToPlane (x 0) + Real.cos α * squareToPlane (x 1)]

/-- The turn of the square by an angle, in the coordinates of space. -/
def turnSquare (x : Fin 3 → ℝ) (α : ℝ) : Fin 3 → ℝ :=
  ![planeToSquare (turnedPlane x α 0), planeToSquare (turnedPlane x α 1), x 2]

/-- The derivative of the turn of the square, as a matrix. -/
def turnMatrix (x : Fin 3 → ℝ) (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![planeToSquareDeriv (turnedPlane x α 0) * Real.cos α * squareToPlaneDeriv (x 0),
      -(planeToSquareDeriv (turnedPlane x α 0) * Real.sin α * squareToPlaneDeriv (x 1)), 0;
    planeToSquareDeriv (turnedPlane x α 1) * Real.sin α * squareToPlaneDeriv (x 0),
      planeToSquareDeriv (turnedPlane x α 1) * Real.cos α * squareToPlaneDeriv (x 1), 0;
    0, 0, 1]

/-- The determinant of the derivative of the turn is positive on the square. -/
theorem det_turnMatrix_pos {x : Fin 3 → ℝ} (h0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (h1 : x 1 ∈ Set.Ioo (-1 : ℝ) 1) (α : ℝ) : 0 < (turnMatrix x α).det := by
  have e : (turnMatrix x α).det = planeToSquareDeriv (turnedPlane x α 0) *
      planeToSquareDeriv (turnedPlane x α 1) *
        (squareToPlaneDeriv (x 0) * squareToPlaneDeriv (x 1)) := by
    rw [Matrix.det_fin_three]
    simp [turnMatrix]
    linear_combination planeToSquareDeriv (turnedPlane x α 0) *
      planeToSquareDeriv (turnedPlane x α 1) *
        (squareToPlaneDeriv (x 0) * squareToPlaneDeriv (x 1)) * Real.sin_sq_add_cos_sq α
  rw [e]
  exact mul_pos (mul_pos (planeToSquareDeriv_pos _) (planeToSquareDeriv_pos _))
    (mul_pos (squareToPlaneDeriv_pos h0) (squareToPlaneDeriv_pos h1))

/-- At the centre the derivative of the turn is the rotation. -/
theorem turnMatrix_centre {x : Fin 3 → ℝ} (h0 : x 0 = 0) (h1 : x 1 = 0) (α : ℝ) :
    turnMatrix x α = !![Real.cos α, -Real.sin α, 0; Real.sin α, Real.cos α, 0; 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMatrix, turnedPlane, squareToPlane, planeToSquareDeriv, squareToPlaneDeriv, h0,
      h1] <;> field_simp

/-- The turn of the square has the stated derivative. -/
theorem hasFDerivAt_turnSquare {x : Fin 3 → ℝ} (h0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (h1 : x 1 ∈ Set.Ioo (-1 : ℝ) 1) (α : ℝ) :
    HasFDerivAt (fun y => turnSquare y α)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (turnMatrix x α))) x := by
  have hS : ∀ i : Fin 3, x i ∈ Set.Ioo (-1 : ℝ) 1 → HasFDerivAt (fun y => squareToPlane (y i))
      (squareToPlaneDeriv (x i) • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
    intro i hi
    have h := (Real.hasDerivAt_tan (cos_pos_of_mem_square hi).ne').comp (x i)
      ((hasDerivAt_id (x i)).const_mul (π / 2))
    have h' : HasDerivAt squareToPlane (squareToPlaneDeriv (x i)) (x i) := by
      refine h.congr_deriv ?_
      unfold squareToPlaneDeriv
      ring
    exact HasDerivAt.comp_hasFDerivAt (h₂ := squareToPlane) (f := fun y : Fin 3 → ℝ => y i) x h'
      (hasFDerivAt_apply i x)
  have hT : ∀ v : ℝ, HasDerivAt planeToSquare (planeToSquareDeriv v) v := fun v =>
    (Real.hasDerivAt_arctan v).const_mul _
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((hT _).comp_hasFDerivAt x (((hS 0 h0).const_mul (Real.cos α)).sub
      ((hS 1 h1).const_mul (Real.sin α)))).congr_fderiv ?_
    ext v
    simp [turnMatrix, turnedPlane, dotProduct, Fin.sum_univ_three]
    ring
  · refine ((hT _).comp_hasFDerivAt x (((hS 0 h0).const_mul (Real.sin α)).add
      ((hS 1 h1).const_mul (Real.cos α)))).congr_fderiv ?_
    ext v
    simp [turnMatrix, turnedPlane, dotProduct, Fin.sum_univ_three]
    ring
  · refine (hasFDerivAt_apply (2 : Fin 3) x).congr_fderiv ?_
    ext v
    simp [turnMatrix, dotProduct, Fin.sum_univ_three]

/-- Turning by an angle and then by another is turning by their sum. -/
theorem turnSquare_turnSquare (x : Fin 3 → ℝ) (α β : ℝ) :
    turnSquare (turnSquare x α) β = turnSquare x (β + α) := by
  ext i
  fin_cases i <;>
    simp [turnSquare, turnedPlane, squareToPlane_planeToSquare, Real.cos_add, Real.sin_add] <;>
    ring_nf

/-- Turning by the angle zero fixes the square. -/
theorem turnSquare_zero {x : Fin 3 → ℝ} (h0 : x 0 ∈ Set.Ioo (-1 : ℝ) 1)
    (h1 : x 1 ∈ Set.Ioo (-1 : ℝ) 1) : turnSquare x 0 = x := by
  ext i
  fin_cases i <;> simp [turnSquare, turnedPlane, planeToSquare_squareToPlane, h0, h1]

/-- A turn keeps the strand region. -/
theorem turnSquare_mem {l m : ℕ} {x : SpacePoint l} (hx : x ∈ (squareCell l).tubeSpace)
    (s : ExtSimplex m) (α : ℝ) : (turnSquare x.1 α, s) ∈ (squareCell m).tubeSpace :=
  mem_tubeSpace_squareCell.2
    ⟨planeToSquare_mem _, planeToSquare_mem _, (mem_tubeSpace_squareCell.1 hx).2.2⟩

/-- A turn is continuous on the square in the point and the angle. -/
theorem continuousOn_turnSquare :
    ContinuousOn (fun p : (Fin 3 → ℝ) × ℝ => turnSquare p.1 p.2)
      {p | p.1 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.1 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  intro p hp
  have h : ∀ i : Fin 3, p.1 i ∈ Set.Ioo (-1 : ℝ) 1 →
      ContinuousAt (fun q : (Fin 3 → ℝ) × ℝ => squareToPlane (q.1 i)) p := fun i hi =>
    (Real.continuousAt_tan.2 (cos_pos_of_mem_square hi).ne').comp_of_eq
      (by fun_prop : ContinuousAt (fun q : (Fin 3 → ℝ) × ℝ => π / 2 * q.1 i) p) rfl
  have h0 := h 0 hp.1
  have h1 := h 1 hp.2
  refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun i => ?_)
  fin_cases i <;> simp [turnSquare, turnedPlane, planeToSquare] <;> fun_prop

/-- The map of the full turn: the turn by the angle of the parameter on the strand region. -/
def fullTurnMap : SpacePoint 1 → Fin 3 → ℝ :=
  (squareCell 1).tubeSpace.indicator fun x : SpacePoint 1 => turnSquare x.1 (turnAngle x.2)

/-- On the strand region the full turn is the turn. -/
theorem fullTurnMap_of_mem {x : SpacePoint 1} (hx : x ∈ (squareCell 1).tubeSpace) :
    fullTurnMap x = turnSquare x.1 (turnAngle x.2) :=
  Set.indicator_of_mem (α := SpacePoint 1) hx (fun x : SpacePoint 1 => turnSquare x.1 (turnAngle x.2))

/-- The derivative of the full turn. -/
theorem spaceJacobian_fullTurnMap {x : SpacePoint 1} (hx : x ∈ (squareCell 1).tubeSpace) :
    spaceJacobian fullTurnMap x = turnMatrix x.1 (turnAngle x.2) := by
  obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
  have he : (fun y => fullTurnMap (y, x.2)) =ᶠ[nhds x.1] fun y => turnSquare y (turnAngle x.2) :=
    Filter.eventually_of_mem ((((squareCell 1).isOpen_tubeSpace).preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hx)
      fun y hy => fullTurnMap_of_mem hy
  rw [spaceJacobian, he.fderiv_eq, (hasFDerivAt_turnSquare h0 h1 _).fderiv]
  exact LinearMap.toMatrix'_toLin' _

/-- The angle of the turn is continuous in the parameter. -/
theorem continuous_turnAngle : Continuous turnAngle :=
  (continuous_const.mul ((continuous_apply (1 : Fin (1 + 1))).comp continuous_subtype_val)).neg

/-- The full turn is smooth on the strand region. -/
theorem contDiffOn_fullTurnMap :
    ContDiffOn ℝ ∞ (fun v => fullTurnMap (spaceRetract v))
      (spaceRetract ⁻¹' (squareCell 1).tubeSpace) := by
  have key : ContDiffOn ℝ ∞ (fun v : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) =>
      turnSquare v.1 (-(2 * π * (retractToSimplex v.2).1 1)))
      (spaceRetract ⁻¹' (squareCell 1).tubeSpace) := by
    intro v hv
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 (Set.mem_preimage.1 hv)
    have h : ∀ i : Fin 3, v.1 i ∈ Set.Ioo (-1 : ℝ) 1 → ContDiffAt ℝ ∞
        (fun w : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) => squareToPlane (w.1 i)) v := fun i hi =>
      (Real.contDiffAt_tan.2 (cos_pos_of_mem_square hi).ne').comp v
        (contDiffAt_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_fst).contDiffAt)
    have hα : ContDiffAt ℝ ∞ (fun w : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) =>
        -(2 * π * (retractToSimplex w.2).1 1)) v :=
      (contDiffAt_const.mul (((contDiff_apply ℝ ℝ (1 : Fin (1 + 1))).comp
        ((contDiff_retractToSimplex 1).comp contDiff_snd)).contDiffAt)).neg
    have hT : ∀ {g : (Fin 3 → ℝ) × (Fin (1 + 1) → ℝ) → ℝ}, ContDiffAt ℝ ∞ g v →
        ContDiffAt ℝ ∞ (fun w => planeToSquare (g w)) v := fun hg =>
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp v hg)
    refine ContDiffAt.contDiffWithinAt (contDiffAt_pi.2 fun i => ?_)
    fin_cases i
    · exact hT (((Real.contDiff_cos.contDiffAt.comp v hα).mul (h 0 h0)).sub
        ((Real.contDiff_sin.contDiffAt.comp v hα).mul (h 1 h1)))
    · exact hT (((Real.contDiff_sin.contDiffAt.comp v hα).mul (h 0 h0)).add
        ((Real.contDiff_cos.contDiffAt.comp v hα).mul (h 1 h1)))
    · exact ((contDiff_apply ℝ ℝ (2 : Fin 3)).comp contDiff_fst).contDiffAt
  exact key.congr fun v hv => fullTurnMap_of_mem hv

/-- The point of the square over the point under the full turn. -/
abbrev fullTurnPoint (x : SpacePoint 1) : SpacePoint 0 :=
  (fullTurnMap x, ExtSimplex.map (OrderHom.const (Fin 2) (0 : Fin 1)) x.2)

/-- The extended simplex of dimension zero is a point. -/
theorem extSimplex_zero_subsingleton (s t : ExtSimplex 0) : s = t := by
  refine Subtype.ext (funext fun i => ?_)
  have hs := s.2
  have ht := t.2
  have : Subsingleton (Fin (0 + 1)) := Fin.subsingleton_one
  rw [Fintype.sum_subsingleton _ i] at hs ht
  exact hs.trans ht.symm

/-- A compact part of the box maps into a compact part of the box. -/
theorem exists_compact_fullTurn {L : Set (SpacePoint 1)}
    (hL : L ⊆ boxFamily (squareCell 1).I) (hLc : IsCompact L) :
    ∃ L' ⊆ boxFamily (squareCell 0).I, IsCompact L' ∧
      ∀ x ∈ (squareCell 1).tubeSpace, x ∈ L → fullTurnPoint x ∈ L' := by
  let f : ℝ × ℝ × ℝ → SpacePoint 0 := fun p => (![p.1, p.2.1, p.2.2], ExtSimplex.vertex 0)
  have hf : Continuous f := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_const
    fin_cases i <;> simp <;> fun_prop
  refine ⟨f '' (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 ×ˢ ((fun x : SpacePoint 1 => x.1 2) '' L)), ?_,
    (isCompact_Icc.prod (isCompact_Icc.prod (hLc.image (by fun_prop)))).image hf,
    fun x hx hxL => ?_⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨ha, hb, x, hx, rfl⟩, rfl⟩
    simp only [Set.mem_Icc] at ha hb
    refine mem_box_squareCell.2 ⟨?_, ?_, (mem_box_squareCell.1 (hL hx)).2.2⟩
    · change -3 < a ∧ a < 3
      constructor <;> linarith [ha.1, ha.2]
    · change -3 < b ∧ b < 3
      constructor <;> linarith [hb.1, hb.2]
  · refine ⟨(planeToSquare (turnedPlane x.1 (turnAngle x.2) 0),
      planeToSquare (turnedPlane x.1 (turnAngle x.2) 1), x.1 2),
      ⟨Set.Ioo_subset_Icc_self (planeToSquare_mem _), Set.Ioo_subset_Icc_self (planeToSquare_mem _),
        x, hxL, rfl⟩, Prod.ext ?_ (extSimplex_zero_subsingleton _ _)⟩
    change _ = fullTurnMap x
    rw [fullTurnMap_of_mem hx]
    rfl

/-- The preimage in a compact part of the box of a compact part of the square is compact. -/
theorem isCompact_fullTurn {L : Set (SpacePoint 1)} (hLc : IsCompact L) {W : Set (SpacePoint 0)}
    (hW : W ⊆ (squareCell 0).tubeSpace) (hWc : IsCompact W) :
    IsCompact {x ∈ (squareCell 1).tubeSpace | x ∈ L ∧ fullTurnPoint x ∈ W} := by
  let back : SpacePoint 0 × ExtSimplex 1 → SpacePoint 1 := fun p =>
    (turnSquare p.1.1 (-turnAngle p.2), p.2)
  have hm : Set.MapsTo (fun p : SpacePoint 0 × ExtSimplex 1 => (p.1.1, -turnAngle p.2))
      (W ×ˢ (Prod.snd '' L)) {p | p.1 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ p.1 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
    intro p hp
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 (hW hp.1)
    exact ⟨h0, h1⟩
  have hc₀ : Continuous fun p : SpacePoint 0 × ExtSimplex 1 => (p.1.1, -turnAngle p.2) :=
    (continuous_fst.comp' continuous_fst).prodMk (continuous_turnAngle.comp' continuous_snd).neg
  have hc₁ : ContinuousOn (fun p : SpacePoint 0 × ExtSimplex 1 => turnSquare p.1.1 (-turnAngle p.2))
      (W ×ˢ (Prod.snd '' L)) :=
    ContinuousOn.comp (g := fun q : (Fin 3 → ℝ) × ℝ => turnSquare q.1 q.2)
      (f := fun p : SpacePoint 0 × ExtSimplex 1 => (p.1.1, -turnAngle p.2))
      continuousOn_turnSquare hc₀.continuousOn hm
  have hback : IsCompact (back '' (W ×ˢ (Prod.snd '' L))) :=
    (hWc.prod (hLc.image continuous_snd)).image_of_continuousOn
      (hc₁.prodMk continuous_snd.continuousOn)
  have hset : {x ∈ (squareCell 1).tubeSpace | x ∈ L ∧ fullTurnPoint x ∈ W} =
      back '' (W ×ˢ (Prod.snd '' L)) ∩ L := by
    ext x
    constructor
    · rintro ⟨hx, hxL, hxW⟩
      obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
      refine ⟨⟨(_, x.2), ⟨hxW, x, hxL, rfl⟩, Prod.ext ?_ rfl⟩, hxL⟩
      change turnSquare (fullTurnMap x) (-turnAngle x.2) = x.1
      rw [fullTurnMap_of_mem hx, turnSquare_turnSquare, neg_add_cancel, turnSquare_zero h0 h1]
    · rintro ⟨⟨⟨w, s⟩, ⟨hw, -⟩, rfl⟩, hxL⟩
      obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 (hW hw)
      have hm : back (w, s) ∈ (squareCell 1).tubeSpace := turnSquare_mem (hW hw) s _
      refine ⟨hm, hxL, ?_⟩
      convert hw using 1
      refine Prod.ext ?_ (extSimplex_zero_subsingleton _ _)
      change fullTurnMap (back (w, s)) = w.1
      rw [fullTurnMap_of_mem hm]
      change turnSquare (turnSquare w.1 (-turnAngle s)) (turnAngle s) = w.1
      rw [turnSquare_turnSquare, add_neg_cancel, turnSquare_zero h0 h1]
  exact hset ▸ hback.inter_right hLc.isClosed

/-- The full turn is a tube. -/
theorem isTubeMap_fullTurn : IsTubeMap (squareCell 1) (squareCell 0)
    (OrderHom.const (Fin 2) (0 : Fin 1)) (squareCell 1).tubeSpace fullTurnMap := by
  have hJ : ∀ x : SpacePoint 1, x ∈ (squareCell 1).tubeSpace →
      0 < (spaceJacobian fullTurnMap x).det ∧ fullTurnMap x 2 = x.1 2 ∧
        ∀ v, (spaceJacobian fullTurnMap x *ᵥ v) 2 = v 2 := fun x hx => by
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
    refine ⟨?_, ?_, fun v => ?_⟩
    · rw [spaceJacobian_fullTurnMap hx]
      exact det_turnMatrix_pos h0 h1 _
    · rw [fullTurnMap_of_mem hx]
      rfl
    · rw [spaceJacobian_fullTurnMap hx]
      simp [turnMatrix, dotProduct, Fin.sum_univ_three]
  dsimp only [IsTubeMap]
  refine ⟨(squareCell 1).isOpen_tubeSpace, subset_rfl, fun _ hx => Set.indicator_of_notMem hx _,
    fun x hx => ?_, contDiffOn_fullTurnMap, fun x hx w => ?_, fun x hx => (hJ x hx).1.le,
    fun x hx h => absurd h (hJ x hx).1.ne', fun x hx h => ?_,
    fun L hL hLc => exists_compact_fullTurn hL hLc,
    fun L _ hLc W hW hWc => isCompact_fullTurn hLc hW hWc⟩
  · rw [fullTurnMap_of_mem hx]
    exact turnSquare_mem hx _ _
  · obtain ⟨v, hv⟩ := TubeMap.exists_mulVec_eq (hJ x hx).1.ne' w
    exact ⟨v, congrFun hv 0, congrFun hv 1⟩
  · refine ⟨?_, fun v hv => ((hJ x hx).2.2 v).trans hv, fun w => ?_⟩
    · obtain ⟨j, h⟩ := h
      exact ⟨j, by
        change _ ≤ fullTurnMap x 2 ∧ fullTurnMap x 2 ≤ _
        rw [(hJ x hx).2.1]
        exact h⟩
    · obtain ⟨v, hv⟩ := TubeMap.exists_mulVec_eq (hJ x hx).1.ne' ![w 0, w 1, 0]
      exact ⟨v, ((hJ x hx).2.2 v).symm.trans (congrFun hv 2), congrFun hv 0, congrFun hv 1⟩

/-- The tube of one full turn of the square: over `[0, 1]` it turns the square by minus one turn
around its centre, so that taking preimages turns configurations and their framings once
counterclockwise, seen against the last axis, from the vertex `0` to the vertex `1`. -/
def fullTurn : squareCell 1 ⟶ squareCell 0 :=
  ⟨(OrderHom.const (Fin 2) (0 : Fin 1), (squareCell 1).tubeSpace, fullTurnMap), isTubeMap_fullTurn⟩

/-- The inclusion of the cell of one point at a vertex of the interval of parameters. -/
def squareVertexMap (v : Fin 2) : squareCell 0 ⟶ squareCell 1 :=
  TubeMap.inclusion (squareCell 0) (squareCell 1) (OrderHom.const (Fin 1) v)
    (fun _ hx => mem_box_squareCell.2 (mem_box_squareCell.1 hx))
    (fun _ _ h => h)

/-- The angle of the turn at a vertex is a whole number of turns. -/
theorem turnAngle_vertex (v : Fin 2) :
    Real.cos (turnAngle (ExtSimplex.vertex v)) = 1 ∧
      Real.sin (turnAngle (ExtSimplex.vertex v)) = 0 := by
  fin_cases v <;> simp [turnAngle, ExtSimplex.vertex]

/-- At both ends of the interval of parameters the full turn is the identity tube. -/
theorem squareVertexMap_comp_fullTurn (v : Fin 2) : squareVertexMap v ≫ fullTurn = 𝟙 (squareCell 0) := by
  have hs : ∀ s : ExtSimplex 0,
      ExtSimplex.map (OrderHom.const (Fin 1) v) s = ExtSimplex.vertex v := fun s => by
    rw [extSimplex_zero_subsingleton s (ExtSimplex.vertex 0), ExtSimplex.map_vertex]
    rfl
  have hmem : ∀ x : SpacePoint 0, x ∈ (squareCell 0).tubeSpace →
      ((x.1, ExtSimplex.map (OrderHom.const (Fin 1) v) x.2) : SpacePoint 1) ∈
        (squareCell 1).tubeSpace :=
    fun x hx => mem_tubeSpace_squareCell.2 (mem_tubeSpace_squareCell.1 hx)
  have hv : ∀ x : SpacePoint 0, x ∈ (squareCell 0).tubeSpace →
      x ∈ (squareVertexMap v).U ∧
        (squareVertexMap v).toTarget x = (x.1, ExtSimplex.map (OrderHom.const (Fin 1) v) x.2) :=
    fun x hx => by
      have h : x ∈ (squareVertexMap v).U := ⟨hx.1, hmem x hx⟩
      exact ⟨h, Prod.ext (Set.indicator_of_mem h Prod.fst) rfl⟩
  have hU : (squareVertexMap v ≫ fullTurn).U = (𝟙 (squareCell 0) : squareCell 0 ⟶ squareCell 0).U := by
    refine Eq.trans ?_ (TubeMap.id_U (squareCell 0)).symm
    ext x
    refine ⟨fun h => (squareVertexMap v).subset h.1, fun h => ⟨(hv x h).1, ?_⟩⟩
    rw [(hv x h).2]
    exact hmem x h
  refine TubeMap.ext (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _)) hU
    (funext fun x => ?_)
  by_cases hx : x ∈ (squareCell 0).tubeSpace
  · have hc : x ∈ (squareVertexMap v ≫ fullTurn).U := hU ▸ (TubeMap.id_U (squareCell 0)).symm ▸ hx
    refine (TubeMap.compMap_of_mem _ _ hc).trans ((?_ : _ = x.1).trans
      (TubeMap.id_ψ (squareCell 0) hx).symm)
    obtain ⟨h0, h1, -⟩ := mem_tubeSpace_squareCell.1 hx
    rw [(hv x hx).2]
    refine (fullTurnMap_of_mem (hmem x hx)).trans ?_
    rw [hs]
    refine Eq.trans ?_ (turnSquare_zero h0 h1)
    obtain ⟨hc1, hs1⟩ := turnAngle_vertex v
    ext i
    fin_cases i <;> simp [turnSquare, turnedPlane, hc1, hs1]
  · exact ((squareVertexMap v ≫ fullTurn).eq_zero x fun h => hx
      ((TubeMap.id_U (squareCell 0)) ▸ hU ▸ h)).trans
      ((𝟙 (squareCell 0) : TubeMap _ _).eq_zero x fun h => hx
        ((TubeMap.id_U (squareCell 0)) ▸ h)).symm

end HigherFusion

end
