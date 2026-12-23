import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetraction
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisTranslate
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarBlow
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarCollar
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPart

/-!
# Models with data along the axis across the wall

A model of a birth is across the wall when the last vector of its frame is across the axis, in the
kernel of the rows, positive for the form and orthogonal to the others, its first position is the
normalised pairing with this vector, its other positions do not change along it, and on the wall
the shear keeps the first position.  Then its families have a standard collar and their fold on
the wall.  Pullbacks, the retraction onto the birth time and the moves along the axis keep models
across the wall.

## Main definitions

* `CobordismProgram.Transfer.wallVector A z`, `wallNorm A z`: the collar direction and its length.
* `CobordismProgram.Transfer.IsWallAxis p A`: the models across the wall.

## Main results

* `CobordismProgram.Transfer.IsWallAxis.hasCollar_family`, `foldOnWall_family`.
* `CobordismProgram.Transfer.IsWallAxis.comap`, `retraction`, `translate`: what keeps them.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral (labelType CriticalData)
open CobordismGeneral.Generation (Coord AxisModel IsAxisBirth axisRows axisPatches axisLine)
open CobordismProgram.Collar (HasCollar collarVec)
open scoped ContDiff Topology unitInterval

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {j m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- The last vector of the frame of a model. -/
abbrev wallVector (A : AxisModel P k m) (z : ℝ × P) : Coord (j + 2) :=
  A.frame z (Fin.last (j + 1))

/-- Its length for the form. -/
abbrev wallNorm (A : AxisModel P k m) (z : ℝ × P) : ℝ :=
  √(A.form z (wallVector A z) (wallVector A z))

/-- **A model across the wall.** -/
structure IsWallAxis (p : Fin (j + 2)) (A : AxisModel P k m) : Prop where
  /-- The vector is across the axis. -/
  cross : ∀ z, wallVector A z p = 0
  /-- The rows do not see it. -/
  rows : ∀ z, axisRows p (wallVector A z) = 0
  /-- It is positive. -/
  pos : ∀ z, 0 < A.form z (wallVector A z) (wallVector A z)
  /-- It is orthogonal to the others. -/
  split : ∀ (z : ℝ × P) (i : Fin (j + 1)), A.form z (wallVector A z) (A.frame z i.castSucc) = 0
  /-- The first position is the pairing with it. -/
  head : ∀ q : Coord (j + 2) × P, headCoord A.size (A.place q) =
    A.form (q.1 p, q.2) q.1 (wallVector A (q.1 p, q.2)) / wallNorm A (q.1 p, q.2)
  /-- The other positions do not change along it. -/
  collar : ∀ q : Coord (j + 2) × P,
    tailCoords A.size (fibreDeriv A.place q (wallVector A (q.1 p, q.2))) = 0
  /-- On the wall the shear keeps the first position. -/
  shear : ∀ q : Coord (j + 2) × P, headCoord A.size (A.place q) = 0 →
    headCoord A.size (fibreDeriv A.place q (Pi.single p 1 + A.tilt q)) = 0

/-- A position with first slot `c` and no others, in `ℝ^∞`. -/
theorem inclLinear_fst_eq_single {n N : ℕ} {x : Fin N → ℝ} {t : Coord (n + 2)} {c : ℝ}
    (h₀ : headCoord N x = c) (h₁ : tailCoords N x = 0) :
    (inclLinear (n + 2) N (x, t)).1 = Pi.single 0 c := by
  refine funext fun i ↦ ?_
  rcases i with _ | i
  · rw [← headCoord_eq x t, h₀, Pi.single_eq_same]
  · rw [← inclLinear_tailCoords x t i, h₁, Pi.single_eq_of_ne (Nat.succ_ne_zero i)]
    rw [CobordismGeneral.Sites.inclLinear_fst]
    split_ifs <;> rfl

namespace IsWallAxis

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (hw : IsWallAxis p A)
  (h : IsAxisBirth p Q A)
include hw

/-- The length is positive. -/
theorem norm_pos (z : ℝ × P) : 0 < wallNorm A z :=
  Real.sqrt_pos.2 (hw.pos z)

include h

omit hw in
/-- The form does not see the axis. -/
theorem form_axis (z : ℝ × P) (c : ℝ) : A.form z (Pi.single p c) = 0 :=
  h.kernel z _ fun i hi ↦ by simp [h.coords_eq, hi]

/-- Across the axis the first position changes by the pairing. -/
theorem head_fibreDeriv (q : Coord (j + 2) × P) {v : Coord (j + 2)} (hv : v p = 0) :
    headCoord A.size (fibreDeriv A.place q v) =
      A.form (q.1 p, q.2) v (wallVector A (q.1 p, q.2)) / wallNorm A (q.1 p, q.2) := by
  obtain ⟨u, s⟩ := q
  have hd := ((headCoord A.size).hasFDerivAt.comp u
    (h.smooth_place.hasFDerivAt (q := (u, s)) trivial))
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) (CobordismGeneral.Sites.hasDerivAt_add_smul u v 0)
    (by simp)).unique ?_
  have hp : ∀ t : ℝ, (u + t • v) p = u p := fun t ↦ by simp [hv]
  simp only [Function.comp_def, hw.head, hp, map_add, map_smul, _root_.add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, add_div]
  simpa [mul_div_assoc] using ((hasDerivAt_id (0 : ℝ)).mul_const
    (A.form (u p, s) v (wallVector A (u p, s)) / wallNorm A (u p, s))).const_add
      (A.form (u p, s) u (wallVector A (u p, s)) / wallNorm A (u p, s))

/-- Along the last vector the first position changes by its length. -/
theorem head_fibreDeriv_vector (q : Coord (j + 2) × P) :
    headCoord A.size (fibreDeriv A.place q (wallVector A (q.1 p, q.2))) =
      wallNorm A (q.1 p, q.2) := by
  rw [hw.head_fibreDeriv h q (hw.cross _)]
  exact Real.div_sqrt

/-- On the wall the other sheared vectors keep the first position. -/
theorem head_fibreDeriv_frame {q : Coord (j + 2) × P} (hq : headCoord A.size (A.place q) = 0)
    (i : Fin (j + 1)) :
    headCoord A.size (fibreDeriv A.place q (A.tiltedFrame p q i.castSucc)) = 0 := by
  set v := A.frame (q.1 p, q.2) i.castSucc with hv
  have e : A.tiltedFrame p q i.castSucc =
      (v - Pi.single p (v p)) + v p • (Pi.single p 1 + A.tilt q) := by
    simp only [AxisModel.tiltedFrame, h.coords_eq, ContinuousLinearMap.id_apply, h.axisTime_eq,
      smul_add, ← Pi.single_smul', smul_eq_mul, mul_one, ← hv]
    abel
  rw [e, map_add, map_add, map_smul, map_smul, hw.shear q hq, smul_zero, add_zero,
    hw.head_fibreDeriv h q (by simp), map_sub, _root_.sub_apply, form_axis h, h.symm,
    hw.split, _root_.zero_apply, sub_zero, zero_div]

omit h in
/-- The times along the last vector. -/
theorem fibreDeriv_times_vector (h : IsAxisBirth p Q A) (q : Coord (j + 2) × P) :
    fibreDeriv (fun q ↦ A.axisTimes p q) q (wallVector A (q.1 p, q.2)) =
      Pi.single (Fin.last (j + 1))
          (2 * wallNorm A (q.1 p, q.2) * headCoord A.size (A.place q)) := by
  rw [h.fibreDeriv_axisTimes_across q (by simpa [h.coords_eq] using hw.cross _), h.coords_eq,
    ContinuousLinearMap.id_apply, hw.rows, h.axisTime_eq, hw.head]
  refine funext fun r ↦ ?_
  cases r using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Pi.single_eq_same, mul_assoc, mul_div_cancel₀ _ (hw.norm_pos _).ne']
  | cast r => simp [(Fin.castSucc_lt_last r).ne]

/-! ### The families -/

variable [CompactSpace P] [T2Space P] {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

omit hw in
/-- A point of the family, in the coordinates of the model. -/
theorem exists_coords (x : (h.family g).family.total) :
    ∃ u : Coord (j + 2), (u, g x.1.2) ∈ (axisPatches p A).dom 0 ∧
      inclPoint A.size ((A.place (u, g x.1.2), A.axisTimes p (u, g x.1.2)), x.1.2) = x.1 := by
  have hx : x.1 ∈ (fun q : Coord (j + 2) × Canon.TopologicalSimplex a.len ↦
      inclPoint A.size ((A.place (q.1, g q.2), A.axisTimes p (q.1, g q.2)), q.2)) ''
        {q | (q.1, g q.2) ∈ (axisPatches p A).dom 0} := by
    rw [(h.isPatchOf_family g).image_eq]
    exact ⟨mem_univ _, x.2⟩
  obtain ⟨⟨u, s⟩, hu, he⟩ := hx
  have hs : s = x.1.2 := by
    rw [← he]
    simp [inclPoint_eq]
  subst hs
  exact ⟨u, hu, he⟩

omit hw in
/-- The frame there. -/
theorem value_family (x : (h.family g).family.total) {u : Coord (j + 2)}
    (hu : (u, g x.1.2) ∈ (axisPatches p A).dom 0)
    (he : inclPoint A.size ((A.place (u, g x.1.2), A.axisTimes p (u, g x.1.2)), x.1.2) = x.1)
    (i : Fin (j + 2)) :
    (value (h.family g) x).1 i = inclLinear (j + 2) A.size
      (fibreDeriv A.place (u, g x.1.2) (A.tiltedFrame p (u, g x.1.2) i),
        fibreDeriv (fun q ↦ A.axisTimes p q) (u, g x.1.2)
          (A.tiltedFrame p (u, g x.1.2) i)) := by
  have he' : (axisPatches p A).point 0 (u, g x.1.2) = x.1.1 := by
    conv_rhs => rw [← he]
    simp only [inclPoint_eq]
    rfl
  refine (congrFun (congrArg Prod.fst (CobordismGeneral.Sites.value_labelled h.isPlaced
    (tag := fun _ q ↦ A.label (A.axisTime p q, q.2))
    (fun _ ↦ (h.continuous_label.comp
      ((continuousOn_univ.1 (A.isSmoothAlongFibres_axisTime p).continuousOn).prodMk
        continuous_snd)).continuousOn) g x (i := 0) hu he')) i).trans ?_
  rw [h.deriv_axisPatches]
  rfl

/-- **The families have a standard collar.** -/
theorem hasCollar_family : HasCollar (h.family g) := by
  have hfst : ∀ (x : (h.family g).family.total) (u : Coord (j + 2)),
      inclPoint A.size ((A.place (u, g x.1.2), A.axisTimes p (u, g x.1.2)), x.1.2) = x.1 →
        x.1.1.1 0 = headCoord A.size (A.place (u, g x.1.2)) := fun x u he ↦ by
    rw [← he]
    simp [inclPoint_eq, headCoord_eq _ (A.axisTimes p (u, g x.1.2))]
  refine hasCollar_of_tangent (h.isPatchOf_family g) (fun x _ ↦ Eventually.of_forall fun z hz ↦ ?_)
    (fun x hx i ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨u, hu, he⟩ := exists_coords h g ⟨z, hz⟩
    have h0 := hfst ⟨z, hz⟩ u he
    set q : Coord (j + 2) × P := (u, g z.2) with hq
    dsimp only at he h0
    rw [← he, (h.isPatchOf_family g).verticalTangent_eq (q := (u, z.2)) hu,
      CobordismGeneral.Generation.IsAxisBirth.fibreDeriv_points g]
    refine ⟨_, ⟨(wallNorm A (u p, g z.2))⁻¹ • wallVector A (u p, g z.2), rfl⟩, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, h.deriv_axisPatches,
      ContinuousLinearMap.prod_apply, map_smul, map_smul, hw.fibreDeriv_times_vector h]
    refine Prod.ext (inclLinear_fst_eq_single ?_ ?_) ?_
    · rw [map_smul, hw.head_fibreDeriv_vector h, smul_eq_mul,
        inv_mul_cancel₀ (hw.norm_pos _).ne']
    · rw [map_smul, hw.collar, smul_zero]
    · change (wallNorm A (u p, g z.2))⁻¹ • (Pi.single (Fin.last (j + 1)) _ : Coord (j + 2)) =
        Pi.single (Fin.last (j + 1)) _
      rw [← Pi.single_smul']
      refine congrArg _ ?_
      rw [smul_eq_mul, inclPoint_eq, ← headCoord_eq]
      have := hw.norm_pos (u p, g z.2)
      field_simp
      simp [hq]
  · obtain ⟨u, hu, he⟩ := exists_coords h g x
    rw [hfst x u he] at hx
    rw [value_family h g x hu he, ← headCoord_eq]
    exact hw.head_fibreDeriv_frame h hx i
  · obtain ⟨u, hu, he⟩ := exists_coords h g x
    rw [hfst x u he] at hx
    refine ⟨wallNorm A (u p, g x.1.2), hw.norm_pos _, ?_⟩
    have e : A.tiltedFrame p (u, g x.1.2) (Fin.last (j + 1)) = wallVector A (u p, g x.1.2) := by
      simp [AxisModel.tiltedFrame, h.coords_eq, h.axisTime_eq, hw.cross]
    rw [value_family h g x hu he, e, hw.fibreDeriv_times_vector h]
    refine Prod.ext (inclLinear_fst_eq_single (hw.head_fibreDeriv_vector h _) (hw.collar _)) ?_
    rw [hx, mul_zero, Pi.single_zero]
    rfl

/-- **The families have their fold on the wall.** -/
theorem foldOnWall_family : FoldOnWall (h.family g) := by
  refine (foldOnWall_iff (h.birthChart g)).2 fun s X _ ↦ ?_
  simp only [CobordismGeneral.Generation.BirthChart.axisPoint, IsAxisBirth.birthChart, inclPoint_eq]
  rw [← headCoord_eq, hw.head]
  simp [axisLine, form_axis h]

end IsWallAxis

/-! ### What keeps models across the wall -/

namespace IsWallAxis

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (hw : IsWallAxis p A)
include hw

/-- Pullbacks are across the wall. -/
theorem comap (φ : C(P', P)) : IsWallAxis p (A.comap φ) where
  cross z := hw.cross (z.1, φ z.2)
  rows z := hw.rows (z.1, φ z.2)
  pos z := hw.pos (z.1, φ z.2)
  split z := hw.split (z.1, φ z.2)
  head q := hw.head (q.1, φ q.2)
  collar q := hw.collar (q.1, φ q.2)
  shear q := hw.shear (q.1, φ q.2)

/-- **The retraction onto the birth time is across the wall.** -/
theorem retraction (h : IsAxisBirth p Q A) : IsWallAxis p h.retraction := by
  have hmp : ∀ q : Coord (j + 2) × P × I, h.movedPoint q p = h.movedTime (q.1 p, q.2) := fun q ↦ by
    simp [IsAxisBirth.movedPoint]
  have hD : ∀ (q : Coord (j + 2) × P × I) (v : Coord (j + 2)),
      fibreDeriv h.retraction.place q v = fibreDeriv A.place (h.movedPoint q, q.2.1)
        (v - ((q.2.2 : ℝ) * v p) • Pi.single p 1) := by
    rintro ⟨u, w⟩ v
    have hm : HasFDerivAt (fun x ↦ h.movedPoint (x, w))
        (ContinuousLinearMap.id ℝ (Coord (j + 2)) -
          ((w.2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 2) ↦ ℝ)
            p).smulRight (Pi.single p 1 : Coord (j + 2))) u := by
      have e : (fun x ↦ h.movedPoint (x, w)) = fun x ↦
          x + ((w.2 : ℝ) * h.birthTime w.1 - (w.2 : ℝ) * x p) • Pi.single p 1 := funext fun x ↦ by
        simp only [IsAxisBirth.movedPoint, IsAxisBirth.movedTime]
        congr 2
        ring
      rw [e]
      refine ((hasFDerivAt_id u).add ((((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt (x := u)).const_mul (w.2 : ℝ)).const_sub
          ((w.2 : ℝ) * h.birthTime w.1) |>.smul_const (Pi.single p 1 : Coord (j + 2)))).congr_fderiv
            ?_
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [sub_eq_add_neg]
    refine (DFunLike.congr_fun ((h.smooth_place.hasFDerivAt
      (q := (h.movedPoint (u, w), w.1)) trivial).comp u hm).fderiv v).trans ?_
    simp [map_sub]
  refine ⟨fun z ↦ hw.cross (h.movedTime z, z.2.1), fun z ↦ hw.rows (h.movedTime z, z.2.1),
    fun z ↦ hw.pos (h.movedTime z, z.2.1), fun z ↦ hw.split (h.movedTime z, z.2.1),
    fun q ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · refine (hw.head (h.movedPoint q, q.2.1)).trans ?_
    dsimp only
    rw [hmp]
    congr 1
    rw [IsAxisBirth.movedPoint, map_add, _root_.add_apply, map_smul, _root_.smul_apply,
      form_axis h, _root_.zero_apply, smul_zero, add_zero]
    rfl
  · rw [hD]
    have h0 : wallVector h.retraction (q.1 p, q.2) p = 0 :=
      hw.cross (h.movedTime (q.1 p, q.2), q.2.1)
    rw [h0, mul_zero, zero_smul, sub_zero]
    have := hw.collar (h.movedPoint q, q.2.1)
    dsimp only at this
    rw [hmp] at this
    exact this
  · have ht : A.tilt (h.movedPoint q, q.2.1) p = 0 := by
      simpa [h.coords_eq] using h.tilt_cross (h.movedPoint q, q.2.1)
    rw [hD]
    have e : (Pi.single p 1 + h.retraction.tilt q : Coord (j + 2)) -
        ((q.2.2 : ℝ) * (Pi.single p 1 + h.retraction.tilt q : Coord (j + 2)) p) • Pi.single p 1 =
        (1 - q.2.2 : ℝ) • (Pi.single p 1 + A.tilt (h.movedPoint q, q.2.1)) := by
      have : h.retraction.tilt q = (1 - q.2.2 : ℝ) • A.tilt (h.movedPoint q, q.2.1) := rfl
      rw [this, Pi.add_apply, Pi.single_eq_same, Pi.smul_apply, ht, smul_zero, add_zero, mul_one]
      module
    rw [e, map_smul]
    exact ((headCoord A.size).map_smul _ _).trans
      ((congrArg _ (hw.shear (h.movedPoint q, q.2.1) hq)).trans (smul_zero _))

/-- **A move along the axis keeps models across the wall.** -/
theorem translate (h : IsAxisBirth p Q A) (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) :
    IsWallAxis p (A.translate p c a) := by
  have hp : ∀ q : Coord (j + 2) × P,
      (q.1 + Pi.single p (c q.2) : Coord (j + 2)) p = q.1 p + c q.2 := fun q ↦ by
    simp
  have hD : ∀ q : Coord (j + 2) × P, fibreDeriv (A.translate p c a).place q =
      fibreDeriv A.place (q.1 + Pi.single p (c q.2), q.2) := fun q ↦
    fderiv_comp_add_right (𝕜 := ℝ) (f := fun y ↦ A.place (y, q.2)) (x := q.1)
      (Pi.single p (c q.2) : Coord (j + 2))
  refine ⟨fun z ↦ hw.cross (z.1 + c z.2, z.2), fun z ↦ hw.rows (z.1 + c z.2, z.2),
    fun z ↦ hw.pos (z.1 + c z.2, z.2), fun z ↦ hw.split (z.1 + c z.2, z.2),
    fun q ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · refine (hw.head (q.1 + Pi.single p (c q.2), q.2)).trans ?_
    dsimp only
    rw [hp, map_add, _root_.add_apply, form_axis h, _root_.zero_apply, add_zero]
    rfl
  · rw [hD]
    have := hw.collar (q.1 + Pi.single p (c q.2), q.2)
    dsimp only at this
    rw [hp] at this
    exact this
  · rw [hD]
    have := hw.shear ((q.1 + Pi.single p (c q.2) : Coord (j + 2)), q.2)
    exact this hq

/-- So does the deformation to it. -/
theorem translation (h : IsAxisBirth p Q A) (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) :
    IsWallAxis p (A.translation p c a) :=
  (hw.comap _).translate (h.comap _) _ _

end IsWallAxis

end CobordismProgram.Transfer
