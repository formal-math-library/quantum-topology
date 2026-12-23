import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionData
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisTranslate

/-!
# Naturality of the retraction of a model

The retraction commutes with pullbacks along maps of parameters.  Changes between models which keep
the axis and are linear across it, between models with the same two times of the fold, give such
changes between the retractions.  So the retractions of models which agree on faces up to such
changes agree on faces.  At the start the retraction is the model.

## Main definitions

* `CobordismGeneral.Generation.IsLinearChange p A A' Ψ`: changes linear across the axis.

## Main results

* `CobordismGeneral.Generation.IsLinearChange.retraction`: naturality.
* `CobordismGeneral.Generation.IsAxisBirth.retraction_comap`: pullbacks.
* `CobordismGeneral.Generation.IsAxisBirth.family_retraction_zero`: the start.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow CobordismLow.Sites
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {j m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- A change between models which keeps the axis and the two times of the fold and has the same
derivative along a line across the axis as on the axis. -/
structure IsLinearChange (p : Fin (j + 2)) (A A' : AxisModel P k m)
    (Ψ : Coord (j + 2) × P → Coord (j + 2)) : Prop extends IsAxisChange p A A' Ψ where
  /-- The first time of the fold is kept. -/
  left_eq : A'.left = A.left
  /-- The second time of the fold is kept. -/
  right_eq : A'.right = A.right
  /-- The axis is kept. -/
  axis : ∀ X s, Ψ (Pi.single p X, s) = Pi.single p X
  /-- Across the axis the derivative is that on the axis. -/
  linear : ∀ (q : Coord (j + 2) × P) v, v p = 0 →
    fibreDeriv Ψ q v = fibreDeriv Ψ (Pi.single p (q.1 p), q.2) v

namespace IsAxisBirth

variable {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m} (h : IsAxisBirth p Q A)
include h

/-- The birth time of a pullback. -/
theorem birthTime_comap {P' : Type} [TopologicalSpace P'] (φ : C(P', P)) (s : P') :
    (h.comap φ).birthTime s = h.birthTime (φ s) :=
  h.fold.eq_tiltPoint ((h.comap φ).fold.tiltPoint_spec s).1 ((h.comap φ).fold.tiltPoint_spec s).2

/-- **The retraction of a pullback** is the pullback of the retraction. -/
theorem retraction_comap {P' : Type} [TopologicalSpace P'] (φ : C(P', P)) :
    (h.comap φ).retraction = h.retraction.comap (φ.prodMap (ContinuousMap.id I)) := by
  have hT : (h.comap φ).birthTime = h.birthTime.comp φ :=
    ContinuousMap.ext (h.birthTime_comap φ)
  have hmove : (h.comap φ).movedTime = fun z ↦ h.movedTime (z.1, φ z.2.1, z.2.2) := by
    funext z
    simp [movedTime, hT]
  have hpoint : (h.comap φ).movedPoint = fun q ↦ h.movedPoint (q.1, φ q.2.1, q.2.2) := by
    funext q
    simp [movedPoint, hmove]
  have hshift : ∀ r, (h.comap φ).birthShift r = (h.birthShift r).comp φ := fun r ↦ by
    unfold birthShift
    split_ifs with hr
    · exact ContinuousMap.ext fun s ↦
        congrArg (fun X ↦ A.shift (X, φ s) ⟨r, hr⟩) (h.birthTime_comap φ s)
    · rfl
  have hrate : ∀ r, (h.comap φ).birthRate r = (h.birthRate r).comp φ := fun r ↦
    ContinuousMap.ext fun s ↦
      congrArg (fun X ↦ fibreDeriv A.shift (X, φ s) 1 r) (h.birthTime_comap φ s)
  have hgap : ∀ r, (h.comap φ).birthGap r = (h.birthGap r).comp φ := fun r ↦
    ContinuousMap.ext fun s ↦ by
      change (Finset.univ.inf' Finset.univ_nonempty fun i ↦ max
        (A.grid.lo r i (φ s) - (h.comap φ).birthShift r s)
        ((h.comap φ).birthShift r s - A.grid.hi r i (φ s))) = _
      rw [hshift]
      rfl
  have hrateW : ∀ r, (h.comap φ).widenRate r =
      (h.widenRate r).comp (φ.prodMap (ContinuousMap.id I)) := fun r ↦ by
    unfold widenRate
    split_ifs with hr
    · refine ContinuousMap.ext fun z ↦ ?_
      change 1 + (z.2 : ℝ) * |(h.comap φ).birthRate _ z.1| * |(h.comap φ).spanWidth z.1| /
        (h.comap φ).birthGap r z.1 = _
      rw [hrate, hgap]
      rfl
    · rfl
  have hgrid : (h.comap φ).widenedGrid = h.widenedGrid.comap (φ.prodMap (ContinuousMap.id I)) :=
    MovingGrid.ext_ends
      (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ by
        change (h.comap φ).birthShift r z.1 + (h.comap φ).widenRate r z *
          (A.grid.lo r i (φ z.1) - (h.comap φ).birthShift r z.1) = _
        rw [hshift, hrateW]
        rfl)
      (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ by
        change (h.comap φ).birthShift r z.1 + (h.comap φ).widenRate r z *
          (A.grid.hi r i (φ z.1) - (h.comap φ).birthShift r z.1) = _
        rw [hshift, hrateW]
        rfl)
  have hms : (h.comap φ).movedShift = fun z ↦ h.movedShift (z.1, φ z.2.1, z.2.2) := by
    funext z r
    change A.shift ((h.comap φ).movedTime z, φ z.2.1) r + (if (r : ℕ) < j ∧ j ≤ (r : ℕ) + p then
      (z.2.2 : ℝ) * (h.comap φ).birthRate r z.2.1 else 0) *
        (z.1 - (h.comap φ).birthTime z.2.1) = _
    rw [hmove, hrate, h.birthTime_comap φ]
    rfl
  simp only [retraction, hgrid, hms, hmove, hpoint]
  rfl

/-- **The retraction starts at the model.** -/
theorem family_retraction_zero [CompactSpace P] [T2Space P] {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    h.isAxisModel_retraction.family (g.prodMk (ContinuousMap.const _ 0)) = h.family g := by
  let i₀ : C(P, P × I) := (ContinuousMap.id P).prodMk (ContinuousMap.const _ 0)
  have hmove : ∀ z : ℝ × P, h.movedTime (z.1, z.2, 0) = z.1 := fun z ↦ by simp [movedTime]
  have hpoint : ∀ q : Coord (j + 2) × P, h.movedPoint (q.1, q.2, 0) = q.1 := fun q ↦ by
    simp [movedPoint, movedTime]
  have hw : ∀ r s, h.widenRate r (s, (0 : I)) = 1 := fun r s ↦ by
    unfold widenRate
    split_ifs <;> simp
  have hΨ : IsAxisChange p A (h.retraction.comap i₀) fun q ↦ q.1 := by
    constructor
    · exact IsSmoothAlongFibres.of_contDiff contDiff_id
    · exact fun s v ↦ ⟨v, rfl⟩
    · exact MovingGrid.ext_ends
        (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ by
          simp [AxisModel.comap, retraction, widenedGrid, MovingGrid.zoom, MovingGrid.comap, i₀, hw])
        (funext₂ fun r i ↦ ContinuousMap.ext fun s ↦ by
          simp [AxisModel.comap, retraction, widenedGrid, MovingGrid.zoom, MovingGrid.comap, i₀, hw])
    · rfl
    · rfl
    · funext z r
      simp [AxisModel.comap, retraction, movedShift, i₀, hmove]
    · funext z
      simp [AxisModel.comap, retraction, i₀, hmove]
    · intro q
      simp [AxisModel.axisTime, AxisModel.comap, retraction, i₀, h.coords_eq, h.centre_eq]
    · intro q r hr
      simp [AxisModel.comap, retraction, h.coords_eq]
    · intro q
      simp [AxisModel.comap, retraction, i₀, hmove]
    · intro q t
      simp [AxisModel.comap, retraction, i₀, hpoint]
      rfl
    · intro q l
      rw [show fibreDeriv (fun q : Coord (j + 2) × P ↦ q.1) q = ContinuousLinearMap.id ℝ _ from
        fderiv_id]
      simp [AxisModel.tiltedFrame, AxisModel.axisTime, AxisModel.comap, retraction, i₀,
        h.coords_eq, h.centre_eq, hmove, hpoint]
  exact ((h.isAxisModel_retraction.family_comap i₀ g).symm.trans
    (hΨ.family_eq h.toIsAxisModel (h.isAxisModel_retraction.comap i₀) g) :)

end IsAxisBirth

namespace IsLinearChange

variable {Q R : CriticalData (j + 2) → Prop} {A A' : AxisModel P k m}
  {Ψ : Coord (j + 2) × P → Coord (j + 2)} (hΨ : IsLinearChange p A A' Ψ)
  (h : IsAxisBirth p Q A) (h' : IsAxisBirth p R A')
include hΨ h h'

/-- A change keeps the coordinate of the axis. -/
theorem apply_axis (q : Coord (j + 2) × P) : Ψ q p = q.1 p := by
  have e := hΨ.time_eq q
  rwa [h.axisTime_eq, h'.axisTime_eq] at e

/-- A change keeps the birth time. -/
theorem birthTime_eq : h'.birthTime = h.birthTime := ContinuousMap.ext fun s ↦ by
  refine h.fold.eq_tiltPoint ?_ ?_
  · rw [← hΨ.left_eq, ← hΨ.right_eq]
    exact (h'.fold.tiltPoint_spec s).1
  · rw [← hΨ.left_eq, ← hΨ.right_eq, ← hΨ.profile_eq]
    exact (h'.fold.tiltPoint_spec s).2

omit h h' in
/-- The derivative along the axis on it. -/
theorem fibreDeriv_axis (X : ℝ) (s : P) :
    fibreDeriv Ψ (Pi.single p X, s) (Pi.single p 1) = Pi.single p 1 := by
  have h₁ : HasDerivAt (fun Y : ℝ ↦ Ψ (Pi.single p Y, s))
      (fibreDeriv Ψ (Pi.single p X, s) (Pi.single p 1)) X :=
    HasFDerivAt.comp_hasDerivAt (l := fun y ↦ Ψ (y, s)) X
      (hΨ.smooth.hasFDerivAt (q := (Pi.single p X, s)) trivial) (hasDerivAt_single p X)
  exact h₁.unique ((hasDerivAt_single p X).congr_of_eventuallyEq
    (.of_forall fun Y ↦ hΨ.axis Y s))

/-- The change between the retractions. -/
def retractedChange (_ : IsLinearChange p A A' Ψ) (h : IsAxisBirth p Q A)
    (_ : IsAxisBirth p R A') (q : Coord (j + 2) × P × I) : Coord (j + 2) :=
  Ψ (h.movedPoint q, q.2.1) + (q.1 p - h.movedTime (q.1 p, q.2)) • Pi.single p 1

/-- The change between the retractions keeps the coordinate of the axis. -/
theorem retractedChange_apply_axis (q : Coord (j + 2) × P × I) :
    hΨ.retractedChange h h' q p = q.1 p := by
  simp [retractedChange, hΨ.apply_axis h h']

/-- A change keeps the moved time. -/
theorem movedTime_eq : h'.movedTime = h.movedTime :=
  funext fun z ↦ by simp [IsAxisBirth.movedTime, hΨ.birthTime_eq h h']

/-- The moved point of the change is the change of the moved point. -/
theorem movedPoint_retractedChange (q : Coord (j + 2) × P × I) :
    h'.movedPoint (hΨ.retractedChange h h' q, q.2) = Ψ (h.movedPoint q, q.2.1) := by
  rw [IsAxisBirth.movedPoint, hΨ.movedTime_eq h h']
  simp only [hΨ.retractedChange_apply_axis h h' q]
  simp only [retractedChange, add_assoc, ← add_smul]
  simp

/-- The change between the retractions is smooth along fibres. -/
theorem isSmoothAlongFibres_retractedChange :
    IsSmoothAlongFibres (hΨ.retractedChange h h') univ :=
  ((((hΨ.smooth.pullback (continuous_fst : Continuous fun z : P × I ↦ z.1)).mono (U := univ)
    fun _ _ ↦ trivial).comp h.isSmoothAlongFibres_movedPoint isOpen_univ isOpen_univ
      (mapsTo_univ _ _)).prodMk ((IsSmoothAlongFibres.of_contDiff
        (g := fun u : Coord (j + 2) ↦ u p) (contDiff_apply ℝ ℝ p)).prodMk
      (h.isSmoothAlongFibres_movedTime.comp (IsSmoothAlongFibres.of_contDiff
        (g := fun u : Coord (j + 2) ↦ u p) (contDiff_apply ℝ ℝ p)) isOpen_univ isOpen_univ
          (mapsTo_univ _ _)))).comp_contDiff
    (g := fun z : Coord (j + 2) × ℝ × ℝ ↦
      z.1 + (z.2.1 - z.2.2) • (Pi.single p 1 : Coord (j + 2)))
    (by fun_prop) isOpen_univ

/-- The derivative along the fibre of the change between the retractions. -/
theorem fibreDeriv_retractedChange (q : Coord (j + 2) × P × I) (v : Coord (j + 2)) :
    fibreDeriv (hΨ.retractedChange h h') q v =
      fibreDeriv Ψ (h.movedPoint q, q.2.1) (v - ((q.2.2 : ℝ) * v p) • Pi.single p 1) +
        ((q.2.2 : ℝ) * v p) • Pi.single p 1 := by
  obtain ⟨u, z⟩ := q
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • v) v 0 := Sites.hasDerivAt_add_smul _ _ _
  refine (((hΨ.isSmoothAlongFibres_retractedChange h h').hasFDerivAt (q := (u, z))
    trivial).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).unique ?_
  have e₁ : (fun t : ℝ ↦ h.movedPoint (u + t • v, z)) = fun t ↦ h.movedPoint (u, z) +
      t • (v - ((z.2 : ℝ) * v p) • Pi.single p 1) := funext fun t ↦ by
    funext i
    rcases eq_or_ne i p with rfl | hi
    · simp [IsAxisBirth.movedTime]
      ring
    · simp [h.movedPoint_of_ne _ hi, hi]
  have e₂ : ∀ t : ℝ, (u + t • v) p - h.movedTime ((u + t • v) p, z) =
      (u p - h.movedTime (u p, z)) + t * ((z.2 : ℝ) * v p) := fun t ↦ by
    simp [IsAxisBirth.movedTime]
    ring
  have hm : HasDerivAt (fun t : ℝ ↦ Ψ (h.movedPoint (u + t • v, z), z.1))
      (fibreDeriv Ψ (h.movedPoint (u, z), z.1) (v - ((z.2 : ℝ) * v p) • Pi.single p 1)) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ h.movedPoint (u + t • v, z))
        (v - ((z.2 : ℝ) * v p) • Pi.single p 1) 0 := by
      rw [e₁]
      exact Sites.hasDerivAt_add_smul _ _ _
    exact (hΨ.smooth.hasFDerivAt (q := (h.movedPoint (u, z), z.1)) trivial).comp_hasDerivAt_of_eq
      (0 : ℝ) hl (by simp)
  have hc : HasDerivAt (fun t : ℝ ↦ ((u + t • v) p - h.movedTime ((u + t • v) p, z)) •
      (Pi.single p 1 : Coord (j + 2))) (((z.2 : ℝ) * v p) • Pi.single p 1) 0 := by
    simp only [e₂]
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((z.2 : ℝ) * v p)).const_add
      (u p - h.movedTime (u p, z))).smul_const (Pi.single p 1 : Coord (j + 2))
  exact hm.fun_add hc

/-- The change between the retractions carries the tilted frame to the tilted frame. -/
theorem fibreDeriv_retractedChange_tiltedFrame (q : Coord (j + 2) × P × I) (i : Fin (j + 2)) :
    fibreDeriv (hΨ.retractedChange h h') q (h.retraction.tiltedFrame p q i) =
      h'.retraction.tiltedFrame p (hΨ.retractedChange h h' q, q.2) i := by
  set a : Coord (j + 2) := Pi.single p (h.movedTime (q.1 p, q.2)) with ha
  set m₀ := h.movedPoint q
  set M := A.frame (h.movedTime (q.1 p, q.2), q.2.1) i
  set M' := A'.frame (h.movedTime (q.1 p, q.2), q.2.1) i
  have hA : A.tilt (a, q.2.1) = 0 := h.tilt_axis _ fun l hl ↦ by
    simp [h.coords_eq, ha, hl]
  have hA' : A'.tilt (Ψ (a, q.2.1), q.2.1) = 0 := h'.tilt_axis _ fun l hl ↦ by
    simp [h'.coords_eq, ha, hΨ.axis, hl]
  have e₀ : fibreDeriv Ψ (a, q.2.1) M = M' := by
    have e := hΨ.frame_eq (a, q.2.1) i
    simp only [AxisModel.tiltedFrame, hA, hA', smul_zero, add_zero] at e
    rw [h.axisTime_eq, h'.axisTime_eq] at e
    simpa [ha, hΨ.axis] using e
  have e₁ : fibreDeriv Ψ (m₀, q.2.1) (M + M p • A.tilt (m₀, q.2.1)) =
      M' + M' p • A'.tilt (Ψ (m₀, q.2.1), q.2.1) := by
    have e := hΨ.frame_eq (m₀, q.2.1) i
    simpa [AxisModel.tiltedFrame, h.axisTime_eq, h'.axisTime_eq, h.coords_eq, h'.coords_eq,
      hΨ.apply_axis h h', m₀] using e
  have hMp : M' p = M p := by
    have hv : ∀ w, fibreDeriv Ψ (a, q.2.1) w p = w p := fun w ↦ by
      have hd := hasFDerivAt_pi'.1 (hΨ.smooth.hasFDerivAt (q := (a, q.2.1)) trivial) p
      exact DFunLike.congr_fun (hd.unique ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (j + 2) ↦ ℝ) p).hasFDerivAt.congr_of_eventuallyEq
          (.of_forall fun x ↦ hΨ.apply_axis h h' (x, q.2.1)))) w
    rw [← e₀, hv]
  have hcross : fibreDeriv Ψ (m₀, q.2.1) (M - M p • Pi.single p 1) =
      M' - M p • Pi.single p 1 := by
    rw [hΨ.linear (m₀, q.2.1) _ (by simp)]
    simp only [m₀, h.movedPoint_self]
    rw [← ha, map_sub, map_smul, e₀, hΨ.fibreDeriv_axis]
  rw [hΨ.fibreDeriv_retractedChange h h']
  simp only [AxisModel.tiltedFrame, h.axisTime_retraction, h'.axisTime_retraction,
    hΨ.retractedChange_apply_axis h h' q]
  simp only [IsAxisBirth.retraction, hΨ.movedTime_eq h h', hΨ.movedPoint_retractedChange h h' q,
    ContinuousMap.const_apply, ContinuousLinearMap.id_apply]
  change fibreDeriv Ψ (m₀, q.2.1) (M + M p • (1 - (q.2.2 : ℝ)) • A.tilt (m₀, q.2.1) -
    ((q.2.2 : ℝ) * (M + M p • (1 - (q.2.2 : ℝ)) • A.tilt (m₀, q.2.1)) p) • Pi.single p 1) +
    ((q.2.2 : ℝ) * (M + M p • (1 - (q.2.2 : ℝ)) • A.tilt (m₀, q.2.1)) p) • Pi.single p 1 =
    M' + M' p • (1 - (q.2.2 : ℝ)) • A'.tilt (Ψ (m₀, q.2.1), q.2.1)
  have hτ : A.tilt (m₀, q.2.1) p = 0 := by
    simpa [h.coords_eq] using h.tilt_cross (m₀, q.2.1)
  simp only [Pi.add_apply, Pi.smul_apply, hτ, smul_eq_mul, mul_zero, add_zero]
  rw [show M + M p • (1 - (q.2.2 : ℝ)) • A.tilt (m₀, q.2.1) -
      ((q.2.2 : ℝ) * M p) • (Pi.single p 1 : Coord (j + 2)) =
      (q.2.2 : ℝ) • (M - M p • Pi.single p 1) +
        (1 - (q.2.2 : ℝ)) • (M + M p • A.tilt (m₀, q.2.1)) by module]
  rw [map_add, map_smul, map_smul, hcross, e₁, hMp]
  module

/-- A change keeps the rate of the rows at the birth. -/
theorem birthRate_eq : h'.birthRate = h.birthRate :=
  funext fun r ↦ ContinuousMap.ext fun s ↦ by
    simp [IsAxisBirth.birthRate, hΨ.birthTime_eq h h', hΨ.shift_eq]

/-- A change keeps the widened intervals. -/
theorem widenedGrid_eq : h'.widenedGrid = h.widenedGrid := by
  have hT := hΨ.birthTime_eq h h'
  have hrate := hΨ.birthRate_eq h h'
  have hshift : h'.birthShift = h.birthShift := funext fun r ↦ by
    unfold IsAxisBirth.birthShift
    split_ifs with hr
    · exact ContinuousMap.ext fun s ↦ by simp [hT, hΨ.shift_eq]
    · rfl
  have hgap : h'.birthGap = h.birthGap := funext fun r ↦ ContinuousMap.ext fun s ↦ by
    simp [IsAxisBirth.birthGap, hshift, hΨ.grid_eq]
  have hwiden : h'.widenRate = h.widenRate := funext fun r ↦ by
    unfold IsAxisBirth.widenRate
    split_ifs with hr
    · exact ContinuousMap.ext fun z ↦ by
        simp [hrate, hgap, IsAxisBirth.spanWidth, hΨ.grid_eq]
    · rfl
  simp [IsAxisBirth.widenedGrid, hshift, hwiden, hΨ.grid_eq]

/-- The change between the retractions is onto. -/
theorem surjective_retractedChange (z : P × I) :
    Surjective fun v ↦ hΨ.retractedChange h h' (v, z) := fun w ↦ by
  have hmove := hΨ.movedTime_eq h h'
  obtain ⟨v, hv⟩ := hΨ.surjective z.1 (h'.movedPoint (w, z))
  have hvp : v p = h'.movedPoint (w, z) p :=
    (hΨ.apply_axis h h' (v, z.1)).symm.trans (congrFun hv p)
  refine ⟨v + (w p - v p) • Pi.single p 1, ?_⟩
  have e : h.movedPoint (v + (w p - v p) • Pi.single p 1, z) = v := by
    funext i
    rcases eq_or_ne i p with rfl | hi
    · simp [hvp, hmove]
    · simp [h.movedPoint_of_ne _ hi, hi]
  change hΨ.retractedChange h h' _ = w
  simp only [retractedChange, e]
  simp only [show Ψ (v, z.1) = h'.movedPoint (w, z) from hv, Pi.add_apply, Pi.smul_apply,
    Pi.single_eq_same, smul_eq_mul, mul_one, add_sub_cancel]
  simp [IsAxisBirth.movedPoint, hmove, add_assoc, ← add_smul]

/-- The change between the retractions carries the forms to the forms. -/
theorem form_retractedChange (q : Coord (j + 2) × P × I) :
    h'.retraction.form (h.retraction.axisTime p q, q.2) (hΨ.retractedChange h h' q)
        (hΨ.retractedChange h h' q) =
      h.retraction.form (h.retraction.axisTime p q, q.2) q.1 q.1 := by
  have hmove := hΨ.movedTime_eq h h'
  have hk : ∀ (B : AxisModel P k m) (hB : IsAxisModel p B)
      (hid : ∀ s, B.coords s = ContinuousLinearMap.id ℝ (Coord (j + 2))) (z : ℝ × P)
      (v : Coord (j + 2)) (a : ℝ),
      B.form z (v + a • Pi.single p 1) (v + a • Pi.single p 1) = B.form z v v :=
    fun B hB hid z v a ↦ by
      have h0 : B.form z (a • Pi.single p 1) = 0 := hB.kernel z _ fun i hi ↦ by
        simp [hid, hi]
      simp [h0, hB.symm z v (a • Pi.single p 1)]
  have e := hΨ.form_eq (h.movedPoint q, q.2.1)
  rw [h.axisTime_eq] at e
  simp only [h.movedPoint_self] at e
  change h'.retraction.form (h.retraction.axisTime p q, q.2) _ _ =
    h.retraction.form (h.retraction.axisTime p q, q.2) q.1 q.1
  rw [h.axisTime_retraction]
  simp only [IsAxisBirth.retraction, hmove, retractedChange,
    hk A' h'.toIsAxisModel h'.coords_eq, e]
  exact hk A h.toIsAxisModel h.coords_eq _ _ _

/-- **The retractions of two models with a linear change** have one. -/
theorem retraction :
    IsLinearChange p h.retraction h'.retraction (hΨ.retractedChange h h') := by
  have hT := hΨ.birthTime_eq h h'
  have hrate := hΨ.birthRate_eq h h'
  have hmove := hΨ.movedTime_eq h h'
  exact
    { smooth := hΨ.isSmoothAlongFibres_retractedChange h h'
      surjective := hΨ.surjective_retractedChange h h'
      grid_eq := hΨ.widenedGrid_eq h h'
      colour_eq := hΨ.colour_eq
      profile_eq := funext fun z ↦ congrFun hΨ.profile_eq (z.1, z.2.1)
      shift_eq := funext fun z ↦ funext fun r ↦ by
        simp [IsAxisBirth.retraction, IsAxisBirth.movedShift, hmove, hrate, hT, hΨ.shift_eq]
      label_eq := funext fun z ↦ by
        simp [IsAxisBirth.retraction, hmove, hΨ.label_eq]
      time_eq := fun q ↦ by
        rw [h.axisTime_retraction, h'.axisTime_retraction]
        exact hΨ.retractedChange_apply_axis h h' q
      row_eq := fun q r hr ↦ by
        have e := hΨ.row_eq (h.movedPoint q, q.2.1) r hr
        simp only [h.coords_eq, h'.coords_eq, ContinuousLinearMap.id_apply] at e
        change axisRows p (hΨ.retractedChange h h' q) r = axisRows p q.1 r
        rw [retractedChange, IsAxisBirth.movedPoint] at *
        rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, e, map_add, map_smul, Pi.add_apply,
          Pi.smul_apply]
        have h0 : axisRows p (Pi.single p (1 : ℝ) : Coord (j + 2)) r = 0 := by
          have hlt : (r : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 r.isLt) fun e' ↦
            hr (Fin.ext e')
          rcases le_or_gt j ((r : ℕ) + p) with hr' | hr'
          · rw [axisRows_apply_of_le _ _ hr', Pi.single_eq_of_ne (Fin.ne_of_val_ne ?_)]
            simp only
            omega
          · exact axisRows_apply_of_lt _ _ hr'
        simp [h0]
      form_eq := hΨ.form_retractedChange h h'
      place_eq := fun q t ↦ by
        change inclLinear (j + 2) A'.size (A'.place (h'.movedPoint (_, q.2), q.2.1), t) = _
        rw [hΨ.movedPoint_retractedChange h h']
        exact hΨ.place_eq _ t
      frame_eq := hΨ.fibreDeriv_retractedChange_tiltedFrame h h'
      left_eq := by simp [IsAxisBirth.retraction, hΨ.left_eq]
      right_eq := by simp [IsAxisBirth.retraction, hΨ.right_eq]
      axis := fun X z ↦ by
        have e : h.movedPoint (Pi.single p X, z) = Pi.single p (h.movedTime (X, z)) := by
          funext i
          rcases eq_or_ne i p with rfl | hi
          · simp
          · simp [h.movedPoint_of_ne _ hi, hi]
        simp only [retractedChange, e, hΨ.axis, Pi.single_eq_same]
        rw [← single_eq_smul, ← Pi.single_add, add_sub_cancel]
      linear := fun q v hv ↦ by
        simp only [hΨ.fibreDeriv_retractedChange h h', hv, mul_zero, zero_smul, sub_zero, add_zero]
        rw [hΨ.linear (h.movedPoint q, q.2.1) v hv]
        have e : h.movedPoint (Pi.single p (q.1 p), q.2) =
            Pi.single p (h.movedTime (q.1 p, q.2)) := by
          funext i
          rcases eq_or_ne i p with rfl | hi
          · simp
          · simp [h.movedPoint_of_ne _ hi, hi]
        simp only [e, h.movedPoint_self] }

end IsLinearChange

end CobordismGeneral.Generation
