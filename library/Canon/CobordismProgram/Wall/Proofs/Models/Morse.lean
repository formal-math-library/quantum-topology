import Canon.CobordismGeneral.Generation.Proofs.Models.MorseMember
import Canon.CobordismGeneral.Generation.Proofs.Models.QuadraticCritical
import Canon.CobordismProgram.Wall.Proofs.Models.WallData
import Canon.CobordismProgram.Wall.Proofs.Models.WallPositions

/-!
# The families of Morse data across the wall

Quadratic data split along the wall get for positions the square root of the value of the form on
the last coordinate vector times that coordinate, and the marks of the others.  Over compact
parameters the families are then collared, their only centre is the point of the origin, which is
on the wall and keeps its data, and they keep the Morse form.

## Main definitions

* `CobordismProgram.Models.wallFactor X`: the square root of the coefficient.
* `CobordismProgram.Models.IsWallData.family`: the families with the positions of the wall.

## Main results

* `IsWallData.hasCollar_family`, `IsWallData.isCentre_iff`, `IsWallData.isMorseForm_family`.
* `IsWallData.hasCriticalPointsIn_family`, `IsWallData.isCriticalIn_centre_iff`,
  `IsWallData.readAt_centre`: the data at the origin.
* `IsWallData.family_comp_map`, `IsWallData.family_congr`: naturality.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType CriticalData IsKernelDetermined HasCriticalPointsIn IsCriticalIn)
open CobordismGeneral.Sites (labelled)
open CobordismGeneral.Generation (Coord FramingSpace QuadraticData IsCentre IsMorseForm IsReadable
  readAt)
open CobordismProgram.Collar (HasCollar markPositions wallCoords wallCoords_last wallOfMark
  wallOfMark_markPoint isSmoothAlongFibres_wallOfMark isWallPositions_markPositions)
open CobordismProgram.Transfer (wallMark wallMark_wallCoords IsWallPositions)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Models

variable {n m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (n + 1) → ℕ}

/-- The factor of the first position: the square root of the coefficient. -/
def wallFactor (X : QuadraticData n P k) : C(P, ℝ) :=
  ⟨fun p ↦ Real.sqrt (wallCoeff X p), Real.continuous_sqrt.comp (wallCoeff X).continuous⟩

/-- The patch of quadratic data with the positions of the wall. -/
abbrev wallDataPatches (X : QuadraticData n P k) (β : Fin m) : Patches P (n + 1) m :=
  Transfer.wallPatches (X.patches β) (wallFactor X) fun _ q ↦ wallMark q.1

namespace IsWallData

variable {X : QuadraticData n P k} (h : IsWallData X) {θ : ∀ r, Fin (k r + 1) →o Fin 2}
include h

/-- The factor squares to the coefficient. -/
theorem sq_wallFactor (p : P) : wallFactor X p ^ 2 = wallCoeff X p :=
  Real.sq_sqrt (h.coeff_pos p).le

variable [CompactSpace P] [T2Space P] (hX : X.IsAdmissible θ) (β : Fin m)
include hX

/-- The positions suit the data. -/
theorem isWallPositions :
    IsWallPositions (X.patches β) (wallFactor X) fun _ q ↦ wallMark q.1 :=
  isWallPositions_markPositions (A := X.patches β) (fun i i' ↦ Subsingleton.elim (α := Fin 1) i i')
    (fun p ↦ Real.sqrt_pos.2 (h.coeff_pos p)) (wallFactor X).continuous fun _ ↦ by
      obtain ⟨R, hR⟩ := exists_abs_last_le hX
      obtain ⟨C, hC⟩ := (isCompact_range (wallFactor X).continuous).isBounded.exists_norm_le
      refine ⟨C * R, fun q hq ↦ ?_⟩
      rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hC _ (mem_range_self q.2))) (hR q hq)
        (abs_nonneg _) ((norm_nonneg _).trans (hC _ (mem_range_self q.2)))

/-- **The patch is placed.** -/
theorem isPlaced : (wallDataPatches X β).IsPlaced X.grid :=
  (h.isWallPositions hX β).isPlaced (hX.isPlaced β)

variable {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The family of the data with the positions of the wall. -/
def family : StructuredFamily (fieldStructure (labelType (n + 1))) m k a :=
  labelled (h.isPlaced hX β) (tag := fun _ q ↦ X.label q.2)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g

/-- The families are natural in the simplex of parameters. -/
theorem family_comp_map (f : b ⟶ a) :
    h.family hX β (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.family hX β g).reindex some (fun _ ↦ OrderHom.id) f :=
  CobordismGeneral.Sites.labelled_comp_map (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g f

/-- **It has a standard collar along the wall.** -/
theorem hasCollar_family : HasCollar (h.family hX β g) := by
  refine ((h.isWallPositions hX β).isCollarPatches (hX.isPlaced β) (fun i q _ _ ↦
    Eventually.of_forall fun q' ↦ ⟨(wallMark_wallCoords q'.1).symm, funext fun r ↦ ?_⟩)
    (fun i q _ _ j ↦ ?_) fun i q _ _ ↦ ⟨1, one_pos, rfl⟩).hasCollar_labelled (h.isPlaced hX β) _ g
  · show Function.update (X.times q') (Fin.last n)
      (X.times q' (Fin.last n) - (wallFactor X q'.2 * q'.1 (Fin.last n)) ^ 2) r =
        X.times (wallCoords q'.1, q'.2) r
    cases r using Fin.lastCases with
    | last =>
      rw [Function.update_self, QuadraticData.times_last, QuadraticData.times_last, h.form_eq,
        mul_pow, h.sq_wallFactor]
      ring
    | cast i =>
      rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne, QuadraticData.times_castSucc,
        QuadraticData.times_castSucc, h.rows_eq]
  · show (Pi.single j.castSucc 1 : Coord (n + 1)) (Fin.last n) = 0
    rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last j).ne']

omit h hX [CompactSpace P] [T2Space P] in
/-- The origin keeps its point. -/
theorem point_zero (i : Fin (X.patches β).num) (p : P) :
    (wallDataPatches X β).point i (0, p) = X.centrePoint p := by
  refine congrArg (inclLinear (n + 1) (n + 1 + 1)) (Prod.ext ?_ (X.times_zero p))
  show markPositions (wallFactor X) ((0 : Coord (n + 1)), p) = Patches.markPoint 0 0
  rw [← wallOfMark_markPoint (d := n) (wallFactor X) 0 0 p]
  refine funext fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r
  · simp [wallOfMark, Patches.markPoint]
  · simp [wallOfMark, Patches.markPoint]

/-- Its points are those of the data with new positions. -/
theorem exists_corresponding (y : (h.family hX β g).family.total) :
    ∃ (u : Coord (n + 1)) (x : (hX.family β g).family.total),
      X.times (u, g x.1.2) ∈ X.grid.span (g x.1.2) ∧
      (X.patches β).point (0 : Fin 1) (u, g x.1.2) = x.1.1 ∧
      (wallDataPatches X β).point (0 : Fin 1) (u, g x.1.2) = y.1.1 ∧ y.1.2 = x.1.2 := by
  obtain ⟨i, u, hu, he⟩ := ((h.isPlaced hX β).mem_total_family_iff g y.1).1 y.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨u, ⟨((X.patches β).point (0 : Fin 1) (u, g y.1.2), y.1.2),
      ((hX.isPlaced β).mem_total_family_iff g _).2 ⟨(0 : Fin 1), u, hu, rfl⟩⟩, hu, rfl, he, rfl⟩

/-- **Its only centre is the point of the origin**, on the wall. -/
theorem isCentre_iff (y : (h.family hX β g).family.total) :
    IsCentre (h.family hX β g) y.1.1 y.1.2 ↔ y.1.1 = X.centrePoint (g y.1.2) := by
  obtain ⟨u, x, hu, hx, hy, hs⟩ := h.exists_corresponding hX β g y
  have hiff : IsCentre (h.family hX β g) y.1.1 y.1.2 ↔ IsCentre (hX.family β g) x.1.1 x.1.2 :=
    Collar.isCentre_reposition_iff (hX.isPlaced β) (h.isPlaced hX β)
      (QuadraticData.IsAdmissible.continuousOn_tag β) g (i := (0 : Fin 1))
      (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) hu hx hy hs
  have h0 : X.times (0, g x.1.2) ∈ X.grid.span (g x.1.2) := hX.toHasSlots.zero_mem _
  have e₀ : (X.patches β).point (0 : Fin 1) (0, g x.1.2) = X.centrePoint (g x.1.2) :=
    congrArg (inclLinear (n + 1) (n + 1 + 1)) (Prod.ext rfl (X.times_zero _))
  rw [hiff, hX.isCentre_iff β g x.1.2 x.1.1, ← hx, ← hy, hs]
  constructor
  · intro e
    obtain ⟨-, rfl⟩ := (hX.isPlaced β).inj (i := (0 : Fin 1)) (i' := (0 : Fin 1)) hu h0
      (LeftInverse.injective projLinear_inclLinear (e.trans e₀.symm))
    exact point_zero β (0 : Fin 1) _
  · intro e
    obtain ⟨-, rfl⟩ := (h.isPlaced hX β).inj (i := (0 : Fin 1)) (i' := (0 : Fin 1)) hu h0
      (LeftInverse.injective projLinear_inclLinear (e.trans (point_zero β (0 : Fin 1) _).symm))
    exact e₀

omit h hX [CompactSpace P] [T2Space P] in
/-- The centre is on the wall. -/
theorem centrePoint_fst_zero (p : P) : (X.centrePoint p).1 0 = 0 := by
  simp [QuadraticData.centrePoint, inclLinear, Patches.markPoint]

/-- The origin is in the family, in the part of the colour. -/
theorem centre_mem_part (s : Canon.TopologicalSimplex a.len) :
    (X.centrePoint (g s), s) ∈ (h.family hX β g).family.part β :=
  ((wallDataPatches X β).mem_piece_iff g (fun i ↦ (wallDataPatches X β).label i = β) _).2
    ⟨(0 : Fin 1), 0, rfl, hX.toHasSlots.zero_mem (g s), point_zero β (0 : Fin 1) (g s)⟩

/-- The origin is in the family. -/
theorem centrePoint_mem (s : Canon.TopologicalSimplex a.len) :
    (X.centrePoint (g s), s) ∈ (h.family hX β g).family.total :=
  mem_iUnion.2 ⟨β, h.centre_mem_part hX β g s⟩

/-- **It keeps the classes of critical data.** -/
theorem hasCriticalPointsIn_family {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q)
    (hσ : HasCriticalPointsIn Q (hX.family β g)) :
    HasCriticalPointsIn Q (h.family hX β g) := fun y ↦ by
  obtain ⟨u, x, hu, hx, hy, hs⟩ := h.exists_corresponding hX β g y
  exact (Collar.isCriticalIn_reposition_iff (hX.isPlaced β) (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (i := (0 : Fin 1))
    (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) hu hx hy hs hQ).2 (hσ x)

/-- **The data at the origin are those of the data.** -/
theorem isCriticalIn_centre_iff {Q : CriticalData (n + 1) → Prop} (hQ : IsKernelDetermined Q)
    (s : Canon.TopologicalSimplex a.len) :
    IsCriticalIn Q (h.family hX β g) ⟨_, h.centrePoint_mem hX β g s⟩ ↔
      IsCriticalIn Q (hX.family β g) ⟨_, hX.centrePoint_mem β g s⟩ :=
  Collar.isCriticalIn_reposition_iff (hX.isPlaced β) (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (i := (0 : Fin 1))
    (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) (x := ⟨_, hX.centrePoint_mem β g s⟩)
    (y := ⟨_, h.centrePoint_mem hX β g s⟩) (u := 0) (hX.toHasSlots.zero_mem (g s))
    (congrArg (inclLinear (n + 1) (n + 1 + 1)) (Prod.ext rfl (X.times_zero _)))
    (point_zero β (0 : Fin 1) (g s)) rfl hQ

/-- **The readings at the origin are those of the data.** -/
theorem readAt_centre {Y : Type} [TopologicalSpace Y] {R : CriticalData (n + 1) → Prop}
    {f : CriticalData (n + 1) → Y} (hf : IsReadable R f) (s : Canon.TopologicalSimplex a.len) :
    readAt f (h.family hX β g) ⟨_, h.centrePoint_mem hX β g s⟩ =
      readAt f (hX.family β g) ⟨_, hX.centrePoint_mem β g s⟩ :=
  Collar.readAt_reposition (hX.isPlaced β) (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (i := (0 : Fin 1))
    (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) (x := ⟨_, hX.centrePoint_mem β g s⟩)
    (y := ⟨_, h.centrePoint_mem hX β g s⟩) (u := 0) (hX.toHasSlots.zero_mem (g s))
    (congrArg (inclLinear (n + 1) (n + 1 + 1)) (Prod.ext rfl (X.times_zero _)))
    (point_zero β (0 : Fin 1) (g s)) rfl hf ((hX.isCentre_iff β g s _).2 rfl)

/-- **It keeps Morse forms.** -/
theorem isMorseForm_family {j : ℕ} (hσ : IsMorseForm j (hX.family β g).family.total univ) :
    IsMorseForm j (h.family hX β g).family.total univ :=
  Collar.isMorseForm_reposition (hX.isPlaced β) (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (i := (0 : Fin 1))
    (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) (G := wallOfMark (d := n) (wallFactor X))
    (O := {z | Real.cos (z.1.1 (Fin.last n).succ) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (isSmoothAlongFibres_wallOfMark (wallFactor X).continuous)
    (fun q _ ↦ ⟨by simp [Patches.markPoint, (Real.cos_arctan_pos _).ne'],
      (wallOfMark_markPoint _ q.1 _ q.2).symm⟩) hσ

/-- Data agreeing along two simplices of parameters give the same family. -/
theorem family_congr {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    {Y : QuadraticData n Q k} (h' : IsWallData Y) (hY : Y.IsAdmissible θ)
    (g' : C(Canon.TopologicalSimplex a.len, Q)) (e : ∀ s, X.SameAt (g s) Y (g' s)) :
    h.family hX β g = h'.family hY β g' := by
  have hI : X.grid.grid g = Y.grid.grid g' := funext fun r ↦ IntervalFamily.ext
    (funext fun j ↦ funext fun s ↦ (e s).lo_eq r j) (funext fun j ↦ funext fun s ↦ (e s).hi_eq r j)
  have ht : ∀ u s, Y.times (u, g' s) = X.times (u, g s) := fun u s ↦ funext fun r ↦ by
    cases r using Fin.lastCases with
    | last => simp [QuadraticData.times_last, (e s).centre_eq, (e s).form_eq]
    | cast i => simp [QuadraticData.times_castSucc, (e s).centre_eq, (e s).rows_eq]
  refine CobordismGeneral.Sites.labelled_congr_point (h.isPlaced hX β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g (h'.isPlaced hY β)
    (QuadraticData.IsAdmissible.continuousOn_tag β) g' (Equiv.refl _) (fun _ ↦ rfl)
    (fun i u s ↦ ?_) hI (fun i u s _ ↦ ?_) (fun i u s _ ↦ rfl) fun i u s _ ↦ (e s).label_eq.symm
  · change Y.times (u, g' s) ∈ Y.grid.span (g' s) ↔ X.times (u, g s) ∈ X.grid.span (g s)
    simp only [MovingGrid.span, mem_ofPred_eq, ht, ← (e s).lo_eq, ← (e s).hi_eq]
  · change inclLinear (n + 1) (n + 1 + 1)
        (markPositions (wallFactor Y) (u, g' s), Y.times (u, g' s)) =
      inclLinear (n + 1) (n + 1 + 1) (markPositions (wallFactor X) (u, g s), X.times (u, g s))
    rw [ht]
    simp only [markPositions, Transfer.wallPosition, wallFactor, ContinuousMap.coe_mk,
      wallCoeff_congr (e s)]

end IsWallData

end CobordismProgram.Models
