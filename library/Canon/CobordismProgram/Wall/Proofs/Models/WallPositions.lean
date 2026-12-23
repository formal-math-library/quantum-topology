import Canon.CobordismGeneral.Generation.Proofs.Models.MarkedData
import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap
import Canon.CobordismProgram.Wall.Proofs.Collar.Patches
import Canon.CobordismProgram.Wall.Proofs.Transfer.WallPositions

/-!
# Profile models with the wall as the hyperplane of the coordinates

A profile model whose rows do not see the last coordinate and whose form is a form of the
hyperplane plus the square of the last coordinate gets new positions: the last coordinate for the
first one and the marks of the others.  With the standard frame its families then have a standard
collar along the wall, their centres are on the wall, and at corresponding points they keep the
critical data, the readings and the forms of the model.

## Main definitions

* `CobordismProgram.Collar.markPositions lam`: a multiple of the last coordinate, then the marks.
* `CobordismProgram.Collar.IsWallModel D L μ B`: the conditions on rows and form.
* `CobordismProgram.Collar.wallPatches`, `IsWallModel.family`: the patches and their families.

## Main results

* `IsWallModel.hasCollar_family`, `IsWallModel.fst_eq_zero_of_isCentre`.
* `IsWallModel.hasCriticalPointsIn_family`, `IsWallModel.isMorseForm_family`,
  `IsWallModel.exists_chart_family`: the data and forms of the model.
-/

open CategoryTheory Simplicial Opposite Set Filter Function Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType CriticalData IsKernelDetermined HasCriticalPointsIn criticalData
  IsFrameChart)
open CobordismGeneral.Sites (labelled value_labelled isPatchOf_labelled)
open CobordismGeneral.Generation (Coord Rows Forms profileTimes profilePatches IsProfileModel
  IsCentre IsReadable IsMorseForm profileDeriv isSmoothAlongFibres_profileTimes
  hasFDerivAt_profileParam isCentre_iff_exists_frameChart)
open CobordismLow.Opens (value)
open CobordismProgram.Transfer (wallMark wallMark_zero wallMark_wallCoords contDiff_wallMark
  eq_of_wallMark_eq eq_zero_of_fderiv_wallMark wallPosition IsWallPositions)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable {d m : ℕ} {P : Type} [TopologicalSpace P]

/-- The positions: a multiple of the last coordinate, then the marks of the coordinates on the
wall. -/
abbrev markPositions (lam : P → ℝ) (q : Coord (d + 1) × P) : Fin (d + 1 + 1) → ℝ :=
  wallPosition lam (fun q ↦ wallMark q.1) q

omit [TopologicalSpace P] in
/-- The first position is the multiple of the last coordinate. -/
theorem markPositions_zero (lam : P → ℝ) (q : Coord (d + 1) × P) :
    markPositions lam q 0 = lam q.2 * q.1 (Fin.last d) := by
  simp [markPositions, wallPosition, wallMark_zero]

variable {m' : ℕ} {k : Fin (d + 1) → ℕ} {A : Patches P (d + 1) m'} {D : MovingGrid P k}
  {lam : P → ℝ}

/-- **These positions suit placed patches of one chart** with the last coordinate bounded. -/
theorem isWallPositions_markPositions (hone : ∀ i i' : Fin A.num, i = i') (hpos : ∀ p, 0 < lam p)
    (hlam : Continuous lam)
    (hR : ∀ i, ∃ R, ∀ q ∈ A.dom i, |lam q.2 * q.1 (Fin.last d)| ≤ R) :
    IsWallPositions A lam fun _ q ↦ wallMark q.1 where
  pos := hpos
  continuous := hlam
  apply_zero _ q _ := wallMark_zero q.1
  smooth _ := (IsSmoothAlongFibres.of_contDiff contDiff_wallMark).mono (subset_univ _)
  bounded _ := (Metric.isBounded_closedBall (x := (0 : Fin (d + 1 + 1) → ℝ))
      (r := 0 + Real.pi)).subset <| by
    rintro _ ⟨q, -, rfl⟩
    rw [mem_closedBall_zero_iff]
    simpa [wallMark] using Patches.norm_markPoint_le 0 (wallCoords q.1)
  bounded_last := hR
  inj _ _ e hN _ := ⟨hone _ _, eq_of_wallMark_eq e hN⟩
  immersive _ _ _ _ e hN _ := eq_zero_of_fderiv_wallMark e hN

/-- The new positions, read off the marked points of a model. -/
def wallOfMark (lam : P → ℝ) (z : ((Fin (d + 1 + 1) → ℝ) × Coord (d + 1)) × P) :
    Fin (d + 1 + 1) → ℝ :=
  Fin.cons (lam z.2 * Real.tan (z.1.1 (Fin.last d).succ))
    fun r ↦ if r = Fin.last d then 0 else z.1.1 r.succ

omit [TopologicalSpace P] in
/-- Read off the marked point they are the positions. -/
theorem wallOfMark_markPoint (lam : P → ℝ) (u t : Coord (d + 1)) (p : P) :
    wallOfMark lam ((Patches.markPoint 0 u, t), p) = markPositions lam (u, p) := by
  refine funext fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r
  · simp only [wallOfMark, markPositions_zero, Patches.markPoint, Fin.cons_zero, Fin.cons_succ,
      Real.tan_arctan]
  · rcases eq_or_ne r (Fin.last d) with rfl | hr
    · simp [wallOfMark, markPositions, wallPosition, wallMark, Patches.markPoint, wallCoords_last]
    · simp [wallOfMark, markPositions, wallPosition, wallMark, Patches.markPoint, wallCoords, hr]

/-- Where the last mark is in range they are smooth. -/
theorem isSmoothAlongFibres_wallOfMark (hlam : Continuous lam) :
    IsSmoothAlongFibres (wallOfMark (d := d) lam)
      {z | Real.cos (z.1.1 (Fin.last d).succ) ≠ 0} := by
  have hW : IsOpen ({x | Real.cos (x.1 (Fin.last d).succ) ≠ 0} :
      Set ((Fin (d + 1 + 1) → ℝ) × Coord (d + 1))) := isOpen_ne_fun (by fun_prop) continuous_const
  have hg : ContDiffOn ℝ ∞ (fun x : (Fin (d + 1 + 1) → ℝ) × Coord (d + 1) ↦
      (Fin.cons (Real.tan (x.1 (Fin.last d).succ))
        (fun r ↦ if r = Fin.last d then 0 else x.1 r.succ) : Fin (d + 1 + 1) → ℝ))
      {x | Real.cos (x.1 (Fin.last d).succ) ≠ 0} := fun x hx ↦ by
    refine (contDiffAt_pi.2 fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r).contDiffWithinAt
    · simp only [Fin.cons_zero]
      exact (Real.contDiffAt_tan.2 hx).comp
        (f := fun w : (Fin (d + 1 + 1) → ℝ) × Coord (d + 1) ↦ w.1 (Fin.last d).succ) x
        (by fun_prop)
    · simp only [Fin.cons_succ]
      by_cases hr : r = Fin.last d
      · simp [hr, contDiffAt_const]
      · simp only [if_neg hr]
        fun_prop
  have hG : IsSmoothAlongFibres (fun z : ((Fin (d + 1 + 1) → ℝ) × Coord (d + 1)) × P ↦
      (Fin.cons (Real.tan (z.1.1 (Fin.last d).succ))
        (fun r ↦ if r = Fin.last d then 0 else z.1.1 r.succ) : Fin (d + 1 + 1) → ℝ))
      {z | Real.cos (z.1.1 (Fin.last d).succ) ≠ 0} :=
    isSmoothAlongFibres_iff_forall.2 fun j ↦
      (IsContDiffAlongFibres.of_contDiffOn (P := P) (k := j) hW
        (hg.of_le (WithTop.coe_le_coe.2 le_top))).mono fun z hz ↦ ⟨hz, trivial⟩
  have hl : IsSmoothAlongFibres (fun z : (Fin (d + 1 + 1) → ℝ) × P ↦
      (Function.update z.1 0 (lam z.2 * z.1 0) : Fin (d + 1 + 1) → ℝ)) univ :=
    IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (Fin (d + 1 + 1) → ℝ) × ℝ ↦
        (Function.update z.1 0 (z.2 * z.1 0) : Fin (d + 1 + 1) → ℝ))
      (contDiff_pi.2 fun r ↦ by
        rcases eq_or_ne r 0 with rfl | hr
        · simp only [Function.update_self]
          fun_prop
        · simp only [Function.update_of_ne hr]
          fun_prop) hlam univ
  refine (hl.comp hG (isOpen_ne_fun (by fun_prop) continuous_const) isOpen_univ
    (mapsTo_univ _ _)).congr (isOpen_ne_fun (by fun_prop) continuous_const) fun z _ ↦ ?_
  refine funext fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r <;> simp [wallOfMark]

/-- Rows and form of the wall and the line of the last coordinate: the rows do not see it, the
form is that of the wall plus its square, and it is bounded over the box. -/
structure IsWallModel {k : Fin (d + 1) → ℕ} (D : MovingGrid P k) (L : Rows P d)
    (μ : Coord d × P → ℝ) (B : Forms P d) : Prop where
  /-- The rows see the wall only. -/
  rows_eq : ∀ p u, L p (wallCoords u) = L p u
  /-- The form is that of the wall plus the square of the last coordinate. -/
  form_eq : ∀ p u, B p u u = B p (wallCoords u) (wallCoords u) + u (Fin.last d) ^ 2
  /-- The last coordinate is bounded over the box. -/
  bounded : ∃ R, ∀ q, profileTimes L μ B q ∈ D.span q.2 → |q.1 (Fin.last d)| ≤ R

variable {k : Fin (d + 1) → ℕ} {D : MovingGrid P k} {L : Rows P d} {μ : Coord d × P → ℝ}
  {B : Forms P d}

namespace IsWallModel

/-- The conditions pass to reindexed intervals. -/
theorem reindex (h : IsWallModel D L μ B) {k' : Fin (d + 1) → ℕ}
    (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) : IsWallModel (D.reindex θ) L μ B :=
  ⟨h.rows_eq, h.form_eq,
    h.bounded.imp fun _ hR q hq ↦ hR q (D.span_reindex_subset θ q.2 hq)⟩

variable (h : IsWallModel D L μ B)
include h

/-- Pairing with the last coordinate vector gives twice the last coordinate. -/
theorem form_single (p : P) (u : Coord (d + 1)) :
    B p u (Pi.single (Fin.last d) 1) + B p (Pi.single (Fin.last d) 1) u = 2 * u (Fin.last d) := by
  set e : Coord (d + 1) := Pi.single (Fin.last d) 1 with he
  have hw : ∀ t : ℝ, wallCoords (u + t • e) = wallCoords u := fun t ↦ funext fun r ↦ by
    rcases eq_or_ne r (Fin.last d) with rfl | hr
    · simp [wallCoords_last]
    · simp [wallCoords, hr, e]
  have h1 := h.form_eq p (u + (1 : ℝ) • e)
  have h2 := h.form_eq p (u + (-1 : ℝ) • e)
  rw [hw] at h1 h2
  simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Pi.add_apply, e, Pi.single_eq_same] at h1 h2
  rw [← he] at h1 h2
  linear_combination (1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2

/-- The rows kill the last coordinate vector. -/
theorem rows_single (p : P) : L p (Pi.single (Fin.last d) 1) = 0 := by
  rw [← h.rows_eq, show wallCoords (Pi.single (Fin.last d) 1 : Coord (d + 1)) = 0 from
    funext fun r ↦ by
      rcases eq_or_ne r (Fin.last d) with rfl | hr
      · simp [wallCoords_last]
      · simp [wallCoords, hr], map_zero]

/-- Along the last coordinate the last time moves by its square. -/
theorem profileTimes_eq (q : Coord (d + 1) × P) :
    profileTimes L μ B q = Function.update (profileTimes L μ B (wallCoords q.1, q.2)) (Fin.last d)
      (profileTimes L μ B (wallCoords q.1, q.2) (Fin.last d) + q.1 (Fin.last d) ^ 2) := by
  refine funext fun r ↦ ?_
  cases r using Fin.lastCases with
  | last =>
    simp only [Function.update_self, CobordismGeneral.Generation.profileTimes_last, h.rows_eq]
    rw [h.form_eq q.2 q.1, ← add_assoc]
  | cast i =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
    simp [h.rows_eq]

end IsWallModel

variable {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}

variable (L μ B D F o) in
/-- The patches of a model with the positions of the wall. -/
abbrev wallPatches : Patches P (d + 1) m :=
  Transfer.wallPatches (profilePatches L μ B D F o) (fun _ ↦ 1) fun _ q ↦ wallMark q.1

/-- The positions suit the model. -/
theorem IsWallModel.isWallPositions (hW : IsWallModel D L μ B) :
    IsWallPositions (profilePatches L μ B D F o) (fun _ ↦ 1) fun _ q ↦ wallMark q.1 :=
  isWallPositions_markPositions (A := profilePatches L μ B D F o)
    (fun i i' ↦ (CobordismLow.Sites.subsingleton_toList o).elim i i') (fun _ ↦ one_pos)
    continuous_const fun _ ↦ hW.bounded.imp fun _ hR q hq ↦ by simpa using hR q hq

/-- **The patches are placed.** -/
theorem IsWallModel.isPlaced [T2Space P] (hW : IsWallModel D L μ B)
    (h : IsProfileModel D L μ B F o) : (wallPatches D L μ B F o).IsPlaced D :=
  hW.isWallPositions.isPlaced h.isPlaced

variable [T2Space P] {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (hW : IsWallModel D L μ B) (h : IsProfileModel D L μ B F o)
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

namespace IsWallModel

/-- The labelled family of a model with the positions of the wall. -/
def family : StructuredFamily (fieldStructure (labelType (d + 1))) m k a :=
  labelled (hW.isPlaced h) (tag := fun _ ↦ tag) (fun _ ↦ ha) g

/-- Its points are those of the model with new positions. -/
theorem exists_corresponding (y : (hW.family h ha g).family.total) :
    ∃ (i : Fin o.toList.length) (u : Coord (d + 1)) (x : (h.family ha g).family.total),
      (∀ j, j = i) ∧ profileTimes L μ B (u, g x.1.2) ∈ D.span (g x.1.2) ∧
      (profilePatches L μ B D F o).point i (u, g x.1.2) = x.1.1 ∧
      (wallPatches D L μ B F o).point i (u, g x.1.2) = y.1.1 ∧ y.1.2 = x.1.2 := by
  obtain ⟨i, u, hu, he⟩ := ((hW.isPlaced h).mem_total_family_iff g y.1).1 y.2
  exact ⟨i, u, ⟨((profilePatches L μ B D F o).point i (u, g y.1.2), y.1.2),
      (h.isPlaced.mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩⟩,
    fun j ↦ (CobordismLow.Sites.subsingleton_toList o).elim j i, hu, rfl, he, rfl⟩

/-- **It has a standard collar along the wall**, with the standard frame. -/
theorem hasCollar_family (hF : ∀ q j, F q j = Pi.single j 1) :
    HasCollar (hW.family h ha g) := by
  refine (hW.isWallPositions.isCollarPatches h.isPlaced (fun i q _ _ ↦ Eventually.of_forall
    fun q' ↦ ⟨(wallMark_wallCoords q'.1).symm, ?_⟩) (fun i q _ _ j ↦ ?_)
    fun i q _ _ ↦ ⟨1, one_pos, hF q _⟩).hasCollar_labelled (hW.isPlaced h) _ g
  · show Function.update (profileTimes L μ B q') (Fin.last d)
      (profileTimes L μ B q' (Fin.last d) - (1 * q'.1 (Fin.last d)) ^ 2) =
        profileTimes L μ B (wallCoords q'.1, q'.2)
    rw [hW.profileTimes_eq q']
    simp
  · show F q j.castSucc (Fin.last d) = 0
    rw [hF, Pi.single_apply, if_neg]
    exact (Fin.castSucc_lt_last j).ne'

/-- **Its centres are on the wall.** -/
theorem fst_eq_zero_of_isCentre (y : (hW.family h ha g).family.total)
    (hy : IsCentre (hW.family h ha g) y.1.1 y.1.2) : y.1.1.1 0 = 0 := by
  obtain ⟨i, u, x, hone, hu, hx, hy', hs⟩ := hW.exists_corresponding h ha g y
  have hcx := (isCentre_reposition_iff h.isPlaced (hW.isPlaced h) (fun _ ↦ ha) g hone hu hx hy'
    hs).1 hy
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ x).1 hcx
  obtain ⟨h₀, -⟩ := h.data_of_criticalChart (tag := fun _ ↦ tag) (fun _ ↦ ha) g x hc hcrit hu hx
  have h₁ := h₀ (Pi.single (Fin.last d) 1)
  rw [CobordismGeneral.Generation.profileDeriv_last, hW.rows_single, map_zero, zero_add,
    hW.form_single] at h₁
  rw [← hy', hW.isWallPositions.point_fst_zero hu]
  linarith

/-- **It keeps the classes of critical data.** -/
theorem hasCriticalPointsIn_family {Q : CriticalData (d + 1) → Prop} (hQ : IsKernelDetermined Q)
    (hσ : HasCriticalPointsIn Q (h.family ha g)) :
    HasCriticalPointsIn Q (hW.family h ha g) := fun y ↦ by
  obtain ⟨i, u, x, hone, hu, hx, hy, hs⟩ := hW.exists_corresponding h ha g y
  exact (isCriticalIn_reposition_iff h.isPlaced (hW.isPlaced h) (fun _ ↦ ha) g hone hu hx hy hs
    hQ).2 (hσ x)

/-- **It keeps Morse forms.** -/
theorem isMorseForm_family {j : ℕ} (ho : o.isSome)
    (hσ : IsMorseForm j (h.family ha g).family.total univ) :
    IsMorseForm j (hW.family h ha g).family.total univ := by
  obtain ⟨β, rfl⟩ := Option.isSome_iff_exists.1 ho
  exact isMorseForm_reposition h.isPlaced (hW.isPlaced h) (fun _ ↦ ha) g (i := (0 : Fin 1))
    (fun j ↦ Subsingleton.elim (α := Fin 1) j 0) (G := wallOfMark (d := d) fun _ ↦ (1 : ℝ))
    (O := {z | Real.cos (z.1.1 (Fin.last d).succ) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) (isSmoothAlongFibres_wallOfMark continuous_const)
    (fun q _ ↦ ⟨by simp [Patches.markPoint, (Real.cos_arctan_pos _).ne'],
      (wallOfMark_markPoint _ q.1 _ q.2).symm⟩) hσ

/-- **It keeps readings at critical charts**: a chart of the model with given readable data gives
one on the wall of the new family with the same reading. -/
theorem exists_chart_family {Y : Type} [TopologicalSpace Y] {R : CriticalData (d + 1) → Prop}
    {f : CriticalData (d + 1) → Y} (hf : IsReadable R f) {x : (h.family ha g).family.total}
    {c : Coord (d + 1) → Bordism.Ambient (d + 1)}
    (hc : IsFrameChart (fibre (h.family ha g).family.total x.1.2) x.1.1
      (value (h.family ha g) x).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last d)) 0 = 0)
    (hR : R (criticalData c (value (h.family ha g) x).2)) :
    ∃ (y : (hW.family h ha g).family.total) (c' : Coord (d + 1) → Bordism.Ambient (d + 1)),
      y.1.2 = x.1.2 ∧ y.1.1.1 0 = 0 ∧
        IsFrameChart (fibre (hW.family h ha g).family.total y.1.2) y.1.1
          (value (hW.family h ha g) y).1 c' ∧
        fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last d)) 0 = 0 ∧
        R (criticalData c' (value (hW.family h ha g) y).2) ∧
        f (criticalData c' (value (hW.family h ha g) y).2) =
          f (criticalData c (value (h.family ha g) x).2) := by
  obtain ⟨i, u, hu, hx⟩ := (h.isPlaced.mem_total_family_iff g x.1).1 x.2
  let y : (hW.family h ha g).family.total :=
    ⟨((wallPatches D L μ B F o).point i (u, g x.1.2), x.1.2),
      ((hW.isPlaced h).mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩⟩
  have hone : ∀ j, j = i := fun j ↦ (CobordismLow.Sites.subsingleton_toList o).elim j i
  obtain ⟨c₁, c₂, h₁, h₂, hlab, ht⟩ := exists_frameCharts_reposition h.isPlaced (hW.isPlaced h)
    (fun _ ↦ ha) g hone hu hx (y := y) rfl rfl
  have h₁c := critical_congr hc h₁ hcrit
  have h₂c : fderiv ℝ (fun ξ ↦ (c₂ ξ).2 (Fin.last d)) 0 = 0 := by
    rw [funext fun ξ ↦ congrFun (congrFun ht ξ) (Fin.last d)]
    exact h₁c
  have hd : criticalData c₂ (value (hW.family h ha g) y).2 =
      criticalData c₁ (value (h.family ha g) x).2 := criticalData_congr_snd ht hlab
  refine ⟨y, c₂, rfl, hW.fst_eq_zero_of_isCentre h ha g y
    ((isCentre_iff_exists_frameChart _ y).2 ⟨c₂, h₂, h₂c⟩), h₂, h₂c, ?_, ?_⟩
  · rw [hd]
    exact (CobordismGeneral.Generation.criticalData_congr hf.isKernelDetermined x hc h₁ hcrit
      h₁c).1 hR
  · rw [hd]
    exact (CobordismGeneral.Generation.criticalData_congr (hf.isKernelDetermined_value _) x hc h₁
      hcrit h₁c).1 rfl

end IsWallModel

end CobordismProgram.Collar
