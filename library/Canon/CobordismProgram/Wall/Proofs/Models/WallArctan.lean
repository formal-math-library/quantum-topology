import Canon.CobordismProgram.Wall.Proofs.Collar.Arctan.Band
import Canon.CobordismProgram.Wall.Proofs.Models.StarPositions
import Canon.CobordismProgram.Wall.Proofs.Models.WallPositions

/-!
# Models on the wall are models pulled back along the arctangent

Putting the last coordinate in the first position and its mark to zero is what the pullback along
the arctangent does to the positions of a model, and it keeps times, frames and labels.  So the
family of a model with the positions of the wall is the pullback of the family of the model, and
what pullbacks keep, the models on the wall keep.

## Main results

* `CobordismProgram.Collar.arctanPlace_wallPatches`: the positions correspond.
* `IsWallModel.isInBand_family`: the models are in the band.
* `IsWallModel.family_eq_arctanStructured`: the families agree.
* `IsWallModel.hasCriticalPointsIn_of_family`, `IsWallModel.starData_family`: data of the models
  from those on the wall and star charts on the wall.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismGeneral (labelType CriticalData IsKernelDetermined HasCriticalPointsIn)
open CobordismGeneral.Sites (value_labelled eq_labelled)
open CobordismGeneral.Generation (Coord Rows Forms profileTimes profilePatches IsProfileModel)
open CobordismLow.Opens (value)
open CobordismProgram.Transfer (wallMark wallPosition)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Collar

variable {d m : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (d + 1) → ℕ} {D : MovingGrid P k}
  {L : Rows P d} {μ : Coord d × P → ℝ} {B : Forms P d}
  {F : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)} {o : Option (Fin m)}

/-- **The positions of the wall go to those of the model.** -/
theorem arctanPlace_wallPatches (i : Fin (profilePatches L μ B D F o).num)
    (q : Coord (d + 1) × P) :
    arctanPlace d ((wallPatches D L μ B F o).point i q) =
      (profilePatches L μ B D F o).point i q := by
  have hf : ∀ {N : ℕ} (x : Fin N → ℝ) (t : Coord (d + 1)) (j : ℕ),
      (inclLinear (d + 1) N (x, t)).1 j = if hj : j < N then x ⟨j, hj⟩ else 0 := fun x t j ↦ by
    split_ifs with hj <;> simp [inclLinear, hj]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  change (arctanPlace d (inclLinear (d + 1) (d + 1 + 1) (_, _))).1 j =
    (inclLinear (d + 1) (d + 1 + 1) (Patches.markPoint 0 q.1, _)).1 j
  rcases j with _ | r
  · rw [arctanPlace_zero, hf, hf, dif_pos (Nat.lt_succ_self _), dif_pos (Nat.succ_pos _),
      show (⟨d + 1, Nat.lt_succ_self _⟩ : Fin (d + 1 + 1)) = (Fin.last d).succ from rfl]
    simp [wallPosition, wallMark, Patches.markPoint, wallCoords_last]
  rcases eq_or_ne r d with rfl | hr
  · rw [arctanPlace_last, hf, hf, dif_pos (Nat.succ_pos _), dif_pos (Nat.lt_succ_self _),
      show (⟨r + 1, Nat.lt_succ_self _⟩ : Fin (r + 1 + 1)) = (Fin.last r).succ from rfl]
    simp [wallPosition, wallMark, Patches.markPoint]
  rw [arctanPlace_of_ne d _ r.succ_ne_zero (by omega), hf, hf]
  by_cases hj : r < d + 1
  · rw [dif_pos (Nat.succ_lt_succ hj), dif_pos (Nat.succ_lt_succ hj),
      show (⟨r + 1, Nat.succ_lt_succ hj⟩ : Fin (d + 1 + 1)) = Fin.succ ⟨r, hj⟩ from rfl]
    have hne : (⟨r, hj⟩ : Fin (d + 1)) ≠ Fin.last d := fun e ↦ hr (congrArg Fin.val e)
    simp only [wallPosition, wallMark, Patches.markPoint, wallCoords, Pi.add_apply, Fin.cons_succ,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero, Function.update_of_ne hne]
  · rw [dif_neg (by omega), dif_neg (by omega)]

/-- A point of the wall is one under the change exactly when it goes to it. -/
theorem point_wallPatches_eq_iff (i : Fin (profilePatches L μ B D F o).num)
    (q : Coord (d + 1) × P) (z : Bordism.Ambient (d + 1)) :
    (wallPatches D L μ B F o).point i q = z ↔
      (profilePatches L μ B D F o).point i q = arctanPlace d z := by
  rw [← arctanPlace_wallPatches]
  exact (arctanPlace_injective d).eq_iff.symm

namespace IsWallModel

variable [T2Space P] {tag : Coord (d + 1) × P → Fin (d + 1) → Coord (d + 1)}
  (hW : IsWallModel D L μ B) (h : IsProfileModel D L μ B F o)
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P))

include hW in
/-- **The families of a model of the wall are in the band.** -/
theorem isInBand_family : IsInBand (h.family ha g).family := by
  obtain ⟨R, hR⟩ := hW.bounded
  refine ⟨Real.arctan R, Real.arctan_lt_pi_div_two R, fun p hp ↦ ?_⟩
  obtain ⟨i, u, hu, he⟩ := (h.isPlaced.mem_total_family_iff g p).1 hp
  obtain ⟨hl, hr⟩ := abs_le.1 (hR (u, g p.2) hu)
  rw [← he, ← arctanPlace_wallPatches, arctanPlace_last,
    hW.isWallPositions.point_fst_zero hu, one_mul]
  exact abs_le.2 ⟨Real.arctan_neg R ▸ Real.arctan_mono hl, Real.arctan_mono hr⟩

include hW h in
/-- The derivative of the patch on the wall goes to that of the model. -/
theorem arctanRate_deriv_wallPatches (i : Fin (profilePatches L μ B D F o).num) {u : Coord (d + 1)}
    {p : P} (hu : (u, p) ∈ (profilePatches L μ B D F o).dom i) (v : Coord (d + 1)) :
    arctanRate d (u (Fin.last d))
        (inclLinear (d + 1) (d + 1 + 1) ((wallPatches D L μ B F o).deriv i (u, p) v)) =
      inclLinear (d + 1) (d + 1 + 1) ((profilePatches L μ B D F o).deriv i (u, p) v) := by
  obtain ⟨Ψ, hΨ, hpt, hdΨ⟩ := exists_chartMap (n := d) (l := 0) (N := d + 1 + 1) le_rfl
  have hp : ∀ q, Ψ ((wallPatches D L μ B F o).param i q) = (profilePatches L μ B D F o).param i q :=
    fun q ↦ by
      apply Function.LeftInverse.injective projLinear_inclLinear
      have e := congrArg Prod.fst
        (hpt ((wallPatches D L μ B F o).param i q, stdSimplex.vertex 0))
      rw [inclPoint_eq, inclPoint_eq] at e
      exact e.symm.trans (arctanPlace_wallPatches i q)
  set x := (wallPatches D L μ B F o).param i (u, p)
  have hW' : HasFDerivAt (fun u ↦ (wallPatches D L μ B F o).param i (u, p))
      ((wallPatches D L μ B F o).deriv i (u, p)) u :=
    ((hW.isPlaced h).smooth i).hasFDerivAt hu
  have hA : HasFDerivAt (fun u ↦ (profilePatches L μ B D F o).param i (u, p))
      ((profilePatches L μ B D F o).deriv i (u, p)) u :=
    (h.isPlaced.smooth i).hasFDerivAt hu
  have hcomp := ((hΨ.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.comp u hW'
  rw [hA.unique (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ (hp (u, p)).symm)),
    ContinuousLinearMap.comp_apply]
  have hx : (inclLinear (d + 1) (d + 1 + 1) x).1 0 = u (Fin.last d) :=
    (hW.isWallPositions.point_fst_zero hu).trans (one_mul _)
  rw [← hx]
  exact (hdΨ (x, stdSimplex.vertex 0) _).symm

/-- **The models on the wall are the models pulled back along the arctangent.** -/
theorem family_eq_arctanStructured (hb : IsInBand (h.family ha g).family) :
    hW.family h ha g = arctanStructured (h.family ha g) hb := by
  refine (eq_labelled (hW.isPlaced h) (tag := fun _ ↦ tag) (fun _ ↦ ha) g rfl
    (fun β ↦ Set.ext fun p ↦ ?_) fun i u p hu he ↦ ?_).symm
  · change arctanPoint d p ∈
      (profilePatches L μ B D F o).piece g (fun i ↦ o.toList.get i = β) ↔ _
    refine (((profilePatches L μ B D F o).mem_piece_iff g _ (arctanPoint d p)).trans ?_).trans
      ((wallPatches D L μ B F o).mem_piece_iff g _ p).symm
    exact exists₂_congr fun i u ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      (point_wallPatches_eq_iff i _ _).symm
  · have hx : (profilePatches L μ B D F o).point i (u, g p.1.2) = arctanPlace d p.1.1 :=
      (point_wallPatches_eq_iff i _ _).1 he
    have h0 : p.1.1.1 0 = u (Fin.last d) := by
      rw [← he, hW.isWallPositions.point_fst_zero hu, one_mul]
    have hp' := (Set.ext_iff.1 (total_arctanFamily _ hb) p.1).1 p.2
    change (labelType (d + 1)).map (tanRate d (p.1.1.1 0))
      (value (h.family ha g) ⟨arctanPoint d p.1, hp'⟩) = _
    unfold IsProfileModel.family
    rw [value_labelled h.isPlaced (tag := fun _ ↦ tag) (fun _ ↦ ha) g ⟨arctanPoint d p.1, hp'⟩
      hu hx]
    refine Prod.ext (funext fun r ↦ ?_) rfl
    show tanRate d _ (inclLinear (d + 1) (d + 1 + 1) _) = inclLinear (d + 1) (d + 1 + 1) _
    rw [h0]
    refine (congrArg (tanRate d _) (arctanRate_deriv_wallPatches hW h i hu
      (F (u, g p.1.2) r)).symm).trans ?_
    exact tanRate_arctanRate d _ _

include hW in
/-- **Data of the family on the wall are data of the model.** -/
theorem hasCriticalPointsIn_of_family {Q : CriticalData (d + 1) → Prop} (hQ : IsKernelDetermined Q)
    (hσ : HasCriticalPointsIn Q (hW.family h ha g)) :
    HasCriticalPointsIn Q (h.family ha g) := fun x ↦ by
  obtain ⟨i, u, hu, hx⟩ := (h.isPlaced.mem_total_family_iff g x.1).1 x.2
  let y : (hW.family h ha g).family.total :=
    ⟨((wallPatches D L μ B F o).point i (u, g x.1.2), x.1.2),
      ((hW.isPlaced h).mem_total_family_iff g _).2 ⟨i, u, hu, rfl⟩⟩
  exact (isCriticalIn_reposition_iff h.isPlaced (hW.isPlaced h) (fun _ ↦ ha) g
    (fun l ↦ (CobordismLow.Sites.subsingleton_toList o).elim l i) hu hx (y := y) rfl rfl hQ).1
      (hσ y)

end IsWallModel

section Star

variable [T2Space P] {j : ℕ} {k : Fin (j + 1 + 1) → ℕ} {D : MovingGrid P k} {L : Rows P (j + 1)}
  {μ : Coord (j + 1) × P → ℝ} {B : Forms P (j + 1)}
  {F : Coord (j + 1 + 1) × P → Fin (j + 1 + 1) → Coord (j + 1 + 1)}
  {tag : Coord (j + 1 + 1) × P → Fin (j + 1 + 1) → Coord (j + 1 + 1)}
  (hW : IsWallModel D L μ B) (h : IsProfileModel D L μ B F o)
  (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2}) {a : SimplexCategory}
  (g : C(Canon.TopologicalSimplex a.len, P)) {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}

/-- **Star charts of a model give star charts on the wall.** -/
theorem IsWallModel.starData_family (ho : o.isSome)
    (C : CobordismGeneral.Generation.BirthChart p Q (h.family ha g))
    (hσ : HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
      J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (h.family ha g)) :
    Nonempty (CobordismGeneral.Generation.BirthChart p Q (hW.family h ha g)) ∧
      HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (hW.family h ha g) := by
  obtain ⟨β, rfl⟩ := Option.isSome_iff_exists.1 ho
  exact starData_reposition h.isPlaced (hW.isPlaced h) (fun _ ↦ ha) g (i := (0 : Fin 1))
    (fun l ↦ Subsingleton.elim (α := Fin 1) l 0) (G := wallOfMark (d := j + 1) fun _ ↦ (1 : ℝ))
    (O := {z | Real.cos (z.1.1 (Fin.last (j + 1)).succ) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const) (isSmoothAlongFibres_wallOfMark continuous_const)
    (fun q _ ↦ ⟨by simp [Patches.markPoint, (Real.cos_arctan_pos _).ne'],
      (wallOfMark_markPoint _ q.1 _ q.2).symm⟩) C hσ

end Star

end CobordismProgram.Collar
