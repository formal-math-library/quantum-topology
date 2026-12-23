/-
The flattened reading of a graph cut along a separating sphere.
-/
import Canon.Bridge.Proofs.CGP.SphereSum.StagedLinks
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Collar
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SumFigureCut
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace
import Canon.Lyubashenko.Proofs.Bichrome.SurgeryLaws
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Faces
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Lagrange

/-!
# The flat reading of a separating cut

A reading of a graph cut along a separating sphere crossed by a row shows in the collar the rays
of the legs.  Pulled back by the box and framed anew, it runs along the lanes of the row, framed
in the plane, and this changes nothing up to isotopy beside the link.

## Main results

* `DGGPR.SphereSum.IsSumFigureCut.apply_collar_mem_carrier_iff`: the points in the collar.
* `DGGPR.SphereSum.IsSumFigureCut.exists_flatReading`: the flattened reading.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function Module RibbonGraphB DGGPR.Spanning
open Canon (ClosedEmbeddedRibbonGraph CouponColour AmbientIsotopy SpatialFramedLink collarShell)
open Canon.Skein (RibbonPicture IsStraightRow columnBox)
open Canon.Skein.RibbonLevel (lineRibbons lineFraming)
open RibbonSkein.OtherBridge (labelArrow frame3)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Space

/-- The differential on the vectors of space. -/
private abbrev dmap {X Y : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [TopologicalSpace Y]
    [ChartedSpace E3 Y] (F : X → Y) (x : X) (w : E3) : E3 :=
  mfderiv (𝓡 3) (𝓡 3) F x w

private theorem dmap_comp {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    [TopologicalSpace Y] [ChartedSpace E3 Y] [TopologicalSpace Z] [ChartedSpace E3 Z]
    {g : Y → Z} {F : X → Y} {x : X} (hg : MDifferentiableAt (𝓡 3) (𝓡 3) g (F x))
    (hF : MDifferentiableAt (𝓡 3) (𝓡 3) F x) (w : E3) :
    dmap (g ∘ F) x w = dmap g (F x) (dmap F x w) :=
  DFunLike.congr_fun (mfderiv_comp x hg hF) w

private theorem dmap_congr {X Y : Type*} [TopologicalSpace X] [ChartedSpace E3 X]
    [TopologicalSpace Y] [ChartedSpace E3 Y] {F F' : X → Y} {x : X} (h : F =ᶠ[𝓝 x] F') (w : E3) :
    dmap F x w = dmap F' x w :=
  DFunLike.congr_fun h.mfderiv_eq w

private theorem mfderiv_comp_linear {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {φ : E3 → Y} (A : ℝ × ℝ × ℝ →L[ℝ] E3) {p : ℝ × ℝ × ℝ}
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ (A p)) (d : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => φ (A q)) p d : E3) = dmap φ (A p) (A d) := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) A p :=
    mdifferentiableAt_iff_differentiableAt.2 A.differentiableAt
  have h := DFunLike.congr_fun (mfderiv_comp p hφ hA) d
  rw [mfderiv_eq_fderiv, A.fderiv] at h
  exact h

private theorem norm_ray {x s : ℝ} (c : ℝ) (hc : c ^ 2 = 1) (hs : 0 ≤ s) :
    ‖s • (!₂[x, c, 0] : E3)‖ = s * √(1 + x ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, hc, add_comm]

/-- The turn carries a ray of the lower half of the plane onto one of the upper half. -/
private theorem sphereTurn_ray (x : ℝ) {c s : ℝ} (hc : c ^ 2 = 1) :
    Canon.sphereTurn (s • (!₂[x, c, 0] : E3)) = (4 / (s * (1 + x ^ 2))) • !₂[x, -c, 0] := by
  have hn : ‖s • (!₂[x, c, 0] : E3)‖ ^ 2 = s ^ 2 * (1 + x ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, hc, add_comm]
  have hm : Canon.ModifiedStrand.mirror (!₂[x, c, 0] : E3) = !₂[x, -c, 0] := by
    rw [Canon.ModifiedStrand.mirror_apply_o]
    simp
  rw [Canon.sphereTurn, hn, map_smul, hm, smul_smul]
  congr 1
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · field_simp

/-- On a ray of the lower half the turn reverses the ray and keeps the normal of the plane. -/
private theorem fderiv_sphereTurn_ray (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    fderiv ℝ Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) !₂[x, -1, 0] =
        (-(4 / (s ^ 2 * (1 + x ^ 2)))) • !₂[x, 1, 0] ∧
      fderiv ℝ Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) !₂[0, 0, 1] =
        (4 / (s ^ 2 * (1 + x ^ 2))) • !₂[0, 0, 1] := by
  have hv : s • (!₂[x, -1, 0] : E3) ≠ 0 := smul_ne_zero hs fun h => by
    simpa using congrArg (fun q : E3 => q 1) h
  have hd : DifferentiableAt ℝ Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) :=
    differentiableAt_sphereTurn hv
  have hc : 1 + x ^ 2 ≠ 0 := by positivity
  constructor
  · refine (hd.hasFDerivAt.hasLineDerivAt (!₂[x, -1, 0] : E3)).unique ?_
    show HasDerivAt (fun t : ℝ => Canon.sphereTurn
      (s • (!₂[x, -1, 0] : E3) + t • (!₂[x, -1, 0] : E3))) _ 0
    simp only [← add_smul, sphereTurn_ray x (show (-1 : ℝ) ^ 2 = 1 by norm_num), neg_neg]
    have h1 : HasDerivAt (fun t : ℝ => (s + t) * (1 + x ^ 2)) (1 + x ^ 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_add s).mul_const (1 + x ^ 2)
    refine (((hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_div h1 (by simpa using ⟨hs, hc⟩)).smul_const
      (!₂[x, 1, 0] : E3)).congr_deriv ?_
    congr 1
    simp
    field_simp
  · refine (hd.hasFDerivAt.hasLineDerivAt (!₂[0, 0, 1] : E3)).unique ?_
    show HasDerivAt (fun t : ℝ => Canon.sphereTurn
      (s • (!₂[x, -1, 0] : E3) + t • (!₂[0, 0, 1] : E3))) _ 0
    have he : ∀ t : ℝ, Canon.sphereTurn (s • (!₂[x, -1, 0] : E3) + t • (!₂[0, 0, 1] : E3)) =
        (4 / (s ^ 2 * (1 + x ^ 2) + t ^ 2)) • (s • !₂[x, 1, 0] + t • !₂[0, 0, 1]) := fun t => by
      have hn : ‖(s • (!₂[x, -1, 0] : E3) + t • (!₂[0, 0, 1] : E3))‖ ^ 2 =
          s ^ 2 * (1 + x ^ 2) + t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three]
        ring
      rw [Canon.sphereTurn, hn, Canon.ModifiedStrand.mirror_apply_o]
      congr 1
      ext i
      fin_cases i <;> simp
    simp only [he]
    have h1 : HasDerivAt (fun t : ℝ => s ^ 2 * (1 + x ^ 2) + t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_add (s ^ 2 * (1 + x ^ 2))
    have h2 : HasDerivAt (fun t : ℝ => s • (!₂[x, 1, 0] : E3) + t • (!₂[0, 0, 1] : E3))
        (!₂[0, 0, 1] : E3) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (!₂[0, 0, 1] : E3)).const_add
        (s • (!₂[x, 1, 0] : E3))
    refine (((hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_div h1
      (by simp [hs, hc])).smul h2).congr_deriv ?_
    simp

end Space

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N₁ N₂ : BordismB.ClosedOrientedManifold 3} {φ₁ : E3 → N₁.carrier} {φ₂ : E3 → N₂.carrier}
  {e₁ : N₁.carrier → M.carrier} {e₂ : N₂.carrier → M.carrier} {TX : InManifold C M.orientation}
  {T₁ : InManifold C N₁.orientation} {T₂ : InManifold C N₂.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}

/-- The turned coordinates as a linear map. -/
private theorem exists_turned : ∃ A : ℝ × ℝ × ℝ →L[ℝ] E3,
    (∀ p, A p = turnedPoint p) ∧
      (∀ (n : ℕ) (j : Fin n), A (legRay n j) = !₂[legPlace n j - 1 / 2, 1, 0]) ∧
      A (0, 0, 1) = -!₂[0, 0, 1] := by
  refine ⟨_root_.Skein.ofCoords3.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (-ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))), fun p => rfl, fun n j => ?_, ?_⟩
  · simp [legRay, _root_.Skein.ofCoords3_apply]
  · ext i
    fin_cases i <;> simp [_root_.Skein.ofCoords3_apply]

private theorem ofCoords3_legRay {n : ℕ} (j : Fin n) :
    _root_.Skein.ofCoords3 (legRay n j) = !₂[legPlace n j - 1 / 2, -1, 0] := by
  rw [_root_.Skein.ofCoords3_apply]
  rfl

variable (h : IsSumFigureCut M N₁ N₂ φ₁ φ₂ e₁ e₂ TX T₁ T₂ (capFigure row hrow u₀)
  (cupFigure row hrow v₀))
include h

private theorem notMem_ball₁ {v : E3} (hv : v ∈ collarShell) : φ₁ v ∉ φ₁ '' closedBall 0 1 := by
  rintro ⟨w, hw, e'⟩
  exact (mem_closedBall_zero_iff.1 (h.cut.injective₁ e' ▸ hw)).not_gt hv.1

private theorem notMem_ball₂ {v : E3} (hv : v ∈ collarShell) : φ₂ v ∉ φ₂ '' closedBall 0 1 := by
  rintro ⟨w, hw, e'⟩
  exact (mem_closedBall_zero_iff.1 (h.cut.injective₂ e' ▸ hw)).not_gt hv.1

/-- No square of the graph meets the glued collar. -/
private theorem coupon_notMem_collar {w : (unitSquare → M.carrier) × Arrow C}
    (hw : w ∈ TX.coupons) (q : unitSquare) {v : E3} (hv : v ∈ collarShell) :
    w.1 q ≠ e₁ (φ₁ v) := by
  intro hq
  have hsub : ∀ {u : E3}, u ∈ collarShell → u ∈ closedBall (0 : E3) 4 \ ball 0 1 := fun {u} hu =>
    ⟨mem_closedBall_zero_iff.2 hu.2.le, fun hb => (mem_ball_zero_iff.1 hb).not_gt hu.1⟩
  rcases h.coupons.subset hw with ⟨w₀, hw₀, hB, -, ρ, hρ, -⟩ | ⟨w₀, hw₀, hB, -, ρ, hρ, -⟩
  · exact h.collar₁ w₀ hw₀ (ρ q) ⟨v, hsub hv,
      (h.cut.injOn₁ (hB _) (notMem_ball₁ h hv) ((hρ q).symm.trans hq)).symm⟩
  · refine h.collar₂ w₀ hw₀ (ρ q) ⟨_, hsub (Canon.sphereTurn_mem_collarShell hv),
      (h.cut.injOn₂ (hB _) (notMem_ball₂ h (Canon.sphereTurn_mem_collarShell hv)) ?_).symm⟩
    exact ((hρ q).symm.trans hq).trans (h.cut.turn v hv)

/-- Over a point of the collar a point of a strand of the graph is on a ray, directed along it
like its end, with the normal on the side of the figure of the first ball. -/
private theorem collar_strand {v : E3} (hv : v ∈ collarShell)
    {z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ TX.strands)
    (hzv : z.1 = e₁ (φ₁ v)) :
    ∃ (j : Fin row.length) (s ρ a l : ℝ), 0 < s ∧ 0 < ρ ∧ 0 < a ∧
      v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] ∧
      (z.2.1 : E3) = dmap (e₁ ∘ φ₁) v
        ((-(outward (row.get j).2 * ρ)) • !₂[legPlace row.length j - 1 / 2, -1, 0]) ∧
      (z.2.2.1 : E3) = dmap (e₁ ∘ φ₁) v
        (a • !₂[0, 0, 1] + l • !₂[legPlace row.length j - 1 / 2, -1, 0]) ∧
      z.2.2.2 = (row.get j).1 := by
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have he₁ : MDifferentiableAt (𝓡 3) (𝓡 3) e₁ (φ₁ v) :=
    (h.cut.exterior₁.isLocalDiffeomorphAt _ (notMem_ball₁ h hv)).mdifferentiableAt htop
  rcases h.strands.subset hz with ⟨z₀, ⟨hz₀, hB⟩, rfl⟩ | ⟨z₀, ⟨hz₀, hB⟩, rfl⟩
  · have hpt : z₀.1 = φ₁ v := h.cut.injOn₁ hB (notMem_ball₁ h hv) hzv
    obtain ⟨q, hq, rfl⟩ := (congrArg Prod.fst h.ball₁).subset
      ⟨hz₀, v, mem_closedBall_zero_iff.2 hv.2.le, hpt.symm⟩
    obtain ⟨j, s, ρ, a, l, hρ, ha, hs, rfl⟩ := (mem_capFigure_fst_iff u₀ q).1 hq
    have hs0 : 0 < s := pos_of_mul_pos_left
      ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) (Real.sqrt_nonneg _)
    have hp : _root_.Skein.ofCoords3 (s • legRay row.length j) = v := h.cut.injective₁ hpt
    have hvs : v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] := by
      rw [← hp, map_smul, ofCoords3_legRay]
    have hd : ∀ d, dmap e₁ (φ₁ (_root_.Skein.ofCoords3 (s • legRay row.length j)))
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun p => φ₁ (_root_.Skein.ofCoords3 p))
          (s • legRay row.length j) d : E3) = dmap (e₁ ∘ φ₁) v (_root_.Skein.ofCoords3 d) := by
      intro d
      refine (congrArg (dmap e₁ _) (mfderiv_comp_linear _root_.Skein.ofCoords3
        ((h.chart₁.1 _).mdifferentiableAt htop) d)).trans ?_
      rw [hp]
      exact (dmap_comp he₁ ((h.chart₁.1 _).mdifferentiableAt htop) _).symm
    refine ⟨j, s, ρ, a, l, hs0, hρ, ha, hvs, (hd _).trans ?_, (hd _).trans ?_, rfl⟩
    · rw [map_smul, ofCoords3_legRay]
    · rw [map_add, map_smul, map_smul, ofCoords3_legRay]
      congr 3
      ext i
      fin_cases i <;> simp [_root_.Skein.ofCoords3_apply]
  · have hv' := Canon.sphereTurn_mem_collarShell hv
    have hpt : z₀.1 = φ₂ (Canon.sphereTurn v) :=
      h.cut.injOn₂ hB (notMem_ball₂ h hv') (hzv.trans (h.cut.turn v hv))
    obtain ⟨q, hq, rfl⟩ := (congrArg Prod.fst h.ball₂).subset
      ⟨hz₀, _, mem_closedBall_zero_iff.2 hv'.2.le, hpt.symm⟩
    obtain ⟨j, s, ρ, a, l, hρ, ha, hs, rfl⟩ := (mem_cupFigure_fst_iff v₀ q).1 hq
    obtain ⟨A, hA, hAray, hAz⟩ := exists_turned
    set x := legPlace row.length j - 1 / 2 with hx
    have hs0 : 0 < s := pos_of_mul_pos_left
      ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) (Real.sqrt_nonneg _)
    set s' := 4 / (s * (1 + x ^ 2)) with hs'
    have hs'0 : 0 < s' := by positivity
    have hp : A (s • legRay row.length j) = Canon.sphereTurn v :=
      (hA _).trans (h.cut.injective₂ hpt)
    have hvs : v = s' • !₂[x, -1, 0] := by
      rw [← Canon.sphereTurn_sphereTurn v, ← hp, map_smul, hAray, sphereTurn_ray x (one_pow 2)]
    have hv0 : v ≠ 0 := fun h0 => by
      have := hv.1
      rw [h0, norm_zero] at this
      linarith
    have he₂ : MDifferentiableAt (𝓡 3) (𝓡 3) e₂ (φ₂ (Canon.sphereTurn v)) :=
      (h.cut.exterior₂.isLocalDiffeomorphAt _ (notMem_ball₂ h hv')).mdifferentiableAt htop
    have hopen : IsOpen collarShell := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
    have heq : (e₁ ∘ φ₁) =ᶠ[𝓝 v] fun x => e₂ (φ₂ (Canon.sphereTurn x)) := by
      filter_upwards [hopen.mem_nhds hv] with x hx using h.cut.turn x hx
    have hd : ∀ d w, A d = fderiv ℝ Canon.sphereTurn v w →
        dmap e₂ (φ₂ (turnedPoint (s • legRay row.length j)))
          (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (φ₂ ∘ turnedPoint) (s • legRay row.length j) d : E3) =
        dmap (e₁ ∘ φ₁) v w := by
      intro d w hdw
      have hT : φ₂ ∘ turnedPoint = fun p => φ₂ (A p) := funext fun p => by simp [hA]
      rw [hT]
      refine (congrArg (dmap e₂ _)
        (mfderiv_comp_linear A ((h.chart₂.1 _).mdifferentiableAt htop) d)).trans ?_
      rw [← hA, hp, hdw, dmap_congr heq]
      have hst := (differentiableAt_sphereTurn hv0).mdifferentiableAt
      refine Eq.symm ((dmap_comp (g := e₂) (F := fun x => φ₂ (Canon.sphereTurn x)) he₂
        (((h.chart₂.1 _).mdifferentiableAt htop).comp v hst) w).trans (congrArg _ ?_))
      refine (dmap_comp (g := φ₂) (F := Canon.sphereTurn) ((h.chart₂.1 _).mdifferentiableAt htop)
        hst w).trans (congrArg _ ?_)
      show (mfderiv (𝓡 3) (𝓡 3) Canon.sphereTurn v w : E3) = _
      rw [mfderiv_eq_fderiv]
      rfl
    obtain ⟨hray, hez⟩ := fderiv_sphereTurn_ray x hs'0.ne'
    rw [← hvs] at hray hez
    set K := 4 / (s' ^ 2 * (1 + x ^ 2)) with hK
    have hK0 : 0 < K := by positivity
    refine ⟨j, s', ρ / K, a / K, -(l / K), hs'0, div_pos hρ hK0, div_pos ha hK0, hvs, hd _ _ ?_,
      hd _ _ ?_, rfl⟩
    · rw [map_smul, map_smul, hAray, hray, smul_smul]
      congr 1
      field_simp
    · rw [map_add, map_smul, map_smul, hAray, hAz, map_add, map_smul, map_smul, hray, hez,
        smul_smul, smul_smul, smul_neg, neg_smul, neg_neg]
      congr 1 <;> congr 1 <;> field_simp

/-- **The points in the collar** of a graph cut with the figures of a row are those of the rays of
the legs. -/
theorem IsSumFigureCut.apply_collar_mem_carrier_iff {v : E3} (hv : v ∈ collarShell) :
    e₁ (φ₁ v) ∈ TX.carrier ↔ ∃ (j : Fin row.length) (s : ℝ), 0 < s ∧
      v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] := by
  rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
  constructor
  · rintro (⟨z, hz, hzv⟩ | hm)
    · obtain ⟨j, s, ρ, a, l, hs, -, -, hvs, -⟩ := collar_strand h hv hz hzv
      exact ⟨j, s, hs, hvs⟩
    · obtain ⟨w, hw, q, hq⟩ := mem_iUnion₂.1 hm
      exact absurd hq (coupon_notMem_collar h hw q hv)
  · rintro ⟨j, s, hs, rfl⟩
    have h4 := hv.2
    have h1 := hv.1
    rw [norm_ray (-1) (by norm_num) hs.le] at h1 h4
    obtain ⟨hz, -⟩ := (congrArg Prod.fst h.ball₁).superset (mem_image_of_mem _
      ((mem_capFigure_fst_iff (hrow := hrow) u₀ _).2 ⟨j, s, 1, 1, 0, one_pos, one_pos,
        ⟨coneRadius_quarter_lt_one.le.trans h1.le, h4.le⟩, rfl⟩))
    have hp : φ₁ (_root_.Skein.ofCoords3 (s • legRay row.length j)) =
        φ₁ (s • !₂[legPlace row.length j - 1 / 2, -1, 0]) := by
      rw [map_smul, ofCoords3_legRay]
    refine Or.inl ⟨_, h.strands.superset (Or.inl (mem_image_of_mem _ ⟨hz, ?_⟩)), congrArg e₁ hp⟩
    show φ₁ (_root_.Skein.ofCoords3 _) ∉ _
    rw [hp]
    exact notMem_ball₁ h hv

variable {w k : ℝ → ℝ} {L : SpatialFramedLink} {F : E3 → M.carrier}

/-- The side of a vector at a point of a ray, seen in the box. -/
private def side (B : E3 → E3) (u a : E3) : ℝ :=
  B u 0 * fderiv ℝ B u a 1 - B u 1 * fderiv ℝ B u a 0

omit h in
private theorem side_add (B : E3 → E3) (u a b : E3) :
    side B u (a + b) = side B u a + side B u b := by
  simp [side]
  ring

omit h in
private theorem side_smul (B : E3 → E3) (u : E3) (c : ℝ) (a : E3) :
    side B u (c • a) = c * side B u a := by
  simp [side]
  ring

/-- Over a point of the collar a strand is along a ray, and a band makes a positive frame with
the direction and the normal exactly when it is on the side of the value `g` at the place. -/
private theorem collar_frame (hF : ∀ v ∈ collarShell, F =ᶠ[𝓝 v] e₁ ∘ φ₁) {g : ℝ → ℝ}
    (hg : ∀ j : Fin row.length, g (legPlace row.length j - 1 / 2) = -outward (row.get j).2)
    {v : E3} (hv : v ∈ collarShell)
    {z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ TX.strands)
    (hzv : z.1 = F v) :
    ∃ (j : Fin row.length) (s ρ : ℝ), 0 < s ∧ 0 < ρ ∧
      v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] ∧
      (z.2.1 : E3) = dmap F v
        ((-(outward (row.get j).2 * ρ)) • !₂[legPlace row.length j - 1 / 2, -1, 0]) ∧
      z.2.2.2 = (row.get j).1 ∧
      ∀ q : E3, Canon.IsPositiveFrame (M.orientation.toFun z.1)
          (frame3 (x := z.1) z.2.1 (dmap F v q) z.2.2.1) ↔
        0 < g (-(v 0 / v 1)) * (v 0 * q 1 - v 1 * q 0) := by
  obtain ⟨j, s, ρ, a, l, hs, hρ, ha, hvs, h1, h2, h3⟩ :=
    collar_strand h hv hz (hzv.trans (hF v hv).self_of_nhds)
  set x := legPlace row.length j - 1 / 2 with hx
  have hd : ∀ q, dmap (e₁ ∘ φ₁) v q = dmap F v q := fun q => (dmap_congr (hF v hv) q).symm
  rw [hd] at h1 h2
  refine ⟨j, s, ρ, hs, hρ, hvs, h1, h3, fun q => ?_⟩
  have htop : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ₁ v := (h.chart₁.1 _).mdifferentiableAt htop
  have he : MDifferentiableAt (𝓡 3) (𝓡 3) e₁ (φ₁ v) :=
    (h.cut.exterior₁.isLocalDiffeomorphAt _ (notMem_ball₁ h hv)).mdifferentiableAt htop
  have hp : Canon.PreservesOrientationAt (Canon.standardOrientation 3) M.toOther.orientation F v :=
    ((h.cut.exterior₁.positive _ (notMem_ball₁ h hv)).comp (h.chart₁.2 v) he hφ).congr (hF v hv)
  obtain ⟨hdim, hiff⟩ := hp
  obtain ⟨p, da, dn, col⟩ := z
  change p = F v at hzv
  subst hzv
  change (da : E3) = _ at h1
  change (dn : E3) = _ at h2
  have key : ∀ b c d : E3, (Canon.frameMap
      (Canon.differential (𝓡 3) (𝓡 3) F v).toLinearMap hdim
      (frame3 (x := v) b c d) : Fin (finrank ℝ E3) → E3) =
      frame3 (x := F v) (dmap F v b) (dmap F v c) (dmap F v d) := fun b c d => by
    funext i
    simp only [Canon.frameMap, frame3, Fin.cast_cast]
    generalize Fin.cast _ i = m
    fin_cases m <;> rfl
  show Canon.IsPositiveFrame (M.orientation.toFun (F v)) (frame3 (x := F v) da (dmap F v q) dn) ↔ _
  rw [show (frame3 (x := F v) da (dmap F v q) dn : Fin (finrank ℝ E3) → E3) =
    frame3 (x := F v) (dmap F v ((-(outward (row.get j).2 * ρ)) • !₂[x, -1, 0])) (dmap F v q)
      (dmap F v (a • !₂[0, 0, 1] + l • !₂[x, -1, 0])) by rw [← h1, ← h2]]
  refine Iff.trans (Iff.symm ((hiff _).trans (iff_of_eq (congrArg
    (Canon.IsPositiveFrame (M.orientation.toFun (F v))) (key _ _ _))))) ?_
  show Canon.IsPositiveFrame (Canon.euclideanOrientation 3) _ ↔ _
  refine (Canon.isPositiveFrame_euclidean_det _).trans ?_
  rw [Matrix.det_fin_three]
  have hdiv : -(v 0 / v 1) = x := by
    rw [hvs]
    simp
    field_simp
  rw [hdiv, hg]
  have hpos : ∀ A B : ℝ, A = ρ * a * B → (0 < A ↔ 0 < B) := fun A B e => by
    rw [e]; exact mul_pos_iff_of_pos_left (mul_pos hρ ha)
  rw [show v 0 * q 1 - v 1 * q 0 = s * (x * q 1 + q 0) by rw [hvs]; simp; ring,
    mul_left_comm, mul_pos_iff_of_pos_left hs]
  refine hpos _ _ ?_
  simp [frame3]
  ring

omit h in
/-- The differential of a motion at a point near which it is the box. -/
private theorem fderiv_motion {n : ℕ} (hw : IsPlaceProfile n w) (hk : IsDepthProfile k)
    {B : AmbientIsotopy} (hB : ∀ z ∈ closedBall (0 : E3) 10, B.toFun 1 z = sumBox w k z) (j : Fin n)
    {y : ℝ} (hy : y ∈ Icc (-5 : ℝ) (-(1 / 2))) :
    B.toFun 1 !₂[legPlace n j - 1 / 2, y, 0] =
        (11 / 5 * -k y / √(1 + (legPlace n j - 1 / 2) ^ 2)) • !₂[legPlace n j - 1 / 2, -1, 0] ∧
      ‖B.toFun 1 !₂[legPlace n j - 1 / 2, y, 0]‖ ∈ Icc (11 / 10) (99 / 25) ∧
      ∃ a b c : ℝ, 0 < a ∧ 0 < c ∧
        fderiv ℝ (B.toFun 1) !₂[legPlace n j - 1 / 2, y, 0] (EuclideanSpace.single 0 1) =
          a • EuclideanSpace.single 0 1 + b • !₂[legPlace n j - 1 / 2, -1, 0] ∧
        fderiv ℝ (B.toFun 1) !₂[legPlace n j - 1 / 2, y, 0] (EuclideanSpace.single 1 1) =
          (-c) • !₂[legPlace n j - 1 / 2, -1, 0] := by
  set x := legPlace n j - 1 / 2 with hxdef
  have hx : |x| ≤ 1 / 2 := by
    have := legPlace_mem_Ioo n j
    have := couponMargin_pos n
    rw [abs_le]
    constructor <;> linarith [(legPlace_mem_Ioo n j).1, (legPlace_mem_Ioo n j).2]
  have hball : (!₂[x, y, 0] : E3) ∈ ball (0 : E3) 10 := by
    rw [mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' (by norm_num)]
    simp [Fin.sum_univ_three]
    nlinarith [hy.1, hy.2, sq_abs x, abs_nonneg x]
  have he : B.toFun 1 =ᶠ[𝓝 (!₂[x, y, 0] : E3)] sumBox w k :=
    eventually_of_mem (isOpen_ball.mem_nhds hball) fun z hz => hB z (ball_subset_closedBall hz)
  refine ⟨?_, ?_, ?_⟩
  · rw [he.self_of_nhds, sumBox_radial hw hk hx hy.2, hw.place j]
  · rw [he.self_of_nhds, norm_sumBox_radial hw hk hx hy.2]
    have h1 : k (-5) ≤ k y := hk.strictMono.monotone hy.1
    have h2 : k y ≤ k (-(1 / 2)) := hk.strictMono.monotone hy.2
    rw [hk.floor] at h1
    rw [hk.middle] at h2
    constructor <;> linarith
  · obtain ⟨a, b, c, ha, hc, hd⟩ := fderiv_sumBox_radial hw hk hx hy.2
    refine ⟨a, b, c, ha, hc, ?_, ?_⟩
    all_goals
      rw [he.fderiv_eq, hd, hw.place j]
      ext i
      fin_cases i <;> simp [hxdef]

section Flatten

omit h

/-- The places of the lanes. -/
private def lanes (row : List (C × Bool)) (j : Fin row.length) : ℝ :=
  legPlace row.length j - 1 / 2

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem lanes_injective (row : List (C × Bool)) : Function.Injective (lanes row) := by
  intro i j e
  have e' : legPlace row.length i = legPlace row.length j := sub_left_inj.1 e
  rw [legPlace, legPlace, div_left_inj' (by positivity)] at e'
  exact Fin.ext (by exact_mod_cast (add_right_cancel e' : ((i : ℕ) : ℝ) = (j : ℕ)))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem abs_lanes_le (row : List (C × Bool)) (j : Fin row.length) :
    |lanes row j| ≤ 1 / 2 := by
  have := couponMargin_pos row.length
  rw [lanes, abs_le]
  constructor <;>
    linarith [(legPlace_mem_Ioo row.length j).1, (legPlace_mem_Ioo row.length j).2]

/-- A smooth function of the place with the sign of the framing at each lane. -/
private def bandSign (row : List (C × Bool)) (t : ℝ) : ℝ :=
  (Lagrange.interpolate (Finset.univ : Finset (Fin row.length)) (lanes row)
    fun j => -outward (row.get j).2).eval t

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem bandSign_lanes (row : List (C × Bool)) (j : Fin row.length) :
    bandSign row (lanes row j) = -outward (row.get j).2 :=
  Lagrange.eval_interpolate_at_node _ (lanes_injective row).injOn (Finset.mem_univ j)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem contDiff_bandSign (row : List (C × Bool)) : ContDiff ℝ ∞ (bandSign row) := by
  show ContDiff ℝ ∞ fun t => Polynomial.eval t _
  simp_rw [← Polynomial.coe_aeval_eq_eval]
  exact Polynomial.contDiff_aeval _ ∞

/-- The vector to which the bands are turned. -/
private def turnTo (row : List (C × Bool)) (u : E3) : E3 :=
  bandSign row (u 0) • EuclideanSpace.single 0 1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem contDiff_turnTo (row : List (C × Bool)) : ContDiff ℝ ∞ (turnTo row) :=
  ((contDiff_bandSign row).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).smul
    contDiff_const

/-- The graph `G₁` is the pulled reading of the cut graph, off the link. -/
private structure IsPulled (row : List (C × Bool)) (w k : ℝ → ℝ) (B : AmbientIsotopy)
    (φ₁ : E3 → N₁.carrier) (e₁ : N₁.carrier → M.carrier) (L : SpatialFramedLink)
    (F : E3 → M.carrier) (TX : InManifold C M.orientation)
    (G₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) : Prop where
  place : IsPlaceProfile row.length w
  depth : IsDepthProfile k
  box : ∀ z ∈ closedBall (0 : E3) 10, B.toFun 1 z = sumBox w k z
  injOn : InjOn F L.toLink.imageᶜ
  localDiffeo : ∀ z ∉ L.toLink.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F z
  collar : ∀ v ∈ collarShell, v ∉ L.toLink.image ∧ F =ᶠ[𝓝 v] e₁ ∘ φ₁
  pictured : IsPicturedAlong (F ∘ B.toFun 1) G₁ TX
  off : ∀ u ∈ G₁.1.image, B.toFun 1 u ∉ L.toLink.image

variable {B : AmbientIsotopy} {G₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- The points that go between the radii of the lanes. -/
private def laneShell (B : AmbientIsotopy) : Set E3 :=
  {u | ‖B.toFun 1 u‖ ∈ Icc (11 / 10) (99 / 25)}

private theorem laneShell_collar {u : E3} (hu : u ∈ laneShell B) :
    B.toFun 1 u ∈ collarShell :=
  ⟨lt_of_lt_of_le (by norm_num) hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩

private theorem IsPulled.injOn_comp (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) :
    InjOn (F ∘ B.toFun 1) G₁.1.image := fun a ha b hb e => by
  rw [← B.left_inv 1 a, ← B.left_inv 1 b, hp.injOn (hp.off a ha) (hp.off b hb) e]

private theorem IsPulled.dmap_eq (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) (q : E3) :
    dmap (F ∘ B.toFun 1) u q = dmap F (B.toFun 1 u) (fderiv ℝ (B.toFun 1) u q) := by
  rw [dmap_comp ((hp.localDiffeo _ (hp.off u hu)).mdifferentiableAt (by simp))
    (((B.smooth_at 1).differentiable (by simp)) u).mdifferentiableAt]
  refine congrArg _ ?_
  show (mfderiv (𝓡 3) (𝓡 3) (B.toFun 1) u q : E3) = _
  rw [mfderiv_eq_fderiv]
  rfl

private theorem IsPulled.dmap_injective (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) : Function.Injective (dmap F (B.toFun 1 u)) := by
  show Function.Injective (mfderiv (𝓡 3) (𝓡 3) F (B.toFun 1 u))
  rw [← (hp.localDiffeo _ (hp.off u hu)).mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ((hp.localDiffeo _ (hp.off u hu)).mfderivToContinuousLinearEquiv (by simp)).injective

/-- The framing vectors of a strand, as vectors of space. -/
private def bandVector (G₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (e : G₁.1.Strand) (t : ℝ) : E3 :=
  (G₁.1.band e t).2

private theorem mem_image_curve (e : G₁.1.Strand) {t : ℝ} (ht : t ∈ G₁.1.domain e) :
    G₁.1.curve e t ∈ G₁.1.image :=
  .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)

include h in
/-- Over the collar a strand runs along a ray and is framed on the side of its end. -/
private theorem IsPulled.strand (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) (e : G₁.1.Strand)
    {t : ℝ} (ht : t ∈ G₁.1.domain e) (hv : B.toFun 1 (G₁.1.curve e t) ∈ collarShell) :
    ∃ (j : Fin row.length) (s ρ : ℝ), 0 < s ∧ 0 < ρ ∧
      B.toFun 1 (G₁.1.curve e t) = s • !₂[lanes row j, -1, 0] ∧
      fderiv ℝ (B.toFun 1) (G₁.1.curve e t) (G₁.1.velocity e t) =
        (-(outward (row.get j).2 * ρ)) • !₂[lanes row j, -1, 0] ∧
      G₁.1.strandColour e = (row.get j).1 ∧
      0 < bandSign row (-(B.toFun 1 (G₁.1.curve e t) 0 / B.toFun 1 (G₁.1.curve e t) 1)) *
        side (B.toFun 1) (G₁.1.curve e t) (bandVector G₁ e t) := by
  have hu := mem_image_curve e ht
  obtain ⟨m, hm⟩ := hp.pictured.strand_mem e t ht 1 one_pos
  obtain ⟨j, s, ρ, hs, hρ, hvs, hdir, hcolour, hframe⟩ :=
    collar_frame h (fun v hv => (hp.collar v hv).2) (bandSign_lanes row) hv hm rfl
  refine ⟨j, s, ρ, hs, hρ, hvs, hp.dmap_injective hu ?_, hcolour, ?_⟩
  · refine Eq.trans ?_ hdir
    show dmap F _ _ = dmap (F ∘ B.toFun 1) _ ((1 : ℝ) • G₁.1.velocity e t)
    rw [one_smul, hp.dmap_eq hu]
  · obtain ⟨e', t', ht', r, -, h1, -, -, h4⟩ := hp.pictured.exists_strand _ hm
    have hc : G₁.1.curve e t = G₁.1.curve e' t' :=
      hp.injOn_comp hu (mem_image_curve e' ht') h1
    have hb : G₁.1.band e t = G₁.1.band e' t' := G₁.1.band_eq_of_curve_eq ht ht' hc
    refine (hframe (fderiv ℝ (B.toFun 1) (G₁.1.curve e t) (bandVector G₁ e t))).1 ?_
    have key : (mfderiv (𝓡 3) (𝓡 3) (F ∘ B.toFun 1) (G₁.1.curve e' t')
          (G₁.1.band e' t').2 : E3) =
        dmap F (B.toFun 1 (G₁.1.curve e t))
          (fderiv ℝ (B.toFun 1) (G₁.1.curve e t) (bandVector G₁ e t)) := by
      rw [← hp.dmap_eq hu]
      show dmap (F ∘ B.toFun 1) (G₁.1.curve e' t') (G₁.1.band e' t').2 =
        dmap (F ∘ B.toFun 1) (G₁.1.curve e t) (G₁.1.band e t).2
      rw [← hb, ← hc]
    exact (congrArg (fun q : E3 => Canon.IsPositiveFrame _
      (frame3 (x := F (B.toFun 1 (G₁.1.curve e t)))
        (dmap (F ∘ B.toFun 1) (G₁.1.curve e t) ((1 : ℝ) • G₁.1.velocity e t)) q m)) key).mp h4

include h in
/-- No square goes into the collar. -/
private theorem IsPulled.coupon_notMem (hp : IsPulled row w k B φ₁ e₁ L F TX G₁)
    (c : Fin G₁.1.numCoupons) {p : ℝ × ℝ} (hpI : p ∈ Icc (0 : ℝ × ℝ) 1) :
    B.toFun 1 (G₁.1.coupon c p) ∉ collarShell := by
  intro hv
  have hw' : ((fun q : unitSquare => (F ∘ B.toFun 1) (G₁.1.coupon c q)),
      labelArrow (G₁.1.label c)) ∈ TX.coupons :=
    hp.pictured.coupons_eq.superset ⟨c, rfl, IsSameCoupon.refl _⟩
  exact coupon_notMem_collar h hw' ⟨p, by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hpI
    exact ⟨⟨h1, h3⟩, h2, h4⟩⟩ hv (hp.collar _ hv).2.self_of_nhds

include h in
/-- Over the collar the graph is on the rays. -/
private theorem IsPulled.ray (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) (hv : B.toFun 1 u ∈ collarShell) :
    ∃ (j : Fin row.length) (s : ℝ), 0 < s ∧ B.toFun 1 u = s • !₂[lanes row j, -1, 0] := by
  refine (h.apply_collar_mem_carrier_iff hv).1 ?_
  have e : e₁ (φ₁ (B.toFun 1 u)) = (F ∘ B.toFun 1) u := (hp.collar _ hv).2.self_of_nhds.symm
  rw [e, hp.pictured.carrier_eq]
  exact mem_image_of_mem _ hu

include h in
/-- Between the radii of the lanes the graph is on the lanes. -/
private theorem IsPulled.mem_lane (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) (hur : u ∈ laneShell B) : ∃ j : Fin row.length,
      u = !₂[lanes row j, u 1, 0] ∧ u 1 ∈ Icc (-5) (-(1 / 2)) := by
  obtain ⟨j, s, hs, hvs⟩ := hp.ray h hu (laneShell_collar hur)
  set N := √(1 + lanes row j ^ 2) with hNdef
  have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hnorm : ‖B.toFun 1 u‖ = s * N := by rw [hvs, norm_ray (-1) (by norm_num) hs.le]
  obtain ⟨y, hy, hky⟩ : -(5 / 11 * (s * N)) ∈ k '' Icc (-5) (-(1 / 2)) := by
    refine intermediate_value_Icc (by norm_num) hp.depth.contDiff.continuous.continuousOn ?_
    rw [hp.depth.floor, hp.depth.middle, ← hnorm]
    constructor <;> linarith [hur.1, hur.2]
  have huy : u = !₂[lanes row j, y, 0] := by
    rw [← B.left_inv 1 u, ← B.left_inv 1 !₂[lanes row j, y, 0]]
    refine congrArg (B.symm.toFun 1) (hvs.trans ?_)
    rw [lanes, (fderiv_motion hp.place hp.depth hp.box j hy).1, hky]
    congr 1
    rw [hNdef, lanes]
    field_simp
  exact ⟨j, by rw [huy]; simp, by rw [huy]; simpa using hy⟩

/-- Where the bands may be turned. -/
private def turnRoom (row : List (C × Bool)) (B : AmbientIsotopy) : Set E3 :=
  {u | B.toFun 1 u ∈ collarShell ∧ B.toFun 1 u 1 < 0 ∧
    0 < bandSign row (-(B.toFun 1 u 0 / B.toFun 1 u 1)) * side (B.toFun 1) u (turnTo row u)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
private theorem isOpen_turnRoom (row : List (C × Bool)) (B : AmbientIsotopy) :
    IsOpen (turnRoom row B) := by
  set Φ := B.toFun 1
  have hΦ : Continuous Φ := ((B.smooth_at 1).differentiable (by simp)).continuous
  have hproj : ∀ i : Fin 3, Continuous fun v : E3 => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hU : IsOpen {u : E3 | Φ u ∈ collarShell ∧ Φ u 1 < 0} :=
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).preimage hΦ).inter
      (isOpen_lt ((hproj 1).comp hΦ) continuous_const)
  have hT : Continuous fun u => fderiv ℝ Φ u (turnTo row u) :=
    ((B.smooth_at 1).continuous_fderiv (by simp)).clm_apply (contDiff_turnTo row).continuous
  have hc : ContinuousOn (fun u => bandSign row (-(Φ u 0 / Φ u 1)) * side Φ u (turnTo row u))
      {u : E3 | Φ u ∈ collarShell ∧ Φ u 1 < 0} := by
    refine ContinuousOn.mul
      ((contDiff_bandSign row).continuous.comp_continuousOn ?_) (Continuous.continuousOn ?_)
    · exact (ContinuousOn.div ((hproj 0).comp hΦ).continuousOn
        ((hproj 1).comp hΦ).continuousOn fun u hu => hu.2.ne).neg
    · exact (((hproj 0).comp hΦ).mul ((hproj 1).comp hT)).sub
        (((hproj 1).comp hΦ).mul ((hproj 0).comp hT))
  convert hc.isOpen_inter_preimage hU isOpen_Ioi using 1
  ext u
  exact and_assoc.symm

include h in
/-- The bands may be turned all along the lanes. -/
private theorem IsPulled.mem_turnRoom (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) (hur : u ∈ laneShell B) : u ∈ turnRoom row B := by
  obtain ⟨j, hju, hy⟩ := hp.mem_lane h hu hur
  obtain ⟨hval, -, a, b, c, ha, -, hex, -⟩ := fderiv_motion hp.place hp.depth hp.box j hy
  rw [← lanes] at hval hex
  rw [← hju] at hval hex
  have hky : k (u 1) ≤ k (-(1 / 2)) := hp.depth.strictMono.monotone hy.2
  rw [hp.depth.middle] at hky
  set s := 11 / 5 * -k (u 1) / √(1 + lanes row j ^ 2)
  have hs0 : 0 < s := div_pos (by linarith) (Real.sqrt_pos.2 (by positivity))
  have hv1 : B.toFun 1 u 1 = -s := by rw [hval]; simp
  have hv0 : B.toFun 1 u 0 = s * lanes row j := by rw [hval]; simp
  refine ⟨laneShell_collar hur, by linarith, ?_⟩
  have hgv : bandSign row (-(B.toFun 1 u 0 / B.toFun 1 u 1)) = -outward (row.get j).2 := by
    rw [← bandSign_lanes row j, hv0, hv1]
    congr 1
    field_simp
  have hT : turnTo row u = (-outward (row.get j).2) • EuclideanSpace.single 0 1 := by
    rw [turnTo, ← bandSign_lanes row j, hju]
    simp
  rw [hgv, hT, side_smul]
  have hσ : -outward (row.get j).2 * -outward (row.get j).2 = 1 := by
    cases (row.get j).2 <;> simp [outward]
  rw [← mul_assoc, hσ, one_mul, side, hex, hv0, hv1]
  simp
  nlinarith [mul_pos hs0 ha]

/-- The bands turned by the amount `s` times the cut-off `θ`. -/
private def turnedBand (G₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (row : List (C × Bool)) (θ : E3 → ℝ) (s : ℝ) (e : G₁.1.Strand) (t : ℝ) : E3 :=
  bandVector G₁ e t + (Real.smoothTransition s * θ (G₁.1.curve e t)) •
    (turnTo row (G₁.1.curve e t) - bandVector G₁ e t)

private theorem contDiffOn_turnedBand {θ : E3 → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (G₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) (row : List (C × Bool))
    (e : G₁.1.Strand) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => turnedBand G₁ row θ p.1 e p.2)
      (univ ×ˢ G₁.1.domain e) := by
  have hcurve : ContDiffOn ℝ ∞ (G₁.1.curve e) (G₁.1.domain e) := fun t ht => by
    have h' : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, E3) ∞ (G₁.1.curve e) (G₁.1.domain e) t := by
      refine (Bundle.contMDiff_proj (IB := 𝓘(ℝ, E3)) _).contMDiffAt.comp_contMDiffWithinAt t ?_
      rcases e with i | i
      exacts [(G₁.1.isFramedLinkBand.smooth i t).contMDiffWithinAt, G₁.1.smooth_edge i t ht]
    exact contMDiffWithinAt_iff_contDiffWithinAt.1 h'
  have hband : ContDiffOn ℝ ∞ (bandVector G₁ e) (G₁.1.domain e) := fun t ht => by
    have h' : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ, E3).tangent ∞ (G₁.1.band e) (G₁.1.domain e) t := by
      rcases e with i | i
      exacts [(G₁.1.isFramedLinkBand.smooth i t).contMDiffWithinAt, G₁.1.smooth_edge i t ht]
    exact contMDiffWithinAt_iff_contDiffWithinAt.1
      ((contMDiff_snd_tangentBundle_modelSpace _ 𝓘(ℝ, E3)).contMDiffAt.comp_contMDiffWithinAt t h')
  have hc := hcurve.comp (contDiff_snd (E := ℝ) (F := ℝ)).contDiffOn
    (fun p (hp : p ∈ univ ×ˢ G₁.1.domain e) => hp.2)
  have hb := hband.comp (contDiff_snd (E := ℝ) (F := ℝ)).contDiffOn
    (fun p (hp : p ∈ univ ×ˢ G₁.1.domain e) => hp.2)
  exact hb.add (((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn.mul
    (hθ.comp_contDiffOn hc)).smul (((contDiff_turnTo row).comp_contDiffOn hc).sub hb))

include h in
/-- While the bands turn they stay on their sides. -/
private theorem IsPulled.side_turnedBand (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {θ : E3 → ℝ}
    (hθ0 : EqOn θ 0 (turnRoom row B)ᶜ) (hθI : ∀ u, θ u ∈ Icc (0 : ℝ) 1) (s : ℝ)
    (e : G₁.1.Strand) {t : ℝ} (ht : t ∈ G₁.1.domain e)
    (hv : B.toFun 1 (G₁.1.curve e t) ∈ collarShell) :
    0 < bandSign row (-(B.toFun 1 (G₁.1.curve e t) 0 / B.toFun 1 (G₁.1.curve e t) 1)) *
      side (B.toFun 1) (G₁.1.curve e t) (turnedBand G₁ row θ s e t) := by
  obtain ⟨j, s', ρ, -, -, -, -, -, hold⟩ := hp.strand h e ht hv
  have hex : turnedBand G₁ row θ s e t =
      (1 - Real.smoothTransition s * θ (G₁.1.curve e t)) • bandVector G₁ e t +
        (Real.smoothTransition s * θ (G₁.1.curve e t)) • turnTo row (G₁.1.curve e t) := by
    rw [turnedBand, smul_sub, sub_smul, one_smul]
    abel
  rw [hex, side_add, side_smul, side_smul, mul_add, mul_left_comm, mul_left_comm (bandSign row _)]
  set τ := Real.smoothTransition s * θ (G₁.1.curve e t)
  have hτ0 : 0 ≤ τ := mul_nonneg (Real.smoothTransition.nonneg s) (hθI _).1
  have hτ1 : τ ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one s) (hθI _).1 (hθI _).2
  by_cases hu : G₁.1.curve e t ∈ turnRoom row B
  · rcases eq_or_lt_of_le hτ0 with h0 | h0
    · rw [← h0]
      simpa using hold
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hold.le) (mul_pos h0 hu.2.2)
  · have h0 : τ = 0 := by
      show _ * θ (G₁.1.curve e t) = 0
      rw [hθ0 hu]
      exact mul_zero _
    rw [h0]
    simpa using hold

include h in
/-- The turned bands are framings. -/
private theorem IsPulled.isFramingField (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {θ : E3 → ℝ}
    (hθs : ContDiff ℝ ∞ θ) (hθ0 : EqOn θ 0 (turnRoom row B)ᶜ)
    (hθI : ∀ u, θ u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    G₁.1.IsFramingField (turnedBand G₁ row θ s) := by
  refine ⟨fun e => (contDiffOn_turnedBand hθs G₁ row e).comp
    (contDiff_prodMk_right s).contDiffOn fun t ht => ⟨mem_univ _, ht⟩, fun i t => ?_,
    fun e t ht => ?_, fun i b => ?_⟩
  · have e : G₁.1.band (.inl i) (t + 1) = G₁.1.band (.inl i) t :=
      G₁.1.isFramedLinkBand.periodic i t
    have ec : G₁.1.curve (.inl i) (t + 1) = G₁.1.curve (.inl i) t :=
      congrArg (fun b : TangentBundle 𝓘(ℝ, E3) E3 => b.proj) e
    have eb : bandVector G₁ (.inl i) (t + 1) = bandVector G₁ (.inl i) t :=
      congrArg (fun b : TangentBundle 𝓘(ℝ, E3) E3 => (b.2 : E3)) e
    simp only [turnedBand, ec, eb]
  · have hind : LinearIndependent ℝ ![G₁.1.velocity e t, bandVector G₁ e t] := by
      rcases e with i | i
      · have h' := G₁.1.isFramedLinkBand.independent i t
        rw [Canon.EmbeddedRibbonGraph.velocity,
          show G₁.1.domain (.inl i) = univ from rfl, mfderivWithin_univ]
        exact h'
      · exact G₁.1.independent_edge i t ht
    by_cases hu : G₁.1.curve e t ∈ turnRoom row B
    · have hpos := hp.side_turnedBand h hθ0 hθI s e ht hu.1
      obtain ⟨j, s', ρ, -, -, hvs, hdir, -, -⟩ := hp.strand h e ht hu.1
      have hv0 : side (B.toFun 1) (G₁.1.curve e t) (G₁.1.velocity e t) = 0 := by
        rw [side, hdir, hvs]
        simp
        ring
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h0 := congrArg (side (B.toFun 1) (G₁.1.curve e t)) hab
      rw [side_add, side_smul, side_smul, hv0, mul_zero, zero_add] at h0
      have hb0 : b = 0 := by
        rcases mul_eq_zero.1 (h0.trans (by simp [side])) with hb' | hb'
        · exact hb'
        · rw [hb', mul_zero] at hpos
          exact absurd hpos (lt_irrefl 0)
      rw [hb0, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.1 hab).resolve_right (hind.ne_zero 0), hb0⟩
    · have hz : θ (G₁.1.curve e t) = 0 := hθ0 hu
      simpa only [turnedBand, hz, mul_zero, zero_smul, add_zero] using hind
  · have hnot : G₁.1.curve (.inr i) (b : ℕ) ∉ turnRoom row B := fun hu => by
      rcases hend : G₁.1.endpoint (i, b) with ⟨c, p⟩ | f
      · obtain ⟨-, -, hq, -⟩ := G₁.1.attached i b c p hend
        exact hp.coupon_notMem h c (Canon.Skein.RibbonLinking.portPoint_mem _ p) (hq ▸ hu.1)
      · exact (Fin.cast G₁.2 f).elim0
    have hz : θ (G₁.1.curve (.inr i) ((b : ℕ) : ℝ)) = 0 := hθ0 hnot
    simp only [turnedBand, hz, mul_zero, zero_smul, add_zero]
    rfl

include h in
/-- The graph with the turned bands has the same picture. -/
private theorem IsPulled.pictured_reframe (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {θ : E3 → ℝ}
    (hθs : ContDiff ℝ ∞ θ) (hθ0 : EqOn θ 0 (turnRoom row B)ᶜ)
    (hθI : ∀ u, θ u ∈ Icc (0 : ℝ) 1) :
    IsPicturedAlong (F ∘ B.toFun 1)
      (ClosedEmbeddedRibbonGraph.reframe G₁ (hp.isFramingField h hθs hθ0 hθI 1)) TX := by
  refine hp.pictured.reframe (hp.isFramingField h hθs hθ0 hθI 1) ?_
  intro e t ht z hz r hr hz1 hz2 hold
  by_cases hu : G₁.1.curve e t ∈ turnRoom row B
  · have hu' := mem_image_curve e ht
    obtain ⟨j, s, ρ, -, -, -, -, -, hframe⟩ :=
      collar_frame h (fun v hv => (hp.collar v hv).2) (bandSign_lanes row) hu.1 hz hz1
    have hpos := (hframe (fderiv ℝ (B.toFun 1) (G₁.1.curve e t) (turnedBand G₁ row θ 1 e t))).2
      (hp.side_turnedBand h hθ0 hθI 1 e ht hu.1)
    exact (congrArg (fun q : E3 => Canon.IsPositiveFrame _ (frame3 (x := z.1) z.2.1 q z.2.2.1))
      (hp.dmap_eq hu' (turnedBand G₁ row θ 1 e t))).mpr hpos
  · have : turnedBand G₁ row θ 1 e t = (G₁.1.band e t).2 := by
      rw [turnedBand, show θ (G₁.1.curve e t) = 0 from hθ0 hu, mul_zero, zero_smul, add_zero]
      rfl
    rw [this]
    exact hold

include h in
/-- A strand between the radii of the lanes, once turned, is a lane framed in the plane. -/
private theorem IsPulled.turned_lane (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {θ : E3 → ℝ}
    (hθ1 : EqOn θ 1 (G₁.1.image ∩ laneShell B)) (e : G₁.1.Strand) {t : ℝ}
    (ht : t ∈ G₁.1.domain e) (hur : G₁.1.curve e t ∈ laneShell B) :
    ∃ (j : Fin row.length) (y c : ℝ), y ∈ Icc (-5) (-(1 / 2)) ∧ 0 < c ∧
      G₁.1.curve e t = !₂[lanes row j, y, 0] ∧
      G₁.1.velocity e t = (c * outward (row.get j).2) • EuclideanSpace.single 1 1 ∧
      turnedBand G₁ row θ 1 e t = lineFraming (row.get j).2 ∧
      G₁.1.strandColour e = (row.get j).1 := by
  obtain ⟨i, hiu, hy⟩ := hp.mem_lane h (mem_image_curve e ht) hur
  set y := G₁.1.curve e t 1
  obtain ⟨j, s, ρ, hs, hρ, hvs, hdir, hcolour, -⟩ := hp.strand h e ht (laneShell_collar hur)
  obtain ⟨hval, -, a, b, c, -, hc, -, hey⟩ := fderiv_motion hp.place hp.depth hp.box i hy
  rw [← lanes] at hval hey
  rw [← hiu] at hval hey
  obtain rfl : i = j := by
    have h0 := congrArg (fun q : E3 => q 0) (hval.symm.trans hvs)
    have h1 := congrArg (fun q : E3 => q 1) (hval.symm.trans hvs)
    simp at h0 h1
    rw [h1] at h0
    exact lanes_injective row (mul_left_cancel₀ hs.ne' h0)
  refine ⟨i, y, ρ / c, hy, div_pos hρ hc, hiu, B.injective_fderiv_end (G₁.1.curve e t) ?_,
    ?_, hcolour⟩
  · rw [hdir, map_smul, hey, smul_smul]
    congr 1
    field_simp
  · have hθ : θ (G₁.1.curve e t) = 1 := hθ1 ⟨mem_image_curve e ht, hur⟩
    have h0 : G₁.1.curve e t 0 = lanes row i := by rw [hiu]; simp
    simp only [turnedBand, Real.smoothTransition.one, hθ, mul_one, one_smul, add_sub_cancel,
      turnTo, h0, bandSign_lanes, lineFraming]
    cases (row.get i).2 <;> simp [outward]

include h in
/-- Between the radii of the lanes the graph with the turned bands is the lanes. -/
private theorem IsPulled.restrict_reframe (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {θ : E3 → ℝ}
    (hθ1 : EqOn θ 1 (G₁.1.image ∩ laneShell B))
    (hW : G₁.1.IsFramingField (turnedBand G₁ row θ 1)) :
    (RibbonPicture.ofGraph (G₁.1.reframe hW)).restrict (laneShell B) =
      (lineRibbons row (lanes row) (Icc (-5) (-(1 / 2))), ∅) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
  · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hm⟩
    have hb := G₁.1.band_reframe hW e t
    have hm' : G₁.1.curve e t ∈ laneShell B :=
      mem_of_eq_of_mem (congrArg (fun b : TangentBundle (𝓡 3) E3 => b.proj) hb).symm hm
    obtain ⟨j, y, c, hy, hc, hpt, hvel, hWe, hcol'⟩ := hp.turned_lane h hθ1 e ht hm'
    refine ⟨j, y, hy, r * c, mul_pos hr hc, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · refine hb.trans ?_
      rw [hWe, hpt]
      rfl
    · refine ((congrArg₂ (fun (p v : E3) => (⟨p, r • v⟩ : TangentBundle (𝓡 3) E3))
        (G₁.1.curve_reframe hW e t) (G₁.1.velocity_reframe hW e t)).trans ?_)
      rw [hpt, hvel, smul_smul]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show (r * (c * outward (row.get j).2)) • (EuclideanSpace.single 1 1 : E3) =
        (bif (row.get j).2 then r * c else -(r * c)) • EuclideanSpace.single 1 1
      cases (row.get j).2 <;> simp [outward]
    · rcases e with i | i <;> exact hcol'
  · rintro ⟨j, y, hy, r, hr, rfl⟩
    obtain ⟨hval, hnorm, -⟩ := fderiv_motion hp.place hp.depth hp.box j hy
    rw [← lanes] at hval hnorm
    have huR : (!₂[lanes row j, y, 0] : E3) ∈ laneShell B := hnorm
    have hv := laneShell_collar huR
    have hky := hp.depth.strictMono.monotone hy.2
    rw [hp.depth.middle] at hky
    obtain ⟨u', hu', hFv⟩ := hp.pictured.carrier_eq.subset
      ((h.apply_collar_mem_carrier_iff hv).2
        ⟨j, _, div_pos (by linarith) (Real.sqrt_pos.2 (by positivity)), hval⟩)
    have hvv : B.toFun 1 u' = B.toFun 1 !₂[lanes row j, y, 0] :=
      hp.injOn (hp.off _ hu') (hp.collar _ hv).1
        (hFv.trans (hp.collar _ hv).2.self_of_nhds.symm)
    have hu : (!₂[lanes row j, y, 0] : E3) ∈ G₁.1.image := by
      rwa [← B.left_inv 1 !₂[lanes row j, y, 0], ← hvv, B.left_inv]
    rcases hu with hu | hu
    · obtain ⟨e, t, ht, het⟩ := mem_iUnion.1 hu
      obtain ⟨i, y', c, -, hc, hpt, hvel, hWe, hcol'⟩ := hp.turned_lane h hθ1 e ht (het ▸ huR)
      obtain ⟨rfl, rfl⟩ : i = j ∧ y' = y := by
        have := hpt.symm.trans het
        exact ⟨lanes_injective row (by simpa using congrArg (fun q : E3 => q 0) this),
          by simpa using congrArg (fun q : E3 => q 1) this⟩
      refine ⟨⟨e, t, ht, r / c, div_pos hr hc, Prod.ext ?_ (Prod.ext ?_ ?_)⟩, huR⟩
      · refine Eq.trans ?_ (G₁.1.band_reframe hW e t).symm
        rw [hWe, hpt]
        rfl
      · refine Eq.trans ?_ (congrArg₂
          (fun (p v : E3) => (⟨p, (r / c) • v⟩ : TangentBundle (𝓡 3) E3))
          (G₁.1.curve_reframe hW e t) (G₁.1.velocity_reframe hW e t)).symm
        rw [hpt, hvel, smul_smul]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show (bif (row.get i).2 then r else -r) • (EuclideanSpace.single 1 1 : E3) =
          (r / c * (c * outward (row.get i).2)) • EuclideanSpace.single 1 1
        cases (row.get i).2 <;> simp [outward, hc.ne']
      · rcases e with i' | i' <;> exact hcol'.symm
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hu
      obtain ⟨p, hp', hpe⟩ := hc
      exact absurd (hpe ▸ hv) (hp.coupon_notMem h c hp')
  · rintro w' ⟨⟨c, rfl⟩, p, hq⟩
    exact hp.coupon_notMem h c p.2 (laneShell_collar hq)

include h in
/-- The bands can be turned to the lanes by a family of framings. -/
private theorem IsPulled.exists_turned_family (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) :
    ∃ (W : ℝ → G₁.1.Strand → ℝ → E3) (hW : ∀ s, G₁.1.IsFramingField (W s)),
      (∀ e, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => W p.1 e p.2) (univ ×ˢ G₁.1.domain e)) ∧
      (∀ e, ∀ t ∈ G₁.1.domain e, W 0 e t = (G₁.1.band e t).2) ∧
      IsPicturedAlong (F ∘ B.toFun 1) (ClosedEmbeddedRibbonGraph.reframe G₁ (hW 1)) TX ∧
      (RibbonPicture.ofGraph (G₁.1.reframe (hW 1))).restrict (laneShell B) =
        (lineRibbons row (lanes row) (Icc (-5) (-(1 / 2))), ∅) := by
  have hΦ : Continuous (B.toFun 1) := ((B.smooth_at 1).differentiable (by simp)).continuous
  obtain ⟨θ, hθ0, hθ1, hθI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (isOpen_turnRoom row B).isClosed_compl
    (((G₁.1.isCompact_image).inter_right (isClosed_Icc.preimage hΦ.norm)).isClosed :
      IsClosed (G₁.1.image ∩ laneShell B))
    (disjoint_compl_left.mono_right fun u hu => hp.mem_turnRoom h hu.1 hu.2)
  have hθs : ContDiff ℝ ∞ (θ : E3 → ℝ) := θ.contMDiff.contDiff
  exact ⟨turnedBand G₁ row θ, fun s => hp.isFramingField h hθs hθ0 hθI s,
    contDiffOn_turnedBand hθs G₁ row,
    fun e t _ => by
      rw [turnedBand, Real.smoothTransition.zero, zero_mul, zero_smul, add_zero]
      rfl,
    hp.pictured_reframe h hθs hθ0 hθI, hp.restrict_reframe h hθ1 _⟩

/-- In a column across the cube the box stays within the radius of the depth five, and below
the middle beyond that of the depth one half. -/
private theorem norm_sumBox_le {n : ℕ} (hw : IsPlaceProfile n w) (hk : IsDepthProfile k) {z : E3}
    (hz : z ∈ columnBox (-(16 / 15)) (16 / 15)) :
    z ∈ closedBall (0 : E3) 10 ∧ ‖sumBox w k z‖ ≤ 99 / 25 ∧
      (z 1 ≤ -(1 / 2) → 11 / 10 ≤ ‖sumBox w k z‖) := by
  obtain ⟨h0, h2, h1, h1'⟩ := hz
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_three]
    nlinarith [sq_abs (z 0), sq_abs (z 2), abs_nonneg (z 0), abs_nonneg (z 2)]
  set a := w (z 0)
  set K := k (z 1)
  have hK : |K| ≤ 16 / 15 := abs_le.2 ⟨hk.below ▸ hk.strictMono.monotone h1,
    hk.above ▸ hk.strictMono.monotone h1'⟩
  have ha : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one a).2 (hw.abs_le h0)
  have hz2 : z 2 ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h2
  set b := K / √(1 + a ^ 2) with hb
  have hbK : b ^ 2 * (1 + a ^ 2) = K ^ 2 := by
    rw [hb, div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hn : ‖Canon.ballBox !₂[a, b, z 2]‖ ^ 2 =
      121 / 25 * ((a * Canon.ballBoxWidth b) ^ 2 + b ^ 2 + z 2 ^ 2) := by
    simpa using Canon.norm_ballBox_sq !₂[a, b, z 2]
  have hwid := Canon.sq_ballBoxWidth b
  have hT0 := Real.smoothTransition.nonneg ((9 / 64 - b ^ 2) * (576 / 17))
  have hT1 := Real.smoothTransition.le_one ((9 / 64 - b ^ 2) * (576 / 17))
  have hlow : a ^ 2 * b ^ 2 ≤ (a * Canon.ballBoxWidth b) ^ 2 := by
    rw [mul_pow, hwid]
    nlinarith
  have hup : (a * Canon.ballBoxWidth b) ^ 2 ≤ a ^ 2 * b ^ 2 + 21 / 100 := by
    rw [mul_pow, hwid]
    nlinarith
  have hK2 : K ^ 2 ≤ 256 / 225 := by nlinarith [sq_abs K, abs_nonneg K]
  rw [show sumBox w k z = Canon.ballBox !₂[a, b, z 2] from rfl]
  refine ⟨?_, fun hy => ?_⟩
  · nlinarith [norm_nonneg (Canon.ballBox !₂[a, b, z 2])]
  · have hK' : K ≤ -(1 / 2) := hk.middle ▸ hk.strictMono.monotone hy
    nlinarith [norm_nonneg (Canon.ballBox !₂[a, b, z 2]), sq_nonneg (z 2)]

include h in
/-- The graph over the unit ball or just off it lies in the cube. -/
private theorem IsPulled.mem_modelBox (hp : IsPulled row w k B φ₁ e₁ L F TX G₁) {u : E3}
    (hu : u ∈ G₁.1.image) (hn : ‖B.toFun 1 u‖ < 11 / 10) : u ∈ Canon.Skein.modelBox := by
  obtain ⟨z, hz, hzu⟩ : B.toFun 1 u ∈ sumBox w k '' Canon.Skein.modelBox := by
    rcases le_or_gt ‖B.toFun 1 u‖ 1 with h1 | h1
    · exact closedBall_subset_sumBox hp.place hp.depth (mem_closedBall_zero_iff.2 h1)
    obtain ⟨j, s, hs, hvs⟩ := hp.ray h hu ⟨h1, by linarith⟩
    set x := lanes row j
    set N := √(1 + x ^ 2) with hN'
    have hx := abs_lanes_le row j
    have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
    have hN9 : N ≤ 9 / 8 := by
      rw [hN', Real.sqrt_le_left (by norm_num)]
      nlinarith [sq_abs x, abs_nonneg x]
    have hnorm : ‖B.toFun 1 u‖ = s * N := by rw [hvs, norm_ray (-1) (by norm_num) hs.le]
    obtain ⟨y, hy, hky⟩ : -(5 / 11 * (s * N)) ∈ k '' Ioo (-1) 1 := by
      refine intermediate_value_Ioo (by norm_num) hp.depth.contDiff.continuous.continuousOn ?_
      rw [hp.depth.bottom, hp.depth.top, ← hnorm]
      constructor <;> linarith
    refine ⟨!₂[x, y, 0], fun i => ?_, ?_⟩
    · fin_cases i
      · simpa using lt_of_le_of_lt hx (by norm_num)
      · simpa [abs_lt] using hy
      · simp
    · have hwx : w x = x := hp.place.place j
      rw [sumBox, placeShear]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hwx, hky]
      rw [show -(5 / 11 * (s * N)) / √(1 + x ^ 2) = -(5 / 11 * s) by
        rw [← hN']; field_simp [hN.ne'], Canon.ballBox_radial x (by nlinarith), hvs]
      congr 1
      ring
  have hz10 : z ∈ closedBall (0 : E3) 10 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_three]
    nlinarith [sq_abs (z 0), sq_abs (z 1), sq_abs (z 2), hz 0, hz 1, hz 2, abs_nonneg (z 0),
      abs_nonneg (z 1), abs_nonneg (z 2)]
  rwa [← B.left_inv 1 u, ← hzu, ← hp.box z hz10, B.left_inv]

end Flatten

/-- **The flattened reading.**  A reading of the cut graph, pulled back by the box and framed
anew, is isotopic beside the link to the reading; where the box goes between the radii `11/10`
and `99/25` it is the lanes of the row, framed in the plane, what is nearer lies in the cube and
what is further lies off it. -/
theorem IsSumFigureCut.exists_flatReading (hw : IsPlaceProfile row.length w)
    (hk : IsDepthProfile k) (B : AmbientIsotopy)
    (hB : ∀ z ∈ closedBall (0 : E3) 10, B.toFun 1 z = sumBox w k z)
    (hF : InjOn F L.toLink.imageᶜ)
    (hFl : ∀ z ∉ L.toLink.image, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F z)
    (hcol : ∀ v ∈ collarShell, v ∉ L.toLink.image ∧ F =ᶠ[𝓝 v] e₁ ∘ φ₁)
    (G₀ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (hd : Disjoint L.toFramedLink.image G₀.1.image) (hG₀ : IsPicturedAlong F G₀ TX) :
    ∃ (G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
      (hd' : Disjoint (L.stage B.symm 1).toFramedLink.image G.1.image),
      IsPicturedAlong (F ∘ B.toFun 1) G TX ∧ G.1.image = B.symm.toFun 1 '' G₀.1.image ∧
      range G.1.strandColour = range G₀.1.strandColour ∧
      G₀.IsIsotopic G ∧
      (∀ ρ : C, (Canon.RibbonValue.redLoops ρ G₀ L hd).IsIsotopic
        (Canon.RibbonValue.redLoops ρ G (L.stage B.symm 1) hd')) ∧
      (∀ d ∈ (RibbonPicture.ofGraph G.1).ribbons,
        ‖B.toFun 1 d.framed.proj‖ ∈ Icc (11 / 10 : ℝ) (99 / 25) →
          ∃ (j : Fin row.length) (y c : ℝ), y ∈ Icc (-5) (-(1 / 2)) ∧ 0 < c ∧
            d.framed.proj = !₂[legPlace row.length j - 1 / 2, y, 0] ∧
            (d.framed.2 : E3) = lineFraming (row.get j).2 ∧
            (d.direction.2 : E3) = c • !₂[0, Canon.Skein.rowSign (row.get j), 0] ∧
            d.colour = (row.get j).1) ∧
      (∀ (j : Fin row.length), ∀ y ∈ Icc (-5 : ℝ) (-(1 / 2)),
        (!₂[legPlace row.length j - 1 / 2, y, 0] : E3) ∈
          (RibbonPicture.ofGraph G.1).ribbonSet) ∧
      IsStraightRow (RibbonPicture.ofGraph G.1) row (fun j => legPlace row.length j - 1 / 2)
        (-(16 / 15)) (-(11 / 20)) ∧
      (∀ c, (∀ q ∈ Icc (0 : ℝ × ℝ) 1, ‖B.toFun 1 (G.1.coupon c q)‖ < 11 / 10) ∨
        ∀ q ∈ Icc (0 : ℝ × ℝ) 1, 99 / 25 < ‖B.toFun 1 (G.1.coupon c q)‖) ∧
      (∀ u ∈ G.1.image, ‖B.toFun 1 u‖ < 11 / 10 → u ∈ Canon.Skein.modelBox) ∧
      ∀ u ∈ G.1.image, 99 / 25 < ‖B.toFun 1 u‖ → u ∉ columnBox (-(16 / 15)) (16 / 15) := by
  set G₁ := Canon.RibbonValue.moved G₀ B.symm with hG₁def
  have hright : ∀ v, B.toFun 1 (B.symm.toFun 1 v) = v := fun v => B.right_inv 1 v
  have hΦd : Differentiable ℝ (B.toFun 1) := (B.smooth_at 1).differentiable (by simp)
  have hL : L.toFramedLink.image = L.toLink.image := HandleCalculus.image_toFramedLink L
  have himg : G₁.1.image = B.symm.toFun 1 '' G₀.1.image :=
    Canon.RibbonValue.image_moved G₀ B.symm
  have hmem : ∀ u ∈ G₁.1.image, B.toFun 1 u ∈ G₀.1.image := by
    rw [himg]
    rintro _ ⟨v, hv, rfl⟩
    rwa [hright]
  have hoff : ∀ u ∈ G₁.1.image, B.toFun 1 u ∉ L.toLink.image := fun u hu hm =>
    disjoint_left.1 hd (hL.ge hm) (hmem u hu)
  have hpic : IsPicturedAlong (F ∘ B.toFun 1) G₁ TX := by
    refine hG₀.comp ?_ (fun u _ => (hΦd u).mdifferentiableAt)
      (fun u hu => (hFl _ (hoff u hu)).mdifferentiableAt (by simp))
      fun u _ => EventuallyEq.refl _ _
    rw [hG₁def, Canon.RibbonValue.moved]
    show (RibbonPicture.ofGraph (G₀.1.map (B.symm.smooth_at 1).contMDiff
      (B.symm.injective_at 1) (Canon.RibbonValue.injective_mfderiv_end B.symm))).map _ = _
    rw [Canon.EmbeddedRibbonGraph.ofGraph_map]
    rw [RibbonPicture.map_map_of_eventuallyEq (g := B.symm.toFun 1) (f := B.toFun 1) (k := id)
      (fun d hd' => RibbonPicture.direction_proj G₀.1 d hd')
      (fun z _ => Eventually.of_forall hright)
      (fun z _ => (((B.symm.smooth_at 1).differentiable (by simp)) z).mdifferentiableAt)
      (fun z _ => (hΦd _).mdifferentiableAt), RibbonPicture.map_id_self]
  have hp : IsPulled row w k B φ₁ e₁ L F TX G₁ :=
    ⟨hw, hk, hB, hF, hFl, hcol, hpic, hoff⟩
  obtain ⟨W, hW, hWs, hW0, hpicG, hstraight⟩ := hp.exists_turned_family h
  set G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3 :=
    ClosedEmbeddedRibbonGraph.reframe G₁ (hW 1) with hG
  have hGimg : G.1.image = G₁.1.image := G₁.1.image_reframe (hW 1)
  have hLimg : (L.stage B.symm 1).toFramedLink.image = B.symm.toFun 1 '' L.toLink.image :=
    L.image_stage_one B.symm
  have hd₁ : Disjoint (L.stage B.symm 1).toFramedLink.image G₁.1.image := by
    rw [hLimg, himg, disjoint_image_iff (B.symm.injective_at 1), ← hL]
    exact hd
  have hd' : Disjoint (L.stage B.symm 1).toFramedLink.image G.1.image := hGimg ▸ hd₁
  refine ⟨G, hd', hpicG, hGimg.trans himg, ?_, ?_, fun ρ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the colours
    rfl
  · -- without the link
    refine Relation.EqvGen.trans _ _ _ (Canon.RibbonValue.isIsotopic_moved G₀ B.symm) (.rel _ _ ?_)
    refine ⟨fun i p => ⟨(G₁.1.loop i p.2).proj, W p.1 (.inl i) p.2⟩,
      fun i p => ⟨(G₁.1.edge i p.2).proj, W p.1 (.inr i) p.2⟩,
      fun c p => G₁.1.coupon c p.2, fun i p => ?_, fun i p hp => ?_,
      fun c => (G₁.1.smooth_coupon c).comp contDiff_snd.contMDiff,
      fun S => ⟨ClosedEmbeddedRibbonGraph.reframe G₁ (hW S), Equiv.refl _, Equiv.refl _,
        Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩,
      fun i t => Bundle.TotalSpace.ext rfl (heq_of_eq (hW0 (.inl i) t (mem_univ t))),
      fun i t ht => Bundle.TotalSpace.ext rfl (heq_of_eq (hW0 (.inr i) t ht)),
      fun c p _ => rfl, Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · refine contMDiffWithinAt_univ.1 (Canon.contMDiffWithinAt_framedPoint
        ((G₁.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff p).contMDiffWithinAt ?_)
      have h' := hWs (.inl i) p ⟨mem_univ _, mem_univ _⟩
      rwa [show G₁.1.domain (.inl i) = univ from rfl, univ_prod_univ] at h'
    · exact Canon.contMDiffWithinAt_framedPoint
        ((G₁.1.smooth_edge i p.2 hp.2).comp p
          contDiff_snd.contMDiff.contMDiffAt.contMDiffWithinAt fun _ hq => hq.2)
        (hWs (.inr i) p hp)
  · -- beside the link
    refine Relation.EqvGen.trans _ _ _
      (Canon.RibbonValue.withLoops_isIsotopic_of_motion L (L.stage B.symm 1) (Equiv.refl _) B.symm
        (fun i => ⟨.id, fun t => rfl,
          ((L.stage B.symm 1).isFraming i).homotopic_refl⟩)
        (Canon.RibbonValue.isCarriedBy_moved G₀ B.symm) (fun _ => ρ) hd hd₁) ?_
    set Cg : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3 :=
      (L.stage B.symm 1).toFramedLink.toRibbonGraph
      (fun _ => ρ : Fin (L.stage B.symm 1).toFramedLink.numComponents → C)
    have hC : Cg.1.image = (L.stage B.symm 1).toFramedLink.image :=
      Canon.FramedLink.image_toRibbonGraph _ _
    have e₀ : Disjoint G₁.1.image Cg.1.image := hC ▸ hd₁.symm
    have e₁' : Disjoint (ClosedEmbeddedRibbonGraph.reframe G₁ (hW 1)).1.image Cg.1.image :=
      hC ▸ hd'.symm
    refine Relation.EqvGen.trans _ (G₁.union Cg e₀) _
      (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
        (Canon.EmbeddedRibbonGraph.hasPieces_union_comm Cg.1 G₁.1 e₀.symm)))
      (Relation.EqvGen.trans _ _ _
        (.rel _ _ (G₁.isotopyStep_reframe_family_union Cg hW hWs hW0 e₀ e₁'))
        (.rel _ _ (ClosedEmbeddedRibbonGraph.IsotopyStep.of_hasPieces
          (Canon.EmbeddedRibbonGraph.hasPieces_union_comm G.1 Cg.1 e₁'))))
  · -- the lanes
    intro d hd₂ hn
    obtain ⟨j, y, hy, r, hr, rfl⟩ := (congrArg Prod.fst hstraight).subset ⟨hd₂, hn⟩
    refine ⟨j, y, r, hy, hr, rfl, rfl, ?_, rfl⟩
    show (bif (row.get j).2 then r else -r) • (EuclideanSpace.single 1 1 : E3) =
      r • !₂[0, bif (row.get j).2 then 1 else -1, 0]
    generalize (row.get j).2 = up
    ext i
    fin_cases i <;> cases up <;> simp
  · intro j y hy
    obtain ⟨hd'', -⟩ := (congrArg Prod.fst hstraight).superset
      (show _ ∈ lineRibbons row (lanes row) _ from ⟨j, y, hy, 1, one_pos, rfl⟩)
    exact ⟨_, hd'', rfl⟩
  · have hsub : columnBox (-(16 / 15)) (-(11 / 20)) ⊆ laneShell B := by
      intro z hz
      obtain ⟨hb, hup, hlo⟩ :=
        norm_sumBox_le hw hk (Canon.Skein.columnBox_subset le_rfl (by norm_num) hz)
      refine ⟨?_, ?_⟩ <;> rw [hB z hb]
      · exact hlo (hz.2.2.2.trans (by norm_num))
      · exact hup
    refine ⟨fun i j hij => ?_, fun j => ?_, eq_empty_of_forall_notMem ?_, fun j y hy => ?_,
      fun d hd' hm => ?_⟩
    · show legPlace row.length i - 1 / 2 < legPlace row.length j - 1 / 2
      simp only [legPlace]
      gcongr
      exact_mod_cast hij
    · exact lt_of_le_of_lt (abs_lanes_le row j) (by norm_num)
    · rintro w' ⟨hc, p, hp⟩
      exact eq_empty_iff_forall_notMem.1 (congrArg Prod.snd hstraight) w' ⟨hc, p, hsub hp⟩
    · obtain ⟨hd'', -⟩ := (congrArg Prod.fst hstraight).superset
        (show _ ∈ lineRibbons row (lanes row) _ from
          ⟨j, y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, 1, one_pos, rfl⟩)
      exact ⟨_, hd'', rfl⟩
    · obtain ⟨j, y, hy, r, hr, rfl⟩ :=
        (congrArg Prod.fst hstraight).subset ⟨hd', hsub hm⟩
      refine ⟨j, rfl, rfl, ⟨?_, ?_⟩, ⟨rfl, ?_⟩, ?_, ?_⟩
      all_goals
        simp [Canon.Skein.RibbonPoint.direction, Canon.Skein.RibbonPoint.framed,
          Canon.Skein.RibbonExamples.coord_framedPoint, lineFraming]
      all_goals cases (row.get j).2 <;> simp [hr]
  · -- the coupons
    intro c
    by_contra hcon
    simp only [not_or, not_forall, not_lt, exists_prop] at hcon
    obtain ⟨⟨p, hp₁, hpn⟩, q, hq₁, hqn⟩ := hcon
    change 11 / 10 ≤ ‖B.toFun 1 (G₁.1.coupon c p)‖ at hpn
    change ‖B.toFun 1 (G₁.1.coupon c q)‖ ≤ 99 / 25 at hqn
    have hout : ∀ a ∈ Icc (0 : ℝ × ℝ) 1,
        ‖B.toFun 1 (G₁.1.coupon c a)‖ ≤ 1 ∨ 4 ≤ ‖B.toFun 1 (G₁.1.coupon c a)‖ := fun a ha => by
      by_contra hcon
      simp only [not_or, not_le] at hcon
      exact hp.coupon_notMem h c ha hcon
    obtain ⟨a, ha, hea⟩ := (convex_Icc (0 : ℝ × ℝ) 1).isPreconnected.intermediate_value
      hq₁ hp₁ (f := fun a => ‖B.toFun 1 (G₁.1.coupon c a)‖)
      ((hΦd.continuous.norm).comp_continuousOn (G₁.1.smooth_coupon c).continuous.continuousOn)
      (show (2 : ℝ) ∈ Icc _ _ from ⟨by
        rcases hout q hq₁ with h' | h' <;> [linarith; exact absurd hqn (not_le.2 (by linarith))],
        by rcases hout p hp₁ with h' | h' <;> [exact absurd hpn (not_le.2 (by linarith));
          linarith]⟩)
    rcases hout a ha with h' | h' <;> linarith
  · exact fun u hu hn => hp.mem_modelBox h (hGimg ▸ hu) hn
  · intro u _ hn hu
    obtain ⟨hb, hup, -⟩ := norm_sumBox_le hw hk hu
    rw [hB u hb] at hn
    exact absurd hup (not_le.2 hn)

end DGGPR.SphereSum

end
