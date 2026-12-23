/-
The twins of the legs in the collars of a cut.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.Collar
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.FigureCut
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.LegFigure
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.LiftedPicture

/-!
# The twins of the legs in the collars of a cut

Two balls show the coupons into and out of a row with radial legs and their collars are glued by
the turn.  A point of a leg in one collar then has a twin in the other: carried by the gluing the
two have one point, direction and colour.

## Main definitions

* `DGGPR.SphereSum.IsCollarPair`: two balls showing the figures, with glued collars.
* `DGGPR.SphereSum.SamePush`: two points of strands carried onto one point, direction and colour.

## Main results

* `DGGPR.SphereSum.IsCollarPair.exists_twin₁`, `DGGPR.SphereSum.IsCollarPair.exists_twin₂`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function RibbonGraphB
open DGGPR.Spanning
open Canon (collarShell)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]

/-- A chart after linear coordinates. -/
private theorem mfderiv_comp_linear {φ : E3 → Y} (L : ℝ × ℝ × ℝ →L[ℝ] E3) {p : ℝ × ℝ × ℝ}
    (hφ : MDifferentiableAt (𝓡 3) (𝓡 3) φ (L p)) (d : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun q => φ (L q)) p d : E3) = dmap φ (L p) (L d) := by
  have hL : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) L p :=
    mdifferentiableAt_iff_differentiableAt.2 L.differentiableAt
  have h := DFunLike.congr_fun (mfderiv_comp p hφ hL) d
  rw [mfderiv_eq_fderiv, L.fderiv] at h
  exact h


/-- The length along a ray of the lower half of the plane. -/
theorem norm_lowerRay {x s : ℝ} (hs : 0 ≤ s) :
    ‖s • (!₂[x, -1, 0] : E3)‖ = s * √(1 + x ^ 2) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, add_comm]

/-- The turn carries a ray of the lower half of the plane onto one of the upper half. -/
private theorem sphereTurn_ray (x s : ℝ) :
    Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) = (4 / (s * (1 + x ^ 2))) • !₂[x, 1, 0] := by
  have hn : ‖s • (!₂[x, -1, 0] : E3)‖ ^ 2 = s ^ 2 * (1 + x ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, add_comm]
  have hm : Canon.ModifiedStrand.mirror (!₂[x, -1, 0] : E3) = !₂[x, 1, 0] := by
    rw [Canon.ModifiedStrand.mirror_apply_o]
    simp
  rw [Canon.sphereTurn, hn, map_smul, hm, smul_smul]
  congr 1
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · field_simp

/-- Outwards along the one ray is inwards along the other. -/
private theorem dmap_sphereTurn_ray (x : ℝ) {s : ℝ} (hs : s ≠ 0) :
    dmap Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) !₂[x, -1, 0] =
      (-(4 / (s ^ 2 * (1 + x ^ 2)))) • !₂[x, 1, 0] := by
  have hv : s • (!₂[x, -1, 0] : E3) ≠ 0 := smul_ne_zero hs fun h => by
    simpa using congrArg (fun q : E3 => q 1) h
  have hd : DifferentiableAt ℝ Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) :=
    differentiableAt_sphereTurn hv
  show mfderiv (𝓡 3) (𝓡 3) Canon.sphereTurn (s • (!₂[x, -1, 0] : E3)) _ = _
  rw [mfderiv_eq_fderiv]
  refine (hd.hasFDerivAt.hasLineDerivAt (!₂[x, -1, 0] : E3)).unique ?_
  show HasDerivAt (fun t : ℝ => Canon.sphereTurn
    (s • (!₂[x, -1, 0] : E3) + t • (!₂[x, -1, 0] : E3))) _ 0
  simp only [← add_smul, sphereTurn_ray]
  have hc : 1 + x ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (s + t) * (1 + x ^ 2)) (1 + x ^ 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_add s).mul_const (1 + x ^ 2)
  refine (((hasDerivAt_const (0 : ℝ) (4 : ℝ)).fun_div h1 (by simpa using ⟨hs, hc⟩)).smul_const
    (!₂[x, 1, 0] : E3)).congr_deriv ?_
  congr 1
  simp
  field_simp

end Turn

variable {C : Type u} {M N₁ N₂ : Type} [TopologicalSpace M] [ChartedSpace E3 M]
  [TopologicalSpace N₁] [ChartedSpace E3 N₁] [IsManifold (𝓡 3) ∞ N₁] [TopologicalSpace N₂]
  [ChartedSpace E3 N₂] [IsManifold (𝓡 3) ∞ N₂]

/-- Carried by the two maps, the two coloured points have the same direction and colour at the
same point. -/
def SamePush {N N' : Type} [TopologicalSpace N] [ChartedSpace E3 N] [TopologicalSpace N']
    [ChartedSpace E3 N'] (e : N → M) (e' : N' → M)
    (z : Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)
    (z' : Σ x : N', TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) : Prop :=
  e' z'.1 = e z.1 ∧ dmap e' z'.1 z'.2.1 = dmap e z.1 z.2.1 ∧ z'.2.2.2 = z.2.2.2

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two balls show two figures and their collars are glued by the turn. -/
structure IsCollarPair (φ₁ : E3 → N₁) (φ₂ : E3 → N₂) (e₁ : N₁ → M) (e₂ : N₂ → M)
    (S₁ : Set (Σ x : N₁, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C))
    (S₂ : Set (Σ x : N₂, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C))
    (F₁ F₂ : Figure C) : Prop where
  /-- The first chart is differentiable. -/
  smooth₁ : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) φ₁ v
  /-- The second chart is differentiable. -/
  smooth₂ : ∀ v, MDifferentiableAt (𝓡 3) (𝓡 3) φ₂ v
  /-- The first chart is injective. -/
  injective₁ : Injective φ₁
  /-- The second chart is injective. -/
  injective₂ : Injective φ₂
  /-- The gluing is differentiable on the first collar. -/
  exterior₁ : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) e₁ (φ₁ v)
  /-- The gluing is differentiable on the second collar. -/
  exterior₂ : ∀ v ∈ collarShell, MDifferentiableAt (𝓡 3) (𝓡 3) e₂ (φ₂ v)
  /-- The collars are glued by the turn. -/
  turn : ∀ v ∈ collarShell, e₁ (φ₁ v) = e₂ (φ₂ (Canon.sphereTurn v))
  /-- What the first ball shows. -/
  ball₁ : {z ∈ S₁ | z.1 ∈ φ₁ '' closedBall 0 4} =
    (Figure.image (𝓡 3) (φ₁ ∘ _root_.Skein.ofCoords3) F₁).1
  /-- What the second ball shows. -/
  ball₂ : {z ∈ S₂ | z.1 ∈ φ₂ '' closedBall 0 4} =
    (Figure.image (𝓡 3) (φ₂ ∘ turnedPoint) F₂).1

variable {φ₁ : E3 → N₁} {φ₂ : E3 → N₂} {e₁ : N₁ → M} {e₂ : N₂ → M}
  {S₁ : Set (Σ x : N₁, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)}
  {S₂ : Set (Σ x : N₂, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}

omit [IsManifold (𝓡 3) ∞ N₁] [IsManifold (𝓡 3) ∞ N₂] [MonoidalCategory C]
  [RightRigidCategory C] in
/-- In the collar the differentials of the two charts, glued, differ by that of the turn. -/
theorem IsCollarPair.dmap_turn {F₁ F₂ : Figure C}
    (h : IsCollarPair φ₁ φ₂ e₁ e₂ S₁ S₂ F₁ F₂) {v : E3} (hv : v ∈ collarShell) (w : E3) :
    dmap e₂ (φ₂ (Canon.sphereTurn v))
        (dmap φ₂ (Canon.sphereTurn v) (dmap Canon.sphereTurn v w)) =
      dmap e₁ (φ₁ v) (dmap φ₁ v w) := by
  have hv' := Canon.sphereTurn_mem_collarShell hv
  have hs : MDifferentiableAt (𝓡 3) (𝓡 3) Canon.sphereTurn v :=
    (differentiableAt_sphereTurn
      (norm_pos_iff.1 (zero_lt_one.trans hv.1))).mdifferentiableAt
  have hopen : IsOpen collarShell := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have heq : (fun x => e₁ (φ₁ x)) =ᶠ[𝓝 v] fun x => e₂ (φ₂ (Canon.sphereTurn x)) := by
    filter_upwards [hopen.mem_nhds hv] with x hx using h.turn x hx
  rw [← dmap_comp (h.smooth₂ _) hs,
    ← dmap_comp (F := fun x => φ₂ (Canon.sphereTurn x)) (h.exterior₂ _ hv')
      ((h.smooth₂ _).comp v hs),
    ← dmap_congr heq, dmap_comp (h.exterior₁ _ hv) (h.smooth₁ v)]

private theorem ofCoords3_legRay {n : ℕ} (j : Fin n) :
    _root_.Skein.ofCoords3 (legRay n j) = !₂[legPlace n j - 1 / 2, -1, 0] := by
  rw [_root_.Skein.ofCoords3_apply]
  rfl

private theorem exists_turned : ∃ L : ℝ × ℝ × ℝ →L[ℝ] E3,
    (∀ p, L p = turnedPoint p) ∧
      ∀ (n : ℕ) (j : Fin n), L (legRay n j) = !₂[legPlace n j - 1 / 2, 1, 0] := by
  refine ⟨_root_.Skein.ofCoords3.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (-ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))), fun p => ?_, fun n j => ?_⟩
  · rfl
  · simp [legRay, _root_.Skein.ofCoords3_apply]

variable (h : IsCollarPair φ₁ φ₂ e₁ e₂ S₁ S₂ (capFigure row hrow u₀) (cupFigure row hrow v₀))
include h

omit [IsManifold (𝓡 3) ∞ N₁] [IsManifold (𝓡 3) ∞ N₂] in
/-- A leg in the first collar is one in the second, glued. -/
theorem IsCollarPair.exists_twin₁
    {z : Σ x : N₁, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ S₁)
    {v : E3} (hv : v ∈ collarShell) (hzv : z.1 = φ₁ v) :
    (∃ (j : Fin row.length) (s : ℝ), 0 < s ∧ v = s • !₂[legPlace row.length j - 1 / 2, -1, 0]) ∧
      ∃ z' ∈ S₂, z'.1 = φ₂ (Canon.sphereTurn v) ∧ SamePush e₁ e₂ z z' := by
  obtain ⟨q, hq, rfl⟩ := h.ball₁.subset
    ⟨hz, v, mem_closedBall_zero_iff.2 hv.2.le, hzv.symm⟩
  obtain ⟨j, s, ρ, a, l, hρ, -, hs, rfl⟩ := (mem_capFigure_fst_iff u₀ q).1 hq
  set x := legPlace row.length j - 1 / 2 with hx
  set c := 1 + x ^ 2 with hc
  have hc0 : 0 < √c := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < s := pos_of_mul_pos_left
    ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) hc0.le
  have hvs : v = s • !₂[x, -1, 0] := by
    have := h.injective₁ (show φ₁ (_root_.Skein.ofCoords3 (s • legRay _ j)) = φ₁ v from hzv)
    rw [map_smul, ofCoords3_legRay] at this
    exact this.symm
  refine ⟨⟨j, s, hs0, hvs⟩, ?_⟩
  obtain ⟨L, hL, hL'⟩ := exists_turned
  set s' := 4 / (s * c) with hs'
  have hturn : Canon.sphereTurn v = s' • !₂[x, 1, 0] := by rw [hvs, sphereTurn_ray]
  have hs'N : s' * √c = 4 / (s * √c) := by
    rw [hs', div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 4 * s * Real.mul_self_sqrt (show (0 : ℝ) ≤ c by positivity)
  have hvn : ‖v‖ = s * √c := by rw [hvs, norm_lowerRay hs0.le]
  have hmem : s' * √c ∈ Icc (coneRadius (1 / 4)) 4 := by
    rw [hs'N, ← hvn]
    have h0 : 0 < ‖v‖ := zero_lt_one.trans hv.1
    refine ⟨coneRadius_quarter_lt_one.le.trans ((le_div_iff₀ h0).2 (by linarith [hv.2])),
      (div_le_iff₀ h0).2 (by linarith [hv.1])⟩
  have hq' := (mem_cupFigure_fst_iff (hrow := hrow) v₀ _).2
    ⟨j, s', ρ * (4 / (s ^ 2 * c)), 1, 0, by positivity, one_pos, hmem, rfl⟩
  obtain ⟨hz', hz'4⟩ := h.ball₂.symm.subset (mem_image_of_mem _ hq')
  have h₁ :=
    h.smooth₁ (_root_.Skein.ofCoords3 (s • legRay _ j))
  have h₂ := h.smooth₂ (L (s' • legRay _ j))
  have hT : φ₂ ∘ turnedPoint = fun p => φ₂ (L p) := funext fun p => by simp [hL]
  have hp₂ : L (s' • legRay _ j) = Canon.sphereTurn v := by rw [map_smul, hL', hturn]
  have hp₁ : _root_.Skein.ofCoords3 (s • legRay _ j) = v := by
    rw [map_smul, ofCoords3_legRay, hvs]
  have hfst : φ₂ (turnedPoint (s' • legRay _ j)) = φ₂ (Canon.sphereTurn v) := by rw [← hL, hp₂]
  refine ⟨_, hz', hfst, (congrArg e₂ hfst).trans
    ((h.turn v hv).symm.trans (congrArg e₁ hzv.symm)), ?_, rfl⟩
  show dmap e₂ (φ₂ (turnedPoint _)) (mfderiv _ _ (φ₂ ∘ turnedPoint) _ _ : E3) =
    dmap e₁ (φ₁ (_root_.Skein.ofCoords3 _))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun p => φ₁ (_root_.Skein.ofCoords3 p)) _ _ : E3)
  rw [hT, mfderiv_comp_linear L h₂, mfderiv_comp_linear _root_.Skein.ofCoords3 h₁, hfst, hp₁, hp₂,
    map_smul, map_smul, hL', ofCoords3_legRay, ← h.dmap_turn hv, hvs,
    dmap_smul Canon.sphereTurn, dmap_sphereTurn_ray x hs0.ne', smul_smul]
  congr 3
  rw [← hc]
  ring

omit [IsManifold (𝓡 3) ∞ N₁] [IsManifold (𝓡 3) ∞ N₂] in
/-- A leg in the second collar is one in the first, glued. -/
theorem IsCollarPair.exists_twin₂
    {z : Σ x : N₂, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ S₂)
    {w : E3} (hw : w ∈ collarShell) (hzw : z.1 = φ₂ w) :
    (∃ (j : Fin row.length) (s : ℝ), 0 < s ∧
      Canon.sphereTurn w = s • !₂[legPlace row.length j - 1 / 2, -1, 0]) ∧
      ∃ z' ∈ S₁, z'.1 = φ₁ (Canon.sphereTurn w) ∧ SamePush e₂ e₁ z z' := by
  obtain ⟨L, hL, hL'⟩ := exists_turned
  obtain ⟨q, hq, rfl⟩ := h.ball₂.subset
    ⟨hz, w, mem_closedBall_zero_iff.2 hw.2.le, hzw.symm⟩
  obtain ⟨j, s, ρ, a, l, hρ, -, hs, rfl⟩ := (mem_cupFigure_fst_iff v₀ q).1 hq
  set x := legPlace row.length j - 1 / 2 with hx
  set c := 1 + x ^ 2 with hc
  have hcpos : 0 < c := by positivity
  have hc0 : 0 < √c := Real.sqrt_pos.2 hcpos
  have hs0 : 0 < s := pos_of_mul_pos_left
    ((coneRadius_pos ⟨by norm_num, by norm_num⟩).trans_le hs.1) hc0.le
  set s' := 4 / (s * c) with hs'
  have hws : w = s • !₂[x, 1, 0] := by
    have := h.injective₂ (show φ₂ (turnedPoint (s • legRay _ j)) = φ₂ w from hzw)
    rw [← hL, map_smul, hL'] at this
    exact this.symm
  have hs'0 : 0 < s' := by positivity
  have hback : Canon.sphereTurn (s' • (!₂[x, -1, 0] : E3)) = w := by
    rw [sphereTurn_ray, hws, ← hc, hs']
    congr 1
    field_simp
  have hturn : Canon.sphereTurn w = s' • !₂[x, -1, 0] := by
    rw [← hback, Canon.sphereTurn_sphereTurn]
  refine ⟨⟨j, s', hs'0, hturn⟩, ?_⟩
  have hv : s' • (!₂[x, -1, 0] : E3) ∈ collarShell := hturn ▸ Canon.sphereTurn_mem_collarShell hw
  have hmem : s' * √c ∈ Icc (coneRadius (1 / 4)) 4 := by
    rw [← norm_lowerRay hs'0.le]
    exact ⟨coneRadius_quarter_lt_one.le.trans hv.1.le, hv.2.le⟩
  have hq' := (mem_capFigure_fst_iff (hrow := hrow) u₀ _).2
    ⟨j, s', ρ * (s' ^ 2 * c / 4), 1, 0, by positivity, one_pos, hmem, rfl⟩
  obtain ⟨hz', hz'4⟩ := h.ball₁.symm.subset (mem_image_of_mem _ hq')
  have h₁ :=
    h.smooth₁ (_root_.Skein.ofCoords3 (s' • legRay _ j))
  have h₂ := h.smooth₂ (L (s • legRay _ j))
  have hT : φ₂ ∘ turnedPoint = fun p => φ₂ (L p) := funext fun p => by simp [hL]
  have hp₂ : L (s • legRay _ j) = w := by rw [map_smul, hL', hws]
  have hp₁ : _root_.Skein.ofCoords3 (s' • legRay _ j) = Canon.sphereTurn w := by
    rw [map_smul, ofCoords3_legRay, hturn]
  have hfst : φ₁ (_root_.Skein.ofCoords3 (s' • legRay _ j)) = φ₁ (Canon.sphereTurn w) := by
    rw [hp₁]
  refine ⟨_, hz', hfst, (congrArg e₁ hfst).trans (((h.turn _ (Canon.sphereTurn_mem_collarShell
    hw)).trans (by rw [Canon.sphereTurn_sphereTurn])).trans (congrArg e₂ hzw.symm)), ?_, rfl⟩
  show dmap e₁ (φ₁ (_root_.Skein.ofCoords3 _))
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (fun p => φ₁ (_root_.Skein.ofCoords3 p)) _ _ : E3) =
    dmap e₂ (φ₂ (turnedPoint _)) (mfderiv _ _ (φ₂ ∘ turnedPoint) _ _ : E3)
  rw [hT, mfderiv_comp_linear L h₂, mfderiv_comp_linear _root_.Skein.ofCoords3 h₁, ← hL, hp₁, hp₂,
    map_smul, map_smul, hL', ofCoords3_legRay, hturn, ← h.dmap_turn hv, hback,
    dmap_smul Canon.sphereTurn, dmap_sphereTurn_ray x hs'0.ne', smul_smul]
  congr 3
  rw [← hc]
  field_simp

end DGGPR.SphereSum

end
