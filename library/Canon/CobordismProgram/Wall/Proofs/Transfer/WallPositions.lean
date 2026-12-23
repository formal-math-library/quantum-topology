import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved
import Canon.CobordismProgram.Wall.Proofs.Collar.Patches
import Canon.CobordismProgram.Wall.Proofs.Transfer.Reposition

/-!
# Patches with positions across the wall

Placed patches keep their times, frames and labels when their positions are replaced by positions
`g` which vanish in the first slot, with a positive multiple of the last coordinate in that slot.
They are placed when `g`, that coordinate and the times determine the coordinates, and they have a
standard collar when near the wall `g` and the times do not see the last coordinate except for
the square of the first position in the last time.  The marks of the coordinates on the wall are
such positions.

## Main definitions

* `CobordismProgram.Transfer.wallPosition lam g`: `g` with the collar coordinate in the first slot.
* `CobordismProgram.Transfer.wallPatches A lam g`: patches with these positions.
* `CobordismProgram.Transfer.wallMark u`: the mark of the coordinates on the wall.

## Main results

* `CobordismProgram.Transfer.IsWallPositions.isPlaced`: the patches are placed.
* `CobordismProgram.Transfer.IsWallPositions.isCollarPatches`: they have a standard collar.
-/

open Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Patches (markPoint)
open CobordismGeneral.Generation (Coord)
open CobordismProgram.Collar (wallCoords collarShear reposition isPlaced_reposition IsCollarPatches)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Transfer

variable {n m K : ℕ} {P : Type*} [TopologicalSpace P]

/-- Positions `g` with a multiple of the last coordinate in the first slot. -/
def wallPosition (lam : P → ℝ) (g : Coord (n + 1) × P → Fin (K + 1) → ℝ) (q : Coord (n + 1) × P) :
    Fin (K + 1) → ℝ :=
  g q + Pi.single 0 (lam q.2 * q.1 (Fin.last n))

/-- Patches with these positions in place of their own. -/
abbrev wallPatches (A : Patches P (n + 1) m) (lam : P → ℝ)
    (g : Fin A.num → Coord (n + 1) × P → Fin (K + 1) → ℝ) : Patches P (n + 1) m :=
  reposition A (K + 1) fun i ↦ wallPosition lam (g i)

/-- Positions on the wall which with the collar coordinate and the times place patches. -/
structure IsWallPositions (A : Patches P (n + 1) m) (lam : P → ℝ)
    (g : Fin A.num → Coord (n + 1) × P → Fin (K + 1) → ℝ) : Prop where
  /-- The factor is positive. -/
  pos : ∀ p, 0 < lam p
  /-- It varies continuously. -/
  continuous : Continuous lam
  /-- The first slot is left free. -/
  apply_zero : ∀ i, ∀ q ∈ A.dom i, g i q 0 = 0
  /-- The positions are smooth along fibres. -/
  smooth : ∀ i, IsSmoothAlongFibres (g i) (A.dom i)
  /-- They are bounded. -/
  bounded : ∀ i, Bornology.IsBounded (g i '' A.dom i)
  /-- So is the collar coordinate. -/
  bounded_last : ∀ i, ∃ R, ∀ q ∈ A.dom i, |lam q.2 * q.1 (Fin.last n)| ≤ R
  /-- With the collar coordinate and the times they determine the coordinates. -/
  inj : ∀ {s : P} {i i' : Fin A.num} {u u' : Coord (n + 1)}, (u, s) ∈ A.dom i →
    (u', s) ∈ A.dom i' → g i (u, s) = g i' (u', s) → u (Fin.last n) = u' (Fin.last n) →
      A.time i (u, s) = A.time i' (u', s) → i = i' ∧ u = u'
  /-- With them they are immersive. -/
  immersive : ∀ i, ∀ q ∈ A.dom i, ∀ v, fibreDeriv (g i) q v = 0 → v (Fin.last n) = 0 →
    (A.deriv i q v).2 = 0 → v = 0

variable {A : Patches P (n + 1) m} {lam : P → ℝ}
  {g : Fin A.num → Coord (n + 1) × P → Fin (K + 1) → ℝ}

/-- The collar coordinate is smooth along fibres. -/
theorem isSmoothAlongFibres_collarCoord (hlam : Continuous lam) (S : Set (Coord (n + 1) × P)) :
    IsSmoothAlongFibres (fun q : Coord (n + 1) × P ↦ lam q.2 * q.1 (Fin.last n)) S :=
  IsSmoothAlongFibres.of_contDiff_param (g := fun z : Coord (n + 1) × ℝ ↦ z.2 * z.1 (Fin.last n))
    (contDiff_snd.mul ((contDiff_apply ℝ ℝ (Fin.last n)).comp contDiff_fst)) hlam S

variable (h : IsWallPositions A lam g)
include h

/-- The new positions are smooth along fibres. -/
theorem IsWallPositions.isSmoothAlongFibres (hA : ∀ i, IsOpen (A.dom i)) (i : Fin A.num) :
    IsSmoothAlongFibres (wallPosition lam (g i)) (A.dom i) :=
  ((h.smooth i).add ((isSmoothAlongFibres_collarCoord h.continuous (A.dom i)).comp_left
    (ContinuousLinearMap.single ℝ (fun _ : Fin (K + 1) ↦ ℝ) 0))).congr (hA i) fun _ _ ↦ rfl

/-- Their derivative. -/
theorem IsWallPositions.fibreDeriv_wallPosition {i : Fin A.num} {q : Coord (n + 1) × P}
    (hq : q ∈ A.dom i) (v : Coord (n + 1)) :
    fibreDeriv (wallPosition lam (g i)) q v =
      fibreDeriv (g i) q v + Pi.single 0 (lam q.2 * v (Fin.last n)) := by
  let L : Coord (n + 1) →L[ℝ] Fin (K + 1) → ℝ :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin (K + 1) ↦ ℝ) 0).comp
      (lam q.2 • ContinuousLinearMap.proj (Fin.last n))
  have hd : HasFDerivAt (fun x ↦ wallPosition lam (g i) (x, q.2)) (fibreDeriv (g i) q + L) q.1 :=
    ((h.smooth i).hasFDerivAt hq).add L.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv v

variable {k : Fin (n + 1) → ℕ} {D : MovingGrid P k} (hA : A.IsPlaced D)
include hA

/-- **The patches with these positions are placed.** -/
theorem IsWallPositions.isPlaced : (wallPatches A lam g).IsPlaced D := by
  refine isPlaced_reposition hA (h.isSmoothAlongFibres hA.isOpen)
      (fun {s i i' u u'} hu hu' e t ↦ ?_)
    (fun i q hq v hv hv' ↦ ?_) fun i ↦ ?_
  · have h0 : lam s * u (Fin.last n) = lam s * u' (Fin.last n) := by
      simpa [wallPosition, h.apply_zero i _ hu, h.apply_zero i' _ hu'] using congrFun e 0
    have hN := mul_left_cancel₀ (h.pos s).ne' h0
    refine h.inj hu hu' (funext fun j ↦ ?_) hN t
    have := congrFun e j
    simpa [wallPosition, hN] using this
  · rw [h.fibreDeriv_wallPosition hq] at hv
    have h0 : fibreDeriv (g i) q v 0 = 0 := by
      have hev : (fun x ↦ g i (x, q.2) 0) =ᶠ[𝓝 q.1] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(Continuous.prodMk_left q.2).continuousAt.preimage_mem_nhds
          ((hA.isOpen i).mem_nhds hq)] with x hx using h.apply_zero i _ hx
      exact DFunLike.congr_fun
        ((hasFDerivAt_pi'.1 ((h.smooth i).hasFDerivAt hq) 0).unique
          ((hasFDerivAt_const (0 : ℝ) q.1).congr_of_eventuallyEq hev)) v
    have hN : v (Fin.last n) = 0 := by
      simpa [h0, (h.pos q.2).ne'] using congrFun hv 0
    exact h.immersive i q hq v (by simpa [hN] using hv) hN hv'
  · obtain ⟨R, hR⟩ := h.bounded_last i
    obtain ⟨C, hC⟩ := (h.bounded i).exists_norm_le
    refine (isBounded_iff_forall_norm_le).2 ⟨C + R, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    refine (norm_add_le _ _).trans (add_le_add (hC _ ⟨q, hq, rfl⟩) ?_)
    rw [Pi.norm_single]
    exact (Real.norm_eq_abs _).trans_le (hR q hq)

omit hA in
/-- The first position. -/
theorem IsWallPositions.point_fst_zero {i : Fin A.num} {q : Coord (n + 1) × P}
    (hq : q ∈ A.dom i) : ((wallPatches A lam g).point i q).1 0 = lam q.2 * q.1 (Fin.last n) := by
  simp [Patches.point, inclLinear, wallPosition, h.apply_zero i q hq]

/-- **They have a standard collar** when near the wall neither the positions nor the times see
the last coordinate, but for the square of the first position in the last time, and the frames
there are block frames. -/
theorem IsWallPositions.isCollarPatches
    (hg : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 →
      ∀ᶠ q' in 𝓝 q, g i q' = g i (wallCoords q'.1, q'.2) ∧
        Function.update (A.time i q') (Fin.last n) (A.time i q' (Fin.last n) -
          (lam q'.2 * q'.1 (Fin.last n)) ^ 2) = A.time i (wallCoords q'.1, q'.2))
    (htangent : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 →
      ∀ j : Fin n, A.frame i q j.castSucc (Fin.last n) = 0)
    (hnormal : ∀ i, ∀ q ∈ A.dom i, q.1 (Fin.last n) = 0 →
      ∃ c > 0, A.frame i q (Fin.last n) = Pi.single (Fin.last n) c) :
    IsCollarPatches (wallPatches A lam g) lam where
  pos := h.pos
  continuous := h.continuous
  fst_zero i q hq := h.point_fst_zero hq
  frame_tangent := htangent
  frame_normal := hnormal
  product i q hq h0 := by
    filter_upwards [hg i q hq h0, (hA.isOpen i).mem_nhds hq] with q' hq' hdom
    obtain ⟨hgq, ht⟩ := hq'
    have e0 : g i (wallCoords q'.1, q'.2) 0 = 0 := hgq ▸ h.apply_zero i q' hdom
    refine Prod.ext (funext fun j ↦ ?_) ?_
    · simp only [collarShear, Patches.point]
      rcases eq_or_ne j 0 with rfl | hj
      · simp [CobordismGeneral.Sites.inclLinear_fst, wallPosition, e0, Collar.wallCoords_last]
      · rw [Function.update_of_ne hj]
        simp only [CobordismGeneral.Sites.inclLinear_fst]
        split_ifs with hjK
        · have hj' : (⟨j, hjK⟩ : Fin (K + 1)) ≠ 0 := fun e ↦ hj (congrArg Fin.val e)
          simp [wallPosition, hj', hgq]
        · rfl
    · refine Eq.trans ?_ ht
      change Function.update (A.time i q') _ (A.time i q' (Fin.last n) -
        ((wallPatches A lam g).point i q').1 0 ^ 2) = _
      rw [h.point_fst_zero hdom]

omit h hA

/-- The mark of the coordinates on the wall. -/
def wallMark (u : Coord (n + 1)) : Fin (n + 1 + 1) → ℝ :=
  markPoint 0 (wallCoords u)

/-- Its first slot is free. -/
theorem wallMark_zero (u : Coord (n + 1)) : wallMark u 0 = 0 := by
  simp [wallMark, markPoint]

/-- It does not see the last coordinate. -/
theorem wallMark_wallCoords (u : Coord (n + 1)) : wallMark (wallCoords u) = wallMark u :=
  congrArg (markPoint 0) (Collar.wallCoords_of_eq_zero (Collar.wallCoords_last u))

/-- It is smooth. -/
theorem contDiff_wallMark : ContDiff ℝ ∞ (wallMark (n := n)) :=
  (Patches.contDiff_markPoint 0).comp (contDiff_pi.2 fun r ↦ by
    rcases eq_or_ne r (Fin.last n) with rfl | hr
    · simpa [wallCoords] using contDiff_const
    · simpa [wallCoords, hr] using contDiff_apply ℝ ℝ r)

/-- With the last coordinate it determines the coordinates. -/
theorem eq_of_wallMark_eq {u u' : Coord (n + 1)} (h : wallMark u = wallMark u')
    (hN : u (Fin.last n) = u' (Fin.last n)) : u = u' := by
  obtain ⟨-, hu⟩ := Patches.markPoint_eq_iff.1 h
  funext r
  rcases eq_or_ne r (Fin.last n) with rfl | hr
  · exact hN
  · simpa [wallCoords, hr] using congrFun hu r

/-- With it it is immersive. -/
theorem eq_zero_of_fderiv_wallMark {u v : Coord (n + 1)} (h : fderiv ℝ wallMark u v = 0)
    (hN : v (Fin.last n) = 0) : v = 0 := by
  let W : Coord (n + 1) →L[ℝ] Coord (n + 1) := ContinuousLinearMap.pi fun r ↦
    if r = Fin.last n then 0 else ContinuousLinearMap.proj r
  have hW : ∀ x, W x = wallCoords x := fun x ↦ funext fun r ↦ by
    rcases eq_or_ne r (Fin.last n) with rfl | hr <;> simp [W, wallCoords, *]
  have hd : HasFDerivAt wallMark
      ((fderiv ℝ (markPoint 0) (wallCoords u)).comp W) u := by
    have h₁ := ((Patches.contDiff_markPoint 0).differentiable (by simp) (W u)).hasFDerivAt.comp u
      W.hasFDerivAt
    rw [hW u] at h₁
    exact h₁.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [wallMark, hW])
  rw [hd.fderiv] at h
  have hv := (injective_iff_map_eq_zero _).1 (Patches.injective_fderiv_markPoint 0 _) _ h
  change W v = 0 at hv
  rwa [hW, Collar.wallCoords_of_eq_zero hN] at hv

end CobordismProgram.Transfer
