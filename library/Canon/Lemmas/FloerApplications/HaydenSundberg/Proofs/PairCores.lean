/-
The cores of the pair with their circles and framings.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.CoreCurves
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PairFraming
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedFraming

/-!
# The cores of the pair

If the placed cores are in the classes of their polygons, with linking integral zero with the
placed parallels, then both placed pairs are framed isotopic to one pair of round circles with
vertical fields.

## Main results

* `FarFloer.HaydenSundberg.exists_pairCores`.
-/

open Set Function Knot Knot.PolygonChain
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The field of the ribbons is not tangent to the cores. -/
private theorem pairCoreField_ne_smul_deriv (i : Fin 2) (t a : ℝ) :
    pairCoreField ≠ a • deriv (pairCore i) t := by
  obtain ⟨hρ, hρ4⟩ := pairRounding_mem
  intro h
  set τ := t * (pairCorePolygons i).length / (2 * Real.pi) with hτ
  obtain ⟨e, -, -, -, -, hw, -⟩ := exists_pairCore_breaks
  obtain ⟨w, h₀, h₁, h₂, -⟩ := hw i ⌊τ - pairRounding⌋
  rw [real_inner_comm] at h₀ h₁ h₂
  have hpos := cornerRun_advances (f := innerSL ℝ w) hρ hρ4 (v := coreVertex i) (τ := τ) h₁ h₂
    ⟨by linarith [Int.floor_le (τ - pairRounding)],
      by linarith [Int.lt_floor_add_one (τ - pairRounding)]⟩
  rw [(hasDerivAt_pairCore i t).deriv, ← hτ, smul_smul] at h
  have h' := congrArg (innerSL ℝ w) h
  rw [map_smul, smul_eq_mul, innerSL_apply_apply, h₀] at h'
  have hc := (mul_eq_zero.1 h'.symm).resolve_right hpos.ne'
  rw [hc, zero_smul] at h
  have h2 := congrArg (fun p : E3 => p 0) h
  norm_num [pairCoreField] at h2

/-- **The cores of the pair**: there are two separate round circles with vertical fields that are
framed isotopic to the cores under either placement, as soon as these are in the class of the
placed polygons and have linking integral zero with their placed parallels. -/
theorem exists_pairCores : ∃ (C : Fin 2 → E3) (R : Fin 2 → ℝ) (M : FramedLink E3 2),
    (∀ i, 0 < R i) ∧ (∀ i j, i ≠ j → 2 * R i + 2 * R j ≤ dist (C i) (C j)) ∧
    (∀ i, range (M.toFun i) = {p | torusQ (C i) (R i) p = 0}) ∧
    (∀ i t, M.toFun i t = C i + R i • xyCircle 0 t) ∧
    (∀ i t, M.framing i t = !₂[0, 0, 1]) ∧
    ∀ side : Fin 2,
      (∀ Λ : Link 𝓘(ℝ, E3) E3 2, (∀ i t, Λ i t = pairPlacement side (pairCore i t)) →
        IsRoundedBy (polyLink 2 (1 / 200000) bandMovedCores) Λ ∨
          IsRoundedBy (polyLink 2 (1 / 200000) archMovedTriangles) Λ) →
      (∀ i, linkingIntegral (fun t => pairPlacement side (pairCore i t))
        (fun t => pairPlacement side (pairCore i t + pairCoreField)) = 0) →
      ∃ L : FramedLink E3 2, (∀ i t, L.toFun i t = pairPlacement side (pairCore i t)) ∧
        (∀ i t, L.framing i t = fderiv ℝ (pairPlacement side) (pairCore i t) pairCoreField) ∧
        M.IsotopicB L := by
  obtain ⟨C, R, M, hR, hsep, hM, hMfun, hMf, hiso⟩ := exists_pairFraming
  refine ⟨C, R, M, hR, hsep, hM, hMfun, hMf, fun side hclass hlk => ?_⟩
  obtain ⟨L, hL, hLf, hpush⟩ := (isSheetPlacement_pairPlacement side).exists_placedFraming
    pairSheet_isGood (ν := fun _ => pairCoreField) contDiff_pairCore periodic_pairCore
    deriv_pairCore_ne_zero pairCoreField_ne_smul_deriv
    (fun i t s hs => pairCore_mem_region i t hs.le) pairCore_injective
  refine ⟨L, hL, hLf, hiso L (hclass L.toLink hL) fun i => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := hpush i
  refine ⟨ε₀, hε₀, fun ε h0 h1 => ?_⟩
  rw [h ε h0 h1, show L.toFun i = fun t => pairPlacement side (pairCore i t) from funext (hL i)]
  exact hlk i

end FarFloer.HaydenSundberg

end
