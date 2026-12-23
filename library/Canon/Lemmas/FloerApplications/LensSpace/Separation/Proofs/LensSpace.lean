/-
The separated links of a lens space surgery.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Separation.Links
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.Knot.SphereTube
import Canon.Surgery.UnknotCharacterisation.Proofs.Diffeomorph

/-!
# The separated links of a lens space surgery

If the surgery with slope `p` on `K` is `L(p, q)`, the surgery with slope `p / (-q)` on the great
circle, then `K` and the great circle are components of two links with homeomorphic complements.

## Main results

* `FarFloer.LensSpace.exists_separated_links_of_lensSpace_surgery`.
-/

noncomputable section

open Metric Knot
open scoped Manifold ContDiff

namespace FarFloer.LensSpace

open OpenPartialHomeomorph (univBall)

/-- **The separated links of a lens space surgery.** -/
theorem exists_separated_links_of_lensSpace_surgery
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K} {p : ℕ} {q : ℤ}
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(p : ℤ)] ![1] oM)
    {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
    [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L}
    (hL : Manifold3.IsOrientedLensSpace p q oL)
    {h : M ≃ₜ L} (hh : oM.HomeomorphPreserves oL h) :
    ∃ (Lk Lk' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2) (Tk : Tube Lk)
      (Tk' : Tube Lk') (c : Lk.complement ≃ₜ Lk'.complement) (r s r' s' : ℤ) (ρ ρ' : ℝ),
      s * p - r = 1 ∧ s' * p + q * r' = 1 ∧ 0 < ρ ∧ 0 < ρ' ∧
      Lk.component 0 = K ∧ Lk'.component 0 = SphereTube.greatCircle ∧
      Tk.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      Tk'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ x, Tk 0 x = T 0 (x.1, univBall (0 : ℂ) ρ x.2)) ∧
      (∀ x, Tk' 0 x = SphereTube.tube 0 0 (x.1, univBall (0 : ℂ) ρ' x.2)) ∧
      (∀ (y : Lk.complement) (a b u : ℝ),
        y.1 = Tk 0 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y).1 = Tk' 1 ((p : ℝ) * a - b,
          Complex.exp ((u : ℂ) + (((s : ℝ) * b - r * a : ℝ) : ℂ) * Complex.I))) ∧
      ∀ (y : Lk.complement) (a b u : ℝ),
        y.1 = Tk 1 (a, Complex.exp ((u : ℂ) + (b : ℂ) * Complex.I)) →
        (c y).1 = Tk' 0 (-(q : ℝ) * b + s' * a,
          Complex.exp ((u : ℂ) + (((p : ℝ) * b + r' * a : ℝ) : ℂ) * Complex.I)) := by
  have hN := isOrientedDehnSurgery_tube_zero hL
  simpa using exists_separated_links hM hN (diffeomorphic_of_surgery_homeomorphPreserves hM hN hh)

end FarFloer.LensSpace
