import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightChart

/-!
# The star families without critical points

A straightening of the star part followed by the tilt of its data deforms all star families inside
the star part into those without critical points, and keeps those.  So their inclusion into the
star part is a weak equivalence.

## Main results

* `CobordismGeneral.Generation.IsStarStraightening.isWeakEquivalence_inf_filtration_zero`: the
  old leg of a step of births.
* `CobordismGeneral.Generation.IsStarStraightening.isWeakEquivalence_inf_filtration_zero_of_orth`:
  the same over the axis slope, for data with orthogonal last vectors.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep)

noncomputable section

namespace CobordismGeneral.Generation

variable {j n i : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop}
  {d : Local.Index (j + 2)}

/-- A deformation which keeps the classes keeps the star families without critical points. -/
theorem KeepsStarClasses.value_mem_inf_filtration_zero
    (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    {H : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
    (hH : KeepsStarClasses H) ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L)
    (hx : x.1 ∈ ((filtration (j + 1) 0).set d).obj L) ⦃b : ℕ⦄
    (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)) :
    H.value x w ∈ (starPart p Q d ⊓ (filtration (j + 1) 0).set d).obj _ :=
  (starPart_inf_filtration hQ).le _
    ⟨hH.star x w, hH.old x (monotone_filtration (Nat.zero_le _) _ hx) w⟩

namespace IsStarStraightening

variable
  {H : Fin (n + 1) → Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d)}
  {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L →
    StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card i}

/-- **The old leg**: when the tilts of the data of a straightening are star families, the star
families without critical points include into all of them by a weak equivalence. -/
theorem isWeakEquivalence_inf_filtration_zero (h : IsStarStraightening H T)
    (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (htilt : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) ⦃b : ℕ⦄
      (w : C(Canon.TopologicalSimplex b, Canon.TopologicalSimplex L.unop.len × unitInterval)),
        (T x).tilt.family (a := ⦋b⦌) w ∈ (starPart p Q d).obj _) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show starPart p Q d ⊓ (filtration (j + 1) 0).set d ≤ starPart p Q d from inf_le_left)) := by
  refine Sweep.isWeakEquivalence_homOfLE_of_sweeps inf_le_left
    (Fin.snoc H (StraightData.tiltSweep h.natural)) (fun l L x b w ↦ ?_)
    (fun l L x hx b w ↦ ?_) (fun L x ↦ ?_) (fun l L x ↦ ?_) fun L x ↦ ?_
  · cases l using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact htilt x w
    | cast l => rw [Fin.snoc_castSucc]; exact (h.keeps l).star x w
  · cases l using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      refine ⟨htilt x w, StraightData.tiltSweep_mem h.natural x ?_ w⟩
      rw [← h.finish x]
      exact ((h.keeps (Fin.last n)).value_mem_inf_filtration_zero hQ x hx.2 _).2
    | cast l =>
      rw [Fin.snoc_castSucc]
      exact (h.keeps l).value_mem_inf_filtration_zero hQ x hx.2 w
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    exact h.start x
  · cases l using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
      exact (StraightData.tiltSweep_zero h.natural x).trans (h.finish x).symm
    | cast l =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact h.link l x
  · rw [Fin.snoc_last]
    exact ⟨htilt x _, StraightData.tiltSweep_finish_mem h.natural x⟩

open Matrix in
/-- **The old leg over the slope along the axis**: the tilts of data with orthogonal last vectors
are star families. -/
theorem isWeakEquivalence_inf_filtration_zero_of_orth
    {H : Fin (n + 1) → Sweep (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0})
      ((fieldBord (labelType (j + 2))).obj d)}
    {T : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L →
      StraightData (Canon.TopologicalSimplex L.unop.len) (fun r ↦ (d.2.unop r).len)
        (Bridge.toCanonGamma.obj d.1).card ((p : ℕ) + 1)}
    (h : IsStarStraightening H T)
    (horth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L) (s)
      (b : Fin p), ((T x).framing s).1 b.castSucc ⬝ᵥ ((T x).framing s).1 (Fin.last p) = 0) :
    Canon.IsWeakEquivalence (SSet.Subcomplex.homOfLE
      (show starPart p (fun J : CriticalData (j + 1 + 1) ↦
          J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d ⊓ (filtration (j + 1) 0).set d ≤
        starPart p _ d from inf_le_left)) :=
  h.isWeakEquivalence_inf_filtration_zero (fun _ hJ ↦ hJ.1) fun _ x _ w ↦
    (T x).tilt.family_mem_starPart _ fun s b ↦ horth x (w s).1 b

end IsStarStraightening

end CobordismGeneral.Generation
