/-
Admissible flattenings over a continuous map are strong.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ClosedLift
import Canon.Lemmas.FiniteTypeFoundations.RefinedBlochInvariant.Existence

/-!
# Admissible flattenings over a continuous map

Let a degree-one ideal triangulation have the points at infinity of a map that is continuous on the
whole glued space. A vertex that goes to a cusp has a parabolic fixed point as its point at
infinity. At a vertex that goes to a point of the manifold every closed normal path in the link
lifts to a closed path, as the group acts freely. So the admissible choices of flattenings are the
strong flattenings.

## Main results

* `Hyperbolic.DegreeOneTriangulation.isParabolicFixedPoint_or_liftsToLoop`
* `Hyperbolic.DegreeOneTriangulation.IsStraightening.isAdmissible_iff`
-/

noncomputable section

open Hyperbolic.SiteCells
open scoped MatrixGroups

namespace Hyperbolic.DegreeOneTriangulation

/-- The corners that a closed normal path in the link of a vertex passes are at one vertex. -/
theorem toSpace_vertex_eq_of_isLinkCurve {K : OrderedGluing} {n : ℕ}
    {γ : Fin (n + 1) → Fin K.numTet × Fin 4 × Fin 4} {a : Fin (n + 1) → Fin 4}
    (hγ : K.IsLinkCurve γ a) (k : Fin (n + 1)) :
    K.toSpace (γ k).1 (stdSimplex.vertex (a k)) = K.toSpace (γ 0).1 (stdSimplex.vertex (a 0)) := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    obtain ⟨-, l, h, h'⟩ := hγ.2 k.castSucc
    have hp := hγ.1 k.castSucc
    rw [finRotate_apply] at hp
    have e : K.toSpace (γ k.castSucc).1 (stdSimplex.map (γ k.castSucc).2.2.succAbove
        (stdSimplex.vertex l)) = _ :=
      K.toSpace_face_partner ((γ k.castSucc).1, (γ k.castSucc).2.2) (stdSimplex.vertex l)
    rw [hp] at e
    change _ = K.toSpace (γ (k.castSucc + 1)).1 (stdSimplex.map (γ (k.castSucc + 1)).2.1.succAbove
        (stdSimplex.vertex l)) at e
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex, ← h, ← h', Fin.coeSucc_eq_succ] at e
    exact e.symm.trans ih

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {b c : Fin k → ℂ} {R : DegreeOneTriangulation S.Γ}

/-- **Closed normal paths in the links of vertices.** If a continuous map has an idealization with
the points at infinity of the triangulation, then each vertex of the triangulation is at a cusp or
all closed normal paths in its link lift to closed paths. -/
theorem isParabolicFixedPoint_or_liftsToLoop (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g b c) {f : R.gluing.Space → CuspCompactification S.Γ}
    (hf : Continuous f) (D : IdealizationData S.Γ R.gluing f) (hD : R.idealization.point = D.point)
    {n : ℕ} {γ : Fin (n + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4} {a : Fin (n + 1) → Fin 4}
    (hγ : R.gluing.IsLinkCurve γ a) :
    IsParabolicFixedPoint S.Γ (R.idealization.point (γ 0).1 (a 0)) ∨ R.LiftsToLoop γ := by
  have hL := h.closedLift_eq hΓ hf D
  rcases hp : h.closedLift hΓ hf D (γ 0).1 (stdSimplex.vertex (a 0)) with p | p
  · refine .inr ?_
    choose B hB hBp _ using fun k =>
      D.exists_translate_vertex_eq hL (toSpace_vertex_eq_of_isLinkCurve hγ k)
    refine ⟨B, hB, fun k j => ?_⟩
    obtain ⟨-, i, hi, hi'⟩ := hγ.2 k
    have hk := hγ.1 k
    rw [finRotate_apply] at hk
    obtain ⟨A, hA, hl, hpt⟩ := D.exists_translate_eq hL ((γ k).1, (γ k).2.2)
    have hv := hl (stdSimplex.vertex i)
    rw [hk] at hv hpt
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex, ← hi, ← hi'] at hv
    have hq := hBp k
    rw [hp] at hq
    rcases hk' : h.closedLift hΓ hf D (γ k).1 (stdSimplex.vertex (a k)) with q | q
    · have h₁ : moebius (B k) q = p := by
        rw [hk'] at hq
        exact Sum.inl_injective hq
      have h₂ : moebius (B (k + 1) * A) q = p := by
        have e := hBp (k + 1)
        rw [← hv, hk', hp] at e
        rw [map_mul]
        exact Sum.inl_injective e
      have h₃ : moebius (B k) = moebius (B (k + 1) * A) := by
        refine (inv_mul_eq_one.1 (S.free _ (S.Γ.mul_mem (S.Γ.inv_mem (hB k)) ?_) q ?_))
        · rw [map_mul]
          exact S.Γ.mul_mem (hB _) hA
        · show (moebius (B k)).symm (moebius (B (k + 1) * A) q) = q
          rw [h₂, ← h₁]
          exact (moebius (B k)).symm_apply_apply q
      rw [hD, ← hpt j, ← moebiusAtInfinity_mul]
      exact moebiusAtInfinity_eq_of_moebius_eq h₃ _
    · rw [hk'] at hq
      exact (Sum.inr_ne_inl hq).elim
  · rw [hD, h.point_eq_of_closedLift_eq hΓ hf D _ _ p hp]
    exact .inl p.2

/-- **Admissible flattenings over a continuous map are strong.** If the triangulation arises from an
idealization of a continuous map, then the admissible choices are the strong flattenings of its
shapes. -/
theorem IsStraightening.isAdmissible_iff (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g b c)
    {K : OrderedGluing} {ε : Fin K.numTet → ℤ} {f : K.Space → CuspCompactification S.Γ}
    (hf : Continuous f) {D : IdealizationData S.Γ K f} (hR : R.IsStraightening ε D)
    {F : Fin R.gluing.numTet → FlattenedBloch.Flattening} :
    R.IsAdmissible F ↔ (∀ t, (F t).z = R.idealization.shape t) ∧
      FlattenedBloch.IsStrongFlattening R.gluing R.sign F := by
  refine ⟨fun hF => ⟨hF.1.2.1, hF.1.1, hF.1.2.2.1, fun n γ a hγ => ?_, fun n => hF.1.2.2.2 (n + 1)⟩,
    fun hF => isAdmissible_of_isStrongFlattening hF.1 hF.2⟩
  obtain ⟨rfl, hR⟩ := Sigma.mk.inj_iff.1 hR.choose_spec.2
  exact hF.2 n γ a hγ (isParabolicFixedPoint_or_liftsToLoop hΓ h hf D
    (congrArg (·.2.1) (eq_of_heq hR)) hγ)

end Hyperbolic.DegreeOneTriangulation

end
