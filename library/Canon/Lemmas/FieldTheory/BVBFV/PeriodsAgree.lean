/-
The integrals over the simplices of a triangulation are the periods of de Rham classes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.RelativeTorsion
import Canon.Lemmas.Manifold.DeRhamPeriods.Triangulation

/-!
# Periods over the simplices of a triangulation of a polarised manifold

On the relative cycles of a triangulation of class `C¹` the sums of `BVBFV.facePeriod` are the
values of de Rham classes, so the relative torsion does not depend on the triangulation.

## Main results

* `BVBFV.periodsAgree`
* `BVBFV.IsRelativeTorsion.unique`: the relative torsion is unique.
-/

open Manifold Manifold.DeRhamPeriods AlgebraicTopology Finsupp
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The parametrisation of a face is the simplex read in affine coordinates. -/
theorem faceParametrisation_eq_toSingular {T : TriangulationB P.M} {q : ℕ} (s : T.Simplex q)
    {x : Fin q → ℝ} (hx : x ∈ affineSimplex q) :
    faceParametrisation T s.1 s.2.1 s.2.2 x =
      s.toSingular (affineSimplex.toStdSimplex ⟨x, hx⟩) := by
  classical
  refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
  show facePoint s.1 s.2.2 _ v = FunOnFinite.linearMap ℝ ℝ s.vertex _ v
  rw [dif_pos hx, FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  rfl

/-- **The integrals over the simplices of a triangulation of class `C¹` give the values of de Rham
classes.** -/
theorem periodsAgree {T : TriangulationB P.M} (hT : T.IsOfClass (𝓡∂ (n + 1)) 1) :
    PeriodsAgree P T := by
  intro q α a ha
  have hj := isBoundaryEmbedding_incl P
  have hη := hj.mem_cocyclesOn (s := P.aPart) α
  have h := (hj.hasPeriods_deRhamEquiv P.isClopen_aPart α).evalChain_toSSet hη
    (fun r hr => formIntegral_eq_zero_of_tangentialZero (hj.image_subset _)
      (fun x => (hη.1 x trivial).2) hr)
    (canSmooth_smoothMapsOfClass (hj.isClosed_image P.isClopen_aPart.isClosed)
      (hj.image_subset _) (hj.eventually_mem_image P.isClopen_aPart) (by simp)) hT
    (a := mapDomain (T.faceSimplex (relativeFaces_subset T) q) a) ha
    (f := fun s => faceParametrisation T s.1 s.2.1 s.2.2)
    fun s x hx => faceParametrisation_eq_toSingular s hx
  refine Eq.trans ?_ h.symm
  rw [sum_mapDomain_index (by simp) fun _ _ _ => by push_cast; ring]
  refine Finsupp.sum_congr fun s _ => congrArg _ ?_
  rw [facePeriod, dif_pos ⟨relativeFaces_subset T s.2.1, s.2.2⟩]
  rfl

variable {k : ℕ → ℕ} {h : ∀ p, Module.Basis (Fin (k p)) ℝ (P.cohomologyA p)} {t t' : ℝ}

/-- **The relative torsion does not depend on the triangulation.** -/
theorem IsRelativeTorsion.unique (ht : IsRelativeTorsion P h t)
    (ht' : IsRelativeTorsion P h t') : t = t' :=
  ht.eq ht' fun _ hT _ => periodsAgree hT

end BVBFV
