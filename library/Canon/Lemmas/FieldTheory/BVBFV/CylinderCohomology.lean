/-
The cohomology of a cylinder relative to one of its ends.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.DeRhamPeriods.Dirichlet
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.Lemmas.StatementNotions.SeamAgreement.BordismPieces

/-!
# The cohomology of a cylinder relative to one of its ends

A cylinder `[0, 1] × X`, with the incoming end in the `A`-representation and the outgoing end in
the `B`-representation, has no cohomology relative to either end: it can be pushed to that end.

## Main results

* `BVBFV.subsingleton_cohomology_cylinder`
-/

open Set AlgebraicTopology
open scoped Manifold unitInterval
open BordismB (ClosedOrientedManifold)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ}

/-- The relative cohomology of a polarised manifold vanishes when the manifold can be deformed
into the part of its boundary on which the forms vanish. -/
theorem subsingleton_relativeDeRhamCohomology (P : PolarisedManifold n) {s : Set P.N}
    (hs : IsClopen s) (H : C(I × P.M, P.M)) (h0 : ∀ x, H (0, x) = x)
    (hH : ∀ t, ∀ x ∈ P.incl '' s, H (t, x) ∈ P.incl '' s) (h1 : ∀ x, H (1, x) ∈ P.incl '' s)
    (q : ℕ) : Subsingleton (P.dirichletCohomology ⟨s, hs.isOpen⟩ q) :=
  have := relativeCohomology.subsingleton_of_homotopy ℝ ℝ q H h0 hH h1
  ((Manifold.DeRhamPeriods.IsBoundaryEmbedding.of_isBoundary P.smooth_incl
    P.isBoundary).deRhamEquiv hs q).toEquiv.subsingleton

/-- **A cylinder has no cohomology relative to one of its ends.** -/
theorem subsingleton_cohomology_cylinder [NeZero n] (X : ClosedOrientedManifold n) (q : ℕ) :
    Subsingleton ((ofBordism (BordismB.cylinder X)).cohomologyA q) ∧
      Subsingleton ((ofBordism (BordismB.cylinder X)).cohomologyB q) := by
  set P := ofBordism (BordismB.cylinder X)
  have hin : P.incl '' P.aPart = {w : I × X.carrier | w.1 = 0} := by
    refine Subset.antisymm ?_ fun w (hw : w.1 = 0) => ⟨_, ⟨w.2, rfl⟩,
      (BordismB.cylinderDiffeomorph_inCollar_zero w.2).trans (Prod.ext hw.symm rfl)⟩
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact congrArg Prod.fst (BordismB.cylinderDiffeomorph_inCollar_zero x)
  have hout : P.incl '' P.bPart = {w : I × X.carrier | w.1 = 1} := by
    refine Subset.antisymm ?_ fun w (hw : w.1 = 1) => ⟨Sum.inr w.2, fun ⟨_, h⟩ => Sum.inl_ne_inr h,
      (BordismB.cylinderDiffeomorph_outCollar_zero w.2).trans (Prod.ext hw.symm rfl)⟩
    rintro _ ⟨x | x, hx, rfl⟩
    · exact (hx ⟨x, rfl⟩).elim
    · exact congrArg Prod.fst (BordismB.cylinderDiffeomorph_outCollar_zero x)
  have key (f : C(I × I, I)) (c : I) {s : Set P.N} (hs : IsClopen s)
      (hc : P.incl '' s = {w : I × X.carrier | w.1 = c}) (h0 : ∀ r, f (0, r) = r)
      (hf : ∀ t, f (t, c) = c) (h1 : ∀ r, f (1, r) = c) :
      Subsingleton (P.dirichletCohomology ⟨s, hs.isOpen⟩ q) := by
    refine subsingleton_relativeDeRhamCohomology P hs
      (⟨fun p => (f (p.1, p.2.1), p.2.2), by fun_prop⟩ : C(I × (I × X.carrier), I × X.carrier))
      (fun w => Prod.ext (h0 w.1) rfl) ?_ ?_ q
    · rw [hc]
      exact fun t w (hw : w.1 = c) => (congrArg (fun r => f (t, r)) hw).trans (hf t)
    · rw [hc]
      exact fun w => h1 w.1
  exact ⟨key ⟨fun p => σ p.1 * p.2, by fun_prop⟩ 0 P.isClopen_aPart hin (by simp) (by simp)
    (by simp), key ⟨fun p => σ (σ p.1 * σ p.2), by fun_prop⟩ 1 P.isClopen_aPart.compl hout
    (by simp) (by simp) (by simp)⟩

end BVBFV
