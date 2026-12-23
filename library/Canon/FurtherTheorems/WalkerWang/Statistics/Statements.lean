/-
The statistics of the surface anyons of Walker–Wang models: statement.
-/
import Canon.FusionTheory.Nondegenerate
import Canon.FurtherTheorems.WalkerWang.Statistics
import Canon.FurtherTheorems.WalkerWang.StringEnds
import Canon.FurtherNotions.BoundaryStrings.Excitations
import Canon.FurtherNotions.BoundaryStrings.SurfacePath
import Mathlib.Analysis.Complex.Circle

/-!
# Surface anyons of Walker–Wang models: statement

* `FurtherTheorems.WalkerWang.surfaceAnyons_statistics`: the ends of strings just above a smooth
  boundary are deconfined anyons with the fusion and braiding statistics of the category, and on the
  solid torus the ground space has one dimension for each label.
-/

open LatticeConjectures FurtherNotions.BoundaryStrings

namespace FurtherTheorems.WalkerWang

universe u v

/-- **Surface anyons carry the statistics of the category.** Let `T` be a fusion theory with a
braiding `B`, for instance a unitary modular tensor category in coordinates. Let `S` be a lattice
with smooth boundary in a three-dimensional region `X`, whose resolved and framed one-skeleton is
`Γ` and whose two-cells have the curves `L`. Then vertex bases exist, and for each choice of them:

* A string along a simple path just above the boundary surface commutes with the Hamiltonian except
  at its ends. If the path is open and the label of the string is non-trivial, then it makes a pair
  of deconfined point excitations at its ends.
* The excitations have the fusion statistics of the category: strings along the same open path,
  whose ends are in the same sheet of the framing, fuse by its F-symbols.
* They have the braiding statistics of the category: if two strings leave an edge side by side and
  end apart, then laying them in the other order exchanges them by its R-symbols. For instance, two
  semions get the phase `i`, and `SU(2)` at level `n` gives the anyons of its Chern–Simons theory.
  Strings that start in different states are linearly independent, and so are such pairs of strings.
* If the category is modular and `X` is a solid torus, then the ground space has one dimension for
  each label. The strings along a closed path that winds once round the solid torus take one ground
  state to an orthonormal basis of the ground space.

Catalogue: qt-thm-w-part-walker-wang-models-2
See more: kbs-three-dimensional-topological p.35 ; kbs-three-dimensional-topological p.23
Convention: the strings run along curves of a family K of disjoint curves that contains those of the two-cells; b gives the vertex bases, in the clause on fusion such that it directs the edges at both ends along the strings, and in the clause on braiding the edge where they start; right and the counterclockwise exchange R are as seen from outside. -/
theorem surfaceAnyons_statistics {M D : Type u} [Fintype M] [DecidableEq M]
    {V E F : Type*} {P Q : Type v} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype P] (T : FusionTheory M) (B : T.Braiding)
    (Γ : CombinatorialMapB D V E F) (L : PlaquetteCurves Γ P) (X : Type*) [TopologicalSpace X]
    (S : LatticeIn L X) (K : PlaquetteCurves Γ Q) (i : P → Q) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧ ∀ b : {dir : E → D // Γ.IsBranching dir},
      (∀ {q} (C : SurfacePath S K i q) (s : M),
        CommutesExceptAt L T B b (C.op T B b s) C.source C.target ∧
        (C.IsOpenPath → s ≠ T.one →
          CreatesDeconfinedExcitations L T B b (C.op T B b s) C.source C.target)) ∧
      (∀ {q} (C : SurfacePath S K i q) (d d' : D), IsAligned C.toStringPath d d' →
        b.1 (Γ.edge d) ≠ d → b.1 (Γ.edge d') ≠ d' →
          HasFusionStatistics fun s κ ι => C.endOp T B b s κ ι) ∧
      (∀ {q q'} (C : SurfacePath S K i q) (C' : SurfacePath S K i q') (d : D),
        IsFork d C.toStringPath C'.toStringPath → b.1 (Γ.edge d) ≠ d → ∀ s t : M,
          (∀ κ κ', HasBraidStatistics B (C.endOp T B b s κ) (C'.endOp T B b t κ')) ∧
          LinearIndependent ℂ (fun (ι κ : Σ x y, T.V s x y) => C.endOp T B b s κ ι) ∧
          LinearIndependent ℂ (fun (ι κ : Σ x y, T.V t x y) => C'.endOp T B b t κ ι) ∧
          LinearIndependent ℂ (fun (r : Σ x y u, T.V s y u × T.V t x y)
            (κ : Σ x y, T.V s x y) (κ' : Σ x y, T.V t x y) =>
              C.endOp T B b s κ ⟨r.2.1, r.2.2.1, r.2.2.2.1⟩ *
                C'.endOp T B b t κ' ⟨r.1, r.2.1, r.2.2.2.2⟩)) ∧
      (B.IsNondegenerate →
        Nonempty (X ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle) →
          Module.finrank ℂ (L.groundSpace T B b) = Fintype.card M ∧
          ∀ (R : PlaquetteCurves Γ (Option P)) (C : SurfacePath S R some none),
            C.WindsOnce → ∃ e : OrthonormalBasis M ℂ (L.groundSpace T B b),
              ∀ s, C.op T B b s (e T.one) = e s) :=
  sorry

end FurtherTheorems.WalkerWang
