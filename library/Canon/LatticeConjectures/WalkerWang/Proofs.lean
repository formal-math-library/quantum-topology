/-
The ground state of the Walker–Wang model of a modular category: proofs.
-/
import Canon.LatticeConjectures.WalkerWang.Statements
import Canon.Lemmas.LatticeConjectures.BranchingExistence
import Canon.Lemmas.LatticeConjectures.WalkerWang.Gauge.Existence
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.GroundState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetNone
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetStateSum
import Canon.Lemmas.LatticeConjectures.WalkerWang.Monomial.Column
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Assembly
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Projectors
import Canon.Lemmas.LatticeConjectures.WalkerWang.VertexCommute

/-!
# Unique ground state of the Walker–Wang model for modular input: proofs

## Main results

* `LatticeConjectures.walkerWang_groundSpace_finrank_eq_one_proved`: the proof of the statement
  for modular categories.
* `LatticeConjectures.walkerWang_groundSpace_finrank_eq_one_of_isPointed_proved`: the proof of
  the statement for pointed modular categories.
-/

namespace LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **Unique ground state for pointed modular input.**

Route: the source sketches a proof by killing flux and sliding handles for the three-torus only;
this proof departs from it and covers every cellulation. In lifted labels every string operator
moves one configuration to one configuration, by the boundary of its plaquette and with a phase
given by linking numbers in the ribbon surface (`PointedLift.loopOp_column`,
`PointedLift.toMul_plaquettePhase_add`), so the strings represent the group of assignments to
plaquettes by monomial unitaries, and their averages are commuting projections
(`PointedLift.plaquetteOp_projections`). The stabiliser with trivial character is made of the
jumps of functions on the pieces cut out by the curves, and nondegeneracy with the Euler relation
of the cellulation leaves exactly one fixed vector (`PointedLift.finrank_groundSpace_eq_one`). -/
theorem walkerWang_groundSpace_finrank_eq_one_of_isPointed_proved (T : FusionTheory M)
    (B : T.Braiding) (hT : IsPointed T) (hB : B.IsNondegenerate) (Γ : CombinatorialMapB D V E F)
    {P : Type*} [Fintype P] (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧ (∀ a, T.qdim a = 1) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
            inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
            L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
            ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
              L.plaquetteOp T B b q (L.plaquetteOp T B b p x)) ∧
        Module.finrank ℂ (L.groundSpace T B b) = 1 := by
  obtain ⟨K⟩ := nonempty_pointedLift B hT
  refine ⟨exists_isBranching Γ L.trivalent, K.qdim_eq_one, fun b => ?_⟩
  classical
  choose r hr hroot using fun v =>
    (CombinatorialMapB.IsBranching.existsUnique_isRoot b.2 L.trivalent v).exists
  obtain ⟨hA, hAA, hAB⟩ := L.vertexProj_projections T B b
  refine ⟨⟨hA, hAA, hAB, fun x y hx hy p => K.plaquetteOp_projections L b (L.chainBoundary b.1)
    (fun σ z => (K.plaquettePhase L b.1 r σ z).toMul) (K.toMul_plaquettePhase_add L b hr)
    (K.loopOp_column L b hr hroot) hx hy p⟩, ?_⟩
  exact K.finrank_groundSpace_eq_one L b hB hL hr hroot (K.loopOp_column L b hr hroot)

/-- **Unique ground state for modular input.**

Route: the source argues for the three-torus, from two properties of the string labelled by the
weighted sum of all objects: it kills flux, and other strings slide over it. This proof departs from
it: it covers every cellulation, uses killing alone, and counts the ground states by a trace. A
branching exists (`exists_isBranching`). On admissible configurations a string is the net of its
curve, rescaled by the weights of the fusion vertices
(`Modular.loopOp_mul_admissibleProjection_eq`), nets multiply as their curves unite
(`Modular.netOperator_mul_netOperator`) and fuse by the fusion rules
(`Modular.netOperator_mul_eq_sum`), so the plaquette operators are commuting idempotents, and
orthogonal projections as they do not increase norms (`PlaquetteCurves.norm_plaquetteOp_apply_le`,
`Modular.commuting_projections_of_nets`). The dimension of the ground space is the sum over the
labels of all curves of the traces of their nets, weighted by the dimensions and divided by `D²` for
each curve (`Modular.finrank_groundSpace_eq_sum_netOperator`); killing on each edge, which is
nondegeneracy (`sum_qdim_mul_hopfChar`), and the Euler relation of the cellulation give one
(`Modular.sum_trace_netOperator_all_eq`). -/
theorem walkerWang_groundSpace_finrank_eq_one_proved (T : FusionTheory M) (B : T.Braiding)
    (hB : B.IsNondegenerate) (Γ : CombinatorialMapB D V E F) {P : Type*} [Fintype P]
    (L : PlaquetteCurves Γ P) (hL : L.IsCellulation) :
    (∃ dir : E → D, Γ.IsBranching dir) ∧
      ∀ b : {dir : E → D // Γ.IsBranching dir},
        ((∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
          (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
          (∀ v p, Commute (T.vertexProj Γ b v) (L.plaquetteOp T B b p)) ∧
          ∀ x y, (∀ v, T.vertexProj Γ b v x = x) → (∀ v, T.vertexProj Γ b v y = y) → ∀ p,
            inner ℂ (L.plaquetteOp T B b p x) y = inner ℂ x (L.plaquetteOp T B b p y) ∧
            L.plaquetteOp T B b p (L.plaquetteOp T B b p x) = L.plaquetteOp T B b p x ∧
            ∀ q, L.plaquetteOp T B b p (L.plaquetteOp T B b q x) =
              L.plaquetteOp T B b q (L.plaquetteOp T B b p x)) ∧
        Module.finrank ℂ (L.groundSpace T B b) = 1 := by
  classical
  refine ⟨exists_isBranching Γ L.trivalent, fun b => ?_⟩
  have hbridge := fun p s => Modular.loopOp_mul_admissibleProjection_eq (L := L) (b := b) (B := B)
    L.trivalent p s
  have hunion := fun (lab : P → M) (act₁ act₂ : P → Bool)
      (hd : ∀ p, act₁ p = true → act₂ p = false) =>
    Modular.netOperator_mul_netOperator L lab B L.trivalent b hd
  have hfusion := fun p s t => Modular.netOperator_mul_eq_sum (L := L) (b := b) (s := s) (t := t)
    B (p₀ := p) (act := fun q => decide (q = p)) fun _ => decide_eq_true_iff
  exact ⟨Modular.commuting_projections_of_nets hbridge hunion hfusion
      fun p x => L.norm_plaquetteOp_apply_le B b p x,
    Modular.finrank_groundSpace_eq_one_of_nets hbridge hunion
      (fun lab => Modular.netOperator_none L lab B L.trivalent b) hfusion
      (Modular.sum_trace_netOperator_all_eq hB hL)⟩

end LatticeConjectures
