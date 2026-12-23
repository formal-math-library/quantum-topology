/-
The modified quantum master equation from hidden faces that vanish in total.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Proofs.Solution
import Canon.FieldTheory.BVBFV.Proofs.AdaptedTriangulation
import Canon.Lemmas.RefinedNotions.BVBFV.HiddenTotals
import Canon.Lemmas.QuantisationTheory.BVBFV.MasterEquationFree
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.MasterEquation

/-!
# The master equation from hidden faces that vanish in total

Every state satisfies the modified quantum master equation if short loops contribute zero and, for
every Feynman graph, so do in total the faces of its configuration space where more than two
vertices collapse in the bulk.  For two vertices this is an assumption in two special cases only.

## Main results

* `RefinedNotions.exists_isState`: a state exists.
* `RefinedNotions.masterOperator_eq_zero_of_totals`: faces in total for each number of edges.
* `RefinedNotions.masterOperator_eq_zero_of_graphs`: **faces in total for every Feynman graph.**
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace RefinedNotions

open _root_.BVBFV _root_.BVBFV.FeynmanGraph FieldTheoryResults.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf) {ι : Type}
  [Fintype ι] [DecidableEq ι] (V : BFLikeTheory n P.M (1 : ι → ℤ))

/-- **A state exists.** -/
theorem exists_isState : ∃ Ψ, (ResidualSpace.ofBases c).IsState V Ψ :=
  FieldTheoryResults.BVBFV.exists_isState (fun _ b => exists_isRelativeTorsion_of_bases b) gf

variable {V} in
/-- A state on cohomological residual fields solves the equation if and only if the sum over
Feynman graphs does. -/
theorem masterOperator_eq_zero_iff_solvesModifiedQME
    {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing}
    (h : (ResidualSpace.ofBases c).IsState V Ψ) :
    (ResidualSpace.ofBases c).masterOperator V Ψ = 0 ↔
      QuantisationTheory.BVBFV.SolvesModifiedQME V.toInteraction c
        (feynmanState V.toInteraction c.gaugeData P.orientation P.boundaryOrientation) := by
  rw [masterOperator_eq_zero_iff h,
    QuantisationTheory.BVBFV.MasterEquationFree.state_eq_feynmanState _ _ fun _ _ => rfl]
  exact funext_iff

/-- **The equation holds** if short loops contribute zero and, for each number of edges, so do in
total the faces where more than two vertices collapse in the bulk, and in two special cases those of
two vertices, in total or at each point. -/
theorem masterOperator_eq_zero_of_totals
    (hs : ∀ (w : List (ι ⊕ ι)) (x : P.M), V.loopCoefficient w x ![] •
      (ResidualSpace.ofBases c).shortLoopDifferential x = 0)
    (hh : ∀ (k : ℕ) (l : List ((ResidualSpace.ofBases c).fields ι).Point) (e : ℕ),
      ∑ T : InteriorStratum k with 2 < T.1.card,
        ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
          graphFaceValue (V := V.toInteraction) (G := c.gaugeData) δ.next (Sum.inr T) = 0)
    (htwo : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular →
      (∀ (k : ℕ) (l : List ((ResidualSpace.ofBases c).fields ι).Point) (e : ℕ),
        ∑ T : InteriorStratum k with T.1.card = 2,
          ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
            graphFaceValue (V := V.toInteraction) (G := c.gaugeData) δ.next (Sum.inr T) = 0) ∨
        TwoVertexFacesVanish V.toInteraction c.gaugeData)
    {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing}
    (hΨ : (ResidualSpace.ofBases c).IsState V Ψ) :
    (ResidualSpace.ofBases c).masterOperator V Ψ = 0 := by
  refine (masterOperator_eq_zero_iff_solvesModifiedQME c hΨ).2
    (solvesModifiedQME_of_interiorFaceSum c
      ((ResidualSpace.shortLoopsContributeZero_iff V (.ofBases c)).2 hs) fun k l =>
        interiorFaceSum_eq_zero_of_totals (.ofBases c) V l (hh k l) ?_)
  by_cases h : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular
  · exact (htwo h).imp_left fun h => h k l
  · exact .inr (StatementNotions.BVBFV.twoVertexFacesVanish_of_special c V.satisfiesCME_toInteraction
      fun h' => absurd (by rwa [V.isUnimodular_toInteraction] at h') h)

open Classical in
/-- **The equation holds if for every Feynman graph its hidden faces contribute zero in total**,
where a graph is given by the numbers `E` of edges between the vertices and `L` of leaves at the
vertices, and a hidden face by the more than two vertices that collapse in the bulk.  In two special
cases the faces of two vertices contribute zero in total too, by assumption. -/
theorem masterOperator_eq_zero_of_graphs
    (hs : ∀ (w : List (ι ⊕ ι)) (x : P.M), V.loopCoefficient w x ![] •
      (ResidualSpace.ofBases c).shortLoopDifferential x = 0)
    (hh : ∀ (k : ℕ) (l : List ((ResidualSpace.ofBases c).fields ι).Point)
      (E : _ → _ → ℕ) (L : _ → Bool → ℕ),
      ∑ T : InteriorStratum k with 2 < T.1.card,
        ∑ Γ : FeynmanGraph V k (boundaryWord l) with
          (∀ a b, Γ.edges.countP (fun e => e.1.vertex = a ∧ e.2.vertex = b) = E a b) ∧
            ∀ a t, Γ.leaves.countP (fun g => g.vertex = a ∧ g.field.isLeft = t) = L a t,
          ∑ δ : Γ.Decoration,
            graphFaceValue (V := V.toInteraction) (G := c.gaugeData) δ.next (Sum.inr T) = 0)
    (htwo : n = 0 ∨ n = 2 ∧ ¬ V.IsUnimodular →
      ∀ (k : ℕ) (l : List ((ResidualSpace.ofBases c).fields ι).Point) (e : ℕ),
        ∑ T : InteriorStratum k with T.1.card = 2,
          ∑ Γ : FeynmanGraph V k (boundaryWord l) with Γ.edges.length = e, ∑ δ : Γ.Decoration,
            graphFaceValue (V := V.toInteraction) (G := c.gaugeData) δ.next (Sum.inr T) = 0)
    {Ψ : List ((ResidualSpace.ofBases c).fields ι).Point → StateRing}
    (hΨ : (ResidualSpace.ofBases c).IsState V Ψ) :
    (ResidualSpace.ofBases c).masterOperator V Ψ = 0 :=
  masterOperator_eq_zero_of_totals c V hs (fun k l e => Finset.sum_comm.trans
    (sum_eq_zero_of_graphs (fun E L => Finset.sum_comm.trans (hh k l E L)) e))
    (fun h => .inl (htwo h)) hΨ

end RefinedNotions
