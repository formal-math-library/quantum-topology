/-
Proof: the double of a compact Lie group is a quasi-Hamiltonian space of two copies of it.
-/
import Canon.FurtherTheorems.QuasiHamiltonian.Statements
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.DoublePair
import Canon.FurtherNotions.MaurerCartan

/-!
# The double `D(G)` of a compact Lie group: proof
-/

open LieGroup FurtherNotions.MaurerCartan
open scoped Manifold ContDiff

universe u

namespace FurtherTheorems.QuasiHamiltonian

/-- **The double `D(G)` is a quasi-Hamiltonian `G × G`-space.**

Route: the formula for the two-form is the definition of the wedge product.  For the rest the route
is the published computation, `LieGroup.isQuasiHamiltonian_doubleForm`. The pull-backs of the
Maurer–Cartan form and of the Cartan three-form along the two components of the moment map give the
exterior derivative of the two-form and the moment condition. Departure: the kernel of the two-form
is not solved for; it meets the kernel of the derivative of the moment map in zero, and
`LieGroup.isQuasiHamiltonian_of_disjoint` reads it off from that. -/
theorem isQuasiHamiltonian_double_proved {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G] [CompactSpace G]
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X) :
    letI : MulAction (G × G) (G × G) :=
      { smul := fun g p => (g.1 * p.1 * g.2⁻¹, g.2 * p.2 * g.1⁻¹)
        one_smul := fun p => show ((1 : G) * p.1 * (1 : G)⁻¹, (1 : G) * p.2 * (1 : G)⁻¹) = p by simp
        mul_smul := fun g h p =>
          show (g.1 * h.1 * p.1 * (g.2 * h.2)⁻¹, g.2 * h.2 * p.2 * (g.1 * h.1)⁻¹) =
            (g.1 * (h.1 * p.1 * h.2⁻¹) * g.2⁻¹, g.2 * (h.2 * p.2 * h.1⁻¹) * g.1⁻¹) by
              simp [mul_assoc] }
    (∀ (p : G × G) (u v : TangentSpace (I.prod I) p),
      letI a := mfderiv (I.prod I) I Prod.fst p
      letI b := mfderiv (I.prod I) I Prod.snd p
      m.doubleForm p ![u, v] =
        1 / 2 * (m.form (leftForm p.1 (a u)) (rightForm p.2 (b v)) -
          m.form (leftForm p.1 (a v)) (rightForm p.2 (b u))) +
        1 / 2 * (m.form (rightForm p.1 (a u)) (leftForm p.2 (b v)) -
          m.form (rightForm p.1 (a v)) (leftForm p.2 (b u)))) ∧
      IsQuasiHamiltonian (I.prod I) (m.prod m) m.doubleForm
        (fun p : G × G => (p.1 * p.2, p.1⁻¹ * p.2⁻¹)) :=
  ⟨fun p u v => by
    change (1 / 2 : ℝ) * (Manifold.wedgeOne (I.prod I) m.formCLM _ _ p ![u, v] +
      Manifold.wedgeOne (I.prod I) m.formCLM _ _ p ![u, v]) = _
    rw [Manifold.wedgeOne_apply_one, Manifold.wedgeOne_apply_one, mul_add]
    rfl, isQuasiHamiltonian_doubleForm m hm⟩

end FurtherTheorems.QuasiHamiltonian
