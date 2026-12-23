/-
Proof of the theorem on the Goldman Lie algebra and its trace representation.
-/
import Canon.Goldman.FreeLoopLieAlgebra.Statements
import Canon.Lemmas.Goldman.Product.IrreducibleLocus
import Canon.Lemmas.Goldman.Product.TraceRepresentation
import Canon.Surface.Basic.Witnesses.Invariants

/-!
# The Goldman Lie algebra and its trace representation: proof

The bracket of free classes is a Lie bracket, the absolutely irreducible representations of a
closed surface group in the invertible matrices have a symplectic quotient over `ℝ` or `ℂ`, and
the trace functions carry the bracket to the Poisson bracket.

## Main results

* `Goldman.loopLieAlgebra_traceRepresentation_proved`: the theorem.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open groupCohomology

noncomputable section

namespace Goldman

-- `Units.instChartedSpace` for matrices needs this option; with these instances first the
-- instances in the type of the theorem are those of the statement.
attribute [local instance high] complete_of_proper Module.Free.of_divisionRing in
set_option backward.isDefEq.respectTransparency false in
/-- **The Goldman Lie algebra of free loops and its trace representation.**

Route: two free homotopy classes have a generic pair of immersed loops
(`Goldman.exists_isGenericPair`); the irreducible locus is open with minimal centralisers by
Burnside's theorem (`Goldman.isOpen_absolutelyIrreducible`), and its quotient and symplectic form
are those of Goldman's theorem over the field (`Goldman.IsSmoothQuotient.exists_symplecticOver`);
the Jacobi identity comes from the crossings of a diagram of curves
(`Goldman.classPairing_jacobi`).
Departures: where Goldman shows independence of the generic pair by elementary moves of curves,
the bracket with a fixed curve is read off potentials for the crossings on a simply connected
cover, which depend only on the ends of a lift (`Goldman.exists_isPotentialOn_univ`), and a push
into the interior extends this to surfaces with boundary (`Goldman.hasWellDefinedBracket`); where
Goldman computes the cup product of the duals of two intersecting cycles with local coefficients,
the Hamiltonian vector of a trace function is given by an explicit cocycle of the crossings with
the loop (`Goldman.exists_crossingCocycle`), whose values give the bracket
(`Goldman.IsSmoothQuotient.exists_poissonBracket_eq`). -/
theorem loopLieAlgebra_traceRepresentation_proved
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
    [IsManifold J ∞ S] (o : Manifold.Orientation J S) :
    let cls := fun α : C^∞⟮𝓡 1, Circle; J, S⟯ =>
      FreeLoopClass.mk (⟨α, α.contMDiff.continuous⟩ : C(Circle, S))
    (∀ α β α' β', IsGenericPair α β → IsGenericPair α' β' → cls α = cls α' → cls β = cls β' →
      loopBracket o α β = loopBracket o α' β') ∧
    (∀ a b : FreeLoopClass S, ∃ α β, IsGenericPair α β ∧ cls α = a ∧ cls β = b) ∧
    ∃ L : LieAlgebraStructure ℤ (FreeLoopClass S →₀ ℤ),
      (∀ α β, IsGenericPair α β →
        L.bracket (Finsupp.single (cls α) 1) (Finsupp.single (cls β) 1) = loopBracket o α β) ∧
      ∀ (g : ℕ), Surface.IsOfType S g 0 0 → 1 ≤ g → ∀ (x : S) (K : Type) [RCLike K] (n : ℕ),
        let I := 𝓘(K, Matrix (Fin n) (Fin n) K)
        let U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* (Matrix (Fin n) (Fin n) K)ˣ) :=
          {φ | IsAbsolutelyIrreducible φ}
        let trForm : LinearMap.BilinForm K (Matrix (Fin n) (Fin n) K) :=
          (LinearMap.mul K (Matrix (Fin n) (Fin n) K)).compr₂ (Matrix.traceLinearMap (Fin n) K K)
        IsOpen[homTopology (FundamentalGroup S x)ᵐᵒᵖ (Matrix (Fin n) (Fin n) K)ˣ] U ∧
        (∃ (d : ℕ) (M : Type) (_ : TopologicalSpace M) (_ : T2Space M)
          (_ : ChartedSpace (EuclideanSpace K (Fin d)) M)
          (_ : IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M) (p : U → M),
          IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p) ∧
        (∃ c, IsFundamentalGroupCycle o x c) ∧
        ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
          [ChartedSpace (EuclideanSpace K (Fin d)) M]
          [IsManifold 𝓘(K, EuclideanSpace K (Fin d)) ∞ M] (p : U → M),
          IsSmoothQuotient I 𝓘(K, EuclideanSpace K (Fin d)) U p →
          ∃ Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I
              (Matrix (Fin n) (Fin n) K)ˣ).comp φ.1)) ≃ₗ[K]
              TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) (p φ),
            IsTangentIdentification I 𝓘(K, EuclideanSpace K (Fin d)) U p Θ ∧
            ∃ σ : ∀ m : M, TangentSpace 𝓘(K, EuclideanSpace K (Fin d)) m [⋀^Fin 2]→L[K] K,
              Manifold.IsSymplecticOver 𝓘(K, EuclideanSpace K (Fin d)) σ ∧
              (∀ (φ : U) (c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ),
                IsFundamentalGroupCycle o x c →
                ∀ u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I
                    (Matrix (Fin n) (Fin n) K)ˣ).comp φ.1)),
                  σ (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = cupPairing I trForm φ.1 c u v) ∧
              ∃ f : FreeLoopClass S → M → K,
                (∀ a, ContMDiff 𝓘(K, EuclideanSpace K (Fin d)) 𝓘(K, K) ∞ (f a)) ∧
                (∀ (φ : U) (γ : (FundamentalGroup S x)ᵐᵒᵖ) (l : C(Circle, S)),
                  FundamentalGroup.RepresentsLoop γ.unop l →
                  f (FreeLoopClass.mk l) (p φ) =
                    Matrix.trace (φ.1 γ : Matrix (Fin n) (Fin n) K)) ∧
                let F := fun (u : FreeLoopClass S →₀ ℤ) (m : M) => u.sum fun a k => k • f a m
                ∀ u v m, Manifold.IsPoissonBracketAt 𝓘(K, EuclideanSpace K (Fin d)) σ (F u) (F v) m
                  (F (L.bracket u v) m) := by
  intro cls
  refine ⟨hasWellDefinedBracket o, exists_isGenericPair o,
    { bracket := classPairing o
      bracket_self := (hasWellDefinedBracket o).classPairing_self
      jacobi := fun u v w => by
        have hs : ∀ a b, classPairing o a b = -classPairing o b a := fun a b => by
          have h := (hasWellDefinedBracket o).classPairing_self (a + b)
          simp only [map_add, LinearMap.add_apply, (hasWellDefinedBracket o).classPairing_self,
            zero_add, add_zero] at h
          exact eq_neg_of_add_eq_zero_right h
        rw [hs (classPairing o u v) w, hs (classPairing o v w) u, hs (classPairing o w u) v,
          ← neg_add, ← neg_add, neg_eq_zero]
        rw [← classPairing_jacobi o w u v] },
    fun _ _ h => (hasWellDefinedBracket o).classPairing_eq h,
    fun g hS hg x K _ n => ?_⟩
  intro I U trForm
  have hJ : BoundarylessManifold J S := ⟨fun {y} =>
    (J.isInteriorPoint_iff_not_isBoundaryPoint y).2 fun h => by
      have h' : y ∈ J.boundary S := h
      rwa [(hS.boundary_eq_empty_iff J finrank_euclideanSpace_fin).2 rfl] at h'⟩
  have hR := exists_traceRepresentation o (R := Matrix (Fin n) (Fin n) K) hS hg x
    (Matrix.traceLinearMap (Fin n) K K) (fun a b => Matrix.trace_mul_comm a b)
    (fun a h => Matrix.ext_iff_trace_mul_right.2 fun b => by
      rw [zero_mul, Matrix.trace_zero]
      exact h b)
    U isOpen_absolutelyIrreducible (fun h φ hφ => hφ.conj h)
    actsFreelyProperlyModCenter_absolutelyIrreducible
    fun φ hφ => IsAbsolutelyIrreducible.mem_minimal hφ
  refine ⟨isOpen_absolutelyIrreducible, hR.1, hR.2.1, fun d M _ _ _ _ p hp => ?_⟩
  obtain ⟨Θ, hΘ, σ, hσ, hval, f, hf, hfv, hbr⟩ := hR.2.2 d M p hp
  refine ⟨Θ, hΘ, σ, hσ, hval, f, hf, hfv, fun u v m => ⟨hσ, ?_, ?_, hbr u v m⟩⟩
  all_goals
    simp only [Finsupp.sum, zsmul_eq_mul]
    rw [← Finset.sum_fn]
    exact MDifferentiableAt.sum fun a _ =>
      mdifferentiableAt_const.mul ((hf a).mdifferentiableAt (by simp))

end Goldman

end
