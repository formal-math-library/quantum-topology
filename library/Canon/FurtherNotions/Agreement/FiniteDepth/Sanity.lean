/-
Tests of finite depth as finiteness of the principal graph.
-/
import Canon.Lemmas.SharedLemmasB.LatticePrincipalGraph
import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.PathGraph
import Canon.Lemmas.FurtherNotions.PrincipalGraph.LoopValue
import Canon.Lemmas.FurtherNotions.PrincipalGraph.SimpleObjects
import Canon.PlanarAlgebra.Shaded.PrincipalGraph.Sanity
import Canon.FurtherNotions.Agreement.FiniteDepth

/-!
# Tests of finite depth as finiteness of the principal graph

Finiteness of the principal graph is compared with the ideals of the Jones projections, with the
distances from the distinguished vertex, with the isomorphism classes of simple objects and with
the depth of λ-lattices.  The trivial planar algebra has two vertices, and functions of even charge
give a finite graph with a vertex of depth two.  The Temperley–Lieb planar algebras of index at
least four and the functions of winding number zero have infinite graphs.  Index below four makes
the graph finite; if it is finite, the loop value is the norm of the graph and an algebraic integer.
-/

namespace FurtherNotions.FiniteDepthTests

open ShadedPlanar ShadedPlanar.Operations PlanarEmbedding

section General

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ : ℝ}

/-- **Agreement with the ideals of the Jones projections**: the principal graph is finite exactly
when in some depth the ideal of the last Jones projection is the whole algebra. -/
theorem hasFinitePrincipalGraph_iff_basicIdeal (h : IsSubfactor O δ) :
    HasFinitePrincipalGraph h ↔ ∃ k, O.basicIdeal (k + 1) = ⊤ :=
  (hasFiniteDepth_iff_hasFinitePrincipalGraph h).symm

/-- The principal graph is finite exactly when the depths of its vertices are bounded, where the
depth is the distance from the distinguished vertex. -/
theorem hasFinitePrincipalGraph_iff_dist (h : IsSubfactor O δ) :
    HasFinitePrincipalGraph h ↔ ∃ N, ∀ v : O.GraphVertex,
      (O.principalGraph h).1.simpleGraph.dist (O.principalGraph h).2 v ≤ N :=
  (hasFiniteDepth_iff_hasFinitePrincipalGraph h).symm.trans
    (FiniteDepth.hasFiniteDepth_iff_bounded_dist h)

/-- Finitely many vertices are enough: then there are also finitely many edges. -/
theorem hasFinitePrincipalGraph_iff_finite (h : IsSubfactor O δ) :
    HasFinitePrincipalGraph h ↔ Finite O.GraphVertex :=
  (hasFiniteDepth_iff_hasFinitePrincipalGraph h).symm.trans
    (FiniteDepth.hasFiniteDepth_iff_finite_vertices h)

/-- **Agreement with simple objects**: the principal graph is finite exactly when the category of
the planar algebra has finitely many simple objects up to isomorphism.  They are the minimal
projections of all the algebras `P (+, n)`, and `p` is isomorphic to `p e` for the Jones projection
`e` two levels higher. -/
theorem hasFinitePrincipalGraph_iff_simpleObjects (h : IsSubfactor O δ) :
    HasFinitePrincipalGraph h ↔ Finite (SimpleObjects.Class O) :=
  (hasFinitePrincipalGraph_iff_finite h).trans (SimpleObjects.graphVertexEquiv h).finite_iff

/-- **Agreement with λ-lattices**: a λ-lattice with the algebras `P (+, n)`, the same inclusions and
the same Jones projections has finite depth exactly when the principal graph is finite. -/
theorem hasFinitePrincipalGraph_iff_lattice {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄} {φ : ∀ k, P (false, k) →ₗ[ℂ] 𝔄}
    (hφ : SharedLemmasB.LatticePrincipalGraph.IsRealization O L φ) (h : IsSubfactor O δ) :
    HasFinitePrincipalGraph h ↔ L.HasFiniteDepth := by
  obtain ⟨e, -⟩ := hφ.exists_equiv_principalVertex h
  exact (hasFinitePrincipalGraph_iff_finite h).trans e.finite_iff

/-- For index below four, that is for a loop value below two, the principal graph is finite. -/
theorem hasFinitePrincipalGraph_of_lt_two (h : IsSubfactor O δ) (hδ : δ < 2) :
    HasFinitePrincipalGraph h :=
  (hasFiniteDepth_iff_hasFinitePrincipalGraph h).1 (LoopValue.hasFiniteDepth_of_lt_two h hδ)

/-- When the principal graph is finite, the loop value is an algebraic integer, and so is its
square, the index. -/
theorem isIntegral_of_hasFinitePrincipalGraph (h : IsSubfactor O δ)
    (hf : HasFinitePrincipalGraph h) : IsIntegral ℤ δ ∧ IsIntegral ℤ (δ ^ 2) := by
  have := hf.1
  exact ⟨LoopValue.isIntegral_of_finite h, (LoopValue.isIntegral_of_finite h).pow 2⟩

/-- When the principal graph is finite, the loop value, the square root of the index, is the norm of
its adjacency matrix. -/
theorem norm_of_hasFinitePrincipalGraph (h : IsSubfactor O δ) (hf : HasFinitePrincipalGraph h) :
    ∃ (_ : Fintype O.GraphVertex) (_ : DecidableEq O.GraphVertex),
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun v w => ((O.principalGraph h).1.adj v w : ℝ))‖ = δ := by
  classical
  have := hf.1
  exact ⟨Fintype.ofFinite _, inferInstance,
    @norm_adjacency _ _ _ _ _ h (graphVertexSystem h) (graphVertexSystem_rep h)
      (Fintype.ofFinite _) _⟩

end General

/-! ### Finite graphs -/

/-- The planar algebra of the trivial subfactor, with a one-dimensional space of every colour, has
two vertices, one of depth zero and one of depth one. -/
theorem exists_two_vertices : ∃ (O : Operations fun _ : Colour => ℂ) (h : IsSubfactor O 1),
    HasFinitePrincipalGraph h ∧ Nat.card O.GraphVertex = 2 := by
  have hone : ∀ {n : ℕ} (p : ℂ), scalarOperations.IsMinimalProjection (s := false) (n := n) p →
      p = 1 := fun p hp => by
    have h2 := hp.1.2
    rw [scalarOperations_mul] at h2
    exact (mul_eq_left₀ hp.2.1).1 h2
  have hbij : Function.Bijective fun b : Bool =>
      bif b then ShadedPlanar.Sanity.depthOne else ShadedPlanar.Sanity.root := by
    constructor
    · rintro (_ | _) (_ | _) e
      · rfl
      · exact absurd e ShadedPlanar.Sanity.root_ne_depthOne
      · exact absurd e.symm ShadedPlanar.Sanity.root_ne_depthOne
      · rfl
    · rintro ⟨n, a⟩
      match n, a with
      | 0, a =>
        induction a using Quot.ind with
        | _ p => exact ⟨false, congrArg (fun q => (⟨0, Quot.mk _ q⟩ : scalarOperations.GraphVertex))
            (Subtype.ext (hone p.1 p.2.1).symm)⟩
      | 1, a =>
        induction a using Quot.ind with
        | _ p => exact ⟨true, congrArg (fun q => (⟨1, Quot.mk _ q⟩ : scalarOperations.GraphVertex))
            (Subtype.ext (hone p.1 p.2.1).symm)⟩
      | m + 2, a => exact ((ShadedPlanar.Sanity.isEmpty_vertex m).false a).elim
  refine ⟨scalarOperations, scalarOperations_isSubfactor,
    (hasFinitePrincipalGraph_iff_finite _).2 (Finite.of_surjective _ hbij.2), ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The functions of even charge have a finite principal graph with a vertex of depth two and none
of depth three. -/
theorem parity_hasFinitePrincipalGraph :
    HasFinitePrincipalGraph (chargeOperations_isSubfactor parity parity_rev) ∧
      Nonempty (parityOperations.Vertex 2) ∧ IsEmpty (parityOperations.Vertex 3) := by
  obtain ⟨h, h2, h3, hd⟩ := ShadedPlanar.Sanity.parity_depth_two
  exact ⟨(hasFiniteDepth_iff_hasFinitePrincipalGraph _).1 hd,
    not_isEmpty_iff.1 fun he => h2 ((FiniteDepth.basicIdeal_eq_top_iff h 2).2 he),
    (FiniteDepth.basicIdeal_eq_top_iff h 3).1 h3⟩

/-! ### Infinite graphs -/

/-- The Temperley–Lieb planar algebras of index at least four have infinite principal graphs. -/
theorem temperleyLieb_not_hasFinitePrincipalGraph {δ : ℝ} (hδ : 2 ≤ δ) :
    ¬ HasFinitePrincipalGraph (isSubfactor_temperleyLieb hδ) := by
  rintro ⟨hfin, -⟩
  obtain ⟨e, -⟩ := (boxModel_temperleyLieb δ).isomorphic_dynkinAInfty
    (isSubfactor_temperleyLieb hδ) hδ
  exact Infinite.not_finite (e.finite_iff.1 hfin)

/-- The functions of winding number zero have an infinite principal graph. -/
theorem winding_not_hasFinitePrincipalGraph :
    ¬ HasFinitePrincipalGraph (chargeOperations_isSubfactor winding winding_rev) := fun h =>
  ShadedPlanar.Sanity.winding_infinite_depth.2
    ((hasFiniteDepth_iff_hasFinitePrincipalGraph _).2 h)

end FurtherNotions.FiniteDepthTests
