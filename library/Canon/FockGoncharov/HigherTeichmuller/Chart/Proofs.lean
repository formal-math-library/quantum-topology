/-
The positive atlas on framed local systems and the monodromy of positive ones: the proofs.
-/
import Canon.FockGoncharov.HigherTeichmuller.Chart.Statements
import Canon.Lemmas.FockGoncharov.Atlas.BirationalChart
import Canon.Lemmas.FockGoncharov.ChartCount
import Canon.Lemmas.FockGoncharov.Equivariance
import Canon.Lemmas.FockGoncharov.PositiveMonodromy
import Canon.Lemmas.FockGoncharov.Transition.Positive
import Canon.Lemmas.Surface.TypeCompact

/-!
# The positive atlas and the monodromy of positive framed local systems: proofs

The proof of `FockGoncharov.positiveAtlas_framedLocalSystem` from the reconstruction, density,
transition and equivariance lemmas, and the proof of
`FockGoncharov.positive_monodromy_faithful_discrete` from
`FockGoncharov.exists_discreteFaithful_monodromy`.
-/

open scoped MatrixGroups
open MvPolynomial

namespace FockGoncharov

universe u

/-- **The Fock–Goncharov positive atlas on framed `PGL_m`-local systems** (Fock–Goncharov,
Theorem 6.1).

Route: Theorem 6.1 is proved along the lines of the source. The inverse of the chart takes normal
forms of triples of flags from the vertex functions (`FockGoncharov.exists_vertexCoordinate_eq`) and
glues neighbours by the unique element with the given edge functions
(`FockGoncharov.crossingElement_spec`, `FockGoncharov.eq_crossingElement`); departure: the local
system and framing are then built by a gauge on the triangles themselves
(`FockGoncharov.gluedSystem`, `FockGoncharov.exists_hasCoordinates`) instead of through polygons in
the universal cover, and the source's rational inverse is complemented by a proof that generic
systems are dense in the classical topology (`FockGoncharov.exists_isLimit_hasCoordinates`: zeros of
the gluing equations with a non-opposite pair fill only images of smaller dimension). Transition
maps use the source's finite polygons of the universal cover: every corner of the second
triangulation is a vertex of a polygon of the first, in cyclic order, and positivity spreads over a
polygon by flips; departure: the flips are done with the octahedron relation on minors over any
field with a positive part (`FockGoncharov.exists_hasCoordinates_of_mem`), and applied to rational
functions this makes the transition maps subtraction-free, that is positive rational maps
(`FockGoncharov.isPositiveTransition_hasCoordinates`), defined off the hypersurface where a minor
of the second chart vanishes (`FockGoncharov.exists_genericity_polynomial`).
Rationality over `ℚ` is read off the same normal forms and gluing elements, whose entries are
regular on the tori over all fields (`FockGoncharov.exists_regular_system`), and minors commute
with homomorphisms of fields (`FockGoncharov.hasCoordinates_map`); these are collected in
`FockGoncharov.isBirationalChartOverRat_hasCoordinates`.
An edge is read from its two sides, so a triangle glued to itself along an edge needs no case of its
own; departure: there the source passes to a double cover (Section 10.7).
Equivariance is transport of structure (`FockGoncharov.hasCoordinates_pushforward_iff`). -/
theorem positiveAtlas_framedLocalSystem_proved {M : Type u} [TopologicalSpace M] {g m : ℕ}
    (hM : Surface.IsOfType M g 0 0) (P : Finset M) (_hP : P.Nonempty)
    (_hχ : 2 < 2 * g + P.card) (hm : 2 ≤ m) {F E F' E' : Type}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
    (T' : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F' E') (σ' : E' → F' × Fin 3)
    (hσ' : ∀ e, T'.side (σ' e).1 (σ' e).2 = e) :
    (Nat.card (ChartIndex Unit Empty m) = (m - 1) * (m - 2) / 2 ∧
      Nat.card (ChartIndex Empty Unit m) = m - 1 ∧
      Nat.card (ChartIndex F E m) = (m ^ 2 - 1) * (2 * g + P.card - 2)) ∧
    IsBirationalChartOverRat (m := m) (P := P) (fun _ _ => HasCoordinates T σ) ∧
    (∀ (K : Type) [Field K] [CharZero K] (x : ChartIndex F E m → K), (∀ i, x i ≠ 0) →
      ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x) ∧
    IsPositiveTransition (fun K _ x x' =>
      ∃ L : FramedLocalSystem K m P, HasCoordinates T σ L x ∧ HasCoordinates T' σ' L x') ∧
    (∀ (L : FramedLocalSystem ℝ m P) x, HasCoordinates T σ L x → (∀ i, 0 < x i) →
      ∃ x', HasCoordinates T' σ' L x' ∧ ∀ i, 0 < x' i) ∧
    ∀ (h : M ≃ₜ M) (hh : ∀ p, h p ∈ P ↔ p ∈ P) (K : Type) [Field K] [CharZero K]
      (L : FramedLocalSystem K m P) (x : ChartIndex F E m → K),
      HasCoordinates (mappedTriangulation h hh T) σ (L.pushforward h hh) x ↔
        HasCoordinates T σ L x := by
  have hmate := exists_isMate hM T
  choose mate' hmate' using exists_isMate hM T'
  choose mate hmate₀ using hmate
  have hmate : ∀ q, ∃ q', T.IsMate q q' := fun q => ⟨_, hmate₀ q⟩
  have hm0 : 0 < m := by omega
  have : CompactSpace M := hM.compactSpace
  have : T2Space M := hM.t2Space
  refine ⟨card_chartIndex m hM P T, isBirationalChartOverRat_hasCoordinates hm0 hσ hmate,
    fun K _ _ x hx => exists_hasCoordinates hm0 hσ hmate hx, ?_,
    fun L x hL hx => ?_, fun h hh K _ _ L x => hasCoordinates_pushforward_iff h hh T σ L x⟩
  · exact isPositiveTransition_hasCoordinates hσ hσ' hmate₀ hmate' hm0
  · exact exists_hasCoordinates_of_mem hσ hσ' hmate₀ hmate' hm0 (Q := Set.Ioi (0 : ℝ))
      (by constructor <;> simp +contextual [add_pos]) hL hx

/-- **Positive framed `PGL_m`-local systems have faithful, discrete monodromy** (Fock–Goncharov,
Theorems 1.9 and 1.10).

Route: Theorem 1.9 is proved as in the source from Theorem 1.8, whose proof (Section 6.6 with
Proposition 6.1) is redone for `PGL_m` over the real numbers: a loop becomes a reduced route through
the triangles (`Surface.IdealTriangulation.exists_reducedRoute`), each turn in a triangle has a real
triangular matrix with signs alternating by row (`FockGoncharov.IsPositiveFrames.exists_lowerTurn`,
`FockGoncharov.IsPositiveFrames.exists_upperTurn`), each edge a real antidiagonal one
(`FockGoncharov.exists_crossing`), and a turn followed by a crossing, which is Proposition 6.1, is
triangular with positive entries in its triangle (`FockGoncharov.IsCrossing.isPositiveStep_mul`).
Departures: the positive coordinates on the unipotent group are replaced by the positivity of vertex
and edge ratios of minors of frames of the flags, related by the three-term Plücker relations;
faithfulness and discreteness come together from one closed set
(`FockGoncharov.mul_mem_productCone`, `FockGoncharov.isClosed_coneImage`,
`FockGoncharov.one_notMem_coneImage`, `FockGoncharov.discreteTopology_of_subset_closed`) that holds
the monodromy of every non-trivial loop and misses the identity, so Theorem 1.6, through which
Section 7.1 proves Theorem 1.10, and the Gantmacher–Krein theorem, used only for hyperbolicity, are
not needed; the loop is cut at edges' midpoints instead of being shrunk to a graph, and boundary
loops need no separate case. -/
theorem positive_monodromy_faithful_discrete_proved {M : Type u} [TopologicalSpace M] {g m : ℕ}
    (hM : Surface.IsOfType M g 0 0) (P : Finset M) (_hP : P.Nonempty)
    (_hχ : 2 < 2 * g + P.card) (hm : 2 ≤ m) {F E : Type}
    (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3)
    (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e) (L : FramedLocalSystem ℂ m P)
    (x : ChartIndex F E m → ℝ) (hx : ∀ i, 0 < x i)
    (hL : HasCoordinates T σ L fun i => (x i : ℂ)) (x₀ : ↥((P : Set M)ᶜ)) :
    ∃ (ρ : FundamentalGroup ↥((P : Set M)ᶜ) x₀ →* RealPGL m) (c : PGL(m, ℂ)),
      (∀ γ, L.monodromy x₀ γ = c * Matrix.ProjGenLinGroup.map Complex.ofRealHom (ρ γ) * c⁻¹) ∧
      IsDiscreteFaithful ρ := by
  obtain ⟨_, _, _, _, _, _, ⟨e⟩⟩ := hM
  have : T2Space M := e.isEmbedding.t2Space
  exact exists_discreteFaithful_monodromy hm σ hσ x hx hL x₀

end FockGoncharov
