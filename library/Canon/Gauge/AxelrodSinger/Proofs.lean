/-
Metric independence of the perturbative Chern–Simons invariants around an acyclic flat connection.
-/
import Canon.Gauge.AxelrodSinger.Statements
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.StatementNotions.AxelrodSinger.Amplitude
import Canon.Lemmas.StatementNotions.AxelrodSinger.GraphExtension
import Canon.Lemmas.StatementNotions.AxelrodSinger.TotalInvariance

/-!
# Metric independence of perturbative Chern–Simons graph integrals: proof

The propagator kernel is a kernel on the blown up pairs of points whose boundary value is the
invariant inner product times the angular form of an orthonormal framing, plus a form from the
manifold, its smooth part.  Two of them are joined by a closed family, and along it the sum of the
graph integrals over all connected graphs, with the smooth part on the edges from a vertex to
itself, changes by a multiple of the change of the gravitational Chern–Simons integral.

## Main results

* `Gauge.exists_loopContribution_anomaly_proved`.
-/

open scoped Manifold ContDiff
open Gauge.AxelrodSinger StatementNotions.AxelrodSinger

noncomputable section

namespace Gauge

/-- **The corrected contribution is an invariant of framed manifolds with a flat connection.**  For
a Lie algebra with a form and an order `l` there is one number `c` such that around acyclic flat
connections the contribution of order `l` plus `c` times the gravitational Chern–Simons integral is,
for every metric, the value of one function of the framed manifold with its flat connection,
unchanged by the diffeomorphisms that carry all of this along. -/
theorem exists_invariant_of_framedFlatBundle {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [Module.Finite ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (l : ℕ) :
    ∃ c : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) →
      (B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀) →
      ∃ F : FramedFlatBundle 𝓘(ℝ, E) G → ℝ, ∀ X : FramedFlatBundle 𝓘(ℝ, E) G,
        IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ →
        (∀ Y : FramedFlatBundle 𝓘(ℝ, E) G, Y.IsCarriedTo X → F Y = F X) ∧
        (1 ≤ l → ∀ (g) (r s : ℝ),
          IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
            ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B₀ l r →
          Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
            r + c * s = F X) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨0, fun E _ _ _ G _ _ _ _ _ _ _ _ _ _ =>
      ⟨fun _ => 0, fun _ _ => ⟨fun _ _ => rfl, fun h => absurd h (by omega)⟩⟩⟩
  obtain ⟨c, hc⟩ := exists_loopContribution_invariance B l
  refine ⟨c, fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hB => ?_⟩
  have hinv := hc E G e B₀ hB₀ hB
  have hrefl : ∀ X : FramedFlatBundle 𝓘(ℝ, E) G, X.IsCarriedTo X := fun X =>
    ⟨.refl _ _ _, .refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
      fun x v => (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) (X.framing x v)).symm,
      fun _ => rfl, fun _ _ => rfl, fun p v =>
        congrArg (X.form p) (DFunLike.congr_fun (mfderiv_id (I := 𝓡 X.dim) (x := p)) v)⟩
  have hex : ∀ X : FramedFlatBundle 𝓘(ℝ, E) G, ∃ v : ℝ,
      IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ → ∃ g r s,
        IsLoopContribution (I := 𝓘(ℝ, E)) (hP := X.isSmooth)
          ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B₀ l r ∧
        Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s ∧
          r + c * s = v := by
    intro X
    by_cases hac : IsAcyclic (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩
    · obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric (M := X.manifold.carrier)
        (E := EuclideanSpace ℝ (Fin 3))
      obtain ⟨r, hr, -⟩ := existsUnique_isLoopContribution X hB hac g hl
      obtain ⟨s, hs, -⟩ := existsUnique_isGravitationalChernSimons X.manifold.orientation
        X.isLocalFrameOn_framing g
      exact ⟨_, fun _ => ⟨g, r, s, hr, hs, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hac⟩
  choose F hF using hex
  refine ⟨F, fun X hac => ⟨fun Y hY => ?_, fun _ g r s hr hs => ?_⟩⟩
  · obtain ⟨φ, Φ, -, -, hproj, hsmul, hform⟩ := id hY
    obtain ⟨g, r, s, hr, hs, h⟩ := hF Y (IsConnectionIso.isAcyclic ⟨hproj, hsmul, hform⟩ hac)
    obtain ⟨g', r', s', hr', hs', h'⟩ := hF X hac
    rw [← h, ← h', hinv Y X hY g g' r r' s s' hr hr' hs hs']
  · obtain ⟨g', r', s', hr', hs', h'⟩ := hF X hac
    rw [← h', hinv X X (hrefl X) g g' r r' s s' hr hr' hs hs']

/-- **Axelrod–Singer invariance of perturbative Chern–Simons theory.** The statement
`Gauge.exists_loopContribution_anomaly`.

Route: that of Axelrod and Singer.  Their results are here: Hodge theory of the connection,
`Gauge.AxelrodSinger.existsUnique_isTwistedLaplacian`; the propagator with its boundary value,
`Gauge.AxelrodSinger.exists_isPropagatorKernel_isPolarKernel`, from the parametrix
`Gauge.AxelrodSinger.Parametrix.exists_isHodgeParametrix`, and
`Gauge.AxelrodSinger.eq_of_isPropagatorKernel`; its smooth part on the diagonal,
`StatementNotions.AxelrodSinger.exists_hasDiagonalValue`; the extension of the graph forms to the
compactified configurations, `StatementNotions.AxelrodSinger.extendsToCompactification_graphForm`;
the finiteness of the integrals, `StatementNotions.AxelrodSinger.existsUnique_isLoopContribution`;
a closed family of forms that joins the propagators of two metrics,
`StatementNotions.AxelrodSinger.exists_isLoopFamily_joining`; Stokes' formula,
`StatementNotions.AxelrodSinger.exists_total_variation`; the vanishing of all faces but the total
collapse, `StatementNotions.AxelrodSinger.HasLoopShape.sum_colourGraphFace`; the total collapse, a
multiple of the square of the curvature, `Gauge.AxelrodSinger.graphFace_faceAngularForms`; the
variation of the gravitational Chern–Simons integral,
`Gauge.AxelrodSinger.intervalIntegral_curvatureSquareForm`,
which is well defined by `Gauge.AxelrodSinger.existsUnique_isGravitationalChernSimons`.
`StatementNotions.AxelrodSinger.exists_loopContribution_invariance` adds the diffeomorphisms, and
`Gauge.exists_invariant_of_framedFlatBundle` makes the invariant.
Departures: the family that joins two metrics has the boundary values of a path of framings, it
does not consist of the propagators of a path of metrics; Stokes' formula is taken for cut-off
forms on configurations of distinct points; the kernel comes from a parametrix of `d + d*` in
charts and its boundary value from the two leading terms, not from Hadamard's parametrix of the
Laplacian and a rescaling; the faces where only some of the points collide vanish by a count of
dimensions, by the reflection of a vertex and, for pairs, by the Jacobi identity, not because
semisimple Lie algebras have no invariant forms of degrees two and four; the connected graphs are
treated by themselves, not through the exponential of their sum. -/
theorem exists_loopContribution_anomaly_proved {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    [Module.Finite ℝ 𝔤] (B : LinearMap.BilinForm ℝ 𝔤) (hsymm : B.IsSymm)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    ∃ c : ℕ → ℝ, ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ 𝔤)
      (B₀ : LinearMap.BilinForm ℝ E),
      (∀ x y : E, B₀ x y = B (e x) (e y)) → IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀ →
      ∃ F : ℕ → FramedFlatBundle 𝓘(ℝ, E) G → ℝ, ∀ (X : FramedFlatBundle 𝓘(ℝ, E) G)
        (Θ : X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth), Θ.1 = X.form → IsAcyclic Θ →
        (∀ l Y, Y.IsCarriedTo X → F l Y = F l X) ∧
        ∀ g,
          (∀ (k : ℕ) (ψ : X.bundle.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E),
            IsAdjointForm Θ ψ → ∃! φ, IsAdjointForm Θ φ ∧
              IsTwistedLaplacian Θ g X.manifold.orientation φ ψ) ∧
          (∃! s, Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s) ∧
          ∃ L, IsPropagatorKernel Θ g X.manifold.orientation B₀ L ∧ HasDiagonalValue Θ L ∧
            (∀ L', IsPropagatorKernel Θ g X.manifold.orientation B₀ L' →
              ∀ p q, X.bundle.proj p ≠ X.bundle.proj q → L' p q = L p q) ∧
            (∀ (m : ℕ) (D : Jacobi.Diagram (Fin m) Empty)
              (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
              (∀ i j, B₀ (b i) (b j) = if i = j then 1 else 0) →
              ∀ q : X.manifold.carrier → X.bundle.E, (∀ x, X.bundle.proj (q x) = x) →
                Manifold.ExtendsToCompactification (graphForm 𝓘(ℝ, E) D B₀ b L q)) ∧
            ∀ l, 1 ≤ l →
              (∃! r, IsLoopContribution Θ g X.manifold.orientation B₀ l r) ∧
              ∀ r s, IsLoopContribution Θ g X.manifold.orientation B₀ l r →
                Manifold.IsGravitationalChernSimons X.manifold.orientation g X.framing s →
                  r + c l * s = F l X := by
  choose c hc using fun l => exists_invariant_of_framedFlatBundle B l
  refine ⟨c, fun E _ _ _ G _ _ _ _ _ _ e B₀ hB₀ hinv => ?_⟩
  have hB : B₀.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B₀ x x) ∧
      IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B₀ := by
    refine ⟨⟨fun x y => ?_⟩, fun x hx => ?_, hinv⟩
    · rw [hB₀, hB₀]
      exact hsymm.eq _ _
    · rw [hB₀]
      exact hpos _ ((map_ne_zero_iff _ e.injective).2 hx)
  choose F hF using fun l => hc l E G e B₀ hB₀ hB
  refine ⟨F, fun X Θ hΘ hac => ?_⟩
  obtain rfl : Θ = ⟨X.form, X.mem_connections, X.isFlat⟩ := Subtype.ext hΘ
  refine ⟨fun l Y hY => (hF l X hac).1 Y hY, fun g => ?_⟩
  obtain ⟨τ, -, hτ, -⟩ :=
    exists_isFamilyData_of_framing X.manifold.orientation X.isLocalFrameOn_framing g g
  obtain ⟨L₀, ρ, hL₀, hLp⟩ := exists_isPropagatorKernel_isPolarKernel hB hac hτ
  obtain ⟨L, hL, hd, heq⟩ := exists_hasDiagonalValue hLp hB.1.eq hL₀
  exact ⟨fun k ψ hψ => existsUnique_isTwistedLaplacian hB hac hψ,
    existsUnique_isGravitationalChernSimons X.manifold.orientation X.isLocalFrameOn_framing g,
    L, hL, hd, fun L' hL' p q h => eq_of_isPropagatorKernel
      (fun _ _ hψ => (existsUnique_isTwistedLaplacian hB hac hψ).exists) hL hL' h,
    fun _ D _ hb _ hq => extendsToCompactification_graphForm hB hLp hL.2.1 heq hd D hb hq,
    fun l hl => ⟨existsUnique_isLoopContribution X hB hac g hl,
      fun r s hr hs => (hF l X hac).2 hl g r s hr hs⟩⟩

end Gauge

end
