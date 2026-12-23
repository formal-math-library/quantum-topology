/-
The Chern–Simons invariant of a connection over a closed oriented manifold.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.UniversalClass
import Canon.Manifold.FundamentalCycle
import Canon.Manifold.Integral

/-!
# The Chern–Simons invariant

Let `Θ` be a connection on a smooth principal `G`-bundle `P → M` over a closed oriented manifold
of odd dimension `2k + 1`, and let `⟨ ⟩` be a symmetric invariant form of degree `k + 1` on the Lie
algebra.  If the bundle has a section, the Chern–Simons form `α(Θ)` on `P`, pulled back by the
section and integrated over `M`, gives the Chern–Simons invariant of `Θ`, an element of `ℝ/ℤ`.  For
other bundles one compares `Θ` with the pullback of a connection on a universal bundle, whose
Chern–Weil form is refined by an integral class.

## Main definitions

* `PrincipalBundle.IsChernSimonsInvariant`: an element of `ℝ/ℤ` is the Chern–Simons invariant of a
  connection.
-/

open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {k : ℕ} {pol : LieGroup.invariantForms I G (k + 1)}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡 (2 * k + 1)) I IP}

/-- The element `S` of `ℝ/ℤ` is the **Chern–Simons invariant** `S(Θ)` of the connection `Θ` on the
smooth principal bundle `π : P → M` over the closed oriented manifold `M` of dimension `2k + 1`.

If the bundle has a section `s`, this is `S(Θ) = ∫_M s^*α(Θ)`, with `α(Θ)` the Chern–Simons form.
In general let `γ` be a smooth map from the bundle to the universal bundle `EG → BG`, over a map
`f : M → BG`, let `α(γ^*Θ_univ, Θ)` be the Chern–Simons form on `M` of the pullback of the
connection of `EG` and of `Θ`, and let `W` be a smooth chain of dimension `2k + 2` in `BG` with
`∂W = N · f_*[M]` and `N > 0`.  Then
`S(Θ) = (1/N) ∫_W ω(Θ_univ) + ∫_M α(γ^*Θ_univ, Θ) - (1/N) λ(W)`.

See more: freed-remarks-chern-simons p.30
See more: freed-remarks-chern-simons p.30

Convention: a relation, as `N` and `W` need not exist for every group; the invariant is unique (proved); `[M]` is read on a smooth fundamental cycle and `λ(W)` on a cocycle of the class `λ`; the term with `λ` is subtracted, as on the entries page; printed with a plus sign, the formula depends on `W`. -/
def IsChernSimonsInvariant (U : ChernSimons.UniversalClass pol)
    (o : Manifold.Orientation (𝓡 (2 * k + 1)) M) (Θ : P.connections I IP hP)
    (S : AddCircle (1 : ℝ)) : Prop :=
  (∃ s : M → P.E, ContMDiff (𝓡 (2 * k + 1)) IP ∞ s ∧ (∀ x, P.proj (s x) = x) ∧
    S = (Manifold.integral (𝓡 (2 * k + 1)) o
      (Manifold.pullback (𝓡 (2 * k + 1)) IP s (P.chernSimonsForm I IP pol Θ)) : ℝ)) ∨
  ∃ γ ∈ P.smoothMaps IP U.IP U.bundle, ∃ (f : M → U.B) (hf : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f)
    (α : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ)
    (z : Manifold.SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ) (N : ℕ)
    (W : Manifold.SmoothSimplex U.IB U.B (2 * k + 1 + 1) →₀ ℤ)
    (c : Manifold.smoothCocycles U.IB U.B (2 * k + 1)),
    (∀ p, f (P.proj p) = U.bundle.proj (γ p)) ∧
    Manifold.pullback IP (𝓡 (2 * k + 1)) P.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨fun p ↦ U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p, AffineSubspace.mem_top _ _ _⟩
      ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩ ∧
    Manifold.IsFundamentalCycle o (Manifold.toSingularChain (2 * k + 1) z) ∧ 0 < N ∧
    Manifold.chainBoundary (2 * k + 1) W = N • Manifold.pushChain hf (2 * k + 1) z ∧
    Manifold.smoothCohomology.mk c = U.cls ∧
    S = (Manifold.chainIntegral U.IB U.form W / N + Manifold.integral (𝓡 (2 * k + 1)) o α -
      (c.1 W : ℝ) / N : ℝ)

end PrincipalBundle
