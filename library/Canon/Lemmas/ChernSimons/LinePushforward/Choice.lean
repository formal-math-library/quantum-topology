/-
The map of Chern–Simons lines of a bundle map, from one choice of trivialisations.
-/
import Canon.Lemmas.ChernSimons.LinePushforward

/-!
# Maps of Chern–Simons lines from one choice

A classifying map and a fundamental cycle trivialise the Chern–Simons line of a connection on a
closed surface. The map of lines of a bundle map is the one that is the identity in the
trivialisations of one classifying map and one cycle and of their transports, whatever the choice.

## Main results

* `ChernSimons.UniversalData.isPushforward_iff_forall_apply_eq`
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E] {hQ : Q.IsSmooth (𝓡 2) I IQ}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} (hA : Q.IsConnection I IQ hQ A)
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y']
  [IsManifold (𝓡 2) ∞ Y']
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {A' : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {o : Orientation (𝓡 2) Y} {o' : Orientation (𝓡 2) Y'}

include hA in
/-- Two elements of the line of a closed surface are equal if they agree at one classifying map and
one fundamental cycle. -/
theorem line_ext {s t : D.line o A} {F : PrincipalBundle.connectionMaps D.connection A}
    {y : SmoothFundamentalCycle o 2} (h : s.1 F y = t.1 F y) : s = t := by
  obtain ⟨u, -, hu1, hu⟩ := D.exists_line_generator hA o
  obtain ⟨a, ha⟩ := hu _ s.2
  obtain ⟨b, hb⟩ := hu _ t.2
  have hu0 : u F y ≠ 0 := fun h0 => by simpa [h0] using hu1 F y
  have hab : a = b := by
    rw [ha, hb] at h
    exact mul_right_cancel₀ hu0 h
  exact Subtype.ext (ha.trans (hab ▸ hb.symm))

include hA in
/-- **The map of lines of a bundle map from one choice.** Let `ψ : Q' → Q` be a bundle map over an
orientation-preserving diffeomorphism `φ` that pulls `A` back to `A'`. For every classifying map
`F` of `A` and every fundamental cycle `y'`, the map of lines is the linear map that is the identity
in the trivialisations by `(F ∘ ψ, y')` and `(F, φ_* y')`. -/
theorem isPushforward_iff_forall_apply_eq {ψ : Q'.E → Q.E} {φ : Y' ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y}
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A A') (hproj : ∀ q, Q.proj (ψ q) = φ (Q'.proj q))
    (hφ : o'.Preserves o φ) (F : PrincipalBundle.connectionMaps D.connection A)
    (F' : PrincipalBundle.connectionMaps D.connection A') (hF : F'.1 = F.1 ∘ ψ)
    (y : SmoothFundamentalCycle o 2) (y' : SmoothFundamentalCycle o' 2)
    (hy : y.chain = pushChain φ.contMDiff 2 y'.chain) (Ψ : D.line o' A' →ₗ[ℂ] D.line o A) :
    D.IsPushforward ψ φ Ψ ↔ ∀ s, (Ψ s).1 F y = s.1 F' y' := by
  refine ⟨fun h s => h.2.2.2 s F F' y y' hF hy, fun h => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_isPushforward (D := D) hψ hφ hproj
  have : Ψ = Φ := LinearMap.ext fun s =>
    D.line_ext hA (F := F) (y := y) ((h s).trans (hΦ.2.2.2 s F F' y y' hF hy).symm)
  exact this ▸ hΦ

end ChernSimons.UniversalData
