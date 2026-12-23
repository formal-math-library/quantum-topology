/-
The exponentiated Chern–Simons action under diffeomorphisms.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.LinePushforward

/-!
# Naturality of the exponentiated action

A bundle map over an orientation-preserving diffeomorphism of three-manifolds carries the
exponentiated action of the pulled back connection to that of the connection, by the map of
lines of its restriction to the boundaries.

## Main results

* `ChernSimons.UniversalData.IsExponentiatedAction.map`: naturality.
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
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX}
  {X : Type} [TopologicalSpace X] [CompactSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
  {X' : Type} [TopologicalSpace X'] [CompactSpace X'] [ChartedSpace HX X'] [IsManifold IX ∞ X']
  {o : Orientation IX X} {o' : Orientation IX X'}
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {IY : ModelWithCorners ℝ EY HY}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [ChartedSpace HY Y'] [IsManifold IY ∞ Y']
  {oY : Orientation IY Y} {oY' : Orientation IY Y'}
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  {EP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] {HP' : Type} [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {P' : PrincipalBundle.{0} G X'} [ChartedSpace HP' P'.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle.{0} G Y'} [ChartedSpace HQ' Q'.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A₁ : ∀ p : P'.E, TangentSpace IP' p →L[ℝ] GroupLieAlgebra I G}
  {B : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {B₁ : ∀ q : Q'.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {j : Y → X} {j' : Y' → X'} {ψ : Q.E → P.E} {ψ' : Q'.E → P'.E}

/-- A bundle map over an orientation-preserving diffeomorphism carries the action of the pulled
back connection to that of the connection. -/
theorem IsExponentiatedAction.map {hj : ContMDiff IY IX ∞ j} {hj' : ContMDiff IY IX ∞ j'}
    {hb' : oY'.IsBoundary j' o'} {hψ' : ψ' ∈ PrincipalBundle.connectionMaps A₁ B₁}
    {hψj' : ∀ q, P'.proj (ψ' q) = j' (Q'.proj q)}
    {hb : oY.IsBoundary j o} {hψ : ψ ∈ PrincipalBundle.connectionMaps A B}
    {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {s : D.line oY' B₁} (hs : D.IsExponentiatedAction o' hj' ψ' A₁ hb' hψ' hψj' s)
    {Φ : X' ≃ₘ⟮IX, IX⟯ X} (hΦ : o'.Preserves o Φ) {Λ : P'.E → P.E}
    (hΛ : Λ ∈ PrincipalBundle.connectionMaps A A₁) (hΛΦ : ∀ p, P.proj (Λ p) = Φ (P'.proj p))
    {φ : Y' ≃ₘ⟮IY, IY⟯ Y} (hφ : oY'.Preserves oY φ) {χ : Q'.E → Q.E}
    (hχ : χ ∈ PrincipalBundle.connectionMaps B B₁) (hjφ : ∀ y, j (φ y) = Φ (j' y))
    (hψχ : ∀ q, ψ (χ q) = Λ (ψ' q))
    {Ψ : D.line oY' B₁ →ₗ[ℂ] D.line oY B} (hΨ : D.IsPushforward χ φ Ψ) :
    D.IsExponentiatedAction o hj ψ A hb hψ hψj (Ψ s) := by
  intro F F' x y f hf hFF' hx hfF
  obtain ⟨x', hx', hxx'⟩ := x.exists_eq_push Φ hΦ
  obtain ⟨y', hy', hyy'⟩ := y.exists_eq_push φ hφ
  rw [hΨ.apply_eq hχ s F' hyy']
  have hbx : chainBoundary 2 x'.chain = pushChain hj' 2 y'.chain := by
    rw [hx', chainBoundary_pushChain Φ.symm.contMDiff, hx, hyy', pushChain_pushChain,
      pushChain_pushChain]
    exact pushChain_congr _ _ (fun z => by simp [hjφ]) 2 _
  have hF : (⟨F.1 ∘ Λ, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ⟩ :
      PrincipalBundle.connectionMaps D.connection A₁).1 ∘ ψ' = F'.1 ∘ χ := by
    funext q
    simp [hFF', hψχ]
  rw [hs ⟨F.1 ∘ Λ, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ⟩ _ x' y' (f ∘ Φ)
    (hf.comp Φ.contMDiff) hF.symm hbx fun p => by
      simp only [Function.comp_apply, ← hΛΦ, hfF]]
  rw [hxx', pushChain_pushChain]

end ChernSimons.UniversalData
