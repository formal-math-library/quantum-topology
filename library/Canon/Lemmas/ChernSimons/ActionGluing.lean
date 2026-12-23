/-
The exponentiated Chern–Simons action and cutting.
-/
import Canon.Lemmas.ChernSimons.ClassicalAction
import Canon.Lemmas.ChernSimons.CutCycles

/-!
# The action of a cut three-manifold

The values of the action of a connection are the values of the action of the pulled back
connection on the cut three-manifold, at classifying maps that come from the three-manifold and
cycles of the new boundary whose image is the cycle of the old one.

## Main results

* `ChernSimons.UniversalData.IsExponentiatedAction.eq_cut`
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
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X] {o : Orientation (𝓡∂ 3) X}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [IsManifold (𝓡 2) ∞ Y] {oY : Orientation (𝓡 2) Y} {j : Y → X}
  {Xc : Type} [TopologicalSpace Xc] [T2Space Xc] [CompactSpace Xc]
  [ChartedSpace (EuclideanHalfSpace 3) Xc] [IsManifold (𝓡∂ 3) ∞ Xc] {oc : Orientation (𝓡∂ 3) Xc}
  {Yc : Type} [TopologicalSpace Yc] [T2Space Yc] [CompactSpace Yc]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Yc] [IsManifold (𝓡 2) ∞ Yc]
  {oYc : Orientation (𝓡 2) Yc} {jc : Yc → Xc}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E]
  {EP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] {HP' : Type} [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {Pc : PrincipalBundle.{0} G Xc} [ChartedSpace HP' Pc.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  {EQ' : Type} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Qc : PrincipalBundle.{0} G Yc} [ChartedSpace HQ' Qc.E]
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {Ac : ∀ p : Pc.E, TangentSpace IP' p →L[ℝ] GroupLieAlgebra I G}
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {Ac' : ∀ q : Qc.E, TangentSpace IQ' q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E} {ψc : Qc.E → Pc.E}

/-- The action takes at a classifying map of the three-manifold the value that the action of the
cut three-manifold takes at the induced map, at cycles with the same image. -/
theorem IsExponentiatedAction.eq_cut (hP : P.IsSmooth (𝓡∂ 3) I IP)
    {hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j} (hbd : oY.IsBoundary j o)
    {hjc : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ jc} (hbdc : oYc.IsBoundary jc oc)
    {pr : Xc → X} (hπ : ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ pr) {i : S → X}
    (hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i)
    (hcut : ∀ p, (𝓡∂ 3).IsInteriorPoint p → p ∉ Set.range i → ∃ x, pr x = p ∧
      (𝓡∂ 3).IsInteriorPoint x ∧ oc.PreservesAt o pr x ∧ ∀ x', pr x' = p → x' = x)
    {hψ : ψ ∈ PrincipalBundle.connectionMaps A A'} {hψj : ∀ q, P.proj (ψ q) = j (Q.proj q)}
    {hψc : ψc ∈ PrincipalBundle.connectionMaps Ac Ac'}
    {hψjc : ∀ q, Pc.proj (ψc q) = jc (Qc.proj q)}
    {s : D.line oY A'} (hs : D.IsExponentiatedAction o hj ψ A hbd hψ hψj s)
    {sc : D.line oYc Ac'} (hsc : D.IsExponentiatedAction oc hjc ψc Ac hbdc hψc hψjc sc)
    {Λ : Pc.E → P.E} (hΛ : Λ ∈ PrincipalBundle.connectionMaps A Ac)
    (hΛpr : ∀ p, P.proj (Λ p) = pr (Pc.proj p))
    (F : PrincipalBundle.connectionMaps D.connection A)
    {F' : PrincipalBundle.connectionMaps D.connection A'}
    {Fc : PrincipalBundle.connectionMaps D.connection Ac'}
    (hF' : F'.1 = F.1 ∘ ψ) (hFc : Fc.1 = F.1 ∘ Λ ∘ ψc)
    (y : SmoothFundamentalCycle oY 2) (yc : SmoothFundamentalCycle oYc 2)
    (hy : pushChain (hπ.comp hjc) 2 yc.chain = pushChain hj 2 y.chain) :
    s.1 F' y = sc.1 Fc yc := by
  obtain ⟨xc, hxc⟩ := yc.exists_chainBoundary_eq_push hjc hbdc
  obtain ⟨x, hx, hxb⟩ := xc.exists_push_cut hπ hi hcut hj hbd (y := y.chain)
    (by rw [hxc, pushChain_pushChain, hy])
  obtain ⟨f, hf, hfF⟩ := D.exists_baseMap_threeManifold hP F
  rw [hs F F' x y f hf hF' hxb hfF,
    hsc ⟨F.1 ∘ Λ, PrincipalBundle.comp_mem_connectionMaps F.2 hΛ⟩ Fc xc yc (f ∘ pr) (hf.comp hπ)
      hFc hxc (fun p => by rw [Function.comp_apply, ← hΛpr, hfF]; rfl),
    hx, pushChain_pushChain]

end ChernSimons.UniversalData
