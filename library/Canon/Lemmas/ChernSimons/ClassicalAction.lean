/-
The exponentiated Chern–Simons action of a three-manifold with boundary.
-/
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.ChernSimons.RelativeCycles
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Values of the cochain on three-manifolds

For universal data and a connection on a three-manifold with boundary, the phases of the images
of relative fundamental chains transform as a section of the line of the boundary, so the
exponentiated action exists and is determined by any one of these phases.

## Main results

* `ChernSimons.UniversalData.action_eq_of_eq`: one value determines the others.
* `ChernSimons.UniversalData.exists_baseMap_threeManifold`: classifying maps have maps of bases.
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
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] {hP : P.IsSmooth (𝓡∂ 3) I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)

include hA

/-- Classifying maps over a three-manifold exist. -/
theorem connectionMaps_nonempty_threeManifold :
    (PrincipalBundle.connectionMaps D.connection A).Nonempty := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  exact D.exists_connectionMap (𝓡∂ 3) (show Module.finrank ℝ _ ≤ 4 by simp) IP P hP A hA

omit hA [T2Space X] [CompactSpace X] in
/-- A classifying map over a three-manifold has a smooth map of bases. -/
theorem exists_baseMap_threeManifold (hP : P.IsSmooth (𝓡∂ 3) I IP) (F : PrincipalBundle.connectionMaps D.connection A) :
    ∃ f : X → D.B, ContMDiff (𝓡∂ 3) D.IB ∞ f ∧ ∀ p, f (P.proj p) = D.bundle.proj (F.1 p) :=
  hP.exists_baseMap D.isSmooth F.2.1 F.2.2.1

variable {o : Orientation (𝓡∂ 3) X} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {oY : Orientation (𝓡 2) Y} {j : Y → X}
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G Y} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {A' : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
  {ψ : Q.E → P.E}

omit [IsManifold IQ ∞ Q.E] in
/-- A section of the line of the boundary with the value of the cochain at one relative
fundamental chain has it at all. -/
theorem action_eq_of_eq (hj : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ j) (hbd : oY.IsBoundary j o)
    (hψ : ψ ∈ PrincipalBundle.connectionMaps A A') (hψj : ∀ q, P.proj (ψ q) = j (Q.proj q))
    {s : D.line oY A'} {F₀ : PrincipalBundle.connectionMaps D.connection A}
    {x₀ : SmoothFundamentalCycle o 3} {y₀ : SmoothFundamentalCycle oY 2}
    (hx₀ : chainBoundary 2 x₀.chain = pushChain hj 2 y₀.chain)
    {f₀ : X → D.B} (hf₀ : ContMDiff (𝓡∂ 3) D.IB ∞ f₀)
    (hf₀F : ∀ p, f₀ (P.proj p) = D.bundle.proj (F₀.1 p))
    (hs : s.1 ⟨F₀.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩ y₀ =
      D.cochainPhase (pushChain hf₀ 3 x₀.chain)) :
    D.IsExponentiatedAction o hj ψ A hbd hψ hψj s := by
  intro F F' x y f hf hFF' hx hfF
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  obtain ⟨K, hK, h0, h1⟩ := D.exists_homotopy (𝓡∂ 3) (show Module.finrank ℝ _ ≤ 3 by simp) IP P hP
    A hA F₀.1 F₀.2 F.1 F.2
  obtain ⟨k, hk, hkK, hΩk⟩ := PrincipalBundle.PullsBackToProd.exists_base
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) < 4 by simp) D.isSmooth hP D.isConnection
    D.pullback_chernWeilForm hK
  obtain rfl : (fun p => k (0, p)) = f₀ := funext fun p => by
    obtain ⟨q, rfl⟩ := P.surjective_proj p
    rw [hkK, h0, hf₀F]
  obtain rfl : (fun p => k (1, p)) = f := funext fun p => by
    obtain ⟨q, rfl⟩ := P.surjective_proj p
    rw [hkK, h1, hfF]
  obtain ⟨w, hw⟩ := y₀.exists_chainBoundary_eq_sub y
  obtain ⟨v, hv⟩ := SmoothFundamentalCycle.exists_chainBoundary_eq_relative hj hbd hw hx₀ hx
  have hk' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ fun p : ℝ × Y => k (p.1, j p.2) :=
    hk.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have hk'K : ∀ t q, k (t, j (Q.proj q)) = D.bundle.proj (K (t, ψ q)) := fun t q => by
    rw [← hψj, hkK]
  rw [D.line_apply_eq s.2 (PrincipalBundle.PullsBackToProd.comp_bundleMap hK hψ.1 hψ.2.1 hψ.2.2)
    (F₀ := ⟨F₀.1 ∘ ψ, PrincipalBundle.comp_mem_connectionMaps F₀.2 hψ⟩) (F₁ := F')
    (fun q => h0 (ψ q)) (fun q => (h1 (ψ q)).trans (congrFun hFF' q).symm) hk' hk'K hw, hs]
  simp only [cylinderPhase, productPhase, cochainPhase_eq, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  have e1 := PrincipalBundle.cochain_pushChain_sub_eq_cylinder D.cochain_mod_boundary hj hψj hk
    hΩk hkK hk' hk'K hx₀
  have e2 := cochain_boundary_eq_zero D.cochain_mod_boundary hf
    (form_eq_zero_of_finrank_lt (by simp) _) v
  rw [chainBoundary_pushChain hf, hv, map_sub, map_sub, map_add, map_add, pushChain_pushChain,
    sub_eq_zero] at e2
  rw [e1, e2]
  refine congrArg (fun a => (AddCircle.toCircle a : ℂ)) ?_
  abel_nf

end ChernSimons.UniversalData
