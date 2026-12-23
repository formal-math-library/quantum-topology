/-
The frame bundle of `ℓ²` pulls back every connection.
-/
import Canon.ChernSimons.Classical.UniversalData
import Canon.Lemmas.ChernSimons.Universal.Bundle
import Canon.Lemmas.ChernSimons.Universal.BundleTopology
import Canon.Lemmas.ChernSimons.Universal.Connection
import Canon.Lemmas.ChernSimons.Universal.Homotopy
import Canon.Lemmas.ChernSimons.Universal.MapsHomotopy
import Canon.Lemmas.ChernSimons.Universal.PullbackMap

/-!
# Connection maps to the frame bundle

The bundle of frames of `ℓ²` with its connection has a map from every connection over a
finite-dimensional second countable manifold, of any dimension and possibly with corners.  Two
such maps are joined by a family of them.

## Main results

* `ChernSimons.Universal.connectionMaps_frameBundle_nonempty`: every connection is pulled back.
* `ChernSimons.Universal.exists_connectionFamily_frameBundle`: the family joining two.
-/

open Bundle MulOpposite ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.Universal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [CompactSpace G]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX]
  {HX : Type} [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
  [IsManifold IX ∞ X]
  {EQ HQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]

/-- **Every connection is pulled back from the frame bundle of `ℓ²`.** -/
theorem connectionMaps_frameBundle_nonempty (R : FrameRep I G) {hQ : Q.IsSmooth IX I IQ}
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    (hA : Q.IsConnection I IQ hQ A) :
    (PrincipalBundle.connectionMaps (frameConnection R EllTwo) A :
      Set (Q.E → (frameBundle R EllTwo).E)).Nonempty := by
  obtain ⟨F, hF, hFg, hFA⟩ := exists_frameMap R hA
  exact ⟨F, hF, hFg, fun q => ContinuousLinearMap.ext fun v => hFA q v⟩

omit [T2Space X] [IsManifold IX ∞ X] in
include IX in
/-- **Two connection maps to the frame bundle of `ℓ²` are joined by a family of them.** -/
theorem exists_connectionFamily_frameBundle (R : FrameRep I G)
    {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}
    {F₀ F₁ : Q.E → (frameBundle R EllTwo).E}
    (hF₀ : F₀ ∈ PrincipalBundle.connectionMaps
      (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) (frameConnection R EllTwo) A)
    (hF₁ : F₁ ∈ PrincipalBundle.connectionMaps
      (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo)) (frameConnection R EllTwo) A) :
    ∃ L : ℝ × Q.E → (frameBundle R EllTwo).E,
      PrincipalBundle.IsConnectionFamily (IP := 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo))
        𝓘(ℝ, ℝ) (frameConnection R EllTwo) A L ∧
      (∀ q, L (0, q) = F₀ q) ∧ ∀ q, L (1, q) = F₁ q := by
  have : LocallyCompactSpace HX := IX.locallyCompactSpace
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace HX X
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact H G
  have : LocallyCompactSpace Q.E := Q.locallyCompactSpace_totalSpace
  have : SecondCountableTopology Q.E := Q.secondCountableTopology_totalSpace
  obtain ⟨h₀, hg₀, hA₀⟩ := hF₀
  obtain ⟨h₁, hg₁, hA₁⟩ := hF₁
  have hform : ∀ {F : Q.E → FrameSpace R EllTwo},
      ContMDiff IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) ∞ F → ∀ q v,
        frameForm R.proj (F q).val
            (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) (fun y => (F y).val) q v) =
          frameConnection R EllTwo (F q)
            (mfderiv IQ 𝓘(ℝ, EuclideanSpace ℂ (Fin R.n) →L[ℂ] EllTwo) F q v) := fun hF q v =>
    (frameConnection_mfderiv R EllTwo ((hF q).mdifferentiableAt (by simp)) v).symm
  obtain ⟨k, hk, hkmem, hk₀, hk₁, hku, hkp⟩ := exists_frameHomotopy IQ R.proj
    (f₀ := fun q => (F₀ q).val) (f₁ := fun q => (F₁ q).val)
    (FrameSpace.contMDiff_iff.1 h₀) (FrameSpace.contMDiff_iff.1 h₁) (fun q => (F₀ q).2)
    (fun q => (F₁ q).2) fun q v => ((hform h₀ q v).trans (DFunLike.congr_fun (hA₀ q) v)).trans
      ((hform h₁ q v).trans (DFunLike.congr_fun (hA₁ q) v)).symm
  obtain ⟨L, hL, hLg, hLA, hL₀, hL₁⟩ := exists_frameFamily_of_homotopy R h₀ hg₀ hg₁
    (fun q v => DFunLike.congr_fun (hA₀ q) v) hk hkmem hk₀ hk₁ hku hkp
  exact ⟨L, ⟨hL, hLg, fun z => ContinuousLinearMap.ext fun w => hLA z w⟩, hL₀, hL₁⟩

end ChernSimons.Universal
