/-
Homotopies of maps to the universal bundle of Chern–Simons theory.
-/
import Canon.Lemmas.ChernSimons.SectionFormula
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle
import Canon.Lemmas.Geometry.Manifold.SmoothHomotopyTrans

/-!
# Homotopies of maps to the universal bundle

From the bundle of universal Chern–Simons data connections are pulled back, by maps that are unique up to
homotopy.  So over manifolds of small dimension all smooth maps to it are homotopic, whatever connections
they pull back.

## Main results

* `FurtherTheory.UniversalCocycle.exists_homotopy`: maps to the universal bundle are homotopic.
-/

open Bundle MulOpposite Manifold AlgebraicTopology
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.UniversalCocycle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}

/-- Over a manifold of dimension less than the degree two smooth maps to the universal bundle are
homotopic through such maps. -/
theorem exists_homotopy {n : ℕ} {γ : singularCohomologyB ℤ BG ℤ (n + 1)} (u : UniversalCocycle D γ)
    {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [FiniteDimensional ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type}
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] (hX : Module.finrank ℝ EX ≤ n) {EQ HQ : Type} [NormedAddCommGroup EQ]
    [NormedSpace ℝ EQ] [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
    {Q : PrincipalBundle.{0} G X} [ChartedSpace HQ Q.E] [IsManifold IQ ∞ Q.E]
    (hQ : Q.IsSmooth IX I IQ) {F₀ F₁ : Q.E → D.bundle.E}
    (h₀ : ContMDiff IQ D.IP ∞ F₀ ∧ ∀ (g : G) q, F₀ (op g • q) = op g • F₀ q)
    (h₁ : ContMDiff IQ D.IP ∞ F₁ ∧ ∀ (g : G) q, F₁ (op g • q) = op g • F₁ q) :
    ∃ K : ℝ × Q.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K ∧
      (∀ (g : G) t q, K (t, op g • q) = op g • K (t, q)) ∧
      (∀ q, K (0, q) = F₀ q) ∧ ∀ q, K (1, q) = F₁ q := by
  have c₀ := PrincipalBundle.isConnection_comp_mfderiv hQ h₀.1 h₀.2 D.isConnection
  have c₁ := PrincipalBundle.isConnection_comp_mfderiv hQ h₁.1 h₁.2 D.isConnection
  obtain ⟨K, hK, hKg, hKA⟩ : ∃ K : ℝ × Q.E → D.bundle.E, ContMDiff (𝓘(ℝ, ℝ).prod IQ) D.IP ∞ K ∧
      (∀ (g : G) t q, K (t, op g • q) = op g • K (t, q)) ∧
      ∀ q, D.connection (K q) ∘L mfderiv (𝓘(ℝ, ℝ).prod IQ) D.IP K q =
        Transgression.segment _ _ q := by
    let _ := Q.prodTotalChartedSpace (H' := HQ) (HX := ℝ) ℝ
    have := Q.isManifold_prodTotal IQ 𝓘(ℝ, ℝ) ℝ
    obtain ⟨K, hK⟩ := (u.classifies (𝓘(ℝ, ℝ).prod IX) (𝓘(ℝ, ℝ).prod IQ)
      (Q.prod ℝ (Homeomorph.refl (ℝ × X))) (hQ.prod 𝓘(ℝ, ℝ) ℝ) _
      (PrincipalBundle.isConnection_universalConnectionSegment c₀ c₁)).1
      (show Module.finrank ℝ (ℝ × EX) ≤ _ by rw [Module.finrank_prod, Module.finrank_self]; omega)
    exact ⟨K, hK.1, fun g t q => hK.2.1 g (t, q), hK.2.2⟩
  have hend (t : ℝ) {B : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G} :=
    D.slice_mem_connectionMaps hK hKg (fun q v => DFunLike.congr_fun (hKA q) v) t (B := B)
  obtain ⟨L, hL, hL₀, hL₁⟩ := (u.classifies IX IQ Q hQ _ c₀).2 hX _ ⟨h₀.1, h₀.2, fun _ => rfl⟩ _
    (hend 0 fun q v => by rw [sub_zero, one_smul, zero_smul, add_zero])
  obtain ⟨N, hN, hN₀, hN₁⟩ := (u.classifies IX IQ Q hQ _ c₁).2 hX _
    (hend 1 fun q v => by rw [sub_self, zero_smul, one_smul, zero_add]) _ ⟨h₁.1, h₁.2, fun _ => rfl⟩
  obtain ⟨R, hR, hR₀, hR₁, hRt⟩ := exists_contMDiff_homotopy_trans_through hL.1 hK hL₁
  obtain ⟨T, hT, hT₀, hT₁, hTt⟩ := exists_contMDiff_homotopy_trans_through hR hN.1 fun q => by
    rw [hR₁, hN₀]
  have hRg (g : G) t q : R (t, op g • q) = op g • R (t, q) := by
    obtain ⟨s, -, h | h⟩ := hRt t
    · rw [h, h, hL.2.1]
    · rw [h, h, hKg]
  refine ⟨T, hT, fun g t q => ?_, fun q => by rw [hT₀, hR₀, hL₀], fun q => by rw [hT₁, hN₁]⟩
  obtain ⟨s, -, h | h⟩ := hTt t
  · rw [h, h, hRg]
  · rw [h, h, hN.2.1]

end FurtherTheory.UniversalCocycle
