/-
Tests of the Chern–Simons cochain of a universal connection.
-/
import Canon.Geometry.Manifold.ChernSimons.CharacteristicCochain
import Canon.ChernSimons.Classical.Action
import Canon.Lemmas.ChernSimons.ClassicalLine
import Canon.Lemmas.ChernSimons.TrivialGroupData
import Canon.Lemmas.Gauge.CylinderValue
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush

/-!
# Tests of the Chern–Simons cochain

The coboundary of `α` is the characteristic form modulo the integers, its pull-back to a three-manifold
is a cocycle, its class there does not depend on the classifying map, it sees the real cochain only
modulo the integers, and for the trivial group it takes prescribed non-zero values.
-/

namespace CharacteristicCochainSanity

open scoped Manifold ContDiff

open SmoothChain.IntegralLift

noncomputable section

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
  (D : ChernSimons.UniversalData I G ξ lam)
  (β : (Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) →+ ℝ)
  (hβ : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ, β (Manifold.chainBoundary 3 C) =
    Manifold.chainIntegral D.IB D.chernWeilForm C - (D.cocycle.1 C : ℝ))

/-- The coboundary of the cochain is the four-form modulo the integers: the integral cocycle
drops out. -/
theorem apply_chainBoundary (C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ) :
    chernSimonsCochain D β hβ (Manifold.chainBoundary 3 C) =
      (Manifold.chainIntegral D.IB D.chernWeilForm C : AddCircle (1 : ℝ)) := by
  show ((β _ : ℝ) : AddCircle (1 : ℝ)) = _
  rw [hβ, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
  exact ⟨D.cocycle.1 C, by simp⟩

/-- Pulled back to a manifold of dimension three the cochain is a cocycle. -/
theorem pullback_isCocycle {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
    (hdim : Module.finrank ℝ EM = 3) {γ : M → D.B} (hγ : ContMDiff IM D.IB ∞ γ)
    (C : Manifold.SmoothSimplex IM M 4 →₀ ℤ) :
    chernSimonsCochain D β hβ (Manifold.pushChain hγ 3 (Manifold.chainBoundary 3 C)) = 0 := by
  rw [← Manifold.chainBoundary_pushChain, apply_chainBoundary D β hβ,
    Manifold.chainIntegral_pushChain_eq_zero hγ (by omega), AddCircle.coe_zero]

/-- Where the real cochain is integral the reduced cochain vanishes. -/
theorem apply_eq_zero_of_integer (z : Manifold.SmoothSimplex D.IB D.B 3 →₀ ℤ) (n : ℤ) (hz : β z = n) :
    chernSimonsCochain D β hβ z = 0 := by
  show ((β z : ℝ) : AddCircle (1 : ℝ)) = 0
  rw [hz, AddCircle.coe_eq_zero_iff]
  exact ⟨n, by simp⟩

section Cocycle

variable {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} {M : Type} [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold IM ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G M} [ChartedSpace HP P.E]
  [IsManifold IP ∞ P.E] (hdim : Module.finrank ℝ EM = 3) {hP : P.IsSmooth IM I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} (hA : P.IsConnection I IP hP A)

/-- On a manifold of dimension three `α_A` is a cocycle. -/
theorem chernSimonsCocycle_isCocycle {γ : M → D.B} (hγ : ContMDiff IM D.IB ∞ γ)
    (hγA : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ (P.proj p) = D.bundle.proj (F p))
    (C : Manifold.SmoothSimplex IM M 4 →₀ ℤ) :
    chernSimonsCocycle D β hβ hdim A hA hγ hγA (Manifold.chainBoundary 3 C) = 0 :=
  pullback_isCocycle D β hβ hdim hγ C

/-- Two classifying maps of one connection give cocycles with the same values on cycles: the
class of `α_A` in `H³(M; ℝ/ℤ)` depends on the connection alone. -/
theorem chernSimonsCocycle_eq_of_isCycle [T2Space M] [SecondCountableTopology M] {γ γ' : M → D.B}
    (hγ : ContMDiff IM D.IB ∞ γ)
    (hγA : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ (P.proj p) = D.bundle.proj (F p))
    (hγ' : ContMDiff IM D.IB ∞ γ')
    (hγA' : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ' (P.proj p) = D.bundle.proj (F p))
    (z : Manifold.SmoothSimplex IM M 3 →₀ ℤ) (hz : Manifold.chainBoundary 2 z = 0) :
    chernSimonsCocycle D β hβ hdim A hA hγ hγA z = chernSimonsCocycle D β hβ hdim A hA hγ' hγA' z := by
  obtain ⟨F₀, hF₀, hγF₀⟩ := hγA
  obtain ⟨F₁, hF₁, hγF₁⟩ := hγA'
  obtain ⟨K, hK, h0, h1⟩ := D.exists_homotopy IM (show Module.finrank ℝ EM ≤ 3 by omega) IP P hP
    A hA F₀ hF₀ F₁ hF₁
  obtain ⟨k, hk, hkK, hΩk⟩ := PrincipalBundle.PullsBackToProd.exists_base
    (show Module.finrank ℝ EM < 4 by omega) D.isSmooth hP D.isConnection
    D.pullback_chernWeilForm hK
  obtain rfl : (fun p => k (0, p)) = γ := funext fun p => by
    obtain ⟨q, rfl⟩ := P.surjective_proj p
    rw [hkK, h0, hγF₀]
  obtain rfl : (fun p => k (1, p)) = γ' := funext fun p => by
    obtain ⟨q, rfl⟩ := P.surjective_proj p
    rw [hkK, h1, hγF₁]
  have hβ' : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ,
      chernSimonsCochain D β hβ (Manifold.chainBoundary 3 C) =
        (Manifold.chainIntegral D.IB D.chernWeilForm C : AddCircle (1 : ℝ)) :=
    apply_chainBoundary D β hβ
  have h := Manifold.cochain_cylinder_boundary hβ' hk hΩk z
  rw [hz, map_zero, map_zero, map_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

omit [FiniteDimensional ℝ EM] in
/-- The pairing of `α_A` with a fundamental cycle is the invariant of the connection, whatever
the classifying map. -/
theorem chernSimonsCocycle_eq_closedActionValue {o : Manifold.Orientation IM M}
    {CS : AddCircle (1 : ℝ)} (hCS : D.IsClosedActionValue o A CS) {γ : M → D.B}
    (hγ : ContMDiff IM D.IB ∞ γ)
    (hγA : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ (P.proj p) = D.bundle.proj (F p))
    (x : Manifold.SmoothFundamentalCycle o 3) :
    chernSimonsCocycle D D.cochain D.cochain_boundary hdim A hA hγ hγA x.chain = CS :=
  let ⟨F, hF, hFγ⟩ := hγA
  hCS.2.2 ⟨F, hF⟩ x γ hγ hFγ

omit [FiniteDimensional ℝ EM] in
/-- Changing `β` by the coboundary of a two-cochain keeps the values of `α_A` on cycles: the
cocycles are cohomologous. -/
theorem chernSimonsCocycle_coboundary_eq {γ : M → D.B} (hγ : ContMDiff IM D.IB ∞ γ)
    (hγA : ∃ F ∈ PrincipalBundle.connectionMaps D.connection A,
      ∀ p, γ (P.proj p) = D.bundle.proj (F p))
    (b : (Manifold.SmoothSimplex D.IB D.B 2 →₀ ℤ) →+ ℝ)
    (hb : ∀ C : Manifold.SmoothSimplex D.IB D.B 4 →₀ ℤ,
      (β + b.comp (Manifold.chainBoundary 2).toAddMonoidHom) (Manifold.chainBoundary 3 C) =
        Manifold.chainIntegral D.IB D.chernWeilForm C - (D.cocycle.1 C : ℝ))
    (z : Manifold.SmoothSimplex IM M 3 →₀ ℤ) (hz : Manifold.chainBoundary 2 z = 0) :
    chernSimonsCocycle D (β + b.comp (Manifold.chainBoundary 2).toAddMonoidHom) hb hdim A hA hγ
        hγA z = chernSimonsCocycle D β hβ hdim A hA hγ hγA z := by
  show (((β + b.comp (Manifold.chainBoundary 2).toAddMonoidHom)
      (Manifold.pushChain hγ 3 z) : ℝ) : AddCircle (1 : ℝ)) =
    ((β (Manifold.pushChain hγ 3 z) : ℝ) : AddCircle (1 : ℝ))
  simp [Manifold.chainBoundary_pushChain, hz]

end Cocycle

end General

section Trivial

attribute [local instance] ChernSimons.TrivialGroup.charts ChernSimons.TrivialGroup.lieGroup

open ChernSimons.TrivialGroup

/-- For the trivial group the value on the edge is the parameter modulo one. -/
theorem apply_edge (a : ℝ) :
    chernSimonsCochain (data a) (data a).cochain (data a).cochain_boundary (Finsupp.single edge 1) = (a : AddCircle (1 : ℝ)) := by
  show ((edgeCochain a (Finsupp.single edge 1) : ℝ) : AddCircle (1 : ℝ)) = _
  rw [edgeCochain_edge]

/-- The cochain is not zero: a half is not an integer. -/
theorem apply_edge_ne_zero :
    chernSimonsCochain (data (1 / 2)) (data (1 / 2)).cochain (data (1 / 2)).cochain_boundary (Finsupp.single edge 1) ≠ 0 := by
  rw [apply_edge, ne_eq, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * n = 1 by linarith)
  omega

/-- Choices of the real cochain differing by an integer give one value, others differ. -/
theorem apply_edge_add_one (a : ℝ) :
    chernSimonsCochain (data (a + 1)) (data (a + 1)).cochain (data (a + 1)).cochain_boundary (Finsupp.single edge 1) =
      (a : AddCircle (1 : ℝ)) := by
  rw [apply_edge, AddCircle.coe_add_period]

/-- Real cochains that differ by a half give different reduced cochains. -/
theorem apply_edge_quarter_ne :
    chernSimonsCochain (data (1 / 4)) (data (1 / 4)).cochain (data (1 / 4)).cochain_boundary (Finsupp.single edge 1) ≠
      ((3 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [apply_edge]
  intro h
  have h0 : (((1 / 4 : ℝ) - 3 / 4 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 * n : ℤ) = -1 := by exact_mod_cast (show (2 : ℝ) * n = -1 by linarith)
  omega

/-- The edge of the first coordinate axis of three-space. -/
def axisEdge : Manifold.SmoothSimplex 𝓘(ℝ, Fin 3 → ℝ) (Fin 3 → ℝ) 3 :=
  ⟨fun x _ => x.1 1, Set.univ, fun x _ => x 1, isOpen_univ, Set.subset_univ _,
    (contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ (1 : Fin 4)).contMDiff.contMDiffOn, fun _ => rfl⟩

/-- On three-space the first coordinate is a classifying map of the connection of the trivial
group, and its cocycle takes the parameter on the edge of that axis. -/
theorem chernSimonsCocycle_axisEdge (a : ℝ) :
    ∃ (hγ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ fun x : Fin 3 → ℝ => x 0)
      (hγA : ∃ F ∈ PrincipalBundle.connectionMaps (data a).connection
          (0 : ∀ x : (bundle (Fin 3 → ℝ)).E, TangentSpace 𝓘(ℝ, Fin 3 → ℝ) x →L[ℝ]
            GroupLieAlgebra (𝓡 0) Unit),
        ∀ p : (bundle (Fin 3 → ℝ)).E, p 0 = (data a).bundle.proj (F p)),
      chernSimonsCocycle (data a) (data a).cochain (data a).cochain_boundary (show Module.finrank ℝ (Fin 3 → ℝ) = 3 by simp) 0
        (isConnection (Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)) hγ hγA (Finsupp.single axisEdge 1) = (a : AddCircle (1 : ℝ)) := by
  have hγ : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, ℝ) ∞ fun x : Fin 3 → ℝ => x 0 :=
    (contDiff_apply ℝ ℝ (0 : Fin 3)).contMDiff
  refine ⟨hγ, ⟨fun x => x 0, ⟨hγ, fun _ _ => rfl, fun q =>
    ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩,
    fun _ => rfl⟩, ?_⟩
  show chernSimonsCochain (data a) (data a).cochain (data a).cochain_boundary (Manifold.pushChain hγ 3 (Finsupp.single axisEdge 1)) = _
  rw [Manifold.pushChain_single]
  exact apply_edge a

end Trivial

end

end CharacteristicCochainSanity
