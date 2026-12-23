/-
Uniqueness of the Chern–Simons invariant, and its values for other connections.
-/
import Canon.Geometry.Manifold.ChernSimons.Form.Invariant
import Canon.Lemmas.ChernSimons.UniversalClass.Independence
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.Lemmas.Manifold.FundamentalCycleNeg
import Canon.Lemmas.Manifold.Integral.PreservesPullback

/-!
# Uniqueness of the Chern–Simons invariant

## Main results

* `PrincipalBundle.IsChernSimonsInvariant.unique`: the invariant does not depend on the choices.
* `PrincipalBundle.isChernSimonsInvariant_iff`: the invariant of a bundle with a section.
-/

open Bundle MulOpposite Manifold AlgebraicTopology ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {k : ℕ} {pol : LieGroup.invariantForms I G (k + 1)}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M] [IsManifold (𝓡 (2 * k + 1)) ∞ M]
  {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {Q : PrincipalBundle.{0} G M} [ChartedSpace HP Q.E]
  [IsManifold IP ∞ Q.E] {hQ : Q.IsSmooth (𝓡 (2 * k + 1)) I IP}

/-- **The invariant in terms of the cochain.** Modulo the integers the Chern–Simons invariant is the
value of the cochain on the image of the fundamental cycle by any map to the universal bundle, with
the integral of the Chern–Simons form added. -/
theorem IsChernSimonsInvariant.eq_coe {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ : Q.connections I IP hQ} {S : AddCircle (1 : ℝ)}
    (hS : Q.IsChernSimonsInvariant U o Θ S)
    {h : (SmoothSimplex U.IB U.B (2 * k + 1) →₀ ℤ) →+ ℝ}
    {c : smoothCocycles U.IB U.B (2 * k + 1)} (hc : smoothCohomology.mk c = U.cls)
    (hh : ∀ C, h (chainBoundary (2 * k + 1) C) = chainIntegral U.IB U.form C - (c.1 C : ℝ))
    {γ : Q.E → U.bundle.E} (hγ : γ ∈ Q.smoothMaps IP U.IP U.bundle) {f : M → U.B}
    (hf : ContMDiff (𝓡 (2 * k + 1)) U.IB ∞ f) (hfγ : ∀ p, f (Q.proj p) = U.bundle.proj (γ p))
    {α : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hα : pullback IP (𝓡 (2 * k + 1)) Q.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨fun p ↦ U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p, AffineSubspace.mem_top _ _ _⟩
      ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩)
    {z : SmoothSimplex (𝓡 (2 * k + 1)) M (2 * k + 1) →₀ ℤ}
    (hz : IsFundamentalCycle o (toSingularChain (2 * k + 1) z)) :
    S = (h (pushChain hf (2 * k + 1) z) + Manifold.integral (𝓡 (2 * k + 1)) o α : ℝ) := by
  have hΘ : Q.IsConnection I IP hQ Θ.1 := Θ.2
  have hint {γ : Q.E → U.bundle.E} (hγ : γ ∈ Q.smoothMaps IP U.IP U.bundle)
      {α : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
      (hα : pullback IP (𝓡 (2 * k + 1)) Q.proj α = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨fun p ↦ U.connection.1 (γ p) ∘L mfderiv IP U.IP γ p, AffineSubspace.mem_top _ _ _⟩
        ⟨Θ.1, AffineSubspace.mem_top _ _ _⟩) :
      chainIntegral (𝓡 (2 * k + 1)) α z = Manifold.integral (𝓡 (2 * k + 1)) o α :=
    chainIntegral_eq_integral hz (FurtherTheory.Transgression.isSmoothForm_form
      (PrincipalBundle.isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2) hΘ pol hα)
  rcases hS with ⟨s, hs, hsec, rfl⟩ | ⟨γ', hγ', f', hf', α', z', N, W, c', hfγ', hα', hz', hN, hW,
    hc', rfl⟩
  · rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
    · rw [integral_of_isEmpty, integral_of_isEmpty, smoothChain_eq_zero z, map_zero, map_zero,
        add_zero]
    · obtain ⟨γ', hγ', hb, hα'⟩ := U.exists_constantMap hQ hs hsec (γ (s m₀))
      have e := U.coe_cochain_add_eq hh Θ hγ' hγ (f₀ := fun _ => U.bundle.proj (γ (s m₀)))
        contMDiff_const hf (fun p => (hb p).symm) hfγ (hα' Θ) hα (chainBoundary_eq_zero hz)
      rw [AddCircle.coe_add, U.coe_cochain_const hh, zero_add, hint hγ' (hα' Θ), hint hγ hα] at e
      exact e
  · rw [U.coe_formula_eq hh (hc.trans hc'.symm) hN hW]
    have e := U.coe_cochain_add_eq hh Θ hγ' hγ hf' hf hfγ' hfγ hα' hα (chainBoundary_eq_zero hz)
    rw [hint hγ' hα', hint hγ hα] at e
    rw [← e, AddCircle.coe_add, AddCircle.coe_add, U.coe_cochain_eq hh hf' hz' hz]

/-- **Uniqueness of the invariant**: it does not depend on the map to the universal bundle, on the
chain `W` and on the other choices. -/
theorem IsChernSimonsInvariant.unique {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ : Q.connections I IP hQ}
    {S S' : AddCircle (1 : ℝ)} (hS : Q.IsChernSimonsInvariant U o Θ S)
    (hS' : Q.IsChernSimonsInvariant U o Θ S') : S = S' := by
  obtain ⟨h, c, hc, hh⟩ := U.exists_cochain
  obtain ⟨γ, hγ, f, hf, α, z, hfγ, hα, hz⟩ := U.exists_data o Θ
  rw [IsChernSimonsInvariant.eq_coe hS hc hh hγ hf hfγ hα hz,
    IsChernSimonsInvariant.eq_coe hS' hc hh hγ hf hfγ hα hz]

/-- **Bundles with a section.** The invariant is the integral of the Chern–Simons form, pulled back by
any smooth section. -/
theorem isChernSimonsInvariant_iff {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ : Q.connections I IP hQ} {S : AddCircle (1 : ℝ)}
    {s : M → Q.E} (hs : ContMDiff (𝓡 (2 * k + 1)) IP ∞ s) (hsec : ∀ x, Q.proj (s x) = x) :
    Q.IsChernSimonsInvariant U o Θ S ↔ S = (Manifold.integral (𝓡 (2 * k + 1)) o
      (pullback (𝓡 (2 * k + 1)) IP s (Q.chernSimonsForm I IP pol Θ)) : ℝ) :=
  ⟨fun h => h.unique (.inl ⟨s, hs, hsec, rfl⟩), fun h => .inl ⟨s, hs, hsec, h⟩⟩

/-- **Change of the connection.** The invariants of two connections differ by the integral of the
Chern–Simons form of the pair. -/
theorem IsChernSimonsInvariant.add_integral {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ₀ Θ₁ : Q.connections I IP hQ}
    {S : AddCircle (1 : ℝ)} (h : Q.IsChernSimonsInvariant U o Θ₀ S)
    {β : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
    (hβ : pullback IP (𝓡 (2 * k + 1)) Q.proj β = LieGroup.chernSimonsForm (𝒜 := ⊤) pol
      ⟨Θ₀.1, AffineSubspace.mem_top _ _ _⟩ ⟨Θ₁.1, AffineSubspace.mem_top _ _ _⟩) :
    Q.IsChernSimonsInvariant U o Θ₁ (S + (Manifold.integral (𝓡 (2 * k + 1)) o β : ℝ)) := by
  rcases h with ⟨s, hs, hsec, rfl⟩ | ⟨γ, hγ, f, hf, α, z, N, W, c, hfγ, hα, hz, hN, hW, hc, rfl⟩
  · refine .inl ⟨s, hs, hsec, ?_⟩
    rw [← AddCircle.coe_add]
    congr 1
    rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
    · simp only [integral_of_isEmpty, add_zero]
    · obtain ⟨F, -⟩ := (U.isUniversal IP Q hQ).1
      obtain ⟨γ, hγ, -, h⟩ := U.exists_constantMap hQ hs hsec (F (s m₀))
      exact integral_add_integral o ⟨_, isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2⟩ Θ₀ Θ₁
        (h Θ₀) hβ (h Θ₁)
  · obtain ⟨α', hα'⟩ := FurtherTheory.Transgression.exists_form
      (isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2)
      (show Q.IsConnection I IP hQ Θ₁.1 from Θ₁.2) pol
    refine .inr ⟨γ, hγ, f, hf, α', z, N, W, c, hfγ, hα', hz, hN, hW, hc, ?_⟩
    rw [← integral_add_integral o ⟨_, isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2⟩ Θ₀ Θ₁
      hα hβ hα', ← AddCircle.coe_add]
    congr 1
    ring

/-- **Reversal of the orientation.** -/
theorem IsChernSimonsInvariant.neg {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {Θ : Q.connections I IP hQ} {S : AddCircle (1 : ℝ)}
    (h : Q.IsChernSimonsInvariant U o Θ S) : Q.IsChernSimonsInvariant U (-o) Θ (-S) := by
  have hint (η : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ) :
      Manifold.integral (𝓡 (2 * k + 1)) (-o) η = -Manifold.integral (𝓡 (2 * k + 1)) o η := by
    rw [Manifold.integral, Manifold.integral,
      dif_pos (finrank_euclideanSpace_fin (n := 2 * k + 1)).symm, dif_pos finrank_euclideanSpace_fin.symm]
    exact chartSum_neg_orientation _ o η _ _ _ _ id
  rcases h with ⟨s, hs, hsec, rfl⟩ | ⟨γ, hγ, f, hf, α, z, N, W, c, hfγ, hα, hz, hN, hW, hc, rfl⟩
  · exact .inl ⟨s, hs, hsec, by rw [hint, AddCircle.coe_neg]⟩
  · refine .inr ⟨γ, hγ, f, hf, α, -z, N, -W, c, hfγ, hα, by rw [map_neg]; exact hz.neg_orientation, hN,
      by rw [map_neg, map_neg, hW, smul_neg], hc, ?_⟩
    rw [hint, ← AddCircle.coe_neg]
    congr 1
    simp only [map_neg, Int.cast_neg]
    ring

variable {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * k + 1))) M'] [IsManifold (𝓡 (2 * k + 1)) ∞ M']
  {EP' HP' : Type} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] [TopologicalSpace HP']
  {IP' : ModelWithCorners ℝ EP' HP'} {Q' : PrincipalBundle.{0} G M'} [ChartedSpace HP' Q'.E]
  [IsManifold IP' ∞ Q'.E] {hQ' : Q'.IsSmooth (𝓡 (2 * k + 1)) I IP'}

/-- **Invariance.** A map of bundles over an orientation-preserving diffeomorphism keeps the invariant
of the connection that it pulls back. -/
theorem IsChernSimonsInvariant.pullback {U : UniversalClass pol}
    {o : Manifold.Orientation (𝓡 (2 * k + 1)) M} {o' : Manifold.Orientation (𝓡 (2 * k + 1)) M'}
    {Θ : Q.connections I IP hQ} {Θ' : Q'.connections I IP' hQ'} {S : AddCircle (1 : ℝ)}
    (h : Q.IsChernSimonsInvariant U o Θ S) (Φ : M' ≃ₘ⟮𝓡 (2 * k + 1), 𝓡 (2 * k + 1)⟯ M)
    (hΦ : o'.Preserves o Φ) {Λ : Q'.E → Q.E} (hΛ : Λ ∈ connectionMaps Θ.1 Θ'.1)
    (hΛΦ : ∀ p, Q.proj (Λ p) = Φ (Q'.proj p)) : Q'.IsChernSimonsInvariant U o' Θ' S := by
  obtain ⟨hΛs, hΛg, hΛΘ⟩ := hΛ
  have hΘ : Q.IsConnection I IP hQ Θ.1 := Θ.2
  have hint {η : (x : M) → TangentSpace (𝓡 (2 * k + 1)) x [⋀^Fin (2 * k + 1)]→L[ℝ] ℝ}
      (hη : IsSmoothForm (𝓡 (2 * k + 1)) η) := integral_pullback_of_preserves
    (ModelWithCorners.range_eq_univ _) Φ hΦ hη
  rcases h with ⟨s, hs, hsec, rfl⟩ | ⟨γ, hγ, f, hf, α, z, N, W, c, hfγ, hα, hz, hN, hW, hc, rfl⟩
  · obtain ⟨χ, hχ, -, -, hΛχ⟩ := hQ.exists_inverse hQ' hΛs hΛg Φ hΛΦ
    have hs' : ContMDiff (𝓡 (2 * k + 1)) IP' ∞ (χ ∘ s ∘ Φ) := hχ.comp (hs.comp Φ.contMDiff)
    refine .inl ⟨χ ∘ s ∘ Φ, hs', fun x => Φ.injective ((hΛΦ _).symm.trans ?_), ?_⟩
    · rw [Function.comp_apply, hΛχ, Function.comp_apply, hsec]
      rfl
    have hsm : IsSmoothForm (𝓡 (2 * k + 1))
        (Manifold.pullback (𝓡 (2 * k + 1)) IP s (Q.chernSimonsForm I IP pol Θ)) := by
      rcases isEmpty_or_nonempty M with hM | ⟨⟨m₀⟩⟩
      · exact fun x => isEmptyElim x
      · obtain ⟨F, -⟩ := (U.isUniversal IP Q hQ).1
        obtain ⟨γ, hγ, -, h⟩ := U.exists_constantMap hQ hs hsec (F (s m₀))
        exact FurtherTheory.Transgression.isSmoothForm_form
          (isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2) hΘ pol (h Θ)
    rw [← hint hsm, ← pullback_comp (hs.mdifferentiable (by simp)) (Φ.contMDiff.mdifferentiable (by simp)),
      pullback_chernSimonsForm Θ' hs', pullback_chernSimonsForm Θ (hs.comp Φ.contMDiff)]
    congr 4
    have e : Λ ∘ χ ∘ s ∘ Φ = s ∘ Φ := funext fun x => hΛχ _
    refine (congrArg (fun φ : M' → Q.E => fun x =>
      Θ.1 (φ x) ∘L mfderiv (𝓡 (2 * k + 1)) IP φ x) e).symm.trans (funext fun x => ?_)
    rw [comp_mfderiv_comp (hΛs.mdifferentiable (by simp)) (hs'.mdifferentiable (by simp)) Θ.1 x, hΛΘ]
  · have hΦc : Q.proj ∘ Λ = Φ ∘ Q'.proj := funext hΛΦ
    obtain ⟨z', -, hz'⟩ := SmoothFundamentalCycle.exists_eq_push ⟨z, hz⟩ Φ hΦ
    have hγΘ := isConnection_comp_mfderiv hQ hγ.1 hγ.2 U.connection.2
    refine .inr ⟨γ ∘ Λ, ⟨hγ.1.comp hΛs, fun g q => by simp [hΛg, hγ.2]⟩, f ∘ Φ, hf.comp Φ.contMDiff,
      Manifold.pullback _ _ Φ α, z'.chain, N, W, c, fun p => by simp [← hΛΦ, hfγ], ?_,
      z'.isFundamentalCycle, hN, ?_, hc, ?_⟩
    · rw [← pullback_comp (Φ.contMDiff.mdifferentiable (by simp))
        (hQ'.contMDiff_proj.mdifferentiable (by simp)), ← hΦc,
        pullback_comp (hQ.contMDiff_proj.mdifferentiable (by simp)) (hΛs.mdifferentiable (by simp)), hα]
      refine ((FurtherTheory.WeylPolynomial.even pol).transgressionForm_comp_mfderiv
        hγΘ hΘ hΛs).symm.trans ?_
      exact congrArg₂ (fun A B => LieGroup.chernSimonsForm (𝒜 := ⊤) pol
        ⟨A, AffineSubspace.mem_top _ _ _⟩ ⟨B, AffineSubspace.mem_top _ _ _⟩)
        (funext fun p => (comp_mfderiv_comp (hγ.1.mdifferentiable (by simp))
          (hΛs.mdifferentiable (by simp)) U.connection.1 p).symm) (funext hΛΘ)
    · rw [hW, ← pushChain_pushChain Φ.contMDiff hf, ← hz']
    · rw [hint (FurtherTheory.Transgression.isSmoothForm_form hγΘ hΘ pol hα)]

end PrincipalBundle
