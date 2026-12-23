/-
Proofs of the statements on the Chern–Simons line of a surface and its functoriality.
-/
import Canon.ChernSimons.Classical.Line.Statements
import Canon.Lemmas.FurtherNotions.ClassicalLine.Isometry

/-!
# The Chern–Simons line: proofs

## Main results

* `ChernSimons.chernSimons_line_proved`: the line of a connection on a closed oriented surface.
* `ChernSimons.chernSimons_line_functorial_proved`: its functoriality.
-/

open FiniteGauge FurtherNotions.ClassicalLine
open scoped Manifold ContDiff ComplexConjugate

-- the binders are those of the statements
set_option linter.unusedSectionVars false

noncomputable section

namespace ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)

/-- The classifying maps of a connection on a closed oriented surface are nonempty and connected
by paths, loops have phase one, and the functions that transform by the phases form a Hermitian
line.

Route: in place of the integration lines and integrals of Proposition B.1 of Freed and Quinn the
cochain is evaluated at fundamental cycles: the gluing rule (B.2) becomes the composition law of the
phases (`ChernSimons.UniversalData.transitionPhase_mul`), and part (e), on boundaries, enters in the
phases of loops. The rule (B.3) on homotopies is not needed, since every path counts by itself.
Paths are the homotopies of the universal data, made smooth on the bases by descent. A loop is
compared, by a circle-parametrised homotopy, with the restriction of a family over the plane, whose
phase is one because it bounds and the Chern–Weil form vanishes for dimension reasons
(`ChernSimons.UniversalData.productPhase_loop`). The same argument on closed paths gives the
composition law of the phases, so the line consists of the multiples of one function of modulus one
(`ChernSimons.UniversalData.exists_line_generator`). A function at one cycle that transforms by the
phases is determined by one value, as paths join all classifying maps, so it is the value at that
cycle of a multiple of this function. The product of values is the same everywhere
(`FurtherNotions.ClassicalLine.lineInner_eq`). -/
theorem chernSimons_line_proved (Q : SurfaceBundle I G) (A : Q.Connection)
    (y : Manifold.SmoothFundamentalCycle Q.surface.orientation 2) :
    let C := PrincipalBundle.connectionMaps D.connection A.1
    let L := D.line Q.surface.orientation A.1
    (C.Nonempty ∧ ∀ F₀ F₁ : C,
      ∃ (K : ℝ × Q.bundle.E → D.bundle.E) (k : ℝ × Q.surface.carrier → D.B),
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 K ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k ∧
        (∀ q, K (0, q) = F₀.1 q) ∧ (∀ q, K (1, q) = F₁.1 q) ∧
        ∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) ∧
    (∀ K : Circle × Q.bundle.E → D.bundle.E,
      PrincipalBundle.IsConnectionFamily (𝓡 1) D.connection A.1 K →
      ∀ (k : Circle × Q.surface.carrier → D.B) (hk : ContMDiff ((𝓡 1).prod (𝓡 2)) D.IB ∞ k),
        (∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) →
        ∀ (o : Manifold.Orientation (𝓡 1) Circle) (s : Manifold.SmoothFundamentalCycle o 1),
          D.productPhase hk s.chain y.chain = 1) ∧
    Module.finrank ℂ L = 1 ∧
    Set.BijOn (fun (σ : C → _ → ℂ) F => σ F y) L
      {σ | ∀ (F₀ F₁ : C) (K : ℝ × Q.bundle.E → D.bundle.E),
        PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1 K →
        (∀ q, K (0, q) = F₀.1 q) → (∀ q, K (1, q) = F₁.1 q) →
        ∀ (k : ℝ × Q.surface.carrier → D.B) (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k),
          (∀ t q, k (t, Q.bundle.proj q) = D.bundle.proj (K (t, q))) →
            σ F₁ = D.cylinderPhase hk y.chain * σ F₀} ∧
    ∃ (V : HermitianSpace.{0}) (e : V ≃ₗ[ℂ] L), ∀ (ρ σ : V) (F : C),
      inner ℂ ρ σ = (e σ).1 F y * conj ((e ρ).1 F y) := by
  refine ⟨⟨D.connectionMaps_nonempty A.2, D.exists_path A.2⟩, fun K hK k hk hkK o s => ?_, ?_,
    ⟨fun σ hσ => hσ.1 y, fun σ hσ ρ hρ h => ?_, fun τ hτ => ?_⟩, hermitianLine D (Q.field A),
    LinearEquiv.refl ℂ (D.line Q.surface.orientation A.1), fun ρ σ F => ?_⟩
  · exact D.productPhase_loop A.2 hK hk hkK s.chainBoundary_eq_zero y.chainBoundary_eq_zero
  · exact finrank_hermitianLine D (Q.field A)
  · obtain ⟨F₀, hF₀⟩ := D.connectionMaps_nonempty A.2
    exact congrArg Subtype.val (lineOf_ext_apply (S := Q.field A) (s := ⟨σ, hσ⟩) (t := ⟨ρ, hρ⟩)
      (congrFun h ⟨F₀, hF₀⟩))
  · obtain ⟨F₀, hF₀⟩ := D.connectionMaps_nonempty A.2
    obtain ⟨u, hu, hu1, -⟩ := D.exists_line_generator A.2 Q.surface.orientation
    have hu0 : u ⟨F₀, hF₀⟩ y ≠ 0 := fun h => by simpa [h] using hu1 ⟨F₀, hF₀⟩ y
    refine ⟨(τ ⟨F₀, hF₀⟩ / u ⟨F₀, hF₀⟩ y) • u, Submodule.smul_mem _ _ hu, funext fun F => ?_⟩
    obtain ⟨K, k, hK, hk, h0, h1, hkK⟩ := D.exists_path A.2 ⟨F₀, hF₀⟩ F
    rw [hτ ⟨F₀, hF₀⟩ F K hK h0 h1 k hk hkK]
    show _ / _ * u F y = _
    rw [hu.1 y ⟨F₀, hF₀⟩ F K hK h0 h1 k hk hkK, mul_left_comm, div_mul_cancel₀ _ hu0]
  · exact (lineInner_eq D (Q.field A) ρ σ F y).trans (mul_comm _ _)

/-- A bundle map over an orientation-preserving diffeomorphism that respects the connections induces
an isometry of lines, and these isometries compose.

Route: a connection has classifying maps, and two of them are joined by a path
(`ChernSimons.UniversalData.connectionMaps_nonempty`, `ChernSimons.UniversalData.exists_path`). The
line has no holonomy, since a loop of classifying maps extends over the plane
(`PrincipalBundle.cochain_circle_cylinder_eq_zero`). In place of Proposition B.1 of Freed and Quinn,
the phases with a change of the fundamental cycle satisfy a composition law
(`ChernSimons.UniversalData.transitionPhase_mul`), from which each line consists of the multiples of
one section of modulus one (`ChernSimons.UniversalData.exists_line_generator`). Composition with the
bundle map is inverted by composition with its inverse (`PrincipalBundle.bijOn_connectionMaps`). The
map of lines reads a section at the composed classifying map and at the cycle carried back by the
inverse diffeomorphism (`ChernSimons.UniversalData.exists_isPushforward`); it is unique by its
defining formula, preserves the modulus since that is constant on each section
(`FurtherNotions.ClassicalLine.exists_pushforwardIsometry`), and composes by the same formula. -/
theorem chernSimons_line_functorial_proved (Q : SurfaceBundle I G) (A : Q.Connection) :
    Module.finrank ℂ (hermitianLine D (Q.field A)) = 1 ∧
    (∀ Ψ : hermitianLine D (Q.field A) →ₗ[ℂ] hermitianLine D (Q.field A),
      D.IsPushforward id (Diffeomorph.refl (𝓡 2) Q.surface.carrier ∞) Ψ ↔ Ψ = LinearMap.id) ∧
    ∀ (Q' : SurfaceBundle I G) (A' : Q'.Connection) (ψ : (Q'.field A').Iso (Q.field A)),
      Set.BijOn (fun F => F ∘ ψ.map) (PrincipalBundle.connectionMaps D.connection A.1)
        (PrincipalBundle.connectionMaps D.connection A'.1) ∧
      ∃ Ψ : hermitianLine D (Q'.field A') ≃ₗᵢ[ℂ] hermitianLine D (Q.field A),
        (∀ Φ : hermitianLine D (Q'.field A') →ₗ[ℂ] hermitianLine D (Q.field A),
          IsPushforwardOf D ψ Φ ↔ Φ = Ψ.toLinearEquiv) ∧
        ∀ (Q'' : SurfaceBundle I G) (A'' : Q''.Connection) (φ : (Q''.field A'').Iso (Q'.field A'))
          (Φ : hermitianLine D (Q''.field A'') →ₗ[ℂ] hermitianLine D (Q'.field A'))
          (Ξ : hermitianLine D (Q''.field A'') →ₗ[ℂ] hermitianLine D (Q.field A)),
          IsPushforwardOf D φ Φ →
            (D.IsPushforward (ψ.map ∘ φ.map) (φ.base.trans ψ.base) Ξ ↔
              Ξ = Ψ.toLinearEquiv ∘ₗ Φ) := by
  refine ⟨finrank_hermitianLine D _, fun Ψ => ?_, fun Q' A' ψ =>
    ⟨PrincipalBundle.bijOn_connectionMaps Q.isSmooth Q'.isSmooth ψ.mem_connectionMaps ψ.base
      ψ.proj_map, ?_⟩⟩
  · have hid : D.IsPushforward (A := A.1) (A' := A.1) id
        (Diffeomorph.refl (𝓡 2) Q.surface.carrier ∞)
        (LinearMap.id (M := D.line Q.surface.orientation A.1)) := by
      have : IsManifold (𝓡 2) 1 Q.surface.carrier := IsManifold.of_le (n := ∞) (by decide)
      refine ⟨⟨contMDiff_id, fun _ _ => rfl, fun q => ?_⟩, fun _ => rfl,
        Manifold.Orientation.Preserves.id _, fun s F F' y y' hF hy => ?_⟩
      · rw [mfderiv_id]
        exact ContinuousLinearMap.comp_id _
      · replace hy := hy.trans (Manifold.pushChain_eq_self _ (fun _ => rfl) 2 _)
        rw [LinearMap.id_apply, show F' = F from Subtype.ext hF,
          Manifold.SmoothFundamentalCycle.chain_injective hy]
    exact ⟨fun hΨ => hΨ.unique hid hid.1 hid.2.2.1, fun hΨ => hΨ ▸ hid⟩
  · obtain ⟨Ψ, hΨ⟩ := exists_pushforwardIsometry D ψ
    refine ⟨Ψ, hΨ, fun Q'' A'' φ Φ Ξ hΦ => ?_⟩
    have hc := ((hΨ _).2 rfl).comp hΦ ψ.mem_connectionMaps φ.preserves
    refine ⟨fun hΞ => hΞ.unique hc hc.1 hc.2.2.1, fun h => h ▸ hc⟩

end ChernSimons

end
