/-
Products and reversals of the Chern–Simons lines of the trivial group.
-/
import Canon.Lemmas.ChernSimons.LineOperations
import Canon.Lemmas.ChernSimons.TrivialLine
import Canon.Lemmas.FurtherTheory.ChernSimons.TrivialExtension

/-!
# Operations on the lines of the trivial group

With the zero cochain the Chern–Simons line of a closed surface is `ℂ`. The product of a disjoint
union is the product of numbers and the reversal of the orientation is the complex conjugation. The
value of an invariant section is the value of the element of the line.
-/

open Bundle MulOpposite Manifold ChernSimons ChernSimons.TrivialGroup
open FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas.TrivialLine

/-- A value of a product of elements of the lines of the parts of a disjoint union is a product of
their values. -/
theorem exists_apply_eq_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [IsTopologicalGroup G]
    {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
    {S₁ S₂ S : SurfaceField I G} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S} {μ}
    (hμ : IsUnionProduct D h₁ h₂ μ) (F : PrincipalBundle.connectionMaps D.connection S.connection)
    (y : SmoothFundamentalCycle S.surface.orientation 2) :
    ∃ F₁ y₁ F₂ y₂, ∀ a b, (μ a b).1 F y = a.1 F₁ y₁ * b.1 F₂ y₂ := by
  obtain ⟨Φ, hΦ, hΦo⟩ := hμ.1.exists_diffeomorph
  obtain ⟨y₁, y₂, hy⟩ := y.exists_split hΦ h₁.contMDiff_base h₂.contMDiff_base hΦo
  exact ⟨⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₁.mem_connectionMaps⟩, y₁,
    ⟨_, PrincipalBundle.comp_mem_connectionMaps F.2 h₂.mem_connectionMaps⟩, y₂,
    fun a b => hμ.2 a b F _ _ y y₁ y₂ rfl rfl hy⟩

attribute [local instance] charts lieGroup

variable [MulAction Unit Unit]

/-- The product of the lines of a disjoint union is the product of numbers. -/
theorem lineEquiv_mul {S₁ S₂ S : SurfaceField (𝓡 0) Unit} {h₁ : S₁.Hom S} {h₂ : S₂.Hom S} {μ}
    (hμ : IsUnionProduct (data 0) h₁ h₂ μ) (a b : ℂ) :
    lineEquiv S (a * b) = μ (lineEquiv S₁ a) (lineEquiv S₂ b) :=
  Subtype.ext (funext fun F => funext fun y => by
    obtain ⟨F₁, y₁, F₂, y₂, h⟩ := exists_apply_eq_mul hμ F y
    show a * b = _
    exact (h (lineEquiv S₁ a) (lineEquiv S₂ b)).symm)

/-- The reversal of the orientation is the complex conjugation. -/
theorem lineEquiv_conj {S : SurfaceField (𝓡 0) Unit} {Φ} (hΦ : IsReversal (data 0) S Φ) (x : ℂ) :
    lineEquiv S (conj x) = Φ (lineEquiv S.reverse x) :=
  Subtype.ext (funext fun F => funext fun y => by
    obtain ⟨y', hy'⟩ := y.exists_neg
    exact (hΦ (lineEquiv S.reverse x) F y y' hy').symm)

/-- An invariant section and the element of the line have the same value. -/
theorem cochainPhase_mul_value (S : SurfaceField (𝓡 0) Unit) (x : ℂ) {q : Section S.toBordered}
    (Γ : q.Extension) (c : SmoothSimplex (data 0).IP (data 0).bundle.E 3 →₀ ℤ) :
    (data 0).cochainPhase (pushChain (data 0).isSmooth.contMDiff_proj 3 c) *
        (invariantEquiv (data 0) S.toBordered x).value q Γ =
      phase (chainIntegral (data 0).IP ((data 0).bundle.chernSimonsForm (𝓡 0) (data 0).IP (k := 1)
        (data 0).form ⟨(data 0).connection, (data 0).isConnection⟩) c) * x := by
  refine (congrArg₂ (· * ·) (cochainPhase_data_zero _) (value_invariantEquiv _ _ x q Γ)).trans
    (congrArg (· * x) ?_)
  refine Eq.trans ?_ (congrArg (fun Ω => phase (chainIntegral (data 0).IP Ω c))
    (form_eq_zero_of_finrank_lt (show Module.finrank ℝ ℝ < 3 by simp) _)).symm
  rw [chainIntegral_zero, phase, AddCircle.coe_zero, AddCircle.toCircle_zero, Circle.coe_one]

end ComplementaryLemmas.TrivialLine
