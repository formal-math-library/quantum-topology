/-
Joined chart families along a disc of an end path and a member.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.GLUA.DiscChartExists
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport

/-!
# Chart pairs along a disc and a member

A disc of the path at one end of a joining family and a disk of the family that meet at a
generator are sections of two chart families that agree there.  Whether the disk of the family is
regular does not depend on the chart family, so when both are regular they are regular in the
joined families; a member whose kernel is zero then has bijective linearised equation there.

## Main results

* `FloerAnalysis.Continuation.surjective_fderiv_equation_of_isRegularMember`: regularity of a
  member in a given chart family.
* `FloerAnalysis.Continuation.bijective_fderiv_equation_of_isRegularMember`: with zero kernel.
* `FloerAnalysis.Continuation.exists_joinedChart_disc_member`,
  `FloerAnalysis.Continuation.exists_joinedChart_member_disc`: the two chart pairs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {D : PointedDiagram} {A : AnalyticData D}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {x y z : D.Generator} {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
  {ψ : WhitneyClass (lowerTorus D) (upperTorus D) y.1 z.1}
  {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- A regular member has surjective linearised equation in every chart family in which it is a
section. -/
theorem surjective_fderiv_equation_of_isRegularMember (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) :
    Function.Surjective (fderiv ℝ (equation Φ K) ξ) := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hc₀, ξ₀, hξ₀, hreg₀⟩ := hreg
  obtain ⟨-, -, -, hsm, -⟩ := hu
  have hab := isStripCoeff_of_joining h hK hc
  have hreg' := (GLUA.isRegularZero_transition hp hp' hc₀ hc (isStripCoeff_of_joining h hK hc₀)
    hab (mem_univ _) (K := fun q => K q.2) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    hsm hξ₀ hξ hreg₀).1
  exact surjective_fderiv_equation
    (((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (show ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈ stripDomain univ ρ from
          ⟨mem_univ _, hξ.1⟩))).differentiableAt (by simp)) hreg'

/-- A regular member with zero kernel in every chart family has bijective linearised equation in
every chart family in which it is a section. -/
theorem bijective_fderiv_equation_of_isRegularMember (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hker : ∀ (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
      (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
      (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
      (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ),
      IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R →
      ∀ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u →
        Function.Surjective (fderiv ℝ (equation Φ K) ξ) →
        FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
          Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker = 0)
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) :
    Function.Bijective (fderiv ℝ (equation Φ K) ξ) := by
  have hs := surjective_fderiv_equation_of_isRegularMember h hK hp hp' hu hreg hc hξ
  obtain ⟨hfin, h0⟩ := hker Φ Ψ V W ρ R hc ξ hξ hs
  exact ⟨LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0), hs⟩

/-- **A disc of the lower path and a member in joined chart families.**  When both are regular
they are regular there. -/
theorem exists_joinedChart_disc_member (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : IsWhitneyDisk (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J₀ u)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1)
    (hreg : IsRegularDisc p J₀ (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hv : v ∈ discs K (lowerTorus D) (upperTorus D) y.1 z.1 ψ)
    (hregv : IsRegularMember p K (lowerTorus D) (upperTorus D) y.1 z.1 v) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart (lowerTorus D) (upperTorus D)
        x.1 y.1 z.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : StripSections D.d p, IsSectionOf Φ₁ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
        IsRegularZero (chartLead Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J₀)
          (chartZero Φ₁ fun _ : EuclideanSpace ℝ (Fin 0) => J₀) (0, ξ)) ∧
      ∃ ξ : StripSections D.d p, IsSectionOf Φ₂ ρ ξ v ∧ (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
        Function.Surjective (fderiv ℝ (equation Φ₂ K) ξ) := by
  have hJ : A.IsPath J₀ := h.eq_bot (-T) le_rfl ▸ hK (-T)
  obtain ⟨hvsm, hvends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hv
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, h₁⟩, ξ₂, hξ₂, h₂⟩ :=
    GLUA.exists_joinedChart_diagram A p ⟨J₀, hJ⟩ x y z hu hsm hends ((mem_discs_iff h).1 hv).1
      hvsm hvends
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj,
    ⟨ξ₁, hξ₁, h₁, GLUA.isRegularZero_of_isRegularDisc hp hp' hJ.1
      (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hz)
      (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hz)
      hhol.1 hreg hj.fst hξ₁⟩,
    ξ₂, hξ₂, h₂, surjective_fderiv_equation_of_isRegularMember h hK hp hp' hv hregv hj.snd hξ₂⟩

/-- **A member and a disc of the upper path in joined chart families.**  When both are regular
they are regular there. -/
theorem exists_joinedChart_member_disc (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hregu : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hv : IsWhitneyDisk (lowerTorus D) (upperTorus D) y.1 z.1 v)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin D.d → ℂ) J₁ v)
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) v)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) v y.1 z.1)
    (hreg : IsRegularDisc p J₁ (lowerTorus D) (upperTorus D) y.1 z.1 v) :
    ∃ Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R, GLUB.IsJoinedChart (lowerTorus D) (upperTorus D)
        x.1 y.1 z.1 Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R ∧
      (∃ ξ : StripSections D.d p, IsSectionOf Φ₁ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
        Function.Surjective (fderiv ℝ (equation Φ₁ K) ξ)) ∧
      ∃ ξ : StripSections D.d p, IsSectionOf Φ₂ ρ ξ v ∧ (∀ q, ‖CR.rep ξ q‖ ≤ ρ / 4) ∧
        IsRegularZero (chartLead Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => J₁)
          (chartZero Φ₂ fun _ : EuclideanSpace ℝ (Fin 0) => J₁) (0, ξ) := by
  have hJ : A.IsPath J₁ := h.eq_top T le_rfl ▸ hK T
  obtain ⟨husm, huends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  obtain ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj, ⟨ξ₁, hξ₁, h₁⟩, ξ₂, hξ₂, h₂⟩ :=
    GLUA.exists_joinedChart_diagram A p ⟨J₁, hJ⟩ x y z ((mem_discs_iff h).1 hu).1 husm huends
      hv hsm hends
  exact ⟨Φ₁, Φ₂, Ψ₁, Ψ₂, V₁, V₂, W₁, W₂, ρ, R, hj,
    ⟨ξ₁, hξ₁, h₁, surjective_fderiv_equation_of_isRegularMember h hK hp hp' hu hregu hj.fst hξ₁⟩,
    ξ₂, hξ₂, h₂, GLUA.isRegularZero_of_isRegularDisc hp hp' hJ.1
      (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ hz)
      (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ hz)
      hhol.1 hreg hj.snd hξ₂⟩

end FloerAnalysis.Continuation
