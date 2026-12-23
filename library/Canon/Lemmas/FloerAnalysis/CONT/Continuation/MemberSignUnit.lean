/-
Regular members of index zero have a sign.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberChartPair
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberIndex
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberLinearization

/-!
# The sign of a regular member of index zero

Where the linearised equation is bijective the linearisation along the member is framed by the
empty border, so the sign of the member is `1` or `-1`.

## Main results

* `FloerAnalysis.Continuation.memberSign_eq_one_or_of_bijective`: bijective linearisations.
* `FloerAnalysis.Continuation.memberSign_eq_one_or_of_isRegularMember`: regular members of index
  zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.Continuation

open TR

section

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {a b : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (a : X) b} {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- A bordered operator with an empty border is bijective with the operator. -/
private theorem bijective_bordered {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {L : W →L[ℝ] E} {m n : ℕ} (hm : m = 0) (hn : n = 0)
    (hL : Function.Bijective L) (e : Fin m → E) (ℓ : Fin n → W →L[ℝ] ℝ)
    (M : Matrix (Fin n) (Fin m) ℝ) : Function.Bijective (Orientation.bordered L e ℓ M) := by
  subst hm hn
  constructor
  · intro z z' h
    simp only [Orientation.bordered_apply, Fin.sum_univ_zero, add_zero, Prod.ext_iff] at h
    exact Prod.ext (hL.1 h.1) (Subsingleton.elim _ _)
  · rintro ⟨f, w⟩
    obtain ⟨v, rfl⟩ := hL.2 f
    exact ⟨(v, 0), by simp [Orientation.bordered_apply, eq_iff_true_of_subsingleton]⟩

/-- A member with a bijective linearised equation has the sign `1` or `-1`. -/
theorem memberSign_eq_one_or_of_bijective (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ discs K Tα Tβ (a : X) b φ) {ξ : StripSections d p}
    (hf : IsDecayingSection ρ (CR.rep ξ)) (hξ : IsSectionOf Φ ρ ξ u)
    (hbij : Function.Bijective (fderiv ℝ (equation (p := p) Φ K) ξ)) :
    memberSign o K φ u = 1 ∨ memberSign o K φ u = -1 := by
  have hr := isMemberRep_memberRep (τ := 0) hK hc hu hf (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  have e : (fun t => K (t + 0)) = K := by simp
  rw [e] at hr
  set r := memberRep Φ K (CR.rep ξ)
  refine memberSign_eq_one_or hI hF hK.toIsTamedJoining hr ?_
  rw [e]
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) (p := p) hp hp'
    (fun _ : ℝ => CR.realSubspace d) (fun _ : ℝ => CR.realSubspace d)
  refine ((Orientation.stripRealisation (d := d) hp hp').isFraming_iff
    (hK.realises hp hp' hF hr.isOver) (hK.isFredholm hp hp' hF hr.isOver) (Orientation.noBorder d)
    (fun j => Fin.elim0 (show Fin 0 from j)) (fun i => Fin.elim0 (show Fin 0 from i))
    (fun i => Fin.elim0 (show Fin 0 from i)) fun i => Fin.elim0 (show Fin 0 from i)).2 ?_
  rw [← hK.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq]
  exact bijective_bordered rfl rfl hbij _ _ _

end

variable {D : PointedDiagram} {A : AnalyticData D}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)}
  {F : Orientation.FramedTori (d := D.d) (lowerTorus D) (upperTorus D)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **A regular member of index zero has the sign `1` or `-1`.** -/
theorem memberSign_eq_one_or_of_isRegularMember
    (hI : Orientation.complexPath D.d (SymmetricProductSpace D.Surface D.d) ∈ 𝒥)
    (hF : F.ExtendsLocally) (hS : IsStraightJoining (lowerTorus D) (upperTorus D) K T)
    (h : IsPathJoining K J₀ J₁ T) (hK : ∀ t, A.IsPath (K t)) (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator} {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hreg : IsRegularMember p K (lowerTorus D) (upperTorus D) x.1 y.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0) :
    memberSign (a := x) (b := y) o K φ u = 1 ∨ memberSign (a := x) (b := y) o K φ u = -1 := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hreg
  obtain ⟨hsm, hends⟩ := isSmoothUpToBoundary_and_hasExponentialEnds A h hK hu
  exact memberSign_eq_one_or_of_bijective hI hF hS hp hp' hc hu
    (isDecayingSection_rep hc hsm hends hξ) hξ
    (bijective_fderiv_equation_of_isRegularMember h hK hp hp' hu hreg
      (fun _ _ _ _ _ _ hc _ hξ hs =>
        (finrank_ker_of_surjective h hK hp hp' hu hc hξ hs hμ).imp id Nat.cast_eq_zero.1) hc hξ)

end FloerAnalysis.Continuation
