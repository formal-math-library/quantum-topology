/-
Tests for the Weil–Petersson form of Teichmüller space.
-/
import Canon.Lemmas.FurtherNotions.WeilPetersson.ExchangeForm
import Canon.Lemmas.FurtherNotions.WeilPetersson.FormUnique
import Canon.Lemmas.FurtherNotions.WeilPetersson.LengthTwist
import Canon.Lemmas.FurtherNotions.WeilPetersson.TorusForm
import Canon.FurtherNotions.WeilPetersson.Form
import Canon.FurtherNotions.WeilPetersson.Sanity

/-!
# Tests for the Weil–Petersson form of Teichmüller space

On a surface with punctures the form exists and is unique.  In the lambda lengths of an ideal
triangulation it is four times the exchange two-form, and in lengths and twists it is `-2` times
`∑ dℓᵢ ∧ dτᵢ` (Wolpert's theorem).  It is alternating, it pulls back along differentiable maps, and
it changes its sign with the orientation.  On the once-punctured torus it is not zero; a constant
map pulls it back to zero.
-/

namespace FurtherNotions.WeilPetersson.FormSanity

open UpperHalfPlane Teichmuller

section

variable {S : Type*} [TopologicalSpace S] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {X : V → FiniteAreaSpace S} {y : V} {o : Set (OpenPartialHomeomorph S ℂ)} {ω : V → V → ℝ}

/-- The form is alternating. -/
theorem isForm_swap (h : IsForm o X y ω) (v w : V) : ω w v = -ω v w := by
  obtain ⟨-, p, -, ψ, -, -, -, hω⟩ := h
  rw [hω, hω, ← Sanity.conj_coMetric, Complex.conj_im]

/-- The surface must be oriented: the empty set of charts gives no form. -/
theorem not_isForm_empty [Nonempty S] : ¬ IsForm ∅ X y ω := fun h => by
  obtain ⟨e, he, -⟩ := h.1.1 (Classical.arbitrary S)
  exact he

/-- A constant map pulls the form back to zero. -/
theorem isForm_const (ho : FurtherTheory.IsOrientedAtlas o) {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p)
    (hop : ∀ e ∈ o, ∀ z : ℍ, p z ∈ e.source → IsOrientationPreservingAt (e ∘ p ∘ ofComplex) z) :
    IsForm o (fun _ => FiniteAreaSpace.mk p hp) y 0 :=
  ⟨ho, p, hp, fun _ => 0, rfl, hop, fun _ => Sanity.isDual_const _, fun _ _ => by
    simp [coMetric, petersson]⟩

/-- The form changes its sign with the orientation of the surface. -/
theorem isForm_neg (h : IsForm o X y ω) :
    IsForm ((·.transHomeomorph Complex.conjCLE.toHomeomorph) '' o) X y fun v w => -ω v w :=
  h.neg

/-- The form pulls back along differentiable maps. -/
theorem isForm_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] {f : U → V}
    {f' : U →L[ℝ] V} {u : U} (hf : HasFDerivAt f f' u)
    (hX : ∀ c, DifferentiableAt ℝ (fun y => FiniteAreaSpace.lengthFunction c (X y)) (f u))
    (h : IsForm o X (f u) ω) : IsForm o (X ∘ f) u fun v w => ω (f' v) (f' w) :=
  h.comp hf hX

end

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- On a surface with punctures there is at most one form. -/
theorem isForm_unique {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : V → FiniteAreaSpace S} {y : V} {o : Set (OpenPartialHomeomorph S ℂ)} {ω ω' : V → V → ℝ}
    (hS : Surface.IsPuncturedSurface ι g n) (h : IsForm o X y ω) (h' : IsForm o X y ω') : ω = ω' :=
  h.unique hS h'

variable {F E : Type*} [Fintype F] [Fintype E]

/-- **In lambda lengths** the form is four times the exchange two-form of an ideal triangulation. -/
theorem isForm_iff_eq_lambdaTwoForm [DecidableEq E] (hS : Surface.IsPuncturedSurface ι g n)
    (T : Surface.IdealTriangulation S F E) {X : (E → ℝ) → FiniteAreaSpace S}
    (hX : ∀ x : DecoratedSpace ι, X (fun e => x.pennerCoordinate (T.edgeSet e)) = x.forget)
    {y : E → ℝ} (hy : ∀ e, 0 < y e) {ω : (E → ℝ) → (E → ℝ) → ℝ} :
    IsForm (FurtherTheory.positiveCharts T) X y ω ↔ ω = fun v w => 4 * lambdaTwoForm T y v w := by
  have h := isForm_lambdaTwoForm hS T one_pos (X := X)
    (fun x => by simpa [DecoratedSpace.pennerCoordinate] using hX x) hy
  exact ⟨fun h' => h'.unique hS h, fun e => e ▸ h⟩

/-- **Wolpert's theorem**: in the lengths and twists of a pants decomposition, both as lengths, the
form is `-2 ∑ dℓᵢ ∧ dτᵢ`. -/
theorem isForm_iff_eq_weilPeterssonPullback {κ V : Type*} [Fintype κ] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    {c aR aL : κ → C(Circle, S)} (hc : IsPantsSystem c) {τ : κ → FiniteAreaSpace S → ℝ}
    (hτ : ∀ i, IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i)) {X : V → FiniteAreaSpace S}
    {y : V} (hX : ∀ c, DifferentiableAt ℝ (fun u => FiniteAreaSpace.lengthFunction c (X u)) y)
    {ω : V → V → ℝ} : IsForm (FurtherTheory.positiveCharts T) X y ω ↔
      ω = fun v w =>
        -2 * weilPeterssonPullback c (fun i => twistLength (c i) (τ i)) X y v w :=
  ⟨fun h => h.unique hS (isForm_weilPeterssonPullback hS T hc hτ hX),
    fun e => e ▸ isForm_weilPeterssonPullback hS T hc hτ hX⟩

/-- On the once-punctured torus the form is not zero. -/
theorem exists_isForm_puncturedTorus :
    ∃ (X : (Fin 3 → ℝ) → FiniteAreaSpace Surface.puncturedTorus)
      (ω : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ),
      IsForm (FurtherTheory.positiveCharts Surface.IdealTriangulation.puncturedTorus) X 1 ω ∧
        ω (Pi.single 0 1) (Pi.single 1 1) = 8 := by
  obtain ⟨X, p, hp, ψ, -, ho, hpX, hop, hψ, h⟩ := exists_dual_puncturedTorus
  exact ⟨X, _, ⟨ho, p, hp, ψ, hpX, hop, hψ, fun _ _ => rfl⟩, h⟩

end FurtherNotions.WeilPetersson.FormSanity
