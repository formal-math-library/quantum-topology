/-
Tests for the pairing of states along a seam.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing.Sanity
import Canon.FieldTheory.BVBFV.SeamPairing.Sanity
import Canon.Lemmas.SharedLemmasB.BVBFV.SeamContraction
import Canon.Lemmas.FieldTheory.BVBFV.PointIntegral
import Canon.Lemmas.FieldTheory.BVBFV.SeriesSeamPairing.Divisions
import Canon.Lemmas.Manifold.Integral.Shell
import Canon.Lemmas.FieldTheoryResults.BVBFV.FinitePoints

/-!
# Tests for the pairing of states along a seam

The states of two pieces have exactly one pairing along a seam `Σ`, for all interactions and gauge
fixings.  It does not depend on what they are on the composite fields of the seam.  On a seam of
positive dimension and without interaction it is the pairing of abelian BF theory.  The states of
two segments have as pairing the state of the glued segment, with `-i/ħ` for its propagator.

The Gaussian integral over the fields on the seam has the moments of the weight
`exp ((i/ħ) (-1) ^ (d - 1) ∫_Σ 𝔹 𝔸)`: for closed or other forms `θ` and `η` on `Σ` the pairing of
`(∫_Σ 𝔹 θ) ^ k` and `(∫_Σ 𝔸 η) ^ k` is `k! (-i ħ ∫_Σ η θ) ^ k`.  On two annuli glued along a circle
of length one it is `k! (i ħ) ^ k` for `θ = dx` and `η = 1`.
-/

noncomputable section

namespace BVBFV.SeriesSeamPairingSanity

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV QuantisationTheory.BVBFV SharedLemmasB SeamPairingSanity

set_option maxSynthPendingDepth 3

theorem exists_left {α β : Type*} {r : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ r l m) {y : β} (hy : y ∈ m) : ∃ x, r x y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hy
  exact ⟨_, h.get (i := i) (by rw [h.length_eq]; exact hi) hi⟩

/-! ### The states of two pieces -/

section States

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι : Type} [Fintype ι]

/-- **The pairing is unique.** -/
theorem isSeriesSeamPairing_unique {ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {Ψ Ψ' : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ) (h' : IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ') : Ψ = Ψ' :=
  h.eq h'

variable {gf₁ : GaugeFixing M₁} {gf₂ : GaugeFixing M₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)

/-- For the states of two pieces the pairing is the one defined with divisions of lists. -/
theorem isSeriesSeamPairing_iff_isCompositeSeamPairing (V₁ : Interaction n M₁.M ι)
    (V₂ : Interaction n M₂.M ι) {Ψ : List (gluedVariables c₂ c₁ G ι).Point → StateRing} :
    IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
        (feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
        (feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) Ψ ↔
      IsCompositeSeamPairing G
        (feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
        (feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) Ψ :=
  isSeriesSeamPairing_iff (seamContractible_feynmanState G c₂ c₁ V₂ V₁)
    (feynmanState_gaugeData_mem_formalFunctionals c₂ V₂
      (feynmanStateConverges_gaugeData M₂ V₂ _ c₂))
    (feynmanState_gaugeData_mem_formalFunctionals c₁ V₁
      (feynmanStateConverges_gaugeData M₁ V₁ _ c₁))

/-- **The states of two pieces have exactly one pairing**, for all interactions and gauge
fixings. -/
theorem existsUnique_isSeriesSeamPairing (V₁ : Interaction n M₁.M ι) (V₂ : Interaction n M₂.M ι) :
    ∃! Ψ, IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G
      (feynmanState V₂ c₂.gaugeData M₂.orientation M₂.boundaryOrientation)
      (feynmanState V₁ c₁.gaugeData M₁.orientation M₁.boundaryOrientation) Ψ := by
  obtain ⟨F, hF⟩ := exists_isCompositeSeamPairing_feynmanState G c₂ c₁ V₂ V₁
  have h := (isSeriesSeamPairing_iff_isCompositeSeamPairing c₁ c₂ V₁ V₂).2 hF
  exact ⟨F, h, fun _ h' => h'.eq h⟩

/-- **The pairing is that of abelian BF theory:** for one component and a seam of positive dimension
its value at a number `ħ` is the pairing of the values of both functionals. -/
theorem hbarValue_isSeriesSeamPairing {ħ : ℝ} (hħ : ħ ≠ 0) (hn : 1 ≤ n)
    {F₂ : List (c₂.gaugeData.variables Unit).Point → StateRing}
    {F₁ : List (c₁.gaugeData.variables Unit).Point → StateRing} (h : SeamContractible G F₂ F₁)
    (h₂ : F₂ ∈ formalFunctions (c₂.gaugeData.variables Unit) StateRing)
    (h₁ : F₁ ∈ formalFunctions (c₁.gaugeData.variables Unit) StateRing)
    {f₂ : List (stateFields M₂).Point → ℂ} {f₁ : List (stateFields M₁).Point → ℂ}
    (h₂' : f₂ ∈ formalFunctions (stateFields M₂) ℂ) (h₁' : f₁ ∈ formalFunctions (stateFields M₁) ℂ)
    (hf₂ : IsValueAt hħ F₂ f₂) (hf₁ : IsValueAt hħ F₁ f₁)
    {F : List (gluedVariables c₂ c₁ G Unit).Point → StateRing} {f : List (gluedFields G).Point → ℂ}
    (hf : IsSeamPairing G ħ f₂ f₁ f)
    (hF : IsSeriesSeamPairing (deg₁ := c₁.gaugeData.deg) (deg₂ := c₂.gaugeData.deg) G F₂ F₁ F)
    {l : List (gluedVariables c₂ c₁ G Unit).Point} (hl : ∀ x ∈ l, IsPlain x.1) :
    hbarValue hħ (F l) = f (l.map (gluedField G c₂ c₁)) :=
  hbarValue_eq_of_isSeamPairing hħ hn h h₂' h₁' hf₂ hf₁ hf
    ((isSeriesSeamPairing_iff h h₂ h₁).1 hF) hl

variable {ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

omit [Fintype ι] in
theorem isPrincipalOn_of_isOuterVariable
    {x : (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point} :
    (∀ {v}, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inl v) →
      IsPrincipalOn G.seam₁ v) ∧
    ∀ {v}, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inr v) →
      IsPrincipalOn G.seam₂ v := by
  refine ⟨fun {v} h => ?_, fun {v} h => ?_⟩ <;> obtain ⟨_ | _, _⟩ := v
  · trivial
  · exact Or.inr h.1
  · trivial
  · exact Or.inr h.1

omit [Fintype ι] in
theorem isSeamKernel_congr {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ} {j : G.S → P.N}
    {inA : Bool} {f f' : List (compositeSpace n P.N ι ρ P.aPart deg).Point → StateRing}
    {a : List (compositeSpace n P.N ι ρ P.aPart deg).Point}
    {κ : ∀ k, (Fin k → ι) → (Fin k → Fin (n + 1)) → ℕ → ℤ → SeamForm G k}
    (h : ∀ l, (∀ x ∈ l, IsPrincipalOn j x) → f l = f' l) (ha : ∀ x ∈ a, IsPrincipalOn j x)
    (hκ : IsSeamKernel G j inA f a κ) : IsSeamKernel G j inA f' a κ := fun k i p K e =>
  ⟨(hκ k i p K e).1, fun β hβ => ⟨((hκ k i p K e).2 β hβ).1, by
    rw [← h _ fun x hx => (List.mem_append.1 hx).elim (fun hx => ?_) (ha x)]
    · exact ((hκ k i p K e).2 β hβ).2
    · obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      exact Or.inl rfl⟩⟩

/-- **Gluing does not see the composite fields of the seam:** functionals that agree wherever the
fields of several letters vanish on the seam have the same pairings. -/
theorem isSeriesSeamPairing_congr
    {Ψ₂ Ψ₂' : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ Ψ₁' : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    (h₂ : ∀ l, (∀ x ∈ l, IsPrincipalOn G.seam₁ x) → Ψ₂ l = Ψ₂' l)
    (h₁ : ∀ l, (∀ x ∈ l, IsPrincipalOn G.seam₂ x) → Ψ₁ l = Ψ₁' l)
    {Ψ : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ Ψ) : IsSeriesSeamPairing G Ψ₂' Ψ₁' Ψ := by
  refine ⟨h.1, fun l a c hl => ?_⟩
  obtain ⟨κ₂, κ₁, hκ₂, hκ₁, hw⟩ := h.2 l a c hl
  refine ⟨κ₂, κ₁, isSeamKernel_congr h₂ (fun x hx => ?_) hκ₂,
    isSeamKernel_congr h₁ (fun x hx => ?_) hκ₁, hw⟩
  · obtain ⟨y, hy⟩ := exists_left hl (y := Sum.inl x) (by simp [hx])
    exact isPrincipalOn_of_isOuterVariable.1 hy
  · obtain ⟨y, hy⟩ := exists_left hl (y := Sum.inr x) (by simp [hx])
    exact isPrincipalOn_of_isOuterVariable.2 hy

end States

open IntervalModel PolarisedManifoldSanity BoundaryGluingSanity GluedStateSanity in
/-- **Example:** the pairing of the states of two segments without interaction is on one `𝔸`-field
and one `𝔹`-field `-i/ħ` times the product of their values at the left and at the right end. -/
theorem isSeriesSeamPairing_segments {F : List Glued → StateRing}
    (hF : IsSeriesSeamPairing (deg₁ := bases.gaugeData.deg) (deg₂ := bases.gaugeData.deg) segGluing
      (QuantisationTheory.BVBFV.SegmentGluing.segmentState bases)
      (QuantisationTheory.BVBFV.SegmentGluing.segmentState bases) F)
    (α : sideForms 0 (interval (gluedPart seg seg)).N (gluedPart seg seg) 0)
    (β : sideForms 0 (interval (gluedPart seg seg)).N (gluedPart seg seg)ᶜ 0) :
    PowerSeries.coeff 0 (F [⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), α⟩,
        ⟨Sum.inr (false, ⟨[()], List.cons_ne_nil _ _⟩, 0), β⟩]) =
      hbarMonomial (-Complex.I * ((α.1 (Sum.inl 0 : Ends) ![] : ℂ) *
        (β.1 (Sum.inr 0 : Ends) ![] : ℂ))) (-1) :=
  pairing_segments ((isSeriesSeamPairing_iff_isCompositeSeamPairing bases bases _ _).1 hF) α β

/-! ### Powers of integrals over the seam -/

section Moments

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {k r q : ℕ}
  {P : PolarisedManifold n} {ρ : Type} {deg : ρ → ℕ}

variable (G) in
/-- The integral `∫_Σ β ∧ θ` over the seam `Σ`, which is oriented as a part of `∂M₁`. -/
def seamIntegral {p : ℕ} (β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin p]→L[ℝ] ℝ)
    (θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡 n) (-G.seamOrientation) (Manifold.wedgeForms β θ)

variable (G) in
/-- The function `∫_Σ β ∧ θ` of a field `β` on the seam `Σ`. -/
def fieldIntegral (j : G.S → P.N) (inA : Bool)
    (θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ) :
    (compositeSpace n P.N Unit ρ P.aPart deg).Point → ℝ
  | ⟨Sum.inr (b, ⟨[_], _⟩, p), β⟩ =>
      let β' : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) p := β
      if b = inA then seamIntegral G (Manifold.pullback (𝓡 n) (𝓡 n) j β'.1) θ else 0
  | _ => 0

variable (G) in
/-- The `k`-th power of this function times the series `s`. -/
def integralPower (j : G.S → P.N) (inA : Bool)
    (θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ) (k : ℕ) (s : StateRing)
    (l : List (compositeSpace n P.N Unit ρ P.aPart deg).Point) : StateRing :=
  if l.length = k then ((k.factorial * (l.map (fieldIntegral G j inA θ)).prod : ℝ) : ℂ) • s else 0

/-- The product of copies of `θ` at `k` points of the seam, times `z`. -/
def copies (z : ℂ) (k : ℕ) (θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ) :
    SeamForm G k :=
  ⟨∑ _b : Fin k, r, fun y => z • Complex.ofRealCLM.compContinuousAlternatingMap
    (wedgeForm (∑ _b : Fin k, r) (fieldFactors (fun _ : Fin k => θ) y))⟩

variable {θ : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin r]→L[ℝ] ℝ}
  {η : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ}

theorem re_copies (z : ℂ) (y : Fin k → G.S) :
    Complex.reCLM.compContinuousAlternatingMap ((copies z k θ).2 y) =
      z.re • wedgeForm (∑ _b : Fin k, r) (fieldFactors (fun _ : Fin k => θ) y) :=
  ContinuousAlternatingMap.ext fun w => by
    show (z * ((_ : ℝ) : ℂ)).re = _
    rw [Complex.re_mul_ofReal]
    rfl

theorem im_copies (z : ℂ) (y : Fin k → G.S) :
    Complex.imCLM.compContinuousAlternatingMap ((copies z k θ).2 y) =
      z.im • wedgeForm (∑ _b : Fin k, r) (fieldFactors (fun _ : Fin k => θ) y) :=
  ContinuousAlternatingMap.ext fun w => by
    show (z * ((_ : ℝ) : ℂ)).im = _
    rw [Complex.im_mul_ofReal]
    rfl

theorem degreeSum_copies (y : Fin k → G.S) :
    degreeSum (fieldFactors (fun _ : Fin k => θ) y) = ∑ _b : Fin k, r :=
  degreeSum_ofFn _

theorem value_copies (z : ℂ) (l : List (HomForm (PowerVector n k))) (y : Fin k → G.S) {N : ℕ}
    (w : Fin N → PowerVector n k) : (copies z k θ).value l y w =
      z * (wedgeValue (l ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ) := by
  have h : ∀ {a : PowerVector n k [⋀^Fin (∑ _b : Fin k, r)]→L[ℝ] ℝ} (c : ℝ),
      a = c • wedgeForm _ (fieldFactors (fun _ : Fin k => θ) y) →
        wedgeValue (l ++ [⟨∑ _b : Fin k, r, a⟩]) w =
          c * wedgeValue (l ++ fieldFactors (fun _ : Fin k => θ) y) w := by
    rintro _ c rfl
    rw [wedgeValue_smul, wedgeValue_append_wedgeForm _ (degreeSum_copies y)]
  refine (congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * b) (h _ (re_copies z y))
    (h _ (im_copies z y))).trans ?_
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast
  ring

theorem mulValue_copies (z z' : ℂ) (y : Fin k → G.S) {N : ℕ} (w : Fin N → PowerVector n k) :
    (copies z k θ).mulValue (copies z' k η) y w = z * z' * (wedgeValue
      (fieldFactors (fun _ : Fin k => θ) y ++ fieldFactors (fun _ : Fin k => η) y) w : ℂ) := by
  have h : ∀ {a : PowerVector n k [⋀^Fin (∑ _b : Fin k, r)]→L[ℝ] ℝ} (c : ℝ),
      a = c • wedgeForm _ (fieldFactors (fun _ : Fin k => θ) y) →
        (copies z' k η).value [⟨∑ _b : Fin k, r, a⟩] y w = c * (z' * (wedgeValue
          (fieldFactors (fun _ : Fin k => θ) y ++ fieldFactors (fun _ : Fin k => η) y) w : ℂ)) := by
    rintro _ c rfl
    rw [value_copies]
    have h1 := wedgeValue_smul [] (fieldFactors (fun _ : Fin k => η) y) c
      (wedgeForm (∑ _b : Fin k, r) (fieldFactors (fun _ : Fin k => θ) y)) w
    have h2 := wedgeValue_wedgeForm_cons (fieldFactors (fun _ : Fin k => θ) y)
      (fieldFactors (fun _ : Fin k => η) y) (degreeSum_copies y) w
    simp only [List.nil_append] at h1
    rw [List.singleton_append, h1, h2]
    push_cast
    ring
  refine (congrArg₂ (fun a b : ℂ => a + Complex.I * b) (h _ (re_copies z y))
    (h _ (im_copies z y))).trans ?_
  conv_rhs => rw [← Complex.re_add_im z]
  ring

theorem copies_smul (z : ℂ) (y : Fin k → G.S) (c : Fin k → ℝ)
    (w : Fin (∑ _b : Fin k, r) → PowerVector n k) :
    (copies z k θ).2 y (fun b a => c a • w b a) = (∏ a, c a ^ r) • (copies z k θ).2 y w := by
  have h := wedgeValue_fieldFactors_scale (fun _ : Fin k => θ) y c w
  rw [← wedgeForm_apply, ← wedgeForm_apply] at h
  show z * ((wedgeForm (∑ _b : Fin k, r) (fieldFactors (fun _ : Fin k => θ) y)
    (fun b a => c a • w b a) : ℝ) : ℂ) = (∏ a, c a ^ r) • (z * ((wedgeForm (∑ _b : Fin k, r)
      (fieldFactors (fun _ : Fin k => θ) y) w : ℝ) : ℂ))
  rw [h, Complex.real_smul]
  push_cast
  ring

/-- The product of fields and of copies of `θ` at the same points is integrable. -/
theorem isConfigurationIntegrable_copies (hθ : Manifold.IsSmoothForm (𝓡 n) θ) {p : Fin k → ℕ}
    {β : ∀ b, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (p b)]→L[ℝ] ℝ}
    (hβ : ∀ b, Manifold.IsSmoothForm (𝓡 n) (β b)) :
    IsConfigurationIntegrable M.orientation (-G.seamOrientation) (seamIntegrand G fun y w =>
      (wedgeValue (fieldFactors β y ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ)) := by
  let F : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ := fun y w =>
    (wedgeValue (fieldFactors β y ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ)
  refine isConfigurationIntegrable_bulk (F := F) M.orientation ?_
  have h := isConfigurationIntegrable_wedgeValue (-G.seamOrientation)
    ((List.ofFn fun b => ⟨p b, pointForm b (β b)⟩) ++ List.ofFn fun b => ⟨r, pointForm b θ⟩)
    fun a ha => (List.mem_append.1 ha).elim
      (fun ha => by obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha; exact isLogForm_pointForm b (hβ b))
      fun ha => by obtain ⟨b, rfl⟩ := List.mem_ofFn.1 ha; exact isLogForm_pointForm b hθ
  simp only [List.map_append, List.map_ofFn] at h
  exact h

/-- On a seam of points at most one field has such an integral. -/
theorem integral_copies_of_dim_zero {M₁ M₂ M : PolarisedManifold 0} {G : BoundaryGluing M₂ M₁ M}
    (hk : k ≤ 1) (θ : (s : G.S) → TangentSpace (𝓡 0) s [⋀^Fin r]→L[ℝ] ℝ) {p : Fin k → ℕ}
    (hp : ∀ b, p b + r = 0) (β : ∀ b, (s : G.S) → TangentSpace (𝓡 0) s [⋀^Fin (p b)]→L[ℝ] ℝ) :
    configurationIntegral M.orientation (-G.seamOrientation) (seamIntegrand G fun y w =>
      (wedgeValue (fieldFactors β y ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ)) =
        ((∏ b, seamIntegral G (β b) θ : ℝ) : ℂ) := by
  classical
  have : Finite G.S := finite_of_dim_zero rfl
  have : Fintype G.S := Fintype.ofFinite _
  rw [configurationIntegral_eq_sum_injective]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [Fintype.sum_unique, if_pos (Function.injective_of_subsingleton _)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Complex.ofReal_one, one_mul]
    exact (congrArg Complex.ofReal (wedgeValue_nil_no_vectors _)).trans Complex.ofReal_one
  · obtain rfl : r = 0 := (Nat.add_eq_zero_iff.1 (hp 0)).2
    obtain rfl : p = fun _ => 0 := funext hp
    rw [← (Equiv.funUnique (Fin 1) G.S).symm.sum_comp, Fin.prod_univ_one, seamIntegral,
      Manifold.integral_eq_sum_of_dim_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [if_pos (Function.injective_of_subsingleton _), Fin.prod_univ_one, Complex.ofReal_mul]
    refine congrArg₂ (fun a b : ℝ => (a * b : ℂ)) ?_ ?_
    · exact congrArg _ (funext fun a => (Fin.cast finrank_euclideanSpace_fin a : Fin 0).elim0)
    · refine (wedgeValue_cons_scalar _ _ _).trans ?_
      refine (congrArg (_ * ·) ((wedgeValue_cons_scalar _ _ _).trans
        (congrArg (_ * ·) (wedgeValue_nil_no_vectors _)))).trans ?_
      refine Eq.trans ?_ (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).symm
      rw [mul_one]
      exact congrArg₂ (fun a b => β 0 s a * θ s b) (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- **The integral of fields and of copies of `θ` at the same points** is the product of the
integrals over the seam, up to the sign of gathering the forms by their points. -/
theorem integral_copies (hn : 1 ≤ n ∨ k ≤ 1) (hθ : Manifold.IsSmoothForm (𝓡 n) θ) {p : Fin k → ℕ}
    (hp : ∀ b, p b + r = n) {β : ∀ b, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (p b)]→L[ℝ] ℝ}
    (hβ : ∀ b, Manifold.IsSmoothForm (𝓡 n) (β b)) :
    configurationIntegral M.orientation (-G.seamOrientation) (seamIntegrand G fun y w =>
      (wedgeValue (fieldFactors β y ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ)) =
        (-1) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), r * p a') *
          ((∏ b, seamIntegral G (β b) θ : ℝ) : ℂ) := by
  obtain rfl | hn' := Nat.eq_zero_or_pos n
  · have hk : k ≤ 1 := by omega
    rw [integral_copies_of_dim_zero hk θ hp β, Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
      fun a' ha' => absurd (Finset.mem_filter.1 ha').2 (by omega), pow_zero, one_mul]
  let F : (Fin k → G.S) → (Fin (0 * (n + 1) + k * n) → PowerVector n k) → ℂ := fun y w =>
    (wedgeValue (fieldFactors β y ++ fieldFactors (fun _ : Fin k => θ) y) w : ℂ)
  refine (configurationIntegral_bulk M.orientation (-G.seamOrientation) F).trans
    ((configurationIntegral_fieldFactors hn' (-G.seamOrientation) p (fun _ => r)
      (fun b => (Nat.add_comm _ _).trans (hp b))
      (fun b => ⟨β b, hβ b, fun _ h => (h trivial).elim⟩)
      fun _ => ⟨θ, hθ, fun _ h => (h trivial).elim⟩).trans ?_)
  have hcomm : ∀ b, (formPairing (-G.seamOrientation) θ (β b) : ℂ) = (-1) ^ (r * p b) *
      (seamIntegral G (β b) θ : ℂ) := fun b => by
      rw [RegularPrimitive.formPairing_comm]
      push_cast
      rfl
  have hsq : (-1 : ℂ) ^ (∑ b, r * p b) * (-1) ^ (∑ b, r * p b) = 1 := by
    rw [← mul_pow]; norm_num
  simp only [hcomm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [pow_add, mul_comm ((-1 : ℂ) ^ (∑ b, r * p b)), mul_assoc, ← mul_assoc _ _ (∏ b, _), hsq,
    one_mul, Complex.ofReal_prod]

/-- The zero form is integrable, with integral zero. -/
theorem integral_zero_form {F : (Fin 0 → M.M) → (Fin k → G.S) →
    (Fin (0 * (n + 1) + k * n) → ConfigurationVector n 0 k) → ℂ} (h : F = fun _ _ _ => 0) :
    IsConfigurationIntegrable M.orientation (-G.seamOrientation) F ∧
      configurationIntegral M.orientation (-G.seamOrientation) F = 0 := by
  subst h
  exact ⟨Supplements.isConfigurationIntegrable_zero, Supplements.configurationIntegral_zero⟩

variable (n) in
/-- The coefficient of the kernel of a power at one order and for one choice of degrees. -/
def powerCoeff (k r : ℕ) (s : StateRing) {k' : ℕ} (p : Fin k' → Fin (n + 1)) (K : ℕ) (e : ℤ) : ℂ :=
  if k' = k ∧ ∀ b, (p b : ℕ) + r = n then
    (-1) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), r * (p a' : ℕ)) *
      (k.factorial * (PowerSeries.coeff K s).coeff e) else 0

theorem isSeamKernel_integralPower (hn : 1 ≤ n ∨ k ≤ 1) {j : G.S → P.N}
    (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (inA : Bool) (hθ : Manifold.IsSmoothForm (𝓡 n) θ)
    (s : StateRing) {a : List (compositeSpace n P.N Unit ρ P.aPart deg).Point}
    (ha : ∀ x ∈ a, fieldIntegral G j inA θ x = 0) :
    IsSeamKernel G j inA (integralPower G j inA θ k s) a
      fun k' _ p K e => copies (powerCoeff n k r (if a.length = 0 then s else 0) p K e) k' θ := by
  intro k' i p K e
  set s' : StateRing := if a.length = 0 then s else 0 with hs'
  have hz : ¬ (k' = k ∧ ∀ b, (p b : ℕ) + r = n) → powerCoeff n k r s' p K e = 0 := fun h => if_neg h
  refine ⟨fun y c w => ?_, fun β _ => ?_⟩
  · by_cases h : k' = k ∧ ∀ b, (p b : ℕ) + r = n
    · have hp : ∀ b, n - (p b : ℕ) = r := fun b => by have := h.2 b; omega
      simp only [hp]
      exact copies_smul _ y c w
    · have h0 : ∀ v, (copies (powerCoeff n k r s' p K e) k' θ).2 y v = 0 := fun v => by
        show powerCoeff n k r s' p K e * _ = 0
        rw [hz h, zero_mul]
      exact (h0 _).trans ((congrArg _ (h0 w)).trans (smul_zero _)).symm
  · have hF : seamIntegrand G (fun y => (copies (powerCoeff n k r s' p K e) k' θ).value
        (fieldFactors (fun b => Manifold.pullback (𝓡 n) (𝓡 n) j (β b).1) y) y) = fun x y w =>
          powerCoeff n k r s' p K e * seamIntegrand G (fun y w => (wedgeValue (fieldFactors
            (fun b => Manifold.pullback (𝓡 n) (𝓡 n) j (β b).1) y ++ fieldFactors (fun _ => θ) y) w :
              ℂ)) x y w :=
      funext fun x => funext fun y => funext fun w => value_copies _ _ _ _
    have hval : integralPower (deg := deg) G j inA θ k s (List.ofFn (fun r =>
          ⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩) ++ a) =
        if k' = k then ((k.factorial * ∏ b, seamIntegral G (Manifold.pullback (𝓡 n) (𝓡 n) j
          (β b).1) θ : ℝ) : ℂ) • s' else 0 := by
      rcases a with _ | ⟨x, a⟩
      · rw [List.append_nil, integralPower, List.length_ofFn, List.map_ofFn, List.prod_ofFn, hs',
          if_pos List.length_nil]
        refine if_congr Iff.rfl (congrArg (fun x : ℝ => (x : ℂ) • s)
          (congrArg _ (Finset.prod_congr rfl fun b _ => ?_))) rfl
        exact if_pos rfl
      · have h0 : ((List.ofFn (fun r => (⟨Sum.inr (inA, ⟨[i r], List.cons_ne_nil _ _⟩, p r), β r⟩ :
            (compositeSpace n P.N Unit ρ P.aPart deg).Point)) ++ x :: a).map
              (fieldIntegral G j inA θ)).prod = 0 :=
          List.prod_eq_zero (List.mem_map.2 ⟨x, by simp, ha x (by simp)⟩)
        rw [integralPower, h0, mul_zero, Complex.ofReal_zero, zero_smul, ite_self, hs',
          if_neg (by simp : ¬ (x :: a).length = 0), smul_zero, ite_self]
    by_cases h : k' = k ∧ ∀ b, (p b : ℕ) + r = n
    · obtain ⟨rfl, hp⟩ := h
      have hβ := fun b => (β b).2.1.pullback hj
      have h2 := integral_copies (G := G) hn hθ hp hβ
      refine ⟨(congrArg _ hF).mpr ((isConfigurationIntegrable_copies hθ hβ).mul_left _), ?_⟩
      refine Eq.trans ?_ ((congrArg _ hF).trans ((configurationIntegral_mul_left _ _ _ _).trans
        (congrArg (_ * ·) h2))).symm
      have hs : (-1 : ℂ) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), r * (p a' : ℕ)) *
          (-1) ^ (∑ a, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), r * (p a' : ℕ)) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hval, if_pos rfl, PowerSeries.coeff_smul, powerCoeff, if_pos ⟨rfl, hp⟩]
      show _ * (PowerSeries.coeff K s').coeff e = _
      rw [Complex.ofReal_mul]
      linear_combination (-(k'.factorial * (PowerSeries.coeff K s').coeff e * ((∏ b, seamIntegral G
        (Manifold.pullback (𝓡 n) (𝓡 n) j (β b).1) θ : ℝ) : ℂ))) * hs
    · have h0 : seamIntegrand G (fun y => (copies (powerCoeff n k r s' p K e) k' θ).value
          (fieldFactors (fun b => Manifold.pullback (𝓡 n) (𝓡 n) j (β b).1) y) y) =
            fun _ _ _ => 0 :=
        hF.trans (funext fun _ => funext fun _ => funext fun _ => by rw [hz h, zero_mul])
      refine ⟨(integral_zero_form h0).1, Eq.trans ?_ (integral_zero_form h0).2.symm⟩
      rw [hval]
      split_ifs with hk
      · obtain ⟨b, hb⟩ := not_forall.1 fun h' => h ⟨hk, h'⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ b), mul_zero, Complex.ofReal_zero, zero_smul]
        · rfl
        · rw [seamIntegral, Manifold.integral,
            dif_neg (by rw [finrank_euclideanSpace_fin]; exact hb)]
      · rfl


/-- The coefficients of a product of two series. -/
theorem coeff_mul_eq_sum {s t : StateRing} {K : ℕ} {m : ℤ}
    (hm : ∀ K' ≤ K, ∀ e : ℤ, m < |e| → (PowerSeries.coeff K' s).coeff e = 0) (e : ℤ) :
    (PowerSeries.coeff K (s * t)).coeff e = ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m) m,
      (PowerSeries.coeff K₂ s).coeff e₂ * (PowerSeries.coeff (K - K₂) t).coeff (e - e₂) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => PowerSeries.coeff i s * PowerSeries.coeff j t, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun K₂ hK₂ => ?_
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp only [neg_add_eq_sub]
  refine Finsupp.sum_of_support_subset _ (fun e₂ he₂ => ?_) _ fun _ _ => zero_mul _
  rw [Finset.mem_Icc, ← abs_le]
  exact not_lt.1 fun h => Finsupp.mem_support_iff.1 he₂
    (hm K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK₂)) e₂ h)

/-- The powers of `ħ` in the first coefficients of a series are bounded. -/
theorem exists_bound (s : StateRing) (K : ℕ) :
    ∃ N : ℕ, ∀ K' ≤ K, ∀ e : ℤ, (N : ℤ) < |e| → (PowerSeries.coeff K' s).coeff e = 0 := by
  refine ⟨(Finset.range (K + 1)).sup fun K' => (PowerSeries.coeff K' s).coeff.support.sup
    Int.natAbs, fun K' hK' e he => ?_⟩
  by_contra h0
  have h1 := (Finset.le_sup (f := Int.natAbs) (Finsupp.mem_support_iff.2 h0)).trans
    (Finset.le_sup (f := fun K' => (PowerSeries.coeff K' s).coeff.support.sup Int.natAbs)
      (Finset.mem_range.2 (show K' < K + 1 by omega)))
  have h2 := Int.natCast_natAbs e
  omega

/-- The signs of Wick's rule for even fields, or for one field, with that of gathering the forms by
their points. -/
theorem wickSign_const {q₀ : Fin (n + 1)} (hrq : r + (q₀ : ℕ) = n)
    (hk : k ≤ 1 ∨ Even (n + 1 + (q₀ : ℕ))) :
    (((wickSign n (fun _ : Fin k => q₀) 0 : ℤˣ) : ℤ) : ℂ) *
        ((-1) ^ (∑ a : Fin k, ∑ _a' ∈ Finset.univ.filter (fun a' => a < a'), r * (q₀ : ℕ)) *
          ((-1) ^ (r * (q₀ : ℕ))) ^ k) = (-1) ^ k := by
  rw [← pow_mul, ← pow_add, ← Int.cast_negOnePow_natCast, ← Int.cast_negOnePow_natCast,
    ← Int.cast_mul, ← Units.val_mul, wickSign, ← Int.negOnePow_add]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) ((Int.negOnePow_eq_iff _ _).2 ?_)
  have hn2 : (n : ZMod 2) = r + ((q₀ : ℕ) : ZMod 2) := by rw [← Nat.cast_add, hrq]
  let T : ZMod 2 := ∑ a : Fin k, ((Finset.Ioi a).card : ZMod 2)
  have hT : T * (1 + r) = 0 := by
    rcases hk with hk | hk
    · refine mul_eq_zero_of_left (Finset.sum_eq_zero fun a _ => ?_) _
      have : Finset.Ioi a = ∅ := Finset.eq_empty_of_forall_notMem fun b hb => by
        have := Finset.mem_Ioi.1 hb
        omega
      rw [this, Finset.card_empty, Nat.cast_zero]
    · have h := ZMod.natCast_eq_zero_iff_even.2 hk
      push_cast at h
      rw [hn2] at h
      have : (1 + r : ZMod 2) = 0 := by
        linear_combination h - ((q₀ : ℕ) : ZMod 2) * (CharTwo.two_eq_zero : (2 : ZMod 2) = 0)
      rw [this, mul_zero]
  have hfil : ∀ a : Fin k, Finset.univ.filter (fun a' => a < a') = Finset.Ioi a := fun a => by
    ext b
    simp
  rw [even_iff_two_dvd]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
  push_cast
  simp only [hfil, Finset.sum_const, Finset.sum_add_distrib, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, ← Finset.sum_mul, hn2]
  change T * (1 + (r : ZMod 2)) = 0 at hT
  change (_ : ZMod 2) * _ + T * _ + (T * _ + _) - _ = 0
  revert hT
  generalize T = t
  generalize (r : ZMod 2) = x
  generalize ((q₀ : ℕ) : ZMod 2) = y
  generalize (k : ZMod 2) = z
  revert t x y z
  decide

variable {ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- The product of two powers, added over the form degrees. -/
theorem contractionIntegrand_copies (c c' : (Fin k → Fin (n + 1)) → ℂ) (e : ℤ) :
    contractionIntegrand G (fun p => copies (c p) k θ) (fun p => copies (c' p) k η) e =
      fun x y w => (∑ p, (((wickSign n p e : ℤˣ) : ℤ) : ℂ) * (c p * c' fun b => (p b).rev)) *
        seamIntegrand G (fun y w => (wedgeValue (fieldFactors (fun _ : Fin k => θ) y ++
          fieldFactors (fun _ : Fin k => η) y) w : ℂ)) x y w := by
  funext x y w
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mulValue_copies]
  refine (Units.smul_def _ _).trans ((zsmul_eq_mul _ _).trans (mul_assoc _ _ _).symm)

/-- **The moments of the Gaussian integral.** -/
theorem isSeamIntegral_moments (hn : 1 ≤ n ∨ k ≤ 1) (hrq : r + q = n)
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) (hη : Manifold.IsSmoothForm (𝓡 n) η)
    (hk : k ≤ 1 ∨ Even (n + 1 + q)) (s t : StateRing)
    {a : List (compositeSpace n M₂.N Unit ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N Unit ρ₁ M₁.aPart deg₁).Point}
    (ha : ∀ x ∈ a, fieldIntegral G G.seam₁ false θ x = 0)
    (hc : ∀ x ∈ c, fieldIntegral G G.seam₂ true η x = 0) :
    IsSeamIntegral G (integralPower G G.seam₁ false θ k s) (integralPower G G.seam₂ true η k t) a c
      (PowerSeries.C (hbarMonomial (k.factorial * (-Complex.I * seamIntegral G η θ) ^ k) k) *
          ((if a.length = 0 then s else 0) * if c.length = 0 then t else 0)) := by
  classical
  set s' : StateRing := if a.length = 0 then s else 0 with hs'
  set t' : StateRing := if c.length = 0 then t else 0 with ht'
  set d := GradedSpace.listDegree _ a with hd
  refine ⟨_, _, isSeamKernel_integralPower hn G.seam₁_spec.1 false hθ s ha,
    isSeamKernel_integralPower hn G.seam₂_spec.1 true hη t hc, fun k' i K₂ e₂ K₁ e₁ => ?_,
    fun K => ?_⟩
  · exact (congrArg _ (contractionIntegrand_copies _ _ _)).mpr
      ((isConfigurationIntegrable_copies hη fun _ => hθ).mul_left _)
  · obtain ⟨N, hN⟩ := exists_bound s' K
    refine ⟨max k N, fun k' i p K' hK' e he => ?_, fun e => ?_⟩
    · have h0 : powerCoeff n k r s' p K' e = 0 := by
        rw [powerCoeff]
        split_ifs with h
        · rw [hN K' hK' e (by omega), mul_zero, mul_zero]
        · rfl
      refine funext fun y => ContinuousAlternatingMap.ext fun w => ?_
      show powerCoeff n k r s' p K' e * _ = 0
      rw [h0, zero_mul]
    · have hF := fun k' K₂ e₂ K₁ e₁ => (congrArg (configurationIntegral M.orientation
        (-G.seamOrientation)) (contractionIntegrand_copies (θ := θ) (η := η)
          (fun p : Fin k' → Fin (n + 1) => powerCoeff n k r s' p K₂ e₂)
            (fun p => powerCoeff n k q t' p K₁ e₁) d)).trans
              (configurationIntegral_mul_left _ _ _ _)
      refine Eq.trans ?_ (Finset.sum_congr rfl fun k' _ => congrArg (_ * ·) (Finset.sum_congr rfl
        fun i _ => Finset.sum_congr rfl fun K₂ _ => Finset.sum_congr rfl fun e₂ _ =>
          hF k' K₂ e₂ (K - K₂) (e - e₂ - k'))).symm
      rw [Finset.sum_eq_single k (fun k' _ hk' => mul_eq_zero_of_right _ (Finset.sum_eq_zero
        fun i _ => Finset.sum_eq_zero fun K₂ _ => Finset.sum_eq_zero fun e₂ _ =>
          mul_eq_zero_of_left (Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
            (mul_eq_zero_of_left (if_neg fun h => hk' h.1) _)) _)) (fun h => absurd
              (Finset.mem_range.2 (by omega)) h), Finset.univ_unique, Finset.sum_singleton,
        integral_copies (G := G) hn hη (p := fun _ => r) (fun _ => hrq) (β := fun _ => θ) fun _ =>
          hθ]
      let q₀ : Fin (n + 1) := ⟨q, by omega⟩
      have hrev : (q₀.rev : ℕ) = r := by simp only [q₀, Fin.val_rev]; omega
      set σ : ℕ := ∑ a : Fin k, ∑ a' ∈ Finset.univ.filter (fun a' => a < a'), q * r with hσ
      have hσ2 : (-1 : ℂ) ^ σ * (-1) ^ σ = 1 := by rw [← mul_pow]; norm_num
      have hC : ∀ K₂ e₂ K₁ e₁, ∑ p : Fin k → Fin (n + 1), (((wickSign n p d : ℤˣ) : ℤ) : ℂ) *
          (powerCoeff n k r s' p K₂ e₂ * powerCoeff n k q t' (fun b => (p b).rev) K₁ e₁) =
            (((wickSign n (fun _ : Fin k => q₀) d : ℤˣ) : ℤ) : ℂ) * (k.factorial * k.factorial) *
              ((PowerSeries.coeff K₂ s').coeff e₂ * (PowerSeries.coeff K₁ t').coeff e₁) := by
        intro K₂ e₂ K₁ e₁
        refine (Finset.sum_eq_single (fun _ => q₀) (fun p _ hp => ?_)
          fun h => absurd (Finset.mem_univ _) h).trans ?_
        · refine mul_eq_zero_of_right _ (mul_eq_zero_of_left (if_neg fun h => hp (funext fun b =>
            Fin.ext ?_)) _)
          have := h.2 b
          show (p b : ℕ) = q
          omega
        · have h1 : powerCoeff n k r s' (fun _ : Fin k => q₀) K₂ e₂ =
              (-1) ^ σ * (k.factorial * (PowerSeries.coeff K₂ s').coeff e₂) := by
            rw [powerCoeff, if_pos ⟨rfl, fun _ => (Nat.add_comm _ _).trans hrq⟩, hσ]
            simp only [mul_comm q]
            rfl
          have h2 : powerCoeff n k q t' (fun _ : Fin k => q₀.rev) K₁ e₁ =
              (-1) ^ σ * (k.factorial * (PowerSeries.coeff K₁ t').coeff e₁) := by
            rw [powerCoeff, if_pos ⟨rfl, fun _ => by rw [hrev, hrq]⟩]
            simp only [hrev]
            rfl
          rw [h1, h2]
          linear_combination ((((wickSign n (fun _ : Fin k => q₀) d : ℤˣ) : ℤ) : ℂ) *
            (k.factorial * k.factorial) * ((PowerSeries.coeff K₂ s').coeff e₂ *
              (PowerSeries.coeff K₁ t').coeff e₁)) * hσ2
      have hcomm : (seamIntegral G θ η : ℂ) = (-1) ^ (r * q) * (seamIntegral G η θ : ℂ) := by
        refine (congrArg _ (RegularPrimitive.formPairing_comm (-G.seamOrientation))).trans ?_
        push_cast
        rfl
      set J : ℂ := (seamIntegral G η θ : ℂ)
      have hsum : ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-(max k N : ℕ) : ℤ) (max k N : ℕ),
          (PowerSeries.coeff K₂ s').coeff e₂ * (PowerSeries.coeff (K - K₂) t').coeff (e - e₂ - k) =
            (PowerSeries.coeff K (s' * t')).coeff (e - k) := by
        rw [coeff_mul_eq_sum (m := (max k N : ℕ)) fun K' hK' e he => hN K' hK' e (by omega)]
        simp only [sub_right_comm e]
      have hL : (PowerSeries.coeff K (PowerSeries.C (hbarMonomial (k.factorial *
          (-Complex.I * J) ^ k) k) * (s' * t'))).coeff e = k.factorial * (-Complex.I * J) ^ k *
            (PowerSeries.coeff K (s' * t')).coeff (e - k) := by
        rw [PowerSeries.coeff_C_mul, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T,
          AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
      refine hL.trans ?_
      simp only [hC, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_pow, hcomm]
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
      rcases a with _ | ⟨x, a⟩
      · have hsgn : (((wickSign n (fun _ : Fin k => q₀) d : ℤˣ) : ℤ) : ℂ) * ((-1) ^ σ *
            ((-1) ^ (r * q)) ^ k) = (-1) ^ k := by
          have h := wickSign_const (n := n) (r := r) (k := k) (q₀ := q₀) hrq hk
          simp only [mul_comm r] at h ⊢
          exact h
        rw [div_mul_eq_mul_div, eq_div_iff hk0, mul_pow, mul_pow ((-1 : ℂ) ^ (r * q)), neg_pow]
        linear_combination (-(Complex.I ^ k * (k.factorial * k.factorial *
          (PowerSeries.coeff K (s' * t')).coeff (e - k)) * J ^ k)) * hsgn
      · have h0 : (PowerSeries.coeff K (s' * t')).coeff (e - k) = 0 := by
          rw [hs', if_neg (by simp : ¬ (x :: a).length = 0), zero_mul]
          rfl
        rw [h0]
        ring

/-- The constant functional `s`. -/
def constant {W : GradedSpace} (s : StateRing) (l : List W.Point) : StateRing :=
  if l.length = 0 then s else 0

theorem constant_mem (W : GradedSpace) (s : StateRing) :
    constant s ∈ formalFunctions W StateRing :=
  ⟨fun _ _ _ _ _ => by simp [constant], fun _ _ _ _ _ => by simp [constant],
    fun _ _ _ _ => by simp [constant]⟩

/-- The function vanishes on a field that is zero on the seam. -/
theorem fieldIntegral_of_eq_zero {j : G.S → P.N} {inA b : Bool} {I : {I : List Unit // I ≠ []}}
    {p : ℕ} {β : sideForms n P.N (bif b then P.aPart else P.aPartᶜ) p} (h : ∀ s, β.1 (j s) = 0) :
    fieldIntegral (deg := deg) G j inA θ ⟨Sum.inr (b, I, p), β⟩ = 0 := by
  obtain ⟨_ | ⟨i, _ | ⟨i', I⟩⟩, hI⟩ := I
  · rfl
  · exact (if_congr Iff.rfl (Manifold.BoundaryKernel.integral_eq_zero _ fun s =>
      Manifold.BoundaryKernel.wedgeForms_eq_zero_left
        (Manifold.BoundaryKernel.pullback_eq_zero_apply (h s))) rfl).trans (ite_self 0)
  · rfl

/-- A variable of the glued state does not see the seam. -/
theorem fieldIntegral_eq_zero
    {x : (compositeSpace n M.N Unit (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point} :
    (∀ {v}, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inl v) →
      fieldIntegral G G.seam₁ false θ v = 0) ∧
    ∀ {v}, IsOuterVariable (deg₁ := deg₁) (deg₂ := deg₂) G x (Sum.inr v) →
      fieldIntegral G G.seam₂ true η v = 0 := by
  refine ⟨fun {v} h => ?_, fun {v} h => ?_⟩ <;> obtain ⟨_ | _, _⟩ := v
  · rfl
  · exact fieldIntegral_of_eq_zero h.1
  · rfl
  · exact fieldIntegral_of_eq_zero h.1

/-- **Example: the moments of the Gaussian integral.**  The pairing of the `k`-th powers of the
functions `∫_Σ 𝔹 θ` and `∫_Σ 𝔸 η` is the constant `k! (-i ħ ∫_Σ η θ) ^ k`, if these functions are
even or `k` is at most one.  On a seam of points only `k = 0` and `k = 1` are meant. -/
theorem isSeriesSeamPairing_powers (hn : 1 ≤ n ∨ k ≤ 1) (hrq : r + q = n)
    (hθ : Manifold.IsSmoothForm (𝓡 n) θ) (hη : Manifold.IsSmoothForm (𝓡 n) η)
    (hk : k ≤ 1 ∨ Even (n + 1 + q)) (s t : StateRing)
    {Ψ : List (compositeSpace n M.N Unit (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point →
      StateRing} :
    IsSeriesSeamPairing G (integralPower G G.seam₁ false θ k s) (integralPower G G.seam₂ true η k t)
        Ψ ↔
      Ψ = constant (PowerSeries.C (hbarMonomial (k.factorial *
        (-Complex.I * seamIntegral G η θ) ^ k) k) * (s * t)) := by
  have h : IsSeriesSeamPairing G (integralPower (deg := deg₂) G G.seam₁ false θ k s)
      (integralPower (deg := deg₁) G G.seam₂ true η k t) (constant (PowerSeries.C (hbarMonomial
        (k.factorial * (-Complex.I * seamIntegral G η θ) ^ k) k) * (s * t))) := by
    refine ⟨constant_mem _ _, fun l a c hl => ?_⟩
    have hlen := hl.length_eq
    rw [List.length_append, List.length_map, List.length_map] at hlen
    convert isSeamIntegral_moments (G := G) hn hrq hθ hη hk s t (a := a) (c := c) (fun x hx => ?_)
      fun x hx => ?_ using 1
    · rw [constant, hlen]
      by_cases ha : a.length = 0
      · by_cases hc : c.length = 0
        · simp [ha, hc]
        · simp [ha, hc]
      · simp [ha]
    · obtain ⟨y, hy⟩ := exists_left hl (y := Sum.inl x) (by simp [hx])
      exact (fieldIntegral_eq_zero (η := η)).1 hy
    · obtain ⟨y, hy⟩ := exists_left hl (y := Sum.inr x) (by simp [hx])
      exact (fieldIntegral_eq_zero (θ := θ)).2 hy
  exact ⟨fun hΨ => hΨ.eq h, fun hΨ => hΨ ▸ h⟩

end Moments

/-! ### Two annuli -/

section Annuli

open CylinderGluing BoundaryGluingSanity

variable {k : ℕ} {ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}
  {Ψ : List (compositeSpace 1 (glued (torus 1)).N Unit (ρ₂ ⊕ ρ₁) (glued (torus 1)).aPart
    (Sum.elim deg₂ deg₁)).Point → StateRing}

/-- **Example:** two annuli are glued along a circle `S` of length one.  The pairing of
`(∫_S 𝔹 dx) ^ k` and `(∫_S 𝔸) ^ k` is `k! (i ħ) ^ k`. -/
theorem isSeriesSeamPairing_annuli :
    IsSeriesSeamPairing (cylinders (torus 1))
        (integralPower (deg := deg₂) (cylinders (torus 1)) (cylinders (torus 1)).seam₁ false
          (dx 0).1.1 k 1)
        (integralPower (deg := deg₁) (cylinders (torus 1)) (cylinders (torus 1)).seam₂ true
          unitForm.1.1 k 1) Ψ ↔
      Ψ = constant (PowerSeries.C (hbarMonomial (k.factorial * Complex.I ^ k) k)) := by
  have hI : Manifold.integral (𝓡 1) (-(cylinders (torus 1)).seamOrientation)
      (Manifold.wedgeForms unitForm.1.1 (dx (0 : Fin 1)).1.1) = -1 :=
    (Manifold.integral_orientation_neg _ _).trans (congrArg _ integral_circle.2)
  refine (isSeriesSeamPairing_powers (G := cylinders (torus 1)) (θ := (dx (0 : Fin 1)).1.1)
    (η := unitForm.1.1) (Or.inl le_rfl) rfl (dx (0 : Fin 1)).1.2 unitForm.1.2 (Or.inr (by norm_num))
      1 1).trans (iff_of_eq (congrArg (Ψ = constant ·) ?_))
  refine (congrArg (fun x : ℝ => PowerSeries.C (hbarMonomial (k.factorial *
    (-Complex.I * x) ^ k) k) * (1 * 1)) hI).trans ?_
  simp

/-- The pairing of two functionals other than zero is not zero. -/
theorem not_isSeriesSeamPairing_zero :
    ¬ IsSeriesSeamPairing (cylinders (torus 1))
        (integralPower (deg := deg₂) (cylinders (torus 1)) (cylinders (torus 1)).seam₁ false
          (dx 0).1.1 k 1)
        (integralPower (deg := deg₁) (cylinders (torus 1)) (cylinders (torus 1)).seam₂ true
          unitForm.1.1 k 1)
        (0 : List (compositeSpace 1 (glued (torus 1)).N Unit (ρ₂ ⊕ ρ₁) (glued (torus 1)).aPart
          (Sum.elim deg₂ deg₁)).Point → StateRing) := by
  rw [isSeriesSeamPairing_annuli]
  intro h
  have h1 : (0 : StateRing) = PowerSeries.C (hbarMonomial (k.factorial * Complex.I ^ k) k) :=
    congrFun h []
  have h2 := congrArg (fun s : StateRing => (PowerSeries.coeff 0 s).coeff (k : ℤ)) h1
  simp only [PowerSeries.coeff_zero_C, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T] at h2
  rw [map_zero] at h2
  have h3 : (0 : ℂ) = k.factorial * Complex.I ^ k := h2.trans (Finsupp.single_eq_same)
  exact mul_ne_zero (Nat.cast_ne_zero.2 k.factorial_ne_zero) (pow_ne_zero k Complex.I_ne_zero)
    h3.symm

end Annuli

end BVBFV.SeriesSeamPairingSanity

end
