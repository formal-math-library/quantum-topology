import Canon.AlgebraicTopology.InstantonFloer.Cobordism.Moduli

namespace InstantonFloer.Cobordism

variable {Bun 𝒞₁ 𝒞₀ B₁ B₀ 𝒜 Ω' : Type} [AddCommGroup Ω'] [Module ℝ Ω']

/-- `ext` extends by zero from the end `{t | 0 ≤ s * t}` (`s = 1`: the outgoing end `[0, ∞)`;
`s = -1`: the incoming end `(-∞, 0]`): it kills every `f` that vanishes there. Statements over
`perturbation` carry `IsEndExtension (-1) ext₁` and `IsEndExtension 1 ext₀`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
def IsEndExtension {U : Type} [AddCommGroup U] [Module ℝ U] (s : ℝ) (ext : (ℝ → U) →ₗ[ℝ] Ω') :
    Prop :=
  ∀ f, (∀ t, 0 ≤ s * t → f t = 0) → ext f = 0

variable {U₁ U₀ : Type} [AddCommGroup U₁] [Module ℝ U₁] [AddCommGroup U₀] [Module ℝ U₀]

/-- The perturbed ASD equation (16), `F_A^+ + V̂(A) = 0`, with `V̂` the perturbation of (17)
(`perturbation`). `curv` is an unconstrained input, `F_A^+` in the print's case.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, Equations (16)-(17), §3.7.
Catalogue: qt-con-perturbed-asd-equations-on-a-cobordism-and-secondary-perturb. -/
def IsCobordismASD (c : EndCutoffs) (ext₁ : (ℝ → U₁) →ₗ[ℝ] Ω') (ext₀ : (ℝ → U₀) →ₗ[ℝ] Ω')
    (V₁ V₁' : 𝒜 → ℝ → U₁) (V₀ V₀' : 𝒜 → ℝ → U₀) (curv : 𝒜 → Ω') (A : 𝒜) : Prop :=
  IsPerturbedASD curv (perturbation c ext₁ ext₀ V₁ V₁' V₀ V₀') A

/-- The bundle maps `Gau`, their determinant-1 condition `detOne` and their actions `actᵢ` on
the ends form a groupoid over which the gauge classes `qᵢ` are invariant. Identities, inverses
and composites of determinant-1 maps are determinant-1 maps acting as such. The source does not
state these laws: they are what makes `MarkedChoice.Iso` an equivalence.
See more: none printed; a tying predicate for `MarkedChoice.Iso` (Kronheimer–Mrowka, Khovanov
homology is an unknot-detector, §3.7).
Catalogue: qt-def-isomorphism-of-marked-bundle-choices-and-the-class-z-on-a-co. -/
structure IsGaugeGroupoid (Gau : Bun → Bun → Type) (detOne : ∀ P P', Gau P P' → Prop)
    (act₁ : ∀ P P', Gau P P' → 𝒞₁ → 𝒞₁) (act₀ : ∀ P P', Gau P P' → 𝒞₀ → 𝒞₀) (q₁ : 𝒞₁ → B₁)
    (q₀ : 𝒞₀ → B₀) : Prop where
  /-- Each `P` has a determinant-1 map `P → P` acting as the identity on both ends. -/
  refl : ∀ P, ∃ u : Gau P P, detOne _ _ u ∧ (∀ B, act₁ _ _ u B = B) ∧ ∀ B, act₀ _ _ u B = B
  /-- A determinant-1 map `u : P → P'` has a determinant-1 inverse `v : P' → P`. -/
  symm : ∀ P P' (u : Gau P P'), detOne _ _ u → ∃ v : Gau P' P, detOne _ _ v ∧
    (∀ B, act₁ _ _ v (act₁ _ _ u B) = B) ∧ ∀ B, act₀ _ _ v (act₀ _ _ u B) = B
  /-- Determinant-1 maps `u : P → P'` and `v : P' → P''` compose to one `w : P → P''`. -/
  trans : ∀ P P' P'' (u : Gau P P') (v : Gau P' P''), detOne _ _ u → detOne _ _ v →
    ∃ w : Gau P P'', detOne _ _ w ∧ (∀ B, act₁ _ _ w B = act₁ _ _ u (act₁ _ _ v B)) ∧
      ∀ B, act₀ _ _ w B = act₀ _ _ u (act₀ _ _ v B)
  /-- Determinant-1 maps preserve the gauge classes `qᵢ`. -/
  q_act : ∀ P P' (u : Gau P P'), detOne _ _ u →
    (∀ B, q₁ (act₁ _ _ u B) = q₁ B) ∧ ∀ B, q₀ (act₀ _ _ u B) = q₀ B

end InstantonFloer.Cobordism
