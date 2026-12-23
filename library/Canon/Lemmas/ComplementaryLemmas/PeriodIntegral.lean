import Canon.NumberTheory.Automorphic.RelativeTraceFormula.Basic

/-!
# Equivariance of period integrals

Against a measure of `L \ H` that is invariant under right translation, a period integral
`P_χ(φ) = ∫_{L \ H} φ(h) χ(h) dh` is `χ⁻¹`-equivariant under right translation of `φ` by `H`.
-/

open MeasureTheory AutomorphicRepresentation AutomorphicForm

noncomputable section

namespace ComplementaryLemmas.PeriodIntegral

section Translate

variable {H : Type*} [Group H] {L : Subgroup H}

/-- Right translation of `L \ H` on the class of an element. -/
theorem quotientTranslate_mk (h x : H) :
    quotientTranslate L h (Quotient.mk'' x) = Quotient.mk'' (x * h) := rfl

/-- Translating by `h` and then by `k` translates by `h * k`. -/
theorem quotientTranslate_quotientTranslate (h k : H)
    (q : Quotient (QuotientGroup.rightRel L)) :
    quotientTranslate L k (quotientTranslate L h q) = quotientTranslate L (h * k) q := by
  induction q using Quotient.inductionOn' with
  | h x => simp only [quotientTranslate_mk, mul_assoc]

/-- Translating by `1` does nothing. -/
theorem quotientTranslate_one (q : Quotient (QuotientGroup.rightRel L)) :
    quotientTranslate L 1 q = q := by
  induction q using Quotient.inductionOn' with
  | h x => simp only [quotientTranslate_mk, mul_one]

/-- A left `L`-invariant function of the chosen representative of the class of `x` is its value
at `x`. -/
theorem apply_out_mk {α : Type*} {f : H → α} (hf : ∀ l ∈ L, ∀ x, f (l * x) = f x) (x : H) :
    f (Quotient.mk'' x : Quotient (QuotientGroup.rightRel L)).out = f x := by
  have h := QuotientGroup.rightRel_apply.1
    (Quotient.mk_out' (s₁ := QuotientGroup.rightRel L) x)
  rw [← hf _ h, inv_mul_cancel_right]

variable [MeasurableSpace H] [MeasurableMul H]

/-- The right translations of `L \ H` are measurable. -/
theorem measurable_quotientTranslate (h : H) : Measurable (quotientTranslate L h) :=
  measurable_from_quotient.2 (measurable_quotient_mk''.comp (measurable_mul_const h))

variable (L) in
/-- Right translation by `h` as a measurable bijection of `L \ H`. -/
def translateEquiv (h : H) :
    Quotient (QuotientGroup.rightRel L) ≃ᵐ Quotient (QuotientGroup.rightRel L) where
  toFun := quotientTranslate L h
  invFun := quotientTranslate L h⁻¹
  left_inv q := by
    rw [quotientTranslate_quotientTranslate, mul_inv_cancel, quotientTranslate_one]
  right_inv q := by
    rw [quotientTranslate_quotientTranslate, inv_mul_cancel, quotientTranslate_one]
  measurable_toFun := measurable_quotientTranslate h
  measurable_invFun := measurable_quotientTranslate h⁻¹

variable {ν : Measure (Quotient (QuotientGroup.rightRel L))}

/-- The integral over `L \ H` against a measure that the right translation by `h` preserves is
invariant under this translation. -/
theorem integral_quotientTranslate {h : H}
    (hν : ∀ s, MeasurableSet s → ν (quotientTranslate L h ⁻¹' s) = ν s)
    (F : Quotient (QuotientGroup.rightRel L) → ℂ) :
    ∫ q, F (quotientTranslate L h q) ∂ν = ∫ q, F q ∂ν :=
  MeasurePreserving.integral_comp' (f := translateEquiv L h)
    ⟨measurable_quotientTranslate h, Measure.ext fun s hs => by
      rw [Measure.map_apply (translateEquiv L h).measurable hs]
      exact hν s hs⟩ F

end Translate

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace H] [MeasurableMul H] {ι : H →* G} {ΓH : Subgroup H} {A : Subgroup G}
  {ν : Measure (Quotient (QuotientGroup.rightRel (ΓH ⊔ A.comap ι)))} {χ : H →* ℂˣ} {φ : G → ℂ}

/-- The period integral is `χ⁻¹`-equivariant: `P_χ(φ(· h)) = χ(h)⁻¹ P_χ(φ)` for `h ∈ H`, when the
integrand is a function on `L \ H`. -/
theorem periodIntegral_translate {h : H}
    (hν : ∀ s, MeasurableSet s → ν (quotientTranslate (ΓH ⊔ A.comap ι) h ⁻¹' s) = ν s)
    (hχ : ∀ l ∈ ΓH ⊔ A.comap ι, χ l = 1)
    (hφ : ∀ l ∈ ΓH ⊔ A.comap ι, ∀ g, φ (ι l * g) = φ g) :
    periodIntegral ι ΓH A ν χ (fun g => φ (g * ι h)) =
      ((χ h)⁻¹ : ℂˣ) * periodIntegral ι ΓH A ν χ φ := by
  have hf : ∀ l ∈ ΓH ⊔ A.comap ι, ∀ x, φ (ι (l * x)) * (χ (l * x) : ℂ) = φ (ι x) * (χ x : ℂ) :=
    fun l hl x => by rw [map_mul, map_mul, hφ l hl, hχ l hl, one_mul]
  have hF (q : Quotient (QuotientGroup.rightRel (ΓH ⊔ A.comap ι))) :
      φ (ι q.out * ι h) * (χ q.out : ℂ) = ((χ h)⁻¹ : ℂˣ) *
        (φ (ι (quotientTranslate _ h q).out) * (χ (quotientTranslate _ h q).out : ℂ)) := by
    have h1 : quotientTranslate (ΓH ⊔ A.comap ι) h q = Quotient.mk'' (q.out * h) := by
      conv_lhs => rw [← Quotient.out_eq' q]
      exact quotientTranslate_mk h q.out
    rw [h1, apply_out_mk (f := fun x => φ (ι x) * (χ x : ℂ)) hf, map_mul, map_mul, Units.val_mul]
    have h2 : (((χ h)⁻¹ : ℂˣ) : ℂ) * (χ h : ℂ) = 1 := Units.inv_mul _
    linear_combination (-(φ (ι q.out * ι h) * (χ q.out : ℂ))) * h2
  simp only [periodIntegral, hF]
  rw [integral_const_mul]
  exact congrArg _ (integral_quotientTranslate hν
    (fun q => φ (ι q.out) * (χ q.out : ℂ)))

/-- A function of `L²(G(F) A_G \ G(𝔸))` is left invariant under all of `G(F) A_G`. -/
theorem apply_mul_of_mem_automorphicL2 [MeasurableSpace G] {Γ : Subgroup G}
    {μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A)))} (hφ : φ ∈ automorphicL2 Γ A μ) {l : G}
    (hl : l ∈ Γ ⊔ A) (g : G) : φ (l * g) = φ g := by
  obtain ⟨-, hΓ, hA, -⟩ := hφ
  let S : Subgroup G :=
    { carrier := {l | ∀ g, φ (l * g) = φ g}
      one_mem' := fun g => by rw [one_mul]
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha g => by rw [← ha, mul_inv_cancel_left] }
  have h : Γ ⊔ A ≤ S := sup_le (fun γ hγ => hΓ γ hγ) fun a ha g => by simpa using hA ⟨a, ha⟩ g
  exact h hl g

end ComplementaryLemmas.PeriodIntegral
