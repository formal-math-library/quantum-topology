import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.Algebra.Ring.Int.Field

noncomputable section

namespace ManinTriple.WideningOverRing

section

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable (R : Type*) [CommRing R]

/-- The hyperbolic Manin triple on the abelian Lie algebra `R × R`, over any commutative ring `R`:
form `⟪(a, b), (c, d)⟫ = a d + b c`, `p₁ = R × 0`, `p₂ = 0 × R`.
See more: drinfeld-icm-1986, §3, unnumbered, pdf p. 904.
Catalogue: qt-def-manin-triple. -/
def hyperbolic : ManinTriple R (R × R) :=
  have hlie : ∀ x y : R × R, ⁅x, y⁆ = 0 := fun x y => by rw [Ring.lie_def, mul_comm, sub_self]
  let Φ : LinearMap.BilinForm R (R × R) :=
    (LinearMap.mul R R).compl₁₂ (LinearMap.fst R R R) (LinearMap.snd R R R) +
      (LinearMap.mul R R).compl₁₂ (LinearMap.snd R R R) (LinearMap.fst R R R)
  have hf : ∀ x y : R × R, Φ x y = x.1 * y.2 + x.2 * y.1 := fun _ _ => rfl
  { form := Φ
    isSymm := ⟨fun x y => by simp only [hf]; ring⟩
    nondegenerate := ⟨fun x hx => by
        have h1 := hx (1, 0)
        have h2 := hx (0, 1)
        simp only [hf] at h1 h2
        ext <;> simp_all,
      fun y hy => by
        have h1 := hy (1, 0)
        have h2 := hy (0, 1)
        simp only [hf] at h1 h2
        ext <;> simp_all⟩
    lieInvariant := fun x y z => by simp [hlie]
    p₁ := { LinearMap.range (LinearMap.inl R R R) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
    p₂ := { LinearMap.range (LinearMap.inr R R R) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
    isotropic₁ := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      simp [hf]
    isotropic₂ := by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      simp [hf]
    isCompl := LinearMap.isCompl_range_inl_inr }

/-- The form of `hyperbolic` is `⟪(a, b), (c, d)⟫ = a d + b c`.
See more: drinfeld-icm-1986, §3, unnumbered, pdf p. 904.
Catalogue: qt-def-manin-triple. -/
theorem hyperbolic_form_apply (x y : R × R) : (hyperbolic R).form x y = x.1 * y.2 + x.2 * y.1 :=
  rfl

/-- The declaration holds over `ℤ`, at a non-trivial instance: some Manin triple on `ℤ × ℤ` (in the
proof, `hyperbolic ℤ`) has a form that pairs `(1, 0) ∈ p₁` with `(0, 1) ∈ p₂` to `1`.
See more: drinfeld-icm-1986, §3, unnumbered, pdf p. 904.
Catalogue: qt-def-manin-triple. -/
theorem exists_over_int : ∃ M : ManinTriple ℤ (ℤ × ℤ),
    ((1, 0) : ℤ × ℤ) ∈ M.p₁ ∧ ((0, 1) : ℤ × ℤ) ∈ M.p₂ ∧
      M.form ((1, 0) : ℤ × ℤ) ((0, 1) : ℤ × ℤ) = 1 :=
  ⟨hyperbolic ℤ, ⟨1, rfl⟩, ⟨1, rfl⟩, by rw [hyperbolic_form_apply]; norm_num⟩

/-- The print's standing assumption fails at that instance: the base ring `ℤ` is not a field
(the print asks `p = p₁ ⊕ p₂` as a vector space, so a field of scalars).
See more: drinfeld-icm-1986, §3, unnumbered, pdf p. 904.
Catalogue: qt-def-manin-triple. -/
theorem not_isField_int : ¬ IsField ℤ :=
  Int.not_isField

/-- The printed case back: the same construction over the field `ℚ`.
See more: drinfeld-icm-1986, §3, unnumbered, pdf p. 904.
Catalogue: qt-def-manin-triple. -/
theorem exists_over_rat : IsField ℚ ∧ ∃ M : ManinTriple ℚ (ℚ × ℚ),
    ((1, 0) : ℚ × ℚ) ∈ M.p₁ ∧ ((0, 1) : ℚ × ℚ) ∈ M.p₂ ∧
      M.form ((1, 0) : ℚ × ℚ) ((0, 1) : ℚ × ℚ) = 1 :=
  ⟨Field.toIsField ℚ, hyperbolic ℚ, ⟨1, rfl⟩, ⟨1, rfl⟩, by rw [hyperbolic_form_apply]; norm_num⟩

end

end ManinTriple.WideningOverRing
