import Canon.Algebra.Lie.Bialgebra.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

universe u v

namespace ManinTriple.Regime

/-- Over a field, for a finite-dimensional Manin triple
`(P, p₁, p₂)` the scalar product pairs `p₁` perfectly with `p₂`: `a ↦ ⟪a, -⟫` is a bijection
from `p₁` onto the dual of `p₂`.
Catalogue: qt-def-manin-triple. -/
theorem pairing_bijective_of_field {K : Type u} {P : Type v} [Field K] [LieRing P]
    [LieAlgebra K P] [FiniteDimensional K P] (M : ManinTriple K P) :
    Function.Bijective (M.form.domRestrict₁₂ M.p₁.toSubmodule M.p₂.toSubmodule) := by
  have hsup : M.p₁.toSubmodule ⊔ M.p₂.toSubmodule = ⊤ := M.isCompl.sup_eq_top
  have inj₁ : Function.Injective (M.form.domRestrict₁₂ M.p₁.toSubmodule M.p₂.toSubmodule) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have h : ∀ b ∈ M.p₂, M.form a b = 0 := fun b hb =>
      LinearMap.congr_fun ha ⟨b, hb⟩
    refine Subtype.ext (M.nondegenerate.1 a fun z => ?_)
    have hz : z ∈ M.p₁.toSubmodule ⊔ M.p₂.toSubmodule := by rw [hsup]; trivial
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, M.isotropic₁ a a.2 z₁ hz₁, h z₂ hz₂, add_zero]
  have inj₂ : Function.Injective (M.form.domRestrict₁₂ M.p₂.toSubmodule M.p₁.toSubmodule) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    have h : ∀ a ∈ M.p₁, M.form b a = 0 := fun a ha =>
      LinearMap.congr_fun hb ⟨a, ha⟩
    refine Subtype.ext (M.nondegenerate.1 b fun z => ?_)
    have hz : z ∈ M.p₁.toSubmodule ⊔ M.p₂.toSubmodule := by rw [hsup]; trivial
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add, h z₁ hz₁, M.isotropic₂ b b.2 z₂ hz₂, add_zero]
  have le₁ := LinearMap.finrank_le_finrank_of_injective inj₁
  have le₂ := LinearMap.finrank_le_finrank_of_injective inj₂
  rw [Subspace.dual_finrank_eq] at le₁ le₂
  refine ⟨inj₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 inj₁⟩
  rw [Subspace.dual_finrank_eq]
  exact le_antisymm le₁ le₂

section Integers

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Outside the setting of the source (over `ℤ`, not a field):
the abelian Lie algebra `ℤ × ℤ` with the form `⟪(a, b), (c, d)⟫ = 2 (a d + b c)`,
`p₁ = ℤ × 0` and `p₂ = 0 × ℤ` is a Manin triple, but `a ↦ ⟪a, -⟫` is not onto the dual of
`p₂`: the functional `(0, d) ↦ d` is missed, since `⟪(c, 0), (0, 1)⟫ = 2 c`.
Catalogue: qt-def-manin-triple. -/
theorem exists_int_pairing_not_surjective : ∃ M : ManinTriple ℤ (ℤ × ℤ),
    (∀ x y : ℤ × ℤ, M.form x y = 2 * (x.1 * y.2 + x.2 * y.1)) ∧
      M.p₁.toSubmodule = LinearMap.range (LinearMap.inl ℤ ℤ ℤ) ∧
      M.p₂.toSubmodule = LinearMap.range (LinearMap.inr ℤ ℤ ℤ) ∧
      ¬ Function.Surjective (M.form.domRestrict₁₂ M.p₁.toSubmodule M.p₂.toSubmodule) := by
  have hlie : ∀ x y : ℤ × ℤ, ⁅x, y⁆ = 0 := fun x y => by rw [Ring.lie_def, mul_comm, sub_self]
  let Φ : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
    (2 : ℤ) • ((LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.fst ℤ ℤ ℤ) (LinearMap.snd ℤ ℤ ℤ) +
      (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ ℤ ℤ) (LinearMap.fst ℤ ℤ ℤ))
  have hf : ∀ x y : ℤ × ℤ, Φ x y = 2 * (x.1 * y.2 + x.2 * y.1) := fun _ _ => rfl
  let q₁ : LieSubalgebra ℤ (ℤ × ℤ) :=
    { LinearMap.range (LinearMap.inl ℤ ℤ ℤ) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
  let q₂ : LieSubalgebra ℤ (ℤ × ℤ) :=
    { LinearMap.range (LinearMap.inr ℤ ℤ ℤ) with
      lie_mem' := fun {x y} _ _ => by rw [hlie]; exact Submodule.zero_mem _ }
  let M : ManinTriple ℤ (ℤ × ℤ) :=
    { form := Φ
      isSymm := ⟨fun x y => by simp only [hf]; ring⟩
      nondegenerate := ⟨fun x hx => by
          have h1 := hx (1, 0)
          have h2 := hx (0, 1)
          simp only [hf, mul_zero, mul_one, zero_add, add_zero] at h1 h2
          ext <;> simp <;> omega,
        fun y hy => by
          have h1 := hy (1, 0)
          have h2 := hy (0, 1)
          simp only [hf, zero_mul, one_mul, zero_add, add_zero] at h1 h2
          ext <;> simp <;> omega⟩
      lieInvariant := fun x y z => by simp [hlie]
      p₁ := q₁
      p₂ := q₂
      isotropic₁ := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        simp [hf]
      isotropic₂ := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        simp [hf]
      isCompl := LinearMap.isCompl_range_inl_inr }
  refine ⟨M, hf, rfl, rfl, fun hs => ?_⟩
  obtain ⟨a, ha⟩ := hs ((LinearMap.snd ℤ ℤ ℤ).comp M.p₂.toSubmodule.subtype)
  obtain ⟨c, hc⟩ := a.2
  have e := LinearMap.congr_fun ha ⟨(0, 1), ⟨1, rfl⟩⟩
  rw [LinearMap.domRestrict₁₂_apply, ← hc] at e
  have e' : 2 * c = 1 := by simpa [M, hf] using e
  omega

end Integers

end ManinTriple.Regime
