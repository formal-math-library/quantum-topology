import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Special Frobenius algebras and separable connected algebras of a fusion category

A special Frobenius algebra of a monoidal category is separable
(`IsSpecialFrobenius.isSeparableAlgebra`): for the copairing `b`, the morphism `a ↦ a b` is a
section of the multiplication by morphisms of bimodules.

Conversely, let `A` be an algebra of a fusion category that is separable (the multiplication has
a section `s` that is a morphism of bimodules) and connected (the morphisms from the unit object
to `A` form a line).  Then `A` is a special Frobenius algebra
(`isSpecialFrobenius_of_isSeparableAlgebra`): it has a form `ε : A ⟶ 𝟙` and a copairing
`b : 𝟙 ⟶ A ⊗ A` that are inverse to each other on both sides, `b` is central and `μ(b) = 1`.

The copairing is `p = η ≫ s` and the form is a multiple of a retraction `ε₀` of the unit.  The
morphisms `(1 ⊗ ε₀)(p)` and `(ε₀ ⊗ 1)(p)` are the same multiple `t` of the unit, and `t ≠ 0`: the
left radical of the pairing `ε₀ ∘ μ` is a right ideal and a direct summand of `A`, and a right
ideal that is a direct summand is zero or everything because the endomorphisms of the right
module `A` are scalars; so the pairing is non-degenerate, and `t = 0` would give `p = 0`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

section Pairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- A pairing `β : A ⊗ A ⟶ 𝟙` on an object `A` with a right dual is the same as a morphism
`Φ` from `A` to an object `D`: a morphism into `A` is killed by `Φ` exactly when it is killed by
the pairing in the first variable, also with coefficients in an object `Y`. -/
theorem exists_hom_of_pairing {A : C} [HasRightDual A] (β : A ⊗ A ⟶ 𝟙_ C) :
    ∃ (D : C) (Φ : A ⟶ D),
      (∀ {X : C} (g : X ⟶ A), g ≫ Φ = 0 ↔ g ▷ A ≫ β = 0) ∧
      ∀ {X Y : C} (f : X ⟶ Y ⊗ A), f ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ β = 0 → f ≫ Y ◁ Φ = 0 := by
  refine ⟨𝟙_ C ⊗ (Aᘁ : C), tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C) β, ?_, ?_⟩
  · intro X g
    have h : (tensorRightHomEquiv X A (Aᘁ : C) (𝟙_ C)).symm
        (g ≫ tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C) β) = g ▷ A ≫ β := by
      rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    have h0 : (tensorRightHomEquiv X A (Aᘁ : C) (𝟙_ C)).symm 0 = 0 := by
      simp [tensorRightHomEquiv]
    constructor
    · intro hg
      rw [← h, hg, h0]
    · intro hg
      apply (tensorRightHomEquiv X A (Aᘁ : C) (𝟙_ C)).symm.injective
      rw [h, hg, h0]
  · intro X Y f hf
    have h1 : tensorRightHomEquiv (Y ⊗ A) A (Aᘁ : C) (Y ⊗ 𝟙_ C) ((α_ Y A A).hom ≫ Y ◁ β) =
        Y ◁ tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C) β ≫ (α_ Y (𝟙_ C) (Aᘁ : C)).inv := by
      dsimp [tensorRightHomEquiv]
      monoidal
    have h2 : tensorRightHomEquiv X A (Aᘁ : C) (Y ⊗ 𝟙_ C) (f ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ β) =
        f ≫ Y ◁ tensorRightHomEquiv A A (Aᘁ : C) (𝟙_ C) β ≫ (α_ Y (𝟙_ C) (Aᘁ : C)).inv := by
      rw [← h1]
      apply (tensorRightHomEquiv X A (Aᘁ : C) (Y ⊗ 𝟙_ C)).symm.injective
      rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
    have h0 : tensorRightHomEquiv X A (Aᘁ : C) (Y ⊗ 𝟙_ C) 0 = 0 := by
      simp [tensorRightHomEquiv]
    rw [hf, h0] at h2
    have h3 := congrArg (· ≫ (α_ Y (𝟙_ C) (Aᘁ : C)).hom) h2
    simpa using h3.symm

end Pairing

section Separable

open MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- A section `s` of the multiplication that commutes with right multiplication is determined
by its value `η ≫ s` at the unit: `s(a) = s(1) · a`. -/
theorem unit_comp_section_whiskerRight {s : A ⟶ A ⊗ A}
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) :
    (λ_ A).inv ≫ (η[A] ≫ s) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = s := by
  rw [comp_whiskerRight, Category.assoc, hr, ← Category.assoc (η[A] ▷ A), one_mul]
  simp

/-- A section `s` of the multiplication that commutes with left multiplication is determined
by its value `η ≫ s` at the unit: `s(a) = a · s(1)`. -/
theorem unit_comp_section_whiskerLeft {s : A ⟶ A ⊗ A}
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) :
    (ρ_ A).inv ≫ A ◁ (η[A] ≫ s) ≫ (α_ A A A).inv ≫ μ[A] ▷ A = s := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hl, ← Category.assoc (A ◁ η[A]), mul_one]
  simp

/-- Averaging: for a section `s` of the multiplication that commutes with right multiplication
and any endomorphism `q` of the object `A`, the morphism `a ↦ q(s(a)') · s(a)''` commutes with
right multiplication. -/
theorem section_average_mul {s : A ⟶ A ⊗ A}
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s) (q : A ⟶ A) :
    (s ≫ q ▷ A ≫ μ[A]) ▷ A ≫ μ[A] = μ[A] ≫ s ≫ q ▷ A ≫ μ[A] := by
  rw [← Category.assoc μ[A], ← hr]
  simp only [Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, ← associator_naturality_left_assoc, mul_assoc]

/-- For a section `s` of the multiplication that commutes with left multiplication, `s` after
a morphism `i : K ⟶ A` is computed from right multiplication on the image of `i`:
`s(i(x)) = (i(x) · s(1)') ⊗ s(1)''`. -/
theorem comp_section_eq {s : A ⟶ A ⊗ A}
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) {K : C} (i : K ⟶ A) :
    i ≫ s = (ρ_ K).inv ≫ K ◁ (η[A] ≫ s) ≫ (α_ K A A).inv ≫ (i ▷ A ≫ μ[A]) ▷ A := by
  conv_lhs => rw [← unit_comp_section_whiskerLeft hl]
  rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    rightUnitor_inv_naturality_assoc]

/-- A special Frobenius algebra is separable: `a ↦ a b` is a section of the multiplication by
morphisms of bimodules, for the copairing `b`. -/
theorem IsSpecialFrobenius.isSeparableAlgebra (h : IsSpecialFrobenius A) :
    IsSeparableAlgebra A := by
  obtain ⟨ε, b, -, -, h3, h4⟩ := h
  refine ⟨(ρ_ A).inv ≫ A ◁ b ≫ (α_ A A A).inv ≫ μ[A] ▷ A, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, mul_assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, h4, mul_one, Iso.inv_hom_id]
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, mul_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    monoidal
  · rw [← h3, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, mul_assoc]
    monoidal

end Separable

section Ideal

open MonObj

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [MonObj A]

/-- An endomorphism of a connected algebra `A` that commutes with right multiplication is a
scalar. -/
theorem exists_eq_smul_id_of_comp_mul (hconn : ∀ f : 𝟙_ C ⟶ A, ∃ t : k, f = t • η[A])
    {e : A ⟶ A} (he : e ▷ A ≫ μ[A] = μ[A] ≫ e) : ∃ t : k, e = t • 𝟙 A := by
  obtain ⟨t, ht⟩ := hconn (η[A] ≫ e)
  refine ⟨t, ?_⟩
  calc e = (λ_ A).inv ≫ (η[A] ▷ A ≫ μ[A]) ≫ e := by rw [one_mul]; simp
    _ = (λ_ A).inv ≫ (η[A] ≫ e) ▷ A ≫ μ[A] := by
      rw [Category.assoc, ← he, comp_whiskerRight, Category.assoc]
    _ = t • 𝟙 A := by
      rw [ht, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, one_mul]
      simp

/-- A right ideal of a separable connected algebra that is a direct summand of the underlying
object is zero or the whole algebra: a monomorphism `i : K ⟶ A` with a retraction, whose image
is stable under right multiplication, is zero or has a section. -/
theorem eq_zero_or_exists_section_of_rightIdeal {s : A ⟶ A ⊗ A} (hs : s ≫ μ[A] = 𝟙 A)
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s)
    (hr : s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s)
    (hconn : ∀ f : 𝟙_ C ⟶ A, ∃ t : k, f = t • η[A])
    {K : C} (i : K ⟶ A) (r₀ : A ⟶ K) (hr₀ : i ≫ r₀ = 𝟙 K) (act : K ⊗ A ⟶ K)
    (hact : act ≫ i = i ▷ A ≫ μ[A]) :
    i = 0 ∨ ∃ r : A ⟶ K, r ≫ i = 𝟙 A := by
  obtain ⟨t, ht⟩ := exists_eq_smul_id_of_comp_mul hconn (section_average_mul hr (r₀ ≫ i))
  -- the averaged idempotent is the identity on the ideal
  have hq : (i ▷ A ≫ μ[A]) ≫ r₀ ≫ i = i ▷ A ≫ μ[A] := by
    rw [← hact, Category.assoc, reassoc_of% hr₀]
  have hi : i ≫ s ≫ (r₀ ≫ i) ▷ A ≫ μ[A] = i := by
    rw [← Category.assoc, comp_section_eq hl i]
    simp only [Category.assoc]
    rw [← comp_whiskerRight_assoc, hq, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc _ _ ((i ▷ A ≫ μ[A]) ▷ A), Category.assoc _ _ ((α_ K A A).inv ≫ _),
      ← comp_section_eq hl i, Category.assoc, hs, Category.comp_id]
  rw [ht, Linear.comp_smul, Category.comp_id] at hi
  by_cases h1 : t = 1
  · right
    refine ⟨s ≫ r₀ ▷ A ≫ act, ?_⟩
    rw [Category.assoc, Category.assoc, hact, ← comp_whiskerRight_assoc, ht, h1, one_smul]
  · left
    have h2 : (1 - t) • i = 0 := by rw [sub_smul, one_smul, hi, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm h1))

/-- If the value at the unit of a section `s` of the multiplication that commutes with left
multiplication, followed by a form `ε` on the second factor, is `t` times the unit, then `s`
followed by `ε` on the second factor is `t` times the identity: `s(a)' ε(s(a)'') = t a`. -/
theorem section_comp_whiskerLeft_eq_smul {s : A ⟶ A ⊗ A}
    (hl : A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s) {ε : A ⟶ 𝟙_ C} {t : k}
    (ht : (η[A] ≫ s) ≫ A ◁ ε ≫ (ρ_ A).hom = t • η[A]) :
    s ≫ A ◁ ε = t • (ρ_ A).inv := by
  have ht' : (η[A] ≫ s) ≫ A ◁ ε = t • (η[A] ≫ (ρ_ A).inv) := by
    rw [← Linear.smul_comp, ← ht]
    simp
  have hcoh : A ◁ (ρ_ A).inv ≫ (α_ A A (𝟙_ C)).inv = (ρ_ (A ⊗ A)).inv := by monoidal
  calc s ≫ A ◁ ε
      = (ρ_ A).inv ≫ A ◁ ((η[A] ≫ s) ≫ A ◁ ε) ≫ (α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C := by
        conv_lhs => rw [← unit_comp_section_whiskerLeft hl]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [← whisker_exchange, associator_inv_naturality_right_assoc]
    _ = t • (ρ_ A).inv := by
        rw [ht', MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% hcoh,
          ← rightUnitor_inv_naturality, ← Category.assoc (A ◁ η[A]), mul_one]
        simp

end Ideal

section Frobenius

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

open MonObj in
/-- A separable connected algebra of a fusion category is a special Frobenius algebra: the form
is a multiple of a retraction of the unit, the copairing is the image of the unit under the
section of the multiplication. -/
theorem isSpecialFrobenius_of_isSeparableAlgebra (A : Mon C) (hsep : IsSeparableAlgebra A.X)
    (hconn : Module.finrank k (𝟙_ C ⟶ A.X) = 1) : IsSpecialFrobenius A.X := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  obtain ⟨hrigid⟩ := (inferInstance : IsMultitensor k C).rigid
  have hker : HasKernels C := IsLocallyFinite.hasKernels k C
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := fun f =>
    SemisimpleAbelian.exists_regular_of_isSemisimple k f
  have hone : (𝟙 (𝟙_ C) : 𝟙_ C ⟶ 𝟙_ C) ≠ 0 := by
    intro h
    have h1 : algebraMap k (End (𝟙_ C)) 1 = algebraMap k (End (𝟙_ C)) 0 := by
      rw [map_one, map_zero]
      exact h
    exact one_ne_zero (hunit.1 h1)
  obtain ⟨s, hs, hl, hr⟩ := hsep
  -- the algebra is not zero, and the morphisms from the unit are the multiples of the unit
  have hη : η[A.X] ≠ 0 := by
    intro h0
    have h1 : 𝟙 A.X = 0 := by
      rw [← cancel_epi (λ_ A.X).hom, Category.comp_id, ← MonObj.one_mul, h0]
      simp
    have : Subsingleton (𝟙_ C ⟶ A.X) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h1, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hconn
    exact zero_ne_one hconn
  have hconn' : ∀ f : 𝟙_ C ⟶ A.X, ∃ t : k, f = t • η[A.X] := by
    intro f
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' η[A.X] hη).1 hconn f
    exact ⟨t, ht.symm⟩
  -- a form `ε` with `ε(1) = 1`
  obtain ⟨ε, hε⟩ := hreg η[A.X]
  have hε1 : η[A.X] ≫ ε = 𝟙 (𝟙_ C) := by
    obtain ⟨t, ht⟩ := hunit.2 (η[A.X] ≫ ε)
    have ht' : η[A.X] ≫ ε = t • 𝟙 (𝟙_ C) := by
      rw [← ht, Algebra.algebraMap_eq_smul_one]
      rfl
    rw [← Category.assoc, ht', Linear.smul_comp, Category.id_comp] at hε
    have h2 : (t - 1) • η[A.X] = 0 := by rw [sub_smul, one_smul, hε, sub_self]
    have h3 : t = 1 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hη)
    rw [ht', h3, one_smul]
  -- the two partial values of `ε` on `p = η ≫ s` are the same multiple of the unit
  obtain ⟨t, ht⟩ := hconn' ((η[A.X] ≫ s) ≫ A.X ◁ ε ≫ (ρ_ A.X).hom)
  obtain ⟨t', ht'⟩ := hconn' ((η[A.X] ≫ s) ≫ ε ▷ A.X ≫ (λ_ A.X).hom)
  have htt : t = t' := by
    have h1 : ((η[A.X] ≫ s) ≫ A.X ◁ ε ≫ (ρ_ A.X).hom) ≫ ε =
        ((η[A.X] ≫ s) ≫ ε ▷ A.X ≫ (λ_ A.X).hom) ≫ ε := by
      simp only [Category.assoc]
      rw [← rightUnitor_naturality, ← leftUnitor_naturality, whisker_exchange_assoc,
        unitors_equal]
    rw [ht, ht', Linear.smul_comp, Linear.smul_comp, hε1] at h1
    have h2 : algebraMap k (End (𝟙_ C)) t = algebraMap k (End (𝟙_ C)) t' := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact h1
    exact hunit.1 h2
  subst htt
  -- the pairing `ε ∘ μ` is non-degenerate on the left
  obtain ⟨D, Φ, hΦ, hΦ'⟩ := exists_hom_of_pairing (μ[A.X] ≫ ε)
  have hΦmono : Mono Φ := by
    have hm : (kernel.ι Φ ▷ A.X ≫ μ[A.X]) ≫ Φ = 0 := by
      rw [hΦ]
      have h0 := (hΦ (kernel.ι Φ)).1 (kernel.condition Φ)
      rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc_assoc,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, h0, comp_zero, comp_zero]
    obtain ⟨r₀, hr₀⟩ := SemisimpleAbelian.exists_retraction_of_mono hreg (kernel.ι Φ)
    rcases eq_zero_or_exists_section_of_rightIdeal hs hl hr hconn' (kernel.ι Φ) r₀ hr₀
      (kernel.lift Φ _ hm) (kernel.lift_ι Φ _ hm) with h0 | ⟨r, hr1⟩
    · refine Preadditive.mono_of_cancel_zero Φ fun g hg => ?_
      rw [← kernel.lift_ι Φ g hg, h0, comp_zero]
    · exfalso
      have hΦ0 : Φ = 0 := by
        rw [← Category.id_comp Φ, ← hr1, Category.assoc, kernel.condition, comp_zero]
      have hβ : μ[A.X] ≫ ε = 0 := by
        have := (hΦ (𝟙 A.X)).1 (by rw [hΦ0, comp_zero])
        simpa using this
      have h2 : (λ_ A.X).hom ≫ ε = 0 := by
        rw [← MonObj.one_mul, Category.assoc, hβ, comp_zero]
      have h3 : ε = 0 := by
        rw [← cancel_epi (λ_ A.X).hom, h2, comp_zero]
      rw [h3, comp_zero] at hε1
      exact hone hε1.symm
  obtain ⟨ρ₁, hρ₁⟩ := SemisimpleAbelian.exists_retraction_of_mono hreg Φ
  -- hence the multiple is not zero
  have hsε : s ≫ A.X ◁ ε = t • (ρ_ A.X).inv := section_comp_whiskerLeft_eq_smul hl ht
  have ht0 : t ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hsε
    have h1 : (η[A.X] ≫ s) ▷ A.X ≫ (α_ A.X A.X A.X).hom ≫ A.X ◁ (μ[A.X] ≫ ε) = 0 := by
      have h2 := unit_comp_section_whiskerRight hr
      rw [MonoidalCategory.whiskerLeft_comp, ← cancel_epi (λ_ A.X).inv, comp_zero]
      simp only [← Category.assoc] at h2 ⊢
      rw [h2, hsε]
    have h3 := hΦ' (η[A.X] ≫ s) h1
    have h4 : η[A.X] ≫ s = 0 := by
      rw [← Category.comp_id (η[A.X] ≫ s), ← MonoidalCategory.whiskerLeft_id, ← hρ₁,
        MonoidalCategory.whiskerLeft_comp, ← Category.assoc, h3, zero_comp]
    apply hη
    rw [← Category.comp_id η[A.X], ← hs, ← Category.assoc, h4, zero_comp]
  -- the form and the copairing
  refine ⟨t⁻¹ • ε, η[A.X] ≫ s, ?_, ?_, ?_, ?_⟩
  · have h1 : (η[A.X] ≫ s) ≫ A.X ◁ ε = t • (η[A.X] ≫ (ρ_ A.X).inv) := by
      rw [← Linear.smul_comp, ← ht]
      simp
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, h1, inv_smul_smul₀ ht0]
  · have h1 : (η[A.X] ≫ s) ≫ ε ▷ A.X = t • (η[A.X] ≫ (λ_ A.X).inv) := by
      rw [← Linear.smul_comp, ← ht']
      simp
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, h1, inv_smul_smul₀ ht0]
  · rw [unit_comp_section_whiskerRight hr, unit_comp_section_whiskerLeft hl]
  · rw [Category.assoc, hs, Category.comp_id]

end Frobenius

end TensorCat
