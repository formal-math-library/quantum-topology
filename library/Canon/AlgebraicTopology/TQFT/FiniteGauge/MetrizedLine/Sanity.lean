import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Iso

/-!
# Tests for the category of metrized complex lines

Objects.  The complex numbers with their standard hermitian metric are a metrized complex line,
and every metrized complex line is unitarily isomorphic to it.  A metrized complex line has a
vector of norm one, and any two of its vectors are linearly dependent; so the zero space and the
plane `ℂ²` are not metrized complex lines.

Morphisms.  A morphism preserves the inner product and the norm, and a linear bijection that
preserves the inner product is a morphism, while a linear bijection need not be one; composition is composition of maps and the identity
is the identity map; every morphism is an isomorphism, and any two objects are isomorphic; an
endomorphism of a line is the multiplication by a unique complex number of modulus one, and every
such multiplication is a morphism, so multiplication by `2` is not a morphism of `ℂ`.
-/

namespace MetrizedLine.Sanity

open CategoryTheory
open scoped InnerProductSpace

/-! ### Objects -/

section Objects

/-- The complex numbers, with their standard hermitian metric. -/
noncomputable def complex : MetrizedLine.{0} := ⟨ℂ, Module.finrank_self ℂ⟩

/-- A metrized complex line has a vector of norm one. -/
theorem exists_norm_eq_one : ∀ L : MetrizedLine.{0}, ∃ v : L, ‖v‖ = 1 := by
  intro L
  obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.1 L.finrank_eq_one
  exact ⟨((‖v‖ : ℂ))⁻¹ • v, norm_smul_inv_norm hv⟩

/-- Any two vectors of a metrized complex line are linearly dependent. -/
theorem exists_smul_add_smul_eq_zero :
    ∀ (L : MetrizedLine.{0}) (v w : L), ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧ a • v + b • w = 0 := by
  intro L v w
  obtain ⟨v₀, -, h⟩ := finrank_eq_one_iff'.1 L.finrank_eq_one
  obtain ⟨c, rfl⟩ := h v
  obtain ⟨d, rfl⟩ := h w
  by_cases hc : c = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by rw [hc, zero_smul, smul_zero, zero_smul, add_zero]⟩
  · exact ⟨d, -c, Or.inr (neg_ne_zero.2 hc), by
      rw [smul_smul, smul_smul, ← add_smul, mul_comm d c, neg_mul, add_neg_cancel, zero_smul]⟩

/-- Every metrized complex line is unitarily isomorphic to the complex numbers. -/
theorem nonempty_linearIsometryEquiv_complex :
    ∀ L : MetrizedLine.{0}, Nonempty (ℂ ≃ₗᵢ[ℂ] L) := by
  intro L
  obtain ⟨v, hv, h⟩ := finrank_eq_one_iff'.1 L.finrank_eq_one
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  let u : L := ((‖v‖ : ℂ))⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hu0 : u ≠ 0 := fun h0 => by rw [h0, norm_zero] at hu; exact zero_ne_one hu
  let e : ℂ ≃ₗ[ℂ] L := LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ L u)
    ⟨fun a b hab => by
      simp only [LinearMap.toSpanSingleton_apply] at hab
      exact smul_left_injective ℂ hu0 hab,
    fun w => by
      obtain ⟨c, rfl⟩ := h w
      refine ⟨c * (‖v‖ : ℂ), ?_⟩
      simp only [LinearMap.toSpanSingleton_apply, u, smul_smul]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hnorm), mul_one]⟩
  exact ⟨{ e with
    norm_map' := fun z => by
      change ‖z • u‖ = ‖z‖
      rw [norm_smul, hu, mul_one] }⟩

/-- The zero space is not a metrized complex line. -/
theorem not_subsingleton : ∀ L : MetrizedLine.{0}, ¬ Subsingleton L := by
  intro L h
  obtain ⟨v, hv⟩ := exists_norm_eq_one L
  rw [Subsingleton.elim v 0, norm_zero] at hv
  exact zero_ne_one hv

/-- The plane `ℂ²` is not a metrized complex line, whatever its inner product. -/
theorem not_exists_linearEquiv_prod : ¬ ∃ L : MetrizedLine.{0}, Nonempty (L ≃ₗ[ℂ] ℂ × ℂ) := by
  rintro ⟨L, ⟨e⟩⟩
  obtain ⟨a, b, hab, h⟩ := exists_smul_add_smul_eq_zero L (e.symm (1, 0)) (e.symm (0, 1))
  have h2 := congrArg e h
  simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, map_zero, Prod.smul_mk,
    Prod.mk_add_mk, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Prod.mk_eq_zero] at h2
  exact hab.elim (fun ha => ha h2.1) fun hb => hb h2.2

end Objects

/-! ### Morphisms -/

section Morphisms

variable {L M N : MetrizedLine.{0}}

/-- A morphism preserves the inner product. -/
theorem inner_hom_apply (f : L ⟶ M) (v w : L) : ⟪f v, f w⟫_ℂ = ⟪v, w⟫_ℂ :=
  LinearIsometryEquiv.inner_map_map (ConcreteCategory.hom (C := MetrizedLine.{0}) f) v w

/-- A morphism preserves the norm. -/
theorem norm_hom_apply : ∀ (L M : MetrizedLine.{0}) (f : L ⟶ M) (v : L), ‖f v‖ = ‖v‖ :=
  fun _ _ f v => LinearIsometryEquiv.norm_map (ConcreteCategory.hom (C := MetrizedLine.{0}) f) v

/-- A linear bijection of metrized complex lines need not preserve the norm: multiplication by
`2` on `ℂ` does not. -/
theorem not_norm_linearEquiv_apply :
    ¬ ∀ (L M : MetrizedLine.{0}) (f : L ≃ₗ[ℂ] M) (v : L), ‖f v‖ = ‖v‖ := by
  intro h
  have h1 := h complex complex (LinearEquiv.smulOfUnit (Units.mk0 (2 : ℂ) two_ne_zero)) (1 : ℂ)
  change ‖(2 : ℂ) • (1 : ℂ)‖ = ‖(1 : ℂ)‖ at h1
  rw [smul_eq_mul, mul_one, norm_one] at h1
  norm_num at h1

/-- A morphism is linear over `ℂ`. -/
theorem hom_smul_add (f : L ⟶ M) (a : ℂ) (v w : L) : f (a • v + w) = a • f v + f w := by
  rw [map_add, map_smul]

/-- A morphism is a bijection. -/
theorem bijective_hom (f : L ⟶ M) : Function.Bijective f :=
  LinearIsometryEquiv.bijective (ConcreteCategory.hom (C := MetrizedLine.{0}) f)

/-- A linear bijection that preserves the inner product is the map of a unique morphism. -/
theorem existsUnique_hom_of_inner (e : L ≃ₗ[ℂ] M) (he : ∀ v w, ⟪e v, e w⟫_ℂ = ⟪v, w⟫_ℂ) :
    ∃! f : L ⟶ M, ∀ v, f v = e v :=
  ⟨ConcreteCategory.ofHom (C := MetrizedLine.{0}) (e.isometryOfInner he), fun _ => rfl,
    fun _ hg => ConcreteCategory.hom_ext _ _ hg⟩

/-- Composition of morphisms is composition of maps. -/
theorem comp_apply (f : L ⟶ M) (g : M ⟶ N) (v : L) : (f ≫ g) v = g (f v) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply (v : L) : (𝟙 L : L ⟶ L) v = v :=
  rfl

/-- Every morphism of metrized complex lines is an isomorphism. -/
theorem isIso_hom : ∀ (L M : MetrizedLine.{0}) (f : L ⟶ M), IsIso f := by
  intro L M f
  let e : L ≃ₗᵢ[ℂ] M := f
  exact ⟨⟨(e.symm : M ≃ₗᵢ[ℂ] L), LinearIsometryEquiv.ext fun v => e.symm_apply_apply v,
    LinearIsometryEquiv.ext fun v => e.apply_symm_apply v⟩⟩

/-- Any two metrized complex lines are isomorphic. -/
theorem nonempty_hom : ∀ L M : MetrizedLine.{0}, Nonempty (L ⟶ M) := by
  intro L M
  obtain ⟨e⟩ := nonempty_linearIsometryEquiv_complex L
  obtain ⟨e'⟩ := nonempty_linearIsometryEquiv_complex M
  exact ⟨(e.symm.trans e' : L ≃ₗᵢ[ℂ] M)⟩

/-- An endomorphism of a metrized complex line is the multiplication by a unique complex number
of modulus one. -/
theorem existsUnique_circle_smul :
    ∀ (L : MetrizedLine.{0}) (f : L ⟶ L), ∃! u : Circle, ∀ v : L, f v = (u : ℂ) • v := by
  intro L f
  obtain ⟨v₀, hv₀, h⟩ := finrank_eq_one_iff'.1 L.finrank_eq_one
  obtain ⟨c, hc⟩ := h (f v₀)
  have hnorm : ‖c‖ = 1 := by
    have h1 := norm_hom_apply L L f v₀
    rw [← hc, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hv₀) (h1.trans (one_mul _).symm)
  let u : Circle := (⟨c, mem_sphere_zero_iff_norm.2 hnorm⟩ : Submonoid.unitSphere ℂ)
  refine ⟨u, fun v => ?_, fun u' hu' => ?_⟩
  · obtain ⟨a, rfl⟩ := h v
    change f (a • v₀) = c • a • v₀
    rw [map_smul, ← hc, smul_comm]
  · refine Circle.ext (smul_left_injective ℂ hv₀ ?_)
    change (u' : ℂ) • v₀ = c • v₀
    rw [← hu' v₀, hc]

/-- The multiplication by a complex number of modulus one is an endomorphism of every metrized
complex line. -/
theorem exists_hom_circle_smul (L : MetrizedLine.{0}) (u : Circle) :
    ∃ f : L ⟶ L, ∀ v : L, f v = (u : ℂ) • v := by
  obtain ⟨f, hf, -⟩ := existsUnique_hom_of_inner
    (LinearEquiv.smulOfUnit (Units.mk0 (u : ℂ) (Circle.coe_ne_zero u)) : L ≃ₗ[ℂ] L) fun v w => by
      change ⟪(u : ℂ) • v, (u : ℂ) • w⟫_ℂ = ⟪v, w⟫_ℂ
      rw [inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
        Circle.normSq_coe, Complex.ofReal_one, one_mul]
  exact ⟨f, hf⟩

/-- The multiplication by `2` is not a morphism of the line `ℂ`. -/
theorem not_exists_hom_two_mul : ¬ ∃ f : complex ⟶ complex, ∀ z : ℂ, f z = 2 * z := by
  rintro ⟨f, hf⟩
  have h := norm_hom_apply complex complex f (1 : ℂ)
  rw [hf] at h
  change ‖(2 : ℂ) * 1‖ = ‖(1 : ℂ)‖ at h
  rw [mul_one, norm_one] at h
  norm_num at h

/-- The endomorphisms of a metrized complex line commute. -/
theorem comp_comm : ∀ (L : MetrizedLine.{0}) (f g : L ⟶ L), f ≫ g = g ≫ f := by
  intro L f g
  obtain ⟨u, hu, -⟩ := existsUnique_circle_smul L f
  obtain ⟨u', hu', -⟩ := existsUnique_circle_smul L g
  refine ConcreteCategory.hom_ext _ _ fun v => ?_
  rw [comp_apply, comp_apply, hu, hu', hu', hu]
  exact smul_comm _ _ _

end Morphisms

end MetrizedLine.Sanity
