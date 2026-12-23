import Canon.Algebra.Module.ProjectiveInjective
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization

namespace ProjectiveInjectiveSanity

/-- In `ℤ/2`, twice every element is zero. -/
theorem two_zsmul_zmod_two (x : ZMod 2) : (2 : ℤ) • x = 0 := by
  rw [zsmul_eq_mul]
  fin_cases x <;> rfl

/-- Every free module is projective. -/
theorem projective_of_free (R : Type*) [Ring R] (P : Type*) [AddCommGroup P] [Module R P]
    [Module.Free R P] : Module.Projective R P :=
  inferInstance

/-- Every module over a field is projective. -/
theorem projective_over_field (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V] :
    Module.Projective K V :=
  inferInstance

/-- Non-instance for `ht-def-projective-module`: the abelian group `ℤ/2` is not a projective
`ℤ`-module (a projective `ℤ`-module embeds in a free one, which has no torsion). -/
theorem not_projective_zmod_two : ¬ Module.Projective ℤ (ZMod 2) := by
  intro h
  obtain ⟨s, hs⟩ := h.out
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← s.map_smul, two_zsmul_zmod_two, map_zero]
  have hs1 : s 1 = 0 := by
    ext a
    have h3 : (2 : ℤ) * s 1 a = 0 := by
      simpa using DFunLike.congr_fun h2 a
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have h1 := hs 1
  rw [hs1, map_zero] at h1
  exact absurd h1 (by decide)

/-- `ℚ` is an injective abelian group. -/
theorem injective_rat : Module.Injective ℤ ℚ :=
  (Module.Baer.of_divisible ℚ).injective

/-- `ℚ/ℤ` is an injective abelian group. -/
theorem injective_rat_mod_int : Module.Injective ℤ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  let : DivisibleBy ℚ ℕ := AddGroup.divisibleByNatOfDivisibleByInt ℚ
  let : DivisibleBy (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) ℤ :=
    AddGroup.divisibleByIntOfDivisibleByNat _
  exact (Module.Baer.of_divisible _).injective

/-- Non-instance for `ht-def-injective-module`: `ℤ` is not an injective abelian group (the
identity of `ℤ` does not extend along multiplication by `2`). -/
theorem not_injective_int : ¬ Module.Injective ℤ ℤ := by
  intro h
  have hinj : Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) := by
    intro a b hab
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hab
    omega
  obtain ⟨g, hg⟩ := h.out _ hinj LinearMap.id
  have h1 := hg 1
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one] at h1
  have h2 : g 2 = 2 * g 1 := by
    simpa using g.map_smul (2 : ℤ) 1
  omega

/-- The dual of `R` is isomorphic to `R`. -/
theorem dual_self_equiv (R : Type*) [CommRing R] : Nonempty (Module.Dual R R ≃ₗ[R] R) :=
  ⟨LinearMap.ringLmapEquivSelf R R R⟩

/-- The dual of the zero map is the zero map. -/
theorem dualMap_zero (R : Type*) [CommRing R] (A B : Type*) [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] : (0 : A →ₗ[R] B).dualMap = 0 := by
  ext φ a
  simp [LinearMap.dualMap_apply]

/-- Non-instance for `ht-def-dual-module`: the dual of the `ℤ`-module `ℤ/2` is zero, so the
dual is `Hom(-, R)` and not a character group `Hom(-, ℚ/ℤ)`. -/
theorem dual_zmod_two_subsingleton : Subsingleton (Module.Dual ℤ (ZMod 2)) := by
  have h0 : ∀ χ : Module.Dual ℤ (ZMod 2), χ = 0 := by
    intro χ
    refine LinearMap.ext fun x => ?_
    have h : (2 : ℤ) • χ x = 0 := by
      rw [← χ.map_smul, two_zsmul_zmod_two, map_zero]
    simp only [smul_eq_mul, LinearMap.zero_apply] at h ⊢
    omega
  exact ⟨fun φ ψ => (h0 φ).trans (h0 ψ).symm⟩

/-- `0* = 0`. -/
theorem compHom'_zero (A B G : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup G] :
    (AddMonoidHom.compHom' (0 : A →+ B) : (B →+ G) →+ (A →+ G)) = 0 := by
  ext φ a
  simp

/-- `1* = 1`. -/
theorem compHom'_id (A G : Type*) [AddCommGroup A] [AddCommGroup G] :
    (AddMonoidHom.compHom' (AddMonoidHom.id A) : (A →+ G) →+ (A →+ G)) =
      AddMonoidHom.id (A →+ G) := by
  ext φ a
  simp

/-- Characterisation of `ht-def-dual-transpose-homomorphism`: `(αβ)* = β*α*`. -/
theorem compHom'_comp (A B C G : Type*) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup G] (α : B →+ C) (β : A →+ B) :
    (AddMonoidHom.compHom' (α.comp β) : (C →+ G) →+ (A →+ G)) =
      (AddMonoidHom.compHom' β).comp (AddMonoidHom.compHom' α) := by
  ext φ a
  simp

/-- `ℤ³` has rank `3`. -/
theorem finrank_int_cube : Module.finrank ℤ (Fin 3 → ℤ) = 3 :=
  Module.finrank_fin_fun ℤ

/-- A finite abelian group has
rank `0`. -/
theorem finrank_of_finite (T : Type*) [AddCommGroup T] [Finite T] : Module.finrank ℤ T = 0 := by
  apply Module.finrank_eq_zero_of_rank_eq_zero
  rw [rank_eq_zero_iff]
  intro t
  refine ⟨(Nat.card T : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
  rw [natCast_zsmul, card_nsmul_eq_zero']

/-- `ℤʳ ⊕ T` has rank `r` for
every finite abelian group `T`. -/
theorem finrank_free_prod_finite (r : ℕ) (T : Type) [AddCommGroup T] [Finite T] :
    Module.finrank ℤ ((Fin r → ℤ) × T) = r := by
  have hker : Module.rank ℤ (LinearMap.ker (LinearMap.fst ℤ (Fin r → ℤ) T)) = 0 := by
    rw [rank_eq_zero_iff]
    rintro ⟨⟨v, t⟩, hx⟩
    have hv : v = 0 := LinearMap.mem_ker.mp hx
    subst hv
    refine ⟨(Nat.card T : ℤ), by exact_mod_cast Nat.card_pos.ne', Subtype.ext ?_⟩
    show (Nat.card T : ℤ) • ((0 : Fin r → ℤ), t) = 0
    rw [Prod.smul_mk, smul_zero, natCast_zsmul, card_nsmul_eq_zero', Prod.mk_zero_zero]
  have hsurj := LinearMap.rank_eq_of_surjective (f := LinearMap.fst ℤ (Fin r → ℤ) T)
    (fun v => ⟨(v, 0), rfl⟩)
  rw [Module.finrank, hsurj, hker, add_zero]
  exact Module.finrank_fin_fun ℤ

end ProjectiveInjectiveSanity
