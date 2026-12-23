/-
The localisation map of a module over the crossed product.
-/
import Canon.Lemmas.Checks.DAHA.InducedTensor
import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# The localisation of a module at nonzero polynomials in `X`

* `DAHA.RankOne.localizationMap_isUniversal`: the map of a module into its localisation kills what
  a nonzero polynomial in `X` kills, and every map into a module over `D_q` factors through it.
* `DAHA.RankOne.exists_isLocalizedModule_localizationMap`: over the Laurent polynomials in `X` it is
  the localisation at the nonzero ones.
-/

open scoped LaurentPolynomial

namespace DAHA.RankOne

variable {R : Type*} [CommRing R] [IsDomain R] {q : Rˣ} {N : Type*} [AddCommGroup N]
  [Module (CrossedProduct R q) N] [Module R N] [IsScalarTower R (CrossedProduct R q) N]

/-- **The universal property of the localisation map.** It kills exactly the elements killed by a
nonzero polynomial in `X`, and a linear map into a module over `D_q` factors through it in one way.
So the localisation is the extension of scalars to `D_q`. -/
theorem localizationMap_isUniversal :
    (∀ x : N, localizationMap q N x = 0 ↔ ∃ f : R[T;T⁻¹], f ≠ 0 ∧ evalX q f • x = 0) ∧
      ∀ {P : Type*} [AddCommGroup P] [Module (DifferenceAlgebra R q) P] (g : N →+ P),
        (∀ (a : CrossedProduct R q) (x : N), g (a • x) = toDifferenceAlgebra q a • g x) →
          ∃! h : OreLocalization (polynomialsInX q) N →ₗ[DifferenceAlgebra R q] P,
            ∀ x, h (localizationMap q N x) = g x := by
  refine ⟨fun x => ?_, fun g hg => Checks.existsUnique_oreLocalization g hg⟩
  change x /ₒ (1 : polynomialsInX q) = 0 ↔ _
  rw [OreLocalization.zero_def, OreLocalization.oreDiv_eq_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, v, h₁, h₂⟩
    obtain ⟨f, hf, rfl⟩ := (mem_polynomialsInX_iff q).1 hu
    rw [OneMemClass.coe_one, mul_one, mul_one] at h₂
    subst h₂
    exact ⟨f, hf, h₁.symm.trans (smul_zero _)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨⟨_, (mem_polynomialsInX_iff q).2 ⟨f, hf, rfl⟩⟩, evalX q f, by simp [h], by simp⟩

/-- **The localisation at nonzero polynomials in `X`.**  As a module over the Laurent polynomials
in `X` it is the localisation at the nonzero ones. -/
theorem exists_isLocalizedModule_localizationMap :
    letI := Module.compHom N (evalX q).toRingHom
    letI := Module.compHom (OreLocalization (polynomialsInX q) N) (evalX q).toRingHom
    ∃ g : N →ₗ[R[T;T⁻¹]] OreLocalization (polynomialsInX q) N,
      (∀ x, g x = localizationMap q N x) ∧ IsLocalizedModule (nonZeroDivisors R[T;T⁻¹]) g := by
  let := Module.compHom N (evalX q).toRingHom
  let := Module.compHom (OreLocalization (polynomialsInX q) N) (evalX q).toRingHom
  refine ⟨{ toFun := localizationMap q N
            map_add' := map_add _
            map_smul' := fun f x => (OreLocalization.smul_oreDiv_one (evalX q f) x).symm },
    fun _ => rfl, fun f => (Module.End.isUnit_iff _).2 ?_, fun y => ?_, fun {x y} h => ?_⟩
  · obtain ⟨u, hu⟩ := OreLocalization.numerator_isUnit (⟨_, f, f.2, rfl⟩ : polynomialsInX q)
    convert MulAction.bijective (β := OreLocalization (polynomialsInX q) N) u using 1
    exact funext fun x =>
      (OreLocalization.oreDiv_one_smul _ _).symm.trans (congrArg (· • x) hu.symm)
  · induction y using OreLocalization.ind with
    | _ x s =>
      obtain ⟨_, f, hf, rfl⟩ := s
      exact ⟨(x, ⟨f, hf⟩), (OreLocalization.oreDiv_one_smul _ _).symm.trans
        OreLocalization.smul_cancel⟩
  · obtain ⟨f, hf, e⟩ := (localizationMap_isUniversal.{_, _, 0}.1 (x - y)).1
      ((map_sub _ x y).trans (sub_eq_zero.2 h))
    exact ⟨⟨f, mem_nonZeroDivisors_of_ne_zero hf⟩, sub_eq_zero.1 ((smul_sub _ x y).symm.trans e)⟩

end DAHA.RankOne
