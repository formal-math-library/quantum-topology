import Canon.CategoryTheory.Monoidal.Spherical.Semisimple
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.FunctorCategory

namespace CategoryTheory.SemisimpleWidening.ScalarSimpleFreeField

open MonoidalCategory Limits

/-- In pairs of rational vector spaces, `Discrete Bool ⥤ ModuleCat ℚ`, the object `(ℚ, 0)` is
`IsScalarSimple ℚ`: `c ↦ c • 1` is a bijection from `ℚ` onto its endomorphisms. -/
theorem isScalarSimple_left :
    IsScalarSimple ℚ (Discrete.functor fun b : Bool =>
      cond b (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit.{1})) := by
  refine ⟨fun c d h => ?_, fun η => ⟨(η.app ⟨true⟩).hom (1 : ℚ), ?_⟩⟩
  · have h1 : c * 1 = d * 1 := congrArg (fun η => (η.app ⟨true⟩).hom (1 : ℚ)) h
    rwa [mul_one, mul_one] at h1
  · refine NatTrans.ext (funext fun ⟨b⟩ => ?_)
    cases b
    · exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
    · exact ModuleCat.hom_ext (LinearMap.ext_ring (mul_one (M := ℚ) ((η.app ⟨true⟩).hom (1 : ℚ))))

/-- In the same category `c ↦ c • 1_𝟙` is not a bijection `ℚ → End(𝟙)`: the morphism that is
`1` on the first factor and `0` on the second is no scalar. The field is not `End(𝟙)`. -/
theorem not_bijective_unit :
    ¬ Function.Bijective fun c : ℚ => c • 𝟙 (𝟙_ (Discrete Bool ⥤ ModuleCat.{0} ℚ)) := by
  rintro ⟨-, hs⟩
  obtain ⟨c, hc⟩ := hs (Discrete.natTrans fun i => cond i.as (𝟙 _) 0)
  have h1 : c * 1 = 1 := congrArg (fun η => (η.app ⟨true⟩).hom (1 : ℚ)) hc
  have h0 : c * 1 = 0 := congrArg (fun η => (η.app ⟨false⟩).hom (1 : ℚ)) hc
  rw [h0] at h1
  exact zero_ne_one h1

/-- The object `(ℚ, 0)` is not a zero object. -/
theorem not_isZero_left :
    ¬ IsZero (Discrete.functor fun b : Bool =>
      cond b (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit.{1})) := fun h => by
  have h1 := isScalarSimple_left.1 (show (1 : ℚ) • 𝟙 _ = (0 : ℚ) • 𝟙 _ by
    rw [one_smul, zero_smul]; exact h.eq_of_src _ _)
  exact one_ne_zero h1

/-- The object `(ℚ, 0)` is not simple over the unit: Barrett–Westbury's notion, with `ℚ` read as
`End(𝟙)`, excludes it. -/
theorem not_isScalarSimpleOverUnit_left :
    ¬ IsScalarSimpleOverUnit ℚ (Discrete.functor fun b : Bool =>
      cond b (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ PUnit.{1})) :=
  fun h => not_bijective_unit h.1

/-- By the definition of `IsScalarSimpleOverUnit` alone (true for any body of `IsScalarSimple`; no
test of it): where `c ↦ c • 1_𝟙` is a bijection `k → End(𝟙)`, `IsScalarSimple k`
and `IsScalarSimpleOverUnit k` are the same predicate. -/
theorem isScalarSimpleOverUnit_iff_of_bijective {C : Type*} [Category C] [Preadditive C]
    (k : Type*) [Field k] [Linear k C] [MonoidalCategory C]
    (h : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) (X : C) :
    IsScalarSimpleOverUnit k X ↔ IsScalarSimple k X :=
  ⟨And.right, fun hX => ⟨h, hX⟩⟩

end CategoryTheory.SemisimpleWidening.ScalarSimpleFreeField
