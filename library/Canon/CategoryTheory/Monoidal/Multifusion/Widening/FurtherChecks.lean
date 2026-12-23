import Canon.CategoryTheory.Monoidal.Multifusion

universe u v

namespace Multifusion.Widening

open Algebra

variable (k : Type u) [Field k] (B : Type v) [CommRing B] [Algebra k B]

/-- `IsNondegenerate k B` (the `n - 1 = 0` case: `Z⁽²⁾(B) = Module.End B B` is `k`) holds iff
the unit map `k → B` is bijective, via `Module.End B B ≃ B`, `f ↦ f 1`.
See more: Johnson-Freyd, On the classification of topological orders, §IV.B, unnumbered.
Catalogue: qt-def-nondegenerate-braided-fusion-category. -/
theorem isNondegenerate_iff_bijective_algebraMap :
    IsNondegenerate k B ↔ Function.Bijective (algebraMap k B) := by
  have he : Function.Bijective (LinearMap.ringLmapEquivSelf B B B) :=
    (LinearMap.ringLmapEquivSelf B B B).bijective
  have hc : (LinearMap.ringLmapEquivSelf B B B) ∘ (algebraMap k (Module.End B B)) =
      algebraMap k B := by
    funext r
    rw [Function.comp_apply, LinearMap.ringLmapEquivSelf_apply, Module.algebraMap_end_apply,
      Algebra.algebraMap_eq_smul_one]
  unfold IsNondegenerate
  rw [← hc, Function.Bijective.of_comp_iff' he]

end Multifusion.Widening
