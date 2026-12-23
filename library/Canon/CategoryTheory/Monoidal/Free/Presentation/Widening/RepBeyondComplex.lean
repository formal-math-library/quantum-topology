import Canon.CategoryTheory.Monoidal.Free.Presentation
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.FDRep

open CategoryTheory

namespace RepBeyondComplex

/-- The sign representation of `ℤ` on `ℚ` (`n` acts by `(-1) ^ n`), as a representation over `ℚ`
of the one-object category of `ℤ`: an instance of `FDCatRep` over a field that is not `ℂ`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
noncomputable def signRep : FDCatRep.{0} ℚ (SingleObj (Multiplicative ℤ)) :=
  (Action.functorCategoryEquivalence (FGModuleCat.{0} ℚ) (Multiplicative ℤ)).functor.obj
    (FDRep.of ((Algebra.lmul ℚ ℚ).toMonoidHom.comp
      ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1)))))

/-- The generator of `ℤ` acts on `signRep` by `-1`: the representation is not trivial.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem signRep_map_generator :
    (signRep.map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℤ))).hom.hom (1 : ℚ) = (-1 : ℚ) := by
  change ((zpowersHom ℚˣ (-1) (Multiplicative.ofAdd (1 : ℤ)) : ℚˣ) : ℚ) * 1 = -1
  norm_num [zpowersHom_apply]

/-- The field of `signRep` is not the source's field: there is no ring isomorphism `ℚ ≃+* ℂ`
(the preimage of `i` would be a rational square root of `-1`).
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem isEmpty_ringEquiv_rat_complex : IsEmpty (ℚ ≃+* ℂ) := by
  refine ⟨fun e => ?_⟩
  have h := congrArg e.symm Complex.I_mul_I
  rw [map_mul, map_neg, map_one] at h
  nlinarith [mul_self_nonneg (e.symm Complex.I)]

/-- The regular action of `ℤ` on `ℤ[ℤ]`, as a functor from the one-object category of `ℤ` to the
`ℤ`-modules.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
noncomputable def regularRep : CatRep.{0} ℤ (SingleObj (Multiplicative ℤ)) where
  obj _ := ModuleCat.of ℤ (MonoidAlgebra ℤ (Multiplicative ℤ))
  map g := ModuleCat.ofHom
    (Representation.ofMulAction ℤ (Multiplicative ℤ) (Multiplicative ℤ) g)
  map_id _ := ModuleCat.hom_ext
    (map_one (Representation.ofMulAction ℤ (Multiplicative ℤ) (Multiplicative ℤ)))
  map_comp f g := ModuleCat.hom_ext
    (map_mul (Representation.ofMulAction ℤ (Multiplicative ℤ) (Multiplicative ℤ))
      (show Multiplicative ℤ from g) (show Multiplicative ℤ from f))

/-- The generator of `ℤ` moves the basis vector of `ℤ[ℤ]` at `0` to the basis vector at `1`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem regularRep_map_generator_single :
    (regularRep.map (X := SingleObj.star _) (Y := SingleObj.star _)
      (Multiplicative.ofAdd (1 : ℤ))).hom (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1) =
      MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 := by
  change Representation.ofMulAction ℤ (Multiplicative ℤ) (Multiplicative ℤ)
    (Multiplicative.ofAdd 1) (MonoidAlgebra.single (Multiplicative.ofAdd 0) 1) = _
  rw [Representation.ofMulAction_single, smul_eq_mul, ← ofAdd_add, add_zero]

/-- The ring of `regularRep` is not a field: `2` has no inverse in `ℤ`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem not_isField_int : ¬ IsField ℤ := fun h => by
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (show (2 : ℤ) ≠ 0 by decide)
  omega

/-- The module of `regularRep` is not finite over `ℤ`: it has a basis indexed by `ℤ`.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem not_finite_regularRep_obj :
    ¬ Module.Finite ℤ (regularRep.obj (SingleObj.star _)) := fun h => by
  have _ : Module.Finite ℤ (MonoidAlgebra ℤ (Multiplicative ℤ)) := h
  have : Finite (Multiplicative ℤ) :=
    Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) ℤ)
  exact not_finite (Multiplicative ℤ)

/-- The trivial representation over `ℂ` on `ℂ` of the one-object category of `ℤ`: the printed
notion, a functor to the finite-dimensional complex vector spaces.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
noncomputable def trivialComplexRep : FDCatRep.{0} ℂ (SingleObj (Multiplicative ℤ)) :=
  (Functor.const _).obj (FGModuleCat.of ℂ ℂ)

/-- Every morphism acts on `trivialComplexRep` as the identity.
See more: Baez–Dolan, Higher-dimensional algebra and topological quantum field theory, §1, prose
(p. 3).
Catalogue: qt-def-representation-of-a-category. -/
theorem trivialComplexRep_map (g : Multiplicative ℤ) :
    trivialComplexRep.map (X := SingleObj.star _) (Y := SingleObj.star _) g = 𝟙 _ :=
  rfl

end RepBeyondComplex
