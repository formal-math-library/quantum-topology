import Canon.ClassicalLanglands.LoopQuotient
import Mathlib.Algebra.CharP.Reduced
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Square roots of one in characteristic two

The group scheme `μ₂` over the field with two elements has one point over every reduced algebra. So
its loop group and its arc group have one point over the field.
-/

open HopfAlgebra WithConv AlgebraicGeometry

namespace ComplementaryLemmas.MuTwo

/-- The regular functions on `μ₂` over the field with two elements. -/
abbrev functions : Type :=
  MonoidAlgebra (ZMod 2) (Multiplicative (ZMod 2))

theorem subsingleton_points (R : Type*) [CommRing R] [IsReduced R] [Nontrivial R]
    [Algebra (ZMod 2) R] : Subsingleton (Points (ZMod 2) functions R) := by
  have : CharP R 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) R).injective 2
  have key (f : functions →ₐ[ZMod 2] R) (a : Multiplicative (ZMod 2)) :
      f (MonoidAlgebra.single a 1) = 1 := by
    refine frobenius_inj R 2 ?_
    rw [frobenius_def, frobenius_def, ← map_pow, MonoidAlgebra.single_pow, one_pow, one_pow,
      show a ^ 2 = 1 by revert a; decide, ← MonoidAlgebra.one_def, map_one]
  exact ⟨fun g h => Units.ext (ofConv_injective (MonoidAlgebra.algHom_ext (fun a =>
    (key _ a).trans (key _ a).symm) (by ext)))⟩

instance : Subsingleton (LoopGroup (ZMod 2) functions (ZMod 2)) :=
  subsingleton_points (LaurentSeries (ZMod 2))

instance : Subsingleton (ArcGroup (ZMod 2) functions (ZMod 2)) :=
  subsingleton_points (PowerSeries (ZMod 2))

end ComplementaryLemmas.MuTwo
