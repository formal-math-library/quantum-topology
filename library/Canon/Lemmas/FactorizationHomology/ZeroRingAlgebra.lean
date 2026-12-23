/-
The zero algebra over the zero ring.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.FactorizationHomology.ZeroAlgebra
import Canon.Lemmas.PrOperad.ZeroRing

/-!
# The zero algebra over the zero ring

Over the zero ring the zero category is the category of modules and the unit, so the zero algebra
is a symmetric monoidal functor.

* `FactorizationHomology.isSymMonFunctor_zeroAlgebra`.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat

namespace FactorizationHomology

variable (k : Type w) [CommRing k]

/-- The zero algebra keeps the number of surfaces. -/
theorem zeroAlgebra_comp_proj (s : Bool) :
    zeroAlgebra k s ≫ PrTensor.PrOp.proj k = (Mfld2Op.{w + 1} s).2 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨m⟩⟩ := d
  exact PrTensor.PrOp.proj_app_ofNerve_app _

/-- Over the zero ring the zero algebra is a symmetric monoidal functor. -/
theorem isSymMonFunctor_zeroAlgebra [Subsingleton k] (s : Bool) :
    IsSymMonFunctor (Mfld2Op.{w + 1} s).2 (PrTensor.PrOp.proj k) (zeroAlgebra k s) :=
  ⟨zeroAlgebra_comp_proj k s, fun _ _ => PrTensor.PrOp.isCoCartesianEdge_proj _⟩

end FactorizationHomology
