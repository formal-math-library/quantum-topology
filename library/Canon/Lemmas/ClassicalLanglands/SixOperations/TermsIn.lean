import Canon.Lemmas.ClassicalLanglands.SixOperations.HomologyIn

/-!
# Complexes with terms in a class of objects

For a class `S` of objects of an abelian category closed under kernels and cokernels, a complex all
of whose terms lie in `S` has all its cohomology objects in `S`. For instance Čech complexes with
holonomic terms have holonomic cohomology.

## Main results

* `DerivedCategory.homologyIn_Q_obj`
-/

noncomputable section

open CategoryTheory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  (S : ObjectProperty C) [S.IsClosedUnderIsomorphisms] [S.IsClosedUnderKernels]
  [S.IsClosedUnderCokernels]

/-- A complex with terms in `S` has cohomology in `S`. -/
theorem homologyIn_Q_obj {K : CochainComplex C ℤ} (h : ∀ i, S (K.X i)) :
    homologyIn S (Q.obj K) := fun i => by
  refine S.prop_of_iso ((homologyFunctorFactors C i).app K).symm ?_
  have hc : S (K.cycles i) := S.prop_of_isLimit_kernelFork
    (K.cyclesIsKernel i (i + 1) (by simp)) (h i) (h (i + 1))
  exact S.prop_of_isColimit_cokernelCofork
    (K.homologyIsCokernel (i - 1) i (by simp)) (h (i - 1)) hc

end DerivedCategory
