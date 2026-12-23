/-
The first homology of the product over the standard surface.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.SingularHomology.Basic

/-!
# The ends of the product

## Main results

* `FiniteTypeFoundations.Cobordism.firstHomologyMap_identity_ends`.
-/

open CategoryTheory AlgebraicTopology Set
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations.Cobordism

/-- The segment from `a` to `b` in `[-1, 1]`. -/
private def segment (a b : Icc (-1 : ℝ) 1) (t : I) : Icc (-1 : ℝ) 1 :=
  ⟨(1 - t) * (a : ℝ) + t * b, by
    have h₀ := t.2.1; have h₁ := t.2.2; have := a.2.1; have := a.2.2
    have := b.2.1; have := b.2.2
    constructor <;> nlinarith⟩

/-- The inclusion of a space at one height of `X × [-1, 1]` is a homotopy equivalence. -/
private def levelEquiv (X : Type) [TopologicalSpace X] (a : Icc (-1 : ℝ) 1) :
    ContinuousMap.HomotopyEquiv X (X × Icc (-1 : ℝ) 1) where
  toFun := ⟨fun x => (x, a), by fun_prop⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv := ⟨{
    toFun := fun p => (p.2.1, segment a p.2.2 p.1)
    continuous_toFun := by unfold segment; fun_prop
    map_zero_left := fun x => by ext <;> simp [segment]
    map_one_left := fun x => by ext <;> simp [segment] }⟩

/-- **The two ends of the product `F_g × [-1, 1]` induce one and the same isomorphism in first
homology.** -/
theorem firstHomologyMap_identity_ends (g : ℕ) :
    Function.Bijective (firstHomologyMap (identity g).top) ∧
      Function.Bijective (firstHomologyMap (identity g).bottom) ∧
      firstHomologyMap (identity g).top = firstHomologyMap (identity g).bottom := by
  have ht : (identity g).top = (levelEquiv (standardSurface g) ⟨1, by norm_num⟩).toFun :=
    ContinuousMap.ext fun x => productParam_top x
  have hb : (identity g).bottom = (levelEquiv (standardSurface g) ⟨-1, by norm_num⟩).toFun :=
    ContinuousMap.ext fun x => productParam_bottom x
  have hiso : ∀ a, Function.Bijective (firstHomologyMap (levelEquiv (standardSurface g) a).toFun) :=
    fun a => ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
        (levelEquiv (standardSurface g) a)).hom
  refine ⟨by rw [ht]; exact hiso _, by rw [hb]; exact hiso _, ?_⟩
  rw [ht, hb]
  refine congrArg ModuleCat.Hom.hom (singularHomologyFunctor_map_eq_of_homotopic _ 1 ⟨{
    toFun := fun p => (p.2, segment ⟨1, by norm_num⟩ ⟨-1, by norm_num⟩ p.1)
    continuous_toFun := by unfold segment; fun_prop
    map_zero_left := fun x => Prod.ext rfl (Subtype.ext (by simp [segment, levelEquiv]; rfl))
    map_one_left := fun x => Prod.ext rfl (Subtype.ext (by simp [segment, levelEquiv]; rfl)) }⟩)

end FiniteTypeFoundations.Cobordism

end
