import Canon.Lemmas.Comodule.GradedEquivalence
import Canon.Lemmas.Comodule.Cofree

/-!
# Representations of diagonalisable groups are injective

A comodule over a monoid algebra is the sum of its weights, so a linear extension of a map of
comodules becomes a map of comodules after projection, weight by weight.  Hence every comodule is
injective, and every complex of them is quasi-isomorphic to its cohomology.

## Main results

* `Comod.injective_addMonoidAlgebra`: every comodule over `k[X]` is injective.
-/

universe u

open CategoryTheory

noncomputable section

namespace Comod

variable {k : Type u} [Field k] {X : Type} [AddCommMonoid X]

omit [AddCommMonoid X] in
/-- The projection to a weight fixes the vectors of that weight. -/
theorem weightProj_of_mem (M : Comod.{u, u, u} k (AddMonoidAlgebra k X)) {χ : X} {v : M}
    (h : v ∈ weightPart M χ) : weightProj M χ v = v := by
  rw [← weightFamily_apply, weightFamily_of_mem M h, Finsupp.single_eq_same]

/-- Every comodule over a monoid algebra over a field is injective. -/
instance injective_addMonoidAlgebra (M : Comod.{u, u, u} k (AddMonoidAlgebra k X)) :
    Injective M where
  factors {A B} g f _ := by
    have hf : Function.Injective (Hom.toLinearMap f) :=
      (ModuleCat.mono_iff_injective ((forget k _).map f)).1 inferInstance
    obtain ⟨s, hs⟩ := (Hom.toLinearMap f).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 hf)
    obtain ⟨F, hF⟩ := (toGraded k X).map_surjective (X := B) (Y := M) fun χ => ModuleCat.ofHom
      ((weightProj M χ ∘ₗ Hom.toLinearMap g ∘ₗ s).restrict
        fun v _ => weightProj_mem M χ _)
    refine ⟨F, (toGraded k X).map_injective (funext fun χ => ?_)⟩
    ext v
    refine Subtype.ext ?_
    have h₁ := congrArg Subtype.val (LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (congrFun hF χ)) ⟨_, map_mem_weightPart f v.2⟩)
    have h₂ : s (Hom.toLinearMap f v.1) = v.1 := LinearMap.congr_fun hs v.1
    refine h₁.trans ?_
    change weightProj M χ (Hom.toLinearMap g (s (Hom.toLinearMap f v.1))) = Hom.toLinearMap g v.1
    rw [h₂, weightProj_of_mem M (map_mem_weightPart g v.2)]

end Comod

end
