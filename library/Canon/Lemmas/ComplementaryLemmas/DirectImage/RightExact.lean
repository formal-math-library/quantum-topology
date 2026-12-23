import Canon.Lemmas.ComplementaryLemmas.DirectImage.Identity
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The direct image is right exact
-/

noncomputable section

open CategoryTheory Limits MulOpposite

universe u

namespace ComplementaryLemmas.DirectImage

variable {D E : Type u} [Ring D] [Ring E] {T : Type u} [AddCommGroup T] [Module E T]
  [Module Dᵐᵒᵖ T]

/-- The tensor product with a bimodule is right exact. -/
instance preservesFiniteColimits_balancedTensor :
    PreservesFiniteColimits (ModuleCat.balancedTensor (D := D) (E := E) T) := by
  refine ((Functor.preservesFiniteColimits_tfae _).out 3 1).2 ?_
  rintro S ⟨hS, hg⟩
  have hg' : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective _).1 hg
  let F := ModuleCat.balancedTensor (D := D) (E := E) T
  refine ⟨(ShortComplex.moduleCat_exact_iff _).2 fun x hx => ?_,
    (ModuleCat.epi_iff_surjective _).2 fun x => ?_⟩
  · let I : Submodule E (F.obj S.X₂) := LinearMap.range (F.map S.f).hom
    have h1 (t : T) : S.g.hom.toAddMonoidHom.ker ≤ (I.mkQ.toAddMonoidHom.comp
        (AddMonoidHom.mk' (balancedMk (E := E) t) (balancedMk_add t))).ker := fun m hm => by
      obtain ⟨n, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS m hm
      exact (Submodule.Quotient.mk_eq_zero I).2 ⟨balancedMk t n, rfl⟩
    let h (t : T) := S.g.hom.toAddMonoidHom.liftOfSurjective hg' ⟨_, h1 t⟩
    have h2 (t : T) (m : S.X₂) : h t (S.g.hom m) = I.mkQ (balancedMk t m) :=
      S.g.hom.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨_, h1 t⟩ m
    have h3 {p q : S.X₃ → F.obj S.X₂ ⧸ I} (e : ∀ m, p (S.g.hom m) = q (S.g.hom m)) : p = q :=
      hg'.injective_comp_right (funext e)
    let H : F.obj S.X₃ →ₗ[E] F.obj S.X₂ ⧸ I := balancedLift (M := S.X₃)
      (AddMonoidHom.mk' h fun t s => DFunLike.coe_injective <| h3 fun m => by
        rw [AddMonoidHom.add_apply, h2, h2, h2, add_balancedMk, map_add])
      (fun e t => congrFun <| h3 (p := h (e • t)) (q := fun m => e • h t m) fun m => by
        rw [h2, h2]
        rfl)
      fun d t => congrFun <| h3 (p := h (op d • t)) (q := fun m => h t (d • m)) fun m => by
        rw [← map_smul, h2, h2, balancedMk_smul]
    have h4 (y : F.obj S.X₂) : H ((F.map S.g).hom y) = I.mkQ y := by
      induction y using balanced_induction with
      | zero => exact (congrArg H (map_zero _)).trans ((map_zero H).trans (map_zero _).symm)
      | mk t m => exact h2 t m
      | add y z hy hz =>
        exact (congrArg H (map_add _ y z)).trans ((map_add H _ _).trans
          ((congrArg₂ (· + ·) hy hz).trans (map_add _ y z).symm))
    exact (Submodule.Quotient.mk_eq_zero I).1
      ((h4 x).symm.trans ((congrArg H hx).trans (map_zero H)))
  · induction x using balanced_induction with
    | zero => exact ⟨0, map_zero _⟩
    | mk t m =>
      obtain ⟨n, rfl⟩ := hg' m
      exact ⟨balancedMk t n, rfl⟩
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add _ _ _⟩

end ComplementaryLemmas.DirectImage
