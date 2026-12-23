import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Basic
import Mathlib.CategoryTheory.Shift.Basic

/-!
# The grading shift of graded modules

For a graded module `M` and an integer `a`, the module `M.shift a` is `M` with the grading
shifted up by `a`: its component of degree `n` is the component of degree `n - a` of `M`.
The shifts make `GradedModuleCatB 𝒜` a category with a shift by `ℤ`, in which `M⟦a⟧` is
`M.shift a`.
-/

universe u w

open CategoryTheory

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The graded module `M{a}`: the module `M` with the grading shifted up by `a`, so that the
component of degree `n` of `M{a}` is the component of degree `n - a` of `M`. -/
def shift (a : ℤ) (M : GradedModuleCatB 𝒜) : GradedModuleCatB 𝒜 where
  carrier := M
  deg n := M.deg (n - a)
  isInternal := GradedModule.isInternal_comp_equiv (Equiv.subRight a) M.isInternal
  smul_mem {i j} _ _ ha hm := by
    have h := M.smul_mem ha hm
    rwa [← add_sub_assoc] at h

/-- The shift by `a` as a functor: a degree-preserving map `M ⟶ N` is also a
degree-preserving map `M{a} ⟶ N{a}`. -/
def shiftFunctor (𝒜 : ℤ → σ) [GradedRing 𝒜] (a : ℤ) :
    GradedModuleCatB 𝒜 ⥤ GradedModuleCatB 𝒜 where
  obj M := M.shift a
  map f := ⟨f.1, fun _ x hx => f.2 _ x hx⟩

/-- The shift by `0` is the identity, by the identity map. -/
def shiftZeroIso (M : GradedModuleCatB 𝒜) : M.shift 0 ≅ M where
  hom := ⟨LinearMap.id, fun n x hx => by
    have h : M.deg n = (M.shift 0).deg n := congrArg M.deg (by simp)
    exact h ▸ hx⟩
  inv := ⟨LinearMap.id, fun n x hx => by
    have h : M.deg n = (M.shift 0).deg n := congrArg M.deg (by simp)
    exact h ▸ hx⟩

/-- Shifting by `a + b` is shifting by `a` and then by `b`, by the identity map. -/
def shiftAddIso (M : GradedModuleCatB 𝒜) (a b : ℤ) : M.shift (a + b) ≅ (M.shift a).shift b where
  hom := ⟨LinearMap.id, fun n x hx => by
    have h : (M.shift (a + b)).deg n = ((M.shift a).shift b).deg n :=
      congrArg M.deg (by abel)
    exact h ▸ hx⟩
  inv := ⟨LinearMap.id, fun n x hx => by
    have h : (M.shift (a + b)).deg n = ((M.shift a).shift b).deg n :=
      congrArg M.deg (by abel)
    exact h ▸ hx⟩

/-- The grading shifts as a shift by `ℤ` on the category of graded modules: `M⟦a⟧` is the
module `M` with the grading shifted up by `a`, whose component of degree `n` is the component
of degree `n - a` of `M`, and a morphism is shifted to the same linear map.

Convention: `M⟦a⟧` is the module written `M{a}` in the source; an element of degree `n` of `M` has degree `n + a` in `M⟦a⟧`.

See more: khovanov-lauda-i p.25 -/
instance instHasShift : HasShift (GradedModuleCatB 𝒜) ℤ :=
  hasShiftMk (GradedModuleCatB 𝒜) ℤ
    { F := shiftFunctor 𝒜
      zero := NatIso.ofComponents (fun M => shiftZeroIso M) (fun _ => rfl)
      add := fun a b => NatIso.ofComponents (fun M => shiftAddIso M a b) (fun _ => rfl)
      assoc_hom_app := fun a b c M => hom_ext_apply fun x =>
        (eqToHom_val_apply (congrArg (shift · M) (add_assoc a b c)) x).symm
      zero_add_hom_app := fun a M => hom_ext_apply fun x =>
        (eqToHom_val_apply (congrArg (shift · M) (zero_add a)) x).symm
      add_zero_hom_app := fun a M => hom_ext_apply fun x =>
        (eqToHom_val_apply (congrArg (shift · M) (add_zero a)) x).symm }

end GradedModuleCatB
