import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Opposite

/-!
# The graded Hom space of two graded bimodules

Let `R` be a ring and let `M` and `N` be `R`-bimodules, with the left action written `r • m` and
the right action written `MulOpposite.op r • m`, carrying gradings `ℳ` and `𝒩` by the integers.
A bimodule map `M → N` is homogeneous of degree `i` when it sends `ℳ j` into `𝒩 (j + i)` for
every `j`, that is, when it is a degree-zero map from `M` to the shift `N(i)`. The graded Hom
space collects the homogeneous bimodule maps of all degrees.

## Main definitions

* `GradedBimod.shift`: the shifted grading `N(i)`, with `N(i)^j = N^(j + i)`.
* `GradedBimod.Hom`: the additive group `Hom(M, N)` of bimodule maps of degree zero.
* `GradedBimod.GradedHom`: the graded Hom space `Hom^•(M, N) = ⨁ i, Hom(M, N(i))`.
* `GradedBimod.GradedHom.component`: the part of degree `i` of an element.
-/

namespace GradedBimod

open MulOpposite

/-- The `i`-fold shift `N(i)` of a grading `𝒩` by the integers: its piece of degree `j` is the
piece of `𝒩` of degree `j + i`. -/
def shift {N : Type*} [AddCommGroup N] (𝒩 : ℤ → AddSubgroup N) (i : ℤ) : ℤ → AddSubgroup N :=
  fun j ↦ 𝒩 (j + i)

/-- The additive group `Hom(M, N)` of bimodule maps of degree zero: the additive maps `M → N`
that commute with the left and with the right action of `R` and send each piece `ℳ j` into the
piece `𝒩 j` of the same degree. -/
def Hom (R : Type*) [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N] (ℳ : ℤ → AddSubgroup M)
    (𝒩 : ℤ → AddSubgroup N) : AddSubgroup (M →+ N) where
  carrier := {f | (∀ (r : R) (m : M), f (r • m) = r • f m) ∧
    (∀ (r : R) (m : M), f (op r • m) = op r • f m) ∧ ∀ j : ℤ, ∀ m ∈ ℳ j, f m ∈ 𝒩 j}
  add_mem' {f g} hf hg :=
    ⟨fun r m ↦ by rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf.1, hg.1, smul_add],
      fun r m ↦ by rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, hf.2.1, hg.2.1, smul_add],
      fun j m hm ↦ add_mem (hf.2.2 j m hm) (hg.2.2 j m hm)⟩
  zero_mem' :=
    ⟨fun r m ↦ by rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero],
      fun r m ↦ by rw [AddMonoidHom.zero_apply, AddMonoidHom.zero_apply, smul_zero],
      fun j m _ ↦ zero_mem (𝒩 j)⟩
  neg_mem' {f} hf :=
    ⟨fun r m ↦ by rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hf.1, smul_neg],
      fun r m ↦ by rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hf.2.1, smul_neg],
      fun j m hm ↦ neg_mem (hf.2.2 j m hm)⟩

variable (R : Type*) [Ring R] {M N : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
  [AddCommGroup N] [Module R N] [Module Rᵐᵒᵖ N]

/-- The graded Hom space `Hom^•(M, N)` of two graded bimodules `M` and `N` over a ring `R`: the
direct sum, over all integers `i`, of the groups `Hom(M, N(i))` of degree-zero bimodule maps from
`M` to the `i`-fold shift of `N`. Its elements are the finitely supported families `(f_i)` of
bimodule maps with `f_i (ℳ j) ⊆ 𝒩 (j + i)` for all `j`.

See more: elias-williamson-hodge-soergel p.16
Convention: wider than the source: `ℳ` and `𝒩` may be any families of additive subgroups indexed by the integers, `R` needs no grading and no finite generation is asked; for the gradings of two graded bimodules over a graded ring this is the source's direct sum. -/
def GradedHom (ℳ : ℤ → AddSubgroup M) (𝒩 : ℤ → AddSubgroup N) : Type _ :=
  DirectSum ℤ fun i ↦ Hom R ℳ (shift 𝒩 i)

namespace GradedHom

variable {R} {ℳ : ℤ → AddSubgroup M} {𝒩 : ℤ → AddSubgroup N}

instance : AddCommGroup (GradedHom R ℳ 𝒩) :=
  inferInstanceAs (AddCommGroup (DirectSum ℤ _))

/-- The part of degree `i` of an element of `Hom^•(M, N)`, as an additive map `M → N`. -/
def component (x : GradedHom R ℳ 𝒩) (i : ℤ) : M →+ N :=
  ((show DirectSum ℤ _ from x) i).1

end GradedHom

end GradedBimod
