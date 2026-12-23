import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Split extensions with free kernel and unique combed products

The two properties by which pure braid groups are combed: a homomorphism with a section whose
kernel is free, and a list of subgroups whose products in descending order give each element
once.

## Main definitions

* `RefAgreement.Braid.IsFreeSplitExtension m p s i`: `p` is split by `s` and has as kernel the
  image of `i`, free of rank `m`, and the group is the semidirect product.
* `RefAgreement.Braid.IsUniqueDescendingProduct S`: each element is a product `b (n-1) ⋯ b 0`
  with `b k ∈ S k` in one way only.
-/

open Function

namespace RefAgreement.Braid

variable {G Q K : Type*} [Group G] [Group Q] [Group K]

/-- A split extension `1 → F → G ⇆ Q → 1` of `Q` by a free group `F` of rank `m`: `p : G →* Q` is
surjective with section `s`, its kernel is the image of the injective `i`, this kernel is free of
rank `m`, and `G` is the semidirect product of the free group and `Q` for the action by
conjugation through `s`, by `(x, y) ↦ ψ x * s y` for an identification `ψ` of the free group with
the kernel.

See more: cdm-vassiliev-book p.361
See more: cdm-vassiliev-book p.362 -/
def IsFreeSplitExtension (m : ℕ) (p : G →* Q) (s : Q →* G) (i : K →* G) : Prop :=
  p.comp s = MonoidHom.id Q ∧ Surjective p ∧ Injective i ∧ p.ker = i.range ∧
    Nonempty (FreeGroup (Fin m) ≃* p.ker) ∧
      ∃ (φ : Q →* MulAut (FreeGroup (Fin m))) (ψ : FreeGroup (Fin m) →* G),
        Injective ψ ∧ ψ.range = p.ker ∧ (∀ y x, ψ (φ y x) = s y * ψ x * (s y)⁻¹) ∧
          ∃ e : FreeGroup (Fin m) ⋊[φ] Q ≃* G, ∀ x y, e ⟨x, y⟩ = ψ x * s y

/-- Every element of the group is a product `b (n-1) * ⋯ * b 0` with `b k` in the subgroup `S k`
in one way only, as a combed pure braid is.

See more: cdm-vassiliev-book p.362
Convention: the subgroups are numbered from `0`. -/
def IsUniqueDescendingProduct {n : ℕ} (S : Fin n → Subgroup G) : Prop :=
  ∀ x : G, ∃! b : Fin n → G, (∀ k, b k ∈ S k) ∧ ((List.ofFn b).reverse).prod = x

end RefAgreement.Braid
