/-
Bundles with a real affine space of countable dimension as fibre: the globally trivial ones, and
homeomorphisms.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Real
import Mathlib.Topology.FiberBundle.Trivialization

open Bundle

namespace ComplementaryLemmas

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map `f : X → Y` with a homeomorphism `X ≃ Y × F` over `Y` has a trivialization with fibre `F`
over all of `Y`. -/
theorem exists_trivialization_of_homeomorph {F : Type*} [TopologicalSpace F] {f : X → Y}
    (e : X ≃ₜ Y × F) (h : ∀ x, (e x).1 = f x) (y : Y) : ∃ t : Trivialization F f, y ∈ t.baseSet :=
  ⟨{ toOpenPartialHomeomorph := e.toOpenPartialHomeomorph
     baseSet := Set.univ
     open_baseSet := isOpen_univ
     source_eq := rfl
     target_eq := Set.univ_prod_univ.symm
     proj_toFun := fun x _ => h x }, Set.mem_univ y⟩

/-- A homeomorphism is a bundle whose fibre is the affine space of dimension zero. -/
theorem exists_trivialization_zero {f : X → Y} (e : X ≃ₜ Y) (h : ∀ x, e x = f x) :
    ∃ κ : Set ℕ, ∀ y : Y, ∃ t : Trivialization (κ → ℝ) f, y ∈ t.baseSet :=
  ⟨∅, exists_trivialization_of_homeomorph
    { toFun := fun x => (e x, 0)
      invFun := fun p => e.symm p.1
      left_inv := e.symm_apply_apply
      right_inv := fun p => Prod.ext (e.apply_symm_apply p.1) (Subsingleton.elim _ _) } h⟩

end ComplementaryLemmas
