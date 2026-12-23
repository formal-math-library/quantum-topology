import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Functions on a group with finitely many independent translates

The complex functions on a group `K` whose two-sided translates `x ↦ f(k x l)` span a
finite-dimensional space form an algebra, which contains the entries of every finite-dimensional
representation of `K`.

## Main results

* `ComplementaryLemmas.finiteTranslates`: the algebra of these functions.
* `ComplementaryLemmas.mem_finiteTranslates_of_left`: it is enough that the left translates of a function
  span a finite-dimensional space.
* `ComplementaryLemmas.entry_mem_finiteTranslates`: the entries of a matrix representation lie in it.
-/

namespace ComplementaryLemmas

/-- The translates of `f` span a finite-dimensional space if they lie in one. -/
theorem finiteDimensional_span_translates {K : Type*} [Group K] {f : K → ℂ}
    {S : Submodule ℂ (K → ℂ)} (hS : S.FG) (h : ∀ k l : K, (fun x => f (k * x * l)) ∈ S) :
    FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun (k : K × K) (x : K) => f (k.1 * x * k.2))) := by
  have := Module.Finite.iff_fg.2 hS
  exact Submodule.finiteDimensional_of_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => h k.1 k.2))

/-- The algebra of the complex functions `f` on a group `K` whose translates `x ↦ f(k x l)` span a
finite-dimensional space. -/
def finiteTranslates (K : Type*) [Group K] : Subalgebra ℂ (K → ℂ) where
  carrier := {f | FiniteDimensional ℂ
    (Submodule.span ℂ (Set.range fun (k : K × K) (x : K) => f (k.1 * x * k.2)))}
  mul_mem' hf hg := finiteDimensional_span_translates
    (Submodule.FG.mul (Module.Finite.iff_fg.1 hf) (Module.Finite.iff_fg.1 hg)) fun k l =>
      Submodule.mul_mem_mul (Submodule.subset_span ⟨(k, l), rfl⟩)
        (Submodule.subset_span ⟨(k, l), rfl⟩)
  add_mem' hf hg := finiteDimensional_span_translates
    (Submodule.FG.sup (Module.Finite.iff_fg.1 hf) (Module.Finite.iff_fg.1 hg)) fun k l =>
      Submodule.add_mem_sup (Submodule.subset_span ⟨(k, l), rfl⟩)
        (Submodule.subset_span ⟨(k, l), rfl⟩)
  algebraMap_mem' c := finiteDimensional_span_translates
    (Submodule.fg_span_singleton fun _ => c) fun _ _ => Submodule.mem_span_singleton_self _

/-- A function whose left translates `x ↦ f(k x)` span a finite-dimensional space `W` lies in the
algebra: `f(k x l)` is the value at `l` of the translate by `x` of an element of `W`. -/
theorem mem_finiteTranslates_of_left {K : Type*} [Group K] {f : K → ℂ}
    (h : (Submodule.span ℂ (Set.range fun k x : K => f (k * x))).FG) : f ∈ finiteTranslates K := by
  set W := Submodule.span ℂ (Set.range fun k x : K => f (k * x))
  have := Module.Finite.iff_fg.2 h
  have hW : ∀ x : K, ∀ w ∈ W, (fun y => w (x * y)) ∈ W := fun x w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨k, rfl⟩ := hw
      exact Submodule.subset_span ⟨k * x, funext fun y => congrArg f (mul_assoc k x y)⟩
    | zero => exact zero_mem _
    | add u v _ _ hu hv => exact add_mem hu hv
    | smul a u _ hu => exact Submodule.smul_mem _ a hu
  let B : W →ₗ[ℂ] Module.Dual ℂ W →ₗ[ℂ] K → ℂ :=
    LinearMap.mk₂ ℂ (fun w e x => e ⟨_, hW x w w.2⟩)
      (fun u v e => funext fun x => map_add e ⟨_, hW x u u.2⟩ ⟨_, hW x v v.2⟩)
      (fun a w e => funext fun x => map_smul e a ⟨_, hW x w w.2⟩)
      (fun _ _ _ => rfl) fun _ _ _ => rfl
  refine finiteDimensional_span_translates (f := f) (S := Submodule.map₂ B ⊤ ⊤)
    (Submodule.FG.map₂ B Module.Finite.fg_top Module.Finite.fg_top) fun k l => ?_
  have h1 : (fun x => f (k * x * l)) =
      B ⟨_, Submodule.subset_span ⟨k, rfl⟩⟩ (LinearMap.proj l ∘ₗ W.subtype) :=
    funext fun x => congrArg f (mul_assoc k x l)
  rw [h1]
  exact Submodule.apply_mem_map₂ B Submodule.mem_top Submodule.mem_top

/-- The entries of a finite-dimensional matrix representation have finitely many independent
translates. -/
theorem entry_mem_finiteTranslates {K n : Type*} [Group K] [Fintype n] [DecidableEq n]
    (ρ : K →* Matrix n n ℂ) (i j : n) : (fun k => ρ k i j) ∈ finiteTranslates K := by
  refine finiteDimensional_span_translates (f := fun k => ρ k i j) (S := Submodule.span ℂ
    (Set.range fun (p : n × n) (x : K) => ρ x p.1 p.2))
    (Submodule.fg_span (Set.finite_range _)) fun k l => ?_
  have h : (fun x => ρ (k * x * l) i j) =
      ∑ p : n × n, (ρ k i p.1 * ρ l p.2 j) • fun x => ρ x p.1 p.2 := funext fun x => by
    simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)

end ComplementaryLemmas
