/-
Dual bases under adjoint projections.
-/
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Dual bases under adjoint projections

Let `P` pair `V` with `V'` and let projections `π` onto `S` and `π'` onto `S'` be adjoint for `P`.
Then `P` restricted to `S` and `S'` is perfect when `P` is, and the projections of dual bases of
`V` and `V'` have the same tensor as dual bases of `S` and `S'`.

* `LinearMap.isPerfPair_domRestrict₁₂`: the restriction is perfect.
* `LinearMap.sum_bilinear_proj_eq_sum`: the two tensors give equal sums in any bilinear map.
-/

namespace LinearMap

variable {k V V' X : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V']
  [Module k V'] [AddCommGroup X] [Module k X] {P : V →ₗ[k] V' →ₗ[k] k} {S : Submodule k V}
  {S' : Submodule k V'} {π : V →ₗ[k] V} {π' : V' →ₗ[k] V'}

/-- A pairing that separates the points restricts to a perfect pairing of the ranges of adjoint
projections. -/
theorem isPerfPair_domRestrict₁₂ [FiniteDimensional k S] (hπ : IsProj S π) (hπ' : IsProj S' π')
    (had : ∀ v v', P (π v) v' = P v (π' v')) (hl : Function.Injective P)
    (hr : Function.Injective P.flip) : (P.domRestrict₁₂ S S').IsPerfPair := by
  refine IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun s hs => ?_)
    ((injective_iff_map_eq_zero _).2 fun s' hs' => ?_)
  · refine Subtype.ext (hl (LinearMap.ext fun v' => ?_))
    rw [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, ← hπ.map_id s.1 s.2, had]
    exact LinearMap.congr_fun hs ⟨π' v', hπ'.map_mem v'⟩
  · refine Subtype.ext (hr (LinearMap.ext fun v => ?_))
    rw [flip_apply, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply,
      ← hπ'.map_id s'.1 s'.2, ← had]
    exact LinearMap.congr_fun hs' ⟨π v, hπ.map_mem v⟩

/-- **The projections of dual bases are as good as dual bases of the ranges.** -/
theorem sum_bilinear_proj_eq_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (hπ : IsProj S π) (hπ' : IsProj S' π')
    (had : ∀ v v', P (π v) v' = P v (π' v')) (e : ι → V) (e' : Module.Basis ι k V')
    (he : ∀ i j, P (e i) (e' j) = (Pi.single i 1 : ι → k) j) (b : Module.Basis κ k S) (b' : κ → S')
    (hb : ∀ a a', P (b a).1 (b' a').1 = (Pi.single a 1 : κ → k) a') (β : V →ₗ[k] V' →ₗ[k] X) :
    ∑ i, β (π (e i)) (π' (e' i)) = ∑ a, β (b a).1 (b' a).1 := by
  have hS : ∀ i, π (e i) = ∑ a, P (e i) (b' a).1 • (b a).1 := by
    intro i
    have hrepr := congrArg Subtype.val (b.sum_repr ⟨π (e i), hπ.map_mem _⟩).symm
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hrepr
    refine hrepr.trans (Finset.sum_congr rfl fun a _ => congrArg (fun c => c • (b a).1) ?_)
    calc b.repr ⟨π (e i), hπ.map_mem _⟩ a
        = P (∑ a', b.repr ⟨π (e i), hπ.map_mem _⟩ a' • (b a').1) (b' a).1 := by
          simp [hb, Pi.single_apply]
      _ = P (π (e i)) (b' a).1 := by rw [← hrepr]
      _ = _ := by rw [had, hπ'.map_id _ (b' a).2]
  have hT : ∀ x : V', ∑ i, P (e i) x • e' i = x := by
    intro x
    conv_rhs => rw [← e'.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => congrArg (fun c => c • e' i) ?_
    conv_lhs => rw [← e'.sum_repr x]
    simp only [map_sum, map_smul, he]
    simp [Pi.single_apply]
  simp_rw [hS, map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrArg (fun x => β (b a).1 (π' x)) (hT (b' a).1)
  simp only [map_sum, map_smul, hπ'.map_id _ (b' a).2] at h
  exact h

end LinearMap
