/-
The formal series module V_h inside the h-adic quantized enveloping algebra.
-/
import Canon.Lemmas.Checks.Hadic.FormalBasis
import Canon.Lemmas.Checks.TopologicalPBW

/-!
# The formal series module `V_h` of `U_h(𝔤)`

Let `e_h(n)` be the topological basis of `U_h(𝔤)` attached to a reduced word of the longest element
of the Weyl group, and `‖n‖` the sum of all exponents of `e_h(n)`.  The closure `V_h` of the span of
the elements `h^‖n‖ e_h(n)` is a module of formal series: every family of power series is the family
of coordinates of exactly one element of it.

## Main results

* `Checks.FormalSeriesModule.exists_linearEquiv_closure_span`: the coordinates on `V_h`.
-/

open PowerSeries Hadic QuantumGroup

namespace Checks.FormalSeriesModule

/-- The span and the convergent span of a family have the same closure. -/
theorem closure_span_eq_closure_convergentSpan {k V ι : Type*} [CommRing k] [AddCommGroup V]
    [Module k⟦X⟧ V] (b : ι → V) :
    closure k (Submodule.span k⟦X⟧ (Set.range b)) = closure k (convergentSpan k b) := by
  classical
  have hle : Submodule.span k⟦X⟧ (Set.range b) ≤ convergentSpan k b := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, isZeroConvergent_of_eq_zero k {i} fun j hj =>
      Pi.single_eq_of_ne (by simpa using hj) _, ?_⟩
    simpa using hasSum_of_eq_zero k (x := fun j => (Pi.single i 1 : ι → k⟦X⟧) j • b j) {i}
      fun j hj => by rw [Pi.single_eq_of_ne (by simpa using hj), zero_smul]
  refine le_antisymm (fun x hx n => ?_) fun x hx n => ?_
  · obtain ⟨v, hv, h⟩ := hx n
    exact ⟨v, hle hv, h⟩
  · obtain ⟨v, ⟨a, -, hv⟩, y, hy⟩ := hx n
    obtain ⟨F, hF⟩ := hv n
    obtain ⟨z, hz⟩ := hF F subset_rfl
    exact ⟨∑ i ∈ F, a i • b i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩), y + z, by
        rw [smul_add, ← hy, ← hz, sub_add_sub_cancel]⟩

variable {I : Type*} [Fintype I] {k : Type*} [Field k] {w : List I}

/-- The sum `‖n‖` of all exponents of the monomial `e_h(n)`. -/
def size (n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ)) : ℕ :=
  ∑ r, n.1 r + ∑ i, n.2.1 i + ∑ r, n.2.2 r

/-- The powers `h^‖n‖` are `0`-convergent: there are finitely many `n` of a given size. -/
theorem isZeroConvergent_X_pow_size :
    IsZeroConvergent k fun n : (Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) =>
      (X : k⟦X⟧) ^ size n := fun m => by
  classical
  refine Set.Finite.subset ((Set.finite_Iic fun _ : Fin w.length => m).prod
    ((Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : I => m)).prod
      (Set.finite_Iic fun _ : Fin w.length => m))) fun n hn => ?_
  have hlt : size n < m := by
    by_contra! h
    exact hn ⟨X ^ (size n - m), by rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' h]⟩
  have h1 := fun r => Finset.single_le_sum (f := n.1) (fun _ _ => zero_le) (Finset.mem_univ r)
  have h2 := fun i => Finset.single_le_sum (f := n.2.1) (fun _ _ => zero_le) (Finset.mem_univ i)
  have h3 := fun r => Finset.single_le_sum (f := n.2.2) (fun _ _ => zero_le) (Finset.mem_univ r)
  unfold size at hlt
  exact ⟨fun r => (h1 r).trans (show _ ≤ m by omega),
    fun i => (h2 i).trans (show _ ≤ m by omega), fun r => (h3 r).trans (show _ ≤ m by omega)⟩

variable [DecidableEq I] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- **The closure `V_h` of the span of the elements `h^‖n‖ e_h(n)`** is the module of all families
of power series: the family `c` stands for the sum `∑ cₙ h^‖n‖ e_h(n)`, and every element of `V_h`
is such a sum in exactly one way. -/
theorem exists_linearEquiv_closure_span (ht : constantCoeff t ≠ 0) (hw : C.IsLongestWord w) :
    ∃ f : ((Fin w.length → ℕ) × (I →₀ ℕ) × (Fin w.length → ℕ) → k⟦X⟧) ≃ₗ[k⟦X⟧]
        closure k (Submodule.span k⟦X⟧
          (Set.range fun n => (X : k⟦X⟧) ^ size n • UhB.pbwElement k C t w n)),
      ∀ c, HasSum k (fun n => c n • (X : k⟦X⟧) ^ size n • UhB.pbwElement k C t w n)
        (f c : UhB k C t) := by
  rw [closure_span_eq_closure_convergentSpan]
  obtain ⟨f, hf, -⟩ := HadicFormalBasis.exists_linearEquiv_closure
    (isTopologicalBasis_pbwElement k C ht hw) isZeroConvergent_X_pow_size
    fun _ => pow_ne_zero _ X_ne_zero
  exact ⟨f, hf⟩

end Checks.FormalSeriesModule
