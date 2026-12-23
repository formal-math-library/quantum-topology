/-
Covectors and values of standard handlebodies from those of their handles.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Towers of handles

A standard handlebody is a ball with handles added one at a time, so two equations at each
handle give the two values on a standard handlebody of the vectors coloured by bundles: the
handlebody is a multiple of the sum over the tuples of holonomies of its handles, and its dual
takes the vectors of all these tuples to one value. A sum over tuples is a sum over the
classes they give, each weighted by the number of its tuples.

## Main results

* `FusionFieldTheory.Handles.exists_eq_smul_sum_tuples`: **the handlebody.**
* `FusionFieldTheory.Handles.exists_apply_eq_smul`: **the dual handlebody.**
* `FusionFieldTheory.Handles.sum_comp_eq_smul_finsum`: tuples as weighted classes.
-/

namespace FusionFieldTheory.Handles

variable {k : Type*} [Field k] {G : Type*} [Fintype G] {V : ℕ → Type*}
  [∀ g, AddCommGroup (V g)] [∀ g, Module k (V g)]

/-- **The handlebody**: when each of `n` handles takes the vector of a tuple of holonomies to one
multiple of the sum over the tuples extending it, the handlebody is a multiple of the sum over all
tuples. -/
theorem exists_eq_smul_sum_tuples (n : ℕ) (h : ∀ g, V g) (w : ∀ g, V g →ₗ[k] V (g + 1))
    (b : ∀ g, (Fin g → G) → V g) (h₀ : ∃ c : k, h 0 = c • b 0 Fin.elim0)
    (hw : ∀ g < n, h (g + 1) = w g (h g))
    (hb : ∀ g < n, ∃ c : k, ∀ x, w g (b g x) = c • ∑ y, b (g + 1) (Fin.snoc x y)) :
    ∃ c : k, h n = c • ∑ x, b n x := by
  induction n with
  | zero =>
    obtain ⟨c, hc⟩ := h₀
    exact ⟨c, by simp [hc, Subsingleton.elim (default : Fin 0 → G) Fin.elim0]⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih (fun g hg => hw g (hg.trans n.lt_succ_self))
      fun g hg => hb g (hg.trans n.lt_succ_self)
    obtain ⟨c', hc'⟩ := hb n n.lt_succ_self
    refine ⟨c * c', ?_⟩
    rw [hw n n.lt_succ_self, hc, map_smul, map_sum, mul_smul]
    congr 1
    simp_rw [hc', ← Finset.smul_sum]
    congr 1
    rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1) => G), Fintype.sum_prod_type,
      Finset.sum_comm]
    rfl

omit [Fintype G] in
/-- **The dual handlebody**: when each of `n` handles takes the vector of a tuple to one multiple
of that of the tuple without its last holonomy, the dual handlebody takes the vectors of all
tuples to one value. -/
theorem exists_apply_eq_smul {M : Type*} [AddCommGroup M] [Module k M] (m : M) (n : ℕ)
    (e : ∀ g, V g →ₗ[k] M) (w : ∀ g, V (g + 1) →ₗ[k] V g) (b : ∀ g, (Fin g → G) → V g)
    (h₀ : ∃ d : k, e 0 (b 0 Fin.elim0) = d • m) (he : ∀ g < n, e (g + 1) = (e g).comp (w g))
    (hb : ∀ g < n, ∃ c : k, ∀ x, w g (b (g + 1) x) = c • b g (Fin.init x)) :
    ∃ d : k, ∀ x, e n (b n x) = d • m := by
  induction n with
  | zero =>
    obtain ⟨d, hd⟩ := h₀
    exact ⟨d, fun x => by rw [Subsingleton.elim x Fin.elim0, hd]⟩
  | succ n ih =>
    obtain ⟨d, hd⟩ := ih (fun g hg => he g (hg.trans n.lt_succ_self))
      fun g hg => hb g (hg.trans n.lt_succ_self)
    obtain ⟨c, hc⟩ := hb n n.lt_succ_self
    exact ⟨c * d, fun x => by
      rw [he n n.lt_succ_self, LinearMap.comp_apply, hc, map_smul, hd, smul_smul]⟩

omit [Fintype G] in
/-- **Tuples as classes**: when every class in the range of a map has `N` times its weight of
preimages, the sum over the preimages is `N` times the weighted sum over the range. -/
theorem sum_comp_eq_smul_finsum {X Y M : Type*} [Fintype X] [AddCommGroup M] [Module k M]
    (σ : X → Y) (b : Y → M) (N : k) (weight : Y → k)
    (hσ : ∀ y ∈ Set.range σ, (Nat.card {x // σ x = y} : k) = N * weight y) :
    ∑ x, b (σ x) = N • ∑ᶠ y ∈ Set.range σ, weight y • b y := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.finite_range σ), Finset.smul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := (Set.finite_range σ).toFinset) (g := σ)
      fun x _ => by simp]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [smul_smul, ← hσ y (by simpa using hy), Finset.sum_congr rfl (g := fun _ => b y)
    fun x hx => by rw [(Finset.mem_filter.1 hx).2], Finset.sum_const, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Nat.cast_smul_eq_nsmul]

end FusionFieldTheory.Handles
