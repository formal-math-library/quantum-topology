import Canon.Topology.ConfigurationSpace.Maps
import Canon.Topology.FiberBundle.Classical
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fibrations of Fadell and Neuwirth

Forgetting the last points of a configuration in a manifold of dimension at least two with
finitely many points removed is a locally trivial fibre space, and has a section over one point
when something was removed.
-/

open Function Set

universe u

namespace RefAgreement.Braid

/-- **Fadell–Neuwirth.** `M` is a connected Hausdorff space, each of whose points has an open
neighbourhood homeomorphic to an open subset of `ℝ^k`, with `k ≥ 2`; `Q` is the range of the
pairwise distinct points `q`; the configurations of `j` points of a space are the injective
`j`-tuples. For every `n`: keeping the first `r ≤ n` points of a configuration of `n` points of
`M ∖ Q` is a fibre bundle whose fibre is the configurations of `n - r` points of `M ∖ (Q ∪ A)`,
for every set `A` of `r` points outside `Q`; for `n > 1` the first point is a fibre bundle over
`M ∖ Q` with fibre the configurations of `n - 1` points of `M ∖ (Q ∪ {a})`, for every `a` outside
`Q`; and for `n > 1` and `m ≥ 1` it has a continuous section.

Catalogue: qt-thm-w-ref-add-fadellneuwirthfibration -/
theorem fadellNeuwirth_fibration {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (k : ℕ) (hk : 2 ≤ k)
    (hM : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∃ V : Set (EuclideanSpace ℝ (Fin k)), IsOpen V ∧ Nonempty (U ≃ₜ V))
    {m : ℕ} (q : Fin m → M) (hq : Injective q) (n : ℕ) :
    (∀ (r : ℕ) (hr : r ≤ n) (A : Finset M), A.card = r → (∀ a ∈ A, a ∉ range q) →
      Bundle.IsFiberBundle
        (TopCat.configurationSpace (Fin (n - r)) ((range q ∪ (A : Set M))ᶜ : Set M))
        (fun p : TopCat.configurationSpace (Fin n) ((range q)ᶜ : Set M) =>
          (⟨p.1 ∘ Fin.castLE hr, p.2.comp (Fin.castLE_injective hr)⟩ :
            TopCat.configurationSpace (Fin r) ((range q)ᶜ : Set M)))) ∧
    (∀ hn : 1 < n, ∀ a : M, a ∉ range q →
      Bundle.IsFiberBundle
        (TopCat.configurationSpace (Fin (n - 1)) ((range q ∪ {a})ᶜ : Set M))
        (fun p : TopCat.configurationSpace (Fin n) ((range q)ᶜ : Set M) =>
          p.1 ⟨0, Nat.zero_lt_one.trans hn⟩)) ∧
    (∀ hn : 1 < n, 1 ≤ m →
      ∃ s : C(((range q)ᶜ : Set M), TopCat.configurationSpace (Fin n) ((range q)ᶜ : Set M)),
        ∀ x, (s x).1 ⟨0, Nat.zero_lt_one.trans hn⟩ = x) :=
  sorry

end RefAgreement.Braid
