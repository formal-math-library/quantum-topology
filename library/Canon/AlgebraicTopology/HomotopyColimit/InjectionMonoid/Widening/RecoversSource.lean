import Canon.AlgebraicTopology.HomotopyColimit.InjectionMonoid.Sanity

open CategoryTheory

namespace InjectionMonoid

/-- The permutation of `ω` that swaps `2k` and `2k + 1` for every `k`: it moves every point, so
it lies in `Perm ω` but not in `Σ∞`.

Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
def pairSwap : Equiv.Perm ℕ :=
  Function.Involutive.toPerm (fun n ↦ if n % 2 = 0 then n + 1 else n - 1) fun n ↦ by
    dsimp only
    split_ifs <;> omega

/-- The image of `Σ∞` (the permutations of `ω` that move finitely many points) under `ofPerm` is
exactly the set of elements of `M` that are bijective and move
finitely many points: restricted to `Σ∞`, `ofPerm` is the inclusion `Σ∞ ⊆ M`, with nothing of
`M` beyond it.
See more: Dugger, A primer on homotopy colimits, p. 101, prose, where `Σ∞` is regarded as a
submonoid of `M`.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
theorem ofPerm_finiteSupport_iff (α : InjectionMonoid) :
    (∃ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite ∧ ofPerm σ = α) ↔
      Function.Surjective (α.1 : ℕ → ℕ) ∧ {i | (α.1 : ℕ → ℕ) i ≠ i}.Finite := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ.surjective, hσ⟩
  · rintro ⟨hs, hf⟩
    exact ⟨Equiv.ofBijective (α.1 : ℕ → ℕ) ⟨α.2, hs⟩, hf, Subtype.ext rfl⟩

/-- Each finite symmetric group `Σₙ`, acting on the first `n` points of `ω` and fixing the rest,
goes by `ofPerm` into the finitely moving bijections of `M`, the image of `Σ∞ = ⋃ Σₙ`.
See more: Dugger, A primer on homotopy colimits, p. 101, prose, where `Σ∞` is regarded as a
submonoid of `M`.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
theorem ofPerm_extendDomain_finiteSupport (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Function.Surjective ((ofPerm (σ.extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) ∧
      {i | ((ofPerm (σ.extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) i ≠ i}.Finite :=
  ⟨(σ.extendDomain Fin.equivSubtype).surjective, (Set.finite_Iio n).subset fun i hi ↦ by
    by_contra h
    exact hi (Equiv.Perm.extendDomain_apply_not_subtype _ _ h)⟩

/-- The transposition of the points `1` and `3` of `Σ₃ ⊆ Σ∞` (here `0` and `2`) goes by `ofPerm`
to the element of `M` that sends `0` to `2`, `2` to `0` and fixes `1` and `3` (source: `2`, `4`).
See more: Dugger, A primer on homotopy colimits, p. 101, prose, where `Σ∞` is regarded as a
submonoid of `M`.
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
theorem ofPerm_extendDomain_swap_values :
    ((ofPerm ((Equiv.swap (0 : Fin 3) 2).extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) 0 = 2 ∧
      ((ofPerm ((Equiv.swap (0 : Fin 3) 2).extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) 2 = 0 ∧
      ((ofPerm ((Equiv.swap (0 : Fin 3) 2).extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) 1 = 1 ∧
      ((ofPerm ((Equiv.swap (0 : Fin 3) 2).extendDomain Fin.equivSubtype)).1 : ℕ → ℕ) 3 = 3 := by
  decide

/-- Outside `Σ∞`: `ofPerm` also accepts `pairSwap`, which moves infinitely many points of `ω`,
and its image is not the image of any element of `Σ∞` (any permutation moving only finitely many
points). So `Perm ω` contains an element showing that the domain of `ofPerm` is wider than the
source's `Σ∞`.
See more: Dugger, A primer on homotopy colimits, p. 101 (prose).
Catalogue: ht-def-the-monoid-m-of-injective-self-maps-of-and-its-action-on-x. -/
theorem ofPerm_pairSwap_not_finiteSupport :
    ¬ ∃ σ : Equiv.Perm ℕ, {i | σ i ≠ i}.Finite ∧ ofPerm σ = ofPerm pairSwap := by
  rintro ⟨σ, hσ, h⟩
  obtain rfl := ofPerm_injective h
  refine Set.infinite_univ (hσ.subset fun i _ ↦ ?_)
  show (if i % 2 = 0 then i + 1 else i - 1) ≠ i
  split_ifs <;> omega

end InjectionMonoid

