import Canon.Braid.Dehornoy.Statements
import Canon.Lemmas.Braid.Dehornoy.Uncountable

/-!
# Proof that the Dehornoy ordering left-orders the braid groups

The relation `DehornoyLT` is a strict total order that is invariant under multiplication on the
left. Irreflexivity is Property A, transitivity is the closure of the `σ`-positive braids under
product, and comparability is Property C.

The ordering is computable: two words are compared by the sign function `Braid.dehornoySign`
evaluated on the inverse of the first word followed by the second. From three strands on there
are uncountably many left-orderings: the positive cone of the Dehornoy ordering is changed
inside the subgroup of the last two generators, a copy of the braid group on three strands,
which has a family of positive cones indexed by the real numbers.
-/

namespace Braid

namespace BraidGroup

/-- The braid group is left-orderable, the Dehornoy ordering is a computable left-ordering of
it, and from three strands on it has uncountably many left-orderings.

Route: as in the source (Clay, Rolfsen), the three order axioms are read off from the properties
of the set of `σ`-positive braids: it is closed under product
(`Braid.BraidGroup.IsSigmaPositive.mul`), it does not contain the trivial braid (Property A,
`Braid.BraidGroup.not_isSigmaPositive_one`), and every non-trivial braid or its inverse lies in
it (Property C, `Braid.BraidGroup.isSigmaPositive_or_isSigmaNegative_or_eq_one`). Departures: the
source proves these two properties for three strands only (its Theorem 7.13 and Problem 7.14)
and refers to the monograph of Dehornoy, Dynnikov, Rolfsen and Wiest for the other braid groups;
here Property A is proved for every number of strands by Larue's argument on Artin's action on a
free group (`Braid.BraidGroup.mk_mk_ne_one_of_pos`), where Problem 7.14 has another action on it,
and Property C by handle reduction in a finite set of divisors of a power of Garside's half twist
(`Braid.BraidGroup.eq_one_or_exists_pos`). The source's second proof that all braid groups are
left-orderable, from their action on the boundary of a hyperbolic surface (its Theorem 7.23), is
not needed, nor is what it cites, as the Dehornoy ordering is a left-ordering. The source does not
prove the computability. Here two words are compared by the sign function
`Braid.dehornoySign` on the inverse of the first followed by the second
(`Braid.BraidGroup.dehornoyCompare_eq_true_iff`, resting on Larue's lemma through
`Braid.BraidGroup.dehornoySign_eq_one_iff`), and this comparison is computable
(`Braid.BraidGroup.computable₂_dehornoyCompare`).
The left-orderings are counted by `Braid.BraidGroup.not_countable_leftInvariant`, in place of the
source's theorem that no group has countably infinitely many (Linnell, its Theorem 10.38): the braid
group on three strands acts on the plane `ℤ × ℤ` by affine maps (`Braid.BraidGroup.toAffine`),
and comparing braids by their exponent sum, then by a linear form of slope `t` on the
translation part, then by the Dehornoy ordering gives a positive cone
`Braid.BraidGroup.threeCone t` for every real number `t`, different numbers giving different
cones (`Braid.BraidGroup.threeCone_injective`); the last two generators span a copy of that group
in the braid group on at least three strands (`Braid.BraidGroup.shift_injective`) that is convex
for the Dehornoy ordering (`Braid.BraidGroup.mul_pos_of_notMem_range_shift`), and replacing the
cone of the Dehornoy ordering inside it by the image of the cone of a real number gives pairwise
distinct positive cones (`LeftInvariantOrder.not_countable_of_injective_cones`). -/
theorem dehornoyLT_isStrictTotalOrder_proved (n : ℕ) :
    IsStrictTotalOrder (BraidGroup n) DehornoyLT ∧
      (∀ α β β' : BraidGroup n, DehornoyLT β β' → DehornoyLT (α * β) (α * β')) ∧
        Group.LeftOrderable (BraidGroup n) ∧
          (∃ f : List (ℕ × Bool) → List (ℕ × Bool) → Bool,
            Computable₂ f ∧
              ∀ (w w' : List (Fin (n - 1) × Bool)) (β β' : BraidGroup n),
                (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β →
                  (w'.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod = β' →
                    (f (w.map (Prod.map Fin.val id)) (w'.map (Prod.map Fin.val id)) = true ↔
                      DehornoyLT β β')) ∧
            (3 ≤ n →
              ¬Set.Countable {lt : BraidGroup n → BraidGroup n → Prop |
                IsStrictTotalOrder (BraidGroup n) lt ∧
                  ∀ α β β' : BraidGroup n, lt β β' → lt (α * β) (α * β')}) := by
  have h1 : IsStrictTotalOrder (BraidGroup n) DehornoyLT :=
    { trichotomous := fun β β' h h' =>
        ((dehornoyLT_trichotomous β β').resolve_left h).resolve_right h'
      irrefl := dehornoyLT_irrefl
      trans := fun _ _ _ h h' => h.trans h' }
  have h2 : ∀ α β β' : BraidGroup n, DehornoyLT β β' → DehornoyLT (α * β) (α * β') :=
    fun α _ _ h => h.mul_left α
  refine ⟨h1, h2, ⟨DehornoyLT, h1, h2⟩,
    ⟨dehornoyCompare n, computable₂_dehornoyCompare n, fun w w' β β' hβ hβ' => ?_⟩,
    fun hn => not_countable_leftInvariant hn⟩
  rw [← mk_mk_eq_prod] at hβ hβ'
  subst hβ hβ'
  exact dehornoyCompare_eq_true_iff w w'

end BraidGroup

end Braid
