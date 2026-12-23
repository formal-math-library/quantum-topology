import Canon.Braid.PlaneConfiguration
import Canon.Lemmas.ConfigurationSpace.Monodromy
import Mathlib.GroupTheory.Index

/-!
# The permutation of a loop of points of the plane

The homomorphism from the fundamental group of the unordered configurations at `1, …, n`, in
Mathlib's order of composition, to the permutations: it is surjective, a half twist goes to its
transposition, and the pure braids are its kernel, of index `n!`.

* `Braid.exists_planeMonodromy`.
-/

open Function
open scoped unitInterval

namespace Braid

/-- The permutation of a loop at `1, …, n`: where lifts end, half twists, kernel and index. -/
theorem exists_planeMonodromy (n : ℕ) :
    ∃ φ : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (planeBase n) →*
        Equiv.Perm (Fin n),
      Surjective φ ∧
      (∀ j : Fin (n - 1),
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (halfTwistLoop j))) =
          Equiv.swap ⟨j, by omega⟩ ⟨j + 1, by omega⟩) ∧
      φ.ker = (FundamentalGroup.map (forgetOrder n) (orderedBase n)).range ∧
      (∀ (γ : Path (planeBase n) (planeBase n))
        (δ : C(I, TopCat.configurationSpace (Fin n) ℂ)), δ 0 = orderedBase n →
        (∀ t, forgetOrder n (δ t) = γ t) →
          (δ 1).1 = (orderedBase n).1 ∘
            φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) ∧
      (FundamentalGroup.map (forgetOrder n) (orderedBase n)).range.index = n.factorial := by
  obtain ⟨φ, hend, hker, hsurj⟩ :=
    UnorderedConfigurationSpace.exists_monodromy_hom (orderedBase n)
  replace hend : ∀ (γ : Path (planeBase n) (planeBase n))
      (δ : C(I, TopCat.configurationSpace (Fin n) ℂ)), δ 0 = orderedBase n →
      (∀ t, forgetOrder n (δ t) = γ t) →
        (δ 1).1 = (orderedBase n).1 ∘
          φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    fun γ δ h0 h => congrArg Subtype.val (hend γ δ h0 h)
  have hs : Surjective φ := hsurj (ConfigurationSpace.pathConnectedSpace n)
  refine ⟨φ, hs, fun j => ?_, hker, hend, ?_⟩
  · let δ : C(I, TopCat.configurationSpace (Fin n) ℂ) :=
      ⟨fun t => ⟨halfTwistPoints j t, halfTwistPoints_injective j t⟩,
        UnorderedConfigurationSpace.continuous_tuple fun k => continuous_halfTwistPoints j k⟩
    have h0 : δ 0 = orderedBase n := Subtype.ext (funext fun k => by
      show halfTwistPoints j ((0 : I) : ℝ) k = slot k
      simp only [halfTwistPoints, Set.Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one, slot]
      split_ifs with h h'
      · rw [h]; ring
      · rw [h']; push_cast; ring
      · rfl)
    refine Equiv.ext fun k => Fin.ext (slot_injective ?_)
    refine Eq.trans (congrFun (hend _ δ h0 fun _ => rfl) k).symm ?_
    show halfTwistPoints j ((1 : I) : ℝ) k = slot _
    simp only [halfTwistPoints, Set.Icc.coe_one, Complex.ofReal_one, mul_one,
      Complex.exp_pi_mul_I, slot, Equiv.swap_apply_def, Fin.ext_iff, apply_ite Fin.val]
    split_ifs <;> first | omega | (push_cast [*]; ring)
  · refine (congrArg Subgroup.index hker.symm).trans ?_
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

end Braid
