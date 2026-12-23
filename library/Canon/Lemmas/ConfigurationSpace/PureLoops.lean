/-
The winding numbers of the pure braids A s t at the configuration 1, …, n.
-/
import Canon.Lemmas.ConfigurationSpace.PureWinding
import Canon.Lemmas.Braid.Magnus.LowerCentral
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Lemmas.ConfigurationSpace.StandardLoops

/-!
# The loops of pure braids at the configuration `1, …, n`

The affine bijection between the configuration `1, …, n` and the standard punctures multiplies
every difference of two points by the same number, so it keeps the winding numbers. At the
configuration `1, …, n` a loop that gives the pure braid `A s t` therefore winds the points `s`
and `t` once about each other and no other pair.

## Main results

* `ConfigurationSpace.exists_log_sub_A_natTuple`: the winding numbers.
* `ConfigurationSpace.exists_pure_hom_bijective_winding`: the isomorphism of the pure braid group
  with the fundamental group of the ordered configurations, with the winding numbers of every
  loop in the class of `A s t`.
-/

open Set Complex
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- **The winding numbers of `A s t` at `1, …, n`.** Let a homomorphism from the braid group to
the opposite of the fundamental group of the unordered configurations at `{1, …, n}` take each
generator to the half turn of its two points. Along every loop of ordered configurations with
the class of `A s t` the difference of the points `k` and `l` has a logarithm that grows by
`2πi` if `{k, l} = {s, t}` and by `0` otherwise. -/
theorem exists_log_sub_A_natTuple
    (φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (UnorderedConfigurationSpace.mk (natTuple n)))ᵐᵒᵖ)
    (hφ : ∀ (i : Fin (n - 1))
        (δ : Path (UnorderedConfigurationSpace.mk (natTuple n))
          (UnorderedConfigurationSpace.mk (natTuple n))),
        (∀ u, ∃ w : TopCat.configurationSpace (Fin n) ℂ,
          δ u = UnorderedConfigurationSpace.mk w ∧ ∀ k, w.1 k = halfTurnPoint i k u) →
        φ (Braid.BraidGroup.σ i) =
          MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))
    {s t : Fin n} (hst : s ≠ t) (γ : Path (natTuple n) (natTuple n))
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map UnorderedConfigurationSpace.continuous_mk)) =
      (φ (Braid.PureBraidGroup.A s t)).unop)
    {k l : Fin n} (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ u, exp (L u) = (γ u).1 k - (γ u).1 l) ∧
      L 1 - L 0 =
        if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0 := by
  let e := UnorderedConfigurationSpace.congrHomeomorph (ι := Fin n) (toPunctures n)
  let Ψ := MulEquiv.ofBijective _ (e.bijective_mapOfEq (congrHomeomorph_natTuple (n := n)))
  let φ' := (MonoidHom.op Ψ.toMonoidHom).comp φ
  have hφ' : ∀ i, φ' (Braid.BraidGroup.σ i) = MulOpposite.op (rotation n i) := by
    intro i
    have e1 : e.symm (basePoint n) = UnorderedConfigurationSpace.mk (natTuple n) := by
      rw [← congrHomeomorph_natTuple, e.symm_apply_apply]
    let δ : Path (UnorderedConfigurationSpace.mk (natTuple n))
        (UnorderedConfigurationSpace.mk (natTuple n)) :=
      ((forgetPath (Braid.rotPath n i true 1)).map e.symm.continuous).cast e1.symm e1.symm
    have hδ : ∀ u, ∃ w : TopCat.configurationSpace (Fin n) ℂ,
        δ u = UnorderedConfigurationSpace.mk w ∧ ∀ k, w.1 k = halfTurnPoint i k u := fun u =>
      ⟨⟨(toPunctures n).symm ∘ (ofDisc n (Braid.rotPath n i true 1 u)).1,
        (toPunctures n).symm.injective.comp (ofDisc n (Braid.rotPath n i true 1 u)).2⟩, rfl,
        fun k => (toPunctures n).injective (by
          rw [toPunctures_halfTurnPoint]
          exact (toPunctures n).apply_symm_apply _)⟩
    show MulOpposite.op (Ψ (φ (Braid.BraidGroup.σ i)).unop) = _
    rw [hφ i δ hδ, MulOpposite.unop_op, MulEquiv.ofBijective_apply,
      FundamentalGroup.mapOfEq_apply, rotation, motionToLoop_mk]
    refine congrArg MulOpposite.op (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun u => ?_)))
    exact e.apply_symm_apply (forgetPath (Braid.rotPath n i true 1) u)
  have h0 : ofDisc n (Braid.stdConf n 1) =
      (⟨toPunctures n ∘ (natTuple n).1, (toPunctures n).injective.comp (natTuple n).2⟩ :
        TopCat.configurationSpace (Fin n) ℂ) :=
    Subtype.ext (funext fun k => (toPunctures_natCast k.val).symm)
  let Φ : C(TopCat.configurationSpace (Fin n) ℂ, TopCat.configurationSpace (Fin n) ℂ) :=
    ⟨fun w => ⟨toPunctures n ∘ w.1, (toPunctures n).injective.comp w.2⟩,
      continuous_induced_rng.2 (continuous_pi fun k =>
        (toPunctures n).continuous.comp ((continuous_apply k).comp continuous_subtype_val))⟩
  let γ' : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n 1)) :=
    (γ.map Φ.continuous).cast h0 h0
  have hγ' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ'.map UnorderedConfigurationSpace.continuous_mk)) =
      (φ' (Braid.PureBraidGroup.A s t)).unop := by
    show _ = Ψ (φ (Braid.PureBraidGroup.A s t)).unop
    rw [← hγ, MulEquiv.ofBijective_apply, FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)
  obtain ⟨L, hL, hL1⟩ := exists_log_sub_A_op φ' hφ' hst γ' hγ' hkl
  have hc : (2 : ℂ) / ((n : ℂ) + 1) ≠ 0 :=
    div_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero n)
  refine ⟨⟨fun u => L u - log (2 / ((n : ℂ) + 1)), by fun_prop⟩, fun u => ?_, ?_⟩
  · rw [ContinuousMap.coe_mk, exp_sub, exp_log hc, hL, div_eq_iff hc]
    show toPunctures n ((γ u).1 k) - toPunctures n ((γ u).1 l) = _
    rw [toPunctures_apply, toPunctures_apply]
    ring
  · rw [ContinuousMap.coe_mk, sub_sub_sub_cancel_right, hL1]

/-- **The pure braid group as fundamental group, with winding numbers.** The pure braid group is
the fundamental group of the ordered configurations at `1, …, n`, the product running the left
loop first, in such a way that along every loop in the class of `A s t` the difference of the
points `k` and `l` has a logarithm that grows by `2πi` if `{k, l} = {s, t}` and by `0`
otherwise. -/
theorem exists_pure_hom_bijective_winding (n : ℕ) :
    ∃ ψ : ↥(Braid.PureBraidGroup n) →*
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) (natTuple n))ᵐᵒᵖ,
      Function.Bijective ψ ∧
      ∀ (s t : Fin n), s ≠ t → ∀ γ : Path (natTuple n) (natTuple n),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = (ψ (Braid.pureA s t)).unop →
        ∀ k l : Fin n, k ≠ l → ∃ L : C(I, ℂ),
          (∀ u, exp (L u) = (γ u).1 k - (γ u).1 l) ∧ L 1 - L 0 =
            if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0 := by
  obtain ⟨φ, ψ, -, hψ, hcomp, hhalf⟩ := exists_pure_hom_bijective_natTuple n
  refine ⟨ψ, hψ, fun s t hst γ hγ k l hkl =>
    exists_log_sub_A_natTuple φ hhalf hst γ ?_ hkl⟩
  refine Eq.trans ?_ (congrArg MulOpposite.unop (hcomp (Braid.pureA s t)))
  show _ = FundamentalGroup.map (mkMap n) (natTuple n) (ψ (Braid.pureA s t)).unop
  rw [← hγ]
  rfl

end ConfigurationSpace
