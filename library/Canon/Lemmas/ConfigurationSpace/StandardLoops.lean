import Canon.Lemmas.ConfigurationSpace.BraidGroupLoops
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# The braid group and the half-turn loops at the configuration `1, …, n`

The affine bijection of the plane that carries the points `1, …, n` to the standard punctures
carries the half turn of two neighbouring points about their midpoint to a rotation, so the
fundamental group of the unordered configurations at `{1, …, n}` is the Artin braid group, the
generators going to those half turns.

## Main definitions

* `ConfigurationSpace.natTuple n`: the tuple `1, …, n`.
* `ConfigurationSpace.halfTurnPoint i k t`: the place of the point `k + 1` at the time `t` of the
  half turn of the points `i + 1`, `i + 2`.

## Main results

* `ConfigurationSpace.exists_hom_bijective_natTuple`: the isomorphism.
-/

open Set
open scoped unitInterval

/-- A homeomorphism induces a bijection of fundamental groups. -/
theorem Homeomorph.bijective_mapOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    Function.Bijective (FundamentalGroup.mapOfEq (e : C(X, Y)) h) := by
  have h' : e.symm y = x := by rw [← h, e.symm_apply_apply]
  refine Function.bijective_iff_has_inverse.2
    ⟨FundamentalGroup.mapOfEq (e.symm : C(Y, X)) h', fun p => ?_, fun p => ?_⟩
  · induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      simp only [FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => e.symm_apply_apply (γ t)))
  · induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
      simp only [FundamentalGroup.mapOfEq_apply]
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => e.apply_symm_apply (γ t)))

namespace UnorderedConfigurationSpace

/-- A homeomorphism of spaces gives one of their unordered configuration spaces. -/
def congrHomeomorph {ι : Type*} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) : UnorderedConfigurationSpace ι M ≃ₜ UnorderedConfigurationSpace ι N where
  toFun := map e e.injective
  invFun := map e.symm e.symm.injective
  left_inv q := by
    obtain ⟨w, rfl⟩ := mk_surjective q
    simp only [map_mk]
    exact congrArg mk (Subtype.ext (funext fun i => e.symm_apply_apply _))
  right_inv q := by
    obtain ⟨w, rfl⟩ := mk_surjective q
    simp only [map_mk]
    exact congrArg mk (Subtype.ext (funext fun i => e.apply_symm_apply _))
  continuous_toFun := continuous_map e.continuous e.injective
  continuous_invFun := continuous_map e.symm.continuous e.symm.injective

/-- The homeomorphism on the configuration of a tuple. -/
theorem congrHomeomorph_mk {ι : Type*} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (e : M ≃ₜ N) (w : TopCat.configurationSpace ι M) :
    congrHomeomorph e (mk w) = mk ⟨e ∘ w.1, e.injective.comp w.2⟩ :=
  rfl

end UnorderedConfigurationSpace

namespace ConfigurationSpace

variable {n : ℕ}

/-- The tuple `1, …, n`. -/
def natTuple (n : ℕ) : TopCat.configurationSpace (Fin n) ℂ :=
  ⟨fun k => ((k : ℕ) : ℂ) + 1, fun _ _ h =>
    Fin.val_injective (Nat.cast_injective (add_right_cancel h))⟩

/-- The place of the point `k + 1` at the time `t` of the counterclockwise half turn of the
points `i + 1` and `i + 2` about their midpoint. -/
noncomputable def halfTurnPoint (i : Fin (n - 1)) (k : Fin n) (t : ℝ) : ℂ :=
  if k.val = i.val then
    (i.val : ℂ) + 3 / 2 - 1 / 2 * Complex.exp (Real.pi * t * Complex.I)
  else if k.val = i.val + 1 then
    (i.val : ℂ) + 3 / 2 + 1 / 2 * Complex.exp (Real.pi * t * Complex.I)
  else (k.val : ℂ) + 1

/-- The affine bijection of the plane that carries `1, …, n` to the standard punctures. -/
noncomputable def toPunctures (n : ℕ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ ((2 : ℂ) / ((n : ℂ) + 1))
    (div_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero n))).trans (Homeomorph.addRight (-1))

/-- The formula for the affine bijection. -/
theorem toPunctures_apply (z : ℂ) :
    toPunctures n z = 2 / ((n : ℂ) + 1) * z + -1 :=
  rfl

/-- The point `k + 1` goes to the puncture `k`. -/
theorem toPunctures_natCast (k : ℕ) :
    toPunctures n ((k : ℂ) + 1) = (Braid.standardCoord n k : ℂ) := by
  rw [toPunctures_apply, Braid.standardCoord]
  have h : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  push_cast
  field_simp
  ring

/-- The affine bijection carries a half turn to a rotation. -/
theorem toPunctures_halfTurnPoint (i : Fin (n - 1)) (k : Fin n) (t : ℝ) :
    toPunctures n (halfTurnPoint i k t) = Braid.rotPoint n i true k t := by
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [Braid.rotPoint, cond_true, halfTurnPoint]
  split_ifs with h1 h2
  · have hd : ‖(Braid.standardCoord n k : ℂ) - Braid.standardMid n i‖ ≤
        2 / ((n : ℝ) + 1) / 2 := by
      rw [Braid.norm_standardCoord_sub_standardMid, h1]
      simp only [sub_self, mul_zero, zero_sub, abs_neg, abs_one]
      rw [div_div, mul_comm _ (2 : ℝ), ← div_div]
      norm_num
    rw [DiscTwist.rotate_of_le_half hρ _ hd, toPunctures_apply, Braid.standardCoord,
      Braid.standardMid, h1]
    push_cast
    field_simp
    ring
  · have hd : ‖(Braid.standardCoord n k : ℂ) - Braid.standardMid n i‖ ≤
        2 / ((n : ℝ) + 1) / 2 := by
      rw [Braid.norm_standardCoord_sub_standardMid, h2]
      push_cast
      ring_nf
      norm_num
    rw [DiscTwist.rotate_of_le_half hρ _ hd, toPunctures_apply, Braid.standardCoord,
      Braid.standardMid, h2]
    push_cast
    field_simp
    ring
  · rw [toPunctures_natCast,
      Braid.rotate_standardCoord_of_ne n h1 h2 hρ (Braid.two_div_le_three_div n)]

/-- The affine bijection carries the configuration `{1, …, n}` to the base point. -/
theorem congrHomeomorph_natTuple :
    UnorderedConfigurationSpace.congrHomeomorph (toPunctures n)
      (UnorderedConfigurationSpace.mk (natTuple n)) = basePoint n := by
  rw [UnorderedConfigurationSpace.congrHomeomorph_mk]
  refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))
  exact toPunctures_natCast k.val

/-- **Artin's presentation.** The fundamental group of the unordered configurations at
`{1, …, n}`, with the product that runs the left loop first, is the Artin braid group, and each
generator goes to the class of every loop that is the half turn of its two points. -/
theorem exists_hom_bijective_natTuple (n : ℕ) :
    ∃ φ : Braid.BraidGroup n →* (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ)
        (UnorderedConfigurationSpace.mk (natTuple n)))ᵐᵒᵖ,
      Function.Bijective φ ∧ (∀ b, ∃ b', toLoops n b' = FundamentalGroup.mapOfEq
          (UnorderedConfigurationSpace.congrHomeomorph (ι := Fin n) (toPunctures n) :
            C(UnorderedConfigurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ))
          congrHomeomorph_natTuple (φ b).unop ∧
        Braid.BraidGroup.toPerm n b' = (Braid.BraidGroup.toPerm n b)⁻¹) ∧
        ∀ (i : Fin (n - 1))
        (γ : Path (UnorderedConfigurationSpace.mk (natTuple n))
          (UnorderedConfigurationSpace.mk (natTuple n))),
        (∀ t, ∃ w : TopCat.configurationSpace (Fin n) ℂ,
          γ t = UnorderedConfigurationSpace.mk w ∧ ∀ k, w.1 k = halfTurnPoint i k t) →
        φ (Braid.BraidGroup.σ i) =
          MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
  obtain ⟨φ, hφ, hσ, hperm⟩ := exists_hom_bijective_op n
  let e := UnorderedConfigurationSpace.congrHomeomorph (ι := Fin n) (toPunctures n)
  let Ψ := MulEquiv.ofBijective _ (e.bijective_mapOfEq (congrHomeomorph_natTuple (n := n)))
  refine ⟨(MonoidHom.op Ψ.symm.toMonoidHom).comp φ,
    (MulOpposite.op_bijective.comp (Ψ.symm.bijective.comp MulOpposite.unop_bijective)).comp hφ,
    fun b => ?_, fun i γ hγ => ?_⟩
  · obtain ⟨b', hb, hb'⟩ := hperm b
    exact ⟨b', hb.trans (MulEquiv.apply_symm_apply Ψ (φ b).unop).symm, hb'⟩
  have key : Ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = rotation n i := by
    rw [MulEquiv.ofBijective_apply, FundamentalGroup.mapOfEq_apply, rotation, motionToLoop_mk]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    obtain ⟨w, hw, hk⟩ := hγ t
    show e (γ t) = forget n (Braid.rotPath n i true 1 t)
    rw [hw, UnorderedConfigurationSpace.congrHomeomorph_mk]
    refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext (funext fun k => ?_))
    exact (congrArg _ (hk k)).trans (toPunctures_halfTurnPoint i k t)
  simp [hσ, ← key]

end ConfigurationSpace
