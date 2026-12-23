/-
Composition of configurations of round discs.
-/
import Canon.Other.Proofs.Lemmas.FactorizationHomology.RowConfigurations

/-!
# Composition of configurations

Smaller round discs inside round discs inside discs are smaller round discs inside those discs.
The standard configurations satisfy, as configurations, the identities which Other proves for
families of embedded discs.

## Main definitions

* `FactorizationHomology.Bridge.compConfig`: `c`, then `d`.

## Main results

* `FactorizationHomology.Bridge.config_eq_of_toFun`: a configuration is determined by its map.
* `FactorizationHomology.Bridge.config_assoc_zero` and the other identities.
-/

open Canon Set Metric
open scoped unitInterval Real

noncomputable section

namespace FactorizationHomology.Bridge

variable {q s r : ℕ}

/-- The configuration `c`, placed in the discs of the configuration `d`. -/
abbrev compConfig (c : DiscConfiguration q s) (d : DiscConfiguration s r) :
    DiscConfiguration q r :=
  d.comp c

theorem toFun_compConfig (c : DiscConfiguration q s) (d : DiscConfiguration s r)
    (p : Fin q × PlaneDisc) : (compConfig c d).toFun p = d.toFun (c.toFun p) :=
  Prod.ext rfl (Subtype.ext (by
    simp [DiscConfiguration.toFun, compConfig, DiscConfiguration.comp]
    ring))

/-- A configuration is determined by its map of discs. -/
theorem config_eq_of_toFun {c c' : DiscConfiguration s r} (h : ∀ p, c.toFun p = c'.toFun p) :
    c = c' := by
  have hz : ∀ i (z : PlaneDisc), c.centre i + c.scale i * z = c'.centre i + c'.scale i * z :=
    fun i z => congrArg (fun p => (p.2 : ℂ)) (h (i, z))
  have h0 : ∀ i, c.centre i = c'.centre i := fun i => by
    simpa [planeDiscCentre] using hz i planeDiscCentre
  refine DiscConfiguration.ext (funext fun i => congrArg Prod.fst (h (i, planeDiscCentre)))
    (funext h0) (funext fun i => ?_)
  simpa [h0 i] using hz i ⟨1 / 2, by norm_num [mem_ball_zero_iff]⟩

theorem compConfig_assoc {p : ℕ} (b : DiscConfiguration p q) (c : DiscConfiguration q s)
    (d : DiscConfiguration s r) :
    compConfig (compConfig b c) d = compConfig b (compConfig c d) :=
  config_eq_of_toFun fun x => by simp only [toFun_compConfig]

theorem toFun_relabel_one (p : Fin r × PlaneDisc) :
    (DiscConfiguration.relabel (1 : Equiv.Perm (Fin r))).toFun p = p :=
  Prod.ext rfl (Subtype.ext (by simp [DiscConfiguration.toFun, DiscConfiguration.relabel]))

theorem compConfig_relabel_one (c : DiscConfiguration s r) :
    compConfig c (DiscConfiguration.relabel 1) = c :=
  config_eq_of_toFun fun p => by rw [toFun_compConfig, toFun_relabel_one]

theorem relabel_one_compConfig (c : DiscConfiguration s r) :
    compConfig (DiscConfiguration.relabel 1) c = c :=
  config_eq_of_toFun fun p => by rw [toFun_compConfig, toFun_relabel_one]

open DiscConfiguration in
theorem config_relabel_mul (τ τ' : Equiv.Perm (Fin r)) :
    compConfig (relabel τ') (relabel τ) = relabel (τ * τ') := by
  refine DiscConfiguration.ext rfl ?_ ?_ <;> funext i <;> simp [compConfig,
    DiscConfiguration.comp, relabel]

open DiscConfiguration in
theorem config_pair_relabel (τ : Equiv.Perm (Fin r)) :
    compConfig (relabel (fixFirst (fixFirst τ))) (pair r) =
      compConfig (pair r) (relabel (fixFirst τ)) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, relabel, fixFirst_zero, fixFirst_succ,
      Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply] <;>
    (try ring)

open DiscConfiguration in
theorem config_drop_relabel (τ : Equiv.Perm (Fin r)) :
    compConfig (relabel τ) (drop r) = compConfig (drop r) (relabel (fixFirst τ)) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> simp [compConfig,
    DiscConfiguration.comp, drop, relabel]

open DiscConfiguration in
theorem config_pair_pair (r : ℕ) :
    compConfig (pair (r + 2)) (compConfig (relabel (swapOuter r)) (pair (r + 1))) =
      compConfig (relabel (reverseFour r)) (compConfig (pair (r + 2))
        (compConfig (relabel (swapOuter r))
          (compConfig (pair (r + 1)) (relabel (swapFirst r))))) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, relabel, swapFirst, swapOuter, reverseFour,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply] <;>
    (try ring)

open DiscConfiguration in
theorem config_drop_drop (r : ℕ) :
    compConfig (drop r) (drop (r + 1)) =
      compConfig (drop r) (compConfig (drop (r + 1)) (relabel (swapFirst r))) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;>
    simp [compConfig, DiscConfiguration.comp, drop, relabel, swapFirst]

open DiscConfiguration in
theorem config_pair_drop (r : ℕ) :
    compConfig (pair r) (compConfig (drop (r + 1)) (relabel (swapFirst r))) =
      compConfig (relabel (swapFirst r)) (compConfig (drop (r + 2))
        (compConfig (relabel (swapOuter r)) (pair (r + 1)))) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, drop, relabel, swapFirst, swapOuter,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply] <;>
    (try ring)

open DiscConfiguration in
theorem config_assoc_zero (r : ℕ) :
    (DiscMotion.assoc r).config 0 = compConfig (pair (r + 1)) (pair r) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, DiscMotion.assoc, Fin.cons_zero,
      Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero] <;>
    (try push_cast) <;> (try ring)

open DiscConfiguration in
theorem config_assoc_one (r : ℕ) :
    (DiscMotion.assoc r).config 1 = compConfig (relabel (rotateThree r))
      (compConfig (pair (r + 1)) (compConfig (relabel (swapFirst r)) (pair r))) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, relabel, rotateThree, swapFirst,
      DiscMotion.assoc,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero,
      Fin.cases_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one] <;>
    (try push_cast) <;> (try ring)

open DiscConfiguration in
theorem config_grow_one_zero (r : ℕ) :
    (DiscMotion.grow r 1 norm_one).config 0 = compConfig (drop (r + 1)) (pair r) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ fun i => ?_ <;>
    simp only [compConfig, DiscConfiguration.comp, pair, drop, DiscMotion.grow, Fin.cons_zero,
      Fin.cons_succ, id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero] <;>
    (try push_cast) <;> (try ring)

open DiscConfiguration in
theorem config_grow_neg_one_zero (r : ℕ) :
    (DiscMotion.grow r (-1) (by simp)).config 0 =
      compConfig (drop (r + 1)) (compConfig (relabel (swapFirst r)) (pair r)) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ fun i => ?_ <;>
    simp only [compConfig, DiscConfiguration.comp, pair, drop, relabel, swapFirst, DiscMotion.grow,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero] <;>
    (try push_cast) <;> (try ring)

open DiscConfiguration in
theorem config_grow_one (r : ℕ) (ε : ℂ) (hε : ‖ε‖ = 1) :
    (DiscMotion.grow r ε hε).config 1 = DiscConfiguration.relabel 1 := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ fun i => ?_ <;>
    simp only [relabel, DiscMotion.grow, Equiv.Perm.coe_one, Fin.cons_zero, Fin.cons_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one] <;>
    (try push_cast) <;> (try ring)

open DiscConfiguration in
theorem config_halfTurn_zero (r : ℕ) : (DiscMotion.halfTurn r).config 0 = pair r := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [pair, DiscMotion.halfTurn, Fin.cons_zero, Fin.cons_succ, id_eq, Pi.zero_apply,
      Pi.one_apply, Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

open DiscConfiguration in
theorem config_halfTurn_one (r : ℕ) :
    (DiscMotion.halfTurn r).config 1 = compConfig (relabel (swapFirst r)) (pair r) := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
    simp only [compConfig, DiscConfiguration.comp, pair, relabel, swapFirst, DiscMotion.halfTurn,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, Fin.cases_zero, Fin.cases_succ, id_eq,
      Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one, mul_one, Complex.exp_pi_mul_I] <;>
    (try ring)

open DiscConfiguration in
theorem config_fullTurn_zero (r : ℕ) :
    (DiscMotion.fullTurn r).config 0 = DiscConfiguration.relabel 1 := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ fun i => ?_ <;>
    simp only [relabel, DiscMotion.fullTurn, Equiv.Perm.coe_one, Fin.cons_zero, Fin.cons_succ,
      id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero]

open DiscConfiguration in
theorem config_fullTurn_one (r : ℕ) :
    (DiscMotion.fullTurn r).config 1 = DiscConfiguration.relabel 1 := by
  refine DiscConfiguration.ext ?_ ?_ ?_ <;> funext i <;> revert i <;>
    refine Fin.cases ?_ fun i => ?_ <;>
    simp only [relabel, DiscMotion.fullTurn, Equiv.Perm.coe_one, Fin.cons_zero, Fin.cons_succ,
      id_eq, Pi.zero_apply, Pi.one_apply, Set.Icc.coe_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat] <;>
    (try simp [Complex.exp_two_pi_mul_I])

end FactorizationHomology.Bridge

end
