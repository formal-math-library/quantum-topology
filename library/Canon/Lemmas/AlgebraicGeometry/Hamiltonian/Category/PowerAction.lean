/-
Hamiltonian actions of powers of a group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Category.Power
import Canon.Lemmas.Hamiltonian.TrivialAction

/-!
# Hamiltonian actions of powers of a group

A Hamiltonian action of a power of `G` is the same as a finite family of commuting Hamiltonian
actions of `G`.

## Main definitions

* `FurtherTheorems.MooreTachikawa.powerAction`: the action of the power.

## Main results

* `FurtherTheorems.MooreTachikawa.pullAction_inclusion_powerAction`,
  `FurtherTheorems.MooreTachikawa.eq_powerAction`: it is the only one with the given restrictions.
* `FurtherTheorems.MooreTachikawa.commutingActions_powerAction`: what commutes with all factors
  commutes with the power.
* `FurtherTheorems.MooreTachikawa.act_rel_of_inclusion`,
  `FurtherTheorems.MooreTachikawa.comoment_eq_finsum`: points and moment maps by the factors.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup

namespace FurtherTheorems.MooreTachikawa

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G H K : ComplexAlgebraicGroup}

/-- An action through a composite of homomorphisms. -/
theorem pullAction_comp (ψ : H.functions →ₐc[ℂ] K.functions) (φ : G.functions →ₐc[ℂ] H.functions)
    (a : HamiltonianAction P G) : pullAction (ψ.comp φ) a = pullAction ψ (pullAction φ a) :=
  hamiltonianAction_ext (fun g x ↦ by
    rw [pullAction_act, pullAction_act, pullAction_act]
    rfl) fun ξ ↦ by
    rw [pullAction_comoment, pullAction_comoment, pullAction_comoment]
    rfl

theorem CommutingActions.symm {a : HamiltonianAction P G} {b : HamiltonianAction P H}
    (h : CommutingActions a b) : CommutingActions b a :=
  ⟨fun g g' x ↦ (h.1 g' g x).symm, h.2.2, h.2.1⟩

/-- What commutes with both factors commutes with their product. -/
theorem commutingActions_prodAction {a : HamiltonianAction P G} {b : HamiltonianAction P H}
    (hab : CommutingActions a b) {c : HamiltonianAction P K} (ha : CommutingActions a c)
    (hb : CommutingActions b c) : CommutingActions (prodAction a b hab) c := by
  refine ⟨fun p k x ↦ ?_, fun p ζ ↦ ?_, fun k ζ ↦ ?_⟩
  · rw [prodAction_act, prodAction_act, hb.act, ha.act]
  · rw [prodAction_act, hb.act_comoment, ha.act_comoment]
  · rw [prodAction_comoment, map_add, ha.comoment_act, hb.comoment_act]

/-- The trivial group has one action. -/
theorem eq_of_trivialGroup (a b : HamiltonianAction P HamiltonianWitness.trivialGroup) : a = b :=
  hamiltonianAction_ext (fun g x ↦ by
    rw [HamiltonianWitness.algHom_trivialGroup g unitPoint, a.act_unitPoint, b.act_unitPoint])
    fun ξ ↦ by rw [HamiltonianWitness.eq_zero_of_trivialGroup ξ, map_zero, map_zero]

theorem exists_finPowerAction : ∀ {n : ℕ} (a : Fin n → HamiltonianAction P G),
    (Pairwise fun i j ↦ CommutingActions (a i) (a j)) →
      ∃ c : HamiltonianAction P (finPower G n), (∀ i, pullAction (finInclusion G i) c = a i) ∧
        ∀ (H : ComplexAlgebraicGroup) (b : HamiltonianAction P H),
          (∀ i, CommutingActions (a i) b) → CommutingActions c b
  | 0, _, _ => by
    refine ⟨HamiltonianWitness.trivialAction P _, fun i ↦ i.elim0, fun H b _ ↦
      ⟨fun g h x ↦ ?_, fun g η ↦ ?_, fun h ξ ↦ map_zero _⟩⟩
    · rw [HamiltonianWitness.act_trivialAction, HamiltonianWitness.act_trivialAction]
    · rw [HamiltonianWitness.act_trivialAction]
  | n + 1, a, ha => by
    obtain ⟨c, hc, hcomm⟩ := exists_finPowerAction (fun i ↦ a i.succ)
      fun i j hij ↦ ha fun e ↦ hij (Fin.succ_injective _ e)
    have h := (hcomm G (a 0) fun i ↦ ha (Fin.succ_ne_zero i)).symm
    refine ⟨prodAction (a 0) c h, fun i ↦ ?_, fun H b hb ↦
      commutingActions_prodAction h (hb 0) (hcomm H b fun i ↦ hb i.succ)⟩
    induction i using Fin.cases with
    | zero => exact pullAction_inl_prodAction h
    | succ i =>
      refine (pullAction_comp (finInclusion G i) (inr G (finPower G n)) _).trans ?_
      rw [pullAction_inr_prodAction, hc]

theorem finPowerAction_ext : ∀ {n : ℕ} {c d : HamiltonianAction P (finPower G n)},
    (∀ i, pullAction (finInclusion G i) c = pullAction (finInclusion G i) d) → c = d
  | 0, c, d, _ => eq_of_trivialGroup c d
  | n + 1, c, d, h => by
    let c' : HamiltonianAction P (prodGroup G (finPower G n)) := c
    let d' : HamiltonianAction P (prodGroup G (finPower G n)) := d
    have h0 : pullAction (inl G (finPower G n)) c' = pullAction (inl G (finPower G n)) d' := h 0
    have h1 : pullAction (inr G (finPower G n)) c' = pullAction (inr G (finPower G n)) d' :=
      finPowerAction_ext fun i ↦
        (pullAction_comp _ _ c').symm.trans ((h i.succ).trans (pullAction_comp _ _ d'))
    refine (prodAction_pullAction c').symm.trans (Eq.trans ?_ (prodAction_pullAction d'))
    congr 1

/-- The points of a power are products of points of the factors. -/
theorem finPower_act_rel {B : Type} [CommRing B] [Algebra ℂ B] {Q : PoissonAlgebra ℂ B}
    {R : A → B → Prop} : ∀ {n : ℕ} {c : HamiltonianAction P (finPower G n)}
    {d : HamiltonianAction Q (finPower G n)},
    (∀ i g y z, R y z → R ((pullAction (finInclusion G i) c).act g y)
      ((pullAction (finInclusion G i) d).act g z)) →
      ∀ p {x w}, R x w → R (c.act p x) (d.act p w)
  | 0, c, d, _, p, x, w, h => by
    obtain rfl : p = unitPoint := HamiltonianWitness.algHom_trivialGroup p unitPoint
    rwa [c.act_unitPoint, d.act_unitPoint]
  | n + 1, c, d, hR, p, x, w, h => by
    let c' : HamiltonianAction P (prodGroup G (finPower G n)) := c
    let d' : HamiltonianAction Q (prodGroup G (finPower G n)) := d
    have hc := (congrArg (fun a ↦ a.act p x) (prodAction_pullAction c')).symm.trans
      (prodAction_act _ _ _ p x)
    have hd := (congrArg (fun a ↦ a.act p w) (prodAction_pullAction d')).symm.trans
      (prodAction_act _ _ _ p w)
    refine hc.symm ▸ hd.symm ▸ hR 0 _ _ _ (finPower_act_rel (fun i g y z h ↦ ?_) _ h)
    rw [← pullAction_comp, ← pullAction_comp]
    exact hR i.succ g y z h

/-- A tangent vector of a power is the sum of its components. -/
theorem sum_map_finInclusion : ∀ {n : ℕ} (ζ : (finPower G n).LieAlg),
    ∑ i, PointDerivation.map (finInclusion G i) (PointDerivation.map (finCoordinate G i) ζ) = ζ
  | 0, ζ => (HamiltonianWitness.eq_zero_of_trivialGroup ζ).symm
  | n + 1, ζ => by
    rw [Fin.sum_univ_succ]
    refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (map_inl_add_map_inr (G := G) (H := finPower G n) ζ)
    refine Eq.trans ?_ (congrArg (PointDerivation.map (inr G (finPower G n)))
      (sum_map_finInclusion (PointDerivation.map (snd G (finPower G n)) ζ)))
    rw [map_sum]
    rfl

variable {ι : Type} [Finite ι]

theorem exists_powerAction (a : ι → HamiltonianAction P G)
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) :
    ∃ c : HamiltonianAction P (power G ι), (∀ i, pullAction (inclusion G i) c = a i) ∧
      ∀ (H : ComplexAlgebraicGroup) (b : HamiltonianAction P H),
        (∀ i, CommutingActions (a i) b) → CommutingActions c b := by
  obtain ⟨c, hc, h⟩ := exists_finPowerAction (fun i ↦ a ((Finite.equivFin ι).symm i))
    fun i j hij ↦ ha ((Finite.equivFin ι).symm.injective.ne hij)
  exact ⟨c, fun i ↦ (hc _).trans (congrArg a (Equiv.symm_apply_apply _ i)),
    fun H b hb ↦ h H b fun i ↦ hb _⟩

/-- The Hamiltonian action of a power of a group by commuting actions of the factors. -/
def powerAction (a : ι → HamiltonianAction P G)
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) : HamiltonianAction P (power G ι) :=
  (exists_powerAction a ha).choose

/-- The factors of a power act as given. -/
@[simp]
theorem pullAction_inclusion_powerAction (a : ι → HamiltonianAction P G)
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) (i : ι) :
    pullAction (inclusion G i) (powerAction a ha) = a i :=
  (exists_powerAction a ha).choose_spec.1 i

/-- What commutes with all factors commutes with the power. -/
theorem commutingActions_powerAction {a : ι → HamiltonianAction P G}
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) {b : HamiltonianAction P H}
    (hb : ∀ i, CommutingActions (a i) b) : CommutingActions (powerAction a ha) b :=
  (exists_powerAction a ha).choose_spec.2 H b hb

/-- Hamiltonian actions of a power with the same restrictions to the factors are equal. -/
theorem powerAction_ext {c d : HamiltonianAction P (power G ι)}
    (h : ∀ i, pullAction (inclusion G i) c = pullAction (inclusion G i) d) : c = d :=
  finPowerAction_ext fun i ↦ by
    have := h ((Finite.equivFin ι).symm i)
    rwa [inclusion, Equiv.apply_symm_apply] at this

/-- **Actions of a power.**  Commuting Hamiltonian actions of the factors come from exactly one
Hamiltonian action of the power. -/
theorem eq_powerAction {a : ι → HamiltonianAction P G}
    (ha : Pairwise fun i j ↦ CommutingActions (a i) (a j)) {c : HamiltonianAction P (power G ι)}
    (hc : ∀ i, pullAction (inclusion G i) c = a i) : c = powerAction a ha :=
  powerAction_ext fun i ↦ by rw [hc, pullAction_inclusion_powerAction]

/-- The points of a power are products of points of the factors: a relation between two of its
representations that the factors preserve is preserved by the power. -/
theorem act_rel_of_inclusion {B : Type} [CommRing B] [Algebra ℂ B] {Q : PoissonAlgebra ℂ B}
    {R : A → B → Prop} {c : HamiltonianAction P (power G ι)} {d : HamiltonianAction Q (power G ι)}
    (hR : ∀ i g y z, R y z → R ((pullAction (inclusion G i) c).act g y)
      ((pullAction (inclusion G i) d).act g z)) (p : (power G ι).Point) {x : A} {w : B}
    (h : R x w) : R (c.act p x) (d.act p w) :=
  finPower_act_rel (fun i ↦ by
    have := hR ((Finite.equivFin ι).symm i)
    rwa [inclusion, Equiv.apply_symm_apply] at this) p h

/-- A tangent vector of a power is the sum of its components. -/
theorem sum_map_inclusion (ζ : (power G ι).LieAlg) :
    ∑ᶠ i, PointDerivation.map (inclusion G i) (PointDerivation.map (coordinate G i) ζ) = ζ := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype]
  exact ((Finite.equivFin ι).sum_comp fun i ↦ PointDerivation.map (finInclusion G i)
    (PointDerivation.map (finCoordinate G i) ζ)).trans (sum_map_finInclusion ζ)

/-- The moment map of a power is the sum of those of the factors. -/
theorem comoment_eq_finsum (c : HamiltonianAction P (power G ι)) (ζ : (power G ι).LieAlg) :
    c.comoment ζ = ∑ᶠ i, (pullAction (inclusion G i) c).comoment
      (PointDerivation.map (coordinate G i) ζ) := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← sum_map_inclusion ζ, finsum_eq_sum_of_fintype, map_sum]
  rw [finsum_eq_sum_of_fintype]
  rfl

end FurtherTheorems.MooreTachikawa

end
