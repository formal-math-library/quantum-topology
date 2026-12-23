import Canon.AlgebraicTopology.TQFT.Gerbe
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section

open CategoryTheory Simplicial
open scoped Topology

universe u v w w'

namespace GerbeSanity

/-- The empty space has no singular simplices. -/
instance isEmpty_simplex_empty (n : SimplexCategoryᵒᵖ) :
    IsEmpty ((TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1})).obj n) :=
  ⟨fun σ => PEmpty.elim (TopCat.toSSetObjEquiv _ n σ (Classical.arbitrary _))⟩

/-- The point has at most one singular simplex in each degree. -/
instance subsingleton_simplex_point (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).obj n) :=
  ⟨fun _ _ => (TopCat.toSSetObjEquiv _ n).injective (ContinuousMap.ext fun _ => rfl)⟩

/-- The unique `n`-simplex of the point. -/
def pointSimplex (n : SimplexCategoryᵒᵖ) : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).obj n :=
  (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ PUnit.unit)

/-- A quotient of a trivial group has one element. -/
theorem card_quotient_of_subsingleton {G : Type*} [AddCommGroup G] [Subsingleton G]
    (H : AddSubgroup G) : Nat.card (G ⧸ H) = 1 := by
  have : Subsingleton (G ⧸ H) := ⟨fun a b => by
    induction a using QuotientAddGroup.induction_on
    induction b using QuotientAddGroup.induction_on
    exact congrArg _ (Subsingleton.elim _ _)⟩
  exact Nat.card_of_subsingleton (0 : G ⧸ H)

variable {F : Type u} [AddCommGroup F]

/-- `Hᵏ(∅; F)` has one element. -/
theorem card_cohomology_empty (k : ℕ) :
    Nat.card ((TopCat.of PEmpty.{u + 1}).singularCohomology F k) = 1 := by
  have : Subsingleton ((TopCat.of PEmpty.{u + 1}).singularCocycles F k) :=
    ⟨fun a b => Subtype.ext (funext fun σ => isEmptyElim σ)⟩
  exact card_quotient_of_subsingleton _

/-- `H⁰(pt; F) = F`: every 0-cochain of the point is a cocycle, and nothing is a coboundary. -/
theorem card_cohomology_point_zero :
    Nat.card ((TopCat.of PUnit.{u + 1}).singularCohomology F 0) = Nat.card F := by
  have hB : (TopCat.of PUnit.{u + 1}).singularCoboundaries F 0 = ⊥ := rfl
  have hZ : (TopCat.of PUnit.{u + 1}).singularCocycles F 0 = ⊤ := by
    refine eq_top_iff.2 fun c _ => AddMonoidHom.mem_ker.2 (funext fun σ => ?_)
    have hδ : ∀ i, (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).δ i σ =
        pointSimplex (Opposite.op ⦋0⦌) := fun _ => Subsingleton.elim _ _
    simp [TopCat.singularCoboundary, Fin.sum_univ_two, hδ]
  unfold TopCat.singularCohomology
  rw [hB, AddSubgroup.bot_addSubgroupOf, Nat.card_congr (QuotientAddGroup.quotientBot).toEquiv,
    hZ, Nat.card_congr AddSubgroup.topEquiv.toEquiv]
  have : Unique ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋0⦌) :=
    uniqueOfSubsingleton (pointSimplex _)
  exact Nat.card_congr (Equiv.funUnique _ F)

/-- `H¹(pt; F) = 0`: the coboundary of a 1-cochain `c` of the point is `c - c + c = c`. -/
theorem card_cohomology_point_one :
    Nat.card ((TopCat.of PUnit.{u + 1}).singularCohomology F 1) = 1 := by
  have : Subsingleton ((TopCat.of PUnit.{u + 1}).singularCocycles F 1) := by
    suffices key : ∀ c : (TopCat.of PUnit.{u + 1}).singularCocycles F 1, c = 0 from
      ⟨fun a b => (key a).trans (key b).symm⟩
    intro c
    apply Subtype.ext
    funext τ
    have h := congrFun (AddMonoidHom.mem_ker.1 c.2) (pointSimplex (Opposite.op ⦋2⦌))
    have hδ : ∀ i, (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})).δ i
        (pointSimplex (Opposite.op ⦋2⦌)) = τ := fun _ => Subsingleton.elim _ _
    simp only [TopCat.singularCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hδ,
      Pi.zero_apply, Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    show c.1 τ = 0
    simpa using h
  exact card_quotient_of_subsingleton _

/-- On the point there is exactly one equivalence class of `F`-gerbes
(`π₀ F_F(pt) = H²(pt; F) = 0`): `K(F, 2)` is path-connected.
Catalogue: qt-def-gerbe-banded-by-a-finite-abelian-group. -/
theorem gerbe_classes_point_subsingleton (E : EilenbergMacLaneSpace F 2) :
    Subsingleton (ZerothHomotopy (E.Gerbe (TopCat.of PUnit.{u + 1}))) := by
  have := E.subsingleton_homotopyGroup 0 (by decide)
  have h0 : Subsingleton (ZerothHomotopy E.carrier) :=
    (HomotopyGroup.pi0EquivZerothHomotopy : π_ 0 E.carrier E.base ≃ _).symm.subsingleton
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
  have hj : Joined (f PUnit.unit) (g PUnit.unit) :=
    Quotient.exact (h0.elim (Quotient.mk _ (f PUnit.unit)) (Quotient.mk _ (g PUnit.unit)))
  have hfg := hj.map (ContinuousMap.continuous_const' (X := ↑(TopCat.of PUnit.{u + 1})))
  have ef : ContinuousMap.const ↑(TopCat.of PUnit.{u + 1}) (f PUnit.unit) = f :=
    ContinuousMap.ext fun _ => rfl
  have eg : ContinuousMap.const ↑(TopCat.of PUnit.{u + 1}) (g PUnit.unit) = g :=
    ContinuousMap.ext fun _ => rfl
  rw [ef, eg] at hfg
  exact hfg

/-- Non-instance: a space with at most one point is not a `K(ℤ/2, 2)` (its `π₂` is trivial).
Catalogue: qt-def-gerbe-banded-by-a-finite-abelian-group. -/
theorem carrier_not_subsingleton (E : EilenbergMacLaneSpace (ZMod 2) 2) :
    ¬ Subsingleton E.carrier := by
  intro h
  have : Subsingleton (π_ 2 E.carrier E.base) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun f g =>
      congrArg _ (GenLoop.ext f g fun _ => h.elim _ _)⟩
  have : Subsingleton (Multiplicative (ZMod 2)) := E.homotopyGroupEquiv.symm.toEquiv.subsingleton
  have := congrArg Multiplicative.toAdd
    (Subsingleton.elim (Multiplicative.ofAdd (0 : ZMod 2)) (Multiplicative.ofAdd 1))
  exact absurd this (by decide)

/-- A singular 4-chain `z` is a cycle: `⟨δc, z⟩ = 0` for every `T`-valued 3-cochain `c` (which
detects `∂z = 0`, `T` having elements of infinite order). -/
def IsCycle {X : TopCat.{u}} (z : (TopCat.toSSet.obj X) _⦋4⦌ →₀ ℤ) : Prop :=
  ∀ c : X.SimplexCochain (AddCircle (1 : ℝ)) 3,
    z.sum (fun σ k => k • X.singularCoboundary (AddCircle (1 : ℝ)) 3 c σ) = 0

/-- For an exact level `q̃ = δc` the action is the pairing of the exact cochain `δ(G^* c)` with `z`
(the pullback commutes with `δ`).
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem action_of_coboundary {X : TopCat.{u}} {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (c : E.carrier.SimplexCochain (AddCircle (1 : ℝ)) 3)
    (hc : qt.1 = E.carrier.singularCoboundary (AddCircle (1 : ℝ)) 3 c)
    (z : (TopCat.toSSet.obj X) _⦋4⦌ →₀ ℤ) (G : E.Gerbe X) :
    EilenbergMacLaneSpace.action qt z G = z.sum fun σ k => k • X.singularCoboundary
      (AddCircle (1 : ℝ)) 3 (TopCat.pullCochain (AddCircle (1 : ℝ)) (TopCat.ofHom G) 3 c) σ := by
  simp only [EilenbergMacLaneSpace.action, EilenbergMacLaneSpace.lagrangian, hc]
  rfl

/-- An exact level has zero action on every cycle: `⟨G^* δc, z⟩ = ⟨δ G^* c, z⟩ = 0`.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem action_eq_zero_of_coboundary {X : TopCat.{u}} {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (c : E.carrier.SimplexCochain (AddCircle (1 : ℝ)) 3)
    (hc : qt.1 = E.carrier.singularCoboundary (AddCircle (1 : ℝ)) 3 c)
    (z : (TopCat.toSSet.obj X) _⦋4⦌ →₀ ℤ) (hz : IsCycle z) (G : E.Gerbe X) :
    EilenbergMacLaneSpace.action qt z G = 0 := by
  rw [action_of_coboundary qt c hc]
  exact hz _

/-- `q_X` vanishes identically on every class of gerbes when the level is exact and `z` a cycle.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem classAction_eq_zero_of_coboundary {X : TopCat.{u}} {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (c : E.carrier.SimplexCochain (AddCircle (1 : ℝ)) 3)
    (hc : qt.1 = E.carrier.singularCoboundary (AddCircle (1 : ℝ)) 3 c)
    (z : (TopCat.toSSet.obj X) _⦋4⦌ →₀ ℤ) (hz : IsCycle z)
    (x : ZerothHomotopy (E.Gerbe X)) : EilenbergMacLaneSpace.classAction qt z x = 0 :=
  action_eq_zero_of_coboundary qt c hc z hz _

/-- Degenerate: on the empty space (no 4-simplices) the action of the unique gerbe is `0`.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem action_empty {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (z : (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1})) _⦋4⦌ →₀ ℤ)
    (G : E.Gerbe (TopCat.of PEmpty.{u + 1})) : EilenbergMacLaneSpace.action qt z G = 0 := by
  rw [Subsingleton.elim z 0, EilenbergMacLaneSpace.action, Finsupp.sum_zero_index]

/-- Degenerate: on the empty space `q_X` is `0` on the (unique) class of gerbes.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem classAction_empty {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (z : (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1})) _⦋4⦌ →₀ ℤ)
    (x : ZerothHomotopy (E.Gerbe (TopCat.of PEmpty.{u + 1}))) :
    EilenbergMacLaneSpace.classAction qt z x = 0 :=
  action_empty qt z _

/-- Reversing the orientation (`z ↦ -z`) negates the action: `q_{-X} = -q_X`.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem action_neg {X : TopCat.{u}} {E : EilenbergMacLaneSpace F 2}
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4) (G : E.Gerbe X)
    (z : (TopCat.toSSet.obj X) _⦋4⦌ →₀ ℤ) :
    EilenbergMacLaneSpace.action qt (-z) G = -EilenbergMacLaneSpace.action qt z G := by
  unfold EilenbergMacLaneSpace.action
  rw [Finsupp.sum_neg_index (h := fun σ (k : ℤ) => k • EilenbergMacLaneSpace.lagrangian qt G σ)
    (fun _ => zero_smul _ _)]
  simp only [Finsupp.sum, neg_smul, Finset.sum_neg_distrib]

/-- `A_F(∅) = 1`.
Catalogue: qt-con-finite-path-integral-invariant-a-f-x-as-a-gauss-sum. -/
theorem gaussSum_empty (E : EilenbergMacLaneSpace F 2)
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (z : (TopCat.toSSet.obj (TopCat.of PEmpty.{u + 1})) _⦋4⦌ →₀ ℤ) :
    EilenbergMacLaneSpace.gaussSum qt z = 1 := by
  let c : ZerothHomotopy (E.Gerbe (TopCat.of PEmpty.{u + 1})) :=
    Quotient.mk _ (ContinuousMap.const _ E.base)
  have : Subsingleton (ZerothHomotopy (E.Gerbe (TopCat.of PEmpty.{u + 1}))) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun f g =>
      congrArg _ (ContinuousMap.ext fun x => PEmpty.elim x)⟩
  have : Unique (ZerothHomotopy (E.Gerbe (TopCat.of PEmpty.{u + 1}))) := uniqueOfSubsingleton c
  rw [EilenbergMacLaneSpace.gaussSum, card_cohomology_empty, card_cohomology_empty, finsum_unique,
    Subsingleton.elim z 0]
  simp [EilenbergMacLaneSpace.classAction, EilenbergMacLaneSpace.action]

/-- On the point (`H⁰ = F`, `H¹ = 0`, one class) the path integral is `#F · e^{2πi q_X(c)}`.
Catalogue: qt-con-finite-path-integral-invariant-a-f-x-as-a-gauss-sum. -/
theorem gaussSum_point (E : EilenbergMacLaneSpace F 2)
    (qt : E.carrier.singularCocycles (AddCircle (1 : ℝ)) 4)
    (z : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋4⦌ →₀ ℤ)
    (c : ZerothHomotopy (E.Gerbe (TopCat.of PUnit.{u + 1}))) :
    EilenbergMacLaneSpace.gaussSum qt z =
      Nat.card F * (AddCircle.toCircle (EilenbergMacLaneSpace.classAction qt z c) : ℂ) := by
  have := gerbe_classes_point_subsingleton E
  have : Unique (ZerothHomotopy (E.Gerbe (TopCat.of PUnit.{u + 1}))) := uniqueOfSubsingleton c
  rw [EilenbergMacLaneSpace.gaussSum, card_cohomology_point_zero, card_cohomology_point_one,
    finsum_unique, Nat.cast_one, div_one,
    Subsingleton.elim (default : ZerothHomotopy (E.Gerbe (TopCat.of PUnit.{u + 1}))) c]

/-- Exclusion: every quantum gerbe theory has trivial self-braiding on the unit `C_0` (so the
datum `(PUnit, 2)`, whose point value is empty, is not a quantum gerbe theory).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem selfBraiding_zero (A : QuantumGerbeTheory.{w}) : A.selfBraiding 0 = 1 := by
  rw [QuantumGerbeTheory.selfBraiding, QuadraticMap.map_zero, AddCircle.toCircle_zero,
    Circle.coe_one]

/-- Exclusion: every self-braiding is a unit complex number (so `(PUnit, 0)`, whose point value is
empty, is not a quantum gerbe theory).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem norm_selfBraiding (A : QuantumGerbeTheory.{w}) (x : A.S) : ‖A.selfBraiding x‖ = 1 :=
  Circle.norm_coe _

/-- Non-instance: no quantum gerbe theory has a vanishing self-braiding.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem not_exists_selfBraiding_eq_zero : ¬ ∃ (A : QuantumGerbeTheory.{w}) (x : A.S),
    A.selfBraiding x = 0 := by
  rintro ⟨A, x, h⟩
  have := norm_selfBraiding A x
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- The self-braiding is quadratic: `β(C_{kx}) = β(C_x)^{k²}`.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem selfBraiding_zsmul (A : QuantumGerbeTheory.{w}) (k : ℤ) (x : A.S) :
    A.selfBraiding (k • x) = A.selfBraiding x ^ (k * k) := by
  rw [QuantumGerbeTheory.selfBraiding, QuadraticMap.map_smul, AddCircle.toCircle_zsmul,
    QuantumGerbeTheory.selfBraiding, Circle.coe_zpow]

/-- The self-braiding of a sum is the product of the self-braidings and the double braiding
`e^{2πi b(x, y)}`, `b` the polar of `q`.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem selfBraiding_add (A : QuantumGerbeTheory.{w}) (x y : A.S) :
    A.selfBraiding (x + y) = A.selfBraiding x * A.selfBraiding y *
      (AddCircle.toCircle (QuadraticMap.polar A.q x y) : ℂ) := by
  simp only [QuantumGerbeTheory.selfBraiding, QuadraticMap.polar, ← Circle.coe_mul,
    ← AddCircle.toCircle_add]
  congr 2
  abel

/-- `A_F` has self-braiding `e^{2πi q(-x)} = e^{2πi q(x)}`: `C_x` and its dual `C_{-x}` braid
alike.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofFinite_selfBraiding_neg (F : Type w) [AddCommGroup F]
    (q : QuadraticMap ℤ F (AddCircle (1 : ℝ))) (x : F) :
    (QuantumGerbeTheory.ofFinite F q).selfBraiding (-x) =
      (QuantumGerbeTheory.ofFinite F q).selfBraiding x := by
  refine (congrArg (QuantumGerbeTheory.ofFinite F q).selfBraiding
    (neg_one_zsmul (x : (QuantumGerbeTheory.ofFinite F q).S))).symm.trans ?_
  exact (selfBraiding_zsmul (QuantumGerbeTheory.ofFinite F q) (-1) x).trans (by norm_num)

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Submodule ℤ V}

/-- `A_t` has self-braiding `σ(ξ, ξ) = exp(−πi ⟨ξ, ξ⟩)` (`q(ξ) = −⟨ξ, ξ⟩/2`), the printed braiding
section of `Sky^τ[t]` on the diagonal.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofLie_selfBraiding (τ : TwistedSkyscraper.Twisting L) (ξ : V) :
    (QuantumGerbeTheory.ofLie τ).selfBraiding ξ = TwistedSkyscraper.liftedBraiding τ ξ ξ := by
  change (AddCircle.toCircle ((-(τ.form ξ ξ / 2) : ℝ) : AddCircle (1 : ℝ)) : ℂ) =
    Complex.exp (-(Real.pi * Complex.I * (τ.form ξ ξ : ℂ)))
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- In `A_t` a vector of norm `⟨ξ, ξ⟩ = 1` has self-braiding `-1` (`σ(ξ, ξ) = e^{−πi}`).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofLie_selfBraiding_of_norm_one (τ : TwistedSkyscraper.Twisting L) (ξ : V)
    (h : τ.form ξ ξ = 1) : (QuantumGerbeTheory.ofLie τ).selfBraiding ξ = -1 := by
  rw [ofLie_selfBraiding, TwistedSkyscraper.liftedBraiding, h, Complex.ofReal_one, mul_one,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- In `A_t` a vector of norm `⟨ξ, ξ⟩ = 1/2` has self-braiding `-i` (`σ(ξ, ξ) = e^{−πi/2}`): the
value that tells the printed sign of `σ` from its inverse.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofLie_selfBraiding_of_norm_half (τ : TwistedSkyscraper.Twisting L) (ξ : V)
    (h : τ.form ξ ξ = 1 / 2) : (QuantumGerbeTheory.ofLie τ).selfBraiding ξ = -Complex.I := by
  rw [ofLie_selfBraiding, TwistedSkyscraper.liftedBraiding, h]
  convert Complex.exp_neg_pi_div_two_mul_I using 2
  push_cast
  ring

/-- `A_{t^(n)}`: `q([ξ]) = −⟨ξ, ξ⟩/2 mod 1` for every lift `ξ` of a point of `t^(n)` (the
descended quadratic map is independent of the representative).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofApprox_q_mk (τ : TwistedSkyscraper.Twisting L) (n : ℕ+) (ξ : V)
    (h : (ξ : TwistedSkyscraper.CoveringTorus L n) ∈ TwistedSkyscraper.liftedTorsion τ n) :
    (QuantumGerbeTheory.ofApprox τ n).q ⟨ξ, h⟩ =
      ((-(τ.form ξ ξ / 2) : ℝ) : AddCircle (1 : ℝ)) :=
  if_pos h

/-- `A_{t^(n)}` has the self-braiding `σ(ξ, ξ) = exp(−πi ⟨ξ, ξ⟩)` of `A_t` at every lift `ξ`.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofApprox_selfBraiding_mk (τ : TwistedSkyscraper.Twisting L) (n : ℕ+) (ξ : V)
    (h : (ξ : TwistedSkyscraper.CoveringTorus L n) ∈ TwistedSkyscraper.liftedTorsion τ n) :
    (QuantumGerbeTheory.ofApprox τ n).selfBraiding ⟨ξ, h⟩ =
      TwistedSkyscraper.liftedBraiding τ ξ ξ := by
  change (AddCircle.toCircle ((QuantumGerbeTheory.ofApprox τ n).q ⟨ξ, h⟩) : ℂ) = _
  rw [ofApprox_q_mk, ← ofLie_selfBraiding]
  rfl

/-- In `A_{t^(n)}` the unit `0 ∈ t_(n)` has trivial self-braiding, computed at the lift `nπ` of
`0` for any `π ∈ Π` (`⟨nπ, nπ⟩ = n²⟨π, π⟩` is even).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem ofApprox_selfBraiding_zero (τ : TwistedSkyscraper.Twisting L) (n : ℕ+) :
    (QuantumGerbeTheory.ofApprox τ n).selfBraiding 0 = 1 :=
  selfBraiding_zero _

/-- The model of `A(pt⁻)` obtained from a model `D` of `A(pt⁺)` by Mathlib's `reverseBraiding`
(`β'_{X,Y} = β_{Y,X}⁻¹`): its self-braiding on `C_x` is `(selfBraiding x)⁻¹`. -/
def pointValueReverse {A : QuantumGerbeTheory.{w}} (D : A.pointValue.{u, v} 1) :
    A.pointValue.{u, v} (-1) where
  carrier := D.carrier
  braided := reverseBraiding D.carrier
  sky := D.sky
  finrank_endo := D.finrank_endo
  hom_eq_zero := D.hom_eq_zero
  generates := D.generates
  tensor := D.tensor
  unit := D.unit
  selfBraiding x := by
    change (β_ (D.sky x) (D.sky x)).inv = _
    have hne : A.selfBraiding x ≠ 0 := fun h => by
      simpa [h] using norm_selfBraiding A x
    refine Iso.inv_ext ?_
    rw [D.selfBraiding x, Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
    simp only [Units.val_one, zpow_one, Units.val_neg, zpow_neg]
    rw [mul_inv_cancel₀ hne, one_smul]

/-- The reversed model's self-braiding on `C_x` inverts that of `D`.
Catalogue: qt-con-value-of-a-on-the-point. -/
theorem pointValueReverse_selfBraiding_comp {A : QuantumGerbeTheory.{w}}
    (D : A.pointValue.{u, v} 1) (x : A.S) :
    (β_ ((pointValueReverse D).sky x) ((pointValueReverse D).sky x)).hom ≫
      (β_ (D.sky x) (D.sky x)).hom = 𝟙 _ :=
  (β_ (D.sky x) (D.sky x)).inv_hom_id

/-- Degenerate: in every model of `A(pt^ε)` the unit `C_0` has trivial self-braiding.
Catalogue: qt-con-value-of-a-on-the-point. -/
theorem pointValue_selfBraiding_unit {A : QuantumGerbeTheory.{w}} {ε : ℤˣ}
    (C : A.pointValue.{u, v} ε) : (β_ (C.sky 0) (C.sky 0)).hom = 𝟙 _ := by
  rw [C.selfBraiding 0, selfBraiding_zero, one_zpow, one_smul]

/-- Orientation reversal: `A(pt⁻)` is `A(pt⁺)` of the theory with `q` negated (the self-braidings
`e^{2πi q(x)}` inverted), with no model of either point value assumed.
Catalogue: qt-con-value-of-a-on-the-point. -/
theorem pointValue_neg_eq (A : QuantumGerbeTheory.{w}) :
    A.pointValue.{u, v} (-1) = (⟨A.S, -A.q⟩ : QuantumGerbeTheory.{w}).pointValue.{u, v} 1 := by
  have h : ∀ x, A.selfBraiding x ^ ((-1 : ℤˣ) : ℤ) =
      (⟨A.S, -A.q⟩ : QuantumGerbeTheory.{w}).selfBraiding x ^ ((1 : ℤˣ) : ℤ) := fun x => by
    simp only [QuantumGerbeTheory.selfBraiding, Units.val_neg, Units.val_one, zpow_neg, zpow_one,
      neg_apply, AddCircle.toCircle_neg, Circle.coe_inv]
  simp only [QuantumGerbeTheory.pointValue, h]

/-- Degenerate: for the untwisted theory `q = 0` the two orientations of the point have the same
value (every self-braiding is `1`, so reversing the braiding changes nothing).
Catalogue: qt-con-value-of-a-on-the-point. -/
theorem pointValue_ofFinite_zero (F : Type w) [AddCommGroup F] :
    (QuantumGerbeTheory.ofFinite F 0).pointValue.{u, v} 1 =
      (QuantumGerbeTheory.ofFinite F 0).pointValue.{u, v} (-1) := by
  have h : ∀ (ε : ℤˣ) (x : F), (QuantumGerbeTheory.ofFinite F 0).selfBraiding x ^ (ε : ℤ) = 1 :=
    fun ε x => by
      change (AddCircle.toCircle ((0 : QuadraticMap ℤ F (AddCircle (1 : ℝ))) x) : ℂ) ^ (ε : ℤ) = 1
      rw [zero_apply, AddCircle.toCircle_zero, Circle.coe_one, one_zpow]
  have e : (fun x : F => (QuantumGerbeTheory.ofFinite F 0).selfBraiding x ^ ((1 : ℤˣ) : ℤ)) =
      fun x => (QuantumGerbeTheory.ofFinite F 0).selfBraiding x ^ ((-1 : ℤˣ) : ℤ) :=
    funext fun x => (h 1 x).trans (h (-1) x).symm
  exact congrArg (TwistedSkyscraper.BraidedSkyscraperCategory.{u, v, w} F) e

/-- The twist of `R` is a normalized 2-cocycle of `F × F` (so `R` is the library's `L^θ`).
Catalogue: qt-con-the-2-algebra-r-assigned-to-the-circle-by-a-f. -/
theorem circleCocycle_isNormalized {F : Type w} [AddCommGroup F]
    (q : QuadraticMap ℤ F (AddCircle (1 : ℝ))) :
    groupCohomology.IsNormalizedMulCocycle₂ (QuantumGerbeTheory.circleCocycle q) where
  isMulCocycle₂ := by
    intro g h j
    have key : QuantumGerbeTheory.circleCocycle q (g * h, j) *
        QuantumGerbeTheory.circleCocycle q (g, h) = QuantumGerbeTheory.circleCocycle q (h, j) *
        QuantumGerbeTheory.circleCocycle q (g, h * j) := by
      simp only [QuantumGerbeTheory.circleCocycle, toAdd_mul, Prod.fst_add, Prod.snd_add,
        QuadraticMap.polar_add_left, QuadraticMap.polar_add_right, AddCircle.toCircle_add, map_mul]
      simp only [mul_comm, mul_assoc]
    exact key
  map_one_one := by
    simp [QuantumGerbeTheory.circleCocycle]

/-- The bilinear map `B((a, b), (c, d)) = a d / 2` on `(ℤ/2)²`, whose quadratic map
`q(a, b) = ab/2` is the hyperbolic (non-degenerate) one. -/
def hypBilin : LinearMap.BilinMap ℤ (ZMod 2 × ZMod 2) (AddCircle (1 : ℝ)) :=
  LinearMap.mk₂ ℤ (fun x y => ZMod.toAddCircle (x.1 * y.2))
    (fun x x' y => by simp only [Prod.fst_add, add_mul, map_add])
    (fun c x y => by simp only [Prod.smul_fst, smul_mul_assoc, map_zsmul])
    (fun x y y' => by simp only [Prod.snd_add, mul_add, map_add])
    (fun c x y => by simp only [Prod.smul_snd, mul_smul_comm, map_zsmul])

/-- `e^{2πi · 1/2} = -1`. -/
theorem toCircle_toAddCircle_one :
    (AddCircle.toCircle (ZMod.toAddCircle (1 : ZMod 2)) : ℂ) = -1 := by
  rw [ZMod.toAddCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  convert Complex.exp_pi_mul_I using 3
  rw [show ZMod.val (1 : ZMod 2) = 1 from rfl]
  push_cast
  ring

/-- For the hyperbolic `q` on `(ℤ/2)²`, `R` is not commutative: `u_x [y] = -[y] u_x` when
`b(x, y) = 1/2` (the untwisted crossed product `ℂ[F × F]` is commutative).
Catalogue: qt-con-the-2-algebra-r-assigned-to-the-circle-by-a-f. -/
theorem circleAlgebra_not_comm :
    ∃ a b : QuantumGerbeTheory.circleAlgebra hypBilin.toQuadraticMap, a * b ≠ b * a := by
  refine ⟨QuantumGerbeTheory.weylGenerator _ ((0, 0), (1, 0)),
    QuantumGerbeTheory.weylGenerator _ ((0, 1), (0, 0)), fun h => ?_⟩
  have h1 := congrArg (fun f : QuantumGerbeTheory.circleAlgebra hypBilin.toQuadraticMap =>
    (id (α := Module.End ℂ _) f.1) (Finsupp.single 1 1)
      (Multiplicative.ofAdd (((0, 1), (1, 0)) : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)))) h
  change CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle hypBilin.toQuadraticMap)
      (Multiplicative.ofAdd ((0, 0), (1, 0))) (CrossedGroupAlgebra.twistedOp ℂ
        (QuantumGerbeTheory.circleCocycle hypBilin.toQuadraticMap)
        (Multiplicative.ofAdd ((0, 1), (0, 0))) (Finsupp.single 1 1)) _ =
    CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle hypBilin.toQuadraticMap)
      (Multiplicative.ofAdd ((0, 1), (0, 0))) (CrossedGroupAlgebra.twistedOp ℂ
        (QuantumGerbeTheory.circleCocycle hypBilin.toQuadraticMap)
        (Multiplicative.ofAdd ((0, 0), (1, 0))) (Finsupp.single 1 1)) _ at h1
  simp only [CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single, LinearMap.smul_apply,
    Finsupp.lsingle_apply, map_smul, Finsupp.smul_apply, QuantumGerbeTheory.circleCocycle,
    toAdd_ofAdd, toAdd_one, Prod.fst_zero, Prod.snd_zero,
    LinearMap.BilinMap.polar_toQuadraticMap, hypBilin,
    LinearMap.mk₂_apply, mul_one, mul_zero, map_zero, add_zero, zero_add,
    AddCircle.toCircle_zero, Circle.toUnits_apply, Units.val_mk0,
    toCircle_toAddCircle_one, smul_eq_mul, one_mul, ← ofAdd_add, Prod.mk_add_mk,
    Finsupp.single_apply] at h1
  all_goals norm_num at h1

/-- Degenerate: for `q = 0` the twist is trivial and `R = ℂ[F × F]` is commutative.
Catalogue: qt-con-the-2-algebra-r-assigned-to-the-circle-by-a-f. -/
theorem circleAlgebra_zero_comm {F : Type w} [AddCommGroup F]
    (a b : QuantumGerbeTheory.circleAlgebra (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ)))) :
    a * b = b * a := by
  have hθ : ∀ g, QuantumGerbeTheory.circleCocycle
      (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ))) g = 1 := fun g => by
    simp [QuantumGerbeTheory.circleCocycle, QuadraticMap.polar, ]
  have hop : ∀ α β : Multiplicative (F × F),
      (CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle
        (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ)))) α :
          CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F))) *
        CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle 0) β =
      CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle 0) β *
        CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle 0) α := by
    intro α β
    apply Finsupp.lhom_ext
    intro γ r
    show CrossedGroupAlgebra.twistedOp ℂ _ α (CrossedGroupAlgebra.twistedOp ℂ _ β
        (Finsupp.single γ r)) = CrossedGroupAlgebra.twistedOp ℂ _ β
        (CrossedGroupAlgebra.twistedOp ℂ _ α (Finsupp.single γ r))
    simp only [CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single, Finsupp.lsingle_apply, hθ,
      Units.val_one, one_smul]
    rw [mul_left_comm]
  have hcomm : ∀ x ∈ ⋃ α, (CrossedGroupAlgebra.twistedPiece ℂ
      (QuantumGerbeTheory.circleCocycle (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ)))) α :
        Set (CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))),
      ∀ y ∈ ⋃ α, (CrossedGroupAlgebra.twistedPiece ℂ
        (QuantumGerbeTheory.circleCocycle (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ)))) α :
          Set (CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))),
      x * y = y * x := by
    intro x hx y hy
    obtain ⟨α, hx⟩ := Set.mem_iUnion.1 hx
    obtain ⟨β, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hy
    change (c • (CrossedGroupAlgebra.twistedOp ℂ _ α :
        CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))) *
      (d • (CrossedGroupAlgebra.twistedOp ℂ _ β :
        CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))) =
      (d • (CrossedGroupAlgebra.twistedOp ℂ _ β :
        CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))) *
      (c • (CrossedGroupAlgebra.twistedOp ℂ _ α :
        CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F))))
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hop, mul_comm c d]
  have hle := Algebra.adjoin_le_centralizer_centralizer ℂ (⋃ α, (CrossedGroupAlgebra.twistedPiece ℂ
    (QuantumGerbeTheory.circleCocycle (0 : QuadraticMap ℤ F (AddCircle (1 : ℝ)))) α :
      Set (CrossedGroupAlgebra.TwistedAmbient ℂ (Multiplicative (F × F)))))
  exact Subtype.ext (Set.centralizer_centralizer_comm_of_comm hcomm _ (hle a.2) _ (hle b.2))

/-- The cyclic vector `[1]` of `S_L` is an eigenvector of `l_a`, `a ∈ L`, of eigenvalue `χ(a)`.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem schrodingerModule_fixed {A : Type w} [AddCommGroup A]
    (θ : Multiplicative A × Multiplicative A → ℂˣ) (L : AddSubgroup A)
    (χ : {χ : L → ℂˣ // ∀ a b : L,
      χ a * χ b = θ (Multiplicative.ofAdd (a : A), Multiplicative.ofAdd (b : A)) * χ (a + b)})
    (a : L) :
    QuantumGerbeTheory.weylGenerator θ a •
        (Submodule.Quotient.mk 1 : QuantumGerbeTheory.schrodingerModule θ L χ) =
      ((χ.1 a : ℂˣ) : ℂ) • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Algebra.smul_def, mul_one, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨a, rfl⟩

/-- For `L = 0` and a cocycle normalized on the left, `S_0 = W` (the regular module): nothing of
`W` is killed (any `χ` has `χ(0) = 1`).
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem schrodingerModule_bot {A : Type w} [AddCommGroup A]
    (θ : Multiplicative A × Multiplicative A → ℂˣ) (hθ : ∀ γ, θ (1, γ) = 1)
    (χ : {χ : (⊥ : AddSubgroup A) → ℂˣ // ∀ a b : (⊥ : AddSubgroup A),
      χ a * χ b = θ (Multiplicative.ofAdd (a : A), Multiplicative.ofAdd (b : A)) * χ (a + b)})
    (x : GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ θ))
    (hx : (Submodule.Quotient.mk x : QuantumGerbeTheory.schrodingerModule θ ⊥ χ) = 0) :
    x = 0 := by
  have h1 : QuantumGerbeTheory.weylGenerator θ 0 = 1 := by
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro a b
    show _ = Finsupp.single a b
    simp [QuantumGerbeTheory.weylGenerator, CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single, hθ]
  have hχ : ∀ a : (⊥ : AddSubgroup A), χ.1 a = 1 := by
    intro a
    have ha : a = 0 := Subtype.ext ((AddSubgroup.mem_bot).1 a.2)
    subst ha
    have h := χ.2 0 0
    rw [add_zero, AddSubgroup.coe_zero, ofAdd_zero, hθ, one_mul] at h
    exact mul_eq_left.1 h
  rw [Submodule.Quotient.mk_eq_zero] at hx
  have hS : Submodule.span (GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ θ))
      {w | ∃ a : (⊥ : AddSubgroup A), w = QuantumGerbeTheory.weylGenerator θ a -
        algebraMap ℂ (GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ θ))
          ((χ.1 a : ℂˣ) : ℂ)} = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro w ⟨a, rfl⟩
    rw [hχ a, (AddSubgroup.mem_bot).1 a.2, h1, Units.val_one, map_one, sub_self]
  rw [hS, Submodule.mem_bot] at hx
  exact hx

/-- Along the identity `M → M` every class restricts: the subgroup is all of `H¹(M; F)`.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem boundaryLagrangian_id {F : Type w} [AddCommGroup F] (M : TopCat.{w}) :
    QuantumGerbeTheory.boundaryLagrangian (F := F) (𝟙 M) = ⊤ := by
  refine eq_top_iff.2 fun a _ => AddSubgroup.subset_closure ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective a
  have e : TopCat.pullCochain F (𝟙 M) 1 c.1 = c.1 := by
    funext σ
    simp [TopCat.pullCochain]
  refine ⟨c, by rw [e]; exact c.2, ?_⟩
  congr 1

/-- The toric-code gerbe theory `A_F`, `F = (ℤ/2)²` with the hyperbolic quadratic map
`q(a, b) = ab/2` (its generator `Sky^τ[F]` is the toric-code category `Z(Vect[ℤ/2])`: bosons
`(1, 0)`, `(0, 1)` and the fermion `(1, 1)`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §9, p. 34 (`A_F`).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
def toricCodeGerbeTheory : QuantumGerbeTheory.{0} :=
  QuantumGerbeTheory.ofFinite (ZMod 2 × ZMod 2) hypBilin.toQuadraticMap

/-- In the toric-code theory the fermion `(1, 1)` has self-braiding `-1`: the twisting is
non-trivial.
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem toricCodeGerbeTheory_selfBraiding_fermion :
    toricCodeGerbeTheory.selfBraiding ((1, 1) : ZMod 2 × ZMod 2) = -1 := by
  change (AddCircle.toCircle (ZMod.toAddCircle ((1 : ZMod 2) * 1)) : ℂ) = -1
  rw [mul_one, toCircle_toAddCircle_one]

/-- In the toric-code theory the boson `(1, 0)` has trivial self-braiding (`q(1, 0) = 0`).
Catalogue: qt-con-the-quantum-gerbe-theories-a-f-a-t-a-t-n. -/
theorem toricCodeGerbeTheory_selfBraiding_boson :
    toricCodeGerbeTheory.selfBraiding ((1, 0) : ZMod 2 × ZMod 2) = 1 := by
  change (AddCircle.toCircle (ZMod.toAddCircle ((1 : ZMod 2) * 0)) : ℂ) = 1
  rw [mul_zero, map_zero, AddCircle.toCircle_zero, Circle.coe_one]

section

open scoped Topology.Homotopy unitInterval

theorem genLoop_homotopic_const_prep (N : Type) [DecidableEq N] [Finite N] [Nontrivial N]
    (f : Ω^ N (AddCircle (1 : ℝ)) 0) : GenLoop.Homotopic f GenLoop.const := by
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have : ContractibleSpace (I^N) := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨0, ⟨{
      toFun := fun p j => σ p.1 * p.2 j
      continuous_toFun := ?_
      map_zero_left := fun y => ?_
      map_one_left := fun y => ?_ }⟩⟩
    · exact continuous_pi fun j => (unitInterval.continuous_symm.comp continuous_fst).mul
        ((continuous_apply j).comp continuous_snd)
    · funext j; simp
    · funext j; simp
  have hbd : IsPathConnected (Cube.boundary N) := by
    refine ⟨0, ⟨Classical.arbitrary N, Or.inl rfl⟩, fun {y} hy => ?_⟩
    obtain ⟨i, hi⟩ := hy
    obtain ⟨j, hj⟩ := exists_ne i
    let seg : Path (Function.update (0 : I^N) i (y i)) y :=
      { toFun := fun s k => if k = i then y i else s * y k
        continuous_toFun := continuous_pi fun k => by
          split_ifs
          · exact continuous_const
          · exact continuous_id.mul continuous_const
        source' := by funext k; by_cases hk : k = i <;> simp [hk]
        target' := by funext k; by_cases hk : k = i <;> simp [hk] }
    have hseg : ∀ s, seg s ∈ Cube.boundary N := fun s => ⟨i, by simpa [seg] using hi⟩
    let rise : Path (0 : I^N) (Function.update (0 : I^N) i (y i)) :=
      { toFun := fun s k => if k = i then s * y i else 0
        continuous_toFun := continuous_pi fun k => by
          split_ifs
          · exact continuous_id.mul continuous_const
          · exact continuous_const
        source' := by funext k; by_cases hk : k = i <;> simp [hk]
        target' := by funext k; by_cases hk : k = i <;> simp [hk, Function.update_of_ne] }
    have hrise : ∀ s, rise s ∈ Cube.boundary N := fun s => ⟨j, Or.inl (by simp [rise, hj])⟩
    exact ⟨rise.trans seg, fun s => by
      rw [Path.trans_apply]; split_ifs
      · exact hrise _
      · exact hseg _⟩
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  obtain ⟨lift, ⟨hF0, hF⟩, -⟩ := cov.existsUnique_continuousMap_lifts f.1 0 0
    (by rw [f.2 0 ⟨Classical.arbitrary N, Or.inl rfl⟩]; rfl)
  have hFb : ∀ y ∈ Cube.boundary N, lift y = 0 := by
    intro y hy
    have hpre := hbd.isConnected.isPreconnected
    have hT : _root_.IsDiscrete ((AddSubgroup.zmultiples (1 : ℝ) : Set ℝ)) :=
      isDiscrete_iff_discreteTopology.2
        (inferInstanceAs (DiscreteTopology (AddSubgroup.zmultiples (1 : ℝ))))
    rw [← hF0]
    refine hpre.constant_of_mapsTo hT lift.continuous.continuousOn (fun z hz => ?_) (x := y)
      (y := 0) hy ⟨Classical.arbitrary N, Or.inl rfl⟩
    have h0 : ((lift z : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      have := congrFun hF z
      simp only [Function.comp_apply] at this
      rw [this]
      exact f.2 z hz
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
    exact ⟨n, hn⟩
  refine ⟨{ toFun := fun p => ((σ p.1 : ℝ) * lift p.2 : ℝ)
            continuous_toFun := by fun_prop
            map_zero_left := fun y => ?_
            map_one_left := fun y => ?_
            prop' := fun t y hy => ?_ }⟩
  · have := congrFun hF y
    simp only [Function.comp_apply] at this
    simpa using this
  · simp [GenLoop.const]
  · have := congrFun hF y
    simp only [Function.comp_apply] at this
    simp [hFb y hy, ← this]

/-- `ℤ ≃+ zmultiples 1 ⊆ ℝ`, `n ↦ n • 1` (the deck group of `ℝ → ℝ/ℤ`). -/
def intEquivZMultiplesOne_prep : ℤ ≃+ AddSubgroup.zmultiples (1 : ℝ) :=
  (AddMonoidHom.ofInjective (f := zmultiplesHom ℝ 1) fun m n h => by
    simpa using h).trans (AddEquiv.addSubgroupCongr (AddSubgroup.range_zmultiplesHom 1))

/-- Reals equal modulo an integer give the same point of `T = ℝ/ℤ`. -/
theorem coe_addCircle_eq_of_sub_prep (x y : ℝ) (k : ℤ) (h : (k : ℝ) = x - y) :
    (x : AddCircle (1 : ℝ)) = y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simpa using h⟩

/-- Every element of `ℤ/2` is `0` or `1`. -/
theorem zmodTwo_eq_zero_or_one_prep : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

/-- `x + x = 0` in `ℤ/2`. -/
theorem zmodTwo_add_self_prep : ∀ x : ZMod 2, x + x = 0 := by decide

/-- The function `ℤ/2 → T`, `0 ↦ 0`, `1 ↦ 1/4`. -/
def quarterFun_prep (x : ZMod 2) : AddCircle (1 : ℝ) :=
  if x = 0 then 0 else ((1 / 4 : ℝ) : AddCircle (1 : ℝ))

/-- The quadratic map `q : ℤ/2 → T`, `q(1) = 1/4` (polar `b(x, y) = xy/2`). -/
def quarterQuadratic_prep : QuadraticMap ℤ (ZMod 2) (AddCircle (1 : ℝ)) where
  toFun := quarterFun_prep
  toFun_smul a x := by
    rcases zmodTwo_eq_zero_or_one_prep x with rfl | rfl
    · simp [quarterFun_prep]
    · have h1 : quarterFun_prep 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := if_neg (by decide)
      rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩
      · rw [mul_smul, two_smul, zmodTwo_add_self_prep, h1, ← AddCircle.coe_zsmul,
          quarterFun_prep, if_pos rfl, ← AddCircle.coe_zero]
        exact coe_addCircle_eq_of_sub_prep _ _ (-(m * m))
          (by rw [zsmul_eq_mul]; push_cast; ring)
      · rw [add_smul, mul_smul, two_smul, zmodTwo_add_self_prep, zero_add, one_smul, h1,
          ← AddCircle.coe_zsmul]
        exact coe_addCircle_eq_of_sub_prep _ _ (-(m * m + m))
          (by rw [zsmul_eq_mul]; push_cast; ring)
  exists_companion' := ⟨LinearMap.mk₂ ℤ (fun x y => ZMod.toAddCircle (x * y))
    (fun x x' y => by simp only [add_mul, map_add])
    (fun c x y => by simp only [smul_mul_assoc, map_zsmul])
    (fun x y y' => by simp only [mul_add, map_add])
    (fun c x y => by simp only [mul_smul_comm, map_zsmul]), fun x y => by
      simp only [LinearMap.mk₂_apply]
      rcases zmodTwo_eq_zero_or_one_prep x with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one_prep y with rfl | rfl
      · simp [quarterFun_prep]
      · simp [quarterFun_prep]
      · simp [quarterFun_prep]
      · rw [zmodTwo_add_self_prep, mul_one, ZMod.toAddCircle_apply, quarterFun_prep, if_pos rfl,
          quarterFun_prep, if_neg (by decide), ← AddCircle.coe_add, ← AddCircle.coe_add,
          ← AddCircle.coe_zero]
        exact coe_addCircle_eq_of_sub_prep _ _ (-1) (by
          rw [show ZMod.val (1 : ZMod 2) = 1 from rfl]; norm_num)⟩

/-- `q(1) = 1/4` for `quarterQuadratic_prep`: the hypothesis of
`schrodingerModule_diagonal_nontrivial` is met. -/
theorem quarterQuadratic_prep_one :
    quarterQuadratic_prep 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  show quarterFun_prep 1 = _
  exact if_neg (by decide)

end

/-- The circle `ℝ/ℤ` as an Eilenberg–MacLane space `K(ℤ, 1)`, based at `0`: path-connected,
`π_1 ≅ ℤ` (the deck group of the universal cover `ℝ → ℝ/ℤ`, via Mathlib's
`IsAddQuotientCoveringMap.fundamentalGroupEquiv`) and `π_k = 0` for `k ≥ 2`
(`genLoop_homotopic_const_prep`).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §5.2, p. 20 (`K(A, n)`);
the circle is the standard `K(ℤ, 1)`.
Catalogue: qt-def-gerbe-banded-by-a-finite-abelian-group. -/
def kZOne_prepWitness : EilenbergMacLaneSpace ℤ 1 where
  carrier := TopCat.of (AddCircle (1 : ℝ))
  base := (0 : AddCircle (1 : ℝ))
  subsingleton_homotopyGroup k hk := by
    rcases k with _ | _ | k
    · exact (HomotopyGroup.pi0EquivZerothHomotopy (X := AddCircle (1 : ℝ)) (x := 0)).subsingleton
    · exact absurd rfl hk
    · change Subsingleton (π_ (k + 1 + 1) (AddCircle (1 : ℝ)) 0)
      have : Nontrivial (Fin (k + 1 + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => Quotient.sound ?_⟩
      exact (genLoop_homotopic_const_prep _ f).trans (genLoop_homotopic_const_prep _ g).symm
  homotopyGroupEquiv :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := AddCircle (1 : ℝ)) (x := 0)).trans <|
      ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).fundamentalGroupEquiv
        (⟨0, rfl⟩ : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {0})).trans <|
      MulOpposite.opMulEquiv.symm.trans
        (AddEquiv.toMultiplicative intEquivZMultiplesOne_prep.symm)

end GerbeSanity

namespace GerbeSanity

variable {F : Type u} [AddCommGroup F]

/-- On the point, the gerbes with band `ℤ/2` form a nontrivial type (constant maps at two distinct
points of `K(ℤ/2, 2)`): this rules out the empty and the one-point type. The model `E` is an
input, since no closed `K(ℤ/2, 2)` is built in this library.
Catalogue: qt-def-gerbe-banded-by-a-finite-abelian-group. -/
theorem gerbe_point_nontrivial (E : EilenbergMacLaneSpace (ZMod 2) 2) :
    Nontrivial (EilenbergMacLaneSpace.Gerbe E (TopCat.of PUnit.{1})) := by
  have : Nontrivial E.carrier := not_subsingleton_iff_nontrivial.1 (carrier_not_subsingleton E)
  obtain ⟨a, b, hab⟩ := exists_pair_ne E.carrier
  exact ⟨⟨ContinuousMap.const _ a, ContinuousMap.const _ b,
    fun h => hab (congrArg (fun g : C(PUnit.{1}, E.carrier) => g PUnit.unit) h)⟩⟩

/-- On the point, the 2-groupoid `F_F(pt)` for `F = ℤ/2` has two distinct objects (the constant
gerbes at two distinct points of `K(ℤ/2, 2)`): this rules out the empty and the one-point type.
The model `E` is an input, since no closed `K(ℤ/2, 2)` is built in this library.
Catalogue: qt-def-gerbe-banded-by-a-finite-abelian-group. -/
theorem gerbeTwoGroupoid_point_nontrivial (E : EilenbergMacLaneSpace (ZMod 2) 2) :
    Nontrivial (EilenbergMacLaneSpace.GerbeTwoGroupoid E (TopCat.of PUnit.{1})) := by
  have := gerbe_point_nontrivial E
  obtain ⟨G, G', h⟩ := exists_pair_ne (EilenbergMacLaneSpace.Gerbe E (TopCat.of PUnit.{1}))
  exact ⟨⟨⟨G⟩, ⟨G'⟩, fun e => h (congrArg FundamentalTwoGroupoid.as e)⟩⟩

/-- The constant `T`-valued 4-cochain at `1/2`: a cocycle, its coboundary being the alternating
sum of six equal terms. A level with nonzero values, used to test the lagrangian and the action. -/
def halfCocycle (Y : TopCat.{u}) : Y.singularCocycles (AddCircle (1 : ℝ)) 4 :=
  ⟨fun _ => ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), by
    refine AddMonoidHom.mem_ker.2 (funext fun σ => ?_)
    simp [TopCat.singularCoboundary, Fin.sum_univ_succ]⟩

/-- The lagrangian of the constant gerbe on the point for the level `halfCocycle` takes the value
`1/2 ≠ 0` on the 4-simplex of the point: this rules out the zero cochain.
The model `E` is an input, since no closed `K(F, 2)` is built in this library.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem lagrangian_halfCocycle_point (E : EilenbergMacLaneSpace F 2) :
    EilenbergMacLaneSpace.lagrangian (halfCocycle E.carrier)
        (ContinuousMap.const (TopCat.of PUnit.{u + 1}) E.base) (pointSimplex (Opposite.op ⦋4⦌)) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) :=
  rfl

/-- The action of the constant gerbe on the point for the level `halfCocycle`, paired with the
4-chain `1 · σ₄` (the point carries no nonzero 4-cycle), is `1/2 ≠ 0`: this rules out the
constant `0`. The model `E` is an input, since no closed `K(F, 2)` is built in this library.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem action_halfCocycle_point (E : EilenbergMacLaneSpace F 2) :
    EilenbergMacLaneSpace.action (halfCocycle E.carrier)
        (Finsupp.single (pointSimplex (Opposite.op ⦋4⦌)) 1)
        (ContinuousMap.const (TopCat.of PUnit.{u + 1}) E.base) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [EilenbergMacLaneSpace.action, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  rfl

/-- `q_X` of the class of the constant gerbe on the point for the level `halfCocycle`, paired with
the 4-chain `1 · σ₄`, is `1/2 ≠ 0`: this rules out the constant `0`.
The model `E` is an input, since no closed `K(F, 2)` is built in this library.
Catalogue: qt-con-lagrangian-and-action-q-x-for-the-f-gerbe-quadratic-theory. -/
theorem classAction_halfCocycle_point (E : EilenbergMacLaneSpace F 2) :
    EilenbergMacLaneSpace.classAction (halfCocycle E.carrier)
        (Finsupp.single (pointSimplex (Opposite.op ⦋4⦌)) 1)
        (ZerothHomotopy.mk (ContinuousMap.const (TopCat.of PUnit.{u + 1}) E.base)) =
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rw [EilenbergMacLaneSpace.classAction, EilenbergMacLaneSpace.action,
    Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  rfl

/-- `A_F(M)` for `M = Σ = pt`, `F = ℤ/2` and the trivial cocycle is a nonzero module (it is the
line `W = ℂ`, the class `[1]` is not zero): this rules out the zero module.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem threeManifoldValue_point_nontrivial :
    Nontrivial (QuantumGerbeTheory.threeManifoldValue (F := ZMod 2)
      (𝟙 (TopCat.of PUnit.{1})) (fun _ => 1) ⟨fun _ => 1, fun _ _ => rfl⟩) := by
  have hsub : Subsingleton ((TopCat.of PUnit.{1}).singularCohomology (ZMod 2) 1) :=
    (Nat.card_eq_one_iff_unique.1 (card_cohomology_point_one (F := ZMod 2))).1
  have : Nontrivial (CrossedGroupAlgebra.TwistedAmbient ℂ
      (Multiplicative ((TopCat.of PUnit.{1}).singularCohomology (ZMod 2) 1))) :=
    inferInstanceAs (Nontrivial (Module.End ℂ (_ →₀ ℂ)))
  refine ⟨⟨Submodule.Quotient.mk 1, 0, fun h => ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.span_eq_bot.2 ?_, Submodule.mem_bot] at h
  · exact one_ne_zero h
  rintro w ⟨a, rfl⟩
  have ha : (a : (TopCat.of PUnit.{1}).singularCohomology (ZMod 2) 1) = 0 :=
    Subsingleton.elim _ _
  have h1 : QuantumGerbeTheory.weylGenerator
      (fun _ : Multiplicative ((TopCat.of PUnit.{1}).singularCohomology (ZMod 2) 1) ×
        Multiplicative ((TopCat.of PUnit.{1}).singularCohomology (ZMod 2) 1) => (1 : ℂˣ)) 0 =
      1 := by
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro a b
    show _ = Finsupp.single a b
    simp [QuantumGerbeTheory.weylGenerator, CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single]
  rw [ha, h1]
  dsimp only
  rw [Units.val_one, map_one, sub_self]

/-- For `F = ℤ/2` and a `q` with `q(1) = 1/4` (`quarterQuadratic_prep` is one), the module
`schrodingerModule` of the circle's twisted algebra `L^θ[F × F]` at the diagonal
`L = {0, (1, 1)}` is nonzero for every `χ`: `θ((1, 1), (1, 1)) = e^{2πi b(1, 1)} = -1`, so
`l_{(1,1)}² = -1 = χ(1, 1)²`, and `l_{(1,1)} + χ(1, 1)` (nonzero) is killed on the right by every
element of the left ideal. With `χ = 1` (the trivial character) the quotient would be zero.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem schrodingerModule_diagonal_nontrivial :
    ∀ q : QuadraticMap ℤ (ZMod 2) (AddCircle (1 : ℝ)), q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) →
      ∀ χ : {χ : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2) → ℂˣ //
        ∀ a b : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
          χ a * χ b = QuantumGerbeTheory.circleCocycle q (Multiplicative.ofAdd (a : ZMod 2 × ZMod 2),
            Multiplicative.ofAdd (b : ZMod 2 × ZMod 2)) * χ (a + b)},
      Nontrivial (QuantumGerbeTheory.schrodingerModule (QuantumGerbeTheory.circleCocycle q)
        (AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2)) χ) := by
  intro q hq χ
  have hb : QuadraticMap.polar q 1 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuadraticMap.polar, zmodTwo_add_self_prep, map_zero, hq, zero_sub,
      ← AddCircle.coe_neg, ← AddCircle.coe_sub]
    exact coe_addCircle_eq_of_sub_prep _ _ (-1) (by norm_num)
  have hc : ∀ c : ZMod 2, 1 + c + c = 1 := by decide
  have he : (AddCircle.toCircle (((1 / 2 : ℝ)) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    convert Complex.exp_pi_mul_I using 3
    push_cast
    ring
  have hl : QuantumGerbeTheory.weylGenerator (QuantumGerbeTheory.circleCocycle q)
      ((1, 1) : ZMod 2 × ZMod 2) * QuantumGerbeTheory.weylGenerator
        (QuantumGerbeTheory.circleCocycle q) ((1, 1) : ZMod 2 × ZMod 2) = -1 := by
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro γ k
    show CrossedGroupAlgebra.twistedOp ℂ (QuantumGerbeTheory.circleCocycle q)
      (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) (CrossedGroupAlgebra.twistedOp ℂ
        (QuantumGerbeTheory.circleCocycle q) (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2))
          (Finsupp.single γ k)) = -Finsupp.single γ k
    simp only [CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single, LinearMap.smul_apply,
      Finsupp.lsingle_apply, Finsupp.smul_single, QuantumGerbeTheory.circleCocycle,
      smul_eq_mul, ← mul_assoc]
    have hα : Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2) *
        Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2) * γ = γ := by
      rw [← ofAdd_add, show ((1, 1) + (1, 1) : ZMod 2 × ZMod 2) = 0 from rfl, ofAdd_zero, one_mul]
    rw [hα, ← Finsupp.single_neg]
    congr 1
    rw [← Units.val_mul, ← map_mul, ← AddCircle.toCircle_add, ← QuadraticMap.polar_add_right]
    simp only [toAdd_mul, toAdd_ofAdd, Prod.fst_add, hc, hb, Circle.toUnits_apply,
      Units.val_mk0, he]
    ring
  have hθ1 : ∀ γ, QuantumGerbeTheory.circleCocycle q (1, γ) = 1 := fun γ => by
    simp [QuantumGerbeTheory.circleCocycle]
  have h0 : QuantumGerbeTheory.weylGenerator (QuantumGerbeTheory.circleCocycle q)
      (0 : ZMod 2 × ZMod 2) = 1 := by
    apply Subtype.ext
    apply Finsupp.lhom_ext
    intro a b
    show _ = Finsupp.single a b
    simp [QuantumGerbeTheory.weylGenerator, CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single,
      hθ1]
  have hχ0 : χ.1 0 = 1 := by
    have h := χ.2 0 0
    rw [add_zero, AddSubgroup.coe_zero, ofAdd_zero, hθ1, one_mul] at h
    exact mul_eq_left.1 h
  obtain ⟨d, hd⟩ : ∃ d : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
      (d : ZMod 2 × ZMod 2) = (1, 1) := ⟨⟨(1, 1), AddSubgroup.mem_zmultiples _⟩, rfl⟩
  have hdd : d + d = 0 := Subtype.ext (by rw [AddSubgroup.coe_add, hd, AddSubgroup.coe_zero]; rfl)
  have hθd : ((QuantumGerbeTheory.circleCocycle q (Multiplicative.ofAdd (d : ZMod 2 × ZMod 2),
      Multiplicative.ofAdd (d : ZMod 2 × ZMod 2)) : ℂˣ) : ℂ) = -1 := by
    rw [hd]
    simp only [QuantumGerbeTheory.circleCocycle, toAdd_ofAdd, hb, Circle.toUnits_apply,
      Units.val_mk0, he]
  have hχd : ((χ.1 d : ℂˣ) : ℂ) * χ.1 d = -1 := by
    have h := congrArg (fun u : ℂˣ => (u : ℂ)) (χ.2 d d)
    simp only [Units.val_mul] at h
    rw [h, hθd, hdd, hχ0, Units.val_one, mul_one]
  have hgen : ∀ a : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
      (a : ZMod 2 × ZMod 2) = 0 ∨ a = d := by
    intro a
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 a.2
    rcases zmodTwo_eq_zero_or_one_prep (n : ZMod 2) with h | h
    · left
      rw [← hn, Prod.smul_mk, zsmul_eq_mul, mul_one, h]
      rfl
    · right
      apply Subtype.ext
      rw [hd, ← hn, Prod.smul_mk, zsmul_eq_mul, mul_one, h]
  have hspan : Submodule.span (GroupGrading.carrier
      (CrossedGroupAlgebra.twistedPiece ℂ (QuantumGerbeTheory.circleCocycle q)))
      {w | ∃ a : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
        w = QuantumGerbeTheory.weylGenerator (QuantumGerbeTheory.circleCocycle q) a -
          algebraMap ℂ (GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ
            (QuantumGerbeTheory.circleCocycle q))) (χ.1 a)} ≤
      LinearMap.ker (LinearMap.toSpanSingleton _ _
        (QuantumGerbeTheory.weylGenerator (QuantumGerbeTheory.circleCocycle q) d +
          algebraMap ℂ (GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ
            (QuantumGerbeTheory.circleCocycle q))) (χ.1 d))) := by
    rw [Submodule.span_le]
    rintro w ⟨a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    rcases hgen a with ha | rfl
    · have ha' : a = 0 := Subtype.ext ha
      subst ha'
      rw [AddSubgroup.coe_zero, h0, hχ0, Units.val_one, map_one, sub_self, zero_mul]
    · rw [hd, sub_mul, mul_add, mul_add, hl, ← map_mul, hχd, Algebra.commutes, map_neg, map_one]
      abel
  have hr : QuantumGerbeTheory.weylGenerator (QuantumGerbeTheory.circleCocycle q) d +
      algebraMap ℂ (GroupGrading.carrier (CrossedGroupAlgebra.twistedPiece ℂ
        (QuantumGerbeTheory.circleCocycle q))) (χ.1 d) ≠ 0 := by
    intro h
    have hw : (id (α := Module.End ℂ _) (QuantumGerbeTheory.weylGenerator
        (QuantumGerbeTheory.circleCocycle q) ((1, 1) : ZMod 2 × ZMod 2)).1)
          (Finsupp.single 1 1) 1 = 0 := by
      simp [QuantumGerbeTheory.weylGenerator, CrossedGroupAlgebra.twistedOp, Finsupp.lsum_single,
        ofAdd_eq_one]
    rw [hd] at h
    rw [eq_neg_of_add_eq_zero_left h] at hw
    simp only [Subalgebra.coe_neg, Subalgebra.coe_algebraMap] at hw
    change (-(algebraMap ℂ (Module.End ℂ (Multiplicative (ZMod 2 × ZMod 2) →₀ ℂ))
      ((χ.1 d : ℂˣ) : ℂ))) (Finsupp.single 1 1) 1 = 0 at hw
    rw [LinearMap.neg_apply, Module.algebraMap_end_apply, Finsupp.neg_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, neg_eq_zero] at hw
    exact (χ.1 d).ne_zero hw
  refine ⟨⟨Submodule.Quotient.mk 1, 0, fun h => hr ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at h
  have h1 := hspan h
  rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h1

/-- For `F = ℤ/2` and a `q` with `q(1) = 1/4`, at the diagonal `L = {0, (1, 1)}` a lift `χ` of the
circle's cocycle exists (`χ(1, 1) = i`) and its Schrödinger module is nonzero; the quotient by
`l_a - 1` alone is zero there.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem schrodingerModule_diagonal_exists_nontrivial :
    ∀ q : QuadraticMap ℤ (ZMod 2) (AddCircle (1 : ℝ)), q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) →
      ∃ χ : {χ : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2) → ℂˣ //
        ∀ a b : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
          χ a * χ b = QuantumGerbeTheory.circleCocycle q (Multiplicative.ofAdd (a : ZMod 2 × ZMod 2),
            Multiplicative.ofAdd (b : ZMod 2 × ZMod 2)) * χ (a + b)},
      Nontrivial (QuantumGerbeTheory.schrodingerModule (QuantumGerbeTheory.circleCocycle q)
        (AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2)) χ) := by
  intro q hq
  refine ⟨⟨fun a => if (a : ZMod 2 × ZMod 2) = 0 then 1 else Units.mk0 Complex.I Complex.I_ne_zero,
    ?_⟩, schrodingerModule_diagonal_nontrivial q hq _⟩
  have hb : QuadraticMap.polar q 1 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuadraticMap.polar, zmodTwo_add_self_prep, map_zero, hq, zero_sub,
      ← AddCircle.coe_neg, ← AddCircle.coe_sub]
    exact coe_addCircle_eq_of_sub_prep _ _ (-1) (by norm_num)
  have he : (AddCircle.toCircle (((1 / 2 : ℝ)) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    convert Complex.exp_pi_mul_I using 3
    push_cast
    ring
  have hθ1 : ∀ γ, QuantumGerbeTheory.circleCocycle q (1, γ) = 1 := fun γ => by
    simp [QuantumGerbeTheory.circleCocycle]
  have hθ2 : ∀ γ, QuantumGerbeTheory.circleCocycle q (γ, 1) = 1 := fun γ => by
    simp [QuantumGerbeTheory.circleCocycle]
  have hθd : QuantumGerbeTheory.circleCocycle q (Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2),
      Multiplicative.ofAdd ((1, 1) : ZMod 2 × ZMod 2)) = -1 := by
    apply Units.ext
    simp only [QuantumGerbeTheory.circleCocycle, toAdd_ofAdd, hb, Circle.toUnits_apply,
      Units.val_mk0, he, Units.val_neg, Units.val_one]
  have hv : ∀ x : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
      (x : ZMod 2 × ZMod 2) = 0 ∨ (x : ZMod 2 × ZMod 2) = (1, 1) := by
    intro x
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 x.2
    rcases zmodTwo_eq_zero_or_one_prep (n : ZMod 2) with h | h
    · left
      rw [← hn, Prod.smul_mk, zsmul_eq_mul, mul_one, h]
      rfl
    · right
      rw [← hn, Prod.smul_mk, zsmul_eq_mul, mul_one, h]
  have h11 : ((1, 1) : ZMod 2 × ZMod 2) ≠ 0 := by decide
  have h2 : ((1, 1) + (1, 1) : ZMod 2 × ZMod 2) = 0 := by decide
  intro a b
  rcases hv a with ha | ha <;> rcases hv b with hb' | hb'
  · simp only [AddSubgroup.coe_add, ha, hb', add_zero, ofAdd_zero, hθ1, if_pos, mul_one]
  · simp only [AddSubgroup.coe_add, ha, hb', zero_add, ofAdd_zero, hθ1, if_neg h11,
      ↓reduceIte]
  · simp only [AddSubgroup.coe_add, ha, hb', add_zero, ofAdd_zero, hθ2, if_neg h11,
      ↓reduceIte, one_mul, mul_one]
  · simp only [AddSubgroup.coe_add, ha, hb', h2, hθd, if_neg h11, if_pos, mul_one]
    apply Units.ext
    simp only [Units.val_mul, Units.val_mk0, Units.val_neg, Units.val_one, Complex.I_mul_I]

/-- Degenerate: the constant `χ = 1` (the trivial character) is no lift of the circle's cocycle
at the diagonal when `q(1) = 1/4`: `θ((1, 1), (1, 1)) = -1`.
Catalogue: qt-con-a-f-on-a-3-manifold-with-boundary-via-the-schr-dinger-repres. -/
theorem schrodingerModule_diagonal_one_not_lift :
    ∀ q : QuadraticMap ℤ (ZMod 2) (AddCircle (1 : ℝ)), q 1 = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) →
      ¬ ∀ a b : AddSubgroup.zmultiples ((1, 1) : ZMod 2 × ZMod 2),
        (1 : ℂˣ) * 1 = QuantumGerbeTheory.circleCocycle q (Multiplicative.ofAdd (a : ZMod 2 × ZMod 2),
          Multiplicative.ofAdd (b : ZMod 2 × ZMod 2)) * 1 := by
  intro q hq h
  have hb : QuadraticMap.polar q 1 1 = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuadraticMap.polar, zmodTwo_add_self_prep, map_zero, hq, zero_sub,
      ← AddCircle.coe_neg, ← AddCircle.coe_sub]
    exact coe_addCircle_eq_of_sub_prep _ _ (-1) (by norm_num)
  have he : (AddCircle.toCircle (((1 / 2 : ℝ)) : AddCircle (1 : ℝ)) : ℂ) = -1 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
    convert Complex.exp_pi_mul_I using 3
    push_cast
    ring
  have h1 := congrArg (fun u : ℂˣ => (u : ℂ))
    (h ⟨(1, 1), AddSubgroup.mem_zmultiples _⟩ ⟨(1, 1), AddSubgroup.mem_zmultiples _⟩)
  simp only [mul_one, Units.val_one, QuantumGerbeTheory.circleCocycle, toAdd_ofAdd, hb,
    Circle.toUnits_apply, Units.val_mk0, he] at h1
  norm_num at h1

end GerbeSanity
