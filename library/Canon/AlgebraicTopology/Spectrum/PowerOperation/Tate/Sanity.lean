import Canon.AlgebraicTopology.Spectrum.PowerOperation.Tate
import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Canon.Lemmas.ComplementaryLemmas.TreePair
import Mathlib.RingTheory.WittVector.Complete

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  OnePoint

namespace PowerOperationTate.Sanity

section PowerOperation

variable {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)

/-- Degenerate: `P₀` sends every class to the class of the constant map at `1` (the empty product
of the multiplicative structure, not `0`). -/
theorem powerOperation_zero (Y : Type u) [TopologicalSpace Y] (f : C(Y, A.carrier)) :
    A.powerOperation 0 Y (Quotient.mk _ f) = Quotient.mk _ (ContinuousMap.const _ A.one) := by
  refine congrArg (Quotient.mk _) (ContinuousMap.ext (Quot.ind fun a => ?_))
  show A.mulAct.act a.1 _ = A.mulAct.act _ _
  congr 1
  · exact Subsingleton.elim _ _
  · exact funext fun i => i.elim0

/-- Characterisation: `P_p` sends the class of `f` to that of `[c, y] ↦ ξ(c; f y, …, f y)`. -/
theorem powerOperation_mk (p : ℕ) (Y : Type u) [TopologicalSpace Y] (f : C(Y, A.carrier)) :
    A.powerOperation p Y (Quotient.mk _ f) = Quotient.mk _ (A.powerMap p f) :=
  rfl

/-- Agreement: at a point, `P₂(x)` at the basepoint `c` of `BΣ₂` is Lurie's `x₂ = θ(c; x, x)` for
the multiplicative `E∞` structure. -/
theorem powerMap_two_eq_square (x : A.carrier) :
    A.powerMap 2 (ContinuousMap.const PUnit.{u + 1} x)
      (Quot.mk _ (A.mulEInfinitySpace.binaryOp, PUnit.unit)) = A.mulEInfinitySpace.square x := by
  show A.mulAct.act _ _ = A.mulAct.act _ _
  congr 1
  funext i
  fin_cases i <;> rfl

end PowerOperation

/-- The transfer of the identity cover (`p = 1`): restriction and transfer the identity. -/
def idTransfer (T : Type) [CommRing T] : TransferData T T :=
  ⟨RingHom.id T, AddMonoidHom.id T, fun _ _ => rfl⟩

/-- The transfer `a ↦ p a` of the trivial `p`-sheeted cover, on `ℤ`. -/
def mulTransfer (p : ℤ) : TransferData ℤ ℤ :=
  ⟨RingHom.id ℤ, AddMonoidHom.mulLeft p, fun a b => (mul_assoc p a b).symm⟩

/-- Degenerate: for the identity cover the transfer ideal is everything. -/
theorem transferIdeal_id (T : Type) [CommRing T] : (idTransfer T).transferIdeal = ⊤ :=
  (Ideal.eq_top_iff_one _).2 ⟨1, rfl⟩

/-- For the trivial `p`-sheeted cover the transfer ideal is `(p)`. -/
theorem transferIdeal_mul (p : ℤ) : (mulTransfer p).transferIdeal = Ideal.span {p} := by
  ext x
  rw [Ideal.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

section Witt

variable (p : ℕ) [Fact p.Prime]

/-- Test (`n = 1`): `ℤ_p → W(F_p)` is an isomorphism, so `S_{W(F_p)} = S_p^∧` on `π₀`. -/
theorem padicToWitt_one_bijective : Function.Bijective (EInfinityRingSpace.padicToWitt p 1) := by
  have hs : Function.Surjective (algebraMap (ZMod p) (GaloisField p 1)) := fun y =>
    ⟨GaloisField.equivZmodP p y, by
      rw [← (GaloisField.equivZmodP p).symm.commutes]; simp⟩
  show Function.Bijective (⇑(WittVector.map (algebraMap (ZMod p) (GaloisField p 1))) ∘
    ⇑(WittVector.equiv p).symm)
  exact Function.Bijective.comp
    ⟨WittVector.map_injective _ (algebraMap (ZMod p) (GaloisField p 1)).injective,
      WittVector.map_surjective _ hs⟩ (WittVector.equiv p).symm.bijective

/-- Non-instance: for `n = 2` the `π₀` map `ℤ_p → W(F_{p²})` is not surjective. -/
theorem padicToWitt_two_not_surjective :
    ¬ Function.Surjective (EInfinityRingSpace.padicToWitt p 2) := by
  intro h
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hs : Function.Surjective (algebraMap (ZMod p) (GaloisField p 2)) := fun y => by
    obtain ⟨a, ha⟩ := h (WittVector.mk p fun _ => y)
    refine ⟨((WittVector.equiv p).symm a).coeff 0, ?_⟩
    have := congrArg (fun v => WittVector.coeff v 0) ha
    simpa [EInfinityRingSpace.padicToWitt, WittVector.map_coeff] using this
  have hc := Nat.card_le_card_of_surjective _ hs
  rw [GaloisField.card p 2 two_ne_zero, Nat.card_zmod] at hc
  have := (Fact.out : p.Prime).two_le
  nlinarith

end Witt

section WittDegenerate

open scoped BigOperators Topology Topology.Homotopy
open unitInterval EInfinityRingSpace ComplementaryLemmas

/-- In a discrete space, joined points are equal. -/
theorem eq_of_joined_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- A discrete `E∞` ring space `R` has `π₀ = R` as a ring. -/
noncomputable def discretePi0Ring (R : Type) [CommRing R] : (ofCommRing treePair R).Pi0Ring where
  ring := CommRingCat.of R
  equiv :=
    { toFun := fun x => ZerothHomotopy.mk (show (ofCommRing treePair R).carrier from x)
      invFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h => by
        have : DiscreteTopology (ofCommRing treePair R).carrier := ⟨rfl⟩
        exact eq_of_joined_discrete (X := (ofCommRing treePair R).carrier) ⟨h⟩
      left_inv := fun _ => rfl
      right_inv := fun x => by induction x; rfl }
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing treePair R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing treePair R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

/-- The higher homotopy groups of a discrete space are trivial. -/
theorem subsingleton_homotopyGroup_discrete {X : Type} [TopologicalSpace X] [DiscreteTopology X]
    (n : ℕ) (x : X) : Subsingleton (π_ (n + 1) X x) := by
  have key : ∀ γ : GenLoop (Fin (n + 1)) X x, γ = GenLoop.const := fun γ =>
    GenLoop.ext _ _ fun y => by
      rw [GenLoop.const_apply]
      refine (PreconnectedSpace.constant inferInstance (γ : C(I^(Fin (n + 1)), X)).continuous
        (x := y) (y := fun _ => 0)).trans ?_
      exact GenLoop.boundary _ _ ⟨0, Or.inl rfl⟩
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i a b
  rw [key a, key b]

/-- The zero `R`-module as the (trivial) `πₙ₊₁` of a discrete `E∞` ring space. -/
noncomputable def discreteHomotopyModule (R : Type) [CommRing R] (n : ℕ) :
    (ofCommRing treePair R).HomotopyModule (discretePi0Ring R) n :=
  letI : DiscreteTopology (ofCommRing treePair R).carrier := ⟨rfl⟩
  letI := subsingleton_homotopyGroup_discrete (X := (ofCommRing treePair R).carrier) n
    (ofCommRing treePair R).zero
  letI : Unique (π_ (n + 1) (ofCommRing treePair R).carrier (ofCommRing treePair R).zero) :=
    uniqueOfSubsingleton default
  { mod := ModuleCat.of R PUnit
    equiv := Equiv.ofUnique _ _
    map_add := fun _ _ => Subsingleton.elim _ _
    map_smul := fun _ _ _ _ _ => Subsingleton.elim _ _ }

instance (R : Type) [CommRing R] (n : ℕ) : Subsingleton (discreteHomotopyModule R n).mod :=
  inferInstanceAs (Subsingleton PUnit)

/-- The `E∞` map of discrete rings induced by a ring map. -/
noncomputable def ringHomHom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Hom (ofCommRing treePair R) (ofCommRing treePair S) where
  toContinuousMap :=
    ⟨fun p => (f (show R from p) : S), by
      have : DiscreteTopology (ofCommRing treePair R).carrier := ⟨rfl⟩
      exact continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y
    change f (∑ i, (y i : R)) = ∑ i, f (y i)
    exact map_sum _ _ _
  isHom_mul := by
    intro _ _ y
    change f (∏ i, (y i : R)) = ∏ i, f (y i)
    exact map_prod _ _ _

end WittDegenerate

end PowerOperationTate.Sanity

