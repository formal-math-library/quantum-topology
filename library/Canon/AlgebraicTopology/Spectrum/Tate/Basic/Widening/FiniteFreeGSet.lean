import Canon.AlgebraicTopology.Spectrum.Tate.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Finite

namespace FiniteFreeGSetWidening

/-- The symmetric group `S₃` on three letters, a non-abelian group of order `6`. -/
abbrev S₃ : Type := Equiv.Perm (Fin 3)

/-- The finite `G`-set `G`, acted on by left translation. -/
noncomputable abbrev regular (G : Type) [Group G] [Fintype G] : Action FintypeCat.{0} G :=
  Action.FintypeCat.ofMulAction G (FintypeCat.of G)

/-- Left translation of a finite group `G` on itself is free. -/
theorem isFree_regular (G : Type) [Group G] [Fintype G] : Action.IsFree (regular G) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h => by
    let y : G := x
    change g * y = y at h
    simpa using h

/-- The orbit functor sends the regular `G`-set of a finite group `G` to a point. -/
theorem orbitFunctor_regular (G : Type) [Group G] [Fintype G] :
    Nat.card ((FiniteFreeGSet.orbitFunctor G).obj ⟨regular G, isFree_regular G⟩) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ (1 : G)⟩⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  rename_i x y
  apply Quotient.sound
  let a : G := x
  let b : G := y
  exact ⟨a * b⁻¹, by change a * b⁻¹ * b = a; simp⟩

/-- The instance: the regular `S₃`-set, an object of the category `Free_{S₃}` of finite free
`S₃`-sets. -/
noncomputable def regularS₃ : FiniteFreeGSet S₃ :=
  ⟨regular S₃, isFree_regular S₃⟩

/-- The declaration `Action.IsFree` holds of the regular `S₃`-set. -/
theorem isFree_regularS₃ : Action.IsFree (regular S₃) :=
  isFree_regular S₃

/-- The orbit functor of `Free_{S₃}` sends the regular `S₃`-set to a point. -/
theorem orbitFunctor_regularS₃ :
    Nat.card ((FiniteFreeGSet.orbitFunctor S₃).obj regularS₃) = 1 :=
  orbitFunctor_regular S₃

/-- The group `S₃` has six elements. -/
theorem card_S₃ : Nat.card S₃ = 6 := by
  rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- The source's standing assumption fails at `S₃`: for no prime `p` is `S₃` isomorphic to the
cyclic group `C_p = Multiplicative (ZMod p)`. -/
theorem isEmpty_mulEquiv_cyclic_prime (p : ℕ) (hp : p.Prime) :
    IsEmpty (S₃ ≃* Multiplicative (ZMod p)) := by
  refine ⟨fun e => ?_⟩
  have h := Nat.card_congr e.toEquiv
  have hc : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  rw [card_S₃, hc] at h
  subst h
  exact absurd hp (by decide)

/-- The printed case: for a prime `p`, the regular `C_p`-set is free and has one orbit. -/
theorem regular_cyclic_prime (p : ℕ) [Fact p.Prime] :
    Action.IsFree (regular (Multiplicative (ZMod p))) ∧
      Nat.card ((FiniteFreeGSet.orbitFunctor (Multiplicative (ZMod p))).obj
        ⟨regular _, isFree_regular _⟩) = 1 :=
  ⟨isFree_regular _, orbitFunctor_regular _⟩

end FiniteFreeGSetWidening
