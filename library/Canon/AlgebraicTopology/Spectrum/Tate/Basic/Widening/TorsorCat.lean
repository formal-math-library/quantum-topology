import Canon.AlgebraicTopology.Spectrum.Tate.Basic
import Mathlib.Data.Finite.Perm
import Mathlib.SetTheory.Cardinal.Finite

namespace TorsorCatWidening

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

/-- Left translation of a finite group `G` on itself is a `G`-torsor: nonempty, one orbit. -/
theorem isTorsor_regular (G : Type) [Group G] [Fintype G] :
    FiniteFreeGSet.IsTorsor (⟨regular G, isFree_regular G⟩ : FiniteFreeGSet G) :=
  ⟨⟨(1 : G)⟩, ⟨fun x y => by
    let a : G := x
    let b : G := y
    exact ⟨b * a⁻¹, by change b * a⁻¹ * a = b; simp⟩⟩⟩

/-- The declaration `FiniteFreeGSet.IsTorsor` holds of the regular `S₃`-set. -/
theorem isTorsor_regularS₃ :
    FiniteFreeGSet.IsTorsor (⟨regular S₃, isFree_regular S₃⟩ : FiniteFreeGSet S₃) :=
  isTorsor_regular S₃

/-- The instance: the regular `S₃`-set, an object of the category `Tor_{S₃}` of `S₃`-torsors. -/
noncomputable def regularTorsorS₃ : TorsorCat S₃ :=
  ⟨⟨regular S₃, isFree_regular S₃⟩, isTorsor_regularS₃⟩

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

/-- The printed case: for a prime `p`, the regular `C_p`-set is a `C_p`-torsor. -/
theorem isTorsor_regular_cyclic_prime (p : ℕ) [Fact p.Prime] :
    FiniteFreeGSet.IsTorsor
      (⟨regular (Multiplicative (ZMod p)), isFree_regular _⟩ :
        FiniteFreeGSet (Multiplicative (ZMod p))) :=
  isTorsor_regular _

end TorsorCatWidening
