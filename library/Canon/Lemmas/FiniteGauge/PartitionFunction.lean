import Canon.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.Classification
import Canon.Lemmas.Covering.OrbitCount

/-!
# The partition function of untwisted finite gauge theory as a count of homomorphisms

Over a path-connected, locally path-connected, semilocally simply connected space `X` with base
point `x`, summing the masses `1 / #Aut P` over the isomorphism classes of principal
`Γ`-bundles gives the sum of `1 / #centralizer (range β)` over the conjugacy classes of
homomorphisms `β : π₁(X, x) →* Γ`, which for a finite group `Γ` is `#Hom(π₁(X, x), Γ) / #Γ`.
-/

universe u v

namespace FiniteGauge

open CategoryTheory

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X]

section Count

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Mass formula.** Over a path-connected, locally path-connected, semilocally simply
connected space `X` with base point `x`, and for any group `Γ`: if `s` is a set of
homomorphisms `π₁(X, x) →* Γ` containing exactly one representative of every conjugacy class,
then the partition function of `X` is the sum over `β ∈ s` of `1 / #centralizer (range β)`. -/
theorem partitionFunction_eq_finsum_mem (hX : SemilocallySimplyConnected X) (x : X)
    (s : Set (FundamentalGroup X x →* Γ))
    (hs : ∀ β : FundamentalGroup X x →* Γ, ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹) :
    partitionFunction Γ X =
      ∑ᶠ β ∈ s, (1 : ℚ) / (Nat.card (Subgroup.centralizer (Set.range β)) : ℚ) := by
  refine PrincipalBundleB.finsum_isoClass_eq_finsum_mem hX x s hs _
    (fun β => (1 : ℚ) / (Nat.card (Subgroup.centralizer (Set.range β)) : ℚ)) fun P e => ?_
  change P.mass = _
  rw [PrincipalBundleB.mass, P.card_aut e]

/-- **Counting formula.** Over a path-connected, locally path-connected, semilocally simply
connected space `X` with base point `x`, and for a finite group `Γ`, the partition function is
`#Hom(π₁(X, x), Γ) / #Γ`. -/
theorem partitionFunction_eq_card_div_card [Finite Γ] (hX : SemilocallySimplyConnected X)
    (x : X) :
    partitionFunction Γ X =
      (Nat.card (FundamentalGroup X x →* Γ) : ℚ) / (Nat.card Γ : ℚ) := by
  classical
  let _ := MonoidHom.conjMulAction (FundamentalGroup X x) Γ
  -- any set of representatives will do
  let s : Set (FundamentalGroup X x →* Γ) :=
    Set.range (Quotient.out : MulAction.orbitRel.Quotient Γ (FundamentalGroup X x →* Γ) → _)
  have hs : ∀ β : FundamentalGroup X x →* Γ,
      ∃! r, r ∈ s ∧ ∃ g : Γ, ∀ γ, r γ = g * β γ * g⁻¹ := by
    intro β
    have hout : ∀ β' : FundamentalGroup X x →* Γ,
        (Quotient.mk (MulAction.orbitRel Γ _) β').out ∈ MulAction.orbit Γ β' := fun β' =>
      MulAction.orbitRel_apply.mp (Quotient.mk_out (s := MulAction.orbitRel Γ _) β')
    refine ⟨(Quotient.mk (MulAction.orbitRel Γ _) β).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · exact (MonoidHom.mem_orbit_conjMulAction_iff β _).mp (hout β)
    · rintro _ ⟨⟨ω, rfl⟩, hr⟩
      have : Quotient.mk (MulAction.orbitRel Γ _) ω.out = Quotient.mk (MulAction.orbitRel Γ _) β :=
        Quotient.sound (MulAction.orbitRel_apply.mpr
          ((MonoidHom.mem_orbit_conjMulAction_iff β _).mpr hr))
      rw [Quotient.out_eq] at this
      rw [this]
  rw [partitionFunction_eq_finsum_mem hX x s hs]
  exact MonoidHom.finsum_mem_inv_card_centralizer ℚ s hs

end Count

end FiniteGauge
