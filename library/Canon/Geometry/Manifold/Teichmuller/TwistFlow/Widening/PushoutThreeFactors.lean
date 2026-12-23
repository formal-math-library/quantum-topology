import Canon.Geometry.Manifold.Teichmuller.TwistFlow

namespace TwistFlowWidening.PushoutThreeFactors

open Monoid.PushoutI

/-- The symmetric group `S₃`. -/
abbrev P3 : Type := Equiv.Perm (Fin 3)

/-- The 3-cycle `0 ↦ 1 ↦ 2 ↦ 0`. -/
def c3 : P3 := Equiv.swap 0 1 * Equiv.swap 1 2

/-- The trivial maps `1 → S₃`, three of them. -/
abbrev ψ3 : ∀ _ : Fin 3, Unit →* P3 := fun _ => 1

/-- The folding map `S₃ * S₃ * S₃ → S₃`, the identity on each factor. -/
def fold3 : Monoid.PushoutI ψ3 →* P3 :=
  lift (fun _ => MonoidHom.id P3) 1 fun _ => by ext; simp

/-- Every element centralizes the image `φ(H) = 1` of the trivial amalgamated group. -/
theorem mem_centralizer_fold3 (g : P3) :
    g ∈ Subgroup.centralizer ((fold3.comp (base ψ3)).range : Set P3) := by
  refine Subgroup.mem_centralizer_iff.2 fun h hh => ?_
  obtain ⟨u, rfl⟩ := MonoidHom.mem_range.1 hh
  simp [fold3]

/-- The conjugating elements `ζ = ![c3, 1, c3⁻¹]`, one for each of the three factors. -/
def ζ3 (i : Fin 3) : Subgroup.centralizer ((fold3.comp (base ψ3)).range : Set P3) :=
  ⟨![c3, 1, c3⁻¹] i, mem_centralizer_fold3 _⟩

/-- The definition at the instance: the transposition `(0 1)` is sent to `c3 (0 1) c3⁻¹ = (1 2)`
in the first factor, kept in the second, and sent to `c3⁻¹ (0 1) c3 = (0 2)` in the third. -/
theorem twistHom_fold3_swap :
    twistHom fold3 ζ3 (of 0 (Equiv.swap 0 1)) = Equiv.swap 1 2 ∧
      twistHom fold3 ζ3 (of 1 (Equiv.swap 0 1)) = Equiv.swap 0 1 ∧
      twistHom fold3 ζ3 (of 2 (Equiv.swap 0 1)) = Equiv.swap 0 2 := by
  simp only [twistHom, lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, fold3, MonoidHom.id_apply, ζ3]
  decide

/-- The assumption that the source makes and the definition drops, negated at the instance: the
family of factors is not indexed by a two-element set, and the first factor's conjugating element
is not `1` (the source's `ζ = ![1, ζ]`). -/
theorem isEmpty_equiv_fin_two_and_ζ3_zero_ne_one :
    IsEmpty (Fin 3 ≃ Fin 2) ∧ ζ3 0 ≠ 1 := by
  refine ⟨⟨fun e => by simpa using Fintype.card_congr e⟩, fun h => ?_⟩
  have h' := congrArg Subtype.val h
  simp only [ζ3, OneMemClass.coe_one] at h'
  revert h'
  decide

/-- The printed case back, for every two-factor amalgam: for `ζ = ![1, z]` the twist is `φ` on
the first factor and `φ` twisted by `z` on the second, as in formula (4.4). -/
theorem twistHom_two_factor {K : Fin 2 → Type*} [∀ i, Group (K i)] {H : Type*} [Group H]
    {ψ : ∀ i, H →* K i} {G : Type*} [Group G] (φ : Monoid.PushoutI ψ →* G)
    (z : Subgroup.centralizer ((φ.comp (base ψ)).range : Set G)) (k₀ : K 0) (k₁ : K 1) :
    twistHom φ ![1, z] (of 0 k₀) = φ (of 0 k₀) ∧
      twistHom φ ![1, z] (of 1 k₁) = z * φ (of 1 k₁) * (z : G)⁻¹ := by
  simp [twistHom]

end TwistFlowWidening.PushoutThreeFactors
