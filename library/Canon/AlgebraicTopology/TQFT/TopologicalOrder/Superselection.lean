import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Superselection sectors of a many-body system

A many-body system has sites at a distance from one another, a Hilbert space on which each region
of sites has its algebra of operators, a local Hamiltonian, a ground state of it as the vacuum,
and a set of states. Relative to the scale `ℓ` of the system, which is larger than the
correlation length, a state carries excitations in given regions when it looks like the vacuum to
every operator on an `ℓ`-ball clear of them. The superselection sectors are the classes of
localized excitations under local operations near them.

A ball of radius `ℓ` that meets a region may see its excitation, so a region reaches as far as its
halo, the sites within `ℓ` of it. Regions are kept apart from one another, and operations from
regions, by the distances of the halos. Were it enough that the regions themselves are disjoint,
then an operation beside a region could carry its charge away, and on a lattice whose sites have
neighbours within `ℓ` all excitations would be of one type.

## Main definitions

* `Superselection.LocalityData`: operators of regions, locality scale, Hamiltonian,
  vacuum and states.
* `Superselection.LocalityData.halo`: the sites within `ℓ` of a region.
* `Superselection.LocalityData.CarriesExcitations`: a state carries excitations in regions.
* `Superselection.Excitation`: a state with one of the regions of its excitations.
* `Superselection.sectorOf`: the superselection sector of an excitation.
* `Superselection.trivialSector`: the sector of the vacuum.
-/

noncomputable section

open InnerProductSpace Metric

namespace Superselection

universe u v

variable {Λ : Type u} [PseudoMetricSpace Λ]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (Λ H) in
/-- The standing setting in which superselection sectors are defined: a quantum many-body system
with a distance between its sites and locality at a fixed scale `ℓ`. It gives to each region the
algebra of operators supported there, growing with the region and commuting for disjoint regions,
a Hamiltonian that is a sum of operators on `ℓ`-balls, a ground state of it as the vacuum, and
the states of the system, which are unit vectors and include the vacuum. The correlation length
of the vacuum is smaller than `ℓ`, and some two sites lie more than `2ℓ` apart.

See more: kitaev-anyons p.19
See more: standard textbooks
Convention: setting of p.11862 alone, sectors being `Superselection.sectorOf`; states are given, the vacuum among them, perhaps not the only ground state; on `ℓ`-balls `d` apart correlations are at most `exp (1 - d / ξ)` times the norms; scales: `ξ < ℓ`, two sites over `2ℓ` apart; bounded Hamiltonian. -/
structure LocalityData where
  /-- The operators supported in a region. -/
  regionOperators : Set Λ → StarSubalgebra ℂ (H →L[ℂ] H)
  regionOperators_mono : Monotone regionOperators
  commute_of_disjoint {A B : Set Λ} : Disjoint A B →
    ∀ a ∈ regionOperators A, ∀ b ∈ regionOperators B, Commute a b
  /-- The fixed scale of locality. -/
  scale : ℝ
  /-- The ground state. -/
  vacuum : H
  /-- The states of the system. -/
  states : Set H
  vacuum_mem : vacuum ∈ states
  norm_eq_one {ψ : H} : ψ ∈ states → ‖ψ‖ = 1
  /-- The Hamiltonian. -/
  hamiltonian : H →L[ℂ] H
  isSelfAdjoint_hamiltonian : IsSelfAdjoint hamiltonian
  /-- The Hamiltonian is a sum of local operators. -/
  hamiltonian_mem_span : hamiltonian ∈ Submodule.span ℂ
    (⋃ x, (regionOperators (closedBall x scale) : Set (H →L[ℂ] H)))
  /-- The vacuum is a ground state: no vector has a lower energy. -/
  energy_vacuum_le {ψ : H} : ‖ψ‖ = 1 →
    (⟪vacuum, hamiltonian vacuum⟫_ℂ).re ≤ (⟪ψ, hamiltonian ψ⟫_ℂ).re
  /-- The correlation length `ξ` of the vacuum is smaller than `ℓ`: the correlations of operators
  on two `ℓ`-balls fall off as `exp (1 - d / ξ)` in the distance `d` of the balls. -/
  exists_correlationLength : ∃ ξ : ℝ, 0 < ξ ∧ ξ < scale ∧ ∀ x y : Λ,
    ∀ a ∈ regionOperators (closedBall x scale), ∀ b ∈ regionOperators (closedBall y scale),
      ‖⟪vacuum, a (b vacuum)⟫_ℂ - ⟪vacuum, a vacuum⟫_ℂ * ⟪vacuum, b vacuum⟫_ℂ‖ ≤
        ‖a‖ * ‖b‖ * Real.exp (1 - (dist x y - 2 * scale) / ξ)
  /-- The system is large compared with `ℓ`: some two sites lie more than `2ℓ` apart. -/
  exists_far_sites : ∃ x y : Λ, 2 * scale < dist x y

namespace LocalityData

theorem scale_pos (S : LocalityData Λ H) : 0 < S.scale :=
  let ⟨_, hξ, h, _⟩ := S.exists_correlationLength
  hξ.trans h

variable (S : LocalityData Λ H)

/-- An operator is local when it is supported in some ball of radius `ℓ`. -/
def IsLocalOperator (O : H →L[ℂ] H) : Prop :=
  ∃ x : Λ, O ∈ S.regionOperators (closedBall x S.scale)

/-- The halo of a region: the sites at a distance at most `ℓ` from some site of the region, that
is, the centres of the balls of radius `ℓ` that meet it. -/
def halo (D : Set Λ) : Set Λ :=
  {x | ∃ y ∈ D, dist x y ≤ S.scale}

/-- Two regions are far apart when every site of the halo of one is at a distance greater than
`2ℓ` from every site of the halo of the other. -/
def FarApart (D E : Set Λ) : Prop :=
  ∀ x ∈ S.halo D, ∀ y ∈ S.halo E, 2 * S.scale < dist x y

/-- The state `ψ` carries excitations in the regions of the family `𝒟`: these are pairwise far
apart, and on every ball of radius `ℓ` that meets none of them the local operators have in `ψ`
the expectation values that they have in the vacuum. Pairwise far apart regions are disjoint. -/
def CarriesExcitations (ψ : H) (𝒟 : Finset (Set Λ)) : Prop :=
  ψ ∈ S.states ∧ (𝒟 : Set (Set Λ)).Pairwise S.FarApart ∧
    ∀ x : Λ, (∀ D ∈ 𝒟, Disjoint (closedBall x S.scale) D) →
      ∀ O ∈ S.regionOperators (closedBall x S.scale), ⟪ψ, O ψ⟫_ℂ = ⟪S.vacuum, O S.vacuum⟫_ℂ

/-- The region `D` is localized among the regions `𝒟`: some ball contains it and is far apart from
each of the others. -/
def IsLocalized (𝒟 : Finset (Set Λ)) (D : Set Λ) : Prop :=
  ∃ (x : Λ) (r : ℝ), D ⊆ closedBall x r ∧ ∀ E ∈ 𝒟, E ≠ D → S.FarApart (closedBall x r) E

/-- `N` is a neighbourhood of the region `D` among the regions `𝒟`: it contains the halo of `D` and
does not meet the halo of any other region of the family. -/
def IsNeighbourhood (𝒟 : Finset (Set Λ)) (D N : Set Λ) : Prop :=
  S.halo D ⊆ N ∧ ∀ E ∈ 𝒟, E ≠ D → Disjoint (S.halo E) N

end LocalityData

variable (S : LocalityData Λ H)

/-- An excitation localized in a region: a state and a region, the state carrying excitations in
some regions of which this is one, localized among them. -/
abbrev Excitation : Type (max u v) :=
  { p : H × Set Λ // ∃ 𝒟, p.2 ∈ 𝒟 ∧ S.CarriesExcitations p.1 𝒟 ∧ S.IsLocalized 𝒟 p.2 }

/-- The state of an excitation. -/
abbrev Excitation.state {S : LocalityData Λ H} (e : Excitation S) : H :=
  e.1.1

/-- The region in which an excitation is localized. -/
abbrev Excitation.region {S : LocalityData Λ H} (e : Excitation S) : Set Λ :=
  e.1.2

theorem Excitation.carries {S : LocalityData Λ H} (e : Excitation S) :
    ∃ 𝒟, e.region ∈ 𝒟 ∧ S.CarriesExcitations e.state 𝒟 ∧ S.IsLocalized 𝒟 e.region :=
  e.2

@[simp]
theorem Excitation.state_mk {S : LocalityData Λ H} {p : H × Set Λ}
    (h : ∃ 𝒟, p.2 ∈ 𝒟 ∧ S.CarriesExcitations p.1 𝒟 ∧ S.IsLocalized 𝒟 p.2) :
    Excitation.state (S := S) ⟨p, h⟩ = p.1 :=
  rfl

@[simp]
theorem Excitation.region_mk {S : LocalityData Λ H} {p : H × Set Λ}
    (h : ∃ 𝒟, p.2 ∈ 𝒟 ∧ S.CarriesExcitations p.1 𝒟 ∧ S.IsLocalized 𝒟 p.2) :
    Excitation.region (S := S) ⟨p, h⟩ = p.2 :=
  rfl

variable {S}

namespace Excitation

/-- One local operation: a local operator `O` takes the state of `e` to that of `e'`, and either
`O` acts in a neighbourhood `N` of the region of `e` that is also one of the region of `e'` among
the regions of the new state, or `O` acts away from some neighbourhood of the region of `e`, which
stays the region of `e'`. -/
def Step (e e' : Excitation S) : Prop :=
  ∃ (𝒟 𝒟' : Finset (Set Λ)) (O : H →L[ℂ] H) (N : Set Λ),
    (e.region ∈ 𝒟 ∧ S.CarriesExcitations e.state 𝒟) ∧
    (e'.region ∈ 𝒟' ∧ S.CarriesExcitations e'.state 𝒟') ∧
    S.IsLocalOperator O ∧ O e.state = e'.state ∧ S.IsNeighbourhood 𝒟 e.region N ∧
    ((O ∈ S.regionOperators N ∧ S.IsNeighbourhood 𝒟' e'.region N) ∨
      (O ∈ S.regionOperators Nᶜ ∧ e'.region = e.region))

/-- The state of `e` looks like the vacuum near the region of `e` as well: it carries excitations
in regions far from that one alone. -/
def IsVacuumLike (e : Excitation S) : Prop :=
  ∃ 𝒟, S.CarriesExcitations e.state 𝒟 ∧ ∀ E ∈ 𝒟, S.FarApart e.region E

end Excitation

variable (S) in
/-- Two excitations are equivalent when a chain joins them in which consecutive members differ
by a local operation, in either direction, or both look like the vacuum near their regions. -/
def sectorSetoid : Setoid (Excitation S) :=
  Relation.EqvGen.setoid fun e e' => e.Step e' ∨ e.IsVacuumLike ∧ e'.IsVacuumLike

variable (S) in
/-- The superselection sectors of the system. -/
def SuperselectionSector : Type (max u v) :=
  Quotient (sectorSetoid S)

/-- The **superselection sector** of an excitation: its class up to local operations near it,
that is, the type of the localized excitation. The excitations that look like the vacuum near
their regions form, with all those joined to them by such operations, one sector, the trivial
one, which is the sector of the vacuum.

This departs from the page in two ways. The page wants distances over `2ℓ` between the regions
themselves, and neighbourhoods that miss the other regions themselves; here every region counts
with a margin, its halo. Without margins an operation beside a region could take its charge over
into another region, and on a lattice whose sites have neighbours within `ℓ`, such as that of the
toric code, there would be one sector only. The page also lets the region of an excitation be
scattered between the other regions; here it lies in a ball far apart from them, because an
excitation is localized and the charges of a scattered region make up no particle type.

See more: standard textbooks
See more: kitaev-anyons p.19
Convention: a second generator puts all excitations vacuum-like near their regions in one sector, the trivial one, as the page says it contains them; local steps alone do not give this. One scale `ℓ`: operators on closed `ℓ`-balls, regions with margins `ℓ` over `2ℓ` apart, excitations in balls clear of others. -/
def sectorOf (e : Excitation S) : SuperselectionSector S :=
  Quotient.mk (sectorSetoid S) e

theorem sectorOf_eq_of_step {e e' : Excitation S} (h : e.Step e') : sectorOf e = sectorOf e' :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inl h))

variable (S) in
/-- The vacuum as an excitation localized in the empty region. -/
def vacuumExcitation : Excitation S :=
  ⟨(S.vacuum, ∅), {∅}, Finset.mem_singleton_self _, ⟨S.vacuum_mem, by simp, fun _ _ _ _ => rfl⟩,
    S.exists_far_sites.elim fun x _ => ⟨x, 0, Set.empty_subset _, by simp⟩⟩

theorem isVacuumLike_vacuumExcitation : (vacuumExcitation S).IsVacuumLike :=
  ⟨∅, ⟨S.vacuum_mem, by simp, fun _ _ _ _ => rfl⟩, by simp⟩

variable (S) in
/-- The trivial superselection sector: that of the vacuum. -/
def trivialSector : SuperselectionSector S :=
  sectorOf (vacuumExcitation S)

theorem sectorOf_eq_trivialSector {e : Excitation S} (h : e.IsVacuumLike) :
    sectorOf e = trivialSector S :=
  Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr ⟨h, isVacuumLike_vacuumExcitation⟩))

/-- To tell sectors apart it is enough to give a quantity that local operations do not change
and that has one value on all excitations that look like the vacuum. -/
theorem invariant_eq_of_sectorOf_eq {α : Type*} (q : Excitation S → α) (a : α)
    (hstep : ∀ {e e'}, Excitation.Step e e' → q e = q e')
    (hvac : ∀ {e}, Excitation.IsVacuumLike e → q e = a)
    {e e' : Excitation S} (h : sectorOf e = sectorOf e') : q e = q e' := by
  have key : ∀ x y, Relation.EqvGen
      (fun x y : Excitation S => x.Step y ∨ x.IsVacuumLike ∧ y.IsVacuumLike) x y → q x = q y := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with hs | ⟨hx, hy⟩
      · exact hstep hs
      · rw [hvac hx, hvac hy]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key e e' (Quotient.exact h)

end Superselection

end
