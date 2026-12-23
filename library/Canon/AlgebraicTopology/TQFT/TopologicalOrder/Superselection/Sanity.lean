import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Superselection
import Canon.Lemmas.ComplementaryLemmas.ToricSectors.FourSectors
import Canon.Lemmas.Quantum.SpinPairChain
import Mathlib.Analysis.InnerProductSpace.Rayleigh

/-!
# Tests for superselection sectors

The examples have two spins at each of finitely many sites, and the number of up spins at a site,
modulo two, is a conserved charge. In a chain of three sites with balls of one site, a single charge
is an excitation whose sector is not that of the vacuum; a flip at its site and changes away from
it keep its sector; a pair of up spins at one site, obtained from the vacuum by a flip, and a
region far from all charges both give the trivial sector; one charge of a pair differs in sector
from the pair as a whole. In a chain of eleven sites each ball contains the neighbours of its
centre; there too a charge is not trivial, and two charges with a third one between them are not
one excitation. The vacuum has the lowest energy, other ground states are allowed, and a state
whose ends are correlated is no vacuum. The toric code on a large torus has exactly four sectors.
-/

noncomputable section

open InnerProductSpace Metric

namespace SuperselectionSanity

open Superselection SpinPairChain

section Model

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ] {ℓ : ℝ}

/-- Two spins at each site, with the basis states as states and a given scale. -/
def pairSystem (h0 : 0 < ℓ) (hΛ : ∃ x y : Λ, 2 * ℓ < dist x y) :
    LocalityData Λ (PairHilb Λ) where
  regionOperators A := StarAlgebra.adjoin ℂ (gens A)
  regionOperators_mono _ _ h := gens_mono h
  commute_of_disjoint := fun hAB _ ha _ hb => SpinPairChain.commute_of_disjoint hAB ha hb
  scale := ℓ
  vacuum := ket 0
  states := Set.range ket
  vacuum_mem := ⟨0, rfl⟩
  norm_eq_one := by rintro _ ⟨s, rfl⟩; exact norm_ket s
  hamiltonian := upCount
  isSelfAdjoint_hamiltonian := isSelfAdjoint_upCount
  hamiltonian_mem_span := upCount_mem_span h0.le
  energy_vacuum_le _ := inner_upCount_ket_zero_le _
  exists_correlationLength := exists_correlationLength_ket_zero h0
  exists_far_sites := hΛ

variable {h0 : 0 < ℓ} {hΛ : ∃ x y : Λ, 2 * ℓ < dist x y}

/-- Pairwise far apart regions containing every up spin carry the excitations of the state. -/
theorem carries_of_support {s : PairConf Λ} {𝒟 : Finset (Set Λ)}
    (hfar : (𝒟 : Set (Set Λ)).Pairwise (pairSystem h0 hΛ).FarApart)
    (hs : ∀ p, s p ≠ 0 → ∃ D ∈ 𝒟, p.1 ∈ D) :
    (pairSystem h0 hΛ).CarriesExcitations (ket s) 𝒟 := by
  refine ⟨⟨s, rfl⟩, hfar, fun x hx O hO => inner_eq_of_no_spin (fun y hy b => ?_) hO⟩
  by_contra h
  obtain ⟨D, hD, hyD⟩ := hs _ h
  exact (hx D hD).le_bot ⟨hy, hyD⟩

/-- Every site within the scale of an up spin is in the halo of one of the regions. -/
theorem halo_of_carries {s : PairConf Λ} {𝒟 : Finset (Set Λ)}
    (h : (pairSystem h0 hΛ).CarriesExcitations (ket s) 𝒟) {p : Λ × Bool} (hp : s p ≠ 0) {x : Λ}
    (hx : dist x p.1 ≤ ℓ) : ∃ D ∈ 𝒟, x ∈ (pairSystem h0 hΛ).halo D := by
  by_contra hc
  push Not at hc
  refine inner_zOp_ne hp (h.2.2 x (fun D hD => Set.disjoint_left.mpr fun y hy hyD => ?_) (zOp p)
    (zOp_mem_adjoin (by rw [mem_closedBall, dist_comm]; exact hx)))
  exact hc D hD ⟨y, hyD, by rw [dist_comm]; exact hy⟩

/-- The configuration of the state of an excitation. -/
def conf (e : Excitation (pairSystem h0 hΛ)) : PairConf Λ := e.carries.choose_spec.2.1.1.choose

theorem ket_conf (e : Excitation (pairSystem h0 hΛ)) : ket (conf e) = e.state :=
  e.carries.choose_spec.2.1.1.choose_spec

theorem conf_eq {e : Excitation (pairSystem h0 hΛ)} {s : PairConf Λ} (h : e.state = ket s) :
    conf e = s :=
  ket_injective ((ket_conf e).trans h)

open scoped Classical in
/-- The total charge in a region of the state of an excitation. -/
def chargeIn (e : Excitation (pairSystem h0 hΛ)) (N : Set Λ) : ZMod 2 :=
  ∑ x : Λ, if x ∈ N then charge (conf e) x else 0

/-- The total charge of an excitation. -/
def regionCharge (e : Excitation (pairSystem h0 hΛ)) : ZMod 2 :=
  chargeIn e ((pairSystem h0 hΛ).halo e.region)

/-- A neighbourhood of the region of an excitation has no charge but that of the excitation. -/
theorem chargeIn_neighbourhood {e : Excitation (pairSystem h0 hΛ)} {𝒟 : Finset (Set Λ)}
    (h : (pairSystem h0 hΛ).CarriesExcitations e.state 𝒟) {N : Set Λ}
    (hN : (pairSystem h0 hΛ).IsNeighbourhood 𝒟 e.region N) : chargeIn e N = regionCharge e := by
  classical
  rw [← ket_conf e] at h
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hxD : x ∈ (pairSystem h0 hΛ).halo e.region
  · simp [hxD, hN.1 hxD]
  by_cases hxN : x ∈ N
  · have h0 : ∀ b, conf e (x, b) = 0 := fun b => by
      by_contra hb
      obtain ⟨E, hE, hxE⟩ := halo_of_carries h hb (x := x) (by simpa using h0.le)
      exact (hN.2 E hE fun e => hxD (e ▸ hxE)).le_bot ⟨hxE, hxN⟩
    simp [hxD, hxN, charge, h0]
  · simp [hxD, hxN]

/-- A local operation keeps the charge of the excitation. -/
theorem regionCharge_step {e e' : Excitation (pairSystem h0 hΛ)} (h : e.Step e') :
    regionCharge e = regionCharge e' := by
  obtain ⟨𝒟, 𝒟', O, N, ⟨-, hc⟩, ⟨-, hc'⟩, ⟨c, hO⟩, hv, hN, hcase⟩ := h
  have hq : ∀ M, chargeIn e M = chargeIn e' M := fun M => by
    rw [← ket_conf e, ← ket_conf e'] at hv
    simp only [chargeIn, charge_eq_of_apply hO hv]
  rcases hcase with ⟨-, hN'⟩ | ⟨-, hreg⟩
  · rw [← chargeIn_neighbourhood hc hN, ← chargeIn_neighbourhood hc' hN', hq]
  · rw [regionCharge, regionCharge, hreg, hq]

/-- An excitation that looks like the vacuum near its region has no charge. -/
theorem regionCharge_vacuumLike {e : Excitation (pairSystem h0 hΛ)} (h : e.IsVacuumLike) :
    regionCharge e = 0 := by
  classical
  obtain ⟨𝒟, hc, hfar⟩ := h
  rw [← ket_conf e] at hc
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with hx
  · have h0 : ∀ b, conf e (x, b) = 0 := fun b => by
      by_contra hb
      obtain ⟨E, hE, hxE⟩ := halo_of_carries hc hb (x := x) (by simpa using h0.le)
      have : 2 * ℓ < dist x x := hfar E hE x hx x hxE
      rw [dist_self] at this
      linarith
    simp [charge, h0]
  · rfl

theorem regionCharge_eq_of_sectorOf_eq {e e' : Excitation (pairSystem h0 hΛ)}
    (h : sectorOf e = sectorOf e') : regionCharge e = regionCharge e' :=
  invariant_eq_of_sectorOf_eq regionCharge 0 regionCharge_step regionCharge_vacuumLike h

theorem carries_up {x : Λ} {b : Bool} :
    (pairSystem h0 hΛ).CarriesExcitations (ket (up x b)) {{x}} :=
  carries_of_support (by simp) fun _ hp => ⟨{x}, by simp, up_ne_zero hp⟩

/-- A single region is localized. -/
theorem localized_alone (D : Set Λ) : (pairSystem h0 hΛ).IsLocalized {D} D := by
  obtain ⟨x, -⟩ := hΛ
  obtain ⟨r, hr⟩ := (Set.toFinite D).isBounded.subset_closedBall x
  exact ⟨x, r, hr, by simp⟩

end Model

/-- Whatever the scale, a single charge at a site is an excitation in the region of that site. -/
theorem exists_single {Λ : Type} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ] {ℓ : ℝ}
    (h0 : 0 < ℓ) (hΛ : ∃ x y : Λ, 2 * ℓ < dist x y) (x : Λ) (b : Bool) :
    ∃ e : Excitation (pairSystem h0 hΛ), e.state = ket (up x b) ∧ e.region = {x} :=
  ⟨⟨(ket (up x b), {x}), {{x}}, by simp, carries_up, localized_alone _⟩, rfl, rfl⟩

/-- Whatever the scale, a single charge at a site is not in the trivial sector. -/
theorem sectorOf_charge_ne_trivial {Λ : Type} [Fintype Λ] [DecidableEq Λ] [PseudoMetricSpace Λ]
    {ℓ : ℝ} {h0 : 0 < ℓ} {hΛ : ∃ x y : Λ, 2 * ℓ < dist x y}
    {e : Excitation (pairSystem h0 hΛ)} {x : Λ} {b : Bool} (hs : e.state = ket (up x b))
    (hr : e.region = {x}) : sectorOf e ≠ trivialSector (pairSystem h0 hΛ) := by
  classical
  intro he
  have hq := regionCharge_eq_of_sectorOf_eq he
  have hc : ∀ y, charge (up x b) y = if y = x then 1 else 0 := fun y => by
    cases b <;> by_cases h : y = x <;> simp [charge, up, h]
  rw [regionCharge_vacuumLike isVacuumLike_vacuumExcitation, regionCharge, hr, chargeIn,
    conf_eq hs, Finset.sum_eq_single x (fun y _ hy => by simp [hc, hy]) (by simp), hc, if_pos rfl,
    if_pos ⟨x, rfl, by rw [dist_self]; exact h0.le⟩] at hq
  exact one_ne_zero hq

/-- Eleven sites at unit spacing. -/
abbrev LongSite : Type := ↥(Finset.Icc (0 : ℤ) 10)

/-- The site of a given number. -/
def site (n : ℤ) (h : n ∈ Finset.Icc (0 : ℤ) 10 := by decide) : LongSite := ⟨n, h⟩

/-- Two spins at each of eleven sites, with scale one: a ball contains the neighbours of its
centre. -/
abbrev longChain : LocalityData LongSite (PairHilb LongSite) :=
  pairSystem (ℓ := 1) one_pos
    ⟨site 0, site 10, by rw [Subtype.dist_eq, Int.dist_eq]; norm_num [site]⟩

/-- A charge is not trivial either when balls contain the neighbours of their centres. -/
theorem sectorOf_neighbours_ne_trivial {e : Excitation longChain}
    (hs : e.state = ket (up (site 5) false)) (hr : e.region = {site 5}) :
    sectorOf e ≠ trivialSector longChain :=
  sectorOf_charge_ne_trivial hs hr

/-- The first and the last of three charges in a row are not one excitation: it would not be
localized, as the second charge lies between them. -/
theorem region_ne_scattered {e : Excitation longChain}
    (hs : e.state = ket (up (site 0) false + up (site 5) false + up (site 10) false)) :
    e.region ≠ {site 0, site 10} := by
  intro hr
  obtain ⟨𝒟, hmem, hc, x, r, hsub, hfar⟩ := e.carries
  rw [hs] at hc
  obtain ⟨E, hE, hl⟩ := halo_of_carries hc (p := (site 5, false)) (x := site 5)
    (by simp [up, site]) (by norm_num)
  have h0 : dist (site 0) x ≤ r := hsub (by rw [hr]; exact Or.inl rfl)
  have h10 : dist (site 10) x ≤ r := hsub (by rw [hr]; exact Or.inr rfl)
  rw [Subtype.dist_eq, Int.dist_eq] at h0 h10
  have h5 : dist (site 5) x ≤ r := by
    rw [Subtype.dist_eq, Int.dist_eq]
    simp only [site, Int.cast_zero, Int.cast_ofNat] at h0 h10 ⊢
    rw [abs_le] at h0 h10 ⊢
    constructor <;> linarith
  have hne : E ≠ e.region := by
    rintro rfl
    obtain ⟨y, hy, hd⟩ := hl
    change dist (site 5) y ≤ 1 at hd
    rw [hr] at hy
    rcases hy with rfl | rfl <;> rw [Subtype.dist_eq, Int.dist_eq] at hd <;>
      norm_num [site] at hd
  have h : 2 * (1 : ℝ) < dist (site 5) (site 5) :=
    hfar E hE hne (site 5) ⟨site 5, h5, by rw [dist_self]; exact zero_le_one⟩ (site 5) hl
  rw [dist_self] at h
  norm_num at h


section Chain

/-- Three sites at unit spacing and scale nine tenths: every ball of that radius is one site. -/
abbrev chain : LocalityData Site Hilb :=
  pairSystem (ℓ := 9 / 10) (by norm_num)
    ⟨left, right, by rw [Subtype.dist_eq, Int.dist_eq]; norm_num [left, right]⟩

theorem halo_chain (D : Set Site) : chain.halo D = D := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    have : x ∈ closedBall y (9 / 10 : ℝ) := hxy
    rw [closedBall_nineTenths] at this
    exact (Set.mem_singleton_iff.mp this) ▸ hy
  · exact fun hx => ⟨x, hx, by rw [dist_self]; exact chain.scale_pos.le⟩

theorem farApart_chain {D E : Set Site} :
    chain.FarApart D E ↔ ∀ x ∈ D, ∀ y ∈ E, 2 * (9 / 10 : ℝ) < dist x y := by
  rw [LocalityData.FarApart, halo_chain, halo_chain]
  rfl

theorem far_left_right : chain.FarApart {left} {right} := by
  rw [farApart_chain]
  rintro x rfl y rfl
  rw [Subtype.dist_eq, Int.dist_eq]
  norm_num [left, right]

theorem far_right_left : chain.FarApart {right} {left} := by
  rw [farApart_chain]
  rintro x rfl y rfl
  rw [Subtype.dist_eq, Int.dist_eq]
  norm_num [left, right]

theorem carries_both (x : Site) : chain.CarriesExcitations (ket (both x)) {{x}} :=
  carries_of_support (by simp) fun _ hp => ⟨{x}, by simp, not_not.mp fun h => hp (if_neg h)⟩

open scoped Classical in
theorem regionCharge_eq {e : Excitation chain} {s : Conf} {D : Set Site} (hs : e.state = ket s)
    (hD : e.region = D) : regionCharge e = ∑ x : Site, if x ∈ D then charge s x else 0 := by
  rw [regionCharge, halo_chain, hD, chargeIn, conf_eq hs]

theorem neighbourhood_alone {D N : Set Site} (h : D ⊆ N) : chain.IsNeighbourhood {D} D N :=
  ⟨(halo_chain D).trans_subset h, by simp⟩

end Chain

/-- A charge carries an excitation in its own site. -/
theorem carries_single :
    chain.CarriesExcitations (ket (up left false)) {({left} : Set Site)} :=
  carries_up

/-- A charge at the first site is seen by the local operators away from the last one. -/
theorem not_carries_elsewhere :
    ¬ chain.CarriesExcitations (ket (up left false)) {({right} : Set Site)} := fun h => by
  obtain ⟨D, hD, hl⟩ := halo_of_carries h (p := (left, false)) (x := left) (by simp [up])
    (by norm_num)
  obtain rfl := Finset.mem_singleton.mp hD
  rw [halo_chain] at hl
  simp [left, right] at hl

/-- Two charges, at the first and at the last site, are excitations in these two regions. -/
theorem carries_pair : chain.CarriesExcitations (ket (up left false + up right false))
    {({left} : Set Site), {right}} := by
  refine carries_of_support ?_ fun p hp => ?_
  · intro D hD E hE hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hD hE
    rcases hD with rfl | rfl <;> rcases hE with rfl | rfl
    · exact absurd rfl hne
    · exact far_left_right
    · exact far_right_left
    · exact absurd rfl hne
  · by_cases h : up left false p = 0
    · exact ⟨{right}, by simp, up_ne_zero (b := false) (by simpa [h] using hp)⟩
    · exact ⟨{left}, by simp, up_ne_zero h⟩

/-- Neighbouring sites are not far enough apart to be the regions of two excitations. -/
theorem not_carries_neighbours (ψ : Hilb) :
    ¬ chain.CarriesExcitations ψ {({left} : Set Site), {middle}} := fun h => by
  have hne : ({left} : Set Site) ≠ {middle} := fun e => by
    simpa [left, middle] using Set.singleton_eq_singleton_iff.mp e
  have := farApart_chain.mp (h.2.1 (by simp) (by simp) hne) left rfl middle rfl
  rw [Subtype.dist_eq, Int.dist_eq] at this
  norm_num [left, middle] at this

/-- A single charge is an excitation whose sector is not trivial. -/
theorem sectorOf_single_ne_trivial (b : Bool) {e : Excitation chain}
    (hs : e.state = ket (up left b)) (hr : e.region = {left}) :
    sectorOf e ≠ trivialSector chain :=
  sectorOf_charge_ne_trivial hs hr

/-- A flip at the site carries one spin state of a charge into the other, in the same sector. -/
theorem sectorOf_single_eq {e e' : Excitation chain} (hs : e.state = ket (up left false))
    (hr : e.region = {left}) (hs' : e'.state = ket (up left true)) (hr' : e'.region = {left}) :
    sectorOf e = sectorOf e' := by
  refine sectorOf_eq_of_step ⟨{{left}}, {{left}}, shiftOp (both left), {left},
    ⟨by simp [hr], hs ▸ carries_up⟩, ⟨by simp [hr'], hs' ▸ carries_up⟩,
    ⟨left, flip_mem_adjoin (mem_closedBall_self chain.scale_pos.le)⟩, ?_,
    hr ▸ neighbourhood_alone subset_rfl,
    Or.inl ⟨flip_mem_adjoin rfl, hr' ▸ neighbourhood_alone subset_rfl⟩⟩
  rw [hs, hs', shiftOp_ket]
  refine congrArg ket ?_
  decide +revert

/-- A change at the last site, away from a charge at the first, keeps the sector of the charge. -/
theorem sectorOf_single_eq_of_away {e e' : Excitation chain}
    (hs : e.state = ket (up left false)) (hr : e.region = {left})
    (hs' : e'.state = ket (up left false + both right)) (hr' : e'.region = {left}) :
    sectorOf e = sectorOf e' := by
  obtain ⟨𝒟', hmem, hc, -⟩ := e'.carries
  refine sectorOf_eq_of_step ⟨{{left}}, 𝒟', shiftOp (both right), {left},
    ⟨by simp [hr], hs ▸ carries_up⟩, ⟨hmem, hc⟩,
    ⟨right, flip_mem_adjoin (mem_closedBall_self chain.scale_pos.le)⟩,
    by rw [hs, hs', shiftOp_ket], hr ▸ neighbourhood_alone subset_rfl,
    Or.inr ⟨flip_mem_adjoin ?_, hr'.trans hr.symm⟩⟩
  simp [left, right]

/-- Two up spins at one site come from the vacuum by a flip, so their sector is trivial. -/
theorem sectorOf_both_eq_trivial {e : Excitation chain} (hs : e.state = ket (both left))
    (hr : e.region = {left}) : sectorOf e = trivialSector chain := by
  refine (sectorOf_eq_of_step ?_).symm
  refine ⟨{∅}, {{left}}, shiftOp (both left), {left}, ⟨by simp [vacuumExcitation], ?_⟩,
    ⟨by simp [hr], hs ▸ carries_both left⟩,
    ⟨left, flip_mem_adjoin (mem_closedBall_self chain.scale_pos.le)⟩, ?_,
    neighbourhood_alone (Set.empty_subset _),
    Or.inl ⟨flip_mem_adjoin rfl, hr ▸ neighbourhood_alone subset_rfl⟩⟩
  · exact carries_of_support (s := 0) (by simp) fun p hp => absurd rfl hp
  · rw [show (vacuumExcitation chain).state = ket 0 from rfl, shiftOp_ket, zero_add, hs]

/-- The trivial sector holds the excitations that look like the vacuum near their regions: a
charge at the first site, seen in the region of the last one. -/
theorem sectorOf_far_eq_trivial {e : Excitation chain} (hs : e.state = ket (up left false))
    (hr : e.region = {right}) : sectorOf e = trivialSector chain :=
  sectorOf_eq_trivialSector ⟨{{left}}, hs ▸ carries_up, fun E hE => by
    rw [hr, Finset.mem_singleton.mp hE]
    exact far_right_left⟩

/-- Local operations alone do not join every excitation that looks like the vacuum near its
region to the vacuum: none of them changes the charge at the first site. So a relation generated
by the operations alone would leave such excitations outside the trivial sector. -/
theorem not_eqvGen_step_far_vacuum {e : Excitation chain} (hs : e.state = ket (up left false)) :
    ¬ Relation.EqvGen Excitation.Step e (vacuumExcitation chain) := by
  intro hg
  have key : ∀ x y : Excitation chain, Relation.EqvGen Excitation.Step x y →
      charge (conf x) left = charge (conf y) left := by
    intro x y hxy
    induction hxy with
    | rel x y hs =>
      obtain ⟨𝒟, 𝒟', O, N, -, -, ⟨c, hO⟩, hv, -⟩ := hs
      rw [← ket_conf x, ← ket_conf y] at hv
      exact charge_eq_of_apply hO hv left
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hq := key _ _ hg
  rw [conf_eq hs, conf_eq (s := 0) rfl] at hq
  revert hq
  simp [charge, up, left]

/-- The charge at one end of a pair differs in sector from the pair taken as one excitation. -/
theorem sectorOf_pairLeft_ne_pairBoth {e e' : Excitation chain}
    (hs : e.state = ket (up left false + up right false)) (hr : e.region = {left})
    (hs' : e'.state = ket (up left false + up right false)) (hr' : e'.region = {left, right}) :
    sectorOf e ≠ sectorOf e' := by
  classical
  intro he
  have hq := regionCharge_eq_of_sectorOf_eq he
  rw [regionCharge_eq hs hr, regionCharge_eq hs' hr'] at hq
  revert hq
  simp [charge, up, left, right, Pi.single_apply]
  decide

/-- Two disjoint sites cannot both have every operator of the whole chain: `σ^z` of a spin and
the flip of that spin do not commute. -/
theorem not_all_operators_on_disjoint_sites :
    ¬ ∃ S : LocalityData Site Hilb,
      S.regionOperators {left} = ⊤ ∧ S.regionOperators {right} = ⊤ := by
  rintro ⟨S, hl, hr⟩
  have h := S.commute_of_disjoint
    (Set.disjoint_singleton.mpr (show left ≠ right by decide)) (zOp (left, false))
    (by rw [hl]; trivial) (shiftOp (up left false)) (by rw [hr]; trivial)
  have hv := DFunLike.congr_fun h.eq (ket 0)
  simp only [mul_apply_eq_comp, zOp, diagOp_ket, shiftOp_ket, map_smul, zero_add] at hv
  have := congrArg (fun v : Hilb => v (up left false)) hv
  simp [ket, sign, up] at this
  norm_num at this

/-- The region of an excitation may grow inside a neighbourhood free of other excitations
without changing the sector. -/
theorem sectorOf_enlarged_eq {e e' : Excitation chain} (hs : e.state = ket (up left false))
    (hr : e.region = {left}) (hs' : e'.state = ket (up left false))
    (hr' : e'.region = {left, middle}) : sectorOf e = sectorOf e' := by
  have hc : chain.CarriesExcitations (ket (up left false)) {({left, middle} : Set Site)} :=
    carries_of_support (by simp) fun _ hp =>
      ⟨_, Finset.mem_singleton_self _, Or.inl (up_ne_zero hp)⟩
  exact sectorOf_eq_of_step ⟨{{left}}, {{left, middle}}, 1, {left, middle},
    ⟨by simp [hr], hs ▸ carries_up⟩, ⟨by simp [hr'], hs' ▸ hc⟩, ⟨left, one_mem _⟩,
    hs.trans hs'.symm, by rw [hr]; exact neighbourhood_alone (by simp),
    Or.inl ⟨one_mem _, hr' ▸ neighbourhood_alone subset_rfl⟩⟩

/-- The vacuum of a system is a unit vector, so it is not the zero vector. -/
theorem norm_vacuum (S : LocalityData Site Hilb) : ‖S.vacuum‖ = 1 :=
  S.norm_eq_one S.vacuum_mem

/-- What acts on the first site acts on any set of sites that contains it. -/
theorem regionOperators_left_le (S : LocalityData Site Hilb) :
    S.regionOperators {left} ≤ S.regionOperators Set.univ :=
  S.regionOperators_mono (Set.subset_univ _)

/-- An excitation takes its region from the regions of the excitations of its state: a state
with a charge at the first site alone has no excitation localized at the neighbouring site. -/
theorem region_ne_middle (e : Excitation chain) (he : e.state = ket (up left false)) :
    e.region ≠ {middle} := by
  intro hr
  obtain ⟨𝒟, hmem, hc, -⟩ := e.carries
  rw [he] at hc
  obtain ⟨E, hE, hl⟩ := halo_of_carries hc (p := (left, false)) (x := left) (by simp [up])
    (by norm_num)
  rw [halo_chain] at hl
  have hne : e.region ≠ E := fun heq => by
    rw [← heq, hr] at hl
    simp [left, middle] at hl
  have := farApart_chain.mp (hc.2.1 hmem hE hne) middle (by rw [hr]; rfl) left hl
  rw [Subtype.dist_eq, Int.dist_eq] at this
  norm_num [left, middle] at this

/-- Every system is large compared with its scale: on three sites at unit spacing the scale is
less than the spacing. -/
theorem scale_lt_one (S : LocalityData Site Hilb) : S.scale < 1 := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩ := S.exists_far_sites
  rw [Subtype.dist_eq, Int.dist_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at h <;> linarith

/-- No system lives on a single site: it would not be large compared with any length. -/
theorem isEmpty_system_single_site :
    IsEmpty (LocalityData {x : ℝ // x = 0} (EuclideanSpace ℂ (Fin 1))) := by
  refine ⟨fun S => ?_⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, h⟩ := S.exists_far_sites
  subst hx hy
  rw [dist_self] at h
  linarith [S.scale_pos]

/-- No system has the zero space as its space of states: the vacuum is a state. -/
theorem isEmpty_system_zero_space : IsEmpty (LocalityData Site (EuclideanSpace ℂ (Fin 0))) := by
  refine ⟨fun S => ?_⟩
  have h := S.norm_eq_one S.vacuum_mem
  rw [Subsingleton.elim S.vacuum 0, norm_zero] at h
  exact zero_ne_one h

/-- Every local operator is an operator of the whole system. -/
theorem mem_univ_of_isLocalOperator (S : LocalityData Site Hilb) {O : Hilb →L[ℂ] Hilb}
    (hO : S.IsLocalOperator O) : O ∈ S.regionOperators Set.univ :=
  hO.elim fun _ h => S.regionOperators_mono (Set.subset_univ _) h

/-- The vacuum is an eigenvector of the Hamiltonian, as the state of lowest energy. -/
theorem hamiltonian_vacuum (S : LocalityData Site Hilb) :
    ∃ E : ℝ, S.hamiltonian S.vacuum = (E : ℂ) • S.vacuum := by
  have hn : ‖S.vacuum‖ = 1 := S.norm_eq_one S.vacuum_mem
  have h0 : S.vacuum ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
  refine ⟨_, (S.isSelfAdjoint_hamiltonian.hasEigenvector_of_isMinOn h0
    fun ψ hψ => ?_).apply_eq_smul⟩
  have := S.energy_vacuum_le (ψ := ψ) (by rw [← hn]; simpa using hψ)
  rw [← inner_conj_symm, ← inner_conj_symm ψ, Complex.conj_re, Complex.conj_re] at this
  exact this

/-- The energy of a chain that prefers the two spins of a site to be equal. -/
def pairEnergy : Hilb →L[ℂ] Hilb :=
  ∑ x : Site, (2⁻¹ : ℂ) • (1 - zOp (x, false) * zOp (x, true))

theorem pairEnergy_eq :
    pairEnergy = diagOp fun s => ((∑ x : Site, if charge s x = 0 then 0 else 1 : ℕ) : ℂ) := by
  refine ext_ket fun s => ?_
  simp only [pairEnergy, sum_apply, smul_apply, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    zOp, diagOp_ket, map_smul, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : sign (s (x, true)) * sign (s (x, false)) = if charge s x = 0 then 1 else -1 := by
    rcases zmod_two_cases (s (x, false)) with h | h <;>
      rcases zmod_two_cases (s (x, true)) with h' | h' <;> (simp [charge, sign, h, h']; try decide)
  rw [smul_smul, h]
  split_ifs <;> simp
  module

/-- A system with several ground states: those with equal spins at each site. -/
def pairs : LocalityData Site Hilb where
  regionOperators A := StarAlgebra.adjoin ℂ (gens A)
  regionOperators_mono _ _ h := gens_mono h
  commute_of_disjoint := fun hAB _ ha _ hb => SpinPairChain.commute_of_disjoint hAB ha hb
  scale := 9 / 10
  vacuum := ket 0
  states := Set.range ket
  vacuum_mem := ⟨0, rfl⟩
  norm_eq_one := by rintro _ ⟨s, rfl⟩; exact norm_ket s
  hamiltonian := pairEnergy
  isSelfAdjoint_hamiltonian := by
    rw [IsSelfAdjoint, pairEnergy_eq, star_diagOp]
    congr 1
    funext s
    simp
  hamiltonian_mem_span := Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ <|
    Submodule.subset_span <| Set.mem_iUnion.mpr ⟨x, sub_mem (one_mem _) <| mul_mem
      (zOp_mem_adjoin (mem_closedBall_self (by norm_num)))
      (zOp_mem_adjoin (mem_closedBall_self (by norm_num)))⟩
  energy_vacuum_le _ := by
    rw [pairEnergy_eq, diagOp_ket]
    simpa [charge] using
      inner_diagOp_nonneg (fun s => ∑ x : Site, if charge s x = 0 then 0 else 1) _
  exists_correlationLength := exists_correlationLength_ket_zero (by norm_num)
  exists_far_sites := ⟨left, right, by rw [Subtype.dist_eq, Int.dist_eq]; norm_num [left, right]⟩

/-- The vacuum need not be the only ground state: in `pairs` the state with both spins of the first
site up is one too. -/
theorem exists_orthogonal_groundState : ∃ (S : LocalityData Site Hilb) (ψ : Hilb), ‖ψ‖ = 1 ∧
    ⟪S.vacuum, ψ⟫_ℂ = 0 ∧
      ⟪ψ, S.hamiltonian ψ⟫_ℂ = ⟪S.vacuum, S.hamiltonian S.vacuum⟫_ℂ := by
  have h0 : both left ≠ 0 := fun h => by simpa [both] using congrFun h (left, false)
  refine ⟨pairs, ket (both left), norm_ket _, ?_, ?_⟩
  · change ⟪ket 0, ket (both left)⟫_ℂ = 0
    simp [ket, EuclideanSpace.inner_single_left, h0]
  · change ⟪ket (both left), pairEnergy (ket (both left))⟫_ℂ = ⟪ket 0, pairEnergy (ket 0)⟫_ℂ
    rw [pairEnergy_eq, diagOp_ket, diagOp_ket]
    simp [charge_both, show ∀ x, charge 0 x = 0 from fun _ => rfl]

/-- The vacuum is no state of highest energy: where up spins lower the energy, the state without
any is not the vacuum. -/
theorem hamiltonian_ne_neg_upCount (S : LocalityData Site Hilb) (hv : S.vacuum = ket 0) :
    S.hamiltonian ≠ -upCount := by
  intro hS
  have h0 : up left false ≠ 0 := fun h => by simpa [up] using congrFun h (left, false)
  have h1 := norm_sq_le_inner_upCount (ψ := ket (up left false))
    (by simp [ket, EuclideanSpace.inner_single_left, h0])
  have h := S.energy_vacuum_le (norm_ket (up left false))
  rw [hS, hv, neg_apply, neg_apply, upCount_ket_zero, inner_neg_right, inner_neg_right] at h
  rw [norm_ket] at h1
  simp at h
  linarith

/-- Where up spins cost energy, the vacuum is the state without any, up to a phase. -/
theorem vacuum_eq_of_upCount (S : LocalityData Site Hilb) (hS : S.hamiltonian = upCount) :
    ∃ c : ℂ, S.vacuum = c • ket 0 := by
  have hle := S.energy_vacuum_le (norm_ket 0)
  rw [hS, upCount_ket_zero] at hle
  let w : Hilb := S.vacuum - ⟪ket 0, S.vacuum⟫_ℂ • ket 0
  have hw : ⟪ket 0, w⟫_ℂ = 0 := by simp [w, inner_sub_right, inner_smul_right, norm_ket]
  have hup : upCount w = upCount S.vacuum := by simp [w, upCount_ket_zero]
  have hzero : ⟪ket 0, upCount S.vacuum⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, isSelfAdjoint_upCount.adjoint_eq,
      upCount_ket_zero]
    simp
  have h := norm_sq_le_inner_upCount hw
  rw [hup, show ⟪w, upCount S.vacuum⟫_ℂ = ⟪S.vacuum, upCount S.vacuum⟫_ℂ by
    simp [w, inner_sub_left, inner_smul_left, hzero]] at h
  have hw0 : w = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm (h.trans (by simpa using hle)) (sq_nonneg _)))
  exact ⟨_, sub_eq_zero.mp hw0⟩

/-- The configuration with one up spin at each end. -/
def ends : Conf := up left false + up right false

/-- The combination `(1 / √2) (|0⟩ + a |ends⟩)`. -/
def cat (a : ℂ) : Hilb := ((√2 : ℝ) : ℂ)⁻¹ • (ket 0 + a • ket ends)

theorem inner_cat (a b : ℂ) : ⟪cat a, cat b⟫_ℂ = (1 + starRingEnd ℂ a * b) / 2 := by
  have h : ends ≠ 0 := fun h => by simpa [ends, up, left, right] using congrFun h (left, false)
  have h1 : ⟪ket 0, ket ends⟫_ℂ = 0 := by simp [ket, EuclideanSpace.inner_single_left, h]
  have h2 : ⟪ket ends, ket 0⟫_ℂ = 0 := by simp [ket, EuclideanSpace.inner_single_left, h.symm]
  have h3 : (((√2 : ℝ) : ℂ)⁻¹) * (((√2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [cat, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    inner_ket_self, h1, h2, map_inv₀, Complex.conj_ofReal]
  linear_combination (1 + starRingEnd ℂ a * b) * h3

theorem zOp_cat {x : Site} (hx : x = left ∨ x = right) (a : ℂ) :
    zOp (x, false) (cat a) = cat (-a) := by
  rcases hx with rfl | rfl <;>
    simp [cat, ends, zOp, diagOp_ket, sign, up, left, right]

theorem norm_zOp_le (p : Site × Bool) : ‖zOp p‖ ≤ 1 := by
  have h : star (zOp p) * zOp p = 1 := ext_ket fun s => by
    rw [star_zOp, mul_apply_eq_comp, zOp, diagOp_ket, map_smul, diagOp_ket, smul_smul]
    rcases zmod_two_cases (s p) with h | h <;> simp [sign, h]
  have h2 := CStarRing.norm_star_mul_self (x := zOp p)
  rw [h, norm_one] at h2
  nlinarith [norm_nonneg (zOp p)]

/-- The state in which the first spins of the two ends are both up or both down, with equal
amplitudes, is the vacuum of no system whose scale is small compared with the spacing of the sites:
the correlation length of this state is not smaller than the scale. -/
theorem vacuum_ne_cat (S : LocalityData Site Hilb)
    (hops : ∀ A, StarAlgebra.adjoin ℂ (gens A) ≤ S.regionOperators A) (hs : S.scale = 1 / 10) :
    S.vacuum ≠ cat 1 := by
  intro hv
  obtain ⟨ξ, hξ, hlt, h⟩ := S.exists_correlationLength
  have hmem : ∀ x, zOp (x, false) ∈ S.regionOperators (closedBall x S.scale) := fun x =>
    hops _ (zOp_mem_adjoin (mem_closedBall_self S.scale_pos.le))
  have h1 := h left right _ (hmem left) _ (hmem right)
  rw [hv, zOp_cat (Or.inr rfl), zOp_cat (Or.inl rfl), zOp_cat (Or.inl rfl), inner_cat, inner_cat]
    at h1
  have hd : dist left right = 2 := by
    rw [Subtype.dist_eq, Int.dist_eq]
    norm_num [left, right]
  rw [hd, hs] at h1
  rw [hs] at hlt
  have h2 : Real.exp (1 - (2 - 2 * (1 / 10)) / ξ) < 1 := by
    rw [Real.exp_lt_one_iff, sub_neg, lt_div_iff₀ hξ]
    linarith
  have h3 : ‖zOp (left, false)‖ * ‖zOp (right, false)‖ ≤ 1 :=
    mul_le_one₀ (norm_zOp_le _) (norm_nonneg _) (norm_zOp_le _)
  have h4 := mul_le_of_le_one_left (Real.exp_pos (1 - (2 - 2 * (1 / 10)) / ξ)).le h3
  have h5 := (h1.trans h4).trans_lt h2
  norm_num at h5

/-- At the same scale the state without up spins is the vacuum of a system with these operators. -/
theorem exists_system_of_small_scale : ∃ S : LocalityData Site Hilb,
    (∀ A, StarAlgebra.adjoin ℂ (gens A) ≤ S.regionOperators A) ∧ S.scale = 1 / 10 ∧
      S.vacuum = ket 0 :=
  ⟨{ chain with
      scale := 1 / 10
      hamiltonian_mem_span := upCount_mem_span (by norm_num)
      exists_correlationLength := exists_correlationLength_ket_zero (by norm_num)
      exists_far_sites := ⟨left, right, by
        rw [Subtype.dist_eq, Int.dist_eq]; norm_num [left, right]⟩ }, fun _ => le_rfl, rfl, rfl⟩

section ToricCode

open ToricCode ComplementaryLemmas.ToricSectors

/-- The toric code on a torus that is large compared with the scale has exactly four superselection
sectors, whatever ground state is the vacuum. -/
theorem card_superselectionSector_toricCode {k L : ℕ} [NeZero L] {Ω : Register L}
    (hk : 1 ≤ k) (hL : 8 * k + 6 ≤ L) (hΩ : IsChargeFree Ω) :
    Nat.card (SuperselectionSector (system k hk (by omega) Ω hΩ)) = 4 :=
  card_superselectionSector hL

/-- No charge, an electric charge, a magnetic charge and both of them at one site of the toric code,
each with the same charges far away, belong to different sectors. -/
theorem sectorOf_toricCode_injective {k L : ℕ} [NeZero L] {Ω : Register L} {hk : 1 ≤ k}
    {hL : 4 * k + 4 ≤ L} {hΩ : IsChargeFree Ω} {v w : ZMod L × ZMod L}
    (h : 4 * k + 2 ≤ steps v w) : Function.Injective fun a =>
      sectorOf (chargeAt a v w h : Excitation (system k hk hL Ω hΩ)) :=
  sectorOf_chargeAt_injective v w h

/-- On the torus with fourteen sites on each side the toric code has a ground state, so there is a
system with exactly four sectors. -/
theorem exists_card_superselectionSector_eq_four :
    ∃ S : LocalityData (ComplementaryLemmas.ToricSectors.Site 14) (Register 14),
      Nat.card (SuperselectionSector S) = 4 :=
  (exists_isChargeFree (L := 14)).elim fun Ω hΩ =>
    ⟨system 1 le_rfl (by norm_num) Ω hΩ, card_superselectionSector (by norm_num)⟩

end ToricCode

end SuperselectionSanity

end
