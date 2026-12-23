import Canon.GroupTheory.Perfect
import Canon.Topology.Category.CompactlyGenerated.Pointed.Sanity
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Analysis.Complex.Circle

universe u w

open Topology Pointwise Filter

namespace PerfectSanity

/-- `ℤ/2` with the indiscrete topology: a topological group whose commutator subgroup is trivial
but dense. -/
def IndiscreteZ2 : Type := Multiplicative (ZMod 2)

/-- The group structure of `Multiplicative (ZMod 2)`. -/
instance : CommGroup IndiscreteZ2 := inferInstanceAs (CommGroup (Multiplicative (ZMod 2)))

/-- `IndiscreteZ2` has two elements. -/
instance : Nontrivial IndiscreteZ2 := inferInstanceAs (Nontrivial (Multiplicative (ZMod 2)))

/-- The indiscrete topology: only `∅` and the whole group are open. -/
instance : TopologicalSpace IndiscreteZ2 := ⊤

/-- Every map into an indiscrete space is continuous, so `IndiscreteZ2` is a topological group. -/
instance : IsTopologicalGroup IndiscreteZ2 where
  continuous_mul := continuous_top
  continuous_inv := continuous_top

/-- In `IndiscreteZ2` every nonempty set is dense. -/
theorem dense_indiscreteZ2 {s : Set IndiscreteZ2} (hs : s.Nonempty) : Dense s := by
  intro x
  rw [mem_closure_iff]
  intro o ho hx
  rcases (TopologicalSpace.isOpen_top_iff o).mp ho with rfl | rfl
  · simp only [Set.mem_empty_iff_false] at hx
  · simpa only [Set.univ_inter] using hs

/-- A subgroup of the discrete group `ℤ` as a closed subgroup. -/
def zClosed (S : Subgroup (Multiplicative ℤ)) : ClosedSubgroup (Multiplicative ℤ) :=
  ⟨S, isClosed_discrete _⟩

/-- The underlying set of `zClosed S` is `S`. -/
theorem coe_zClosed (S : Subgroup (Multiplicative ℤ)) :
    ((zClosed S : ClosedSubgroup _) : Set (Multiplicative ℤ)) = S :=
  rfl

/-- A perfect abelian T₁ topological group is trivial.
Catalogue: ht-def-perfect-group-2. -/
theorem subsingleton_of_isTopologicallyPerfect {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] (h : Group.IsTopologicallyPerfect G) : Subsingleton G := by
  have hc : (commutator G : Set G) = {1} := by rw [commutator_eq_bot, Subgroup.coe_bot]
  rw [Group.IsTopologicallyPerfect, hc, dense_iff_closure_eq, closure_singleton] at h
  refine ⟨fun a b => ?_⟩
  have ha : a ∈ ({1} : Set G) := h ▸ Set.mem_univ a
  have hb : b ∈ ({1} : Set G) := h ▸ Set.mem_univ b
  rw [Set.mem_singleton_iff] at ha hb
  rw [ha, hb]

/-- A torus (the circle group) is not perfect.
Catalogue: ht-def-perfect-group-2. -/
theorem circle_not_isTopologicallyPerfect : ¬ Group.IsTopologicallyPerfect Circle := fun h =>
  have := subsingleton_of_isTopologicallyPerfect h
  Circle.neg_ne_self 1 (Subsingleton.elim _ _)

/-- Degenerate case: the trivial group is perfect.
Catalogue: ht-def-perfect-group-2. -/
theorem isTopologicallyPerfect_of_subsingleton {G : Type*} [Group G] [TopologicalSpace G]
    [Subsingleton G] : Group.IsTopologicallyPerfect G := by
  rw [Group.IsTopologicallyPerfect, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  rw [Subsingleton.elim x 1]
  exact subset_closure (commutator G).one_mem

/-- Agreement: for a discrete group, topological perfectness is Mathlib's `Group.IsPerfect`.
Catalogue: ht-def-perfect-group-2. -/
theorem isTopologicallyPerfect_iff_isPerfect {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Group.IsTopologicallyPerfect G ↔ Group.IsPerfect G := by
  rw [Group.IsTopologicallyPerfect, dense_iff_closure_eq, (isClosed_discrete _).closure_eq,
    Group.isPerfect_def, ← Subgroup.coe_top, SetLike.coe_set_eq]

/-- The closure matters: indiscrete `ℤ/2` is topologically perfect but not perfect.
Catalogue: ht-def-perfect-group-2. -/
theorem indiscreteZ2_isTopologicallyPerfect : Group.IsTopologicallyPerfect IndiscreteZ2 :=
  dense_indiscreteZ2 ⟨1, (commutator IndiscreteZ2).one_mem⟩

/-- Indiscrete `ℤ/2` is not perfect as an abstract group.
Catalogue: ht-def-perfect-group-2. -/
theorem indiscreteZ2_not_isPerfect : ¬ Group.IsPerfect IndiscreteZ2 := fun _ =>
  Group.IsPerfect.not_isMulCommutative IndiscreteZ2 inferInstance

/-- Characterisation: `G^(1) = G` iff `G` is perfect.
Catalogue: ht-con-derived-series. -/
theorem closedDerivedSeries_one_eq_top_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    closedDerivedSeries G 1 = ⊤ ↔ Group.IsTopologicallyPerfect G := by
  have e : closedDerivedSeries G 1 = (commutator G).topologicalClosure := rfl
  rw [e, Group.IsTopologicallyPerfect, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
    ← Subgroup.coe_top, SetLike.coe_set_eq]

/-- Agreement: for a discrete group, the closed derived series is Mathlib's `derivedSeries`.
Catalogue: ht-con-derived-series. -/
theorem closedDerivedSeries_eq_derivedSeries {G : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [IsTopologicalGroup G] (n : ℕ) :
    closedDerivedSeries G n = derivedSeries G n := by
  induction n with
  | zero => exact (derivedSeries_zero G).symm
  | succ n ih =>
    have e : closedDerivedSeries G (n + 1) =
        ⁅closedDerivedSeries G n, closedDerivedSeries G n⁆.topologicalClosure := rfl
    rw [e, ih, derivedSeries_succ]
    apply SetLike.coe_injective
    rw [Subgroup.topologicalClosure_coe, (isClosed_discrete _).closure_eq]

/-- The closure matters: for indiscrete `ℤ/2`, `G^(1) = G` while `derivedSeries 1 = ⊥`.
Catalogue: ht-con-derived-series. -/
theorem indiscreteZ2_closedDerivedSeries_one :
    closedDerivedSeries IndiscreteZ2 1 = ⊤ ∧ derivedSeries IndiscreteZ2 1 = ⊥ :=
  ⟨closedDerivedSeries_one_eq_top_iff.mpr indiscreteZ2_isTopologicallyPerfect,
    by rw [derivedSeries_one, commutator_eq_bot]⟩

/-- A perfect group is fixed by its closed derived series.
Catalogue: ht-con-derived-series. -/
theorem closedDerivedSeries_eq_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (h : Group.IsTopologicallyPerfect G) (n : ℕ) :
    closedDerivedSeries G n = ⊤ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : closedDerivedSeries G (n + 1) =
        ⁅closedDerivedSeries G n, closedDerivedSeries G n⁆.topologicalClosure := rfl
    rw [e, ih]
    exact closedDerivedSeries_one_eq_top_iff.mpr h

/-- Abelian Hausdorff groups are solvable with `G^(1) = e`.
Catalogue: ht-def-solvable-group. -/
theorem isTopologicallySolvable_of_comm {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] : Group.IsTopologicallySolvable G := by
  refine ⟨1, ?_⟩
  have e : closedDerivedSeries G 1 = (commutator G).topologicalClosure := rfl
  rw [e, commutator_eq_bot]
  apply SetLike.coe_injective
  rw [Subgroup.topologicalClosure_coe, Subgroup.coe_bot, closure_singleton]

/-- A torus (the circle group) is solvable.
Catalogue: ht-def-solvable-group. -/
theorem circle_isTopologicallySolvable : Group.IsTopologicallySolvable Circle :=
  isTopologicallySolvable_of_comm

/-- A nontrivial perfect group is not solvable.
Catalogue: ht-def-solvable-group. -/
theorem not_isTopologicallySolvable_of_isTopologicallyPerfect {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Nontrivial G]
    (h : Group.IsTopologicallyPerfect G) : ¬ Group.IsTopologicallySolvable G := by
  rintro ⟨k, hk⟩
  rw [closedDerivedSeries_eq_top h k] at hk
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hmem : x ∈ (⊥ : Subgroup G) := hk ▸ Subgroup.mem_top x
  exact hx (Subgroup.mem_bot.mp hmem)

/-- The closure matters: indiscrete `ℤ/2` is solvable as an abstract group but not as a
topological group.
Catalogue: ht-def-solvable-group. -/
theorem indiscreteZ2_not_isTopologicallySolvable :
    ¬ Group.IsTopologicallySolvable IndiscreteZ2 ∧ Group.IsSolvable IndiscreteZ2 :=
  ⟨not_isTopologicallySolvable_of_isTopologicallyPerfect indiscreteZ2_isTopologicallyPerfect,
    inferInstance⟩

/-- The simple group `A₅` is `p`-perfect for every prime `p`.
Catalogue: ht-def-p-perfect-subgroup. -/
theorem alternatingGroup_five_isPPerfect (p : ℕ) (hp : p.Prime) :
    Group.IsPPerfect p (alternatingGroup (Fin 5)) := by
  refine Or.inr fun N hN hidx => ?_
  have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have h := two_mul_nat_card_alternatingGroup (α := Fin 5)
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 5), Fintype.card_fin,
      show Nat.factorial 5 = 120 from rfl] at h
    omega
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N hN with rfl | rfl
  · rw [Subgroup.index_bot, hcard] at hidx
    subst hidx
    have := hp.eq_one_or_self_of_dvd 2 (by norm_num)
    omega
  · rw [Subgroup.index_top] at hidx
    subst hidx
    exact Nat.not_prime_one hp

/-- The notion fails for `ℤ/p`: `ℤ/2` is simple but not `2`-perfect.
Catalogue: ht-def-p-perfect-subgroup. -/
theorem zmod2_not_isPPerfect_two : ¬ Group.IsPPerfect 2 (Multiplicative (ZMod 2)) := by
  rintro (h | h)
  · exact absurd h (by norm_num)
  · exact h ⊥ inferInstance (by
      rw [Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card])

/-- Degenerate case (convention): every group, finite or not, is `0`-perfect.
Catalogue: ht-def-p-perfect-subgroup. -/
theorem isPPerfect_zero_int : Group.IsPPerfect 0 (Multiplicative ℤ) :=
  Or.inl rfl

/-- In a `p`-group every element is `p`-singular.
Catalogue: ht-def-p-singular-element. -/
theorem pSingularElements_eq_univ (p : ℕ) [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsPGroup p G) : pSingularElements p G = Set.univ :=
  Set.eq_univ_of_forall fun g => by
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG g
    exact ⟨hk ▸ pow_ne_zero k (Fact.out : p.Prime).ne_zero, k, hk⟩

/-- Degenerate case: the identity is `p`-singular.
Catalogue: ht-def-p-singular-element. -/
theorem one_isPSingular (p : ℕ) {G : Type*} [Group G] : IsPSingular p (1 : G) :=
  ⟨by rw [orderOf_one]; exact one_ne_zero, 0, by rw [orderOf_one, pow_zero]⟩

/-- Degenerate case (convention): for `p = 0` only the identity is `0`-singular; in particular
an element of infinite order is not.
Catalogue: ht-def-p-singular-element. -/
theorem isPSingular_zero_iff {G : Type*} [Group G] (g : G) : IsPSingular 0 g ↔ g = 1 := by
  constructor
  · rintro ⟨h0, k, hk⟩
    rcases k with _ | k
    · rwa [pow_zero, orderOf_eq_one_iff] at hk
    · rw [zero_pow (Nat.succ_ne_zero k)] at hk
      exact absurd hk h0
  · rintro rfl
    exact one_isPSingular 0

/-- Non-instance: `2 ∈ ℤ/6` has order `3`, so is not `2`-singular.
Catalogue: ht-def-p-singular-element. -/
theorem zmod6_two_not_isPSingular :
    ¬ IsPSingular 2 (Multiplicative.ofAdd (2 : ZMod 6)) := by
  rintro ⟨-, k, hk⟩
  have h3 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [h3] at hk
  rcases k with _ | k
  · simp only [pow_zero, OfNat.ofNat_ne_one] at hk
  · rw [pow_succ] at hk
    omega

section Chabauty

attribute [local instance] ClosedSubgroup.chabautyTopology

/-- The Chabauty topology separates `e` from `ℤ` by an open set containing `e` (missing `1`).
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem chabauty_open_bot_not_top :
    ∃ U : Set (ClosedSubgroup (Multiplicative ℤ)), IsOpen U ∧ zClosed ⊥ ∈ U ∧ zClosed ⊤ ∉ U := by
  refine ⟨{H : ClosedSubgroup _ | Disjoint (H : Set (Multiplicative ℤ))
    {Multiplicative.ofAdd (1 : ℤ)}}, TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inl ⟨_, isCompact_singleton, rfl⟩), ?_, ?_⟩
  · show Disjoint ((zClosed ⊥ : ClosedSubgroup _) : Set (Multiplicative ℤ)) _
    rw [coe_zClosed, Subgroup.coe_bot, Set.disjoint_singleton]
    intro h
    have := h.symm
    simp only [ofAdd_eq_one, one_ne_zero] at this
  · show ¬ Disjoint ((zClosed ⊤ : ClosedSubgroup _) : Set (Multiplicative ℤ)) _
    rw [coe_zClosed, Subgroup.coe_top, Set.disjoint_singleton_right]
    simp only [Set.mem_univ, not_true_eq_false, not_false_eq_true]

/-- The Chabauty topology separates `ℤ` from `e` by an open set containing `ℤ` (meeting `1`).
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem chabauty_open_top_not_bot :
    ∃ U : Set (ClosedSubgroup (Multiplicative ℤ)), IsOpen U ∧ zClosed ⊤ ∈ U ∧ zClosed ⊥ ∉ U := by
  refine ⟨{H : ClosedSubgroup _ | ((H : Set (Multiplicative ℤ)) ∩
    {Multiplicative.ofAdd (1 : ℤ)}).Nonempty}, TopologicalSpace.isOpen_generateFrom_of_mem
      (Or.inr ⟨_, isOpen_discrete _, rfl⟩), ?_, ?_⟩
  · exact ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have : Multiplicative.ofAdd (1 : ℤ) = 1 := Subgroup.mem_bot.mp hx
    simp only [ofAdd_eq_one, one_ne_zero] at this

/-- The Chabauty topology is not discrete: the subgroups `(n+1)ℤ` converge to `e`.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem chabauty_tendsto_bot :
    Tendsto (fun n : ℕ => zClosed (Subgroup.zpowers (Multiplicative.ofAdd ((n : ℤ) + 1))))
      atTop (𝓝 (zClosed ⊥)) := by
  rw [TopologicalSpace.nhds_generateFrom]
  simp only [tendsto_iInf, tendsto_principal]
  rintro s ⟨hbot, ⟨C, hC, rfl⟩ | ⟨U, hU, rfl⟩⟩
  · simp only [Set.mem_ofPred_eq, coe_zClosed] at hbot ⊢
    have h1 : (1 : Multiplicative ℤ) ∉ C := fun h =>
      Set.disjoint_left.mp hbot (Subgroup.one_mem ⊥) h
    obtain ⟨N, hN⟩ :=
      (hC.finite_of_discrete.image fun x => (Multiplicative.toAdd x).natAbs).bddAbove
    filter_upwards [eventually_ge_atTop (N + 1)] with n hn
    rw [Set.disjoint_left]
    intro x hx hxC
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hle := hN ⟨_, hxC, rfl⟩
    by_cases hm : m = 0
    · subst hm
      exact h1 (by simpa only [ofAdd_add, zpow_ofNat, pow_zero] using hxC)
    · have hm1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
      have hA : (((n : ℤ) + 1).natAbs : ℤ) = n + 1 := Int.natAbs_of_nonneg (by positivity)
      have hA' : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, Int.natAbs_mul, hA'] at hle
      nlinarith [Nat.mul_le_mul_right (n + 1) hm1]
  · simp only [Set.mem_ofPred_eq, coe_zClosed] at hbot ⊢
    obtain ⟨y, hy1, hyU⟩ := hbot
    have hy : y = 1 := Subgroup.mem_bot.mp hy1
    subst hy
    exact Eventually.of_forall fun n => ⟨1, Subgroup.one_mem _, hyU⟩

/-- `ΦG` carries the subspace topology of the Chabauty space.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem perfectClosedSubgroup_isInducing {G : Type*} [Group G] [TopologicalSpace G] :
    IsInducing (PerfectClosedSubgroup.toClosedSubgroup : PerfectClosedSubgroup G → _) :=
  ⟨rfl⟩

end Chabauty

/-- In an abelian T₁ group the only perfect closed subgroup is the trivial one.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem perfectClosedSubgroup_subsingleton {G : Type*} [CommGroup G] [TopologicalSpace G]
    [T1Space G] : Subsingleton (PerfectClosedSubgroup G) := by
  have key : ∀ H : PerfectClosedSubgroup G, ∀ x : G, x ∈ H.toClosedSubgroup ↔ x = 1 := by
    intro H x
    have := subsingleton_of_isTopologicallyPerfect H.isTopologicallyPerfect
    constructor
    · intro hx
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H.toClosedSubgroup) 1)
    · rintro rfl
      exact one_mem _
  constructor
  rintro ⟨H, hH⟩ ⟨K, hK⟩
  have : H = K := ClosedSubgroup.ext (congrArg (fun S : Subgroup G => (S : Set G))
    (Subgroup.ext fun x => (key ⟨H, hH⟩ x).trans (key ⟨K, hK⟩ x).symm))
  subst this
  rfl

/-- The symmetric group `S₅` with its discrete topology: a finite (so compact Lie) group. -/
def DiscreteS5 : Type := Equiv.Perm (Fin 5)

/-- The group structure of `Equiv.Perm (Fin 5)`. -/
instance : Group DiscreteS5 := inferInstanceAs (Group (Equiv.Perm (Fin 5)))

/-- The discrete topology: every subset is open. -/
instance : TopologicalSpace DiscreteS5 := ⊥

/-- The topology of `DiscreteS5` is discrete. -/
instance : DiscreteTopology DiscreteS5 := ⟨rfl⟩

/-- Every map out of a discrete space is continuous, so `DiscreteS5` is a topological group. -/
instance : IsTopologicalGroup DiscreteS5 where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

/-- The alternating group `A₅ ≤ S₅`, a closed subgroup of the discrete group `S₅`. -/
def alternatingClosed : ClosedSubgroup DiscreteS5 :=
  ⟨alternatingGroup (Fin 5), isClosed_discrete _⟩

/-- Inhabitant: `A₅` is a perfect closed subgroup of `S₅`, a point of `Φ S₅`.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
example : PerfectClosedSubgroup DiscreteS5 where
  toClosedSubgroup := alternatingClosed
  isTopologicallyPerfect := isTopologicallyPerfect_iff_isPerfect.mpr <|
    Group.isPerfect_def.mpr <| commutator_alternatingGroup_eq_top (α := Fin 5) (by simp)

/-- The inhabitant is non-degenerate: `A₅` is neither trivial nor all of `S₅`.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem alternatingClosed_ne_bot_ne_top :
    alternatingClosed.toSubgroup ≠ ⊥ ∧ alternatingClosed.toSubgroup ≠ ⊤ := by
  have h3 : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) ∈
      alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    rfl
  have h2 : (Equiv.swap (0 : Fin 5) 1 : Equiv.Perm (Fin 5)) ∉ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)]
    decide
  have hne : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 5)) ≠ 1 := by
    decide
  refine ⟨fun h => hne ?_, fun h => h2 ?_⟩
  · exact Subgroup.mem_bot.mp ((SetLike.ext_iff.mp h
      (show DiscreteS5 from Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2)).mp h3)
  · exact (SetLike.ext_iff.mp h (show DiscreteS5 from Equiv.swap (0 : Fin 5) 1)).mpr
      (Subgroup.mem_top _)

/-- For the torus, `ΦG` has at most one point.
Catalogue: ht-con-the-space-phig-of-perfect-closed-subgroups. -/
theorem circle_perfectClosedSubgroup_subsingleton : Subsingleton (PerfectClosedSubgroup Circle) :=
  perfectClosedSubgroup_subsingleton

section ConjClasses

attribute [local instance] PerfectClosedSubgroup.conjSetoid

/-- Characterisation: two perfect closed subgroups define the same point of `ΠG` iff they are
conjugate by an element of `G`.
Catalogue: ht-con-the-orbit-space-pig-of-conjugacy-classes-of-perfect-closed-s. -/
theorem conjClasses_mk_eq_iff {G : Type*} [Group G] [TopologicalSpace G]
    (H K : PerfectClosedSubgroup G) :
    (⟦H⟧ : PerfectClosedSubgroup.ConjClasses G) = ⟦K⟧ ↔
      ∃ g : G, ∀ x : G, x ∈ H.toClosedSubgroup ↔ g⁻¹ * x * g ∈ K.toClosedSubgroup := by
  rw [Quotient.eq]
  show H.toClosedSubgroup.toSubgroup ∈
    MulAction.orbit (ConjAct G) K.toClosedSubgroup.toSubgroup ↔ _
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨ConjAct.ofConjAct c, fun x => ?_⟩
    show x ∈ H.toClosedSubgroup.toSubgroup ↔ _
    rw [← hc, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
      ConjAct.ofConjAct_inv, inv_inv]
    all_goals rfl
  · rintro ⟨g, hg⟩
    refine ⟨ConjAct.toConjAct g, Subgroup.ext fun x => ?_⟩
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, ConjAct.ofConjAct_inv,
      ConjAct.ofConjAct_toConjAct, inv_inv]
    exact (hg x).symm

/-- For the torus, `ΠG` has at most one point.
Catalogue: ht-con-the-orbit-space-pig-of-conjugacy-classes-of-perfect-closed-s. -/
theorem circle_conjClasses_subsingleton :
    Subsingleton (PerfectClosedSubgroup.ConjClasses Circle) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun H K =>
    congrArg _ (circle_perfectClosedSubgroup_subsingleton.elim H K)⟩

/-- `ΠG` carries the quotient topology of `ΦG`.
Catalogue: ht-con-the-orbit-space-pig-of-conjugacy-classes-of-perfect-closed-s. -/
theorem conjClasses_isQuotientMap {G : Type*} [Group G] [TopologicalSpace G] :
    @IsQuotientMap (PerfectClosedSubgroup G) (PerfectClosedSubgroup.ConjClasses G) _ _
      Quotient.mk' :=
  isQuotientMap_quotient_mk'

end ConjClasses

section Graph

variable {K G : Type*} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]

/-- The graph of a continuous homomorphism into a Hausdorff group, as a closed subgroup. -/
def graphClosed [T2Space G] (f : K →ₜ* G) : ClosedSubgroup (K × G) :=
  ⟨f.toMonoidHom.graph, isClosed_eq ((map_continuous f).comp continuous_fst) continuous_snd⟩

/-- The graph of a continuous homomorphism is a graph subgroup.
Catalogue: ht-def-graph-subgroup. -/
theorem graphClosed_mem_graphSubgroups [T2Space G] (f : K →ₜ* G) :
    graphClosed f ∈ ClosedSubgroup.graphSubgroups K G :=
  fun g (h : f.toMonoidHom 1 = g) => by rw [← h, map_one]

/-- The diagonal of `G × G` is a graph subgroup in `F(G; G)`.
Catalogue: ht-def-graph-subgroup. -/
theorem diagonal_mem_graphSubgroups [T2Space G] :
    graphClosed (ContinuousMonoidHom.id G) ∈ ClosedSubgroup.graphSubgroups G G :=
  graphClosed_mem_graphSubgroups _

/-- The closed subgroup `1 × G` of `K × G`. -/
def verticalClosed (K G : Type*) [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
    [T2Space K] : ClosedSubgroup (K × G) where
  carrier := {x | x.1 = 1}
  one_mem' := by simp only [Set.mem_ofPred_eq, Prod.fst_one]
  mul_mem' := fun {a b} ha hb => by simp_all
  inv_mem' := fun {a} ha => by simp_all
  isClosed' := isClosed_eq continuous_fst continuous_const

/-- Non-instance: for nontrivial `G`, the subgroup `1 × G` is not a graph subgroup.
Catalogue: ht-def-graph-subgroup. -/
theorem verticalClosed_not_mem_graphSubgroups [T2Space K] [Nontrivial G] :
    verticalClosed K G ∉ ClosedSubgroup.graphSubgroups K G := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h g rfl)

end Graph

section ConjPair

variable {K G : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G]

/-- Characterisation: `k y k⁻¹ ∈ L^k` iff `y ∈ L`.
Catalogue: ht-def-conjugate-of-a-pair-closed-subgroup-homomorphism. -/
theorem mem_conjPair_fst_iff (k : K) (g : G) (L : ClosedSubgroup K) (α : L →ₜ* G) (y : K) :
    k * y * k⁻¹ ∈ (L.conjPair k g α).1 ↔ y ∈ L := by
  show k⁻¹ * (k * y * k⁻¹) * k ∈ L ↔ y ∈ L
  rw [show k⁻¹ * (k * y * k⁻¹) * k = y by group]

/-- Characterisation: the conjugated homomorphism sends `k y k⁻¹` to `g α(y) g⁻¹`.
Catalogue: ht-def-conjugate-of-a-pair-closed-subgroup-homomorphism. -/
theorem conjPair_snd_apply (k : K) (g : G) (L : ClosedSubgroup K) (α : L →ₜ* G) (y : K)
    (hy : y ∈ L) :
    (L.conjPair k g α).2 ⟨k * y * k⁻¹, (mem_conjPair_fst_iff k g L α y).mpr hy⟩ =
      g * α ⟨y, hy⟩ * g⁻¹ := by
  show g * α ⟨k⁻¹ * (k * y * k⁻¹) * k, _⟩ * g⁻¹ = g * α ⟨y, hy⟩ * g⁻¹
  have e : k⁻¹ * (k * y * k⁻¹) * k = y := by group
  simp only [e]

/-- Degenerate case: conjugation by `(1, 1)` returns `L`, and `α` pointwise.
Catalogue: ht-def-conjugate-of-a-pair-closed-subgroup-homomorphism. -/
theorem conjPair_one_one (L : ClosedSubgroup K) (α : L →ₜ* G) :
    (L.conjPair (1 : K) (1 : G) α).1 = L ∧
      ∀ (x : K) (hx : x ∈ L) (hx' : x ∈ (L.conjPair (1 : K) (1 : G) α).1),
        (L.conjPair (1 : K) (1 : G) α).2 ⟨x, hx'⟩ = α ⟨x, hx⟩ := by
  refine ⟨?_, fun x hx hx' => ?_⟩
  · apply ClosedSubgroup.ext
    ext x
    show 1⁻¹ * x * 1 ∈ L ↔ x ∈ L
    rw [inv_one, one_mul, mul_one]
  · show 1 * α ⟨1⁻¹ * x * 1, _⟩ * 1⁻¹ = α ⟨x, hx⟩
    simp only [inv_one, one_mul, mul_one]

end ConjPair

/-- The whole group is a `π`-complement of `π` itself.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem isExtensionComplement_self_top {Γ : Type*} [Group Γ] (π : Subgroup Γ) [π.Normal] :
    π.IsExtensionComplement π ⊤ where
  inf_eq := top_inf_eq π
  normal := inferInstance
  mul_eq := Set.eq_univ_of_forall fun x =>
    Set.mem_mul.mpr ⟨x, Subgroup.mem_top x, 1, π.one_mem, mul_one x⟩

/-- Agreement: a `π`-complement of the trivial subgroup is a complement of `π` in Mathlib's
sense.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem isExtensionComplement_bot_iff {Γ : Type*} [Group Γ] (π H : Subgroup Γ) :
    π.IsExtensionComplement ⊥ H ↔ H.IsComplement' π := by
  constructor
  · intro h
    exact Subgroup.isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr h.inf_eq) h.mul_eq
  · intro h
    exact ⟨disjoint_iff.mp h.disjoint, by rw [Subgroup.bot_subgroupOf]; infer_instance,
      (Subgroup.isComplement'_def.mp h).mul_eq⟩

/-- Non-instance: in a nontrivial group, `e` is not an `e`-complement of `e` (`e · e ≠ Γ`).
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem bot_not_isExtensionComplement {Γ : Type*} [Group Γ] [Nontrivial Γ] :
    ¬ (⊥ : Subgroup Γ).IsExtensionComplement ⊥ ⊥ := by
  intro h
  have h2 := h.mul_eq
  rw [Subgroup.coe_bot, Set.singleton_mul_singleton, one_mul] at h2
  obtain ⟨x, hx⟩ := exists_ne (1 : Γ)
  exact hx (Set.mem_singleton_iff.mp (h2.symm ▸ Set.mem_univ x))

section Split

variable {N H : Type*} [Group N] [Group H] {φ : H →* MulAut N}

/-- `H ⋉ σ` inside `N ⋊[φ] H`, for a `φ`-invariant subgroup `σ ≤ N`: the elements whose
`N`-coordinate lies in `σ`.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
def splitComplement (σ : Subgroup N) (hσ : ∀ h : H, ∀ n ∈ σ, φ h n ∈ σ) :
    Subgroup (N ⋊[φ] H) where
  carrier := {x | x.left ∈ σ}
  one_mem' := σ.one_mem
  mul_mem' := fun {_ _} ha hb => σ.mul_mem ha (hσ _ _ hb)
  inv_mem' := fun {_} ha => hσ _ _ (σ.inv_mem ha)

/-- Membership in the image of `σ ≤ N` in `N ⋊[φ] H`.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem mem_map_inl (σ : Subgroup N) (x : N ⋊[φ] H) :
    x ∈ σ.map SemidirectProduct.inl ↔ x.right = 1 ∧ x.left ∈ σ := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨rfl, hn⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.left, h2, SemidirectProduct.ext rfl h1.symm⟩

/-- Test (split case): in the split extension `N ⋊[φ] H` of `H` by `π = N`, with `σ ≤ N`
invariant under `φ`, the subgroup `H ⋉ σ` is a `π`-complement of `σ`.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remark 6.13.
Catalogue: ht-def-pi-complement-of-a-subgroup-in-a-group-extension. -/
theorem split_isExtensionComplement (σ : Subgroup N) (hσ : ∀ h : H, ∀ n ∈ σ, φ h n ∈ σ) :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.IsExtensionComplement
      (σ.map SemidirectProduct.inl) (splitComplement σ hσ) where
  inf_eq := by
    ext x
    rw [Subgroup.mem_inf, mem_map_inl, SemidirectProduct.range_inl_eq_ker_rightHom,
      MonoidHom.mem_ker, SemidirectProduct.rightHom_eq_right]
    exact And.comm
  normal := ⟨fun a ha b => by
    rw [Subgroup.mem_subgroupOf, mem_map_inl] at ha ⊢
    refine ⟨?_, ?_⟩
    · show b.1.right * a.1.right * b.1.right⁻¹ = 1
      rw [ha.1, mul_one, mul_inv_cancel]
    · show b.1.left * φ b.1.right a.1.left * φ (b.1.right * a.1.right) (φ b.1.right⁻¹ b.1.left⁻¹)
        ∈ σ
      exact σ.mul_mem (σ.mul_mem b.2 (hσ _ _ ha.2)) (hσ _ _ (hσ _ _ (σ.inv_mem b.2)))⟩
  mul_eq := Set.eq_univ_of_forall fun x => Set.mem_mul.mpr
    ⟨SemidirectProduct.inr x.right, σ.one_mem, SemidirectProduct.inl (φ x.right⁻¹ x.left),
      ⟨_, rfl⟩, by ext <;> simp⟩

end Split

section HomSpace

variable (K G : Type w) [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]

/-- Characterisation: the points of `hom(K, G)` are exactly the continuous homomorphisms.
Catalogue: ht-def-space-of-continuous-homomorphisms. -/
theorem continuousHomSpace_equiv :
    Nonempty (TopCat.continuousHomSpace K G ≃ (K →ₜ* G)) :=
  ⟨{ toFun := fun φ =>
        { toMonoidHom := MonoidHom.mk' (show C(K, G) from φ.1) φ.2
          continuous_toFun := (show C(K, G) from φ.1).continuous }
     invFun := fun f => ⟨(f : C(K, G)), fun x y => map_mul f x y⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }⟩

/-- Degenerate case: out of the trivial group, `hom(K, G)` has at most one point.
Catalogue: ht-def-space-of-continuous-homomorphisms. -/
theorem continuousHomSpace_subsingleton [Subsingleton K] :
    Subsingleton (TopCat.continuousHomSpace K G) := by
  obtain ⟨e⟩ := continuousHomSpace_equiv K G
  refine ⟨fun φ ψ => e.injective ?_⟩
  ext x
  rw [Subsingleton.elim x 1, map_one, map_one]

/-- `hom(K, G)` carries the subspace topology of `map(K, G)`: the inclusion is inducing.
Catalogue: ht-def-space-of-continuous-homomorphisms. -/
theorem continuousHomSpace_isInducing :
    IsInducing (TopCat.continuousHomSpace.incl K G) :=
  ⟨rfl⟩

/-- For Hausdorff `G`, `hom(K, G)` is a closed subspace of `map(K, G)`.
Catalogue: ht-def-space-of-continuous-homomorphisms. -/
theorem continuousHomSpace_isClosed [IsTopologicalGroup G] [T2Space G] :
    IsClosed (Set.range (TopCat.continuousHomSpace.incl K G)) := by
  have hset : Set.range (TopCat.continuousHomSpace.incl K G) =
      ⋂ x : K, ⋂ y : K, {φ | (show C(K, G) from φ) (x * y) =
        (show C(K, G) from φ) x * (show C(K, G) from φ) y} := by
    ext φ
    constructor
    · rintro ⟨ψ, rfl⟩
      exact Set.mem_iInter₂.mpr ψ.2
    · intro h
      exact ⟨⟨φ, Set.mem_iInter₂.mp h⟩, rfl⟩
  rw [hset]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_
  · exact CGWHTop.Sanity.continuous_eval_mappingSpace (TopCat.of K) (TopCat.of G) (x * y)
  · exact (CGWHTop.Sanity.continuous_eval_mappingSpace (TopCat.of K) (TopCat.of G) x).mul
      (CGWHTop.Sanity.continuous_eval_mappingSpace (TopCat.of K) (TopCat.of G) y)

end HomSpace

end PerfectSanity
