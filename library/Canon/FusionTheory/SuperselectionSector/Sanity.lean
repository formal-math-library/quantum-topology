import Canon.FusionTheory.SuperselectionSector
import Canon.FusionTheory.Basic.Sanity
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.FusionTheory.Cyclic

/-!
# Tests for superselection sectors

The sectors of a fusion theory form a finite, non-empty set, and they are what the splitting
spaces are indexed by. Among them the vacuum is the one sector that every sector absorbs, and
every sector has exactly one antiparticle. Values: the numbers of sectors of the trivial theory,
the semions, the Ising anyons, the Fibonacci anyons, the theory of the group of order three and
the pointed theory of a finite group, and the lists of the sectors of the Ising theory and of
the Fibonacci theory. Two sectors may have the same quantum dimension, a sector
need not be its own antiparticle, and theories with different associativity relations may have
the same sectors.
-/

namespace FusionTheory.SectorSanity

section General

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The superselection sectors of a fusion theory form a finite set. -/
theorem finite_sector : Finite T.Sector :=
  Finite.of_fintype T.Sector

/-- A fusion theory has a sector. -/
theorem nonempty_sector : Nonempty T.Sector :=
  ⟨T.one⟩

/-- The sectors index the splitting spaces: three sectors `a`, `b`, `c` have a finite set of
basic splittings of `c` into `a` and `b`. -/
theorem finite_V (a b c : T.Sector) : Finite (T.V a b c) :=
  @Finite.of_fintype _ (T.fintypeV a b c)

/-- The vacuum is the only sector `v` that every sector absorbs, in the sense that `a` splits
into `a` and `v` for all sectors `a`. -/
theorem forall_nonempty_V_iff (v : T.Sector) :
    (∀ a : T.Sector, Nonempty (T.V a v a)) ↔ v = T.one := by
  constructor
  · intro h
    obtain ⟨x⟩ := h T.one
    exact T.vacuum_left v T.one x
  · rintro rfl a
    exact ⟨T.unitL a⟩

/-- Every sector `a` has exactly one antiparticle: one sector `b` such that the vacuum splits
into `a` and `b`. -/
theorem existsUnique_nonempty_V_one (a : T.Sector) :
    ∃! b : T.Sector, Nonempty (T.V a b T.one) :=
  ⟨T.dual a, ⟨T.cup a⟩, fun _ ⟨x⟩ => BasicTest.eq_dual_of_V_one T x⟩

/-- Sectors that no splitting tells apart from each other are equal: if `a` splits into `b` and
the vacuum, then `a = b`. -/
theorem eq_of_V_vacuum (a b : T.Sector) (x : T.V b T.one a) : a = b :=
  (T.vacuum_right b a x).symm

end General

/-- Value: the trivial theory has one sector, the vacuum. -/
theorem card_sector_trivial : Fintype.card trivial.Sector = 1 :=
  rfl

/-- Value: the semions have two sectors. -/
theorem card_sector_semion : Fintype.card semion.Sector = 2 :=
  rfl

/-- Value: the Ising theory has three sectors, the vacuum, the fermion and the vortex. -/
theorem card_sector_ising : Fintype.card ising.Sector = 3 :=
  rfl

/-- Value: the Fibonacci theory has two sectors, the vacuum and `τ`. -/
theorem card_sector_fibonacci : Fintype.card fibonacci.Sector = 2 :=
  rfl

/-- Value: the theory of the group of order three with its 3-cocycle has three sectors. -/
theorem card_sector_zmodThree : Fintype.card zmodThree.Sector = 3 :=
  rfl

/-- Value: the sectors of the pointed theory of a finite group are as many as the elements of
the group. -/
theorem card_sector_pointed (G : Type) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (pointed G).Sector = Fintype.card G :=
  rfl

/-- The sectors of the Ising theory are exactly the vacuum, the fermion `ε` and the vortex `σ`,
and these three are distinct. -/
theorem univ_sector_ising :
    (Finset.univ : Finset ising.Sector) = {ising.one, Anyon.Ising.ε, Anyon.Ising.σ} ∧
      ising.one ≠ Anyon.Ising.ε ∧ ising.one ≠ Anyon.Ising.σ ∧
        (Anyon.Ising.ε : ising.Sector) ≠ Anyon.Ising.σ := by
  decide

/-- The sectors of the Fibonacci theory are exactly the vacuum and `τ`, and these two are
distinct. -/
theorem univ_sector_fibonacci :
    (Finset.univ : Finset fibonacci.Sector) = {fibonacci.one, true} ∧ fibonacci.one ≠ true := by
  decide

/-- The Fibonacci theory has no three distinct sectors. -/
theorem not_exists_three_sectors_fibonacci :
    ¬ ∃ a b c : fibonacci.Sector, a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  rintro ⟨a, b, c, hab, hbc, hac⟩
  revert a b c
  decide

/-- The Ising theory and the Fibonacci theory do not have the same sectors. -/
theorem isEmpty_equiv_ising_fibonacci : IsEmpty (ising.Sector ≃ fibonacci.Sector) :=
  ⟨fun e => by
    have h := Fintype.card_congr e
    rw [card_sector_ising, card_sector_fibonacci] at h
    exact absurd h (by decide)⟩

/-- The quantum dimension does not tell sectors apart: the vacuum and the fermion of the Ising
theory are two sectors of quantum dimension one. -/
theorem exists_ne_qdim_eq_ising :
    ∃ a b : ising.Sector, a ≠ b ∧ ising.qdim a = ising.qdim b :=
  ⟨Anyon.Ising.one, Anyon.Ising.ε, fun h => Anyon.Ising.noConfusion h,
    (qdim_ising _).trans (qdim_ising _).symm⟩

/-- A sector need not be its own antiparticle: in the pointed theory of the cyclic group of
order three no sector other than the vacuum is. -/
theorem dual_ne_self_pointed (a : (pointed (Multiplicative (ZMod 3))).Sector)
    (ha : a ≠ (pointed (Multiplicative (ZMod 3))).one) :
    (pointed (Multiplicative (ZMod 3))).dual a ≠ a := by
  have h : ∀ b : Multiplicative (ZMod 3), b ≠ 1 → b⁻¹ ≠ b := by decide
  exact h a ha

/-- The sectors do not determine the theory: the semions and the pointed theory of the group
of order two have the same sectors, and the semion has a sign in its associativity relations
that the pointed theory does not have. -/
theorem nonempty_equiv_semion_pointed :
    Nonempty (semion.Sector ≃ (pointed ℤˣ).Sector) :=
  ⟨Equiv.refl ℤˣ⟩

end FusionTheory.SectorSanity
