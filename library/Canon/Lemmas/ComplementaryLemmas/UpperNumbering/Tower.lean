/-
Herbrand's theorem for towers of discrete valuation rings.
-/
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.Herbrand
import Canon.Lemmas.ComplementaryLemmas.UpperNumbering.Monogenic
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Herbrand's theorem for towers of discrete valuation rings

Let `A ⊆ C ⊆ B` be discrete valuation rings, finite over `A`, with perfect residue fields.
-/

open IsDiscreteValuationRing IsLocalRing Ideal

namespace ComplementaryLemmas.UpperNumbering

section Index

variable {B C H : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [CommRing C]
  [IsDomain C] [IsDiscreteValuationRing C] [Algebra C B] [Module.Finite C B] [FaithfulSMul C B]
  [Group H] [Finite H] [MulSemiringAction H B] [IsGaloisGroup H C B] [PerfectField (ResidueField C)]

variable (B H) in
/-- The valuation of a discrete valuation ring on the invariants of a finite group is multiplied by
the order of the inertia group. -/
theorem addVal_algebraMap (c : C) :
    addVal B (algebraMap C B c) =
      Nat.card (ramificationGroup H (maximalIdeal B) 0) * addVal C c := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible C
  obtain ⟨π, hπ⟩ := exists_irreducible B
  have hinj := FaithfulSMul.algebraMap_injective C B
  have hp : PerfectField (maximalIdeal C).ResidueField := PerfectField.of_ringEquiv
    (K := ResidueField C) (.ofBijective _ (bijective_algebraMap_quotient_residueField _))
  obtain ⟨e, he⟩ := associated_pow_irreducible
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective C B)).2 hϖ.ne_zero) hπ
  have hcard : Nat.card (ramificationGroup H (maximalIdeal B) 0) = e := by
    have hmap : (maximalIdeal C).map (algebraMap C B) = maximalIdeal B ^ e := by
      rw [hϖ.maximalIdeal_eq, map_span, Set.image_singleton, hπ.maximalIdeal_eq, span_singleton_pow,
        span_singleton_eq_span_singleton]
      exact he
    calc Nat.card (ramificationGroup H (maximalIdeal B) 0)
        = Nat.card ((maximalIdeal B).inertia H) := by
          rw [ramificationGroup, zero_add, Int.toNat_one, pow_one]
      _ = ramificationIdx' (maximalIdeal C) (maximalIdeal B) := by
        rw [card_inertia_eq_ramificationIdxIn (G := H) (maximalIdeal C) (maximalIdeal B),
          ramificationIdxIn_eq_ramificationIdx (maximalIdeal C) (maximalIdeal B) H,
          ramificationIdx'_eq_ramificationIdx _ _ (IsDiscreteValuationRing.not_a_field C)]
      _ = e := by
        refine ramificationIdx'_spec hmap.le fun h => ?_
        rw [hmap, hπ.maximalIdeal_eq, span_singleton_pow, span_singleton_pow,
          span_singleton_le_span_singleton, ← addVal_le_iff_dvd, hπ.addVal_pow, hπ.addVal_pow,
          Nat.cast_le] at h
        exact absurd h (Nat.not_succ_le_self e)
  rw [hcard]
  rcases eq_or_ne c 0 with rfl | hc
  · have he0 : (e : ℕ∞) ≠ 0 := Nat.cast_ne_zero.2 (hcard ▸ Nat.card_pos.ne')
    rw [map_zero, addVal_zero, addVal_zero, ENat.mul_top he0]
  · obtain ⟨n, hn⟩ := associated_pow_irreducible hc hϖ
    rw [(addVal_eq_iff_associated _ _).2 hn, hϖ.addVal_pow,
      (addVal_eq_iff_associated _ _).2 (hn.map (algebraMap C B)), map_pow, addVal_pow,
      (addVal_eq_iff_associated _ _).2 he, hπ.addVal_pow, nsmul_eq_mul, mul_comm]

end Index

/-- **Herbrand's theorem** for a tower `A ⊆ C ⊆ B` of discrete valuation rings, finite over `A`,
with perfect residue fields: the upper ramification groups of `G` on `B` are mapped into those of
the quotient that acts on `C`. -/
theorem map_mem_upperRamificationGroup_of_tower {A B C G G' : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [PerfectField (ResidueField A)] [CommRing B] [IsDomain B]
    [IsDiscreteValuationRing B] [CommRing C] [IsDomain C] [IsDiscreteValuationRing C] [Algebra A B]
    [Algebra A C] [Algebra C B] [Module.Finite A B] [Module.Finite A C] [Module.Finite C B]
    [FaithfulSMul A B] [FaithfulSMul A C] [FaithfulSMul C B] [Group G] [Finite G] [Group G']
    [Finite G'] [MulSemiringAction G B] [MulSemiringAction G' C] [FaithfulSMul G B]
    [SMulCommClass G A B] [SMulCommClass G' A C] {f : G →* G'} [IsGaloisGroup f.ker C B]
    (hf : Function.Surjective f)
    (hcomp : ∀ (σ : G) (c : C), σ • algebraMap C B c = algebraMap C B (f σ • c)) {v : ℝ} {σ : G}
    (hσ : σ ∈ upperRamificationGroup G (maximalIdeal B) v) :
    f σ ∈ upperRamificationGroup G' (maximalIdeal C) v := by
  cases nonempty_fintype f.ker
  have : PerfectField (ResidueField C) := Algebra.IsAlgebraic.perfectField (ResidueField A)
  obtain ⟨x, hx⟩ := exists_adjoin_eq_top (A := A) (B := B)
    (map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field A))
  obtain ⟨y, hy⟩ := exists_adjoin_eq_top (A := A) (B := C)
    (map_ne_bot_of_ne_bot (IsDiscreteValuationRing.not_a_field A))
  exact map_mem_upperRamificationGroup hf
    (mul_artinFun_eq_sum f hcomp hx hy (addVal_algebraMap B f.ker)) hσ

end ComplementaryLemmas.UpperNumbering
