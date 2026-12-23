/-
The infinitesimal pure braid relations in the lower central series of the pure braid group.
-/
import Canon.Lemmas.Braid.Magnus.Canonical
import Canon.Lemmas.Braid.MarkedWord.LowerCentral
import Canon.Lemmas.GroupTheory.LowerCentralBracket

/-!
# The lower central series of the pure braid group and horizontal chord diagrams

The generators `A i j` of the pure braid group satisfy the infinitesimal pure braid relations
modulo the term `2` of the lower central series (numbered from `0`), and the term of degree
`k + 1` of the Magnus expansion is additive on the term `k`, vanishes on the term `k + 1` and
turns commutators into brackets of chord diagrams.

## Main results

* `Braid.commutator_A_mem_lowerCentralSeries_of_disjoint`,
  `Braid.commutator_A_mul_mem_lowerCentralSeries`: the two families of relations.
* `Braid.leading_mul`, `Braid.leading_single_commutator`: products and commutators.
-/

open scoped commutatorElement

namespace Braid

open BraidGroup Combing ChordDiagram GroupAlgebra MonoidAlgebra GradedCompletion

variable {n : ℕ}

/-- The braid `A s t` as an element of the pure braid group. -/
def pureA (s t : Fin n) : ↥(PureBraidGroup n) :=
  ⟨PureBraidGroup.A s t, PureBraidGroup.A_mem s t⟩

/-- The braids `A s t` generate the pure braid group as a group in its own right. -/
theorem closure_pureA (n : ℕ) :
    Subgroup.closure {x | ∃ s t : Fin n, s < t ∧ x = pureA s t} = ⊤ := by
  refine Subgroup.map_injective (PureBraidGroup n).subtype_injective ?_
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  refine (congrArg _ (Set.ext fun x => ?_)).trans (PureBraidGroup.closure_A_of_lt n)
  constructor
  · rintro ⟨_, ⟨s, t, h, rfl⟩, rfl⟩
    exact ⟨s, t, h, rfl⟩
  · rintro ⟨s, t, h, rfl⟩
    exact ⟨pureA s t, ⟨s, t, h, rfl⟩, rfl⟩

/-- Generators with four distinct strands commute modulo the term `2` of the lower central
series of the pure braid group. -/
theorem commutator_A_mem_lowerCentralSeries_of_disjoint {i j l m : Fin n} (hij : i ≠ j)
    (hlm : l ≠ m) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    ⁅pureA i j, pureA l m⁆ ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries 2 := by
  have h : 3 < n := by
    have := Finset.card_le_univ ({i, j, l, m} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [hij, hil, him]),
      Finset.card_insert_of_notMem (by simp [hjl, hjm]),
      Finset.card_insert_of_notMem (by simp [hlm]), Finset.card_singleton,
      Fintype.card_fin] at this
    omega
  obtain ⟨β, h0, h1, h2, h3⟩ := exists_toPerm_eq_four hij hil him hjl hjm hlm h
  obtain ⟨q, hq, e⟩ := exists_conj_A β (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  obtain ⟨p, hp, e'⟩ := exists_conj_A β (⟨2, by omega⟩ : Fin n) ⟨3, h⟩
  rw [h0, h1] at e
  rw [h2, h3] at e'
  refine Subgroup.commutator_mem_lowerCentralSeries_two_of_commute_conj
    (q := ⟨q, hq⟩) (p := ⟨p, hp⟩) (Subtype.ext ?_)
  change q * PureBraidGroup.A i j * q⁻¹ * (p * PureBraidGroup.A l m * p⁻¹) =
    p * PureBraidGroup.A l m * p⁻¹ * (q * PureBraidGroup.A i j * q⁻¹)
  rw [← e, ← e', conj_mul, conj_mul, (commute_A_zero_one_two_three (n := n) h).eq]

/-- The four-term relation modulo the term `2` of the lower central series of the pure braid
group. -/
theorem commutator_A_mul_mem_lowerCentralSeries {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l)
    (hjl : j ≠ l) :
    ⁅pureA i j, pureA i l * pureA j l⁆ ∈
      (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries 2 := by
  have h : 2 < n := by
    have := Finset.card_le_univ ({i, j, l} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [hij, hil]),
      Finset.card_insert_of_notMem (by simp [hjl]), Finset.card_singleton,
      Fintype.card_fin] at this
    omega
  obtain ⟨β, h0, h1, h2⟩ := exists_toPerm_eq_three hij hil hjl h
  obtain ⟨q, hq, e⟩ := exists_conj_A β (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  obtain ⟨p, hp, e'⟩ := exists_conj_A β (⟨0, by omega⟩ : Fin n) ⟨2, h⟩
  obtain ⟨r, hr, e''⟩ := exists_conj_A β (⟨1, by omega⟩ : Fin n) ⟨2, h⟩
  rw [h0, h1] at e
  rw [h0, h2] at e'
  rw [h1, h2] at e''
  set π := QuotientGroup.mk' ((⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries 2)
  have hc : Commute ((⟨q, hq⟩ : ↥(PureBraidGroup n)) * pureA i j * (⟨q, hq⟩)⁻¹)
      ((⟨p, hp⟩ : ↥(PureBraidGroup n)) * pureA i l * (⟨p, hp⟩)⁻¹ *
        ((⟨r, hr⟩ : ↥(PureBraidGroup n)) * pureA j l * (⟨r, hr⟩)⁻¹)) := by
    refine Subtype.ext ?_
    change q * PureBraidGroup.A i j * q⁻¹ *
        (p * PureBraidGroup.A i l * p⁻¹ * (r * PureBraidGroup.A j l * r⁻¹)) =
      p * PureBraidGroup.A i l * p⁻¹ * (r * PureBraidGroup.A j l * r⁻¹) *
        (q * PureBraidGroup.A i j * q⁻¹)
    rw [← e, ← e', ← e'']
    simp only [conj_mul]
    rw [(commute_A_zero_one (n := n) h).eq]
  -- modulo the term `2` the commutator is multiplicative and blind to conjugation
  have hmul : ∀ a b c : ↥(PureBraidGroup n), π ⁅a, b * c⁆ = π ⁅a, b⁆ * π ⁅a, c⁆ := by
    intro a b c
    have e0 : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅⁅a, c⁆, b⁆⁻¹ * ⁅a, c⁆ := by
      simp only [commutatorElement_def]; group
    have h0 : π ⁅⁅a, c⁆, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_mem_commutator
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top c))
        (Subgroup.mem_top b))
    rw [e0, map_mul, map_mul, map_inv, h0, inv_one, mul_one]
  have hblind : ∀ u v x y : ↥(PureBraidGroup n),
      π ⁅u * x * u⁻¹, v * y * v⁻¹⁆ = π ⁅x, y⁆ := fun u v x y => by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Subgroup.commutator_conj_div_mem_lowerCentralSeries u v x y)
  refine (QuotientGroup.eq_one_iff _).mp ?_
  change π _ = 1
  rw [hmul, ← hblind ⟨q, hq⟩ ⟨p, hp⟩ (pureA i j) (pureA i l),
    ← hblind ⟨q, hq⟩ ⟨r, hr⟩ (pureA i j) (pureA j l), ← hmul,
    commutatorElement_eq_one_iff_mul_comm.mpr hc.eq, map_one]

variable (k : Type*) [CommRing k]

/-- The leading term of a product is the product of the leading terms. -/
theorem leading_mul {a b : ℕ} {x y : MonoidAlgebra k ↥(PureBraidGroup n)}
    (hx : x ∈ augPow k ↥(PureBraidGroup n) a) (hy : y ∈ augPow k ↥(PureBraidGroup n) b) :
    leading k n (a + b) (x * y) = leading k n a x * leading k n b y := by
  have key : ∀ {d : ℕ} {z : MonoidAlgebra k ↥(PureBraidGroup n)}
      (hz : z ∈ augPow k ↥(PureBraidGroup n) d),
      cls k ↥(PureBraidGroup n) d ⟨z, hz⟩ = canonical k n (leading k n d z) := by
    intro d z hz
    obtain ⟨D, hD, e⟩ : cls k ↥(PureBraidGroup n) d ⟨z, hz⟩ ∈
        Submodule.map (canonical k n).toLinearMap (HorizontalAlgebra.gradedPart k n d) := by
      rw [map_canonical_gradedPart]
      exact ⟨_, rfl⟩
    have h2 := grLeading_canonical (k := k) hD
    rw [show canonical k n D = cls k ↥(PureBraidGroup n) d ⟨z, hz⟩ from e, grLeading_cls] at h2
    rw [← e, h2]
    rfl
  have h := key (mul_mem_augPow_add hx hy)
  rw [← cls_mul_cls ⟨x, hx⟩ ⟨y, hy⟩, key hx, key hy, ← map_mul] at h
  have h2 := congrArg (grLeading k n (a + b)) h
  rwa [grLeading_canonical (SetLike.mul_mem_graded (leading_mem n a x) (leading_mem n b y)),
    grLeading_canonical (leading_mem n (a + b) (x * y)), eq_comm] at h2

/-- The leading term of a generator `A s t - 1` is its chord. -/
theorem leading_single_pureA_sub_one {s t : Fin n} (h : s ≠ t) :
    leading k n 1 (single (pureA s t) (1 : k) - 1) = HorizontalAlgebra.chord k s t h := by
  have hm : single (pureA s t) (1 : k) - 1 ∈ augPow k ↥(PureBraidGroup n) 1 := by
    rw [augPow_one]
    exact single_sub_one_mem _
  have e : cls k ↥(PureBraidGroup n) 1 ⟨_, hm⟩ =
      canonical k n (HorizontalAlgebra.chord k s t h) := (canonical_chord s t h).symm
  have h2 := congrArg (grLeading k n 1) e
  rwa [grLeading_cls, grLeading_canonical (HorizontalAlgebra.chord_mem_gradedPart_one s t h)]
    at h2

variable {k} {a b : ℕ} {g h : ↥(PureBraidGroup n)}

/-- On a term of the lower central series the leading term in the next degree is additive. -/
theorem leading_single_mul
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a) :
    leading k n (a + 1) (single (g * h) (1 : k) - 1) =
      leading k n (a + 1) (single g (1 : k) - 1) + leading k n (a + 1) (single h (1 : k) - 1) := by
  have hg' := single_sub_one_mem_augPow_of_mem_lowerCentralSeries (k := k) hg
  have hh' := single_sub_one_mem_augPow_of_mem_lowerCentralSeries (k := k) hh
  have e : single (g * h) (1 : k) - 1 = (single g (1 : k) - 1) * (single h (1 : k) - 1) +
      (single g (1 : k) - 1) + (single h (1 : k) - 1) := by
    simp only [sub_mul, mul_sub, single_mul_single, mul_one, one_mul]
    abel
  rw [e, map_add, map_add, leading_eq_zero (augPow_antitone _ _ (by omega)
    (mul_mem_augPow_add hg' hh')), zero_add]

/-- The leading term of a commutator is the bracket of the leading terms. -/
theorem leading_single_commutator
    (hg : g ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries a)
    (hh : h ∈ (⊤ : Subgroup ↥(PureBraidGroup n)).lowerCentralSeries b) :
    leading k n (a + 1 + (b + 1)) (single ⁅g, h⁆ (1 : k) - 1) =
      leading k n (a + 1) (single g (1 : k) - 1) * leading k n (b + 1) (single h (1 : k) - 1) -
        leading k n (b + 1) (single h (1 : k) - 1) * leading k n (a + 1) (single g (1 : k) - 1) := by
  have hg' := single_sub_one_mem_augPow_of_mem_lowerCentralSeries (k := k) hg
  have hh' := single_sub_one_mem_augPow_of_mem_lowerCentralSeries (k := k) hh
  set u := single g (1 : k) - 1
  set v := single h (1 : k) - 1
  have huv : u * v ∈ augPow k _ (a + 1 + (b + 1)) := mul_mem_augPow_add hg' hh'
  have hvu : v * u ∈ augPow k _ (a + 1 + (b + 1)) := by
    rw [show a + 1 + (b + 1) = b + 1 + (a + 1) by omega]
    exact mul_mem_augPow_add hh' hg'
  have h1 : single (g⁻¹ * h⁻¹) (1 : k) - 1 ∈ augPow k _ 1 := by
    rw [augPow_one]
    exact single_sub_one_mem _
  have e : (u * v - v * u) * single (g⁻¹ * h⁻¹) (1 : k) =
      (u * v - v * u) * (single (g⁻¹ * h⁻¹) (1 : k) - 1) + (u * v - v * u) := by
    rw [mul_sub (u * v - v * u), mul_one, sub_add_cancel]
  rw [single_commutator_sub_one, e, map_add,
    leading_eq_zero (mul_mem_augPow_add (sub_mem huv hvu) h1), zero_add, map_sub,
    leading_mul k hg' hh']
  congr 1
  rw [show a + 1 + (b + 1) = b + 1 + (a + 1) by omega, leading_mul k hh' hg']

end Braid
