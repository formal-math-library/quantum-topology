/-
The Maslov component of sequences of sets of Reeb chords, and how it changes at degenerations.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.BorderedFloer.StrandsAlgebra

/-!
# Linking and the Maslov component of chord sequences

The linking of two sets of chords depends only on their multiplicities.  So the Maslov component
of a sequence is additive up to linking when sequences are concatenated, and replacing one set by
one of the same multiplicity, or two neighbours by one of their total multiplicity, changes it
by a quantity that only involves the sets replaced.  For two strand diagrams that meet, this
quantity is twice the loss of inversions in the composite.

## Main results

* `BorderedFloer.ChordIota.twiceLink_comm`: linking is antisymmetric.
* `BorderedFloer.ChordIota.twiceIotaSequence_append`: the sequence of a two-story building.
* `BorderedFloer.ChordIota.twiceIotaSequence_replace`: one level changed (join, shuffle).
* `BorderedFloer.ChordIota.twiceIotaSequence_collide`: two neighbouring levels become one.
* `BorderedFloer.ChordIota.twiceIota_moving`: the component from the inversions.
* `BorderedFloer.ChordIota.twiceIota_comp`: the component of a composite.
* `BorderedFloer.ChordIota.twiceIota_comp_eq_iff`: it adds exactly for composable diagrams.
-/

namespace BorderedFloer.ChordIota

open Finset

variable {n : ℕ}

/-- Twice the multiplicity of a point in a set of chords. -/
def mult (ρ : Finset (Fin n × Fin n)) (p : Fin n) : ℤ :=
  ∑ c ∈ ρ, twiceMultiplicity c p

/-- Linking pairs the boundary of the first set with the multiplicity of the second. -/
theorem twiceLink_eq_sum (ρ σ : Finset (Fin n × Fin n)) :
    twiceLink ρ σ = ∑ a ∈ ρ, (mult σ a.2 - mult σ a.1) := by
  simp [twiceLink, mult, Finset.sum_sub_distrib]

/-- Two chords link each other with opposite signs. -/
theorem twiceMultiplicity_antisymm {a b : Fin n × Fin n} (ha : a.1 < a.2) (hb : b.1 < b.2) :
    twiceMultiplicity b a.2 - twiceMultiplicity b a.1 =
      -(twiceMultiplicity a b.2 - twiceMultiplicity a b.1) := by
  rcases a with ⟨⟨a, _⟩, ⟨a', _⟩⟩
  rcases b with ⟨⟨b, _⟩, ⟨b', _⟩⟩
  simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff] at *
  grind

/-- Linking of sets of chords that go up is antisymmetric. -/
theorem twiceLink_comm {ρ σ : Finset (Fin n × Fin n)} (hρ : ∀ a ∈ ρ, a.1 < a.2)
    (hσ : ∀ b ∈ σ, b.1 < b.2) : twiceLink σ ρ = -twiceLink ρ σ := by
  rw [twiceLink, twiceLink, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b hb => twiceMultiplicity_antisymm (hσ b hb) (hρ a ha)

/-- Linking depends on the second set only through its multiplicities. -/
theorem twiceLink_congr_right (ρ : Finset (Fin n × Fin n)) {σ σ' : Finset (Fin n × Fin n)}
    (h : mult σ = mult σ') : twiceLink ρ σ = twiceLink ρ σ' := by
  simp [twiceLink_eq_sum, h]

/-- Linking depends on the first set only through its multiplicities. -/
theorem twiceLink_congr_left {ρ ρ' σ : Finset (Fin n × Fin n)} (hρ : ∀ a ∈ ρ, a.1 < a.2)
    (hρ' : ∀ a ∈ ρ', a.1 < a.2) (hσ : ∀ b ∈ σ, b.1 < b.2) (h : mult ρ = mult ρ') :
    twiceLink ρ σ = twiceLink ρ' σ := by
  rw [twiceLink_comm hσ hρ, twiceLink_comm hσ hρ', twiceLink_congr_right σ h]

/-- Linking is additive when the multiplicities of the second set add. -/
theorem twiceLink_add_right (ρ : Finset (Fin n × Fin n)) {σ σ₁ σ₂ : Finset (Fin n × Fin n)}
    (h : mult σ = mult σ₁ + mult σ₂) :
    twiceLink ρ σ = twiceLink ρ σ₁ + twiceLink ρ σ₂ := by
  simp only [twiceLink_eq_sum, h, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- Linking is additive when the multiplicities of the first set add. -/
theorem twiceLink_add_left {ρ ρ₁ ρ₂ σ : Finset (Fin n × Fin n)} (hρ : ∀ a ∈ ρ, a.1 < a.2)
    (hρ₁ : ∀ a ∈ ρ₁, a.1 < a.2) (hρ₂ : ∀ a ∈ ρ₂, a.1 < a.2) (hσ : ∀ b ∈ σ, b.1 < b.2)
    (h : mult ρ = mult ρ₁ + mult ρ₂) :
    twiceLink ρ σ = twiceLink ρ₁ σ + twiceLink ρ₂ σ := by
  rw [twiceLink_comm hσ hρ, twiceLink_comm hσ hρ₁, twiceLink_comm hσ hρ₂,
    twiceLink_add_right σ h]
  ring

/-- The component of a concatenation: the two components and all linkings between the parts. -/
theorem twiceIotaSequence_append (l l' : List (Finset (Fin n × Fin n))) :
    twiceIotaSequence (l ++ l') = twiceIotaSequence l + twiceIotaSequence l' +
      (l.map fun ρ => (l'.map (twiceLink ρ)).sum).sum := by
  induction l with
  | nil => simp [twiceIotaSequence]
  | cons ρ l ih =>
    simp only [List.cons_append, twiceIotaSequence, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, ih]
    ring

/-- Changing one level for a set of the same multiplicity changes the component of the sequence
by the change of the component of that level. -/
theorem twiceIotaSequence_replace {l r : List (Finset (Fin n × Fin n))}
    {ρ τ : Finset (Fin n × Fin n)} (hr : ∀ σ ∈ r, ∀ b ∈ σ, b.1 < b.2)
    (hρ : ∀ a ∈ ρ, a.1 < a.2) (hτ : ∀ a ∈ τ, a.1 < a.2) (h : mult τ = mult ρ) :
    twiceIotaSequence (l ++ τ :: r) =
      twiceIotaSequence (l ++ ρ :: r) + (twiceIota τ - twiceIota ρ) := by
  have hmap : r.map (twiceLink τ) = r.map (twiceLink ρ) :=
    List.map_congr_left fun σ hσ => twiceLink_congr_left hτ hρ (hr σ hσ) h
  have hleft : ∀ σ : Finset (Fin n × Fin n), twiceLink σ τ = twiceLink σ ρ := fun σ =>
    twiceLink_congr_right σ h
  simp only [twiceIotaSequence_append, twiceIotaSequence, List.map_cons, List.sum_cons, hmap,
    hleft]
  ring

/-- Replacing two neighbouring levels by a set of their total multiplicity changes the component
by what the new set has beyond the two and their linking. -/
theorem twiceIotaSequence_collide {l r : List (Finset (Fin n × Fin n))}
    {ρ σ τ : Finset (Fin n × Fin n)} (hr : ∀ κ ∈ r, ∀ b ∈ κ, b.1 < b.2)
    (hρ : ∀ a ∈ ρ, a.1 < a.2) (hσ : ∀ a ∈ σ, a.1 < a.2) (hτ : ∀ a ∈ τ, a.1 < a.2)
    (h : mult τ = mult ρ + mult σ) :
    twiceIotaSequence (l ++ τ :: r) = twiceIotaSequence (l ++ ρ :: σ :: r) +
      (twiceIota τ - twiceIota ρ - twiceIota σ - twiceLink ρ σ) := by
  have hmap : (r.map (twiceLink τ)).sum =
      (r.map (twiceLink ρ)).sum + (r.map (twiceLink σ)).sum := by
    rw [← List.sum_map_add, List.map_congr_left fun κ hκ =>
      twiceLink_add_left hτ hρ hσ (hr κ hκ) h]
  have hleft : ∀ κ : Finset (Fin n × Fin n), twiceLink κ τ = twiceLink κ ρ + twiceLink κ σ :=
    fun κ => twiceLink_add_right κ h
  simp only [twiceIotaSequence_append, twiceIotaSequence, List.map_cons, List.sum_cons, hmap,
    hleft, List.sum_map_add]
  ring

/-- A chord cut at an inner point has the multiplicities of its two halves. -/
theorem twiceMultiplicity_split {a b c : Fin n} (hab : a < b) (hbc : b < c) (p : Fin n) :
    twiceMultiplicity (a, c) p = twiceMultiplicity (a, b) p + twiceMultiplicity (b, c) p := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩; rcases c with ⟨c, _⟩; rcases p with ⟨p, _⟩
  simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff] at *
  grind

/-- A nested pair and the interleaved pair with the same ends have the same multiplicities. -/
theorem twiceMultiplicity_shuffle {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (p : Fin n) :
    twiceMultiplicity (a, d) p + twiceMultiplicity (b, c) p =
      twiceMultiplicity (a, c) p + twiceMultiplicity (b, d) p := by
  rcases a with ⟨a, _⟩; rcases b with ⟨b, _⟩; rcases c with ⟨c, _⟩; rcases d with ⟨d, _⟩
  rcases p with ⟨p, _⟩
  simp only [twiceMultiplicity, Fin.lt_def, Fin.ext_iff] at *
  grind

/-- The end of the strand at a point, and the point itself where no strand starts. -/
def endOf (f : Strand n) (i : Fin n) : Fin n :=
  (f.1 i).getD i

/-- The end of a strand. -/
theorem endOf_eq {f : Strand n} {i j : Fin n} (h : f.1 i = some j) : endOf f i = j := by
  simp [endOf, h]

/-- Where a strand starts it goes to its end. -/
theorem apply_eq_endOf {f : Strand n} {i : Fin n} (h : i ∈ f.source) :
    f.1 i = some (endOf f i) := by
  obtain ⟨j, hj⟩ := Strand.mem_source.1 h
  rw [endOf_eq hj, hj]

/-- No strand goes down. -/
theorem le_endOf (f : Strand n) (i : Fin n) : i ≤ endOf f i := by
  rcases h : f.1 i with _ | j
  · simp [endOf, h]
  · exact endOf_eq h ▸ f.le h

/-- Two strands have different ends. -/
theorem endOf_injOn (f : Strand n) : Set.InjOn (endOf f) f.source := fun _ hi _ hi' h =>
  f.inj (apply_eq_endOf hi) (h ▸ apply_eq_endOf hi')

/-- The target is made of the ends. -/
theorem image_endOf (f : Strand n) : f.source.image (endOf f) = f.target := by
  ext j
  simp only [Finset.mem_image, Strand.mem_target]
  exact ⟨fun ⟨i, hi, e⟩ => ⟨i, e ▸ apply_eq_endOf hi⟩,
    fun ⟨i, hi⟩ => ⟨i, Strand.mem_source.2 ⟨j, hi⟩, endOf_eq hi⟩⟩

/-- A moving strand goes up. -/
theorem lt_of_mem_moving {f : Strand n} {a : Fin n × Fin n} (h : a ∈ f.moving) : a.1 < a.2 := by
  simp only [Strand.moving, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact lt_of_le_of_ne (f.le h.1) h.2

/-- A sum over the moving strands as a sum over all of them. -/
theorem sum_moving {M : Type*} [AddCommMonoid M] (f : Strand n) (φ : Fin n × Fin n → M) :
    ∑ a ∈ f.moving, φ a =
      ∑ i ∈ f.source, if i = endOf f i then 0 else φ (i, endOf f i) := by
  rw [Finset.sum_congr rfl (fun i (_ : i ∈ f.source) => (ite_not (i = endOf f i) (φ (i, endOf f i)) 0).symm),
    ← Finset.sum_filter]
  refine Finset.sum_nbij' Prod.fst (fun i => (i, endOf f i)) ?_ ?_ ?_ (fun i _ => rfl) ?_
  · intro a ha
    simp only [Strand.moving, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [Finset.mem_filter, Strand.mem_source.2 ⟨a.2, ha.1⟩, endOf_eq ha.1, ha.2]
  · intro i hi
    simp only [Finset.mem_filter] at hi
    simp [Strand.moving, apply_eq_endOf hi.1, hi.2]
  all_goals
    intro a ha
    simp only [Strand.moving, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp [endOf_eq ha.1]

/-- The inversions are the crossing pairs of strands. -/
theorem inv_eq_sum (f : Strand n) :
    (f.inv : ℤ) = ∑ i ∈ f.source, ∑ j ∈ f.source,
      if i < j ∧ endOf f j < endOf f i then 1 else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_one, Strand.inv]
  congr 2
  ext p
  rw [mem_inversions]
  erw [Finset.mem_filter, Finset.mem_product]
  simp only [Strand.mem_source, Strand.value, endOf]
  rcases f.1 p.1 with _ | a <;> rcases f.1 p.2 with _ | b <;>
    simp

/-- Twice `ι` of the moving strands from the inversions of the whole diagram: horizontal strands
do not change it. -/
theorem twiceIota_moving (f : Strand n) :
    twiceIota f.moving = 2 * (f.inv : ℤ) - ∑ i ∈ f.source, mult f.moving i := by
  have hι : twiceIota f.moving = ∑ a ∈ f.moving, ∑ b ∈ f.moving,
      ((if a.1 < b.1 ∧ b.2 < a.2 then 2 else 0) - twiceMultiplicity b a.1) := by
    simp only [twiceIota, Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hinv : (f.inv : ℤ) = ∑ i ∈ f.source, ∑ j ∈ f.source,
      ((if i < j ∧ endOf f j < endOf f i ∧ j ≠ endOf f j then 1 else 0) +
        if i = endOf f i ∧ j < i ∧ i < endOf f j then 1 else 0) := by
    rw [inv_eq_sum]
    simp only [Finset.sum_add_distrib]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = endOf f j
    · rw [← hj]
      simp
    · simp [hj]
  rw [hι, hinv, Finset.mul_sum, sum_moving, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mult, sum_moving, sum_moving, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have := le_endOf f i
  by_cases hii : i = endOf f i
  · rw [if_pos hii]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    have hinj := fun h => endOf_injOn f hi hj h
    have := le_endOf f j
    simp only [twiceMultiplicity]
    split_ifs <;> grind
  · rw [if_neg hii]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hinj := fun h => endOf_injOn f hi hj h
    have := le_endOf f j
    simp only [twiceMultiplicity]
    split_ifs <;> grind

/-- The composite of two strands has their multiplicity. -/
theorem twiceMultiplicity_strand {a b c : Fin n} (hab : a ≤ b) (hbc : b ≤ c) (p : Fin n) :
    (if a = c then 0 else twiceMultiplicity (a, c) p) =
      (if a = b then 0 else twiceMultiplicity (a, b) p) +
        if b = c then 0 else twiceMultiplicity (b, c) p := by
  rcases eq_or_lt_of_le hab with rfl | hab
  · simp
  rcases eq_or_lt_of_le hbc with rfl | hbc
  · simp [hab.ne]
  simp [hab.ne, hbc.ne, (hab.trans hbc).ne, twiceMultiplicity_split hab hbc]

/-- The multiplicities of two diagrams that meet add in their composite. -/
theorem mult_comp {f g : Strand n} (h : f.target = g.source) :
    mult (f.comp g).moving = mult f.moving + mult g.moving := by
  funext p
  simp only [Pi.add_apply, mult, sum_moving]
  rw [(Strand.target_comp h).2, ← h, ← image_endOf, Finset.sum_image (endOf_injOn f),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hm := apply_eq_endOf hi
  have hg : endOf f i ∈ g.source :=
    h ▸ image_endOf f ▸ Finset.mem_image_of_mem _ hi
  have he : endOf (f.comp g) i = endOf g (endOf f i) :=
    endOf_eq (by rw [Strand.comp_apply, hm]; exact apply_eq_endOf hg)
  rw [he]
  exact twiceMultiplicity_strand (le_endOf f i) (le_endOf g _) p

/-- Twice `ι` of a composite is that of the two diagrams with their linking, less twice the loss
of inversions. -/
theorem twiceIota_comp {f g : Strand n} (h : f.target = g.source) :
    twiceIota (f.comp g).moving = twiceIota f.moving + twiceIota g.moving +
      twiceLink f.moving g.moving + 2 * ((f.comp g).inv - (f.inv : ℤ) - g.inv) := by
  have hl : twiceLink f.moving g.moving =
      ∑ j ∈ f.target, mult g.moving j - ∑ i ∈ f.source, mult g.moving i := by
    rw [twiceLink_eq_sum, sum_moving, ← image_endOf, Finset.sum_image (endOf_injOn f),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rw [← hi, sub_self]
    · rfl
  rw [twiceIota_moving, twiceIota_moving, twiceIota_moving, hl, (Strand.target_comp h).2, h]
  simp only [mult_comp h, Pi.add_apply, Finset.sum_add_distrib]
  ring

/-- The component of a composite is at most the sum with the linking. -/
theorem twiceIota_comp_le {f g : Strand n} (h : f.target = g.source) :
    twiceIota (f.comp g).moving ≤
      twiceIota f.moving + twiceIota g.moving + twiceLink f.moving g.moving := by
  have := Strand.inv_comp_le f g
  rw [twiceIota_comp h]
  omega

/-- Equality holds exactly when the two diagrams are composable, without double crossings. -/
theorem twiceIota_comp_eq_iff {f g : Strand n} (h : f.target = g.source) :
    twiceIota (f.comp g).moving =
        twiceIota f.moving + twiceIota g.moving + twiceLink f.moving g.moving ↔
      Strand.Composable f g := by
  rw [twiceIota_comp h, Strand.Composable, and_iff_right h]
  omega

end BorderedFloer.ChordIota
