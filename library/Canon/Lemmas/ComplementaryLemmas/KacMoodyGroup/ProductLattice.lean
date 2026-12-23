import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Dual
import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Support

/-!
# Products of highest weight and lowest weight lattices

The tensor product of a highest weight lattice and of a lowest weight lattice over the extended root
datum is an integrable lattice over the root datum.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas.KacMoodyGroup

open IntegrableLattice IntegralKacMoody

variable {I X : Type*} [Finite I] [DecidableEq I] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {D : KacMoodyRootDatum I X}

section Row

variable {L : IntegrableLattice D}
  (h : ∀ i t, {b | linearCombination ℤ (side i) (L.degree b) = t}.Finite)

/-- The divided powers do not change the coefficients of the other simple roots. -/
lemma side_degree_eq {s : ℤˣ} {i : I} {n : ℕ} {b b' : L.basis}
    (h : L.divPow s i n (single b 1) b' ≠ 0) :
    linearCombination ℤ (side i) (L.degree b) = linearCombination ℤ (side i) (L.degree b') := by
  rw [L.degree_of_ne_zero s i n b b' h, map_add, linearCombination_single, side, if_pos rfl,
    smul_zero, add_zero]

include h

/-- The divided powers have finitely many nonzero matrix entries in each row. -/
lemma finite_row_divPow (s : ℤˣ) (i : I) (n : ℕ) (b' : L.basis) :
    {b | L.divPow s i n (single b 1) b' ≠ 0}.Finite :=
  (h i _).subset fun _ hb ↦ side_degree_eq hb

/-- The matrix entries of the divided powers in one row are zero for all large divided powers. -/
lemma exists_row_eq_zero (s : ℤˣ) (i : I) (b' : L.basis) :
    ∃ N, ∀ n ≥ N, ∀ b, L.divPow s i n (single b 1) b' = 0 := by
  choose N hN using L.exists_divPow_eq_zero s i
  obtain ⟨K, hK⟩ := ((h i (linearCombination ℤ (side i) (L.degree b'))).image N).bddAbove
  refine ⟨K, fun n hn b ↦ by_contra fun hb ↦ hb ?_⟩
  rw [hN b n ((hK ⟨b, side_degree_eq hb, rfl⟩).trans hn), coe_zero, Pi.zero_apply]

end Row

section Lattice

variable {l l' : I → ℤ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, 0 ≤ l' i)

section Side

variable {y z : X} (hy : ∀ i, D.coroot i y = l i) (hz : ∀ i, D.coroot i z = (-l') i)

/-- The basis vectors of a highest weight lattice with given coefficients of the other roots. -/
lemma finite_side_highLattice (i : I) (t : ℤ) :
    {b | linearCombination ℤ (side i) ((highLattice hl hy).degree b) = t}.Finite :=
  (finite_side_le hl hy i t).subset fun _ hb ↦ hb.ge

/-- The basis vectors of a lowest weight lattice with bounded coefficients of the other roots. -/
lemma finite_side_le_lowLattice (i : I) (t : ℤ) :
    {b | linearCombination ℤ (side i) ((lowLattice hl' hz).degree b) ≤ t}.Finite := by
  refine (finite_side_le hl' (y := -z) (fun i ↦ by rw [map_neg, hz, Pi.neg_apply, neg_neg]) i
    (-t)).subset fun b hb ↦ ?_
  have h1 : linearCombination ℤ (side i) (-(highestBasis l' D.cartan_isGeneralizedCartan
    hl').degree b) ≤ t := hb
  rw [map_neg] at h1
  exact neg_le.1 h1

/-- The basis vectors of a lowest weight lattice of bounded height. -/
lemma finite_height_le_lowLattice (t : ℤ) :
    {b | height ((lowLattice hl' hz).degree b) ≤ t}.Finite := by
  refine (finite_height_le l' D.cartan_isGeneralizedCartan hl' (-t)).subset fun b hb ↦ ?_
  have h1 : height (-(highestBasis l' D.cartan_isGeneralizedCartan hl').degree b) ≤ t := hb
  rw [map_neg] at h1
  exact neg_le.1 h1

end Side

variable {y z : X × ℤ} (hy : ∀ i, (extend D).coroot i y = l i)
  (hz : ∀ i, (extend D).coroot i z = (-l') i) {x : X} (h : y + z = (x, 0))

omit [DecidableEq I] in
include hy hz h in
/-- The weight of the product of a highest and a lowest weight vector. -/
lemma coroot_eq_of_add_eq (i : I) : D.coroot i x = (l + -l') i := by
  rw [Pi.add_apply, ← hy, ← hz, ← map_add, h]
  exact (add_zero _).symm

/-- The tensor product of a highest weight lattice and of a lowest weight lattice. -/
def productLattice : IntegrableLattice D :=
  ((highestBasis l D.cartan_isGeneralizedCartan hl).tensor
    (highestBasis l' D.cartan_isGeneralizedCartan hl').swap).toIntegrableLattice
      (coroot_eq_of_add_eq hy hz h)

/-- The basis vectors of the tensor product. -/
def pairEquiv : (highLattice (D := extend D) hl hy).basis ×
    (lowLattice (D := extend D) hl' hz).basis ≃ (productLattice hl hl' hy hz h).basis :=
  Equiv.refl _

/-- The matrix entries of the divided powers on the tensor product. -/
lemma divPow_productLattice (s : ℤˣ) (i : I) (n : ℕ) (p q) :
    (productLattice hl hl' hy hz h).divPow s i n (single (pairEquiv hl hl' hy hz h p) 1)
        (pairEquiv hl hl' hy hz h q) =
      ∑ r ∈ Finset.antidiagonal n,
        (highLattice (D := extend D) hl hy).divPow s i r.1 (single p.1 1) q.1 *
          (lowLattice (D := extend D) hl' hz).divPow s i r.2 (single p.2 1) q.2 :=
  tensor_divPow_apply _ _ hy hz (coroot_eq_of_add_eq hy hz h) s i n p q

/-- The matrix entries of the tensor product are the products of the entries of the factors. -/
lemma rep_productLattice {g' : (extend D).MinimalKacMoodyGroup ℚ} {g : D.MinimalKacMoodyGroup ℚ}
    (hg : Lifts g' g) (p q) :
    MinimalKacMoody.rep ℚ (productLattice hl hl' hy hz h) g
        (single (pairEquiv hl hl' hy hz h p) 1) (pairEquiv hl hl' hy hz h q) =
      MinimalKacMoody.rep ℚ (highLattice (D := extend D) hl hy) g' (single p.1 1) q.1 *
        MinimalKacMoody.rep ℚ (lowLattice (D := extend D) hl' hz) g' (single p.2 1) q.2 :=
  rep_tensor _ _ hy hz (coroot_eq_of_add_eq hy hz h) h hg p q

/-- The divided powers on the tensor product have finitely many nonzero entries in each row. -/
lemma finite_row_productLattice (s : ℤˣ) (i : I) (n : ℕ) (b') :
    {b | (productLattice hl hl' hy hz h).divPow s i n (single b 1) b' ≠ 0}.Finite := by
  obtain ⟨q, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b'
  refine (((Finset.antidiagonal n).finite_toSet.biUnion fun r _ ↦
    (finite_row_divPow (finite_side_highLattice (D := extend D) hl hy) s i r.1 q.1).prod
      (finite_row_divPow (fun i t ↦ (finite_side_le_lowLattice (D := extend D) hl' hz i t).subset
        fun _ hb ↦ hb.le) s i r.2 q.2)).image (pairEquiv hl hl' hy hz h)).subset fun b hb ↦ ?_
  obtain ⟨p, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b
  rw [Set.mem_ofPred_eq, divPow_productLattice] at hb
  obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨p, Set.mem_biUnion (x := r) hr ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩, rfl⟩

/-- The entries of the divided powers on the tensor product in one row are zero for all large
divided powers. -/
lemma exists_row_productLattice_eq_zero (s : ℤˣ) (i : I) (b') :
    ∃ N, ∀ n ≥ N, ∀ b, (productLattice hl hl' hy hz h).divPow s i n (single b 1) b' = 0 := by
  obtain ⟨q, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b'
  obtain ⟨N, hN⟩ := exists_row_eq_zero (finite_side_highLattice (D := extend D) hl hy) s i q.1
  obtain ⟨N', hN'⟩ := exists_row_eq_zero (fun i t ↦ (finite_side_le_lowLattice (D := extend D) hl'
    hz i t).subset fun _ hb ↦ hb.le) s i q.2
  refine ⟨N + N', fun n hn b ↦ ?_⟩
  obtain ⟨p, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b
  rw [divPow_productLattice]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr' := Finset.mem_antidiagonal.1 hr
  rcases le_or_gt N r.1 with h1 | h1
  · rw [hN _ h1, zero_mul]
  · rw [hN' _ (by omega), mul_zero]

/-- Only finitely many basis vectors of the tensor product lie between two given basis vectors. -/
lemma finite_between (w w' : List I) (b b') :
    {c | (∃ g ∈ schubertPiece D w', MinimalKacMoody.rep ℚ (productLattice hl hl' hy hz h) g
        (single b 1) c ≠ 0) ∧ ∃ g ∈ schubertPiece D w,
      MinimalKacMoody.rep ℚ (productLattice hl hl' hy hz h) g (single c 1) b' ≠ 0}.Finite := by
  obtain ⟨p, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b
  obtain ⟨q, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective b'
  refine (((finite_row (highLattice (D := extend D) hl hy)
    (finite_height_le l D.cartan_isGeneralizedCartan hl) (finite_side_le hl hy) w' p.1).prod
      (finite_column (lowLattice (D := extend D) hl' hz) (finite_height_le_lowLattice hl' hz)
        (finite_side_le_lowLattice hl' hz) w q.2)).image (pairEquiv hl hl' hy hz h)).subset ?_
  rintro c ⟨⟨g, hg, hgc⟩, g', hg', hgc'⟩
  obtain ⟨r, rfl⟩ := (pairEquiv hl hl' hy hz h).surjective c
  obtain ⟨g₁, hg₁, hg₁'⟩ := exists_lifts_schubertPiece hg
  obtain ⟨g₂, hg₂, hg₂'⟩ := exists_lifts_schubertPiece hg'
  rw [rep_productLattice _ _ _ _ _ hg₁'] at hgc
  rw [rep_productLattice _ _ _ _ _ hg₂'] at hgc'
  exact ⟨r, ⟨⟨g₁, hg₁, left_ne_zero_of_mul hgc⟩, g₂, hg₂, right_ne_zero_of_mul hgc'⟩, rfl⟩

end Lattice

end ComplementaryLemmas.KacMoodyGroup
