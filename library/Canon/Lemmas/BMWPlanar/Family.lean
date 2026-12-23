/-
The crossings of the planar algebra BMW satisfy the relations of Birman and Wenzl.
-/
import Canon.Lemmas.BMWPlanar.Identities
import Canon.Lemmas.BMWPlanar.Generation
import Canon.Lemmas.BMW.Generation

/-!
# The crossings of BMW satisfy the relations of Birman and Wenzl

In the planar algebra given by the relations of BMW and the value of a closed string, the
crossings on neighbouring strings — the box `R` placed on the strings `i`, `i + 1` for even `i`
and the box `Q` placed there for odd `i` — are invertible and satisfy the relations of Birman
and Wenzl's presentation, with the cup above the cap as the element `E i`.  The identities on
two, three and four strings are moved to their place among `n` strings by the homomorphism that
puts straight strings beside a tangle; crossings on distant strings commute by an isotopy.

## Main statements

* `PlanarAlgebraB.BMW.exists_algHom_crossing`: the homomorphism from the Birman–Murakami–Wenzl
  algebra to the `n`-th algebra of the planar algebra that takes the generators to the crossings.
* `PlanarAlgebraB.BMW.isFamily_crossing`: the crossings, their inverses and the cups above caps
  of the `n`-th algebra form a family in the sense of `BMWAlgebraB.IsFamily`.
* `PlanarAlgebraB.BMW.exists_algHom_surjective`: the homomorphism is surjective.
-/

namespace BMWAlgebraB

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {B : Type*} [Ring B]
  [Algebra R B]

/-- The image of a family under a homomorphism of algebras is a family. -/
theorem IsFamily.of_algHom {a : Rˣ} {z δ : R} {L : ℕ} {G H E : ℕ → A}
    (hF : IsFamily a z δ L G H E) (f : A →ₐ[R] B) {G' H' E' : ℕ → B}
    (hG : ∀ i, i < L → f (G i) = G' i) (hH : ∀ i, i < L → f (H i) = H' i)
    (hE : ∀ i, i < L → f (E i) = E' i) : IsFamily a z δ L G' H' E' where
  g_mul_h i hi := by
    rw [← hG i hi, ← hH i hi, ← map_mul, hF.g_mul_h i hi, map_one]
  h_mul_g i hi := by
    rw [← hG i hi, ← hH i hi, ← map_mul, hF.h_mul_g i hi, map_one]
  skein i hi := by
    rw [← hG i hi, ← hH i hi, ← hE i hi, ← map_add, hF.skein i hi, map_smul, map_add, map_one]
  g_comm i j h hj := by
    have hi : i < L := by omega
    rw [← hG i hi, ← hG j hj, ← map_mul, ← map_mul, hF.g_comm i j h hj]
  g_e_comm i j h hj := by
    have hi : i < L := by omega
    rw [← hG i hi, ← hE j hj, ← map_mul, ← map_mul, hF.g_e_comm i j h hj]
  e_g_comm i j h hj := by
    have hi : i < L := by omega
    rw [← hE i hi, ← hG j hj, ← map_mul, ← map_mul, hF.e_g_comm i j h hj]
  e_comm i j h hj := by
    have hi : i < L := by omega
    rw [← hE i hi, ← hE j hj, ← map_mul, ← map_mul, hF.e_comm i j h hj]
  braid i hi := by
    have hi' : i < L := by omega
    rw [← hG i hi', ← hG (i + 1) hi, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      hF.braid i hi]
  g_mul_e i hi := by
    rw [← hG i hi, ← hE i hi, ← map_mul, hF.g_mul_e i hi, map_smul]
  e_mul_g i hi := by
    rw [← hG i hi, ← hE i hi, ← map_mul, hF.e_mul_g i hi, map_smul]
  e_mul_e i hi := by
    rw [← hE i hi, ← map_mul, hF.e_mul_e i hi, map_smul]
  e_e_e i j h hi hj := by
    rw [← hE i hi, ← hE j hj, ← map_mul, ← map_mul, hF.e_e_e i j h hi hj]
  g_g_e i j h hi hj := by
    rw [← hG i hi, ← hG j hj, ← hE i hi, ← hE j hj, ← map_mul, ← map_mul, ← map_mul,
      hF.g_g_e i j h hi hj]
  e_g_g i j h hi hj := by
    rw [← hG i hi, ← hG j hj, ← hE i hi, ← hE j hj, ← map_mul, ← map_mul, ← map_mul,
      hF.e_g_g i j h hi hj]
  e_g_e i j h hi hj := by
    rw [← hG j hj, ← hE i hi, ← map_mul, ← map_mul, hF.e_g_e i j h hi hj, map_smul]
  g_e_g i j h hi hj := by
    rw [← hG j hj, ← hE i hi, ← hH i hi, ← hE j hj, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      hF.g_e_g i j h hi hj]
  g_e_e i j h hi hj := by
    rw [← hG j hj, ← hE i hi, ← hH i hi, ← hE j hj, ← map_mul, ← map_mul, ← map_mul,
      hF.g_e_e i j h hi hj]
  e_e_g i j h hi hj := by
    rw [← hG j hj, ← hE i hi, ← hH i hi, ← hE j hj, ← map_mul, ← map_mul, ← map_mul,
      hF.e_e_g i j h hi hj]

end BMWAlgebraB

namespace PlanarAlgebraB

namespace BMW

open BMWAlgebraB

variable {K : Type*} [CommRing K]

section Letters

variable (S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)))

/-- The crossing on the strings `i`, `i + 1` for even `i` is the class of the box `R`. -/
theorem crossing_of_even {n i : ℕ} (h : i % 2 = 0) :
    crossing S n i = Presented.ofWord K S n [Slice.box i Label.R] := by
  rw [crossing, if_pos h, placeWord, if_pos h]

/-- The inverse crossing on the strings `i`, `i + 1` for even `i` is the class of the box `Q`. -/
theorem crossingInv_of_even {n i : ℕ} (h : i % 2 = 0) :
    crossingInv S n i = Presented.ofWord K S n [Slice.box i Label.Q] := by
  rw [crossingInv, if_pos h, placeWord, if_pos h]

/-- The crossing on the strings `i`, `i + 1` for odd `i` is the class of the box `Q` after a
quarter turn. -/
theorem crossing_of_odd {n i : ℕ} (h : i % 2 = 1) :
    crossing S n i =
      Presented.ofWord K S n [Slice.cap (i + 2), Slice.box (i + 1) Label.Q, Slice.cup i] := by
  have h' : ¬ i % 2 = 0 := by omega
  rw [crossing, if_neg h', placeWord, if_neg h']

/-- The inverse crossing on the strings `i`, `i + 1` for odd `i` is the class of the box `R`
after a quarter turn. -/
theorem crossingInv_of_odd {n i : ℕ} (h : i % 2 = 1) :
    crossingInv S n i =
      Presented.ofWord K S n [Slice.cap (i + 2), Slice.box (i + 1) Label.R, Slice.cup i] := by
  have h' : ¬ i % 2 = 0 := by omega
  rw [crossingInv, if_neg h', placeWord, if_neg h']

/-- A box placed on two neighbouring strings is a block of slices on two or three strings,
moved to the right by an even number of strings. -/
theorem exists_placeWord_eq_map_shift (l : Label 2) (i : ℕ) :
    ∃ (c p : ℕ) (t : List (Slice Label)), Valid false c t c ∧ p + c = i + 2 ∧
      placeWord l i = t.map (Slice.shift p) := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · refine ⟨2, 2 * p, [Slice.box 0 l], by cases l <;> decide, rfl, ?_⟩
    rw [placeWord, if_pos (Nat.mul_mod_right 2 p)]
    rfl
  · have h : ¬ (2 * p + 1) % 2 = 0 := by omega
    refine ⟨3, 2 * p, [Slice.cap 3, Slice.box 2 l, Slice.cup 1], by cases l <;> decide, rfl, ?_⟩
    rw [placeWord, if_neg h]
    rfl

/-- The slices of a box placed on the strings `j`, `j + 1` have at least `j` strings on their
left. -/
theorem le_pos_of_mem_placeWord {l : Label 2} {j : ℕ} {g : Slice Label}
    (hg : g ∈ placeWord l j) : j ≤ g.pos := by
  unfold placeWord at hg
  split_ifs at hg
  · rw [List.mem_singleton.1 hg]
    exact Nat.le_refl j
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact Nat.le_add_right j 2
    · exact Nat.le_add_right j 1
    · exact Nat.le_refl j

/-- Boxes placed on distant pairs of strings commute. -/
theorem ofWord_placeWord_comm (l l' : Label 2) {n i j : ℕ} (hij : i + 2 ≤ j) (hj : j + 2 ≤ n) :
    Presented.ofWord K S n (placeWord l i) * Presented.ofWord K S n (placeWord l' j) =
      Presented.ofWord K S n (placeWord l' j) * Presented.ofWord K S n (placeWord l i) := by
  have hv : Valid false n (placeWord l i) n :=
    Letter.Fits.valid (l := Letter.box l i) (by show i + 2 ≤ n; omega)
  have hv' : Valid false n (placeWord l' j) n := Letter.Fits.valid (l := Letter.box l' j) hj
  rw [← Presented.ofWord_append hv hv', ← Presented.ofWord_append hv' hv]
  obtain ⟨c, p, t, ht, hpc, e⟩ := exists_placeWord_eq_map_shift l i
  have hw : Valid false n ([] ++ (t.map (Slice.shift p) ++ placeWord l' j) ++ []) n := by
    rw [← e, List.nil_append, List.append_nil]
    exact hv.append hv'
  have h := IsotopicB.block_comm ht p (placeWord l' j)
    (fun g hg => by have := le_pos_of_mem_placeWord hg; omega) [] [] hw
  rw [← e, List.nil_append, List.append_nil, List.nil_append, List.append_nil] at h
  exact Presented.ofWord_eq_of_isotopic h

end Letters

variable (a x : Kˣ)

/-! ### Two, three and four strings among `n` strings -/

/-- Two strings among `n` strings. -/
theorem exists_algHom_two {n p : ℕ} (hn : 2 * p + 2 ≤ n) :
    ∃ F : Presented K (relationsWithLoop a x) 2 →ₐ[K] Presented K (relationsWithLoop a x) n,
      F (word a x 2 [Slice.box 0 Label.R]) = crossing (relationsWithLoop a x) n (2 * p) ∧
      F (word a x 2 [Slice.box 0 Label.Q]) = crossingInv (relationsWithLoop a x) n (2 * p) ∧
      F (word a x 2 [Slice.cup 0, Slice.cap 0]) = cupCapAt (relationsWithLoop a x) n (2 * p) := by
  have h0 : 2 * p % 2 = 0 := Nat.mul_mod_right 2 p
  obtain ⟨F, hF⟩ := Presented.exists_algHom_shift (K := K) (R := relationsWithLoop a x)
    ((shade_false_eq_false_iff (2 * p)).2 h0) hn
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [crossing_of_even _ h0]
    exact hF _ (by decide)
  · rw [crossingInv_of_even _ h0]
    exact hF _ (by decide)
  · exact hF _ (by decide)

/-- Three strings among `n` strings. -/
theorem exists_algHom_three {n p : ℕ} (hn : 2 * p + 3 ≤ n) :
    ∃ F : Presented K (relationsWithLoop a x) 3 →ₐ[K] Presented K (relationsWithLoop a x) n,
      F (word a x 3 [Slice.box 0 Label.R]) = crossing (relationsWithLoop a x) n (2 * p) ∧
      F (word a x 3 [Slice.box 0 Label.Q]) = crossingInv (relationsWithLoop a x) n (2 * p) ∧
      F (word a x 3 [Slice.cup 0, Slice.cap 0]) = cupCapAt (relationsWithLoop a x) n (2 * p) ∧
      F (word a x 3 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1]) =
        crossing (relationsWithLoop a x) n (2 * p + 1) ∧
      F (word a x 3 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1]) =
        crossingInv (relationsWithLoop a x) n (2 * p + 1) ∧
      F (word a x 3 [Slice.cup 1, Slice.cap 1]) =
        cupCapAt (relationsWithLoop a x) n (2 * p + 1) := by
  have h0 : 2 * p % 2 = 0 := Nat.mul_mod_right 2 p
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  obtain ⟨F, hF⟩ := Presented.exists_algHom_shift (K := K) (R := relationsWithLoop a x)
    ((shade_false_eq_false_iff (2 * p)).2 h0) hn
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crossing_of_even _ h0]
    exact hF _ (by decide)
  · rw [crossingInv_of_even _ h0]
    exact hF _ (by decide)
  · exact hF _ (by decide)
  · rw [crossing_of_odd _ h1]
    exact hF _ (by decide)
  · rw [crossingInv_of_odd _ h1]
    exact hF _ (by decide)
  · exact hF _ (by decide)

/-- Four strings among `n` strings. -/
theorem exists_algHom_four {n p : ℕ} (hn : 2 * p + 4 ≤ n) :
    ∃ F : Presented K (relationsWithLoop a x) 4 →ₐ[K] Presented K (relationsWithLoop a x) n,
      F (word a x 4 [Slice.cap 3, Slice.box 2 Label.Q, Slice.cup 1]) =
        crossing (relationsWithLoop a x) n (2 * p + 1) ∧
      F (word a x 4 [Slice.cap 3, Slice.box 2 Label.R, Slice.cup 1]) =
        crossingInv (relationsWithLoop a x) n (2 * p + 1) ∧
      F (word a x 4 [Slice.cup 1, Slice.cap 1]) =
        cupCapAt (relationsWithLoop a x) n (2 * p + 1) ∧
      F (word a x 4 [Slice.box 2 Label.R]) = crossing (relationsWithLoop a x) n (2 * p + 2) ∧
      F (word a x 4 [Slice.box 2 Label.Q]) = crossingInv (relationsWithLoop a x) n (2 * p + 2) ∧
      F (word a x 4 [Slice.cup 2, Slice.cap 2]) =
        cupCapAt (relationsWithLoop a x) n (2 * p + 2) := by
  have h0 : 2 * p % 2 = 0 := Nat.mul_mod_right 2 p
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  have h2 : (2 * p + 2) % 2 = 0 := by omega
  obtain ⟨F, hF⟩ := Presented.exists_algHom_shift (K := K) (R := relationsWithLoop a x)
    ((shade_false_eq_false_iff (2 * p)).2 h0) hn
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crossing_of_odd _ h1]
    exact hF _ (by decide)
  · rw [crossingInv_of_odd _ h1]
    exact hF _ (by decide)
  · exact hF _ (by decide)
  · rw [crossing_of_even _ h2]
    exact hF _ (by decide)
  · rw [crossingInv_of_even _ h2]
    exact hF _ (by decide)
  · exact hF _ (by decide)

/-! ### The relations of Birman and Wenzl among `n` strings -/

/-- A crossing times its inverse crossing is the unit. -/
theorem crossing_mul_crossingInv {n i : ℕ} (hi : i + 2 ≤ n) :
    crossing (relationsWithLoop a x) n i * crossingInv (relationsWithLoop a x) n i = 1 := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · obtain ⟨F, hR, hQ, -⟩ := exists_algHom_two a x (p := p) hi
    rw [← hR, ← hQ, ← map_mul, R_mul_Q_two, map_one]
  · obtain ⟨F, -, -, -, hG, hH, -⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
    rw [← hG, ← hH, ← map_mul, placeQ_mul_placeR_three, map_one]

/-- An inverse crossing times its crossing is the unit. -/
theorem crossingInv_mul_crossing {n i : ℕ} (hi : i + 2 ≤ n) :
    crossingInv (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n i = 1 := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · obtain ⟨F, hR, hQ, -⟩ := exists_algHom_two a x (p := p) hi
    rw [← hR, ← hQ, ← map_mul, Q_mul_R_two, map_one]
  · obtain ⟨F, -, -, -, hG, hH, -⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
    rw [← hG, ← hH, ← map_mul, placeR_mul_placeQ_three, map_one]

/-- Kauffman's skein relation for the crossings among `n` strings. -/
theorem crossing_add_crossingInv {n i : ℕ} (hi : i + 2 ≤ n) :
    crossing (relationsWithLoop a x) n i + crossingInv (relationsWithLoop a x) n i =
      (x : K) • (1 + cupCapAt (relationsWithLoop a x) n i) := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · obtain ⟨F, hR, hQ, hE⟩ := exists_algHom_two a x (p := p) hi
    rw [← hR, ← hQ, ← hE, ← map_add, R_add_Q_two, map_smul, map_add, map_one]
  · obtain ⟨F, -, -, -, hG, hH, hE⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
    rw [← hG, ← hH, ← hE, ← map_add, placeQ_add_placeR_three, map_smul, map_add, map_one]

/-- A crossing above the cup above the cap on the same strings untwists. -/
theorem crossing_mul_cupCapAt {n i : ℕ} (hi : i + 2 ≤ n) :
    crossing (relationsWithLoop a x) n i * cupCapAt (relationsWithLoop a x) n i =
      ((a⁻¹ : Kˣ) : K) • cupCapAt (relationsWithLoop a x) n i := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · obtain ⟨F, hR, -, hE⟩ := exists_algHom_two a x (p := p) hi
    rw [← hR, ← hE, ← map_mul, R_mul_cupCap_two, map_smul]
  · obtain ⟨F, -, -, -, hG, -, hE⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
    rw [← hG, ← hE, ← map_mul, placeQ_mul_cupCap_three, map_smul]

/-- The braid relation for the crossings among `n` strings. -/
theorem crossing_braid {n i : ℕ} (hi : i + 3 ≤ n) :
    crossing (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n (i + 1) *
        crossing (relationsWithLoop a x) n i =
      crossing (relationsWithLoop a x) n (i + 1) * crossing (relationsWithLoop a x) n i *
        crossing (relationsWithLoop a x) n (i + 1) := by
  rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
  · obtain ⟨F, hR, -, -, hG, -, -⟩ := exists_algHom_three a x (n := n) (p := p) hi
    rw [← hR, ← hG, ← map_mul, ← map_mul, ← map_mul, ← map_mul, braid_three]
  · obtain ⟨F, hG, -, -, hR, -, -⟩ := exists_algHom_four a x (n := n) (p := p) (by omega)
    rw [show 2 * p + 1 + 1 = 2 * p + 2 from rfl, ← hR, ← hG, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, braid_four]

/-- A crossing between two cups above caps on neighbouring strings untwists. -/
theorem cupCapAt_mul_crossing_mul_cupCapAt {n i j : ℕ} (h : j = i + 1 ∨ i = j + 1)
    (hi : i + 2 ≤ n) (hj : j + 2 ≤ n) :
    cupCapAt (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n j *
        cupCapAt (relationsWithLoop a x) n i =
      (a : K) • cupCapAt (relationsWithLoop a x) n i := by
  rcases h with rfl | rfl
  · rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
    · obtain ⟨F, -, -, hE, hG, -, -⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
      rw [← hE, ← hG, ← map_mul, ← map_mul, cupCap_mul_placeQ_mul_cupCap_three, map_smul]
    · obtain ⟨F, -, -, hE, hR, -, -⟩ := exists_algHom_four a x (n := n) (p := p) (by omega)
      rw [show 2 * p + 1 + 1 = 2 * p + 2 from rfl, ← hE, ← hR, ← map_mul, ← map_mul,
        cupCap_mul_R_mul_cupCap_four, map_smul]
  · rcases Nat.even_or_odd' j with ⟨p, rfl | rfl⟩
    · obtain ⟨F, hR, -, -, -, -, hE⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
      rw [← hE, ← hR, ← map_mul, ← map_mul, cupCap_mul_R_mul_cupCap_three, map_smul]
    · obtain ⟨F, hG, -, -, -, -, hE⟩ := exists_algHom_four a x (n := n) (p := p) (by omega)
      rw [show 2 * p + 1 + 1 = 2 * p + 2 from rfl, ← hE, ← hG, ← map_mul, ← map_mul,
        cupCap_mul_placeQ_mul_cupCap_four, map_smul]

/-- The inverse of a crossing between two cups above caps on neighbouring strings untwists. -/
theorem cupCapAt_mul_crossingInv_mul_cupCapAt {n i j : ℕ} (h : j = i + 1 ∨ i = j + 1)
    (hi : i + 2 ≤ n) (hj : j + 2 ≤ n) :
    cupCapAt (relationsWithLoop a x) n i * crossingInv (relationsWithLoop a x) n j *
        cupCapAt (relationsWithLoop a x) n i =
      ((a⁻¹ : Kˣ) : K) • cupCapAt (relationsWithLoop a x) n i := by
  rcases h with rfl | rfl
  · rcases Nat.even_or_odd' i with ⟨p, rfl | rfl⟩
    · obtain ⟨F, -, -, hE, -, hH, -⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
      rw [← hE, ← hH, ← map_mul, ← map_mul, cupCap_mul_placeR_mul_cupCap_three, map_smul]
    · obtain ⟨F, -, -, hE, -, hQ, -⟩ := exists_algHom_four a x (n := n) (p := p) (by omega)
      rw [show 2 * p + 1 + 1 = 2 * p + 2 from rfl, ← hE, ← hQ, ← map_mul, ← map_mul,
        cupCap_mul_Q_mul_cupCap_four, map_smul]
  · rcases Nat.even_or_odd' j with ⟨p, rfl | rfl⟩
    · obtain ⟨F, -, hQ, -, -, -, hE⟩ := exists_algHom_three a x (n := n) (p := p) (by omega)
      rw [← hE, ← hQ, ← map_mul, ← map_mul, cupCap_mul_Q_mul_cupCap_three, map_smul]
    · obtain ⟨F, -, hH, -, -, -, hE⟩ := exists_algHom_four a x (n := n) (p := p) (by omega)
      rw [show 2 * p + 1 + 1 = 2 * p + 2 from rfl, ← hE, ← hH, ← map_mul, ← map_mul,
        cupCap_mul_placeR_mul_cupCap_four, map_smul]

/-- Crossings on distant pairs of strings commute. -/
theorem crossing_comm {n i j : ℕ} (hij : i + 2 ≤ j) (hj : j + 2 ≤ n) :
    crossing (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n j =
      crossing (relationsWithLoop a x) n j * crossing (relationsWithLoop a x) n i :=
  ofWord_placeWord_comm _ _ _ hij hj

/-! ### The homomorphism from the Birman–Murakami–Wenzl algebra -/

/-- Over every commutative ring there is a homomorphism from the Birman–Murakami–Wenzl algebra
to the `n`-th algebra of the planar algebra given by the relations of BMW and the value of a
closed string, which takes the generators `g i` to the crossings, their inverses to the inverse
crossings and the generators `e i` to the cups above caps. -/
theorem exists_algHom_crossing (n : ℕ) :
    ∃ ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n, ∀ i : Fin (n - 1),
      ψ (g a x i : BMWAlgebraB K a x n) = crossing (relationsWithLoop a x) n i ∧
      ψ (((g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) =
        crossingInv (relationsWithLoop a x) n i ∧
      ψ (e a x i) = cupCapAt (relationsWithLoop a x) n i := by
  have hlt : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ n := fun i => by have := i.isLt; omega
  let G : Fin (n - 1) → (Presented K (relationsWithLoop a x) n)ˣ := fun i =>
    ⟨crossing (relationsWithLoop a x) n i, crossingInv (relationsWithLoop a x) n i,
      crossing_mul_crossingInv a x (hlt i), crossingInv_mul_crossing a x (hlt i)⟩
  have hE : ∀ i : Fin (n - 1),
      BMWAlgebraB.cupCap x (G i) = cupCapAt (relationsWithLoop a x) n i := by
    intro i
    show ((x⁻¹ : Kˣ) : K) • (crossing (relationsWithLoop a x) n i +
      crossingInv (relationsWithLoop a x) n i) - 1 = _
    rw [crossing_add_crossingInv a x (hlt i), smul_smul, Units.inv_mul, one_smul,
      add_sub_cancel_left]
  have hbraid : ∀ i j : Fin (n - 1), j.val = i.val + 1 →
      (G i : Presented K (relationsWithLoop a x) n) * G j * G i = G j * G i * G j := by
    intro i j hij
    show crossing (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n j *
      crossing (relationsWithLoop a x) n i = crossing (relationsWithLoop a x) n j *
        crossing (relationsWithLoop a x) n i * crossing (relationsWithLoop a x) n j
    rw [hij]
    exact crossing_braid a x (by have := hlt j; omega)
  have hgE : ∀ i,
      (G i : Presented K (relationsWithLoop a x) n) * BMWAlgebraB.cupCap x (G i) =
        ((a⁻¹ : Kˣ) : K) • BMWAlgebraB.cupCap x (G i) := by
    intro i
    rw [hE]
    exact crossing_mul_cupCapAt a x (hlt i)
  have hege : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      BMWAlgebraB.cupCap x (G i) * (G j : Presented K (relationsWithLoop a x) n) *
        BMWAlgebraB.cupCap x (G i) = (a : K) • BMWAlgebraB.cupCap x (G i) := by
    intro i j hij
    rw [hE]
    exact cupCapAt_mul_crossing_mul_cupCapAt a x hij (hlt i) (hlt j)
  have hege' : ∀ i j : Fin (n - 1), (j.val = i.val + 1 ∨ i.val = j.val + 1) →
      BMWAlgebraB.cupCap x (G i) * (((G j)⁻¹ : (Presented K (relationsWithLoop a x) n)ˣ) :
        Presented K (relationsWithLoop a x) n) * BMWAlgebraB.cupCap x (G i) =
        ((a⁻¹ : Kˣ) : K) • BMWAlgebraB.cupCap x (G i) := by
    intro i j hij
    rw [hE]
    exact cupCapAt_mul_crossingInv_mul_cupCapAt a x hij (hlt i) (hlt j)
  have hgg : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val →
      (G i : Presented K (relationsWithLoop a x) n) * G j = G j * G i := by
    intro i j hij
    exact crossing_comm a x hij (hlt j)
  refine ⟨liftCrossings a x G hbraid hgE hege hege' hgg, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact liftCrossings_g a x G hbraid hgE hege hege' hgg i
  · exact lift_g_inv ..
  · rw [liftCrossings_e a x G hbraid hgE hege hege' hgg i, hE]

/-- The crossings, their inverses and the cups above caps of the `n`-th algebra of the planar
algebra given by the relations of BMW and the value of a closed string form a family. -/
theorem isFamily_crossing (n : ℕ) :
    IsFamily a (x : K) (delta a x) (n - 1) (crossing (relationsWithLoop a x) n)
      (crossingInv (relationsWithLoop a x) n) (cupCapAt (relationsWithLoop a x) n) := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_crossing a x n
  refine (isFamily_seq a x n).of_algHom ψ (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
  · rw [gSeq, dif_pos hi]
    exact (hψ ⟨i, hi⟩).1
  · rw [gInvSeq, dif_pos hi]
    exact (hψ ⟨i, hi⟩).2.1
  · rw [eSeq, dif_pos hi]
    exact (hψ ⟨i, hi⟩).2.2

/-- The closed string is a scalar. -/
theorem exists_ofWord_loop_eq : ∃ r : K,
    Presented.ofWord K (relationsWithLoop a x) 0 [Slice.cap 0, Slice.cup 0] =
      algebraMap K _ r :=
  ⟨delta a x, by
    have h := word_loop_zero (a := a) (x := x)
    rw [word_nil, ← Algebra.algebraMap_eq_smul_one] at h
    exact h⟩

/-- The box `R` with its upper end points joined and its lower end points joined is a
scalar. -/
theorem exists_ofWord_kink_eq : ∃ r : K,
    Presented.ofWord K (relationsWithLoop a x) 0 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 0] =
      algebraMap K _ r := by
  refine ⟨((a⁻¹ : Kˣ) : K) * delta a x, ?_⟩
  have h1 : word a x 0 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 0] =
      word a x 0 [Slice.cap 0, Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1, Slice.cup 0] :=
    word_eq_of_moves [Move.insR 2 1, Move.down 1, Move.down 0] (by decide) (by decide)
  have h2 : word a x 0 [Slice.cap 0, Slice.cap 0, Slice.box 0 Label.R, Slice.cup 1,
      Slice.cup 0] = ((a⁻¹ : Kˣ) : K) • word a x 0 [Slice.cap 0, Slice.cup 0] :=
    word_curl_R_top (u := [Slice.cap 0]) (v := [Slice.cup 0]) (i := 0) (c := 2) (by decide)
  have h3 := word_loop_zero (a := a) (x := x)
  rw [word_nil] at h3
  show word a x 0 [Slice.cap 0, Slice.box 0 Label.R, Slice.cup 0] = _
  rw [h1, h2, h3, smul_smul, Algebra.algebraMap_eq_smul_one]

/-- Over every commutative ring the homomorphism from the Birman–Murakami–Wenzl algebra to the
`n`-th algebra of the planar algebra given by the relations of BMW and the value of a closed
string, which takes the generators to the crossings, is surjective. -/
theorem exists_algHom_crossing_surjective (n : ℕ) :
    ∃ ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n,
      Function.Surjective ψ ∧ ∀ i : Fin (n - 1),
        ψ (g a x i : BMWAlgebraB K a x n) = crossing (relationsWithLoop a x) n i ∧
        ψ (((g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) =
          crossingInv (relationsWithLoop a x) n i ∧
        ψ (e a x i) = cupCapAt (relationsWithLoop a x) n i := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_crossing a x n
  refine ⟨ψ, ?_, hψ⟩
  have htop := letterSub_eq_top (S := relationsWithLoop a x) (isFamily_crossing a x)
    (exists_ofWord_loop_eq a x) (exists_ofWord_kink_eq a x) n
  have hle : letterSub (relationsWithLoop a x) n ≤ ψ.range := by
    refine Algebra.adjoin_le ?_
    rintro z ⟨i, hi, rfl | rfl | rfl⟩
    · exact ⟨_, (hψ ⟨i, hi⟩).1⟩
    · exact ⟨_, (hψ ⟨i, hi⟩).2.1⟩
    · exact ⟨_, (hψ ⟨i, hi⟩).2.2⟩
  intro y
  have hy : y ∈ ψ.range := hle (htop ▸ Algebra.mem_top)
  exact hy

/-- The class of a box placed on two of the `n` strings, as the class of a tangle. -/
theorem ofWord_placeWord_eq_mk_place (S : Set (Σ j : ℕ, MonoidAlgebra K (TangleB Label false j j)))
    (l : Label 2) {n i : ℕ} (hi : i + 2 ≤ n) :
    Presented.ofWord K S n (placeWord l i) =
      Presented.mk K S n (MonoidAlgebra.of K _ (place l n i)) := by
  have hv : Valid false n (placeWord l i) n := Letter.Fits.valid (l := Letter.box l i) hi
  rw [place, dif_pos hv, Presented.ofWord_of_valid hv]

/-- Over every commutative ring there is a surjective homomorphism from the
Birman–Murakami–Wenzl algebra to the `n`-th algebra of the planar algebra given by the relations
of BMW and the value of a closed string, which takes the generator `g i` to `R` placed on the
strings `i`, `i + 1` for even `i` and to `Q` placed there for odd `i`, and the inverse of `g i`
to the other label placed there. -/
theorem exists_algHom_surjective (n : ℕ) :
    ∃ ψ : BMWAlgebraB K a x n →ₐ[K] Presented K (relationsWithLoop a x) n,
      Function.Surjective ψ ∧ ∀ i : Fin (n - 1),
        ψ (g a x i : BMWAlgebraB K a x n) =
          Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
            (place (if (i : ℕ) % 2 = 0 then Label.R else Label.Q) n i)) ∧
        ψ (((g a x i)⁻¹ : (BMWAlgebraB K a x n)ˣ) : BMWAlgebraB K a x n) =
          Presented.mk K (relationsWithLoop a x) n (MonoidAlgebra.of K _
            (place (if (i : ℕ) % 2 = 0 then Label.Q else Label.R) n i)) := by
  obtain ⟨ψ, hsurj, hψ⟩ := exists_algHom_crossing_surjective a x n
  refine ⟨ψ, hsurj, fun i => ?_⟩
  have hi : (i : ℕ) + 2 ≤ n := by have := i.isLt; omega
  rw [← ofWord_placeWord_eq_mk_place _ _ hi, ← ofWord_placeWord_eq_mk_place _ _ hi]
  exact ⟨(hψ i).1, (hψ i).2.1⟩

end BMW

end PlanarAlgebraB
