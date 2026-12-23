/-
Tests of peripheral systems of links and of Milnor's numbers μ(I) and Δ(I).
-/
import Canon.Knot.MilnorMu
import Canon.Knot.MilnorInvariant
import Canon.Knot.PeripheralPair
import Canon.Knot.PositiveTube
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.CommutatorLinkValue
import Canon.Lemmas.Knot.GreatCircleTopTube
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.MilnorSecondOrder
import Canon.Lemmas.Knot.MilnorWordOrder
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TubeClosedCircle
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.RingTheory.FreeSeriesCoeff
import Canon.Tangle.MilnorInvariant

/-!
# Tests of peripheral systems and of Milnor's numbers

* Values of `μ(I)` on explicit words: exponent sums for two indices, the order of the indices,
  binomial coefficients for repeated ones, and the commutator of two letters, the word of the
  Borromean longitude, with `μ(123) = 1` and `μ(213) = -1`.
* The shuffle relation `μ(ijk) + μ(jik) = μ(ik) μ(jk)`.
* `Δ(I)` is the greatest common divisor described by the source; it is zero for two indices, it
  needs the cyclic rotations, and it sees numbers of length three.
* Every smooth link of the 3-sphere has a peripheral system at every base point, given by any
  zero-framed tube that preserves orientation, and has words for every truncation.
* In every peripheral system the meridian and the longitude of a component commute, the paths
  may be changed component by component, and the longitude of the great circle is trivial.
* The numbers of string links use the coefficient of `μ`.
* For every smooth link some family of words gives, for the indices `I` followed by the last
  component, a value of `Knot.Link.IsMilnorNumber`.
* The Hopf link: whatever the topological tubes, paths and words, `μ(12) = 1`; so the empty
  words are not words of its longitudes.
* A link of Borromean type: whatever the tubes, paths and words, `μ(123) = 1`; here the order in
  which a word is read matters.
-/

namespace Knot.MilnorMuTests

open Metric
open scoped Manifold unitInterval
open FreeGroup (of)

/-! ### Values of `μ` -/

section Values

variable {ι : Type*}

/-- `μ(I)` read through the coefficient functional of the lemmas. -/
theorem milnorMu_append (w : ι → FreeGroup ι) (v : List ι) (hv : v ≠ []) (j : ι) :
    milnorMu w (v ++ [j]) = FreeAlgebra.wordCoeff ℤ v
      (FreeGroup.magnus ℤ ι (w j) : GradedCompletion (FreeAlgebra.gradedPart ℤ ι)) := by
  have h2 : 2 ≤ (v ++ [j]).length := by
    have := List.length_pos_iff.2 hv
    simp; omega
  rw [milnorMu, dif_pos h2, FreeAlgebra.wordCoeff]
  simp

/-- Degenerate: a sequence of one index, or none, has number zero. -/
theorem milnorMu_short (w : ι → FreeGroup ι) (i : ι) :
    milnorMu w [] = 0 ∧ milnorMu w [i] = 0 := by
  constructor <;> simp [milnorMu]

/-- Two indices: `μ(ij)` is the sum of the exponents of `x_i` in the word of `j`. -/
theorem milnorMu_pair [DecidableEq ι] (w : ι → FreeGroup ι) (i j : ι) :
    milnorMu w [i, j] = Multiplicative.toAdd
      (FreeGroup.lift (fun k : ι => Multiplicative.ofAdd (Pi.single k (1 : ℤ) : ι → ℤ)) (w j)) i :=
  (milnorMu_append w [i] (by simp) j).trans (FreeGroup.wordCoeff_singleton_magnus i (w j))

/-- Value: if the word of `j` is `x_i ^ n`, then `μ(ij) = n`. -/
theorem milnorMu_pair_zpow (w : ι → FreeGroup ι) (i j : ι) (n : ℤ) (hw : w j = of i ^ n) :
    milnorMu w [i, j] = n := by
  classical
  rw [milnorMu_pair, hw, _root_.map_zpow, FreeGroup.lift_apply_of]
  simp [toAdd_zpow]

/-- Value: the last index chooses the word: for `w = (1, x₁)` one has `μ(12) = 1` and
`μ(21) = 0`. -/
theorem milnorMu_last_index :
    milnorMu ![1, of (0 : Fin 2)] [0, 1] = 1 ∧ milnorMu ![1, of (0 : Fin 2)] [1, 0] = 0 := by
  constructor
  · exact milnorMu_pair_zpow _ 0 1 1 (by simp)
  · rw [milnorMu_pair]
    simp

/-- Value: the indices are read in the order of the monomial: if the word of `j` is `x_i x_k`
with `i ≠ k`, then `μ(ikj) = 1` and `μ(kij) = 0`. -/
theorem milnorMu_product (w : ι → FreeGroup ι) {i k j : ι} (hik : i ≠ k)
    (hw : w j = of i * of k) : milnorMu w [i, k, j] = 1 ∧ milnorMu w [k, i, j] = 0 := by
  classical
  have e : ∀ v, FreeAlgebra.wordCoeff ℤ v (FreeGroup.magnus ℤ ι (of i * of k) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ ι)) = FreeAlgebra.wordCoeff ℤ v
      ((FreeGroup.magnus ℤ ι (of i) : GradedCompletion (FreeAlgebra.gradedPart ℤ ι)) *
        (FreeGroup.magnus ℤ ι (of k) : GradedCompletion (FreeAlgebra.gradedPart ℤ ι))) := fun v => by
    rw [_root_.map_mul, Units.val_mul]
  have hz : ∀ a b : ι, a ≠ k → FreeAlgebra.wordCoeff ℤ [a, b] (FreeGroup.magnus ℤ ι (of k) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ ι)) = 0 := by
    intro a b hak
    have h := FreeGroup.wordCoeff_magnus_of_mul_of_ne (R := ℤ) k [a, b]
      (fun u hu => hak (List.cons.inj hu).1) (1 : GradedCompletion (FreeAlgebra.gradedPart ℤ ι))
    rw [mul_one] at h
    rw [h, FreeAlgebra.wordCoeff, GradedCompletion.component_one]
    simp
  constructor
  · rw [show [i, k, j] = [i, k] ++ [j] from rfl, milnorMu_append _ _ (by simp), hw, e,
      FreeGroup.wordCoeff_magnus_of_mul_cons, hz i k hik,
      FreeGroup.wordCoeff_singleton_magnus_of, if_pos rfl, zero_add]
  · have hz' : FreeAlgebra.wordCoeff ℤ [k, i] (FreeGroup.magnus ℤ ι (of k) :
        GradedCompletion (FreeAlgebra.gradedPart ℤ ι)) = 0 := by
      have h := FreeGroup.wordCoeff_magnus_of_mul_cons (R := ℤ) k [i]
        (1 : GradedCompletion (FreeAlgebra.gradedPart ℤ ι))
      rw [mul_one] at h
      rw [h, FreeAlgebra.wordCoeff, FreeAlgebra.wordCoeff, GradedCompletion.component_one,
        GradedCompletion.component_one]
      simp
    rw [show [k, i, j] = [k, i] ++ [j] from rfl, milnorMu_append _ _ (by simp), hw, e,
      FreeGroup.wordCoeff_magnus_of_mul_of_ne i [k, i]
        (fun u hu => hik (List.cons.inj hu).1.symm), hz']

/-- Value: for the word `x_i⁻¹` the expansion is `1 - X_i + X_i² - ⋯`: `μ(ij) = -1` and
`μ(iij) = 1`. -/
theorem milnorMu_inverse (w : ι → FreeGroup ι) (i j : ι) (hw : w j = (of i)⁻¹) :
    milnorMu w [i, j] = -1 ∧ milnorMu w [i, i, j] = 1 := by
  have h1 : milnorMu w [i, j] = -1 := milnorMu_pair_zpow w i j (-1) (by rw [hw, zpow_neg_one])
  refine ⟨h1, ?_⟩
  classical
  have h := FreeGroup.two_mul_wordCoeff_pair_magnus_self i (w j)
  rw [← milnorMu_append w [i, i] (by simp) j, ← milnorMu_append w [i] (by simp) j] at h
  simp only [List.cons_append, List.nil_append] at h
  rw [h1] at h
  omega

/-- Value, the longitude of the Borromean rings: if the word of `k` is the commutator
`x_i x_j x_i⁻¹ x_j⁻¹`, then `μ(ijk) = 1` and `μ(jik) = -1`. -/
theorem milnorMu_commutator (w : ι → FreeGroup ι) {i j k : ι} (hij : i ≠ j)
    (hw : w k = of i * of j * (of i)⁻¹ * (of j)⁻¹) :
    milnorMu w [i, j, k] = 1 ∧ milnorMu w [j, i, k] = -1 := by
  classical
  rw [show [i, j, k] = [i, j] ++ [k] from rfl, show [j, i, k] = [j, i] ++ [k] from rfl,
    milnorMu_append _ _ (by simp), milnorMu_append _ _ (by simp), hw]
  exact FreeGroup.wordCoeff_pair_magnus_commutator hij

/-- The shuffle relation of Chen–Fox–Lyndon in length three: for `i ≠ j` one has
`μ(ijk) + μ(jik) = μ(ik) μ(jk)`. -/
theorem milnorMu_shuffle (w : ι → FreeGroup ι) {i j : ι} (k : ι) (hij : i ≠ j) :
    milnorMu w [i, j, k] + milnorMu w [j, i, k] = milnorMu w [i, k] * milnorMu w [j, k] := by
  classical
  rw [show [i, j, k] = [i, j] ++ [k] from rfl, show [j, i, k] = [j, i] ++ [k] from rfl,
    show [i, k] = [i] ++ [k] from rfl, show [j, k] = [j] ++ [k] from rfl,
    milnorMu_append _ _ (by simp), milnorMu_append _ _ (by simp), milnorMu_append _ _ (by simp),
    milnorMu_append _ _ (by simp)]
  exact FreeGroup.wordCoeff_pair_magnus_add_swap hij (w k)

/-! ### The indeterminacy -/

/-- The specification of the source: `d` divides `Δ(I)` exactly when it divides `μ(J)` for all
`J` of length at least two that are got from `K` by deleting at least one entry, keeping the
order, and then rotating. -/
theorem dvd_milnorDelta_iff (w : ι → FreeGroup ι) (K : List ι) (d : ℕ) :
    d ∣ milnorDelta w K ↔ ∀ S J : List ι, S.Sublist K → S.length < K.length → 2 ≤ J.length →
      J ~r S → (d : ℤ) ∣ milnorMu w J := by
  have hfold : ∀ l : List ℕ, d ∣ l.foldr Nat.gcd 0 ↔ ∀ a ∈ l, d ∣ a := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp [Nat.dvd_gcd_iff, ih]
  rw [milnorDelta, hfold]
  constructor
  · intro h S J hS hlt h2 hJ
    have hlen : J.length = S.length := hJ.perm.length_eq
    refine Int.natCast_dvd.2 (h _ (List.mem_map.2 ⟨J, List.mem_flatMap.2 ⟨S, ?_,
      List.mem_cyclicPermutations_iff.2 hJ⟩, rfl⟩))
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq]
    exact ⟨hS, by omega, hlt⟩
  · intro h a ha
    obtain ⟨J, hJ, rfl⟩ := List.mem_map.1 ha
    obtain ⟨S, hS, hJS⟩ := List.mem_flatMap.1 hJ
    simp only [List.mem_filter, List.mem_sublists, decide_eq_true_eq] at hS
    have hr := List.mem_cyclicPermutations_iff.1 hJS
    exact Int.natCast_dvd.1 (h S J hS.1 hS.2.2 (hr.perm.length_eq ▸ hS.2.1) hr)

/-- Two indices: nothing can be deleted, so `Δ(ij) = 0` and `μ(ij)` is an integer invariant. -/
theorem milnorDelta_pair (w : ι → FreeGroup ι) (i j : ι) : milnorDelta w [i, j] = 0 := by
  apply Nat.eq_zero_of_zero_dvd
  rw [dvd_milnorDelta_iff]
  intro S J _ hlt h2 hJ
  have := hJ.perm.length_eq
  simp at hlt
  omega

/-- Three indices: `Δ(ijk)` is the greatest common divisor of the six numbers of the pairs of
entries in both orders. -/
theorem dvd_milnorDelta_triple_iff (w : ι → FreeGroup ι) (i j k : ι) (d : ℕ) :
    d ∣ milnorDelta w [i, j, k] ↔
      (d : ℤ) ∣ milnorMu w [i, j] ∧ (d : ℤ) ∣ milnorMu w [j, i] ∧
      (d : ℤ) ∣ milnorMu w [i, k] ∧ (d : ℤ) ∣ milnorMu w [k, i] ∧
      (d : ℤ) ∣ milnorMu w [j, k] ∧ (d : ℤ) ∣ milnorMu w [k, j] := by
  constructor
  · intro h
    have h' := (dvd_milnorDelta_iff w [i, j, k] d).1 h
    have key : ∀ a b : ι, [a, b].Sublist [i, j, k] →
        (d : ℤ) ∣ milnorMu w [a, b] ∧ (d : ℤ) ∣ milnorMu w [b, a] := fun a b hs =>
      ⟨h' [a, b] [a, b] hs (by simp) (by simp) (List.IsRotated.refl _),
        h' [a, b] [b, a] hs (by simp) (by simp) ⟨1, by simp [List.rotate]⟩⟩
    exact ⟨(key i j (by simp)).1, (key i j (by simp)).2,
      (key i k (by simp)).1, (key i k (by simp)).2,
      (key j k (by simp)).1, (key j k (by simp)).2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    rw [dvd_milnorDelta_iff]
    intro S J hS hlt hJ2 hJ
    have hlen : S.length = 2 := by
      have := hJ.perm.length_eq
      simp at hlt
      omega
    obtain ⟨a, b, rfl⟩ : ∃ a b, S = [a, b] := by
      match S, hlen with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    have hJab : J = [a, b] ∨ J = [b, a] := by
      have := List.mem_cyclicPermutations_iff.2 hJ
      simpa [List.cyclicPermutations, List.tails, List.inits, List.zipWith] using this
    have hS' : [a, b] ∈ [i, j, k].sublists := List.mem_sublists.2 hS
    simp [List.sublists] at hS'
    rcases hS' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hJab with rfl | rfl <;>
      assumption

/-- The rotations count: for the words `(x₃³, 1, 1)` the only pair with a non-zero number is
`31`, a rotation of the subsequence `13` of `123`, and `Δ(123) = 3`. -/
theorem milnorDelta_rotation :
    milnorDelta ![of (2 : Fin 3) ^ (3 : ℤ), 1, 1] [0, 1, 2] = 3 := by
  set w : Fin 3 → FreeGroup (Fin 3) := ![of (2 : Fin 3) ^ (3 : ℤ), 1, 1] with hw
  have h20 : milnorMu w [2, 0] = 3 := milnorMu_pair_zpow _ 2 0 3 (by simp [hw])
  have hz : ∀ a b : Fin 3, (a, b) ≠ (2, 0) → milnorMu w [a, b] = 0 := by
    intro a b hab
    rw [milnorMu_pair]
    fin_cases a <;> fin_cases b <;>
      simp [hw] at hab ⊢
  apply Nat.dvd_antisymm
  · have := ((dvd_milnorDelta_triple_iff w 0 1 2 _).1 dvd_rfl).2.2.2.1
    rw [h20] at this
    exact_mod_cast this
  · rw [dvd_milnorDelta_triple_iff, hz 0 1 (by decide), hz 1 0 (by decide), hz 0 2 (by decide),
      hz 1 2 (by decide), hz 2 1 (by decide), h20]
    simp

/-- A greatest common divisor with signs: `μ(12) = 2` and `μ(13) = -4` give `Δ(123) = 2`. -/
theorem milnorDelta_gcd :
    milnorDelta ![1, of (0 : Fin 3) ^ (2 : ℤ), of (0 : Fin 3) ^ (-4 : ℤ)] [0, 1, 2] = 2 := by
  set w : Fin 3 → FreeGroup (Fin 3) :=
    ![1, of (0 : Fin 3) ^ (2 : ℤ), of (0 : Fin 3) ^ (-4 : ℤ)] with hw
  have h01 : milnorMu w [0, 1] = 2 := milnorMu_pair_zpow _ 0 1 2 (by simp [hw])
  have h02 : milnorMu w [0, 2] = -4 := milnorMu_pair_zpow _ 0 2 (-4) (by simp [hw])
  have hz : ∀ a b : Fin 3, (a, b) ≠ (0, 1) → (a, b) ≠ (0, 2) → milnorMu w [a, b] = 0 := by
    intro a b hab hab'
    rw [milnorMu_pair]
    fin_cases a <;> fin_cases b <;>
      simp [hw] at hab hab' ⊢
  apply Nat.dvd_antisymm
  · have := ((dvd_milnorDelta_triple_iff w 0 1 2 _).1 dvd_rfl).1
    rw [h01] at this
    exact_mod_cast this
  · rw [dvd_milnorDelta_triple_iff, h01, h02, hz 1 0 (by decide) (by decide),
      hz 2 0 (by decide) (by decide), hz 1 2 (by decide) (by decide), hz 2 1 (by decide) (by decide)]
    norm_num

/-- Numbers of length three enter: with the fifth power of a commutator as the third word, all
numbers of pairs vanish, `μ(123) = 5`, and `Δ(1234) = 5`. -/
theorem milnorDelta_quadruple :
    milnorDelta ![1, 1, (of (0 : Fin 4) * of 1 * (of 0)⁻¹ * (of 1)⁻¹) ^ (5 : ℤ), 1]
      [0, 1, 2, 3] = 5 := by
  set c : FreeGroup (Fin 4) := of 0 * of 1 * (of 0)⁻¹ * (of 1)⁻¹ with hc
  set w : Fin 4 → FreeGroup (Fin 4) := ![1, 1, c ^ (5 : ℤ), 1] with hw
  have h1 : ∀ a b, milnorMu w [a, b] = 0 := by
    intro a b
    rw [milnorMu_pair]
    fin_cases b <;> simp [hw, hc]
  have h3 : ∀ a b e, (5 : ℤ) ∣ milnorMu w [a, b, e] := by
    intro a b e
    rw [show [a, b, e] = [a, b] ++ [e] from rfl, milnorMu_append _ _ (by simp)]
    show (5 : ℤ) ∣ FreeAlgebra.wordCoeff ℤ [a, b] (FreeGroup.magnus ℤ (Fin 4) (w e) :
      GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin 4)))
    let h : Fin 4 → HeisenbergInt := fun x => ⟨if x = a then 1 else 0, if x = b then 1 else 0, 0⟩
    have hl := congrArg HeisenbergInt.c
      (FreeGroup.lift_heisenberg a b h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (w e))
    simp only at hl
    rw [← hl]
    fin_cases e
    · simp [hw, HeisenbergInt.one_c]
    · simp [hw, HeisenbergInt.one_c]
    · show (5 : ℤ) ∣ (FreeGroup.lift h (c ^ (5 : ℤ))).c
      rw [_root_.map_zpow, HeisenbergInt.zpow_eq]
      · exact ⟨_, rfl⟩
      all_goals
        simp only [hc, _root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of,
          HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.inv_a, HeisenbergInt.inv_b]
        ring
    · simp [hw, HeisenbergInt.one_c]
  have h012 : milnorMu w [0, 1, 2] = 5 := by
    rw [show ([0, 1, 2] : List (Fin 4)) = [0, 1] ++ [2] from rfl, milnorMu_append _ _ (by simp)]
    have := FreeGroup.wordCoeff_pair_magnus_mul_commutator_zpow
      (show (0 : Fin 4) ≠ 1 by decide) 1 5
    rw [one_mul] at this
    simp only [hw, hc, Matrix.cons_val] at this ⊢
    rw [this]
    simp [FreeAlgebra.wordCoeff]
  apply Nat.dvd_antisymm
  · have := (dvd_milnorDelta_iff w [0, 1, 2, 3] _).1 dvd_rfl [0, 1, 2] [0, 1, 2] (by decide)
      (by simp) (by simp) (List.IsRotated.refl _)
    rw [h012] at this
    exact_mod_cast this
  · rw [dvd_milnorDelta_iff]
    intro S J _ hlt h2 hJ
    have hlen : J.length = 2 ∨ J.length = 3 := by
      have := hJ.perm.length_eq
      simp at hlt
      omega
    match J, hlen with
    | [a, b], _ => simp [h1]
    | [a, b, e], _ => exact_mod_cast h3 a b e

end Values

/-- Link with the numbers of string links: they are read off a word by the same coefficient as
`μ`, for the indices followed by the string of the word. -/
theorem isMilnorInvariant_iff_milnorMu {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}
    (hL : L.IsStringLink p) (K : List (Fin n)) (j : Fin n) (μ : ℤ) :
    hL.IsMilnorInvariant K j μ ↔ K ≠ [] ∧ ∃ (k : ℕ) (w : FreeGroup (Fin n)), K.length ≤ k ∧
      hL.IsZeroFramedLongitudeWord k j w ∧ milnorMu (fun _ => w) (K ++ [j]) = μ := by
  refine and_congr_right fun hK => exists_congr fun k => exists_congr fun w => ?_
  rw [milnorMu_append _ _ hK]
  rfl

/-! ### Peripheral systems and words of smooth links -/

section Smooth

variable {m : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The smooth notion gives a peripheral system: the meridian and parallel classes of a
zero-framed tube that preserves orientation, carried along one path for each component. -/
theorem isPeripheralSystem_of_tube (T : Tube L) (hz : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (x : L.complement)
    (γ : ∀ i, Path (T.basePoint i) x) :
    IsPeripheralSystem (fun i => L i) (x := x)
      (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i))
      (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.parallelClass i)) := by
  intro i
  have h := T.isPositiveTube_closedCircleTube hT i
  have hd : ∀ j, j ≠ i → Disjoint (Set.range (T.closedCircleTube i)) (Set.range (L j)) :=
    T.disjoint_range_closedCircleTube i
  have hb : h.isTube.linkTorus (L := fun j => L j) hd (1, 1) = T.basePoint i := by
    apply Subtype.ext
    show T i (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T i (0, 1)
    simp
  refine ⟨_, h, hd, OrderIso.refl ℝ, ((Path.refl (T.basePoint i)).cast hb rfl).trans (γ i),
    fun t => rfl, T.closedCircleTube_core i,
    T.abelianization_parallel_eq_one hz i h.isTube fun z => rfl, ?_, ?_⟩
  · exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _).trans
      (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i))
        (T.meridian_of_torusMap i (fun w => by
          show T i (Complex.arg ((1 : Circle) : ℂ), (w : ℂ)) = T i (0, (w : ℂ))
          simp) hb))
  · exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _).trans
      (congrArg (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i))
        (T.parallel_of_torusMap i (fun z => rfl) hb))

/-- Link with the knot notion: a peripheral pair of a smooth knot is a peripheral system of
it. -/
theorem isPeripheralSystem_of_isPeripheralPair
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (h : IsPeripheralPair K μ ℓ) :
    IsPeripheralSystem (fun i => K i) (x := x) (fun _ => μ) (fun _ => ℓ) := by
  obtain ⟨T, hz, hT, γ, rfl, rfl⟩ := h
  have key : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have := isPeripheralSystem_of_tube T hz hT x (fun i => key i ▸ γ)
  intro i
  obtain rfl := key i
  exact this 0

/-- Every smooth link of the 3-sphere has a peripheral system at every base point, consisting of
meridians in the smooth sense, and words of its longitudes for every truncation. -/
theorem exists_isPeripheralSystem_and_isMilnorWords (x : L.complement) (q : ℕ) :
    (∃ mer lon, IsPeripheralSystem (fun i => L i) (x := x) mer lon ∧
      ∀ i, L.IsMeridian i (mer i)) ∧
      ∃ w, IsMilnorWords (fun i => L i) q w := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, hz, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  let γ : ∀ i, Path (T.basePoint i) x := fun i => PathConnectedSpace.somePath _ _
  have hsys := isPeripheralSystem_of_tube T hz hT x γ
  have hmer : ∀ i, L.IsMeridian i
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i)) :=
    fun i => ⟨T, hT, γ i, rfl⟩
  refine ⟨⟨_, _, hsys, hmer⟩, ?_⟩
  choose w hw using fun j => Link.exists_unop_lift_inv_mul_mem_lowerCentralSeries
    (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i)) hmer
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ j) (T.parallelClass j)) (q - 1)
  exact ⟨w, x, _, _, hsys, hw⟩

end Smooth

/-! ### The Hopf link -/

section Hopf

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The integer, around the great circle, of a loop of a boundary torus carried to a base point:
the degree of the angle of the last two coordinates along it. -/
theorem toGreatCircle_torus_eq_degree (j : C(↥(⋃ j, Set.range (L j))ᶜ, ↥(Sphere3.greatCircleᶜ)))
    (hj : ∀ y, (j y).1 = y.1) {i : Fin m}
    {ν : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsTube (Set.range (L i)) ν) (hd : ∀ k, k ≠ i → Disjoint (Set.range ν) (Set.range (L k)))
    {x : ↥(⋃ j, Set.range (L j))ᶜ} (γ : Path (h.linkTorus hd (1, 1)) x)
    (ℓ : Path ((1, 1) : Circle × Circle) (1, 1)) (G : C(Circle, ↥(Sphere3.greatCircleᶜ)))
    (hG : ∀ s : I, (G (Circle.exp (2 * Real.pi * s))).1 = ν (torusInclusion (ℓ s))) :
    Sphere3.fundamentalGroupGreatCircleCompl (j x) (FundamentalGroup.map j x
        (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (h.linkTorus hd) (1, 1)
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ))))) =
      Multiplicative.ofAdd (Circle.degree (Sphere3.toCircle.comp G)) := by
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    Sphere3.fundamentalGroupGreatCircleCompl_transport]
  refine Sphere3.fundamentalGroupGreatCircleCompl_eq_degree G
    ((ℓ.map (h.linkTorus hd).continuous).map j.continuous) fun s => Subtype.ext ?_
  show (j (h.linkTorus hd (ℓ s))).1 = _
  rw [hj, hG s]
  rfl

/-- Value, for all choices: every family of words of the longitudes of the complex Hopf link,
with any topological tubes, paths, base point and truncation `q ≥ 2`, has `μ(12) = 1`. -/
theorem milnorMu_complexHopf (q : ℕ) (hq : 2 ≤ q) (w : Fin 2 → FreeGroup (Fin 2))
    (hw : IsMilnorWords (fun i => Kirby.complexHopf i) q w) : milnorMu w [0, 1] = 1 := by
  obtain ⟨x, mer, lon, hsys, hcong⟩ := hw
  have hsub : Sphere3.greatCircle ⊆ ⋃ k, Set.range (fun t => Kirby.complexHopf k t) := by
    rw [← Kirby.range_complexHopf_zero]
    exact Set.subset_iUnion (fun k => Set.range (fun t => Kirby.complexHopf k t)) 0
  let j : C(↥(⋃ k, Set.range (fun t => Kirby.complexHopf k t))ᶜ, ↥(Sphere3.greatCircleᶜ)) :=
    ⟨fun y => ⟨y.1, fun hy => y.2 (hsub hy)⟩, by fun_prop⟩
  let Φ : FundamentalGroup ↥(⋃ k, Set.range (fun t => Kirby.complexHopf k t))ᶜ x →*
      Multiplicative ℤ :=
    (Sphere3.fundamentalGroupGreatCircleCompl (j x)).toMonoidHom.comp (FundamentalGroup.map j x)
  obtain ⟨ν₀, h₀, hd₀, θ₀, γ₀, hθ₀, hL₀, -, hm₀, -⟩ := hsys 0
  obtain ⟨ν₁, h₁, hd₁, θ₁, γ₁, hθ₁, hL₁, -, hm₁, hl₁⟩ := hsys 1
  -- the meridian of the first component
  have hν₀ : IsPositiveTube Sphere3.greatCircle ν₀ := by
    have h := h₀
    rwa [show Set.range (fun t => Kirby.complexHopf 0 t) = Sphere3.greatCircle from
      Kirby.range_complexHopf_zero] at h
  let G₀ : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
    ⟨fun z => ⟨ν₀ (torusInclusion (1, z)), hν₀.isTube.torus_notMem (1, z)⟩,
      (hν₀.isTube.1.continuous.comp (torusInclusion.continuous.comp (by fun_prop))).subtype_mk _⟩
  have hk : Circle.degree (Sphere3.toCircle.comp G₀) ≠ -1 := by
    refine degree_meridian_ne_neg_one hν₀ θ₀.symm θ₀.symm.continuous θ₀.symm.strictMono
      (fun s => ?_) G₀ fun z => congrArg (fun d => ν₀ ((1 : Circle), d)) (Subtype.ext ?_)
    · have e := hL₀ (θ₀.symm s)
      rw [θ₀.apply_symm_apply] at e
      rw [← e]
      exact Kirby.coe_complexHopf_zero _
    · show (z : ℂ) = (z : ℂ) / ((max 1 ‖(z : ℂ)‖ : ℝ) : ℂ)
      rw [Circle.norm_coe, max_self, Complex.ofReal_one, div_one]
  -- the second solid torus misses the great circle
  have hν₁ : ∀ p, ν₁ p ∉ Sphere3.greatCircle := fun p hp => by
    rw [← Kirby.range_complexHopf_zero] at hp
    exact Set.disjoint_left.1 (hd₁ 0 (by decide)) ⟨p, rfl⟩ hp
  let D : C(Circle × closedBall (0 : ℂ) 1, ↥(Sphere3.greatCircleᶜ)) :=
    ⟨fun p => ⟨ν₁ p, hν₁ p⟩, h₁.isTube.1.continuous.subtype_mk _⟩
  let shrink : C(I × Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun p => ⟨((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_eq_abs, abs_le]
      constructor <;> linarith [p.1.2.1, p.1.2.2]⟩, by fun_prop⟩
  -- its meridian bounds a disc off the great circle
  let G₁ : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
    ⟨fun z => D (1, shrink (0, z)), by fun_prop⟩
  have hG₁ : Circle.degree (Sphere3.toCircle.comp G₁) = 0 := by
    rw [Circle.degree_eq_zero_iff_nullhomotopic]
    refine ⟨Sphere3.toCircle (D (1, shrink (1, 1))), ⟨{
      toFun := fun p => Sphere3.toCircle (D (1, shrink p))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => rfl
      map_one_left := fun z => ?_ }⟩⟩
    show Sphere3.toCircle (D (1, shrink (1, z))) = Sphere3.toCircle (D (1, shrink (1, 1)))
    congr 3
    apply Subtype.ext
    simp [shrink]
  -- its parallel runs once around the great circle, with the core
  let G₂ : C(Circle, ↥(Sphere3.greatCircleᶜ)) :=
    ⟨fun z => D (z, shrink (0, 1)), by fun_prop⟩
  have hG₂ : Circle.degree (Sphere3.toCircle.comp G₂) = 1 := by
    let Gc : C(Circle, ↥(Sphere3.greatCircleᶜ)) := ⟨fun z => D (z, shrink (1, 1)), by fun_prop⟩
    have hom : (Sphere3.toCircle.comp G₂).Homotopic (Sphere3.toCircle.comp Gc) :=
      ⟨{ toFun := fun p => Sphere3.toCircle (D (p.2, shrink (p.1, 1)))
         continuous_toFun := by fun_prop
         map_zero_left := fun z => rfl
         map_one_left := fun z => rfl }⟩
    rw [Circle.degree_eq_of_homotopic hom]
    refine Circle.degree_eq_of_lift (F := fun s => θ₁.symm s) θ₁.symm.continuous (fun s => ?_)
      (t := 0) ?_
    · symm
      have e := hL₁ (θ₁.symm s)
      rw [θ₁.apply_symm_apply] at e
      have hpt : (Gc (Circle.exp s)).1 = Kirby.complexHopf 1 (θ₁.symm s) := by
        refine Eq.trans ?_ e.symm
        show ν₁ (Circle.exp s, shrink (1, 1)) = _
        congr 2
        apply Subtype.ext
        simp [shrink]
      apply Sphere3.toCircle_eq_exp _ one_pos
      · rw [hpt, Kirby.coe_complexHopf_one]; simp
      · rw [hpt, Kirby.coe_complexHopf_one]; simp
    · have e := hθ₁ (θ₁.symm 0)
      rw [θ₁.apply_symm_apply] at e
      have e' := congrArg θ₁.symm e
      rw [θ₁.symm_apply_apply] at e'
      rw [← e', Int.cast_one, one_mul]
  have hΦ₀ : Φ (mer 0) = Multiplicative.ofAdd (Circle.degree (Sphere3.toCircle.comp G₀)) := by
    rw [← hm₀]
    refine toGreatCircle_torus_eq_degree j (fun _ => rfl) h₀.isTube hd₀ γ₀ _ G₀ fun s => ?_
    show ν₀ (torusInclusion (1, Circle.exp (2 * Real.pi * s))) =
      ν₀ (torusInclusion (1, 1 * Circle.exp (2 * Real.pi * s)))
    rw [one_mul]
  have hΦ₁ : Φ (mer 1) = 1 := by
    rw [← hm₁]
    refine (toGreatCircle_torus_eq_degree j (fun _ => rfl) h₁.isTube hd₁ γ₁ _ G₁ fun s => ?_).trans
      (by rw [hG₁, ofAdd_zero])
    show ν₁ (1, shrink (0, Circle.exp (2 * Real.pi * s))) =
      ν₁ (torusInclusion (1, 1 * Circle.exp (2 * Real.pi * s)))
    congr 2
    apply Subtype.ext
    simp [shrink]
  have hΦl : Φ (lon 1) = Multiplicative.ofAdd 1 := by
    rw [← hl₁]
    refine (toGreatCircle_torus_eq_degree j (fun _ => rfl) h₁.isTube hd₁ γ₁ _ G₂ fun s => ?_).trans
      (by rw [hG₂])
    show ν₁ (Circle.exp (2 * Real.pi * s), shrink (0, 1)) =
      ν₁ (torusInclusion (1 * Circle.exp (2 * Real.pi * s), 1))
    rw [one_mul]
    congr 2
    apply Subtype.ext
    simp [shrink]
  -- the image of a word
  have hword : ∀ v : FreeGroup (Fin 2), Φ (FreeGroup.lift (fun i => MulOpposite.op (mer i)) v).unop =
      Multiplicative.ofAdd (Circle.degree (Sphere3.toCircle.comp G₀) * Multiplicative.toAdd
        (FreeGroup.lift (fun k : Fin 2 => Multiplicative.ofAdd (Pi.single k (1 : ℤ) : Fin 2 → ℤ))
          v) 0) := by
    intro v
    induction v using FreeGroup.induction_on with
    | C1 =>
      rw [_root_.map_one, MulOpposite.unop_one, _root_.map_one, _root_.map_one, toAdd_one,
        Pi.zero_apply, mul_zero, ofAdd_zero]
    | of k =>
      fin_cases k
      · simp [hΦ₀]
      · simp [hΦ₁]
    | inv_of k ih =>
      rw [_root_.map_inv, MulOpposite.unop_inv, _root_.map_inv, ih, ← ofAdd_neg, _root_.map_inv,
        toAdd_inv, Pi.neg_apply, mul_neg]
    | mul u v hu hv =>
      have e : ∀ a b : Multiplicative (Fin 2 → ℤ), Multiplicative.toAdd (a * b) 0 =
          Multiplicative.toAdd a 0 + Multiplicative.toAdd b 0 := fun _ _ => rfl
      rw [_root_.map_mul (FreeGroup.lift _), MulOpposite.unop_mul, _root_.map_mul Φ, hu, hv,
        _root_.map_mul (FreeGroup.lift _) u v, e, mul_add, ofAdd_add, mul_comm]
  have hcong' := Subgroup.map_eq_one_of_mem_lowerCentralSeries Φ (by omega) (hcong 1)
  rw [_root_.map_mul, _root_.map_inv, inv_mul_eq_one, hword, hΦl] at hcong'
  have hmul := Multiplicative.ofAdd.injective hcong'
  rw [← milnorMu_pair w 0 1] at hmul
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h
  · rwa [h, one_mul] at hmul
  · exact absurd h hk

/-- The complex Hopf link does have words: so the value above is not vacuous. -/
theorem exists_isMilnorWords_complexHopf :
    ∃ w, IsMilnorWords (fun i => Kirby.complexHopf i) 2 w ∧ milnorMu w [0, 1] = 1 := by
  have x : Kirby.complexHopf.complement :=
    (Tube.exists_isZeroFramed_preservesOrientation_sphere Kirby.complexHopf isOpen_univ
      (Set.subset_univ _)).choose.basePoint 0
  obtain ⟨w, hw⟩ := (exists_isPeripheralSystem_and_isMilnorWords x 2).2
  exact ⟨w, hw, milnorMu_complexHopf 2 le_rfl w hw⟩

/-- Non-example: the empty words are not words of the longitudes of the Hopf link. -/
theorem not_isMilnorWords_one_complexHopf :
    ¬ IsMilnorWords (fun i => Kirby.complexHopf i) 2 (fun _ => 1) := by
  intro h
  have h1 := milnorMu_complexHopf 2 le_rfl _ h
  rw [milnorMu_pair] at h1
  simp at h1

end Hopf

/-! ### A link of Borromean type -/

section Borromean

open CommutatorLink

/-- Value, for all choices, where the order of the letters matters: every family of words of the
longitudes of the link of Borromean type for a truncation `q ≥ 3` has `μ(123) = 1`, and
`μ(13) = μ(23) = 0`. -/
theorem milnorMu_commutatorLink (q : ℕ) (hq : 3 ≤ q) (w : Fin 3 → FreeGroup (Fin 3))
    (hw : IsMilnorWords (fun i => link i) q w) :
    milnorMu w [0, 1, 2] = 1 ∧ milnorMu w [0, 2] = 0 ∧ milnorMu w [1, 2] = 0 := by
  obtain ⟨x, mer, lon, hsys, hcong⟩ := hw
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_values x
  have hv : ∀ i, (i = 0 → (ψ (mer i)).a ≠ 0 ∧ (ψ (mer i)).a ≠ 1 ∧ (ψ (mer i)).b = 0) ∧
      (i = 1 → (ψ (mer i)).a = 0 ∧ (ψ (mer i)).b ≠ 0 ∧ (ψ (mer i)).b ≠ 1) ∧
      (i = 2 → ψ (mer i) = 1 ∧ ψ (lon i) = ⟨0, 0, -1⟩) := fun i => by
    obtain ⟨ν, h, hd, θ, γ, hθ, hL, -, hm, hl⟩ := hsys i
    exact hψ i ν h hd θ hθ hL (h.isTube.linkTorus hd) (fun _ => rfl) γ (mer i) (lon i) hm hl
  obtain ⟨a0, a1, b0⟩ := (hv 0).1 rfl
  obtain ⟨a10, b10, b11⟩ := (hv 1).2.1 rfl
  obtain ⟨hm2, hl2⟩ := (hv 2).2.2 rfl
  -- a word read from left to right is a word in the inverses of the images
  let H : Fin 3 → HeisenbergInt := fun i => (ψ (mer i))⁻¹
  let K : (FundamentalGroup ↥(⋃ j, Set.range (link j))ᶜ x)ᵐᵒᵖ →* HeisenbergInt :=
    MonoidHom.mk' (fun g => (ψ g.unop)⁻¹) fun g g' => by
      rw [MulOpposite.unop_mul, _root_.map_mul, mul_inv_rev]
  have hK : K.comp (FreeGroup.lift fun i => MulOpposite.op (mer i)) = FreeGroup.lift H :=
    FreeGroup.ext_hom _ _ fun i => by simp [K, H]
  have h2 := HeisenbergInt.map_eq_one_of_mem_lowerCentralSeries ψ (by omega) (hcong 2)
  rw [_root_.map_mul, _root_.map_inv, inv_mul_eq_one, hl2] at h2
  have hlift : FreeGroup.lift H (w 2) = ⟨0, 0, 1⟩ := by
    rw [← hK]
    show (ψ _)⁻¹ = _
    rw [h2]
    ext <;> simp [HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]
  obtain ⟨z0, z1, hprod⟩ := wordCoeff_of_lift_eq H
    ⟨by simpa [H, HeisenbergInt.inv_a] using a0, by simpa [H, HeisenbergInt.inv_b] using b0⟩
    ⟨by simpa [H, HeisenbergInt.inv_a] using a10, by simpa [H, HeisenbergInt.inv_b] using b10⟩
    (by simp [H, hm2]) (w 2) hlift
  refine ⟨?_, (milnorMu_append w [0] (by simp) 2).trans z0,
    (milnorMu_append w [1] (by simp) 2).trans z1⟩
  have hμ : milnorMu w [0, 1, 2] = _ := milnorMu_append w [0, 1] (by simp) 2
  rw [← hμ] at hprod
  simp only [H, HeisenbergInt.inv_a, HeisenbergInt.inv_b] at hprod
  obtain ⟨hk, hc⟩ | ⟨hk, hc⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hprod
  · obtain ⟨ea, eb⟩ | ⟨ea, eb⟩ := Int.eq_one_or_neg_one_of_mul_eq_one' hk
    · exact hc
    · omega
  · obtain ⟨ea, eb⟩ | ⟨ea, eb⟩ := Int.eq_one_or_neg_one_of_mul_eq_neg_one' hk <;> omega

/-- Value: on the link of Borromean type the other order has the other sign, `μ(213) = -1`. -/
theorem milnorMu_commutatorLink_swap (q : ℕ) (hq : 3 ≤ q) (w : Fin 3 → FreeGroup (Fin 3))
    (hw : IsMilnorWords (fun i => link i) q w) : milnorMu w [1, 0, 2] = -1 := by
  obtain ⟨h1, h2, -⟩ := milnorMu_commutatorLink q hq w hw
  have h := milnorMu_shuffle w (2 : Fin 3) (show (0 : Fin 3) ≠ 1 by decide)
  rw [h1, h2, zero_mul] at h
  omega

/-- The link of Borromean type does have words, so the value above is not vacuous. -/
theorem exists_isMilnorWords_commutatorLink :
    ∃ w, IsMilnorWords (fun i => link i) 3 w ∧ milnorMu w [0, 1, 2] = 1 := by
  have x : link.complement :=
    (Tube.exists_isZeroFramed_preservesOrientation_sphere link isOpen_univ
      (Set.subset_univ _)).choose.basePoint 0
  obtain ⟨w, hw⟩ := (exists_isPeripheralSystem_and_isMilnorWords x 3).2
  exact ⟨w, hw, (milnorMu_commutatorLink 3 le_rfl w hw).1⟩

end Borromean

/-! ### Properties of all peripheral systems -/

section Properties

variable {m : ℕ} {L : Fin m → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {x : ↥(⋃ j, Set.range (L j))ᶜ}
  {mer lon : Fin m → FundamentalGroup ↥(⋃ j, Set.range (L j))ᶜ x}

/-- The meridian and the longitude of one component commute: they lie on one torus and are
carried along one path. -/
theorem commute_mer_lon (h : IsPeripheralSystem L mer lon) (i : Fin m) :
    Commute (mer i) (lon i) := by
  obtain ⟨ν, hν, hd, θ, γ, -, -, -, hm, hl⟩ := h i
  rw [← hm, ← hl]
  refine Commute.map ?_ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ)
  exact (FundamentalGroup.torus_commute (f := hν.isTube.linkTorus hd)
    (hν.isTube.linkTorus hd).continuous 1 1
    ((torusParallelLoop (1, 1)).map (hν.isTube.linkTorus hd).continuous)
    ((torusMeridianLoop (1, 1)).map (hν.isTube.linkTorus hd).continuous)
    (fun _ => rfl) (fun _ => rfl)).symm

/-- The paths of different components are independent: changing the path of each component by
its own path to a new base point gives a peripheral system there. -/
theorem isPeripheralSystem_transport (h : IsPeripheralSystem L mer lon)
    {y : ↥(⋃ j, Set.range (L j))ᶜ} (δ : Fin m → Path x y) :
    IsPeripheralSystem L (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i) (mer i))
      (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i) (lon i)) := by
  intro i
  obtain ⟨ν, hν, hd, θ, γ, hθ, hL, hz, hm, hl⟩ := h i
  refine ⟨ν, hν, hd, θ, γ.trans (δ i), hθ, hL, hz, ?_, ?_⟩
  · show _ = FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i) (mer i)
    rw [← hm]
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _
  · show _ = FundamentalGroup.fundamentalGroupMulEquivOfPath (δ i) (lon i)
    rw [← hl]
    exact FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _

/-- Words for a truncation are words for every smaller one. -/
theorem isMilnorWords_of_le {w : Fin m → FreeGroup (Fin m)} {q q' : ℕ} (hq : q' ≤ q)
    (h : IsMilnorWords L q w) : IsMilnorWords L q' w := by
  obtain ⟨x, mer, lon, hs, hc⟩ := h
  exact ⟨x, mer, lon, hs, fun j =>
    (Subgroup.lowerCentralSeries_antitone _ (by omega : q' - 1 ≤ q - 1)) (hc j)⟩

/-- For `q = 1` nothing is asked of the words, since `G_1` is the whole group. -/
theorem isMilnorWords_one (h : IsPeripheralSystem L mer lon) (w : Fin m → FreeGroup (Fin m)) :
    IsMilnorWords L 1 w :=
  ⟨x, mer, lon, h, fun j => by simp⟩

/-- Value: the great circle is unknotted and the longitude is the preferred one, so in every
peripheral system of the great circle the longitude is trivial. -/
theorem lon_greatCircle {K : Fin 1 → ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hK : Set.range (K 0) = Sphere3.greatCircle) {x : ↥(⋃ j, Set.range (K j))ᶜ}
    {mer lon : Fin 1 → FundamentalGroup ↥(⋃ j, Set.range (K j))ᶜ x}
    (h : IsPeripheralSystem K mer lon) : lon 0 = 1 := by
  obtain ⟨ν, hν, hd, θ, γ, -, -, hz, -, hl⟩ := h 0
  have hpar : hν.isTube.parallel (1, 1) = 1 := by
    apply (Sphere3.groupEquivOfEq hK _).injective
    rw [_root_.map_one]
    have := congrArg (Abelianization.lift (Sphere3.groupEquivOfEq hK _).toMonoidHom) hz
    rwa [_root_.map_one, Abelianization.lift_apply_of] at this
  let back : C(↥(Set.range (K 0))ᶜ, ↥(⋃ j, Set.range (K j))ᶜ) :=
    ⟨fun y => ⟨y.1, fun hy => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      exact y.2 ((Subsingleton.elim j 0 : j = 0) ▸ hj)⟩, by fun_prop⟩
  have e : FundamentalGroup.map (hν.isTube.linkTorus hd) (1, 1)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1)))) =
      FundamentalGroup.map back (hν.isTube.boundaryTorus (1, 1)) (hν.isTube.parallel (1, 1)) :=
    rfl
  rw [← hl, e, hpar, _root_.map_one]
  exact _root_.map_one _

open SphereTube in
/-- Non-example: on the great circle a meridian has linking number one with the circle, so it
cannot stand as the longitude too, while it is the meridian of a peripheral system. -/
theorem exists_not_isPeripheralSystem_greatCircle :
    ∃ (x : ↥(⋃ j, Set.range (greatCircle j))ᶜ)
      (mer lon : Fin 1 → FundamentalGroup ↥(⋃ j, Set.range (greatCircle j))ᶜ x),
      IsPeripheralSystem (fun i => greatCircle i) mer lon ∧
        ¬ IsPeripheralSystem (fun i => greatCircle i) mer mer := by
  refine ⟨(tube 0).basePoint 0, _, _, isPeripheralSystem_of_tube (tube 0)
    ((tube_isZeroFramed_iff 0).2 rfl) (preservesOrientation_tube 0) ((tube 0).basePoint 0)
    (fun i => (Path.refl ((tube 0).basePoint 0)).cast
      (congrArg (tube 0).basePoint (Subsingleton.elim i 0)) rfl), fun h => ?_⟩
  have h1 : (tube 0).meridianClass 0 = 1 :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm.trans
      (lon_greatCircle (range_greatCircle 0) h)
  have h2 := groupEquiv_meridian_of_preservesOrientation (tube 0) (preservesOrientation_tube 0)
    ((tube 0).torusLoop 0 1 0) (fun s => by
      show tube 0 0 (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
        Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) = _
      simp)
  change groupEquiv _ ((tube 0).meridianClass 0) = _ at h2
  rw [h1] at h2
  have h3 : (1 : Multiplicative ℤ) = Multiplicative.ofAdd 1 :=
    (MulEquiv.map_one _).symm.trans h2
  exact absurd (congrArg Multiplicative.toAdd h3) (by decide)

end Properties

/-! ### Link with `Knot.Link.IsMilnorNumber` -/

section Link

open GradedCompletion

/-- The homomorphism that deletes the last letter. -/
def killLast (m : ℕ) : FreeGroup (Fin (m + 1)) →* FreeGroup (Fin m) :=
  FreeGroup.lift (Fin.lastCases 1 fun k => of k)

/-- Deleting a letter does not change the coefficients of the monomials without it. -/
theorem wordCoeff_killLast {m : ℕ} (v : FreeGroup (Fin (m + 1))) :
    ∀ J : List (Fin m), FreeAlgebra.wordCoeff ℤ (J.map Fin.castSucc)
      (FreeGroup.magnus ℤ (Fin (m + 1)) v :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin (m + 1)))) =
      FreeAlgebra.wordCoeff ℤ J (FreeGroup.magnus ℤ (Fin m) (killLast m v) :
        GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) := by
  classical
  have hlet : ∀ (n : ℕ) (k : Fin n) (J : List (Fin n)), FreeAlgebra.wordCoeff ℤ J
      (FreeGroup.magnus ℤ (Fin n) (of k) : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))) =
      if J = [] ∨ J = [k] then 1 else 0 := by
    intro n k J
    rw [FreeAlgebra.wordCoeff, FreeGroup.component_magnus_of ℤ (Fin n) k J.length]
    rcases J with _ | ⟨a, _ | ⟨b, J⟩⟩
    · simpa using FreeAlgebra.repr_one_nil (R := ℤ) (X := Fin n)
    · have h1 : (FreeAlgebra.ι ℤ k : FreeAlgebra ℤ (Fin n)) =
          FreeAlgebra.ι ℤ k * 1 := (mul_one _).symm
      rw [List.length_singleton, if_neg one_ne_zero, if_pos rfl, h1]
      by_cases hak : a = k
      · subst hak
        rw [FreeAlgebra.repr_ι_mul_cons, FreeAlgebra.repr_one_nil]
        simp
      · rw [FreeAlgebra.repr_ι_mul_of_ne ℤ k [a] (fun u hu => hak (List.cons.inj hu).1)]
        simp [hak]
    · simp
  have hmul : ∀ (n : ℕ) (J : List (Fin n))
      (A B : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))),
      FreeAlgebra.wordCoeff ℤ J (A * B) = ∑ i ∈ Finset.range (J.length + 1),
        FreeAlgebra.wordCoeff ℤ (J.take i) A * FreeAlgebra.wordCoeff ℤ (J.drop i) B := by
    intro n J A B
    have := FreeAlgebra.wordCoeffL_mul (R := ℤ) (FreeMonoid.ofList J) A B
    simp only [FreeAlgebra.wordCoeffL_eq_wordCoeff] at this
    exact this
  have hone : ∀ (n : ℕ) (J : List (Fin n)), FreeAlgebra.wordCoeff ℤ J
      (1 : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin n))) = if J = [] then 1 else 0 := by
    intro n J
    have := FreeAlgebra.wordCoeffL_one ℤ (FreeMonoid.ofList J)
    rw [FreeAlgebra.wordCoeffL_eq_wordCoeff] at this
    refine this.trans (if_congr ⟨fun h => congrArg FreeMonoid.toList h, fun h => ?_⟩ rfl rfl)
    subst h
    rfl
  induction v using FreeGroup.induction_on with
  | C1 =>
    intro J
    rw [_root_.map_one, _root_.map_one, _root_.map_one, Units.val_one, Units.val_one, hone, hone]
    simp
  | of k =>
    intro J
    induction k using Fin.lastCases with
    | last =>
      rw [killLast, FreeGroup.lift_apply_of, Fin.lastCases_last, _root_.map_one, Units.val_one,
        hlet, hone]
      have : ∀ a : Fin m, a.castSucc ≠ Fin.last m := fun a => (Fin.castSucc_lt_last a).ne
      rcases J with _ | ⟨a, J⟩ <;> simp [this]
    | cast k =>
      rw [killLast, FreeGroup.lift_apply_of, Fin.lastCases_castSucc, hlet, hlet]
      rcases J with _ | ⟨a, J⟩ <;> simp [Fin.castSucc_inj]
  | inv_of k ih =>
    intro J
    induction J using List.reverseRecOn with
    | nil =>
      rw [List.map_nil, FreeGroup.wordCoeff_nil_magnus, FreeGroup.wordCoeff_nil_magnus]
    | append_singleton J a hJ =>
      -- both sides solve the same recursion for the inverse of a series
      have h1 := hmul (m + 1) ((J ++ [a]).map Fin.castSucc)
        (FreeGroup.magnus ℤ _ (of k)⁻¹ : GradedCompletion (FreeAlgebra.gradedPart ℤ _))
        (FreeGroup.magnus ℤ _ (of k) : GradedCompletion (FreeAlgebra.gradedPart ℤ _))
      have h2 := hmul m (J ++ [a])
        (FreeGroup.magnus ℤ _ (killLast m (of k)⁻¹) : GradedCompletion (FreeAlgebra.gradedPart ℤ _))
        (FreeGroup.magnus ℤ _ (killLast m (of k)) : GradedCompletion (FreeAlgebra.gradedPart ℤ _))
      rw [← Units.val_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, Units.val_one,
        hone, if_neg (by simp), List.length_map, Finset.sum_range_succ] at h1
      rw [← Units.val_mul, ← _root_.map_mul, ← _root_.map_mul, inv_mul_cancel, _root_.map_one,
        _root_.map_one, Units.val_one, hone, if_neg (by simp), Finset.sum_range_succ] at h2
      have e : ∀ i ∈ Finset.range (J ++ [a]).length,
          FreeAlgebra.wordCoeff ℤ (((J ++ [a]).map Fin.castSucc).take i)
              (FreeGroup.magnus ℤ _ (of k)⁻¹ : GradedCompletion (FreeAlgebra.gradedPart ℤ _)) *
            FreeAlgebra.wordCoeff ℤ (((J ++ [a]).map Fin.castSucc).drop i)
              (FreeGroup.magnus ℤ _ (of k) : GradedCompletion (FreeAlgebra.gradedPart ℤ _)) =
          FreeAlgebra.wordCoeff ℤ ((J ++ [a]).take i)
              (FreeGroup.magnus ℤ _ (killLast m (of k)⁻¹) :
                GradedCompletion (FreeAlgebra.gradedPart ℤ _)) *
            FreeAlgebra.wordCoeff ℤ ((J ++ [a]).drop i)
              (FreeGroup.magnus ℤ _ (killLast m (of k)) :
                GradedCompletion (FreeAlgebra.gradedPart ℤ _)) := by
        intro i hi
        rw [← List.map_take, ← List.map_drop, ih]
        have hi' : i ≤ J.length := by simpa [Nat.lt_succ_iff] using Finset.mem_range.1 hi
        rw [List.take_append_of_le_length hi']
        rcases Nat.lt_or_ge i J.length with h | h
        · -- the letter has at most one variable, so only short tails count
          rw [List.drop_append_of_le_length hi']
          obtain ⟨b, c, t, hbc⟩ : ∃ b c t, J.drop i ++ [a] = b :: c :: t := by
            rcases hd : J.drop i with _ | ⟨b, _ | ⟨c, t⟩⟩
            · have := congrArg List.length hd
              simp at this
              omega
            · exact ⟨b, a, [], rfl⟩
            · exact ⟨b, c, t ++ [a], rfl⟩
          rw [hbc]
          have z : FreeAlgebra.wordCoeff ℤ (b :: c :: t) (FreeGroup.magnus ℤ (Fin m)
              (killLast m (of k)) : GradedCompletion (FreeAlgebra.gradedPart ℤ (Fin m))) = 0 := by
            rw [← ih, hlet]
            simp
          rw [z, mul_zero, mul_zero]
        · obtain rfl : i = J.length := le_antisymm hi' h
          rw [List.take_length, hJ]
      rw [Finset.sum_congr rfl e] at h1
      have hlast : ∀ (n : ℕ) (v : List (Fin n)) (y : FreeGroup (Fin n)),
          FreeAlgebra.wordCoeff ℤ (v.drop v.length)
            (FreeGroup.magnus ℤ _ y : GradedCompletion (FreeAlgebra.gradedPart ℤ _)) = 1 := by
        intro n v y
        rw [List.drop_length, FreeGroup.wordCoeff_nil_magnus]
      rw [← List.length_map Fin.castSucc, List.take_length] at h1
      rw [hlast, mul_one] at h1
      rw [List.take_length, hlast, mul_one] at h2
      rw [List.length_map] at h1
      linarith
  | mul g h hg hh =>
    intro J
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, Units.val_mul, Units.val_mul, hmul, hmul,
      List.length_map]
    exact Finset.sum_congr rfl fun i _ => by rw [← List.map_take, ← List.map_drop, hg, hh]

/-- A homomorphism that kills the last meridian sends the image of a word to the image of the
word without the last letter. -/
theorem unop_lift_killLast {m : ℕ} {G H : Type*} [Group G] [Group H] (Φ : G →* H)
    (M : Fin (m + 1) → G) (N : Fin m → H) (hN : ∀ k, N k = Φ (M k.castSucc))
    (hlast : Φ (M (Fin.last m)) = 1) (v : FreeGroup (Fin (m + 1))) :
    Φ (FreeGroup.lift (fun i => MulOpposite.op (M i)) v).unop =
      (FreeGroup.lift (fun k => MulOpposite.op (N k)) (killLast m v)).unop := by
  have h : (MonoidHom.op Φ).comp (FreeGroup.lift fun i => MulOpposite.op (M i)) =
      (FreeGroup.lift fun k => MulOpposite.op (N k)).comp (killLast m) := by
    apply FreeGroup.ext_hom
    intro i
    induction i using Fin.lastCases with
    | last => simp [killLast, hlast]
    | cast k => simp [killLast, hN]
  exact congrArg MulOpposite.unop (DFunLike.congr_fun h v)

set_option maxHeartbeats 400000 in
/-- Link with `Knot.Link.IsMilnorNumber`: for every smooth link of `m + 1` components and every
non-empty sequence `K` of the first `m` indices, some words of the longitudes modulo a term
deep enough give a value of `μ_{K, m + 1}` in that sense. -/
theorem exists_isMilnorWords_isMilnorNumber {m : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)) (K : List (Fin m))
    (hK : K ≠ []) :
    ∃ w, IsMilnorWords (fun i => L i) (K.length + 1) w ∧
      L.IsMilnorNumber K (milnorMu w (K.map Fin.castSucc ++ [Fin.last m])) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨T, hz, hT, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  let x : L.complement := T.basePoint (Fin.last m)
  let γ : ∀ i, Path (T.basePoint i) x := fun i => PathConnectedSpace.somePath _ _
  have hsys := isPeripheralSystem_of_tube T hz hT x γ
  have hmer : ∀ i, L.IsMeridian i
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i)) :=
    fun i => ⟨T, hT, γ i, rfl⟩
  choose w hw using fun j => Link.exists_unop_lift_inv_mul_mem_lowerCentralSeries
    (fun i => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i)) hmer
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ j) (T.parallelClass j)) (K.length + 1 - 1)
  refine ⟨w, ⟨x, _, _, hsys, hw⟩, ?_⟩
  let ι : C(L.complement, L.initSublink.complement) :=
    ⟨fun y => ⟨y.1, (L.initSublink.mem_complement _).2 fun i t h =>
      (L.mem_complement _).1 y.2 i.castSucc t h⟩, by fun_prop⟩
  let T' : Tube L.initSublink := T.relabel Fin.castSuccEmb fun _ => false
  have hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Tube.preservesOrientation_sphere_iff T').2 fun j p =>
      (Tube.preservesOrientation_sphere_iff T).1 hT j.castSucc p
  let Φ := FundamentalGroup.map ι x
  let M : Fin (m + 1) → FundamentalGroup L.complement x := fun i =>
    FundamentalGroup.fundamentalGroupMulEquivOfPath (γ i) (T.meridianClass i)
  let mer' : Fin m → FundamentalGroup L.initSublink.complement (ι x) := fun k => Φ (M k.castSucc)
  have hmer' : ∀ k, L.initSublink.IsMeridian k (mer' k) := fun k =>
    ⟨T', hT', (γ k.castSucc).map ι.continuous,
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath ι (γ k.castSucc)
        (T.meridianClass k.castSucc)).symm⟩
  -- the meridian of the last component dies
  have hlastmer : Φ (M (Fin.last m)) = 1 := by
    show Φ (FundamentalGroup.fundamentalGroupMulEquivOfPath _ _) = 1
    have h0 : FundamentalGroup.map ι (T.basePoint (Fin.last m)) (T.meridianClass (Fin.last m))
        = 1 := by
      let D : C(ℂ, L.initSublink.complement) :=
        ⟨fun z => ⟨T (Fin.last m) (0, z), (L.initSublink.mem_complement _).2 fun i t ht => by
          have ht' : T i.castSucc (t, 0) = T (Fin.last m) (0, z) := by
            rw [T.core]
            exact ht
          exact (Fin.castSucc_lt_last i).ne (T.injective ht').1⟩,
          ((T.continuous _).comp (by fun_prop)).subtype_mk _⟩
      have hy : ι (T.basePoint (Fin.last m)) = D 1 := rfl
      have h2 := (SimplyConnectedSpace.paths_homotopic Tube.circleLoop (Path.refl (1 : ℂ))).map D
      have e1 : (T.torusLoop (Fin.last m) 1 0).map ι.continuous =
          (Tube.circleLoop.map D.continuous).cast hy hy := by
        refine Path.ext (funext fun s => Subtype.ext ?_)
        show T _ (((0 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((1 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
          T _ (0, Complex.exp (2 * Real.pi * s * Complex.I))
        simp
      have e2 : Path.refl (ι (T.basePoint (Fin.last m))) =
          ((Path.refl (1 : ℂ)).map D.continuous).cast hy hy :=
        Path.ext (funext fun s => rfl)
      have h1 : ((T.torusLoop (Fin.last m) 1 0).map ι.continuous).Homotopic (Path.refl _) := by
        rw [e1, e2]
        exact h2
      exact Quotient.sound h1
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, h0, _root_.map_one]
  -- the parallel is freely homotopic to the component in the smaller link
  let H : C(I × I, L.initSublink.complement) :=
    ⟨fun p => ⟨T (Fin.last m) (2 * Real.pi * p.2, ((p.1 : ℝ) : ℂ)),
      (L.initSublink.mem_complement _).2 fun i t ht => by
        have ht' : T i.castSucc (t, 0) = T (Fin.last m) (2 * Real.pi * p.2, ((p.1 : ℝ) : ℂ)) := by
          rw [T.core]
          exact ht
        exact (Fin.castSucc_lt_last i).ne (T.injective ht').1⟩,
      ((T.continuous _).comp (by fun_prop)).subtype_mk _⟩
  have hH0 : H (0, 0) = L.lastPoint 0 := by
    apply Subtype.ext
    show T (Fin.last m) (2 * Real.pi * ((0 : I) : ℝ), (((0 : I) : ℝ) : ℂ)) = L (Fin.last m) 0
    simp [T.core]
  have hH1 : H (1, 0) = ι (T.basePoint (Fin.last m)) := by
    apply Subtype.ext
    show T (Fin.last m) (2 * Real.pi * ((0 : I) : ℝ), (((1 : I) : ℝ) : ℂ)) = T (Fin.last m) (0, 1)
    simp
  let η : Path (L.lastPoint 0) (ι (T.basePoint (Fin.last m))) :=
    { toFun := fun r => H (r, 0)
      continuous_toFun := by fun_prop
      source' := hH0
      target' := hH1 }
  have hη := FundamentalGroup.transport_of_freeHomotopy H (fun r => by
      apply Subtype.ext
      show T (Fin.last m) (2 * Real.pi * ((0 : I) : ℝ), _) =
        T (Fin.last m) (2 * Real.pi * ((1 : I) : ℝ), _)
      simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one]
      have := T.periodic (Fin.last m) 0 (((r : ℝ)) : ℂ)
      rw [zero_add] at this
      exact this.symm)
    (L.lastLoop 0) ((T.torusLoop (Fin.last m) 0 1).map ι.continuous) η
    (fun s => by
      apply Subtype.ext
      show L (Fin.last m) (0 + 2 * Real.pi * s) =
        T (Fin.last m) (2 * Real.pi * s, (((0 : I) : ℝ) : ℂ))
      simp [T.core])
    (fun s => by
      apply Subtype.ext
      show T (Fin.last m) (((1 : ℤ) : ℝ) * (2 * Real.pi * s),
          Complex.exp (((0 : ℤ) : ℂ) * (2 * Real.pi * s) * Complex.I)) =
        T (Fin.last m) (2 * Real.pi * s, (((1 : I) : ℝ) : ℂ))
      simp)
    (fun r => rfl)
  have hlon : Φ (FundamentalGroup.fundamentalGroupMulEquivOfPath (γ (Fin.last m))
      (T.parallelClass (Fin.last m))) = FundamentalGroup.fundamentalGroupMulEquivOfPath
        (η.trans ((γ (Fin.last m)).map ι.continuous))
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L.lastLoop 0))) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hη,
      FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    rfl
  have hlift := unop_lift_killLast Φ M mer' (fun k => rfl) hlastmer
  refine ⟨ι x, mer', 0, η.trans ((γ (Fin.last m)).map ι.continuous), K.length + 1,
    killLast m (w (Fin.last m)), hmer', List.length_pos_iff.2 hK, Nat.lt_succ_self _, ?_, ?_⟩
  · have h1 := Subgroup.mem_map_of_mem Φ (hw (Fin.last m))
    rw [Subgroup.map_lowerCentralSeries] at h1
    have h2 := Subgroup.lowerCentralSeries_mono _ le_top h1
    rw [_root_.map_mul, _root_.map_inv, hlon] at h2
    rw [← hlift]
    exact h2
  · have h := wordCoeff_killLast (w (Fin.last m)) K
    rw [milnorMu_append w _ (by simpa using hK)]
    exact h.symm

end Link

end Knot.MilnorMuTests
