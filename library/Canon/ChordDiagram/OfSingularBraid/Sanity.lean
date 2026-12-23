import Canon.ChordDiagram.OfSingularBraid
import Canon.Lemmas.Braid.DiagramClass
import Canon.Lemmas.Braid.VassilievExamples
import Canon.Lemmas.ChordDiagram.OfSingularBraid
import Canon.Lemmas.ChordDiagram.ThreeStrands

/-!
# Tests for the chord diagram of a singular braid

The values of the chord diagram on braids and on the elementary singular braids, the rules
that determine it, the number of its chords, the diagrams that arise from singular braids with
trivial permutation, its values on some singular braids on three strands, and singular braids
that it tells apart.
-/

namespace Braid.SingularBraidMonoid.chordDiagram.Sanity

open ChordDiagram BraidGroup

variable {k : Type*} [CommRing k] {n : ℕ}

/-! ### Values and rules -/

/-- A braid without double points has the empty chord diagram. -/
theorem ofBraid_eq_one (b : BraidGroup n) : chordDiagram k n (ofBraid n b) = 1 :=
  chordDiagram_ofBraid k b

/-- Value: the chord diagram of the elementary singular braid `τ i` has the single chord
`u_{i,i+1}`. -/
theorem τ_eq_chord (i : Fin (n - 1)) :
    chordDiagram k n (τ i) =
      HorizontalAlgebra.chord k (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
        (by simp [Fin.ext_iff]) :=
  chordDiagram_τ k i

/-- A double point `τ i` after the singular braid `x` adds, below the diagram of `x`, the chord
joining the two strands that sit at the positions `i` and `i + 1` after `x`; they are the
strands that start at the images of `i` and `i + 1` under the permutation of `x`. -/
theorem mul_τ (x : SingularBraidMonoid n) (i : Fin (n - 1)) :
    chordDiagram k n (x * τ i) =
      chordDiagram k n x *
        HorizontalAlgebra.chord k (toPerm n x ⟨i.val, by omega⟩)
          (toPerm n x ⟨i.val + 1, by omega⟩)
          (fun h => by simpa [Fin.ext_iff] using (toPerm n x).injective h) :=
  chordDiagram_mul_τ k x i

/-- A braid after the singular braid `x` adds no chord. -/
theorem mul_ofBraid (x : SingularBraidMonoid n) (b : BraidGroup n) :
    chordDiagram k n (x * ofBraid n b) = chordDiagram k n x :=
  chordDiagram_mul_ofBraid k x b

/-- The three rules determine the chord diagram: a function on singular braids that is `1` on
the empty braid, does not change when a braid is added below, and gains the chord of the two
strands that meet when a double point is added below, is the chord diagram. -/
theorem eq_of_rules (f : SingularBraidMonoid n → HorizontalAlgebra k n) (h1 : f 1 = 1)
    (hb : ∀ (x : SingularBraidMonoid n) (b : BraidGroup n), f (x * ofBraid n b) = f x)
    (hτ : ∀ (x : SingularBraidMonoid n) (i : Fin (n - 1)),
      f (x * τ i) = f x *
        HorizontalAlgebra.chord k (toPerm n x ⟨i.val, by omega⟩)
          (toPerm n x ⟨i.val + 1, by omega⟩)
          (fun h => by simpa [Fin.ext_iff] using (toPerm n x).injective h))
    (x : SingularBraidMonoid n) : f x = chordDiagram k n x := by
  induction x using induction_on_right with
  | one => rw [h1, chordDiagram_one]
  | braid x b ih => rw [hb, ih, chordDiagram_mul_ofBraid]
  | tau x i ih => rw [hτ, ih, chordDiagram_mul_τ]

/-- A braid on top of the singular braid `x` permutes the strands of the diagram of `x`: the
chords keep their order, and the chord joining the strands that start, in `x`, at `i` and `j`
now joins the strands that start at the images of `i` and `j` under the permutation of the
braid. -/
theorem ofBraid_mul (b : BraidGroup n) (x : SingularBraidMonoid n) :
    chordDiagram k n (ofBraid n b * x) =
      HorizontalAlgebra.permute k (BraidGroup.toPerm n b) (chordDiagram k n x) :=
  chordDiagram_ofBraid_mul k b x

/-- The chord diagram of a product is the product of the chord diagrams when the first factor
is a pure singular braid. -/
theorem mul_of_pure {x : SingularBraidMonoid n} (hx : toPerm n x = 1)
    (y : SingularBraidMonoid n) :
    chordDiagram k n (x * y) = chordDiagram k n x * chordDiagram k n y :=
  chordDiagram_mul_of_toPerm_eq_one k hx y

/-- The chord diagram does not see the crossings: changing a crossing `σ i` inside a singular
braid into `(σ i)⁻¹` does not change the diagram. -/
theorem crossing_change (x y : SingularBraidMonoid n) (i : Fin (n - 1)) :
    chordDiagram k n (x * ofBraid n (σ i) * y) = chordDiagram k n (x * ofBraid n (σ i)⁻¹ * y) := by
  rw [chordDiagram_mul, chordDiagram_mul_ofBraid, chordDiagram_mul k (x * ofBraid n (σ i)⁻¹),
    chordDiagram_mul_ofBraid, map_mul, map_mul (toPerm n), toPerm_ofBraid, toPerm_ofBraid,
    toPerm_σ, toPerm_σ_inv]

/-- The chord diagram of a singular braid with `d` double points has `d` chords. -/
theorem mem_gradedPart (x : SingularBraidMonoid n) :
    chordDiagram k n x ∈ HorizontalAlgebra.gradedPart k n x.doublePoints :=
  chordDiagram_mem_gradedPart k x

/-- The chord diagram of the singular braid `τ i * τ i`, in which the strands `i` and `i + 1`
meet twice, is the square of the chord `u_{i,i+1}`. -/
theorem τ_mul_τ_self (i : Fin (n - 1)) :
    chordDiagram k n (τ i * τ i) =
      HorizontalAlgebra.chord k (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩
        (by simp [Fin.ext_iff]) ^ 2 := by
  rw [chordDiagram_mul_τ, chordDiagram_τ, pow_two, HorizontalAlgebra.chord_comm k ⟨i.val, _⟩]
  congr 2
  · rw [toPerm_τ, toPerm_σ_apply_left]
  · rw [toPerm_τ, toPerm_σ_apply_right]

/-- A singular braid with `d ≥ 1` double points is a product of `d` singular braids with one
double point each, and the chord diagram of each of them has one chord. -/
theorem exists_prod_one_chord (x : SingularBraidMonoid n) (hx : x.doublePoints ≠ 0) :
    ∃ l : List (SingularBraidMonoid n), l.length = x.doublePoints ∧ l.prod = x ∧
      ∀ y ∈ l, y.doublePoints = 1 ∧
        chordDiagram k n y ∈ HorizontalAlgebra.gradedPart k n 1 := by
  obtain ⟨l, hl, h1, hp⟩ := exists_prod_eq_of_doublePoints_ne_zero x hx
  exact ⟨l, hl, hp, fun y hy => ⟨h1 y hy, by
    rw [← h1 y hy]
    exact chordDiagram_mem_gradedPart k y⟩⟩

/-- Every diagram with chords on different levels arises: the diagram of a word of chords is the
chord diagram of a singular braid with trivial permutation that has one double point for each
chord of the word. -/
theorem exists_eq_ofWord (w : List (Chord n)) :
    ∃ s : SingularBraidMonoid n, toPerm n s = 1 ∧ s.doublePoints = w.length ∧
      chordDiagram k n s = HorizontalAlgebra.ofWord k w :=
  exists_singular_chordDiagram_eq_ofWord k w

/-! ### Singular braids on three strands -/

/-- Example: in `σ₁ τ₀ σ₁⁻¹` the strands that start at the positions `0` and `2` meet, so the
chord diagram is `u_02`. -/
theorem conj_example :
    chordDiagram k 3 (ofBraid 3 (σ 1) * τ 0 * ofBraid 3 (σ 1)⁻¹) =
      HorizontalAlgebra.chord k 0 2 (by decide) := by
  rw [chordDiagram_mul_ofBraid, chordDiagram_mul_τ, chordDiagram_ofBraid, one_mul]
  congr 1

/-- Example: after `σ₀ σ₁` the positions `0` and `1` hold the strands that start at `1` and
`2`, so the chord diagram of `σ₀ σ₁ τ₀` is `u_12`. -/
theorem cycle_example :
    chordDiagram k 3 (ofBraid 3 (σ 0 * σ 1) * τ 0) =
      HorizontalAlgebra.chord k 1 2 (by decide) := by
  rw [chordDiagram_mul_τ, chordDiagram_ofBraid, one_mul]
  congr 1

/-- Example: in `τ₀ τ₁` the strands `0` and `1` meet first, then the strands `0` and `2`: the
chord diagram is `u_01 u_02`, with the chord of the first double point on top. -/
theorem τ_zero_mul_τ_one :
    chordDiagram k 3 (τ 0 * τ 1) =
      HorizontalAlgebra.chord k 0 1 (by decide) * HorizontalAlgebra.chord k 0 2 (by decide) := by
  rw [chordDiagram_mul_τ, chordDiagram_τ]
  congr 2

/-- Example: in `τ₁ τ₀` the strands `1` and `2` meet first, then the strands `0` and `2`: the
chord diagram is `u_12 u_02`. -/
theorem τ_one_mul_τ_zero :
    chordDiagram k 3 (τ 1 * τ 0) =
      HorizontalAlgebra.chord k 1 2 (by decide) * HorizontalAlgebra.chord k 0 2 (by decide) := by
  rw [chordDiagram_mul_τ, chordDiagram_τ]
  congr 2

/-! ### What the chord diagram tells apart -/

/-- Non-example: over a nonzero ring the chord diagram of `τ i` is not the empty diagram. -/
theorem τ_ne_one [Nontrivial k] (i : Fin (n - 1)) : chordDiagram k n (τ i) ≠ 1 := by
  intro h
  rw [chordDiagram_τ] at h
  have h1 := congrArg (HorizontalAlgebra.liftCommute (k := k) (fun _ : Chord n => (0 : k))
    fun _ _ => Commute.all _ _) h
  rw [HorizontalAlgebra.chord, HorizontalAlgebra.liftCommute_ι, map_one] at h1
  exact zero_ne_one h1

/-- The chord diagram is not multiplicative on singular braids that are not pure: over a
nonzero ring the diagram `u_01 u_02` of `τ₀ τ₁` is not the product `u_01 u_12` of the diagrams
of `τ₀` and `τ₁`. -/
theorem τ_mul_τ_ne_mul [Nontrivial k] :
    chordDiagram k 3 (τ 0 * τ 1) ≠ chordDiagram k 3 (τ 0) * chordDiagram k 3 (τ 1) := by
  classical
  intro h
  have h0 : chordDiagram k 3 (τ 0) = HorizontalAlgebra.chord k 0 1 (by decide) :=
    chordDiagram_τ k 0
  have h1 : chordDiagram k 3 (τ 1) = HorizontalAlgebra.chord k 1 2 (by decide) :=
    chordDiagram_τ k 1
  rw [τ_zero_mul_τ_one, h0, h1] at h
  have h2 := congrArg (HorizontalAlgebra.liftCommute (k := k)
    (fun c : Chord 3 => if c = Chord.mk 1 2 (by decide) then (0 : k) else 1)
    fun _ _ => Commute.all _ _) h
  simp only [map_mul, HorizontalAlgebra.chord, HorizontalAlgebra.liftCommute_ι] at h2
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial, mul_one, mul_zero] at h2
  exact one_ne_zero h2

/-- The chord diagram tells `τ₀ τ₁` and `τ₁ τ₀` apart, over a nonzero ring: the first chord
joins the strands `0` and `1` in one, and the strands `1` and `2` in the other. -/
theorem τ_mul_τ_ne_swap [Nontrivial k] :
    chordDiagram k 3 (τ 0 * τ 1) ≠ chordDiagram k 3 (τ 1 * τ 0) := by
  classical
  intro h
  rw [τ_zero_mul_τ_one, τ_one_mul_τ_zero] at h
  have h1 := congrArg (HorizontalAlgebra.liftCommute (k := k)
    (fun c : Chord 3 => if c = Chord.mk 1 2 (by decide) then (0 : k) else 1)
    fun _ _ => Commute.all _ _) h
  simp only [map_mul, HorizontalAlgebra.chord, HorizontalAlgebra.liftCommute_ι] at h1
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial, mul_one, zero_mul] at h1
  exact one_ne_zero h1

/-- The order of the chords matters: over a nonzero ring the chord diagrams `u_01 u_02` of
`τ₀ τ₁` and `u_02 u_01` of `σ₁ τ₀ τ₁` differ, since `A_h(3)` is not commutative. -/
theorem order_matters [Nontrivial k] :
    chordDiagram k 3 (τ 0 * τ 1) ≠ chordDiagram k 3 (ofBraid 3 (σ 1) * τ 0 * τ 1) := by
  have h2 : chordDiagram k 3 (ofBraid 3 (σ 1) * τ 0 * τ 1) =
      HorizontalAlgebra.chord k 0 2 (by decide) * HorizontalAlgebra.chord k 0 1 (by decide) := by
    rw [chordDiagram_mul_τ, chordDiagram_mul_τ, chordDiagram_ofBraid, one_mul]
    congr 2
  rw [τ_zero_mul_τ_one, h2]
  intro h
  let E : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1
  let F : Matrix (Fin 2) (Fin 2) k := Matrix.single 1 0 1
  have hE : Commute E (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right E
  have hF : Commute F (E + F + (-E - F)) := by
    rw [show E + F + (-E - F) = 0 by abel]
    exact Commute.zero_right F
  have h1 := congrArg (HorizontalAlgebra.liftFamily (k := k) (threeStrandFamily E F (-E - F))
    (threeStrandFamily_comm _ _ _) (threeStrandFamily_mul_add hE hF)
    (fun i j l m hij hlm h1 h2 h3 h4 =>
      (not_four_distinct_fin_three i j l m hij hlm h1 h2 h3 h4).elim)) h
  rw [map_mul, map_mul, HorizontalAlgebra.liftFamily_chord, HorizontalAlgebra.liftFamily_chord,
    threeStrandFamily_zero_one, threeStrandFamily_zero_two] at h1
  have hEE : E * E = 0 := by
    change Matrix.single 0 1 1 * Matrix.single 0 1 1 = (0 : Matrix (Fin 2) (Fin 2) k)
    rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
  rw [mul_sub, sub_mul, mul_neg, neg_mul, hEE, neg_zero, zero_sub, zero_sub, neg_inj] at h1
  exact single_mul_single_ne k h1

end Braid.SingularBraidMonoid.chordDiagram.Sanity
