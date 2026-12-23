/-
Rational combinations of chord diagrams and rational elements of the completed spaces.
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.LinearAlgebra.RatSpan

/-!
# Rational elements of the completed spaces of chord diagrams

Over a commutative algebra `R` over the rational numbers, the rational combinations of the
classes of the chord diagrams with `d` chords form an additive subgroup of the space of chord
diagrams (`ChordDiagram.Space.ratDegree`), and likewise of the space of unframed chord diagrams
(`ChordDiagram.ReducedSpace.ratDegree`). A completed sum is rational
(`ChordDiagram.Completed.IsRational`, `ChordDiagram.Space.Completed.IsRational`) exactly when its
term of each degree `d` lies in this subgroup.

The connected sum of two chord diagrams is a chord diagram, so rational combinations are closed
under connected sums and products, and the section of the projection onto unframed chord diagrams
that the deframing operator induces sends them to rational combinations. Hence rational completed
sums are closed under sums, connected sums, products, powers, iterated connected sums along the
circles, and inverses of sums whose term of degree zero is the diagram without chords.
-/

noncomputable section

namespace ChordDiagram

open AddSubgroup

variable {k : ℕ} (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The rational combinations of the classes of the chord diagrams with `d` chords on `k`
circles, in the space of chord diagrams over an algebra `R` over the rational numbers. -/
def Space.ratDegree (k d : ℕ) : AddSubgroup (Space R k) :=
  ratSpan R (Space.of R '' {D : OnCircles k | D.order = d})

/-- The rational combinations of the classes of the chord diagrams with `d` chords on `k`
circles, in the space of unframed chord diagrams over an algebra `R` over the rational
numbers. -/
def ReducedSpace.ratDegree (k d : ℕ) : AddSubgroup (ReducedSpace R k) :=
  ratSpan R (ReducedSpace.of R '' {D : OnCircles k | D.order = d})

variable {R}

/-! ### Rational combinations of chord diagrams -/

/-- The class of a chord diagram is a rational combination of diagrams of its order. -/
theorem Space.of_mem_ratDegree (D : OnCircles k) : Space.of R D ∈ Space.ratDegree R k D.order :=
  subset_ratSpan ⟨D, rfl, rfl⟩

/-- A rational multiple of a rational combination of diagrams is one. -/
theorem Space.smul_mem_ratDegree (q : ℚ) {d : ℕ} {x : Space R k}
    (hx : x ∈ Space.ratDegree R k d) : algebraMap ℚ R q • x ∈ Space.ratDegree R k d :=
  smul_mem_ratSpan q hx

/-- The class of a family of words with `2 d` letters is a rational combination of diagrams of
order `d`: it is the class of a diagram of order `d`, or zero. -/
theorem Space.ofWords_mem_ratDegree {w : Fin k → List ℕ} {d : ℕ}
    (h : ∀ hw : IsCode w, (OnCircles.mk w hw).order = d) :
    Space.ofWords R w ∈ Space.ratDegree R k d := by
  by_cases hw : IsCode w
  · rw [Space.ofWords_of_isCode R hw, ← h hw]
    exact Space.of_mem_ratDegree _
  · unfold Space.ofWords
    rw [dif_neg hw]
    exact zero_mem _

/-- Rational combinations of diagrams are closed under connected sums, and the numbers of chords
add. -/
theorem Space.connectedSum_mem_ratDegree (i : Fin k) {p q : ℕ} {a : Space R 1} {x : Space R k}
    (ha : a ∈ Space.ratDegree R 1 p) (hx : x ∈ Space.ratDegree R k q) :
    Space.connectedSum i a x ∈ Space.ratDegree R k (p + q) := by
  refine map₂_mem_ratSpan (Space.connectedSum i) ?_ ha hx
  rintro _ ⟨A, hA, rfl⟩ _ ⟨D, hD, rfl⟩
  obtain ⟨u, hu, rfl⟩ := A.exists_mk
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [Space.connectedSum_of_mk_eq_of]
  have h := Space.of_mem_ratDegree (R := R) (OnCircles.mk (sumWords i u w) (hu.sumWords i hw))
  have ho : (OnCircles.mk (sumWords i u w) (hu.sumWords i hw)).order = p + q := by
    rw [← (hA : (OnCircles.mk u hu).order = p), ← (hD : (OnCircles.mk w hw).order = q)]
    exact OnCircles.order_mk_spliceWords i hu hw (hu.sumWords i hw)
  rwa [ho] at h

/-- The unit of the algebra of chord diagrams is a rational combination of diagrams without
chords. -/
theorem Space.one_mem_ratDegree : (1 : Space R 1) ∈ Space.ratDegree R 1 0 := by
  have h := Space.of_mem_ratDegree (R := R)
    (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty)
  rwa [OnCircles.order_mk_empty] at h

/-- Rational combinations of diagrams on a circle are closed under products. -/
theorem Space.mul_mem_ratDegree {p q : ℕ} {a b : Space R 1} (ha : a ∈ Space.ratDegree R 1 p)
    (hb : b ∈ Space.ratDegree R 1 q) : a * b ∈ Space.ratDegree R 1 (p + q) :=
  Space.connectedSum_mem_ratDegree 0 ha hb

/-- Rational combinations of diagrams on a circle are closed under powers. -/
theorem Space.pow_mem_ratDegree {p : ℕ} {a : Space R 1} (ha : a ∈ Space.ratDegree R 1 p)
    (n : ℕ) : a ^ n ∈ Space.ratDegree R 1 (n * p) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    exact Space.one_mem_ratDegree
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact Space.mul_mem_ratDegree ih ha

/-- The class of a chord diagram is a rational combination of diagrams of its order. -/
theorem ReducedSpace.of_mem_ratDegree (D : OnCircles k) :
    ReducedSpace.of R D ∈ ReducedSpace.ratDegree R k D.order :=
  subset_ratSpan ⟨D, rfl, rfl⟩

/-- A rational multiple of a rational combination of diagrams is one. -/
theorem ReducedSpace.smul_mem_ratDegree (q : ℚ) {d : ℕ} {x : ReducedSpace R k}
    (hx : x ∈ ReducedSpace.ratDegree R k d) :
    algebraMap ℚ R q • x ∈ ReducedSpace.ratDegree R k d :=
  smul_mem_ratSpan q hx

/-- The projection onto unframed chord diagrams sends rational combinations of diagrams to
rational combinations of diagrams. -/
theorem Space.toReduced_mem_ratDegree {d : ℕ} {x : Space R k} (hx : x ∈ Space.ratDegree R k d) :
    Space.toReduced R k x ∈ ReducedSpace.ratDegree R k d := by
  refine map_mem_ratSpan (Space.toReduced R k) ?_ hx
  rintro _ ⟨D, hD, rfl⟩
  exact subset_ratSpan ⟨D, hD, rfl⟩

/-- Every rational combination of unframed diagrams comes from a rational combination of
diagrams. -/
theorem ReducedSpace.exists_toReduced_eq_of_mem_ratDegree {d : ℕ} {y : ReducedSpace R k}
    (hy : y ∈ ReducedSpace.ratDegree R k d) :
    ∃ x ∈ Space.ratDegree R k d, Space.toReduced R k x = y := by
  have hle : ReducedSpace.ratDegree R k d
      ≤ (Space.ratDegree R k d).map (Space.toReduced R k).toAddMonoidHom :=
    ratSpan_le fun q v hv => by
      obtain ⟨D, hD, rfl⟩ := hv
      refine ⟨algebraMap ℚ R q • Space.of R D, algebraMap_smul_mem_ratSpan q ⟨D, hD, rfl⟩, ?_⟩
      show Space.toReduced R k (algebraMap ℚ R q • Space.of R D) = _
      rw [map_smul, Space.toReduced_of]
  exact hle hy

/-- Rational combinations of unframed diagrams are closed under connected sums, and the numbers
of chords add. -/
theorem ReducedSpace.connectedSum_mem_ratDegree (i : Fin k) {p q : ℕ} {a : ReducedSpace R 1}
    {x : ReducedSpace R k} (ha : a ∈ ReducedSpace.ratDegree R 1 p)
    (hx : x ∈ ReducedSpace.ratDegree R k q) :
    ReducedSpace.connectedSum i a x ∈ ReducedSpace.ratDegree R k (p + q) := by
  obtain ⟨a', ha', rfl⟩ := ReducedSpace.exists_toReduced_eq_of_mem_ratDegree ha
  obtain ⟨x', hx', rfl⟩ := ReducedSpace.exists_toReduced_eq_of_mem_ratDegree hx
  rw [← Space.toReduced_connectedSum]
  exact Space.toReduced_mem_ratDegree (Space.connectedSum_mem_ratDegree i ha' hx')

/-- The unit of the algebra of unframed chord diagrams is a rational combination of diagrams
without chords. -/
theorem ReducedSpace.one_mem_ratDegree : (1 : ReducedSpace R 1) ∈ ReducedSpace.ratDegree R 1 0 := by
  have h := ReducedSpace.of_mem_ratDegree (R := R)
    (OnCircles.mk (fun _ : Fin 1 => ([] : List ℕ)) isCode_empty)
  rwa [OnCircles.order_mk_empty] at h

/-- Rational combinations of unframed diagrams on a circle are closed under products. -/
theorem ReducedSpace.mul_mem_ratDegree {p q : ℕ} {a b : ReducedSpace R 1}
    (ha : a ∈ ReducedSpace.ratDegree R 1 p) (hb : b ∈ ReducedSpace.ratDegree R 1 q) :
    a * b ∈ ReducedSpace.ratDegree R 1 (p + q) :=
  ReducedSpace.connectedSum_mem_ratDegree 0 ha hb

/-- The weighted sum of the diagrams with some chords made isolated, with a rational weight, is a
rational combination of diagrams of the order of the diagram. -/
theorem OnCircles.isolateSum_mem_ratDegree (q : ℚ) (D : OnCircles k) :
    OnCircles.isolateSum (algebraMap ℚ R q) D ∈ Space.ratDegree R k D.order := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.isolateSum_mk]
  refine sum_mem fun S hS => ?_
  have hS' := Finset.mem_powerset.mp hS
  rw [← map_pow]
  refine Space.smul_mem_ratDegree _ (Space.ofWords_mem_ratDegree fun hc => ?_)
  rw [OnCircles.order_mk, OnCircles.order_mk]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  refine List.Perm.length_eq (List.perm_iff_count.mpr fun a => ?_)
  exact count_isolate (fun x hx _ hc =>
    count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (hS' hx) hc) c a

/-- The section of the projection onto unframed chord diagrams that the deframing operator
induces sends rational combinations of diagrams to rational combinations of diagrams. -/
theorem unframedSection_mem_ratDegree {d : ℕ} {y : ReducedSpace R k}
    (hy : y ∈ ReducedSpace.ratDegree R k d) : unframedSection R k y ∈ Space.ratDegree R k d := by
  refine map_mem_ratSpan (unframedSection R k) ?_ hy
  rintro _ ⟨D, hD, rfl⟩
  rw [unframedSection_of, ← (hD : D.order = d)]
  have h := OnCircles.isolateSum_mem_ratDegree (R := R) (-1) D
  rwa [map_neg, map_one] at h

/-! ### Rational completed sums of unframed chord diagrams -/

/-- A completed sum of unframed chord diagrams is rational exactly when each of its terms is a
rational combination of diagrams of its degree. -/
theorem Completed.isRational_iff {x : Completed R k} :
    x.IsRational ↔ ∀ d : ℕ, (x d : ReducedSpace R k) ∈ ReducedSpace.ratDegree R k d :=
  forall_congr' fun _ => (mem_ratSpan_image_iff _ _).symm

/-- The zero sum is rational. -/
theorem Completed.isRational_zero : (0 : Completed R k).IsRational :=
  Completed.isRational_iff.mpr fun _ => zero_mem _

/-- The sum of two rational completed sums is rational. -/
theorem Completed.IsRational.add {x y : Completed R k} (hx : x.IsRational) (hy : y.IsRational) :
    (x + y).IsRational :=
  Completed.isRational_iff.mpr fun d =>
    add_mem (Completed.isRational_iff.mp hx d) (Completed.isRational_iff.mp hy d)

/-- The connected sum of rational completed sums is rational. -/
theorem Completed.IsRational.connectedSum (i : Fin k) {a : Completed R 1} {x : Completed R k}
    (ha : a.IsRational) (hx : x.IsRational) : (Completed.connectedSum i a x).IsRational := by
  rw [Completed.isRational_iff] at ha hx ⊢
  intro d
  rw [Completed.connectedSum_apply]
  refine sum_mem fun p hp => ?_
  have h := ReducedSpace.connectedSum_mem_ratDegree i (ha p.1) (hx p.2)
  rwa [Finset.mem_antidiagonal.mp hp] at h

/-- The unit of the completed algebra of unframed chord diagrams is rational. -/
theorem Completed.isRational_one : (1 : Completed R 1).IsRational := by
  rw [Completed.isRational_iff]
  intro d
  rw [Completed.one_apply]
  split_ifs with hd
  · rw [hd]
    exact ReducedSpace.one_mem_ratDegree
  · exact zero_mem _

/-- The product of rational completed sums is rational. -/
theorem Completed.IsRational.mul {x y : Completed R 1} (hx : x.IsRational) (hy : y.IsRational) :
    (x * y).IsRational :=
  Completed.IsRational.connectedSum 0 hx hy

/-- The powers of a rational completed sum are rational. -/
theorem Completed.IsRational.pow {x : Completed R 1} (hx : x.IsRational) (n : ℕ) :
    (x ^ n).IsRational := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Completed.isRational_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

/-- The inverse of a rational completed sum that starts with the diagram without chords is
rational. -/
theorem Completed.IsRational.ringInverse {x : Completed R 1} (hx : x.IsRational)
    (h0 : (x 0 : ReducedSpace R 1) = 1) : (Ring.inverse x).IsRational := by
  have hmul : x * Ring.inverse x = 1 :=
    Ring.mul_inverse_cancel x (Completed.isUnit_of_apply_zero x h0)
  rw [Completed.isRational_iff] at hx ⊢
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have h1 : ((x * Ring.inverse x) d : ReducedSpace R 1)
        = ((1 : Completed R 1) d : ReducedSpace R 1) := by rw [hmul]
    rw [Completed.mul_apply, Completed.one_apply,
      ← Finset.add_sum_erase _ _
        (Finset.mem_antidiagonal.mpr (zero_add d) : (0, d) ∈ Finset.antidiagonal d),
      h0, one_mul] at h1
    rw [eq_sub_of_add_eq h1]
    refine sub_mem ?_ (sum_mem fun p hp => ?_)
    · split_ifs with hd
      · rw [hd]
        exact ReducedSpace.one_mem_ratDegree
      · exact zero_mem _
    · obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp hp
      have hsum := Finset.mem_antidiagonal.mp hp'
      have hlt : p.2 < d := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · exact absurd (Prod.ext h (by simp only; omega)) hne
        · omega
      have h := ReducedSpace.mul_mem_ratDegree (hx p.1) (ih p.2 hlt)
      rwa [hsum] at h

/-- Connected sums with rational completed sums along the circles of a list keep a rational
completed sum rational. -/
theorem Completed.IsRational.foldr_connectedSum {a : Fin k → Completed R 1}
    (ha : ∀ i, (a i).IsRational) {x : Completed R k} (hx : x.IsRational) (l : List (Fin k)) :
    (l.foldr (fun i y => Completed.connectedSum i (a i) y) x).IsRational := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact Completed.IsRational.connectedSum i (ha i) ih

/-! ### Rational completed sums of chord diagrams -/

/-- A completed sum of chord diagrams is rational exactly when each of its terms is a rational
combination of diagrams of its degree. -/
theorem Space.Completed.isRational_iff {x : Space.Completed R k} :
    x.IsRational ↔ ∀ d : ℕ, (x d : Space R k) ∈ Space.ratDegree R k d :=
  forall_congr' fun _ => (mem_ratSpan_image_iff _ _).symm

/-- The zero sum is rational. -/
theorem Space.Completed.isRational_zero : (0 : Space.Completed R k).IsRational :=
  Space.Completed.isRational_iff.mpr fun _ => zero_mem _

/-- The sum of two rational completed sums is rational. -/
theorem Space.Completed.IsRational.add {x y : Space.Completed R k} (hx : x.IsRational)
    (hy : y.IsRational) : (x + y).IsRational :=
  Space.Completed.isRational_iff.mpr fun d =>
    add_mem (Space.Completed.isRational_iff.mp hx d) (Space.Completed.isRational_iff.mp hy d)

/-- The connected sum of rational completed sums is rational. -/
theorem Space.Completed.IsRational.connectedSum (i : Fin k) {a : Space.Completed R 1}
    {x : Space.Completed R k} (ha : a.IsRational) (hx : x.IsRational) :
    (Space.Completed.connectedSum i a x).IsRational := by
  rw [Space.Completed.isRational_iff] at ha hx ⊢
  intro d
  rw [Space.Completed.connectedSum_apply]
  refine sum_mem fun p hp => ?_
  have h := Space.connectedSum_mem_ratDegree i (ha p.1) (hx p.2)
  rwa [Finset.mem_antidiagonal.mp hp] at h

/-- The unit of the completed algebra of chord diagrams is rational. -/
theorem Space.Completed.isRational_one : (1 : Space.Completed R 1).IsRational := by
  rw [Space.Completed.isRational_iff]
  intro d
  rw [Space.Completed.one_apply]
  split_ifs with hd
  · rw [hd]
    exact Space.one_mem_ratDegree
  · exact zero_mem _

/-- The product of rational completed sums is rational. -/
theorem Space.Completed.IsRational.mul {x y : Space.Completed R 1} (hx : x.IsRational)
    (hy : y.IsRational) : (x * y).IsRational :=
  Space.Completed.IsRational.connectedSum 0 hx hy

/-- The powers of a rational completed sum are rational. -/
theorem Space.Completed.IsRational.pow {x : Space.Completed R 1} (hx : x.IsRational) (n : ℕ) :
    (x ^ n).IsRational := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Space.Completed.isRational_one
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul hx

/-- The inverse of a rational completed sum that starts with the diagram without chords is
rational. -/
theorem Space.Completed.IsRational.ringInverse {x : Space.Completed R 1} (hx : x.IsRational)
    (h0 : (x 0 : Space R 1) = 1) : (Ring.inverse x).IsRational := by
  have hmul : x * Ring.inverse x = 1 :=
    Ring.mul_inverse_cancel x (Space.Completed.isUnit_of_apply_zero x h0)
  rw [Space.Completed.isRational_iff] at hx ⊢
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have h1 : ((x * Ring.inverse x) d : Space R 1)
        = ((1 : Space.Completed R 1) d : Space R 1) := by rw [hmul]
    rw [Space.Completed.mul_apply, Space.Completed.one_apply,
      ← Finset.add_sum_erase _ _
        (Finset.mem_antidiagonal.mpr (zero_add d) : (0, d) ∈ Finset.antidiagonal d),
      h0, one_mul] at h1
    rw [eq_sub_of_add_eq h1]
    refine sub_mem ?_ (sum_mem fun p hp => ?_)
    · split_ifs with hd
      · rw [hd]
        exact Space.one_mem_ratDegree
      · exact zero_mem _
    · obtain ⟨hne, hp'⟩ := Finset.mem_erase.mp hp
      have hsum := Finset.mem_antidiagonal.mp hp'
      have hlt : p.2 < d := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · exact absurd (Prod.ext h (by simp only; omega)) hne
        · omega
      have h := Space.mul_mem_ratDegree (hx p.1) (ih p.2 hlt)
      rwa [hsum] at h

/-- Connected sums with rational completed sums along the circles of a list keep a rational
completed sum rational. -/
theorem Space.Completed.IsRational.foldr_connectedSum {a : Fin k → Space.Completed R 1}
    (ha : ∀ i, (a i).IsRational) {x : Space.Completed R k} (hx : x.IsRational)
    (l : List (Fin k)) :
    (l.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x).IsRational := by
  induction l with
  | nil => exact hx
  | cons i l ih => exact Space.Completed.IsRational.connectedSum i (ha i) ih

end ChordDiagram

end
