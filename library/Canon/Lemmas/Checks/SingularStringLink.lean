/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Tangle.SingularStringLink
import Mathlib.Data.Set.Card

/-!
# Singular string links are the string links with double points

The pages call a point of the image of a curve a double point if it has exactly two preimages, with
linearly independent tangent vectors, and speak of a tangle with double points if the curve is an
embedding except for finitely many double points in the interior of the box.  A value of
`TangleB.SingularStringLink p k` lists the preimages of `k` double points instead.  The two say the
same.

## Main definitions

* `Checks.SingularStringLink.IsDoublePoint`: the page's double points.
* `Checks.SingularStringLink.HasDoublePoints`: string links that are embedded except for `k` double
  points in the interior of the box.

## Main results

* `Checks.SingularStringLink.exists_strand_eq_iff`: curves are the strings of a singular string
  link with `k` double points exactly when they form a string link with `k` double points.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §3.1.2, §3.8
-/

open Set Function
open scoped ContDiff

namespace Checks.SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} {h : ℝ} {f : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- The map of the disjoint union of `n` unit intervals to `ℝ³` that is given by `n` curves. -/
def toMap (f : Fin n → ℝ → ℝ × ℝ × ℝ) (x : Fin n × Icc (0 : ℝ) 1) : ℝ × ℝ × ℝ :=
  f x.1 x.2

/-- **The page's definition.**  A point `P` is a double point of the curves `f` if its preimage
consists of two points, at which the tangent vectors are linearly independent. -/
def IsDoublePoint (f : Fin n → ℝ → ℝ × ℝ × ℝ) (P : ℝ × ℝ × ℝ) : Prop :=
  ∃ x y : Fin n × Icc (0 : ℝ) 1, x ≠ y ∧ toMap f ⁻¹' {P} = {x, y} ∧
    LinearIndependent ℝ ![deriv (f x.1) x.2, deriv (f y.1) y.2]

/-- The curves `f` are a string link over the points `p`, in the box of height `h`, except that
there are `k` double points: the curves are immersed, run from the top to the bottom inside the
box, every point of the image which has more than one preimage is a double point, there are `k`
double points and they lie in the interior of the box. -/
structure HasDoublePoints (p : Fin n → ℝ) (h : ℝ) (f : Fin n → ℝ → ℝ × ℝ × ℝ) (k : ℕ) : Prop where
  height_pos : 0 < h
  point_mem : ∀ i, p i ∈ Ioo (0 : ℝ) 1
  contDiff : ∀ i, ContDiff ℝ ∞ (f i)
  deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f i) t ≠ 0
  zero : ∀ i, f i 0 = (p i, 0, h)
  one : ∀ i, f i 1 = (p i, 0, 0)
  mem_openBox : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, f i t ∈ TangleB.openBox 1 h
  isDoublePoint : ∀ x y, x ≠ y → toMap f x = toMap f y → IsDoublePoint f (toMap f x)
  encard : {P | IsDoublePoint f P}.encard = k
  doublePoint_mem : ∀ P, IsDoublePoint f P → P ∈ TangleB.openBox 1 h

/-- The parameter `K.branch j b` as a point of the disjoint union of the intervals. -/
def branchPoint (K : TangleB.SingularStringLink p k) (j : Fin k) (b : Bool) :
    Fin n × Icc (0 : ℝ) 1 :=
  ((K.branch j b).1, ⟨(K.branch j b).2, Ioo_subset_Icc_self (K.branch_mem j b)⟩)

/-- The parameters of the double points are pairwise different. -/
theorem branchPoint_inj (K : TangleB.SingularStringLink p k) {j j' : Fin k} {b b' : Bool} :
    branchPoint K j b = branchPoint K j' b' ↔ j = j' ∧ b = b' := by
  refine ⟨fun h => K.branch_injective _ _ _ _ ?_, fun ⟨h, h'⟩ => by rw [h, h']⟩
  exact Prod.ext (congrArg (fun x : Fin n × Icc (0 : ℝ) 1 => x.1) h)
    (congrArg (fun x : Fin n × Icc (0 : ℝ) 1 => (x.2 : ℝ)) h)

/-- The strings of a singular string link have the same value at two parameters exactly when these
are equal or are the two preimages of a double point. -/
theorem toMap_strand_eq_iff (K : TangleB.SingularStringLink p k) (x y : Fin n × Icc (0 : ℝ) 1) :
    toMap K.strand x = toMap K.strand y ↔ x = y ∨
      ∃ j b, x = branchPoint K j b ∧ y = branchPoint K j !b := by
  refine (K.strand_eq_iff (x.1, x.2) (y.1, y.2) x.2.2 y.2.2).trans ?_
  simp [branchPoint, Prod.ext_iff, Subtype.ext_iff]

/-- The preimage of the `j`-th double point of a singular string link. -/
theorem preimage_branchPoint (K : TangleB.SingularStringLink p k) (j : Fin k) (b : Bool) :
    toMap K.strand ⁻¹' {toMap K.strand (branchPoint K j b)} =
      {branchPoint K j true, branchPoint K j false} := by
  ext x
  rw [mem_preimage, mem_singleton_iff, toMap_strand_eq_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨j', b', rfl, h⟩)
    · cases b <;> simp
    · obtain ⟨rfl, -⟩ := (branchPoint_inj K).1 h
      cases b' <;> simp
  · rintro (rfl | rfl) <;> cases b
    · exact .inr ⟨j, true, rfl, rfl⟩
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr ⟨j, false, rfl, rfl⟩

/-- The double points of a singular string link are those that it lists. -/
theorem isDoublePoint_strand_iff (K : TangleB.SingularStringLink p k) {P : ℝ × ℝ × ℝ} :
    IsDoublePoint K.strand P ↔ ∃ j, toMap K.strand (branchPoint K j true) = P := by
  constructor
  · rintro ⟨x, y, hne, hP, -⟩
    have hx : toMap K.strand x = P := hP.ge (mem_insert x {y})
    have hy : toMap K.strand y = P := hP.ge (mem_insert_of_mem x rfl)
    obtain h | ⟨j, b, rfl, rfl⟩ := (toMap_strand_eq_iff K x y).1 (hx.trans hy.symm)
    · exact absurd h hne
    · cases b
      · exact ⟨j, hy⟩
      · exact ⟨j, hx⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, _, fun h => by simpa using (branchPoint_inj K).1 h, preimage_branchPoint K j true,
      K.transversal j⟩

/-- The strings of a singular string link form a string link with double points. -/
theorem hasDoublePoints (K : TangleB.SingularStringLink p k) :
    HasDoublePoints p K.height K.strand k where
  height_pos := K.height_pos
  point_mem := K.point_mem
  contDiff := K.strand_contDiff
  deriv_ne_zero := K.strand_deriv_ne_zero
  zero := K.strand_zero
  one := K.strand_one
  mem_openBox := K.strand_mem_openBox
  isDoublePoint x y hne h := by
    obtain h | ⟨j, b, rfl, rfl⟩ := (toMap_strand_eq_iff K x y).1 h
    · exact absurd h hne
    · rw [isDoublePoint_strand_iff]
      cases b
      · exact ⟨j, h.symm⟩
      · exact ⟨j, rfl⟩
  encard := by
    have h1 : {P | IsDoublePoint K.strand P} =
        range fun j => toMap K.strand (branchPoint K j true) :=
      ext fun P => isDoublePoint_strand_iff K
    have h2 : Injective fun j => toMap K.strand (branchPoint K j true) := fun j j' h => by
      obtain h | ⟨j'', b, h, h'⟩ := (toMap_strand_eq_iff K _ _).1 h
      · exact ((branchPoint_inj K).1 h).1
      · exact ((branchPoint_inj K).1 h).1.trans ((branchPoint_inj K).1 h').1.symm
    rw [h1, ← image_univ, h2.encard_image, encard_univ]
    simp
  doublePoint_mem P hP := by
    obtain ⟨j, rfl⟩ := (isDoublePoint_strand_iff K).1 hP
    exact K.strand_mem_openBox _ _ (K.branch_mem j true)

/-- A parameter whose image is a double point lies in the interior of its interval. -/
theorem HasDoublePoints.mem_Ioo (H : HasDoublePoints p h f k) {x : Fin n × Icc (0 : ℝ) 1}
    (hx : IsDoublePoint f (toMap f x)) : (x.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h1 : toMap f x ∈ TangleB.openBox 1 h := H.doublePoint_mem _ hx
  refine ⟨lt_of_le_of_ne x.2.2.1 fun h0 => ?_, lt_of_le_of_ne x.2.2.2 fun h0 => ?_⟩
  · rw [toMap, ← h0, H.zero] at h1
    exact lt_irrefl _ h1.2.2.2.2.2
  · rw [toMap, h0, H.one] at h1
    exact lt_irrefl _ h1.2.2.2.2.1

/-- A string link with double points is a singular string link. -/
theorem HasDoublePoints.exists_strand_eq (H : HasDoublePoints p h f k) :
    ∃ K : TangleB.SingularStringLink p k, K.height = h ∧ K.strand = f := by
  have hfin : {P | IsDoublePoint f P}.Finite := finite_of_encard_eq_coe H.encard
  have := hfin.to_subtype
  have hcard : Nat.card {P | IsDoublePoint f P} = k := by
    rw [Nat.card_coe_set_eq, ncard, H.encard, ENat.toNat_natCast]
  let e := (Finite.equivFinOfCardEq hcard).symm
  choose x y hne hxy hli using fun j => (e j).2
  have hx : ∀ j, toMap f (x j) = e j := fun j => (hxy j).ge (mem_insert _ _)
  have hy : ∀ j, toMap f (y j) = e j := fun j => (hxy j).ge (mem_insert_of_mem _ rfl)
  let z : Fin k → Bool → Fin n × Icc (0 : ℝ) 1 := fun j b => cond b (x j) (y j)
  have hz : ∀ j b, toMap f (z j b) = e j := fun j b => by
    cases b
    · exact hy j
    · exact hx j
  have hzi : ∀ {j b j' b'}, z j b = z j' b' → j = j' ∧ b = b' := fun {j b j' b'} h => by
    obtain rfl : j = j' := e.injective (Subtype.ext (by rw [← hz j b, ← hz j' b', h]))
    cases b <;> cases b'
    · exact ⟨rfl, rfl⟩
    · exact absurd h.symm (hne j)
    · exact absurd h (hne j)
    · exact ⟨rfl, rfl⟩
  have hzz : ∀ u v, u ≠ v → toMap f u = toMap f v → ∃ j b, u = z j b ∧ v = z j !b := by
    intro u v huv h
    obtain ⟨j, hj⟩ := e.surjective ⟨_, H.isDoublePoint u v huv h⟩
    have hj : toMap f u = e j := (congrArg Subtype.val hj).symm
    have hu : u = x j ∨ u = y j := (hxy j).le hj
    have hv : v = x j ∨ v = y j := (hxy j).le (h.symm.trans hj)
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact ⟨j, true, rfl, rfl⟩
    · exact ⟨j, false, rfl, rfl⟩
    · exact absurd rfl huv
  refine ⟨{
    height := h
    strand := f
    branch := fun j b => ((z j b).1, (z j b).2)
    height_pos := H.height_pos
    strand_zero := H.zero
    strand_one := H.one
    point_mem := H.point_mem
    strand_contDiff := H.contDiff
    strand_deriv_ne_zero := H.deriv_ne_zero
    strand_mem_openBox := H.mem_openBox
    branch_mem := fun j b => H.mem_Ioo (by rw [hz]; exact (e j).2)
    strand_eq_iff := fun q q' hq hq' => ⟨fun h => ?_, ?_⟩
    branch_injective := fun j b j' b' h => hzi (Prod.ext (Prod.mk.inj h).1
      (Subtype.ext (Prod.mk.inj h).2))
    transversal := hli }, rfl, rfl⟩
  · by_cases hqq : q = q'
    · exact .inl hqq
    · obtain ⟨j, b, h1, h2⟩ := hzz (q.1, ⟨q.2, hq⟩) (q'.1, ⟨q'.2, hq'⟩) (fun h1 =>
        hqq (Prod.ext (Prod.mk.inj h1).1 (congrArg Subtype.val (Prod.mk.inj h1).2))) h
      exact .inr ⟨j, b, by rw [← h1], by rw [← h2]⟩
  · rintro (rfl | ⟨j, b, rfl, rfl⟩)
    · rfl
    · exact (hz j b).trans (hz j !b).symm

/-- **Agreement.**  The curves `f` are the strings of a singular string link with `k` double points
exactly when they form a string link with `k` double points in the sense of the page. -/
theorem exists_strand_eq_iff :
    (∃ K : TangleB.SingularStringLink p k, K.height = h ∧ K.strand = f) ↔
      HasDoublePoints p h f k :=
  ⟨by rintro ⟨K, rfl, rfl⟩; exact hasDoublePoints K, HasDoublePoints.exists_strand_eq⟩

end Checks.SingularStringLink
