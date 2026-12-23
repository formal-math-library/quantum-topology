/-
Families of block matrix units in an algebra: commutant, double commutant, compression and
factorisation of idempotents.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.SimpleModule.WedderburnArtin

/-!
# Families of block matrix units

A family `E b b'` of elements of a ring, indexed by pairs from a finite type `B` whose elements
carry labels `sh b`, is a *family of block matrix units* (`IsBlockUnitFamily sh E`) when
`E b b' = 0` for `b`, `b'` with different labels, the units between indices with equal labels
multiply like matrix units (`E b b' * E c c'` is `E b c'` if `b' = c` and `0` otherwise), and
the diagonal units sum to `1`. The linear span of such a family is an algebra, a quotient of a
product of matrix algebras, one for each label.

Main results, for a family of block matrix units in an algebra `A` over a field `k`, with span
`S = h.span k`:

* `IsBlockUnitFamily.exists_commute_mul_eq` (compression): for an idempotent `e` of `S`, every
  `g` with `g * (e * a * e) = (e * a * e) * g * e` for all `a` in `S` agrees on the right of `e`
  with an element commuting with `S`.
* `IsBlockUnitFamily.exists_factorisation`: an idempotent of `S` given by an idempotent block
  matrix is a sum of products `v * u` with `u * v` a diagonal unit of a chosen representative of
  the labels, as many for each label as the trace of the block.
* `IsBlockUnitFamily.mem_span_of_commute` (double commutant): if `A` is the algebra of linear
  operators of a vector space, every operator that commutes with the commutant of `S` lies in
  `S`.
* `IsBlockUnitFamily.centralizerEquiv`: the commutant of `S` in the algebra of linear operators
  of a vector space is the product, over representatives of the labels, of the algebras of
  linear operators of the ranges of the diagonal units.
* `IsBlockUnitFamily.exists_of_matrixRep`: an algebra with an injective representation by
  matrices whose image consists of all matrices vanishing between indices with different labels
  is spanned by a family of block matrix units.
* `IsBlockUnitFamily.isSemisimpleRing_centralizer`: on a finite-dimensional vector space
  the commutant of `S` is a semisimple ring.
* `IsBlockUnitFamily.exists_idempotent_range_eq`: the subspaces stable under the commutant of
  `S` are the ranges of the idempotents of `S`.
-/

open Finset

/-- A family `E b b'` of elements of a ring, indexed by pairs from a finite type whose elements
carry labels `sh b`, is a family of block matrix units when units between indices with different
labels vanish, units between indices with equal labels multiply like matrix units, and the
diagonal units sum to one. -/
structure IsBlockUnitFamily {A B σ : Type*} [Semiring A] [Fintype B] [DecidableEq B]
    (sh : B → σ) (E : B → B → A) : Prop where
  /-- The product of two units between indices with equal labels is a unit or zero. -/
  mul_eq : ∀ b b' c c', sh b = sh b' → sh c = sh c' →
    E b b' * E c c' = if b' = c then E b c' else 0
  /-- The diagonal units sum to one. -/
  sum_eq_one : ∑ b, E b b = 1
  /-- Units between indices with different labels vanish. -/
  eq_zero : ∀ b b', sh b ≠ sh b' → E b b' = 0

/-- An idempotent square matrix `c` over a field factors through its image: there are column
vectors `w j` and row vectors `a j`, as many as the trace of `c`, with `c * w j = w j`,
`a j ⬝ w j' = δ` and `c = ∑ j, w j ⬝ a j`. -/
theorem Matrix.exists_factorisation_of_mul_self_eq {k B : Type*} [Field k] [Fintype B]
    [DecidableEq B] (c : Matrix B B k) (hc : c * c = c) :
    ∃ (r : ℕ) (w a : Fin r → B → k), (r : k) = c.trace ∧
      (∀ j, c.mulVec (w j) = w j) ∧
      (∀ j j', ∑ b, a j b * w j' b = if j = j' then 1 else 0) ∧
      ∀ b b', ∑ j, w j b * a j b' = c b b' := by
  classical
  set p : (B → k) →ₗ[k] (B → k) := Matrix.toLin' c with hp
  have hpp : IsIdempotentElem p := by
    change p * p = p
    rw [hp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hc]
  have hproj : LinearMap.IsProj (LinearMap.range p) p :=
    (LinearMap.isProj_range_iff_isIdempotentElem p).2 hpp
  let bs := Module.finBasis k (LinearMap.range p)
  let α : Fin (Module.finrank k (LinearMap.range p)) → (B → k) →ₗ[k] k :=
    fun j => (bs.coord j).comp p.rangeRestrict
  refine ⟨Module.finrank k (LinearMap.range p), fun j => (bs j : B → k),
    fun j b => α j (Pi.single b 1), ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.trace_toLin'_eq, ← hp, hproj.trace]
  · intro j
    exact hproj.map_id _ (bs j).2
  · intro j j'
    have h1 : α j (bs j' : B → k) = ∑ b, (bs j' : B → k) b * α j (Pi.single b 1) := by
      conv_lhs => rw [pi_eq_sum_univ' (bs j' : B → k)]
      rw [map_sum]
      simp [map_smul]
    have h2 : α j (bs j' : B → k) = if j = j' then 1 else 0 := by
      have h3 : p.rangeRestrict (bs j' : B → k) = bs j' := Subtype.ext (hproj.map_id _ (bs j').2)
      simp only [α, LinearMap.comp_apply, h3, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      simp [eq_comm]
    rw [← h2, h1]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  · intro b b'
    have h1 := congrArg (fun x : LinearMap.range p => (x : B → k) b)
      (bs.sum_repr (p.rangeRestrict (Pi.single b' 1)))
    have h2 : (p.rangeRestrict (Pi.single b' 1) : B → k) b = c b b' := by
      change (Matrix.toLin' c (Pi.single b' 1)) b = c b b'
      rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h1
    rw [← h2, ← h1]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

namespace IsBlockUnitFamily

section Semiring

variable {A B σ : Type*} [Semiring A] [Fintype B] [DecidableEq B] {sh : B → σ} {E : B → B → A}

/-- Units with a common middle index multiply to a unit, if the first two labels agree. -/
theorem mul_same (h : IsBlockUnitFamily sh E) {b c : B} (hbc : sh b = sh c) (d : B) :
    E b c * E c d = E b d := by
  by_cases hcd : sh c = sh d
  · rw [h.mul_eq _ _ _ _ hbc hcd, if_pos rfl]
  · rw [h.eq_zero c d hcd, mul_zero, h.eq_zero b d (hbc ▸ hcd)]

/-- Units with a common middle index multiply to a unit, if the last two labels agree. -/
theorem mul_same' (h : IsBlockUnitFamily sh E) {c d : B} (hcd : sh c = sh d) (b : B) :
    E b c * E c d = E b d := by
  by_cases hbc : sh b = sh c
  · rw [h.mul_eq _ _ _ _ hbc hcd, if_pos rfl]
  · rw [h.eq_zero b c hbc, zero_mul, h.eq_zero b d (hcd ▸ hbc)]

/-- Units with different middle indices multiply to zero. -/
theorem mul_of_ne (h : IsBlockUnitFamily sh E) {c c' : B} (hc : c ≠ c') (b d : B) :
    E b c * E c' d = 0 := by
  by_cases hbc : sh b = sh c
  · by_cases hcd : sh c' = sh d
    · rw [h.mul_eq _ _ _ _ hbc hcd, if_neg hc]
    · rw [h.eq_zero c' d hcd, mul_zero]
  · rw [h.eq_zero b c hbc, zero_mul]

/-- Every element is the sum of its products on the right with the diagonal units. -/
theorem sum_mul_diag (h : IsBlockUnitFamily sh E) (x : A) : ∑ b, x * E b b = x := by
  rw [← Finset.mul_sum, h.sum_eq_one, mul_one]

/-- The image of a family of block matrix units under a ring homomorphism is again one. -/
theorem map (h : IsBlockUnitFamily sh E) {A' : Type*} [Semiring A'] (f : A →+* A') :
    IsBlockUnitFamily sh fun b b' => f (E b b') where
  mul_eq b b' c c' hb hc := by
    rw [← map_mul, h.mul_eq _ _ _ _ hb hc]
    split_ifs <;> simp
  sum_eq_one := by rw [← map_sum, h.sum_eq_one, map_one]
  eq_zero b b' hb := by rw [h.eq_zero b b' hb, map_zero]

end Semiring

section Algebra

variable {k A B σ : Type*} [CommSemiring k] [Semiring A] [Algebra k A] [Fintype B] [DecidableEq B]
  {sh : B → σ} {E : B → B → A}

/-- The linear span of a family of block matrix units is closed under multiplication. -/
theorem mul_mem_span (h : IsBlockUnitFamily sh E) {x y : A}
    (hx : x ∈ Submodule.span k (Set.range fun p : B × B => E p.1 p.2))
    (hy : y ∈ Submodule.span k (Set.range fun p : B × B => E p.1 p.2)) :
    x * y ∈ Submodule.span k (Set.range fun p : B × B => E p.1 p.2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨q, rfl⟩ := hy
      simp only
      by_cases hpq : p.2 = q.1
      · by_cases hp : sh p.1 = sh p.2
        · rw [hpq, h.mul_same (hpq ▸ hp)]
          exact Submodule.subset_span ⟨(p.1, q.2), rfl⟩
        · rw [h.eq_zero _ _ hp, zero_mul]
          exact zero_mem _
      · rw [h.mul_of_ne hpq]
        exact zero_mem _
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- The subalgebra spanned by a family of block matrix units. -/
def span (k : Type*) [CommSemiring k] [Algebra k A] (h : IsBlockUnitFamily sh E) :
    Subalgebra k A :=
  (Submodule.span k (Set.range fun p : B × B => E p.1 p.2)).toSubalgebra
    (by rw [← h.sum_eq_one]; exact sum_mem fun b _ => Submodule.subset_span ⟨(b, b), rfl⟩)
    (fun _ _ hx hy => h.mul_mem_span hx hy)

/-- The units of a family of block matrix units lie in the subalgebra that they span. -/
theorem unit_mem_span (h : IsBlockUnitFamily sh E) (b b' : B) : E b b' ∈ h.span k :=
  Submodule.subset_span ⟨(b, b'), rfl⟩

/-- An element of the subalgebra spanned by a family of block matrix units is a linear
combination of the units with coefficients that vanish between indices with different labels. -/
theorem exists_eq_sum_of_mem_span (h : IsBlockUnitFamily sh E) {x : A} (hx : x ∈ h.span k) :
    ∃ c : B → B → k, (∀ b b', sh b ≠ sh b' → c b b' = 0) ∧ x = ∑ b, ∑ b', c b b' • E b b' := by
  classical
  suffices H : ∃ c : B → B → k, x = ∑ b, ∑ b', c b b' • E b b' by
    obtain ⟨c, rfl⟩ := H
    refine ⟨fun b b' => if sh b = sh b' then c b b' else 0, fun b b' hb => if_neg hb, ?_⟩
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb : sh b = sh b'
    · simp only [if_pos hb]
    · simp only [if_neg hb, h.eq_zero b b' hb, smul_zero]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨fun b b' => if b = p.1 ∧ b' = p.2 then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single p.1, Finset.sum_eq_single p.2]
    · simp
    · intro b' _ hb'
      simp [hb']
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    exact ⟨c + d, by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul a x _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨a • c, by simp [Finset.smul_sum, smul_smul]⟩

/-- A linear combination of block matrix units lies in the subalgebra that they span. -/
theorem sum_smul_mem_span (h : IsBlockUnitFamily sh E) (c : B → B → k) :
    ∑ b, ∑ b', c b b' • E b b' ∈ h.span k :=
  sum_mem fun b _ => sum_mem fun b' _ => Subalgebra.smul_mem _ (h.unit_mem_span b b') _

/-- An element commutes with the subalgebra spanned by a family of block matrix units as soon
as it commutes with the units. -/
theorem commute_of_mem_span (h : IsBlockUnitFamily sh E) {φ : A}
    (hφ : ∀ b b', Commute φ (E b b')) {x : A} (hx : x ∈ h.span k) : Commute φ x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact hφ p.1 p.2
  | zero => exact Commute.zero_right φ
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul a x _ hx => exact hx.smul_right a

/-- The coefficient of a unit in a linear combination of block matrix units is recovered by
multiplying with units on both sides. -/
theorem unit_mul_sum_mul_unit (h : IsBlockUnitFamily sh E) (c : B → B → k) {d b b' d' : B}
    (hdb : sh d = sh b) (hbd : sh b' = sh d') :
    E d b * (∑ x, ∑ y, c x y • E x y) * E b' d' = c b b' • E d d' := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single b']
    · rw [mul_smul_comm, smul_mul_assoc, h.mul_same hdb, h.mul_same' hbd]
    · intro y _ hy
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, h.mul_of_ne hy, mul_zero, smul_zero]
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  · intro x _ hx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, h.mul_of_ne (Ne.symm hx), zero_mul, smul_zero]
  · intro hb
    exact absurd (Finset.mem_univ _) hb

end Algebra

section Compression

/-- **Extension from a corner.** Let `e` be an idempotent of a ring and `S` a subring, and
suppose some `z` commuting with `S` satisfies `z * e = e = e * z` and is a sum of products
`x * e * y` with `x`, `y` in `S`. If `g * e` commutes with the corner `e * S * e`, in the sense
that `g * (e * a * e) = (e * a * e) * g * e` for all `a` in `S`, then some `φ` commuting with
`S` satisfies `φ * e = g * e`. -/
theorem exists_commute_of_sum_mul_eq {A : Type*} [Ring A] (S : Subring A) {e z g : A}
    (hee : e * e = e) (hze : z * e = e) (hez : e * z = e) (hz : ∀ a ∈ S, z * a = a * z)
    {I : Type*} (s : Finset I) (x y : I → A) (hx : ∀ i ∈ s, x i ∈ S) (hy : ∀ i ∈ s, y i ∈ S)
    (hzs : ∑ i ∈ s, x i * e * y i = z)
    (hg : ∀ a ∈ S, g * (e * a * e) = e * a * e * g * e) :
    ∃ φ : A, (∀ a ∈ S, φ * a = a * φ) ∧ φ * e = g * e := by
  have hge : g * e = e * g * e := by
    have := hg 1 S.one_mem
    rwa [mul_one, hee] at this
  set φ : A := ∑ i ∈ s, x i * g * e * y i with hφ
  have key : ∀ u ∈ S, e * u * φ = g * e * u := by
    intro u hu
    calc e * u * φ = ∑ i ∈ s, g * (e * (u * x i) * e) * y i := by
          rw [hφ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hg _ (S.mul_mem hu (hx i hi))]
          have h1 : x i * g * e * y i = x i * (g * e) * y i := by simp only [mul_assoc]
          rw [h1, hge]
          simp only [mul_assoc]
      _ = g * e * u * ∑ i ∈ s, x i * e * y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [mul_assoc]
      _ = g * e * u := by
          rw [hzs, mul_assoc, ← hz u hu, ← mul_assoc, mul_assoc g, hez]
  have hzφ : z * φ = φ := by
    rw [hφ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    calc z * (x i * g * e * y i) = x i * (z * (g * e)) * y i := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hz _ (hx i hi)]
          simp only [mul_assoc]
      _ = x i * (g * e) * y i := by
          rw [hge, ← mul_assoc z, ← mul_assoc z, hze]
      _ = x i * g * e * y i := by simp only [mul_assoc]
  have hvan : ∀ w : A, z * w = w → (∀ u ∈ S, e * u * w = 0) → w = 0 := by
    intro w hzw hw
    rw [← hzw, ← hzs, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc e, hw _ (hy i hi), mul_zero]
  refine ⟨φ, fun a ha => ?_, ?_⟩
  · refine sub_eq_zero.1 (hvan (φ * a - a * φ) ?_ ?_)
    · rw [mul_sub, ← mul_assoc, hzφ, ← mul_assoc, hz a ha, mul_assoc, hzφ]
    · intro u hu
      rw [mul_sub, ← mul_assoc, key u hu, ← mul_assoc, mul_assoc e, key _ (S.mul_mem hu ha),
        mul_assoc, sub_self]
  · refine sub_eq_zero.1 (hvan (φ * e - g * e) ?_ ?_)
    · rw [mul_sub, ← mul_assoc, hzφ, hge, ← mul_assoc, ← mul_assoc, hze]
    · intro u hu
      have h2 : e * u * (g * e) = g * (e * u * e) := by
        rw [hg u hu, hge]
        simp only [mul_assoc]
      rw [mul_sub, ← mul_assoc, key u hu, h2]
      simp only [mul_assoc, sub_self]

variable {k A B σ : Type*} [Field k] [Ring A] [Algebra k A] [Fintype B] [DecidableEq B]
  {sh : B → σ} {E : B → B → A}

/-- **Compression to a corner is onto the commutant of the corner.** Let `e` be an idempotent of
the algebra `S` spanned by a family of block matrix units inside an algebra `A` over a field. If
`g * e` commutes with the corner `e * S * e`, in the sense that
`g * (e * a * e) = (e * a * e) * g * e` for all `a` in `S`, then some `φ` commuting with all
the units satisfies `φ * e = g * e`. -/
theorem exists_commute_mul_eq (h : IsBlockUnitFamily sh E) {e : A} (he : e ∈ h.span k)
    (hee : e * e = e) (g : A) (hg : ∀ a ∈ h.span k, g * (e * a * e) = e * a * e * g * e) :
    ∃ φ : A, (∀ b b', Commute φ (E b b')) ∧ φ * e = g * e := by
  classical
  obtain ⟨c, hc0, hc⟩ := h.exists_eq_sum_of_mem_span he
  -- the indices whose block meets `e`
  set D : Finset B := Finset.univ.filter fun d => ∃ b b', c b b' ≠ 0 ∧ sh d = sh b with hD
  have hDmem : ∀ d, d ∈ D ↔ ∃ b b', c b b' ≠ 0 ∧ sh d = sh b := fun d => by simp [hD]
  have hDsh : ∀ x y, sh x = sh y → (x ∈ D ↔ y ∈ D) := by
    intro x y hxy
    rw [hDmem, hDmem, hxy]
  have hwit : ∀ d : B, ∃ p : B × B, d ∈ D → c p.1 p.2 ≠ 0 ∧ sh d = sh p.1 := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨b, b', hb⟩ := (hDmem d).1 hd
      exact ⟨(b, b'), fun _ => hb⟩
    · exact ⟨(d, d), fun hd' => absurd hd' hd⟩
  choose β hβ using hwit
  set z : A := ∑ d ∈ D, E d d with hz
  have hzE : ∀ x y, z * E x y = if x ∈ D then E x y else 0 := by
    intro x y
    rw [hz, Finset.sum_mul]
    by_cases hx : x ∈ D
    · rw [if_pos hx, Finset.sum_eq_single_of_mem x hx, h.mul_same rfl]
      intro d _ hd
      exact h.mul_of_ne hd _ _
    · rw [if_neg hx]
      refine Finset.sum_eq_zero fun d hd => h.mul_of_ne ?_ _ _
      rintro rfl
      exact hx hd
  have hEz : ∀ x y, E x y * z = if y ∈ D then E x y else 0 := by
    intro x y
    rw [hz, Finset.mul_sum]
    by_cases hy : y ∈ D
    · rw [if_pos hy, Finset.sum_eq_single_of_mem y hy, h.mul_same' rfl]
      intro d _ hd
      exact h.mul_of_ne (Ne.symm hd) _ _
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun d hd => h.mul_of_ne ?_ _ _
      rintro rfl
      exact hy hd
  have hzcomm : ∀ x y, Commute z (E x y) := by
    intro x y
    change z * E x y = E x y * z
    rw [hzE, hEz]
    by_cases hxy : sh x = sh y
    · simp only [hDsh x y hxy]
    · simp [h.eq_zero x y hxy]
  have hze : z * e = e := by
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_smul_comm, hzE]
    by_cases hxy : c x y = 0
    · rw [hxy, zero_smul, zero_smul]
    · rw [if_pos ((hDmem x).2 ⟨x, y, hxy, rfl⟩)]
  have hez : e * z = e := by
    rw [hc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_mul_assoc, hEz]
    by_cases hxy : c x y = 0
    · rw [hxy, zero_smul, zero_smul]
    · have hsh : sh x = sh y := by
        by_contra hne
        exact hxy (hc0 x y hne)
      rw [if_pos ((hDmem y).2 ⟨x, y, hxy, hsh.symm⟩)]
  obtain ⟨φ, hφ, hφe⟩ := exists_commute_of_sum_mul_eq (h.span k).toSubring hee hze hez
    (fun a ha => (h.commute_of_mem_span hzcomm ha).eq) D
    (fun d => (c (β d).1 (β d).2)⁻¹ • E d (β d).1) (fun d => E (β d).2 d)
    (fun d _ => Subalgebra.smul_mem _ (h.unit_mem_span _ _) _) (fun d _ => h.unit_mem_span _ _)
    (by
      rw [hz]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hsh : sh (β d).1 = sh (β d).2 := by
        by_contra hne
        exact (hβ d hd).1 (hc0 _ _ hne)
      rw [smul_mul_assoc, smul_mul_assoc, hc,
        h.unit_mul_sum_mul_unit c (hβ d hd).2 (hsh.symm.trans (hβ d hd).2.symm), smul_smul,
        inv_mul_cancel₀ (hβ d hd).1, one_smul])
    hg
  exact ⟨φ, fun b b' => hφ _ (h.unit_mem_span b b'), hφe⟩

end Compression

section Operators

variable {k M B σ : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype B] [DecidableEq B]
  {sh : B → σ} {E : B → B → Module.End k M}

/-- Block matrix units that are linear operators: units with a common middle index compose to a
unit on every vector, if the first two labels agree. -/
theorem apply_apply_same (h : IsBlockUnitFamily sh E) {x y : B} (hxy : sh x = sh y) (w : B)
    (m : M) : E x y (E y w m) = E x w m := by
  rw [← Module.End.mul_apply, h.mul_same hxy]

/-- Block matrix units that are linear operators: units with a common middle index compose to a
unit on every vector, if the last two labels agree. -/
theorem apply_apply_same' (h : IsBlockUnitFamily sh E) {y w : B} (hyw : sh y = sh w) (x : B)
    (m : M) : E x y (E y w m) = E x w m := by
  rw [← Module.End.mul_apply, h.mul_same' hyw]

/-- Block matrix units that are linear operators: units with different middle indices compose
to zero. -/
theorem apply_apply_of_ne (h : IsBlockUnitFamily sh E) {y z : B} (hyz : y ≠ z) (x w : B)
    (m : M) : E x y (E z w m) = 0 := by
  rw [← Module.End.mul_apply, h.mul_of_ne hyz, LinearMap.zero_apply]

/-- **Double commutant.** A linear operator on a vector space that commutes with every operator
commuting with a family of block matrix units lies in the algebra spanned by the family. -/
theorem mem_span_of_commute (h : IsBlockUnitFamily sh E) (f : Module.End k M)
    (hf : ∀ g : Module.End k M, (∀ b b', Commute g (E b b')) → Commute f g) : f ∈ h.span k := by
  classical
  rw [← h.sum_mul_diag f]
  refine sum_mem fun b' _ => ?_
  by_cases hb' : E b' b' = 0
  · rw [hb', mul_zero]
    exact zero_mem _
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, E b' b' m₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hb' (LinearMap.ext hcon)
  obtain ⟨l₀, hl₀⟩ : ∃ l : Module.Dual k M, l (E b' b' m₀) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hm₀ ((Module.forall_dual_apply_eq_zero_iff k _).1 hcon)
  set l : Module.Dual k M := (l₀ (E b' b' m₀))⁻¹ • l₀ with hl
  have hl1 : l (E b' b' m₀) = 1 := by simp [hl, hl₀]
  -- operators of rank one in each block, commuting with the units
  let φ : M → Module.End k M := fun v => ∑ b, (l.comp (E b' b)).smulRight (E b b' v)
  have hφ_apply : ∀ v m, φ v m = ∑ b, l (E b' b m) • E b b' v := by
    intro v m
    simp [φ, LinearMap.sum_apply]
  have hφ_comm : ∀ v c c', Commute (φ v) (E c c') := by
    intro v c c'
    by_cases hcc : sh c = sh c'
    · refine LinearMap.ext fun m => ?_
      rw [Module.End.mul_apply, Module.End.mul_apply, hφ_apply, hφ_apply, map_sum,
        Finset.sum_eq_single c, Finset.sum_eq_single c']
      · rw [h.apply_apply_same' hcc, map_smul, h.apply_apply_same hcc]
      · intro b _ hb
        rw [map_smul, h.apply_apply_of_ne (Ne.symm hb), smul_zero]
      · simp
      · intro b _ hb
        rw [h.apply_apply_of_ne hb, map_zero, zero_smul]
      · simp
    · rw [h.eq_zero c c' hcc]
      exact Commute.zero_right _
  have hφ0 : ∀ v, φ v (E b' b' m₀) = E b' b' v := by
    intro v
    rw [hφ_apply, Finset.sum_eq_single b']
    · rw [h.apply_apply_same rfl, hl1, one_smul]
    · intro b _ hb
      rw [h.apply_apply_of_ne hb, map_zero, zero_smul]
    · simp
  have key : f * E b' b' = ∑ b, l (E b' b (f (E b' b' m₀))) • E b b' := by
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, ← hφ0 v, ← Module.End.mul_apply, (hf _ (hφ_comm v)).eq,
      Module.End.mul_apply, hφ_apply, LinearMap.sum_apply]
    simp
  rw [key]
  exact sum_mem fun b _ => Subalgebra.smul_mem _ (h.unit_mem_span _ _) _

end Operators

section Factorisation

variable {k A B σ ι : Type*} [Field k] [Ring A] [Algebra k A] [Fintype B] [DecidableEq B]
  [DecidableEq σ] [Fintype ι] [DecidableEq ι] {sh : B → σ} {E : B → B → A}

/-- **Factorisation of an idempotent.** Let `c` be an idempotent matrix that vanishes between
indices with different labels, and `rep` a system of representatives of the labels. The element
`∑ c b b' • E b b'` of the algebra spanned by a family of block matrix units is a sum of products
`v i j * u i j`, where `u i j * v i j` is the diagonal unit of the representative `rep i` and the
other products `u i j * v i' j'` vanish; the number `r i` of the indices `j` for the label of
`rep i` is the trace of the corresponding block of `c`. -/
theorem exists_factorisation (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃! i, sh (rep i) = sh b) (c : Matrix B B k) (hc : c * c = c)
    (hc0 : ∀ b b', sh b ≠ sh b' → c b b' = 0) :
    ∃ (r : ι → ℕ) (u v : (i : ι) → Fin (r i) → A),
      (∀ i, (r i : k) = ∑ b with sh b = sh (rep i), c b b) ∧
      (∀ i j, u i j ∈ h.span k) ∧ (∀ i j, v i j ∈ h.span k) ∧
      (∀ i j, E (rep i) (rep i) * u i j = u i j) ∧
      (∀ i j, v i j * E (rep i) (rep i) = v i j) ∧
      (∀ i j i' j', u i j * v i' j' =
        if (⟨i, j⟩ : Σ i, Fin (r i)) = ⟨i', j'⟩ then E (rep i) (rep i) else 0) ∧
      ∑ i, ∑ j, v i j * u i j = ∑ b, ∑ b', c b b' • E b b' := by
  classical
  have hinj : ∀ i i', sh (rep i) = sh (rep i') → i = i' := by
    intro i i' hii
    obtain ⟨i₀, -, hi₀⟩ := hrep (rep i)
    rw [hi₀ i rfl, hi₀ i' hii.symm]
  -- the blocks of `c`
  let cb : ι → Matrix B B k := fun i =>
    Matrix.of fun b b' => if sh b = sh (rep i) then c b b' else 0
  have hcb : ∀ i, cb i * cb i = cb i := by
    intro i
    ext b b'
    simp only [cb, Matrix.mul_apply, Matrix.of_apply]
    by_cases hb : sh b = sh (rep i)
    · simp only [if_pos hb]
      have hcc : c b b' = ∑ x, c b x * c x b' := by rw [← Matrix.mul_apply, hc]
      rw [hcc]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sh x = sh (rep i)
      · rw [if_pos hx]
      · rw [if_neg hx, mul_zero, hc0 b x (by rw [hb]; exact Ne.symm hx), zero_mul]
    · simp [if_neg hb]
  choose r w a hr hw haw hwa using
    fun i => Matrix.exists_factorisation_of_mul_self_eq (cb i) (hcb i)
  have hw0 : ∀ i j b, sh b ≠ sh (rep i) → w i j b = 0 := by
    intro i j b hb
    rw [← hw i j]
    simp [Matrix.mulVec, dotProduct, cb, hb]
  refine ⟨r, fun i j => ∑ b, a i j b • E (rep i) b, fun i j => ∑ b, w i j b • E b (rep i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hr i, Matrix.trace, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [cb]
  · intro i j
    exact sum_mem fun b _ => Subalgebra.smul_mem _ (h.unit_mem_span _ _) _
  · intro i j
    exact sum_mem fun b _ => Subalgebra.smul_mem _ (h.unit_mem_span _ _) _
  · intro i j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm, h.mul_same rfl]
  · intro i j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, h.mul_same' rfl]
  · intro i j i' j'
    have h1 : (∑ b, a i j b • E (rep i) b) * (∑ b, w i' j' b • E b (rep i')) =
        ∑ b, (a i j b * w i' j' b) • (E (rep i) b * E b (rep i')) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single b]
      · rw [smul_mul_smul_comm]
      · intro b' _ hb'
        rw [smul_mul_smul_comm, h.mul_of_ne (Ne.symm hb'), smul_zero]
      · simp
    rw [h1]
    by_cases hii : i = i'
    · subst hii
      have h2 : ∀ b, (a i j b * w i j' b) • (E (rep i) b * E b (rep i)) =
          (a i j b * w i j' b) • E (rep i) (rep i) := by
        intro b
        by_cases hb : sh b = sh (rep i)
        · rw [h.mul_same' hb]
        · rw [hw0 i j' b hb, mul_zero, zero_smul, zero_smul]
      simp only [h2]
      rw [← Finset.sum_smul, haw]
      by_cases hjj : j = j'
      · subst hjj
        simp
      · rw [if_neg hjj, zero_smul, if_neg]
        intro heq
        exact hjj (by simpa using heq)
    · rw [if_neg (fun heq => hii (congrArg Sigma.fst heq))]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : sh b = sh (rep i')
      · rw [h.eq_zero (rep i) b (fun hh => hii (hinj i i' (hh.trans hb))), zero_mul, smul_zero]
      · rw [hw0 i' j' b hb, mul_zero, zero_smul]
  · have h1 : ∀ i, ∑ j, (∑ b, w i j b • E b (rep i)) * (∑ b, a i j b • E (rep i) b) =
        ∑ b, ∑ b', cb i b b' • E b b' := by
      intro i
      calc ∑ j, (∑ b, w i j b • E b (rep i)) * (∑ b, a i j b • E (rep i) b)
          = ∑ j, ∑ b, ∑ b', (w i j b * a i j b') • E b b' := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [smul_mul_smul_comm]
            by_cases hb : sh b = sh (rep i)
            · rw [h.mul_same hb]
            · rw [hw0 i j b hb, zero_mul, zero_smul, zero_smul]
        _ = ∑ b, ∑ b', (∑ j, w i j b * a i j b') • E b b' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => ?_
            rw [Finset.sum_smul]
        _ = ∑ b, ∑ b', cb i b b' • E b b' := by simp only [hwa]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    obtain ⟨i₀, hi₀, hi₀'⟩ := hrep b
    rw [Finset.sum_eq_single i₀]
    · simp [cb, hi₀.symm]
    · intro i _ hi
      have hne : sh b ≠ sh (rep i) := fun hh => hi (hi₀' i hh.symm)
      simp [cb, hne]
    · simp

/-- **Factorisation of an idempotent**, for an algebra whose elements are expanded in a family
of block matrix units with the entries of a matrix representation `ρ` as coefficients: every
idempotent `P` is a sum of products `v i j * u i j`, where `u i j * v i j` is the diagonal unit
of the representative `rep i` and the other products `u i j * v i' j'` vanish; the number of the
indices `j` for the label of `rep i` is the trace of the corresponding block of `ρ P`. -/
theorem exists_factorisation_of_idempotent (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃! i, sh (rep i) = sh b) (ρ : A →ₐ[k] Matrix B B k)
    (hρ : ∀ a, a = ∑ b, ∑ b', ρ a b b' • E b b')
    (hρ0 : ∀ a b b', sh b ≠ sh b' → ρ a b b' = 0) {P : A} (hP : P * P = P) :
    ∃ (r : ι → ℕ) (u v : (i : ι) → Fin (r i) → A),
      (∀ i, (r i : k) = ∑ b with sh b = sh (rep i), ρ P b b) ∧
      (∀ i j, u i j ∈ h.span k) ∧ (∀ i j, v i j ∈ h.span k) ∧
      (∀ i j, E (rep i) (rep i) * u i j = u i j) ∧
      (∀ i j, v i j * E (rep i) (rep i) = v i j) ∧
      (∀ i j i' j', u i j * v i' j' =
        if (⟨i, j⟩ : Σ i, Fin (r i)) = ⟨i', j'⟩ then E (rep i) (rep i) else 0) ∧
      ∑ i, ∑ j, v i j * u i j = P := by
  obtain ⟨r, u, v, hr, hu, hv, hEu, hvE, huv, hsum⟩ :=
    h.exists_factorisation rep hrep (ρ P) (by rw [← map_mul, hP]) (hρ0 P)
  exact ⟨r, u, v, hr, hu, hv, hEu, hvE, huv, hsum.trans (hρ P).symm⟩

end Factorisation

section CentralizerEquiv

variable {k M B σ ι : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype B] [DecidableEq B]
  {sh : B → σ} {E : B → B → Module.End k M}

/-- Restriction of the operators commuting with a family of operators `E b b'` to the ranges of
the diagonal operators `E (rep i) (rep i)`, as a homomorphism of algebras. -/
noncomputable def centralizerRestrict (E : B → B → Module.End k M) (rep : ι → B) :
    Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2) →ₐ[k]
      Π i, Module.End k (LinearMap.range (E (rep i) (rep i))) where
  toFun φ i := φ.1.restrict (p := LinearMap.range (E (rep i) (rep i)))
    (q := LinearMap.range (E (rep i) (rep i))) (fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      refine ⟨φ.1 y, ?_⟩
      exact congrArg (fun f : Module.End k M => f y)
        ((Subalgebra.mem_centralizer_iff k).1 φ.2 _ ⟨(rep i, rep i), rfl⟩))
  map_one' := by ext i x; rfl
  map_mul' φ ψ := by ext i x; rfl
  map_zero' := by ext i x; rfl
  map_add' φ ψ := by ext i x; rfl
  commutes' c := by ext i x; rfl

omit [Fintype B] [DecidableEq B] in
/-- The restriction of a commuting operator acts as the operator itself. -/
@[simp]
theorem centralizerRestrict_apply (rep : ι → B)
    (φ : Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)) (i : ι)
    (x : LinearMap.range (E (rep i) (rep i))) :
    (centralizerRestrict E rep φ i x : M) = φ.1 x :=
  rfl

/-- An operator commuting with a family of block matrix units is determined by its restrictions
to the ranges of the diagonal units of representatives of all labels. -/
theorem centralizerRestrict_injective (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃ i, sh (rep i) = sh b) : Function.Injective (centralizerRestrict E rep) := by
  refine (injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext ?_
  have hcomm : ∀ b b', E b b' * φ.1 = φ.1 * E b b' := fun b b' =>
    (Subalgebra.mem_centralizer_iff k).1 φ.2 _ ⟨(b, b'), rfl⟩
  rw [← h.sum_mul_diag φ.1]
  refine Finset.sum_eq_zero fun b _ => LinearMap.ext fun m => ?_
  obtain ⟨i, hi⟩ := hrep b
  have h1 : φ.1 (E (rep i) b m) = 0 := by
    have h2 : (centralizerRestrict E rep φ i
        ⟨E (rep i) (rep i) (E (rep i) b m), LinearMap.mem_range_self _ _⟩ : M) = 0 := by
      rw [hφ]
      rfl
    have h3 : φ.1 (E (rep i) (rep i) (E (rep i) b m)) = 0 := h2
    rwa [h.apply_apply_same rfl] at h3
  rw [Module.End.mul_apply, ← h.apply_apply_same hi.symm b m, ← Module.End.mul_apply,
    ← hcomm, Module.End.mul_apply, h1, map_zero, LinearMap.zero_apply]

/-- Every family of operators on the ranges of the diagonal units of a system of representatives
of the labels is the restriction of an operator commuting with the block matrix units. -/
theorem centralizerRestrict_surjective (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃! i, sh (rep i) = sh b) : Function.Surjective (centralizerRestrict E rep) := by
  classical
  intro ψ
  choose idx hidx huniq using hrep
  have hidx_rep : ∀ i, idx (rep i) = i := fun i => (huniq (rep i) i rfl).symm
  -- the operators `ψ i`, extended to the whole space through the diagonal units
  let ψ' : ι → Module.End k M := fun i =>
    (LinearMap.range (E (rep i) (rep i))).subtype ∘ₗ ψ i ∘ₗ (E (rep i) (rep i)).rangeRestrict
  have hψ'_apply : ∀ i m, ψ' i m = (ψ i ⟨E (rep i) (rep i) m, LinearMap.mem_range_self _ _⟩ : M) :=
    fun i m => rfl
  have hEψ' : ∀ i m, E (rep i) (rep i) (ψ' i m) = ψ' i m := by
    intro i m
    obtain ⟨y, hy⟩ := (ψ i ⟨E (rep i) (rep i) m, LinearMap.mem_range_self _ _⟩).2
    rw [hψ'_apply, ← hy, h.apply_apply_same rfl]
  set φ : Module.End k M := ∑ b, E b (rep (idx b)) * ψ' (idx b) * E (rep (idx b)) b with hφ
  have hφmem : φ ∈ Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2) := by
    refine (Subalgebra.mem_centralizer_iff k).2 fun g hg => ?_
    obtain ⟨⟨c, c'⟩, rfl⟩ := hg
    simp only
    by_cases hcc : sh c = sh c'
    · have hi : idx c = idx c' := huniq c' (idx c) ((hidx c).trans hcc)
      rw [hφ, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single c', Finset.sum_eq_single c]
      · rw [← mul_assoc, ← mul_assoc, h.mul_same hcc, mul_assoc _ _ (E c c'), h.mul_same' hcc, hi]
      · intro b _ hb
        rw [mul_assoc, h.mul_of_ne hb, mul_zero]
      · simp
      · intro b _ hb
        rw [← mul_assoc, ← mul_assoc, h.mul_of_ne (Ne.symm hb), zero_mul, zero_mul]
      · simp
    · rw [h.eq_zero c c' hcc, zero_mul, mul_zero]
  refine ⟨⟨φ, hφmem⟩, ?_⟩
  funext i
  refine LinearMap.ext fun x => Subtype.ext ?_
  obtain ⟨y, hy⟩ := x.2
  have hx : E (rep i) (rep i) (x : M) = x := by rw [← hy, h.apply_apply_same rfl]
  rw [centralizerRestrict_apply]
  change φ (x : M) = _
  rw [hφ, LinearMap.sum_apply, Finset.sum_eq_single (rep i)]
  · rw [hidx_rep, Module.End.mul_apply, Module.End.mul_apply, hx, hEψ', hψ'_apply]
    congr 2
    exact Subtype.ext hx
  · intro b _ hb
    rw [Module.End.mul_apply, Module.End.mul_apply, ← hx, h.apply_apply_of_ne hb, map_zero,
      map_zero]
  · simp

/-- **The commutant of a family of block matrix units** acting on a vector space is the product,
over a system of representatives of the labels, of the algebras of all linear operators on the
ranges of the diagonal units. -/
noncomputable def centralizerEquiv (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃! i, sh (rep i) = sh b) :
    Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2) ≃ₐ[k]
      Π i, Module.End k (LinearMap.range (E (rep i) (rep i))) :=
  AlgEquiv.ofBijective (centralizerRestrict E rep)
    ⟨h.centralizerRestrict_injective rep fun b => (hrep b).exists,
      h.centralizerRestrict_surjective rep hrep⟩

/-- The equivalence of the commutant of a family of block matrix units with a product of
algebras of linear operators is the restriction of operators. -/
@[simp]
theorem centralizerEquiv_apply (h : IsBlockUnitFamily sh E) (rep : ι → B)
    (hrep : ∀ b, ∃! i, sh (rep i) = sh b)
    (φ : Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)) (i : ι)
    (x : LinearMap.range (E (rep i) (rep i))) :
    (h.centralizerEquiv rep hrep φ i x : M) = φ.1 x :=
  rfl

end CentralizerEquiv

section MatrixRep

variable {R A B σ : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype B] [DecidableEq B]
  {sh : B → σ}

/-- The images of a family of block matrix units under a homomorphism of algebras span the image
of the span of the family. -/
theorem span_map {E : B → B → A} (h : IsBlockUnitFamily sh E) {A' : Type*} [Ring A']
    [Algebra R A'] (τ : A →ₐ[R] A') :
    (h.map (τ : A →+* A')).span R = (h.span R).map τ := by
  refine Subalgebra.toSubmodule_injective ?_
  rw [Subalgebra.map_toSubmodule]
  change Submodule.span R (Set.range fun p : B × B => τ (E p.1 p.2)) =
    (Submodule.span R (Set.range fun p : B × B => E p.1 p.2)).map τ.toLinearMap
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

/-- **Matrix units from a matrix representation.** An algebra with an injective representation
by matrices, whose image consists of all matrices that vanish between indices with different
labels, is spanned by a family of block matrix units, the preimages of the matrix units between
indices with equal labels. -/
theorem exists_of_matrixRep (ρ : A →ₐ[R] Matrix B B R) (hinj : Function.Injective ρ)
    (hrange : ∀ x, x ∈ ρ.range ↔ ∀ b b', sh b ≠ sh b' → x b b' = 0) :
    ∃ (E : B → B → A) (h : IsBlockUnitFamily sh E),
      (∀ b b', sh b = sh b' → ρ (E b b') = Matrix.single b b' 1) ∧
      (∀ a, a = ∑ b, ∑ b', ρ a b b' • E b b') ∧ h.span R = ⊤ := by
  classical
  have hX : ∀ b b', (if sh b = sh b' then Matrix.single b b' (1 : R) else 0) ∈ ρ.range := by
    intro b b'
    refine (hrange _).2 fun x y hxy => ?_
    by_cases hb : sh b = sh b'
    · rw [if_pos hb, Matrix.single_apply, if_neg]
      rintro ⟨rfl, rfl⟩
      exact hxy hb
    · rw [if_neg hb]
      rfl
  choose E hE using fun b b' => (AlgHom.mem_range ρ).1 (hX b b')
  have hEsame : ∀ b b', sh b = sh b' → ρ (E b b') = Matrix.single b b' 1 := fun b b' hb => by
    rw [hE, if_pos hb]
  have h : IsBlockUnitFamily sh E :=
    { mul_eq := by
        intro b b' c c' hb hc
        apply hinj
        rw [map_mul, hEsame b b' hb, hEsame c c' hc]
        by_cases hbc : b' = c
        · subst hbc
          rw [if_pos rfl, hEsame b c' (hb.trans hc), Matrix.single_mul_single_same, mul_one]
        · rw [if_neg hbc, map_zero, Matrix.single_mul_single_of_ne _ _ _ _ hbc]
      sum_eq_one := by
        apply hinj
        rw [map_sum, map_one]
        simp only [hEsame _ _ rfl]
        exact Matrix.sum_single_one
      eq_zero := by
        intro b b' hb
        apply hinj
        rw [hE, if_neg hb, map_zero] }
  have hexp : ∀ a, a = ∑ b, ∑ b', ρ a b b' • E b b' := by
    intro a
    apply hinj
    rw [map_sum]
    conv_lhs => rw [Matrix.matrix_eq_sum_single (ρ a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [map_smul, hE]
    by_cases hb : sh b = sh b'
    · rw [if_pos hb, Matrix.smul_single, smul_eq_mul, mul_one]
    · rw [if_neg hb, smul_zero, (hrange (ρ a)).1 (AlgHom.mem_range_self ρ a) b b' hb,
        Matrix.single_zero]
  refine ⟨E, h, hEsame, hexp, ?_⟩
  refine eq_top_iff.2 fun a _ => ?_
  rw [hexp a]
  exact h.sum_smul_mem_span _

end MatrixRep

section Semisimple

variable {k M B σ : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype B] [DecidableEq B]
  {sh : B → σ} {E : B → B → Module.End k M}

omit [Fintype B] [DecidableEq B] in
/-- The labels of a finite index type have a system of representatives indexed by the labels
that occur. -/
theorem exists_rep (sh : B → σ) :
    ∃ rep : Set.range sh → B, ∀ b, ∃! i, sh (rep i) = sh b := by
  refine ⟨fun s => s.2.choose, fun b => ⟨⟨sh b, Set.mem_range_self b⟩, ?_, ?_⟩⟩
  · exact (⟨sh b, Set.mem_range_self b⟩ : Set.range sh).2.choose_spec
  · intro i hi
    exact Subtype.ext (i.2.choose_spec.symm.trans hi)

/-- **The commutant is semisimple.** The algebra of the operators on a finite-dimensional vector
space that commute with a family of block matrix units is a semisimple ring. -/
theorem isSemisimpleRing_centralizer (h : IsBlockUnitFamily sh E) [Module.Finite k M] :
    IsSemisimpleRing (Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)) := by
  obtain ⟨rep, hrep⟩ := exists_rep sh
  have : ∀ i, IsSemisimpleRing (Module.End k (LinearMap.range (E (rep i) (rep i)))) :=
    fun i => IsSemisimpleRing.moduleEnd k _
  exact (h.centralizerEquiv rep hrep).symm.toRingEquiv.isSemisimpleRing

/-- **Stable subspaces are ranges of idempotents.** A subspace of a finite-dimensional vector
space that is stable under all operators commuting with a family of block matrix units is the
range of an idempotent of the algebra spanned by the family. -/
theorem exists_idempotent_range_eq (h : IsBlockUnitFamily sh E) [Module.Finite k M]
    (N : Submodule k M)
    (hN : ∀ ψ : Module.End k M, (∀ b b', Commute ψ (E b b')) → ∀ x ∈ N, ψ x ∈ N) :
    ∃ p ∈ h.span k, p * p = p ∧ LinearMap.range p = N := by
  classical
  have hmem : ∀ ψ : Module.End k M,
      ψ ∈ Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2) ↔
        ∀ b b', Commute ψ (E b b') := by
    intro ψ
    rw [Subalgebra.mem_centralizer_iff]
    constructor
    · intro hψ b b'
      exact (hψ _ ⟨(b, b'), rfl⟩).symm
    · rintro hψ _ ⟨p, rfl⟩
      exact (hψ p.1 p.2).eq.symm
  have : IsSemisimpleRing (Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)) :=
    h.isSemisimpleRing_centralizer
  -- `N` as a module over the commutant, and a complement
  let N' : Submodule (Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)) M :=
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun ψ x hx => hN ψ.1 ((hmem _).1 ψ.2) x hx }
  obtain ⟨Q, hQ⟩ := exists_isCompl N'
  let π : M →ₗ[Subalgebra.centralizer k (Set.range fun p : B × B => E p.1 p.2)] M :=
    N'.subtype ∘ₗ Submodule.projectionOnto N' Q hQ
  have hπN : ∀ m, π m ∈ N := fun m => (Submodule.projectionOnto N' Q hQ m).2
  have hπid : ∀ x ∈ N, π x = x := fun x hx =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hQ ⟨x, hx⟩)
  let p : Module.End k M := π.restrictScalars k
  have hp : ∀ m, p m = π m := fun m => rfl
  refine ⟨p, h.mem_span_of_commute p fun g hg => ?_, ?_, ?_⟩
  · refine LinearMap.ext fun m => ?_
    exact π.map_smul ⟨g, (hmem g).2 hg⟩ m
  · refine LinearMap.ext fun m => ?_
    rw [Module.End.mul_apply, hp, hp, hπid _ (hπN m)]
  · refine le_antisymm ?_ fun x hx => ⟨x, hπid x hx⟩
    rintro _ ⟨m, rfl⟩
    exact hπN m

end Semisimple

end IsBlockUnitFamily
