/-
The circles, annuli and tubed surfaces of a split manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Tubed.InFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SolidTorusCore

/-!
# The setting of the boundary slope argument

The surface of a split manifold meets the torus in `2 num` circles, numbered along the torus, and
between the circles `l` and `l + 1` lies the annulus `l`, on the first piece for odd and on the
second for even `l`.  The surface tubed along one annulus, and the subgroup that the circles
normally generate in the group of a set, are what the steps of the argument speak of: capping a
set along circles is killing that subgroup, so no capped space is needed.

## Main definitions

* `CyclicSurgery.Split.circle`, `annulus`, `tubedAt`: circles, annuli, tubed surfaces.
* `CyclicSurgery.Split.circleKernel`: the normal closure of the loops along some of the circles.
* `CyclicSurgery.Split.swap`: the same split with the two pieces exchanged.

## Main results

* `CyclicSurgery.Split.circle_mem_surface`, `annulus_subset_pieceOne`, `annulus_subset_pieceTwo`
* `CyclicSurgery.Split.circleKernel_le_ker`: what the circle kernel is for.
-/

open Set Topology Real
open scoped unitInterval NNReal
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The `l`-th circle of the surface on the torus. -/
def circle (l : ℕ) : C(Circle, M) :=
  ⟨fun u => S.torus (u, Circle.exp (π * l / S.num)), S.torus.continuous.comp (by fun_prop)⟩

/-- The annulus of the torus between the circles `l` and `l + 1`. -/
def annulus (l : ℕ) : Set M :=
  (fun p : Circle × ℝ => S.torus (p.1, Circle.exp (π * p.2 / S.num))) ''
    (univ ×ˢ Icc (l : ℝ) (l + 1))

/-- The surface tubed along the annulus `l`. -/
def tubedAt (l : ℕ) : Set M := S.surface ∪ S.annulus l

/-- The height test on the torus at the height `t`. -/
theorem im_exp_pow_num (t : ℝ) :
    ((Circle.exp (π * t / S.num) : ℂ) ^ S.num).im = sin (π * t) := by
  have h : (S.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  rw [TubedPosition.im_exp_pow, show (S.num : ℝ) * (π * t / S.num) = π * t by field_simp]

/-- The circles lie on the surface. -/
theorem circle_mem_surface (l : ℕ) (u : Circle) : S.circle l u ∈ S.surface := by
  have h : ((Circle.exp (π * l / S.num) : ℂ) ^ S.num).im = 0 := by
    rw [S.im_exp_pow_num, mul_comm, sin_nat_mul_pi]
  exact ⟨(S.collar_mem_pieceOne _).2 h.le, (S.collar_mem_pieceTwo _).2 h.ge⟩

/-- The sign of the sine between two neighbouring zeros. -/
theorem neg_one_pow_mul_sin_nonneg {l : ℕ} {t : ℝ} (ht : t ∈ Icc (l : ℝ) (l + 1)) :
    0 ≤ (-1) ^ l * sin (π * t) := by
  have h : sin (π * t) = (-1) ^ l * sin (π * (t - l)) := by
    rw [show π * t = π * (t - l) + l * π by ring, sin_add_nat_mul_pi]
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨l, rfl⟩, one_mul]
  exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le (by linarith [ht.1]))
    (mul_le_of_le_one_right pi_pos.le (by linarith [ht.2]))

/-- The annuli of odd number lie on the first piece. -/
theorem annulus_subset_pieceOne {l : ℕ} (hl : Odd l) : S.annulus l ⊆ S.pieceOne := by
  rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
  refine (S.collar_mem_pieceOne _).2 ?_
  rw [S.im_exp_pow_num]
  have := neg_one_pow_mul_sin_nonneg ht
  rwa [hl.neg_one_pow, neg_one_mul, neg_nonneg] at this

/-- The annuli of even number lie on the second piece. -/
theorem annulus_subset_pieceTwo {l : ℕ} (hl : Even l) : S.annulus l ⊆ S.pieceTwo := by
  rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
  refine (S.collar_mem_pieceTwo _).2 ?_
  rw [S.im_exp_pow_num]
  simpa [hl.neg_one_pow] using neg_one_pow_mul_sin_nonneg ht

/-- The normal closure, in the group of a set, of the loops along the given circles in it. -/
def circleKernel {A : Set M} (x : A) (L : Set ℕ) : Subgroup (FundamentalGroup A x) :=
  Subgroup.normalClosure {g | ∃ l ∈ L, ∃ f : C(Circle, A), (∀ u, (f u : M) = S.circle l u) ∧
    ∃ (y : Circle) (c : Path x (f y)) (k : Path y y),
      g = FundamentalGroup.fromPath (qmk ((c.trans (k.map f.continuous)).trans c.symm))}

/-- A homomorphism that kills the loops through the circles kills the circle kernel. -/
theorem circleKernel_le_ker {A : Set M} {x : A} {L : Set ℕ} {G : Type*} [Group G]
    (ψ : FundamentalGroup A x →* G)
    (h : ∀ l ∈ L, ∀ f : C(Circle, A), (∀ u, (f u : M) = S.circle l u) →
      Canon.KillsLoopsThrough ψ f) :
    S.circleKernel x L ≤ ψ.ker := by
  refine Subgroup.normalClosure_le_normal ?_
  rintro _ ⟨l, hl, f, hf, y, c, k, rfl⟩
  exact MonoidHom.mem_ker.2 (h l hl f hf y c k)

/-- The circle kernel is normal. -/
instance circleKernel_normal {A : Set M} (x : A) (L : Set ℕ) : (S.circleKernel x L).Normal :=
  Subgroup.normalClosure_normal

/-- More circles give a larger kernel. -/
theorem circleKernel_mono {A : Set M} (x : A) {L L' : Set ℕ} (h : L ⊆ L') :
    S.circleKernel x L ≤ S.circleKernel x L' :=
  Subgroup.normalClosure_mono fun _ ⟨l, hl, hg⟩ => ⟨l, h hl, hg⟩

/-- Half a period turns the height test round. -/
theorem exp_pi_div_num_pow : ((Circle.exp (π / S.num) : Circle) : ℂ) ^ S.num = -1 := by
  have h : (S.num : ℂ) ≠ 0 := Nat.cast_ne_zero.2 S.num_pos.ne'
  rw [Circle.coe_exp, ← Complex.exp_nat_mul, show (S.num : ℂ) *
    (((π / S.num : ℝ) : ℂ) * Complex.I) = π * Complex.I by push_cast; field_simp]
  exact Complex.exp_pi_mul_I

/-- The split with the two pieces exchanged, the circles moved on by one. -/
def swap : Split M where
  pieceOne := S.pieceTwo
  pieceTwo := S.pieceOne
  isClosed_pieceOne := S.isClosed_pieceTwo
  isClosed_pieceTwo := S.isClosed_pieceOne
  union_eq_univ := (union_comm _ _).trans S.union_eq_univ
  num := S.num
  num_pos := S.num_pos
  collar := S.collar ∘
    ((((Homeomorph.refl Circle).prodCongr (Homeomorph.mulRight (Circle.exp (π / S.num)))).prodCongr
      (Homeomorph.refl ℝ≥0)))
  isOpenEmbedding_collar := S.isOpenEmbedding_collar.comp (Homeomorph.isOpenEmbedding _)
  collar_mem_pieceOne q := by
    rw [Function.comp_apply, S.collar_mem_pieceTwo]
    show 0 ≤ (((q.1.2 * Circle.exp (π / S.num) : Circle) : ℂ) ^ S.num).im ↔ _
    rw [Circle.coe_mul, mul_pow, S.exp_pi_div_num_pow, mul_neg_one, Complex.neg_im, neg_nonneg]
  collar_mem_pieceTwo q := by
    rw [Function.comp_apply, S.collar_mem_pieceOne]
    show (((q.1.2 * Circle.exp (π / S.num) : Circle) : ℂ) ^ S.num).im ≤ 0 ↔ _
    rw [Circle.coe_mul, mul_pow, S.exp_pi_div_num_pow, mul_neg_one, Complex.neg_im, neg_nonpos]

/-- The exchanged split has the same surface. -/
theorem swap_surface : S.swap.surface = S.surface := inter_comm _ _

/-- The circles of the exchanged split are those of the split, moved on by one. -/
theorem swap_circle (l : ℕ) : S.swap.circle l = S.circle (l + 1) := by
  ext u
  show S.collar ((u, Circle.exp (π * l / S.num) * Circle.exp (π / S.num)), 0) = _
  rw [← Circle.exp_add]
  congr 4
  push_cast
  ring

end CyclicSurgery.Split

end
