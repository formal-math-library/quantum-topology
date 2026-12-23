/-
Intersection points of two surfaces sorted by the sheets of a covering.
-/
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Topology.Covering.Quotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Intersection numbers sorted by sheets

Let `p : E → N` be a quotient covering map by a group `G` and let `f : A → N`, `g : B → N` lift
to `fl : A → E`, `gl : B → E`.  A common point `f a = g b` lies on exactly one sheet `x : G`, the
one with `fl a = x • gl b`, and the sheet number at `x` is the sum of the signs of the common
points on that sheet.  For the universal covering these are the coefficients of the intersection
number in the group ring of the fundamental group: common points on one sheet with opposite
signs are the corners of a loop that is null-homotopic.

## Main results

* `DiscEmbedding.intersectionNumber_eq_finsum_sheetNumber`: the sheet numbers add up to the
  intersection number.
* `DiscEmbedding.sheetNumber_swap`: exchanging the surfaces inverts the sheet.
-/

open scoped Manifold
open Function Module

noncomputable section

namespace DiscEmbedding

open Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]
  {E : Type*} [TopologicalSpace E] {p : E → N} {G : Type*} [Group G] [MulAction G E]
  {oA : Orientation IA A} {oB : Orientation IB B} {oN : Orientation IN N}
  {f : A → N} {g : B → N} {fl : A → E} {gl : B → E}

open scoped Classical in
/-- The sum of the signs of the common points of `f` and `g` whose lifts lie on the sheet `x`. -/
def sheetNumber (oA : Orientation IA A) (oB : Orientation IB B) (oN : Orientation IN N)
    (f : A → N) (g : B → N) (fl : A → E) (gl : B → E) (x : G) : ℤ :=
  ∑ᶠ q : A × B, if fl q.1 = x • gl q.2 then intersectionSign oA oB oN f g q.1 q.2 else 0

omit [TopologicalSpace A] [TopologicalSpace B] [FiniteDimensional ℝ EA] [IsManifold IA 1 A]
  [FiniteDimensional ℝ EB] [IsManifold IB 1 B] [FiniteDimensional ℝ EN] [IsManifold IN 1 N] in
/-- A common point lies on exactly one sheet. -/
theorem existsUnique_sheet (hp : IsQuotientCoveringMap p G) (hf : ∀ a, p (fl a) = f a)
    (hg : ∀ b, p (gl b) = g b) {a : A} {b : B} (h : f a = g b) :
    ∃! x : G, fl a = x • gl b := by
  have := hp.isCancelSMul
  obtain ⟨x, hx⟩ := hp.apply_eq_iff_mem_orbit.1 (((hf a).trans h).trans (hg b).symm)
  exact ⟨x, hx.symm, fun y hy => IsCancelSMul.right_cancel _ _ (gl b) (hy.symm.trans hx.symm)⟩

omit [TopologicalSpace E] [FiniteDimensional ℝ EN] in
open scoped Classical in
/-- If the signs are supported in a finite set, so is the sum on each sheet. -/
theorem sheetNumber_eq_sum {s : Finset (A × B)}
    (hs : ∀ q : A × B, intersectionSign oA oB oN f g q.1 q.2 ≠ 0 → q ∈ s) (x : G) :
    sheetNumber oA oB oN f g fl gl x =
      ∑ q ∈ s, if fl q.1 = x • gl q.2 then intersectionSign oA oB oN f g q.1 q.2 else 0 := by
  refine finsum_eq_sum_of_support_subset _ fun q hq => hs q fun h => hq ?_
  simp [h]

omit [FiniteDimensional ℝ EN] in
/-- **The sheet numbers add up to the intersection number.** -/
theorem intersectionNumber_eq_finsum_sheetNumber (hp : IsQuotientCoveringMap p G)
    (hf : ∀ a, p (fl a) = f a) (hg : ∀ b, p (gl b) = g b)
    (hfin : (support fun q : A × B => intersectionSign oA oB oN f g q.1 q.2).Finite) :
    (fun x : G => sheetNumber oA oB oN f g fl gl x).HasFiniteSupport ∧
      intersectionNumber oA oB oN f g = ∑ᶠ x : G, sheetNumber oA oB oN f g fl gl x := by
  classical
  have hs : ∀ q : A × B, intersectionSign oA oB oN f g q.1 q.2 ≠ 0 → q ∈ hfin.toFinset :=
    fun q hq => hfin.mem_toFinset.2 hq
  have hex : ∀ q ∈ hfin.toFinset, ∃ x : G, ∀ y, fl q.1 = y • gl q.2 ↔ y = x := fun q hq => by
    obtain ⟨x, hx, huniq⟩ := existsUnique_sheet hp hf hg
      (intersectionSign_ne_zero_iff.1 (hfin.mem_toFinset.1 hq)).1
    exact ⟨x, fun y => ⟨huniq y, fun h => h ▸ hx⟩⟩
  choose! σ hσ using hex
  have hsheet : ∀ x, sheetNumber oA oB oN f g fl gl x = ∑ q ∈ hfin.toFinset,
      if x = σ q then intersectionSign oA oB oN f g q.1 q.2 else 0 := fun x => by
    rw [sheetNumber_eq_sum hs]
    exact Finset.sum_congr rfl fun q hq => by simp only [hσ q hq]
  have hsupp : support (fun x : G => sheetNumber oA oB oN f g fl gl x) ⊆
      ↑(hfin.toFinset.image σ) := fun x hx => by
    by_contra hxs
    refine hx ((hsheet x).trans (Finset.sum_eq_zero fun q hq => if_neg fun h => hxs ?_))
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨q, hq, h.symm⟩)
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl fun x _ => hsheet x,
    Finset.sum_comm]
  refine (finsum_eq_sum_of_support_subset _ fun q hq => hs q hq).trans ?_
  exact Finset.sum_congr rfl fun q hq => by
    rw [Finset.sum_ite_eq' _ (σ q), if_pos (Finset.mem_image_of_mem σ hq)]

omit [TopologicalSpace E] [FiniteDimensional ℝ EN] in
/-- Moving the first lift by `y` shifts the sheets on the left. -/
theorem sheetNumber_smul_left (y x : G) :
    sheetNumber oA oB oN f g (fun a => y • fl a) gl x =
      sheetNumber oA oB oN f g fl gl (y⁻¹ * x) := by
  classical
  refine finsum_congr fun q => if_congr ?_ rfl rfl
  rw [mul_smul]
  exact eq_inv_smul_iff.symm

omit [TopologicalSpace E] in
/-- **Exchanging the two surfaces inverts the sheet** and multiplies by `(-1) ^ (dim A * dim B)`:
the intersection number in the group ring is Hermitian. -/
theorem sheetNumber_swap (x : G) :
    sheetNumber oB oA oN g f gl fl x =
      (-1) ^ (finrank ℝ EA * finrank ℝ EB) * sheetNumber oA oB oN f g fl gl x⁻¹ := by
  classical
  rw [sheetNumber, sheetNumber, mul_finsum, ← finsum_comp_equiv (Equiv.prodComm A B)]
  refine finsum_congr fun q => ?_
  rw [mul_ite, mul_zero]
  refine if_congr ?_ (intersectionSign_swap oA oB oN f g q.1 q.2) rfl
  exact eq_comm.trans eq_inv_smul_iff.symm

end DiscEmbedding
