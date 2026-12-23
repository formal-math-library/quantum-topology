/-
Euler counts of finite cell surfaces and of their orbits under a map of prime order.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Euler counts of orbits of cells

A finite two-dimensional incidence system in which each one-cell has two ends, connected through
the one-cells from below and from above, has Euler count at most two, and at most one when some
one-cell lies under a single two-cell. It is at least two when it is closed and every mod 2 cocycle
is a coboundary. The orbits of the cells of such a surface under a map of prime order form such a
system when no one-cell is fixed, so the Euler count `χ` and the number `k` of fixed vertices
satisfy `χ + (p - 1) k ≤ 2 p`, with `p` in place of `2 p` when there is a boundary, and
`p ∣ χ - k`.

## Main definitions

* `SmithConjecture.CellCount.IsIncidence`: cells of three dimensions with their sides.
* `SmithConjecture.CellCount.IsCellSurface`: a set of vertex sets which forms cells of a surface.
* `SmithConjecture.CellCount.IsSymmetry`: a map of prime order without fixed one-cells.

## Main results

* `SmithConjecture.CellCount.IsSymmetry.euler_bound`: the bounds and the divisibility.
* `SmithConjecture.CellCount.IsCellSurface.euler_le`, `IsCellSurface.euler_ge`.
-/

open Finset Function Relation

namespace SmithConjecture.CellCount

variable {β : Type*} [DecidableEq β]

/-- Cells of dimensions zero, one and two with the sets of their sides, connected from below and
from above, at most two two-cells at each one-cell. -/
structure IsIncidence (V Ed Fa : Finset β) (b₁ b₂ : β → Finset β) : Prop where
  nonempty : Fa.Nonempty
  subset₁ : ∀ e ∈ Ed, b₁ e ⊆ V
  card₁ : ∀ e ∈ Ed, (b₁ e).card = 2
  subset₂ : ∀ u ∈ Fa, b₂ u ⊆ Ed
  even : ∀ u ∈ Fa, ∀ v, Even ((b₂ u).filter (v ∈ b₁ ·)).card
  degree_le : ∀ e ∈ Ed, (Fa.filter (e ∈ b₂ ·)).card ≤ 2
  joined₀ : ∀ v ∈ V, ∀ w ∈ V,
    ReflTransGen (fun a c ↦ ∃ e ∈ Ed, a ∈ b₁ e ∧ c ∈ b₁ e) v w
  joined₂ : ∀ u ∈ Fa, ∀ w ∈ Fa,
    ReflTransGen (fun a c ↦ ∃ e ∈ Ed, (a ∈ Fa ∧ e ∈ b₂ a) ∧ c ∈ Fa ∧ e ∈ b₂ c) u w

/-- The map which sums a function of the cells over the sides of each cell one dimension up. -/
noncomputable def sumSides (A B : Finset β) (b : β → Finset β) :
    (A → ZMod 2) →ₗ[ZMod 2] (B → ZMod 2) where
  toFun ψ u := ∑ a : A, if (a : β) ∈ b u then ψ a else 0
  map_add' ψ ψ' := by ext u; simp [← sum_add_distrib, ite_add_ite]
  map_smul' c ψ := by ext u; simp [mul_sum]

/-- The sum over the sides, for a function given on everything. -/
theorem sumSides_apply {A B : Finset β} {b : β → Finset β} (Ψ : β → ZMod 2) (u : B)
    (hu : b u ⊆ A) : sumSides A B b (fun a ↦ Ψ a) u = ∑ a ∈ b u, Ψ a := by
  change (∑ a : A, if (a : β) ∈ b u then Ψ a else 0) = _
  rw [sum_coe_sort A (fun a ↦ if a ∈ b u then Ψ a else 0), sum_ite_mem, inter_eq_right.2 hu]

/-- Any function on a finite set is the restriction of one on everything. -/
theorem exists_extend {A : Finset β} (ψ : A → ZMod 2) :
    ∃ Ψ : β → ZMod 2, ψ = fun a : A ↦ Ψ a :=
  ⟨fun a ↦ if h : a ∈ A then ψ ⟨a, h⟩ else 0, funext fun a ↦ by simp [a.2]⟩

namespace IsIncidence

variable {V Ed Fa : Finset β} {b₁ b₂ : β → Finset β} (h : IsIncidence V Ed Fa b₁ b₂)

include h

/-- The sums over the sides square to zero. -/
theorem range_le_ker : LinearMap.range (sumSides V Ed b₁) ≤
    LinearMap.ker (sumSides Ed Fa b₂) := by
  rintro _ ⟨ψ, rfl⟩
  obtain ⟨Ψ, rfl⟩ := exists_extend ψ
  rw [LinearMap.mem_ker]
  ext u
  have e : sumSides V Ed b₁ (fun a ↦ Ψ a) = fun e : Ed ↦ ∑ a ∈ b₁ e, Ψ a :=
    funext fun e ↦ sumSides_apply Ψ e (h.subset₁ e e.2)
  rw [e, sumSides_apply (fun e ↦ ∑ a ∈ b₁ e, Ψ a) u (h.subset₂ u u.2), Pi.zero_apply,
    sum_comm' (t' := (b₂ u).biUnion b₁) (s' := fun v ↦ (b₂ u).filter (v ∈ b₁ ·))
      (by simp; grind)]
  refine sum_eq_zero fun v _ ↦ ?_
  rw [sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff_even).2 (h.even u u.2 v), zero_mul]

/-- A function without change along the one-cells is determined by one value. -/
theorem finrank_ker_le : Module.finrank (ZMod 2) (LinearMap.ker (sumSides V Ed b₁)) ≤ 1 := by
  rcases V.eq_empty_or_nonempty with hV | ⟨v₀, hv₀⟩
  · refine (Submodule.finrank_le _).trans ?_
    simp [hV]
  let at' : LinearMap.ker (sumSides V Ed b₁) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj ⟨v₀, hv₀⟩).comp (Submodule.subtype _)
  refine (LinearMap.finrank_le_finrank_of_injective (f := at') ?_).trans (by simp)
  rw [injective_iff_map_eq_zero]
  rintro ⟨ψ, hψ⟩ h0
  obtain ⟨Ψ, rfl⟩ := exists_extend ψ
  change Ψ v₀ = 0 at h0
  rw [LinearMap.mem_ker] at hψ
  refine Subtype.ext (funext fun v ↦ ?_)
  have key : ∀ w, ReflTransGen (fun a c ↦ ∃ e ∈ Ed, a ∈ b₁ e ∧ c ∈ b₁ e) v₀ w → Ψ w = 0 := by
    intro w hw
    induction hw with
    | refl => exact h0
    | @tail a c _ hac ih =>
      obtain ⟨e, he, ha, hc⟩ := hac
      rcases eq_or_ne a c with rfl | hne
      · exact ih
      have := congrFun hψ ⟨e, he⟩
      rw [sumSides_apply Ψ ⟨e, he⟩ (h.subset₁ e he), Pi.zero_apply,
        ← eq_of_subset_of_card_le (show {a, c} ⊆ b₁ e by simp [insert_subset_iff, ha, hc])
          (by rw [h.card₁ e he, card_pair hne]), sum_pair hne, ih, zero_add] at this
      exact this
  exact key v (h.joined₀ v₀ hv₀ v v.2)

/-- The indicator of a one-cell goes to that of the two-cells around it. -/
theorem sumSides_single {e : β} (u : Fa) :
    sumSides Ed Fa b₂ (fun a ↦ if (a : β) = e then 1 else 0) u =
      if e ∈ b₂ u then 1 else 0 := by
  rw [sumSides_apply (fun a ↦ if a = e then 1 else 0) u (h.subset₂ u u.2), sum_ite_eq']

/-- The images of one-cells fill the functions on two-cells up to one value, and fill them all
when some one-cell lies under a single two-cell. -/
theorem card_le_finrank_range : Fa.card ≤
      Module.finrank (ZMod 2) (LinearMap.range (sumSides Ed Fa b₂)) + 1 ∧
    ((∃ e ∈ Ed, (Fa.filter (e ∈ b₂ ·)).card = 1) →
      Fa.card ≤ Module.finrank (ZMod 2) (LinearMap.range (sumSides Ed Fa b₂))) := by
  classical
  set R := LinearMap.range (sumSides Ed Fa b₂)
  let δ : β → (Fa → ZMod 2) := fun u w ↦ if (w : β) = u then 1 else 0
  -- with one indicator all are present
  have fill : ∀ u₀ ∈ Fa, ∀ M : Submodule (ZMod 2) (Fa → ZMod 2), R ≤ M → δ u₀ ∈ M → M = ⊤ := by
    intro u₀ hu₀ M hRM hM
    have key : ∀ u, ReflTransGen (fun a c ↦ ∃ e ∈ Ed, (a ∈ Fa ∧ e ∈ b₂ a) ∧ c ∈ Fa ∧ e ∈ b₂ c)
        u₀ u → δ u ∈ M := by
      intro u hu
      induction hu with
      | refl => exact hM
      | @tail a c _ hac ih =>
        obtain ⟨e, he, ⟨ha, hea⟩, hc, hec⟩ := hac
        rcases eq_or_ne a c with rfl | hne
        · exact ih
        have hpair : Fa.filter (e ∈ b₂ ·) = {a, c} := (eq_of_subset_of_card_le
          (by simp [insert_subset_iff, ha, hc, hea, hec])
          ((h.degree_le e he).trans (card_pair hne).ge)).symm
        have : sumSides Ed Fa b₂ (fun x ↦ if (x : β) = e then 1 else 0) = δ a + δ c := by
          ext w
          have hw : e ∈ b₂ w.1 ↔ w.1 = a ∨ w.1 = c := by
            have := congrArg (w.1 ∈ ·) hpair
            simpa [w.2] using this
          rw [h.sumSides_single, Pi.add_apply]
          simp only [δ, hw]
          by_cases h1 : w.1 = a
          · simp [h1, hne]
          · simp [h1]
        have hmem := M.sub_mem (hRM ⟨_, this⟩) ih
        rwa [add_sub_cancel_left] at hmem
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) Fa).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    have hδ : (Pi.basisFun (ZMod 2) Fa) w = δ w := by
      ext x
      rw [Pi.basisFun_apply, Pi.single_apply]
      by_cases hx : x = w
      · simp [δ, hx]
      · simp [δ, hx, Subtype.coe_injective.ne hx]
    rw [SetLike.mem_coe, hδ]
    exact key w (h.joined₂ u₀ hu₀ w w.2)
  have hcard : Module.finrank (ZMod 2) (Fa → ZMod 2) = Fa.card := by simp
  refine ⟨?_, fun ⟨e, he, he₁⟩ ↦ ?_⟩
  · obtain ⟨u₀, hu₀⟩ := h.nonempty
    have htop := fill u₀ hu₀ (R ⊔ Submodule.span (ZMod 2) {δ u₀}) le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hle := Submodule.finrank_add_le_finrank_add_finrank R
      (Submodule.span (ZMod 2) {δ u₀})
    rw [htop, finrank_top, hcard] at hle
    have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {δ u₀}) ≤ 1 :=
      (finrank_span_le_card _).trans (by simp)
    omega
  · obtain ⟨u₀, hu₀⟩ := card_eq_one.1 he₁
    have hmem : ∀ w, w ∈ Fa ∧ e ∈ b₂ w ↔ w = u₀ := fun w ↦ by
      have := congrArg (w ∈ ·) hu₀
      simpa using this
    have htop := fill u₀ ((hmem u₀).2 rfl).1 R le_rfl ⟨fun x ↦ if (x : β) = e then 1 else 0, by
      ext w
      have := hmem w.1
      simp only [w.2, true_and] at this
      rw [h.sumSides_single]
      simp [δ, this]⟩
    rw [htop, finrank_top, hcard]

/-- **The Euler count of a connected incidence system is at most two**, and at most one when some
one-cell lies under a single two-cell. -/
theorem euler_le : V.card + Fa.card ≤ Ed.card + 2 ∧
    ((∃ e ∈ Ed, (Fa.filter (e ∈ b₂ ·)).card = 1) → V.card + Fa.card ≤ Ed.card + 1) := by
  have h0 := (sumSides V Ed b₁).finrank_range_add_finrank_ker
  have h1 := (sumSides Ed Fa b₂).finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_mono h.range_le_ker
  have h3 := h.finrank_ker_le
  rw [Module.finrank_pi, Fintype.card_coe] at h0 h1
  refine ⟨?_, fun he ↦ ?_⟩
  · have := h.card_le_finrank_range.1
    omega
  · have := h.card_le_finrank_range.2 he
    omega

/-- **The Euler count of a closed incidence system without cohomology is at least two.** -/
theorem euler_ge (hV : V.Nonempty) (hclosed : ∀ e ∈ Ed, (Fa.filter (e ∈ b₂ ·)).card = 2)
    (hco : ∀ φ : β → ZMod 2, (∀ u ∈ Fa, ∑ e ∈ b₂ u, φ e = 0) →
      ∃ f : β → ZMod 2, ∀ e ∈ Ed, φ e = ∑ v ∈ b₁ e, f v) :
    Ed.card + 2 ≤ V.card + Fa.card := by
  classical
  have h0 := (sumSides V Ed b₁).finrank_range_add_finrank_ker
  have h1 := (sumSides Ed Fa b₂).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_coe] at h0 h1
  have hker : LinearMap.ker (sumSides Ed Fa b₂) ≤ LinearMap.range (sumSides V Ed b₁) := by
    intro x hx
    obtain ⟨φ, rfl⟩ := exists_extend x
    obtain ⟨f, hf⟩ := hco φ fun u hu ↦ by
      have := congrFun (LinearMap.mem_ker.1 hx) ⟨u, hu⟩
      rwa [sumSides_apply φ ⟨u, hu⟩ (h.subset₂ u hu)] at this
    exact ⟨fun v ↦ f v, funext fun e ↦
      (sumSides_apply f e (h.subset₁ e e.2)).trans (hf e e.2).symm⟩
  have hconst : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (sumSides V Ed b₁)) := by
    have hmem : (fun _ ↦ 1 : V → ZMod 2) ∈ LinearMap.ker (sumSides V Ed b₁) := by
      rw [LinearMap.mem_ker]
      ext e
      rw [sumSides_apply (fun _ ↦ 1) e (h.subset₁ e e.2)]
      simp [h.card₁ e e.2, CharTwo.two_eq_zero]
    refine Nat.one_le_iff_ne_zero.2 fun h0' ↦ ?_
    obtain ⟨v, hv⟩ := hV
    rw [Submodule.finrank_eq_zero.1 h0', Submodule.mem_bot] at hmem
    exact one_ne_zero (α := ZMod 2) (congrFun hmem ⟨v, hv⟩)
  let S : (Fa → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ u : Fa, LinearMap.proj u
  have hS : LinearMap.range (sumSides Ed Fa b₂) ≤ LinearMap.ker S := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨φ, rfl⟩ := exists_extend x
    rw [LinearMap.mem_ker]
    simp only [S, LinearMap.sum_apply, LinearMap.proj_apply]
    rw [sum_congr rfl fun u _ ↦ sumSides_apply φ u (h.subset₂ u u.2),
      sum_coe_sort Fa (fun u ↦ ∑ e ∈ b₂ u, φ e),
      sum_comm' (t' := Ed) (s' := fun e ↦ Fa.filter (e ∈ b₂ ·))
        (fun u e ↦ ⟨fun hue ↦ ⟨mem_filter.2 hue, h.subset₂ u hue.1 hue.2⟩,
          fun hue ↦ mem_filter.1 hue.1⟩)]
    refine sum_eq_zero fun e he ↦ ?_
    rw [sum_const, hclosed e he, two_nsmul, CharTwo.add_self_eq_zero]
  have hrank : Module.finrank (ZMod 2) (LinearMap.ker S) < Fa.card := by
    obtain ⟨u₀, hu₀⟩ := h.nonempty
    have hne : LinearMap.ker S ≠ ⊤ := fun htop ↦ by
      have hmem : Pi.single (⟨u₀, hu₀⟩ : Fa) (1 : ZMod 2) ∈ LinearMap.ker S :=
        htop ▸ Submodule.mem_top
      simp [S, LinearMap.sum_apply] at hmem
    simpa using Submodule.finrank_lt hne
  have := Submodule.finrank_mono hS
  have := Submodule.finrank_mono hker
  omega

end IsIncidence

/-- The orbit of a point under a map of period `p`. -/
def orbit (f : β → β) (p : ℕ) (x : β) : Finset β :=
  (range p).image (f^[·] x)

/-- A point of an orbit has the same orbit. -/
theorem orbit_eq_of_mem {f : β → β} {p : ℕ} (hp : 0 < p) {x y : β} (hx : f^[p] x = x)
    (hy : y ∈ orbit f p x) : orbit f p y = orbit f p x := by
  have hper : IsPeriodicPt f p x := hx
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
  rw [mem_range] at hi
  have hshift : ∀ j, f^[j] x ∈ orbit f p x := fun j ↦
    mem_image.2 ⟨j % p, mem_range.2 (Nat.mod_lt _ hp), hper.iterate_mod_apply j⟩
  refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    rw [← iterate_add_apply]
    exact hshift _
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hz
    refine mem_image.2 ⟨(j + (p - i)) % p, mem_range.2 (Nat.mod_lt _ hp), ?_⟩
    rw [← iterate_add_apply, ← hper.iterate_mod_apply, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j + (p - i) + i = j + p by omega, Nat.add_mod_right, hper.iterate_mod_apply]

/-- A set stable under a map of prime order: its size and the number of fixed points give the
number of orbits. -/
theorem card_add_mul_fixed {f : β → β} {p : ℕ} (hp : p.Prime) {A : Finset β}
    (hA : ∀ x ∈ A, f x ∈ A) (hper : ∀ x ∈ A, f^[p] x = x) :
    A.card + (p - 1) * (A.filter (fun x ↦ f x = x)).card =
      p * (A.image (orbit f p)).card := by
  classical
  have hiter : ∀ i, ∀ x ∈ A, f^[i] x ∈ A := by
    intro i
    induction i with
    | zero => exact fun x hx ↦ hx
    | succ i ih => exact fun x hx ↦ by rw [iterate_succ_apply']; exact hA _ (ih x hx)
  have hfib : ∀ x ∈ A, A.filter (orbit f p · = orbit f p x) = orbit f p x := by
    intro x hx
    ext y
    rw [mem_filter]
    refine ⟨fun hy ↦ hy.2 ▸ mem_image.2 ⟨0, mem_range.2 hp.pos, rfl⟩, fun hy ↦ ?_⟩
    refine ⟨?_, orbit_eq_of_mem hp.pos (hper x hx) hy⟩
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    exact hiter i x hx
  have key : ∀ x ∈ A, (A.filter (orbit f p · = orbit f p x)).card +
      (p - 1) * ((A.filter (fun y ↦ f y = y)).filter (orbit f p · = orbit f p x)).card = p := by
    intro x hx
    rw [filter_comm, hfib x hx]
    by_cases hfx : f x = x
    · have h1 : orbit f p x = {x} := by
        ext y
        simp only [orbit, mem_image, mem_range, mem_singleton]
        exact ⟨fun ⟨i, _, hi⟩ ↦ hi ▸ iterate_fixed hfx i, fun h ↦ ⟨0, hp.pos, h.symm⟩⟩
      rw [h1, card_singleton, filter_true_of_mem (by simp [hfx]), card_singleton]
      have := hp.pos
      omega
    · have hmin : minimalPeriod f x = p :=
        ((Nat.dvd_prime hp).1 (IsPeriodicPt.minimalPeriod_dvd (hper x hx))).resolve_left
          fun h1 ↦ hfx (minimalPeriod_eq_one_iff_isFixedPt.1 h1)
      have hinj : Set.InjOn (f^[·] x) (range p : Set ℕ) := fun a ha b hb hab ↦
        iterate_injOn_Iio_minimalPeriod
          (Set.mem_Iio.2 (hmin ▸ mem_range.1 ha)) (Set.mem_Iio.2 (hmin ▸ mem_range.1 hb)) hab
      have hnone : (orbit f p x).filter (fun y ↦ f y = y) = ∅ := by
        refine filter_eq_empty_iff.2 fun y hy hfy ↦ hfx ?_
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
        have hxy : x = f^[i] x := by
          conv_lhs => rw [← hper x hx, show p = (p - i) + i by have := mem_range.1 hi; omega,
            iterate_add_apply, iterate_fixed hfy]
        rwa [← hxy] at hfy
      rw [hnone, orbit, card_image_of_injOn hinj, card_range, card_empty, mul_zero, add_zero]
  rw [card_eq_sum_card_image (orbit f p) A,
    card_eq_sum_card_fiberwise (s := A.filter (fun x ↦ f x = x)) (t := A.image (orbit f p))
      (f := orbit f p) (fun x hx ↦ mem_image_of_mem _ (mem_filter.1 hx).1),
    mul_sum, ← sum_add_distrib]
  refine (sum_congr rfl fun O hO ↦ (show _ = p from ?_)).trans
    (by rw [sum_const, smul_eq_mul, mul_comm])
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hO
  exact key x hx

variable {α : Type*} [DecidableEq α]

/-- The members of `F` with `n` vertices. -/
def cells (F : Finset (Finset α)) (n : ℕ) : Finset (Finset α) :=
  F.filter (fun s ↦ s.card = n)

/-- The members of `F` with `n` vertices inside a given set. -/
def sides (F : Finset (Finset α)) (n : ℕ) (u : Finset α) : Finset (Finset α) :=
  (cells F n).filter (· ⊆ u)

/-- The alternating count of the cells of a surface with `m` vertices in a zero-cell. -/
def euler (F : Finset (Finset α)) (m : ℕ) : ℤ :=
  (cells F m).card - (cells F (m + 1)).card + (cells F (m + 2)).card

omit [DecidableEq α] in
/-- The members of `cells F n`. -/
theorem mem_cells {F : Finset (Finset α)} {n : ℕ} {s : Finset α} :
    s ∈ cells F n ↔ s ∈ F ∧ s.card = n := mem_filter

/-- The members of `sides F n u`. -/
theorem mem_sides {F : Finset (Finset α)} {n : ℕ} {s u : Finset α} :
    s ∈ sides F n u ↔ (s ∈ F ∧ s.card = n) ∧ s ⊆ u := by
  rw [sides, mem_filter, mem_cells]

/-- Sets of `m`, `m + 1` and `m + 2` points forming the cells of a connected surface. -/
structure IsCellSurface (F : Finset (Finset α)) (m : ℕ) : Prop where
  nonempty : (cells F (m + 2)).Nonempty
  mem_between : ∀ v ∈ cells F m, ∀ u ∈ cells F (m + 2), ∀ e, v ⊆ e → e ⊆ u →
    e.card = m + 1 → e ∈ F
  exists_side : ∀ u ∈ cells F (m + 2), ∃ e ∈ cells F (m + 1), e ⊆ u
  card_ends : ∀ e ∈ cells F (m + 1), (sides F m e).card = 2
  degree_le : ∀ e ∈ cells F (m + 1), ((cells F (m + 2)).filter (e ⊆ ·)).card ≤ 2
  joined₀ : ∀ v ∈ cells F m, ∀ w ∈ cells F m,
    ReflTransGen (fun a c ↦ ∃ e ∈ cells F (m + 1), a ∈ sides F m e ∧ c ∈ sides F m e) v w
  joined₂ : ∀ u ∈ cells F (m + 2), ∀ w ∈ cells F (m + 2),
    ReflTransGen (fun a c ↦ ∃ e ∈ cells F (m + 1),
      (a ∈ cells F (m + 2) ∧ e ⊆ a) ∧ c ∈ cells F (m + 2) ∧ e ⊆ c) u w

/-- A map of prime order on the vertices of the cells: it keeps the cells, two vertices of one
cell are never in one orbit and no one-cell is fixed. -/
structure IsSymmetry (σ : α → α) (p : ℕ) (F : Finset (Finset α)) (m : ℕ) : Prop where
  prime : p.Prime
  image_mem : ∀ s ∈ F, s.image σ ∈ F
  periodic : ∀ s ∈ F, ∀ x ∈ s, σ^[p] x = x
  free : ∀ s ∈ F, ∀ x ∈ s, ∀ i, σ^[i] x ∈ s → σ^[i] x = x
  not_fixed : ∀ s ∈ cells F (m + 1), ∃ x ∈ s, σ x ≠ x

namespace IsCellSurface

variable {F : Finset (Finset α)} {m : ℕ} (h : IsCellSurface F m)

include h

/-- Between a zero-cell and a two-cell around it lie two one-cells. -/
theorem card_between {v u : Finset α} (hv : v ∈ cells F m) (hu : u ∈ cells F (m + 2))
    (hvu : v ⊆ u) : ((sides F (m + 1) u).filter (v ⊆ ·)).card = 2 := by
  have himg : (sides F (m + 1) u).filter (v ⊆ ·) = (u \ v).image (insert · v) := by
    ext e
    simp only [mem_filter, mem_sides, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨-, hec⟩, heu⟩, hve⟩
      obtain ⟨x, hx⟩ := card_eq_one.1 (show (e \ v).card = 1 by
        rw [card_sdiff_of_subset hve, hec, (mem_cells.1 hv).2]; omega)
      have hxe := mem_sdiff.1 (hx.symm.subset (mem_singleton_self x))
      exact ⟨x, ⟨heu hxe.1, hxe.2⟩, by
        rw [← union_sdiff_of_subset hve, hx, union_comm, insert_eq]⟩
    · rintro ⟨x, ⟨hxu, hxv⟩, rfl⟩
      have hc : (insert x v).card = m + 1 := by
        rw [card_insert_of_notMem hxv, (mem_cells.1 hv).2]
      exact ⟨⟨⟨h.mem_between v hv u hu _ (subset_insert x v) (insert_subset hxu hvu) hc, hc⟩,
        insert_subset hxu hvu⟩, subset_insert x v⟩
  rw [himg, card_image_of_injOn, card_sdiff_of_subset hvu, (mem_cells.1 hu).2,
    (mem_cells.1 hv).2]
  · omega
  · intro x hx y hy hxy
    simp only [coe_sdiff, Set.mem_sdiff, mem_coe] at hx hy
    have : x ∈ insert y v := (show insert x v = insert y v from hxy) ▸ mem_insert_self x v
    exact (mem_insert.1 this).resolve_right hx.2

/-- The cells form an incidence system. -/
theorem isIncidence : IsIncidence (cells F m) (cells F (m + 1)) (cells F (m + 2)) (sides F m)
    (sides F (m + 1)) where
  nonempty := h.nonempty
  subset₁ _ _ := filter_subset _ _
  card₁ := h.card_ends
  subset₂ _ _ := filter_subset _ _
  degree_le e he := le_trans
    (card_le_card fun u hu ↦ mem_filter.2 ⟨(mem_filter.1 hu).1,
      (mem_sides.1 (mem_filter.1 hu).2).2⟩) (h.degree_le e he)
  joined₀ := h.joined₀
  joined₂ u hu w hw := (h.joined₂ u hu w hw).lift id fun a c ⟨e, he, ⟨ha, hea⟩, hc, hec⟩ ↦
    ⟨e, he, ⟨ha, mem_filter.2 ⟨he, hea⟩⟩, hc, mem_filter.2 ⟨he, hec⟩⟩
  even u hu v := by
    by_cases hv : v ∈ cells F m ∧ v ⊆ u
    · have heq : (sides F (m + 1) u).filter (v ∈ sides F m ·) =
          (sides F (m + 1) u).filter (v ⊆ ·) :=
        filter_congr fun e _ ↦ ⟨fun he ↦ (mem_sides.1 he).2, fun he ↦ mem_filter.2 ⟨hv.1, he⟩⟩
      rw [heq, h.card_between hv.1 hu hv.2]
      exact even_two
    · rw [filter_eq_empty_iff.2 fun e (he : e ∈ sides F (m + 1) u) (hve : v ∈ sides F m e) ↦
        hv ⟨(mem_filter.1 hve).1, (mem_sides.1 hve).2.trans (mem_sides.1 he).2⟩]
      simp

/-- **A connected surface has Euler count at most two.** -/
theorem euler_le : euler F m ≤ 2 := by
  have := h.isIncidence.euler_le.1
  rw [euler]
  omega

/-- **A closed surface without cohomology has Euler count at least two.** -/
theorem euler_ge (hne : (cells F m).Nonempty)
    (hclosed : ∀ e ∈ cells F (m + 1), ((cells F (m + 2)).filter (e ⊆ ·)).card = 2)
    (hco : ∀ φ : Finset α → ZMod 2, (∀ u ∈ cells F (m + 2), ∑ e ∈ sides F (m + 1) u, φ e = 0) →
      ∃ f : Finset α → ZMod 2, ∀ e ∈ cells F (m + 1), φ e = ∑ v ∈ sides F m e, f v) :
    2 ≤ euler F m := by
  have := h.isIncidence.euler_ge hne (fun e he ↦ (congrArg card (filter_congr fun u _ ↦
      ⟨fun hu ↦ (mem_sides.1 hu).2, fun hu ↦ mem_filter.2 ⟨he, hu⟩⟩)).trans (hclosed e he)) hco
  rw [euler]
  omega

end IsCellSurface

/-- The iterates of the image map. -/
theorem iterate_image (σ : α → α) (i : ℕ) (s : Finset α) :
    (Finset.image σ)^[i] s = s.image σ^[i] := by
  induction i with
  | zero => simp
  | succ i ih => rw [iterate_succ_apply', ih, image_image, ← iterate_succ']

namespace IsSymmetry

variable {σ : α → α} {p : ℕ} {F : Finset (Finset α)} {m : ℕ} (hσ : IsSymmetry σ p F m)

include hσ

/-- The images of a member are members of the same size. -/
theorem iterate_mem_cells {n : ℕ} {s : Finset α} (hs : s ∈ cells F n) (i : ℕ) :
    s.image σ^[i] ∈ cells F n := by
  induction i with
  | zero => simpa using hs
  | succ i ih =>
    rw [iterate_succ', ← image_image]
    refine mem_cells.2 ⟨hσ.image_mem _ (mem_cells.1 ih).1, ?_⟩
    rw [card_image_of_injOn, (mem_cells.1 ih).2]
    intro a ha b hb hab
    have hp1 : p = (p - 1) + 1 := by have := hσ.prime.pos; omega
    rw [← hσ.periodic _ (mem_cells.1 ih).1 a ha, ← hσ.periodic _ (mem_cells.1 ih).1 b hb, hp1,
      iterate_add_apply, iterate_add_apply, iterate_one, hab]

/-- The image map has period `p` on members. -/
theorem iterate_image_eq {s : Finset α} (hs : s ∈ F) : (Finset.image σ)^[p] s = s := by
  rw [iterate_image, image_congr fun x hx ↦ hσ.periodic s hs x hx, image_id']

/-- Two images inside one member are equal. -/
theorem eq_of_subset {s u : Finset α} (hu : u ∈ F) (hsu : s ⊆ u) {i : ℕ}
    (hiu : s.image σ^[i] ⊆ u) : s.image σ^[i] = s := by
  rw [image_congr fun x hx ↦ hσ.free u hu x (hsu hx) i (hiu (mem_image_of_mem _ hx)), image_id']

/-- A member carried to itself is fixed pointwise. -/
theorem fixed_of_image_eq {s : Finset α} (hs : s ∈ F) (hfix : s.image σ = s) {x : α}
    (hx : x ∈ s) : σ x = x :=
  hσ.free s hs x hx 1 (by rw [iterate_one, ← hfix]; exact mem_image_of_mem σ hx)

/-- The image of sides of a member are the sides of its image. -/
theorem image_sides {n : ℕ} {u : Finset α} (hu : u ∈ F) (i : ℕ) :
    (sides F n u).image (orbit (Finset.image σ) p) =
      (sides F n (u.image σ^[i])).image (orbit (Finset.image σ) p) := by
  have horb : ∀ {s : Finset α} (j : ℕ), s ∈ F →
      orbit (Finset.image σ) p (s.image σ^[j]) = orbit (Finset.image σ) p s := fun {s} j hs ↦ by
    refine orbit_eq_of_mem hσ.prime.pos (hσ.iterate_image_eq hs) (mem_image.2 ⟨j % p, mem_range.2
      (Nat.mod_lt _ hσ.prime.pos), ?_⟩)
    rw [← iterate_image, (show IsPeriodicPt (Finset.image σ) p s from
      hσ.iterate_image_eq hs).iterate_mod_apply]
  have step : ∀ (v : Finset α), v ∈ F → ∀ j, (sides F n v).image (orbit (Finset.image σ) p) ⊆
      (sides F n (v.image σ^[j])).image (orbit (Finset.image σ) p) := by
    intro v hv j O hO
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hO
    obtain ⟨hs', hsv⟩ := mem_sides.1 hs
    exact mem_image.2 ⟨s.image σ^[j], mem_sides.2
      ⟨mem_cells.1 (hσ.iterate_mem_cells (mem_cells.2 hs') j), image_subset_image hsv⟩,
      horb j hs'.1⟩
  refine Subset.antisymm (step u hu i) ?_
  obtain ⟨j, hj⟩ : ∃ j, ∀ x ∈ u, σ^[j] (σ^[i] x) = x := by
    refine ⟨p * i - i, fun x hx ↦ ?_⟩
    have hle : i ≤ p * i := Nat.le_mul_of_pos_left i hσ.prime.pos
    rw [← iterate_add_apply, Nat.sub_add_cancel hle]
    exact (show IsPeriodicPt σ p x from hσ.periodic u hu x hx).mul_const i
  have hui : u.image σ^[i] ∈ F :=
    (mem_cells.1 (hσ.iterate_mem_cells (mem_cells.2 ⟨hu, rfl⟩) i)).1
  have := step (u.image σ^[i]) hui j
  have hback : (u.image σ^[i]).image σ^[j] = u := by
    rw [image_image]
    exact (image_congr (g := id) fun x hx ↦ hj x hx).trans image_id
  rwa [hback] at this

open Classical in
/-- **Euler counts of a surface with a symmetry of prime order.** With `k` fixed zero-cells the
count `χ` satisfies `χ + (p - 1) k ≤ 2 p`, with `p` in place of `2 p` when some one-cell lies
under a single two-cell, and `p` divides `χ - k`. -/
theorem euler_bound (h : IsCellSurface F m) :
    euler F m + (p - 1 : ℤ) * ((cells F m).filter (fun v ↦ v.image σ = v)).card ≤ 2 * p ∧
    ((∃ e ∈ cells F (m + 1), ((cells F (m + 2)).filter (e ⊆ ·)).card = 1) →
      euler F m + (p - 1 : ℤ) * ((cells F m).filter (fun v ↦ v.image σ = v)).card ≤ p) ∧
    (p : ℤ) ∣ euler F m - ((cells F m).filter (fun v ↦ v.image σ = v)).card := by
  set f := Finset.image σ (β := α)
  set orb := orbit f p
  have hp := hσ.prime.pos
  have hper : ∀ {n}, ∀ s ∈ cells F n, f^[p] s = s := fun s hs ↦
    hσ.iterate_image_eq (mem_cells.1 hs).1
  have hst : ∀ {n}, ∀ s ∈ cells F n, f s ∈ cells F n := fun s hs ↦ by
    simpa using hσ.iterate_mem_cells hs 1
  have hnof : ∀ {n}, m < n → n ≤ m + 2 → ∀ s ∈ cells F n, (∃ v ∈ cells F m, v ⊆ s) →
      f s ≠ s := by
    intro n hmn hn s hs ⟨v, hv, hvs⟩ hfix
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ s, σ x ≠ x := by
      rcases (show n = m + 1 ∨ n = m + 2 by omega) with rfl | rfl
      · exact hσ.not_fixed s hs
      · obtain ⟨e, he⟩ := card_pos.1 (h.card_between hv hs hvs ▸ Nat.zero_lt_two)
        obtain ⟨he₁, hes⟩ := mem_sides.1 (mem_filter.1 he).1
        exact (hσ.not_fixed e (mem_cells.2 he₁)).imp fun x hx ↦ ⟨hes hx.1, hx.2⟩
    exact hne (hσ.fixed_of_image_eq (mem_cells.1 hs).1 hfix hx)
  -- one-cells and two-cells have zero-cells in them
  have hends : ∀ e ∈ cells F (m + 1), ∃ v ∈ cells F m, v ⊆ e := fun e he ↦ by
    obtain ⟨v, hv⟩ := card_pos.1 (h.card_ends e he ▸ Nat.zero_lt_two)
    exact ⟨v, (mem_filter.1 hv)⟩
  let rep : Finset (Finset α) → Finset α := fun O ↦
    if hO : ∃ s ∈ F, orb s = O then hO.choose else ∅
  have hrep : ∀ s ∈ F, rep (orb s) ∈ F ∧ ∃ i, rep (orb s) = s.image σ^[i] := by
    intro s hs
    have hex : ∃ t ∈ F, orb t = orb s := ⟨s, hs, rfl⟩
    have hr : rep (orb s) = hex.choose := dif_pos hex
    obtain ⟨h1, h2⟩ := hex.choose_spec
    rw [hr]
    refine ⟨h1, ?_⟩
    have hself : hex.choose ∈ orb hex.choose := mem_image.2 ⟨0, mem_range.2 hp, rfl⟩
    have : hex.choose ∈ orb s := Finset.ext_iff.1 h2 _ |>.1 hself
    obtain ⟨i, -, hi⟩ := mem_image.1 this
    exact ⟨i, by rw [← hi, iterate_image]⟩
  let Q : ℕ → Finset (Finset (Finset α)) := fun n ↦ (cells F n).image orb
  let b : ℕ → Finset (Finset α) → Finset (Finset (Finset α)) := fun n O ↦
    (sides F n (rep O)).image orb
  have hb : ∀ n s, s ∈ F → b n (orb s) = (sides F n s).image orb := by
    intro n s hs
    obtain ⟨-, i, hi⟩ := hrep s hs
    simp only [b, hi]
    exact (hσ.image_sides hs i).symm
  -- the orbits of the parts of a member are distinct
  have hinj : ∀ n u, u ∈ F → Set.InjOn orb (sides F n u : Set (Finset α)) := by
    intro n u hu s hs t ht hst'
    have htt : t ∈ orb t := mem_image.2 ⟨0, mem_range.2 hp, rfl⟩
    have htm : t ∈ orb s := hst' ▸ htt
    obtain ⟨i, -, hi⟩ := mem_image.1 htm
    replace hi : s.image σ^[i] = t := (iterate_image σ i s).symm.trans hi
    rw [← hi]
    exact (hσ.eq_of_subset hu (mem_sides.1 hs).2 (hi ▸ (mem_sides.1 ht).2)).symm
  have horb : ∀ {n} {s : Finset α}, s ∈ cells F n → orb s ∈ Q n := fun hs ↦
    mem_image_of_mem _ hs
  have hcover : ∀ e ∈ cells F (m + 1), ((Q (m + 2)).filter (orb e ∈ b (m + 1) ·)).card ≤
      ((cells F (m + 2)).filter (e ⊆ ·)).card := fun e he ↦ by
    refine le_trans (card_le_card (t := ((cells F (m + 2)).filter (e ⊆ ·)).image orb) ?_)
      card_image_le
    intro O' hO'
    obtain ⟨hO', heO⟩ := mem_filter.1 hO'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hO'
    rw [hb _ u (mem_cells.1 hu).1] at heO
    obtain ⟨e', he', hee⟩ := mem_image.1 heO
    have hself : e ∈ orb e := mem_image.2 ⟨0, mem_range.2 hp, rfl⟩
    have hem : e ∈ orb e' := hee ▸ hself
    obtain ⟨i, -, hi⟩ := mem_image.1 hem
    replace hi : e'.image σ^[i] = e := (iterate_image σ i e').symm.trans hi
    refine mem_image.2 ⟨u.image σ^[i], mem_filter.2
      ⟨hσ.iterate_mem_cells hu i, hi ▸ image_subset_image (mem_sides.1 he').2⟩, ?_⟩
    refine orbit_eq_of_mem hp (hper u hu) (mem_image.2 ⟨i % p, mem_range.2 (Nat.mod_lt _ hp), ?_⟩)
    rw [← iterate_image, (show IsPeriodicPt f p u from hper u hu).iterate_mod_apply]
  have hinc : IsIncidence (Q m) (Q (m + 1)) (Q (m + 2)) (b m) (b (m + 1)) := by
    refine ⟨h.nonempty.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro O hO
      obtain ⟨e, he, rfl⟩ := mem_image.1 hO
      rw [hb m e (mem_cells.1 he).1]
      exact image_subset_image (filter_subset _ _)
    · intro O hO
      obtain ⟨e, he, rfl⟩ := mem_image.1 hO
      rw [hb m e (mem_cells.1 he).1, card_image_of_injOn (hinj _ _ (mem_cells.1 he).1),
        h.card_ends e he]
    · intro O hO
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hO
      rw [hb _ u (mem_cells.1 hu).1]
      exact image_subset_image (filter_subset _ _)
    · intro O hO X
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hO
      have huF := (mem_cells.1 hu).1
      rw [hb _ u huF, filter_image, card_image_of_injOn
        ((hinj _ _ huF).mono (coe_subset.2 (filter_subset _ _)))]
      have hXiff : ∀ e ∈ sides F (m + 1) u,
          X ∈ b m (orb e) ↔ ∃ v ∈ sides F m e, orb v = X := fun e he ↦ by
        rw [hb m e (mem_sides.1 he).1.1, mem_image]
      by_cases hX : ∃ v ∈ sides F m u, orb v = X
      · obtain ⟨v, hv, rfl⟩ := hX
        have : (sides F (m + 1) u).filter (fun e ↦ orb v ∈ b m (orb e)) =
            (sides F (m + 1) u).filter (v ⊆ ·) := filter_congr fun e he ↦ by
          rw [hXiff e he]
          refine ⟨fun ⟨w, hw, hwv⟩ ↦ ?_, fun hve ↦
            ⟨v, mem_sides.2 ⟨(mem_sides.1 hv).1, hve⟩, rfl⟩⟩
          rw [← hinj m u huF (mem_sides.2 ⟨(mem_sides.1 hw).1,
            (mem_sides.1 hw).2.trans (mem_sides.1 he).2⟩) hv hwv]
          exact (mem_sides.1 hw).2
        rw [this, h.card_between (mem_cells.2 (mem_sides.1 hv).1) hu (mem_sides.1 hv).2]
        exact even_two
      · rw [filter_eq_empty_iff.2 fun e he hXe ↦ hX ?_]
        · simp
        obtain ⟨w, hw, hwX⟩ := (hXiff e he).1 hXe
        exact ⟨w, mem_sides.2 ⟨(mem_sides.1 hw).1,
          (mem_sides.1 hw).2.trans (mem_sides.1 he).2⟩, hwX⟩
    · intro O hO
      obtain ⟨e, he, rfl⟩ := mem_image.1 hO
      exact (hcover e he).trans (h.degree_le e he)
    · intro O hO O' hO'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hO
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hO'
      refine (h.joined₀ v hv w hw).lift orb ?_
      rintro a c ⟨e, he, ha, hc⟩
      refine ⟨orb e, horb he, ?_⟩
      rw [hb m e (mem_cells.1 he).1]
      exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hc⟩
    · intro O hO O' hO'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hO
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hO'
      refine (h.joined₂ v hv w hw).lift orb ?_
      rintro a c ⟨e, he, ⟨ha, hea⟩, hc, hec⟩
      refine ⟨orb e, horb he, ⟨horb ha, ?_⟩, horb hc, ?_⟩
      · rw [hb _ a (mem_cells.1 ha).1]
        exact mem_image_of_mem _ (mem_filter.2 ⟨he, hea⟩)
      · rw [hb _ c (mem_cells.1 hc).1]
        exact mem_image_of_mem _ (mem_filter.2 ⟨he, hec⟩)
  have htop : ∀ u ∈ cells F (m + 2), (∃ v ∈ cells F m, v ⊆ u) := fun u hu ↦ by
    obtain ⟨e, he, heu⟩ := h.exists_side u hu
    exact (hends e he).imp fun v hv ↦ ⟨hv.1, hv.2.trans heu⟩
  have hV := card_add_mul_fixed (f := f) hσ.prime (A := cells F m) hst hper
  have hE := card_add_mul_fixed (f := f) hσ.prime (A := cells F (m + 1)) hst hper
  have hF := card_add_mul_fixed (f := f) hσ.prime (A := cells F (m + 2)) hst hper
  rw [filter_eq_empty_iff.2 fun e he ↦ hnof (by omega) (by omega) e he (hends e he),
    card_empty, mul_zero, add_zero] at hE
  rw [filter_eq_empty_iff.2 fun u hu ↦ hnof (by omega) le_rfl u hu (htop u hu),
    card_empty, mul_zero, add_zero] at hF
  set k := ((cells F m).filter (fun v ↦ f v = v)).card
  have hχ : euler F m + (p - 1 : ℤ) * k = p * ((Q m).card - (Q (m + 1)).card + (Q (m + 2)).card) := by
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
    have hV' := congrArg (Nat.cast (R := ℤ)) hV
    push_cast [e1] at hV'
    rw [euler, hE, hF]
    simp only [Q, orb]
    push_cast
    linear_combination hV'
  have hle := hinc.euler_le
  refine ⟨?_, fun ⟨e, he, he₁⟩ ↦ ?_, ?_⟩
  · rw [hχ]
    nlinarith [hle.1]
  · have hone : ((Q (m + 2)).filter (orb e ∈ b (m + 1) ·)).card = 1 := by
      refine le_antisymm ((hcover e he).trans he₁.le) (card_pos.2 ?_)
      obtain ⟨u, hu⟩ := card_pos.1 (he₁ ▸ Nat.one_pos)
      obtain ⟨hu, heu⟩ := mem_filter.1 hu
      refine ⟨orb u, mem_filter.2 ⟨horb hu, ?_⟩⟩
      rw [hb _ u (mem_cells.1 hu).1]
      exact mem_image_of_mem _ (mem_filter.2 ⟨he, heu⟩)
    have := hle.2 ⟨orb e, horb he, hone⟩
    rw [hχ]
    nlinarith
  · exact ⟨((Q m).card - (Q (m + 1)).card + (Q (m + 2)).card : ℤ) - k, by linear_combination hχ⟩

end IsSymmetry

end SmithConjecture.CellCount
