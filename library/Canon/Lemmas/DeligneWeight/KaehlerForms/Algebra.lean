/-
Strictness of the Hodge filtration from the lemma of d and ∂.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Algebra.Ddc
import Mathlib.Tactic.Abel

/-!
# The Hodge filtration of a complex with the lemma of `d` and `∂`

Let a complex with the differential `d` have a second differential `∂` that satisfies the lemma of
`d` and `∂`, and projections `T a` to the sums of the forms of types `(b, c)` with `b ≥ a`.  Then
`d` is strict for the filtration by the images of the `T a`, and on the cohomology these images and
the kernels of the `T a` are complements of each other.

## Main definitions

* `FurtherNotions.DeligneWeight.IsHodgeProjection d c T`: the projections `T a`.

## Main results

* `FurtherNotions.DeligneWeight.IsHodgeProjection.exists_d_eq`: the differential is strict.
* `FurtherNotions.DeligneWeight.IsHodgeProjection.exists_sub_mem`: each class is the sum of one in the
  image of `T a` and of one in its kernel.
* `FurtherNotions.DeligneWeight.IsHodgeProjection.mem_coboundaries`: only zero is in both.
-/

open FurtherNotions.WeightFiltration
open FilteredCohomology (coboundaries)

namespace FurtherNotions.DeligneWeight

universe u v

variable {k : Type u} [CommRing k] {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]
  {d c : ∀ q, X q →ₗ[k] X (q + 1)}

/-- The lemma of `d` and `∂` for isomorphic complexes. -/
theorem isDdc_of_equiv {Y : ℕ → Type v} [∀ q, AddCommGroup (Y q)] [∀ q, Module k (Y q)]
    {d' c' : ∀ q, Y q →ₗ[k] Y (q + 1)} (e : ∀ q, X q ≃ₗ[k] Y q)
    (hd : ∀ q x, e (q + 1) (d q x) = d' q (e q x)) (hc : ∀ q x, e (q + 1) (c q x) = c' q (e q x))
    (h : IsDdc d' c') : IsDdc d c := by
  have hd' q y : (e (q + 1)).symm (d' q y) = d q ((e q).symm y) := by
    rw [LinearEquiv.symm_apply_eq, hd, LinearEquiv.apply_symm_apply]
  have hc' q y : (e (q + 1)).symm (c' q y) = c q ((e q).symm y) := by
    rw [LinearEquiv.symm_apply_eq, hc, LinearEquiv.apply_symm_apply]
  have key {q x y} (hy : d' (q + 1) (c' q (e q y)) = 0 →
      ∃ w ∈ coboundaries c' q, d' q w = e (q + 1) x) (h0 : d (q + 1) (c q y) = 0) :
      ∃ w ∈ coboundaries c q, d q w = x := by
    obtain ⟨w, hw, hwx⟩ := hy (by rw [← hc, ← hd, h0, map_zero])
    exact ⟨_, map_mem_coboundaries (f := fun q => (e q).symm.toLinearMap)
      hc' hw, by
        rw [LinearEquiv.coe_coe, ← hd', hwx, LinearEquiv.symm_apply_apply]⟩
  exact
    { c_c q x := (e _).injective (by rw [hc, hc, h.c_c, map_zero])
      d_c q x := (e _).injective (by rw [hd, hc, h.d_c, map_neg, hc, hd])
      exists_eq_c q y := key fun h0 => by simpa only [hc] using h.exists_eq_c q _ h0
      exists_eq_d q y := key fun h0 => by simpa only [hd] using h.exists_eq_d q _ h0 }

variable (d c) in
/-- The linear maps `T a` are like the **projections** of the forms to the sums of their components
of types `(b, b')` with `b ≥ a`, for the operator `c = ∂`. -/
structure IsHodgeProjection (T : ℕ → ∀ q, X q →ₗ[k] X q) : Prop where
  apply_apply : ∀ a b q x, T a q (T b q x) = T (max a b) q x
  zero_apply : ∀ q x, T 0 q x = x
  apply_c : ∀ a q x, T (a + 1) (q + 1) (c q x) = c q (T a q x)
  apply_d_sub_c : ∀ a q x, T a (q + 1) (d q x - c q x) = d q (T a q x) - c q (T a q x)

namespace IsHodgeProjection

variable {T : ℕ → ∀ q, X q →ₗ[k] X q} (hT : IsHodgeProjection d c T) {a q : ℕ}

include hT

/-- The projections commute with `d` on the kernel of `∂`. -/
theorem apply_d {x : X q} (hx : c q x = 0) : T a (q + 1) (d q x) = d q (T a q x) := by
  have h := hT.apply_d_sub_c a q x
  have h' : c q (T a q x) = 0 := by rw [← hT.apply_c, hx, map_zero]
  rwa [hx, h', sub_zero, sub_zero] at h

/-- The projection of a differential. -/
theorem apply_d_eq (x : X q) : T (a + 1) (q + 1) (d q x) =
    d q (T (a + 1) q x) + c q (T a q x - T (a + 1) q x) := by
  have h := hT.apply_d_sub_c (a + 1) q x
  rw [map_sub, hT.apply_c, sub_eq_iff_eq_add] at h
  rw [h, map_sub]
  abel

end IsHodgeProjection

/-- A closed form differs by a differential from one that is closed for `d` and `∂`. -/
theorem exists_c_eq_zero (h : IsDdc d c) (hd : ∀ q x, d (q + 1) (d q x) = 0) {q : ℕ} {x : X q}
    (hx : d q x = 0) :
    ∃ y, d q y = 0 ∧ c q y = 0 ∧ x - y ∈ coboundaries d q := by
  obtain ⟨w, hw, hwx⟩ := h.exists_eq_c q x (by rw [h.d_c, hx, map_zero, neg_zero])
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 hw, map_zero] at hwx
    exact ⟨x, hx, hwx.symm, by simp⟩
  · obtain ⟨z, rfl⟩ := hw
    refine ⟨x + d q z, by rw [map_add, hx, hd, add_zero], ?_, -z, ?_⟩
    · rw [map_add, ← hwx, h.d_c, neg_add_cancel]
    · rw [map_neg, sub_add_cancel_left]

namespace IsHodgeProjection

variable {T : ℕ → ∀ q, X q →ₗ[k] X q} (hT : IsHodgeProjection d c T) (h : IsDdc d c) {a q : ℕ}
  (hd : ∀ q x, d (q + 1) (d q x) = 0)

include hT h hd

/-- Each class is the sum of one in the image of `T a` and of one in its kernel. -/
theorem exists_sub_mem (a : ℕ) {x : X q} (hx : d q x = 0) : ∃ y z, d q y = 0 ∧ d q z = 0 ∧
    T a q y = y ∧ T a q z = 0 ∧ x - (y + z) ∈ coboundaries d q := by
  obtain ⟨x', hx', hx'', h'⟩ := exists_c_eq_zero h hd hx
  have h0 : d q (T a q x') = 0 := by rw [← hT.apply_d hx'', hx', map_zero]
  refine ⟨T a q x', x' - T a q x', h0, by rw [map_sub, hx', h0, sub_zero], ?_, ?_, ?_⟩
  · rw [hT.apply_apply, max_self]
  · rw [map_sub, hT.apply_apply, max_self, sub_self]
  · rwa [add_sub_cancel]

/-- The projection of a differential that is closed is a differential, of a form in the image of the
projection. -/
theorem exists_d_eq_apply {x : X q} (hx : d (q + 1) (T a (q + 1) (d q x)) = 0) :
    ∃ y, T a q y = y ∧ d q y = T a (q + 1) (d q x) := by
  rcases a with _ | a
  · exact ⟨x, hT.zero_apply q x, (hT.zero_apply _ _).symm⟩
  rw [hT.apply_d_eq] at hx ⊢
  obtain ⟨w, hw, hwx⟩ := h.exists_eq_c q (T a q x - T (a + 1) q x) <| by
    rwa [map_add, hd, zero_add] at hx
  refine ⟨T (a + 1) q (x + w), by rw [hT.apply_apply, max_self], ?_⟩
  rw [map_add, map_add, ← hT.apply_d (h.coboundaries_le_ker q hw), hwx, hT.apply_c, map_sub,
    hT.apply_apply, hT.apply_apply, max_self, max_eq_right (Nat.le_succ a)]

/-- **The differential is strict** for the Hodge filtration. -/
theorem exists_d_eq {x : X q} (hx : T a (q + 1) (d q x) = d q x) :
    ∃ y, T a q y = y ∧ d q y = d q x := by
  obtain ⟨y, hy, hyx⟩ := hT.exists_d_eq_apply h hd (a := a) (x := x) (by rw [hx, hd])
  exact ⟨y, hy, hyx.trans hx⟩

/-- Only zero is both in the image of `T a` and in its kernel, on the cohomology. -/
theorem mem_coboundaries {x z : X q} (hx : d q x = 0) (hxa : T a q x = x) (hza : T a q z = 0)
    (hxz : x - z ∈ coboundaries d q) : x ∈ coboundaries d q := by
  rcases q with _ | q
  · rw [mem_coboundaries_zero, sub_eq_zero] at hxz
    rw [← hxa, hxz, hza]
    exact zero_mem _
  · obtain ⟨y, hy⟩ := hxz
    have h1 : T a (q + 1) (d q y) = x := by rw [hy, map_sub, hxa, hza, sub_zero]
    obtain ⟨w, -, hw⟩ := hT.exists_d_eq_apply h hd (a := a) (x := y) (by rw [h1, hx])
    exact ⟨w, hw.trans h1⟩

end IsHodgeProjection

end FurtherNotions.DeligneWeight
