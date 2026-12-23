/-
The Newton polygon of a product, and the sides of a Newton polygon as the longest segments of its
boundary.
-/
import Canon.Algebra.NewtonPolygon
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Newton polygons: products and sides

* `Checks.NewtonPolygon.newtonPolygon_mul`: over a ring without zero divisors the polygon of a
  product is the Minkowski sum of the polygons of the factors.
* `Checks.NewtonPolygon.isNewtonSide_iff_maximal`: the sides of the polygon, defined as exposed
  faces, are the sides in the sense of plane geometry, the longest segments on its boundary.
-/

open Set MvPolynomial
open scoped Pointwise

namespace Checks.NewtonPolygon

section Product

variable {R : Type*} [CommRing R] [NoZeroDivisors R]

/-- **The Newton polygon of a product is the Minkowski sum.**  A corner of the sum is a sum of
exponent pairs in one way only, so its monomial cannot cancel in the product. -/
theorem newtonPolygon_mul (p q : MvPolynomial (Fin 2) R) :
    (p * q).newtonPolygon = p.newtonPolygon + q.newtonPolygon := by
  let f : (Fin 2 →₀ ℕ) →+ ℝ × ℝ :=
    { toFun := fun e => ((e 0 : ℝ), (e 1 : ℝ))
      map_zero' := by simp
      map_add' := fun a b => by simp }
  have hf : Function.Injective f := fun a b h => by
    have h0 : (a 0 : ℝ) = b 0 := congrArg Prod.fst h
    have h1 : (a 1 : ℝ) = b 1 := congrArg Prod.snd h
    ext i
    fin_cases i
    · exact_mod_cast h0
    · exact_mod_cast h1
  have hN : ∀ r : MvPolynomial (Fin 2) R,
      r.newtonPolygon = convexHull ℝ (f '' (r.support : Set (Fin 2 →₀ ℕ))) := fun _ => rfl
  have hsum : p.newtonPolygon + q.newtonPolygon =
      convexHull ℝ (f '' ((p.support : Set (Fin 2 →₀ ℕ)) + (q.support : Set (Fin 2 →₀ ℕ)))) := by
    rw [hN, hN, ← convexHull_add, ← Set.image_add]
  rw [hsum, hN]
  refine Subset.antisymm (convexHull_mono (image_mono ?_)) ?_
  · classical
    exact_mod_cast support_mul p q
  · set S := f '' ((p.support : Set (Fin 2 →₀ ℕ)) + (q.support : Set (Fin 2 →₀ ℕ))) with hS
    have hfin : S.Finite := (p.support.finite_toSet.add q.support.finite_toSet).image _
    have hclosed : IsClosed (convexHull ℝ (f '' ((p * q).support : Set (Fin 2 →₀ ℕ)))) :=
      ((p * q).support.finite_toSet.image _).isClosed_convexHull ℝ
    rw [← closure_convexHull_extremePoints (hfin.isCompact_convexHull ℝ) (convex_convexHull ℝ S)]
    refine closure_minimal (convexHull_min (fun x hx => ?_) (convex_convexHull ℝ _)) hclosed
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := extremePoints_convexHull_subset hx
    refine subset_convexHull ℝ _ ⟨a + b, ?_, rfl⟩
    have hone : ∀ z ∈ Finset.antidiagonal (a + b), z ≠ (a, b) → coeff z.1 p * coeff z.2 q = 0 := by
      rintro ⟨a', b'⟩ hz hne
      by_contra h0
      have ha' : a' ∈ p.support := mem_support_iff.2 (left_ne_zero_of_mul h0)
      have hb' : b' ∈ q.support := mem_support_iff.2 (right_ne_zero_of_mul h0)
      have hab : a' + b' = a + b := Finset.mem_antidiagonal.1 hz
      have h1 : f (a' + b) ∈ convexHull ℝ S := subset_convexHull ℝ _ ⟨_, ⟨a', ha', b, hb, rfl⟩, rfl⟩
      have h2 : f (a + b') ∈ convexHull ℝ S := subset_convexHull ℝ _ ⟨_, ⟨a, ha, b', hb', rfl⟩, rfl⟩
      have hmid : f (a + b) ∈ openSegment ℝ (f (a' + b)) (f (a + b')) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        have h3 : f (a' + b) + f (a + b') = f (a + b) + f (a + b) := by
          rw [← map_add, ← map_add, show a' + b + (a + b') = a' + b' + (a + b) by abel, hab]
        rw [← smul_add, h3, ← two_smul ℝ, smul_smul]
        norm_num
      have h4 : f (a' + b) = f (a + b) := hx.2 h1 h2 hmid
      have h5 : a' = a := add_right_cancel (hf h4)
      have h6 : b' = b := by
        rw [h5] at hab
        exact add_left_cancel hab
      exact hne (Prod.ext h5 h6)
    have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.2 rfl
    rw [Finset.mem_coe, mem_support_iff, coeff_mul, Finset.sum_eq_single (a, b) hone
      fun h => absurd hmem h]
    exact mul_ne_zero (mem_support_iff.1 ha) (mem_support_iff.1 hb)

end Product

section Sides

/-- A linear form that is greatest on a set at an interior point of the set is zero. -/
theorem eq_zero_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Set E}
    (l : StrongDual ℝ E) {z : E} (hz : z ∈ interior N) (hl : ∀ y ∈ N, l y ≤ l z) : l = 0 := by
  have h : IsLocalMax l z := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hz] with y hy using hl y hy
  rw [← l.fderiv (x := z)]
  exact h.fderiv_eq_zero

/-- Two vectors of the plane on which the same nonzero linear form vanishes are parallel. -/
theorem cross_eq_zero {l : StrongDual ℝ (ℝ × ℝ)} (hl : l ≠ 0) {d e : ℝ × ℝ} (hd : l d = 0)
    (he : l e = 0) : d.1 * e.2 = d.2 * e.1 := by
  have hform : ∀ x : ℝ × ℝ, l x = x.1 * l (1, 0) + x.2 * l (0, 1) := fun x => by
    have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hform] at hd he
  by_cases h1 : l (1, 0) = 0
  · have h2 : l (0, 1) ≠ 0 := fun h2 => hl (by
      ext <;> simp [h1, h2])
    have hd2 : d.2 = 0 := by simpa [h1, h2] using hd
    have he2 : e.2 = 0 := by simpa [h1, h2] using he
    rw [hd2, he2]
    ring
  · refine mul_left_cancel₀ h1 ?_
    linear_combination e.2 * hd - d.2 * he

/-- A compact convex set of the plane has at every point of its boundary a supporting line. -/
theorem exists_supporting {N : Set (ℝ × ℝ)} (hconv : Convex ℝ N) {z : ℝ × ℝ} (hz : z ∈ N)
    (hz' : z ∉ interior N) : ∃ l : StrongDual ℝ (ℝ × ℝ), l ≠ 0 ∧ ∀ y ∈ N, l y ≤ l z := by
  rcases (interior N).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
  · have hspan : affineSpan ℝ N ≠ ⊤ := fun h =>
      (hconv.interior_nonempty_iff_affineSpan_eq_top.2 h).ne_empty h0
    have hdir : (affineSpan ℝ N).direction < ⊤ := lt_top_iff_ne_top.2 fun h =>
      hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨z, mem_affineSpan ℝ hz⟩).1 h)
    obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hdir
    refine ⟨LinearMap.toContinuousLinearMap l, fun h => hl ?_, fun y hy => le_of_eq ?_⟩
    · exact (LinearEquiv.map_eq_zero_iff LinearMap.toContinuousLinearMap).1 h
    · have h1 : l (y - z) = 0 := hle (AffineSubspace.vsub_mem_direction
        (mem_affineSpan ℝ hy) (mem_affineSpan ℝ hz))
      rw [map_sub, sub_eq_zero] at h1
      exact h1
  · obtain ⟨l, hl⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hz'
    refine ⟨l, fun h => (hl w hw).ne (by rw [h]; rfl), fun y hy => ?_⟩
    have hcl : N ⊆ closure (interior N) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨w, hw⟩]
      exact subset_closure
    exact closure_minimal (fun x hx => (hl x hx).le)
      (isClosed_le l.continuous continuous_const) (hcl hy)

/-- For a compact convex set of the plane and two different points, the segment between them is an
exposed face exactly when it is a longest segment of the boundary. -/
theorem isExposed_segment_iff {N : Set (ℝ × ℝ)} (hcomp : IsCompact N) (hconv : Convex ℝ N)
    {a b : ℝ × ℝ} (hab : a ≠ b) :
    IsExposed ℝ N (segment ℝ a b) ↔ segment ℝ a b ⊆ frontier N ∧
      ∀ x y : ℝ × ℝ, segment ℝ a b ⊆ segment ℝ x y → segment ℝ x y ⊆ frontier N →
        segment ℝ x y = segment ℝ a b := by
  have hfr : ∀ {z : ℝ × ℝ}, z ∈ frontier N ↔ z ∈ N ∧ z ∉ interior N := fun {z} => by
    rw [hcomp.isClosed.frontier_eq, mem_sdiff]
  constructor
  · intro hexp
    obtain ⟨l, hl⟩ := hexp ⟨a, left_mem_segment ℝ a b⟩
    have hmax : ∀ {z}, z ∈ segment ℝ a b ↔ z ∈ N ∧ ∀ y ∈ N, l y ≤ l z := fun {z} => by
      rw [hl]
      rfl
    refine ⟨fun z hz => hfr.2 ⟨(hmax.1 hz).1, fun hint => ?_⟩, fun x y hle hbd => ?_⟩
    · have hl0 : l = 0 := eq_zero_of_mem_interior l hint (hmax.1 hz).2
      let m : StrongDual ℝ (ℝ × ℝ) := (b.1 - a.1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
        (b.2 - a.2) • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hm : ∀ w : ℝ × ℝ, m w = (b.1 - a.1) * w.2 - (b.2 - a.2) * w.1 := fun w => rfl
      have hmN : ∀ w ∈ N, m w = m a := fun w hw => by
        have hw' : w ∈ segment ℝ a b := hmax.2 ⟨hw, fun y _ => by simp [hl0]⟩
        rw [segment_eq_image'] at hw'
        obtain ⟨t, -, rfl⟩ := hw'
        simp only [hm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
          Prod.snd_sub, smul_eq_mul]
        ring
      have hm0 : m = 0 := eq_zero_of_mem_interior m hint fun y hy =>
        ((hmN y hy).trans (hmN z (hmax.1 hz).1).symm).le
      have h1 := hm (1, 0)
      have h2 := hm (0, 1)
      rw [hm0] at h1 h2
      refine hab (Prod.ext ?_ ?_)
      · simpa [sub_eq_zero, eq_comm] using h2
      · simpa [sub_eq_zero, eq_comm] using h1
    · have hN : segment ℝ x y ⊆ N := fun w hw => (hfr.1 (hbd hw)).1
      have ha := hle (left_mem_segment ℝ a b)
      have hb := hle (right_mem_segment ℝ a b)
      have hla := (hmax.1 (left_mem_segment ℝ a b))
      have hlb := (hmax.1 (right_mem_segment ℝ a b))
      have heq : l a = l b := le_antisymm (hlb.2 a hla.1) (hla.2 b hlb.1)
      rw [segment_eq_image'] at ha hb
      obtain ⟨s, -, hs⟩ := ha
      obtain ⟨t, -, ht⟩ := hb
      have hst : s - t ≠ 0 := fun h => hab (by rw [← hs, ← ht, sub_eq_zero.1 h])
      have hxy : l (y - x) = 0 := by
        have h1 : (s - t) * l (y - x) = 0 := by
          rw [← hs, ← ht, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq
          linear_combination heq
        exact (mul_eq_zero.1 h1).resolve_left hst
      have hlx : l x = l a := by
        rw [← hs, map_add, map_smul, hxy, smul_zero, add_zero]
      have hly : l y = l a := by
        rw [← hlx, ← sub_eq_zero, ← map_sub, hxy]
      exact Subset.antisymm ((convex_segment a b).segment_subset
        (hmax.2 ⟨hN (left_mem_segment ℝ x y), fun w hw => hlx ▸ hla.2 w hw⟩)
        (hmax.2 ⟨hN (right_mem_segment ℝ x y), fun w hw => hly ▸ hla.2 w hw⟩)) hle
  · rintro ⟨hbd, hlong⟩
    have hN : segment ℝ a b ⊆ N := fun w hw => (hfr.1 (hbd hw)).1
    have haN := hN (left_mem_segment ℝ a b)
    have hbN := hN (right_mem_segment ℝ a b)
    have hz := hfr.1 (hbd (midpoint_mem_segment (𝕜 := ℝ) a b))
    obtain ⟨l, hl0, hl⟩ := exists_supporting hconv hz.1 hz.2
    have hmid : l (midpoint ℝ a b) = (l a + l b) / 2 := by
      rw [midpoint_eq_smul_add, map_smul, map_add, smul_eq_mul]
      norm_num
      ring
    rw [hmid] at hl
    have hla : l a = l b := le_antisymm (by linarith [hl a haN]) (by linarith [hl b hbN])
    have hmaxa : ∀ y ∈ N, l y ≤ l a := fun y hy => by linarith [hl y hy]
    have hface : ∀ {w w'}, w ∈ N → w' ∈ N → l w = l a → l w' = l a →
        segment ℝ w w' ⊆ frontier N := fun {w w'} hw hw' h h' x hx => by
      have hlx : l x = l a := by
        rw [segment_eq_image'] at hx
        obtain ⟨t, -, rfl⟩ := hx
        rw [map_add, map_smul, map_sub, h, h', sub_self, smul_zero, add_zero]
      refine hfr.2 ⟨hconv.segment_subset hw hw' hx, fun hint => hl0 ?_⟩
      exact eq_zero_of_mem_interior l hint fun y hy => hlx ▸ hmaxa y hy
    intro _
    refine ⟨l, Subset.antisymm (fun w hw => ⟨hN hw, fun y hy => ?_⟩) ?_⟩
    · rw [segment_eq_image'] at hw
      obtain ⟨t, -, rfl⟩ := hw
      rw [map_add, map_smul, map_sub, hla, sub_self, smul_zero, add_zero, ← hla]
      exact hmaxa y hy
    · rintro w ⟨hwN, hw⟩
      have hlw : l w = l a := le_antisymm (hmaxa w hwN) (hw a haN)
      have hpar := cross_eq_zero hl0 (d := b - a) (e := w - a) (by rw [map_sub, hla, sub_self])
        (by rw [map_sub, hlw, sub_self])
      obtain ⟨r, hr⟩ : ∃ r : ℝ, w = a + r • (b - a) := by
        simp only [Prod.fst_sub, Prod.snd_sub] at hpar
        by_cases h1 : b.1 - a.1 = 0
        · have h2 : b.2 - a.2 ≠ 0 := fun h2 =>
            hab (Prod.ext (sub_eq_zero.1 h1).symm (sub_eq_zero.1 h2).symm)
          refine ⟨(w.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
          · have h3 : w.1 - a.1 = 0 := by simpa [h1, h2] using hpar
            simp [h1, sub_eq_zero.1 h3]
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp
            ring
        · refine ⟨(w.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
            field_simp
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
            field_simp
            linear_combination hpar
      rcases lt_or_ge r 0 with h0 | h0
      · have hmem : a ∈ segment ℝ w b := by
          rw [segment_eq_image']
          refine ⟨-r / (1 - r), ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
          have h1r : 1 - r ≠ 0 := by linarith
          have hbw : b - w = (1 - r) • (b - a) := by rw [hr, sub_smul, one_smul]; abel
          simp only [hbw, smul_smul, div_mul_cancel₀ _ h1r]
          rw [hr, neg_smul]
          abel
        have h := hlong w b ((convex_segment w b).segment_subset hmem (right_mem_segment ℝ w b))
          (hface hwN hbN hlw hla.symm)
        exact h ▸ left_mem_segment ℝ w b
      · rcases le_or_gt r 1 with h1 | h1
        · rw [segment_eq_image']
          exact ⟨r, ⟨h0, h1⟩, hr.symm⟩
        · have hmem : b ∈ segment ℝ a w := by
            rw [segment_eq_image']
            refine ⟨1 / r, ⟨by positivity, (div_le_one (by linarith)).2 h1.le⟩, ?_⟩
            have hr0 : r ≠ 0 := by linarith
            simp only [hr, add_sub_cancel_left, smul_smul, one_div_mul_cancel hr0, one_smul]
            abel
          have h := hlong a w ((convex_segment a w).segment_subset (left_mem_segment ℝ a w) hmem)
            (hface haN hwN rfl hlw)
          exact h ▸ right_mem_segment ℝ a w

variable {R : Type*} [CommSemiring R]

/-- **The sides are the longest segments of the boundary.**  For two lattice points `u` and `v`
the segment that joins them is a side of the Newton polygon, an exposed face, exactly when
`u ≠ v`, the segment lies on the boundary of the polygon and no other segment of the boundary
contains it.  A polygon that is itself a segment is its own boundary. -/
theorem isNewtonSide_iff_maximal (p : MvPolynomial (Fin 2) R) (u v : ℤ × ℤ) :
    p.IsNewtonSide u v ↔ u ≠ v ∧
      segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) ⊆
        frontier p.newtonPolygon ∧
      ∀ x y : ℝ × ℝ,
        segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) ⊆ segment ℝ x y →
        segment ℝ x y ⊆ frontier p.newtonPolygon →
        segment ℝ x y = segment ℝ (((u.1 : ℝ), (u.2 : ℝ)) : ℝ × ℝ) ((v.1 : ℝ), (v.2 : ℝ)) := by
  refine and_congr_right fun huv => isExposed_segment_iff
    ((p.support.finite_toSet.image _).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    fun h => huv ?_
  have h1 : (u.1 : ℝ) = v.1 := congrArg Prod.fst h
  have h2 : (u.2 : ℝ) = v.2 := congrArg Prod.snd h
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

end Sides

end Checks.NewtonPolygon
