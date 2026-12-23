import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Links
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Whiskers
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A sphere as a mapping cone with whiskers

The sphere of dimension `d + 2` is the suspension of the sphere of dimension `d + 1`, which is the
mapping cone of its map to a point. With a whisker for every other index this is a space with a
sequence of cones, whose `d`-th cone is the one on the sphere.

## Main definitions

* `ComplementaryLemmas.ConeSequence.sphereEquiv d`: the homotopy equivalence with the sphere of dimension
  `d + 2`.
-/

noncomputable section

open Metric Set Topology unitInterval

namespace ComplementaryLemmas.ConeSequence

/-- The sphere of dimension `n`. -/
abbrev Sphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The first pole of a sphere. -/
def pole (n : ℕ) : Sphere n := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The radius of the sphere at a level. -/
def radius (t : I) : ℝ := √(1 - (2 * t - 1) ^ 2)

theorem radius_sq (t : I) : radius t ^ 2 = 1 - (2 * t - 1) ^ 2 :=
  Real.sq_sqrt (by nlinarith [t.2.1, t.2.2])

/-- The point of a sphere at a level over a point of the equator. -/
def suspend {n : ℕ} (x : Sphere n) (t : I) : Sphere (n + 1) :=
  ⟨WithLp.toLp 2 (Fin.cons (2 * t - 1) fun i => radius t * x.1 i), by
    have hx : ∑ i, x.1 i ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x.1
      simp only [Real.norm_eq_abs, sq_abs] at h
      rw [← h, mem_sphere_zero_iff_norm.1 x.2, one_pow]
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum,
      hx, radius_sq]
    ring⟩

theorem suspend_succ {n : ℕ} (x : Sphere n) (t : I) (i : Fin (n + 1)) :
    (suspend x t).1 i.succ = radius t * x.1 i := rfl

theorem continuous_suspend {n : ℕ} : Continuous fun p : Sphere n × I => suspend p.1 p.2 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ, radius]
    fun_prop

theorem suspend_eq_of_radius {n : ℕ} {t : I} (h : radius t = 0) (x y : Sphere n) :
    suspend x t = suspend y t := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  refine Fin.cases rfl (fun i => ?_) i
  rw [suspend_succ, suspend_succ, h, zero_mul, zero_mul]

/-- Away from the poles the level and the point of the equator are determined. -/
theorem suspend_injective {n : ℕ} {t t' : I} {x x' : Sphere n} (h : suspend x t = suspend x' t') :
    t = t' ∧ (radius t ≠ 0 → x = x') := by
  have h0 : 2 * (t : ℝ) - 1 = 2 * t' - 1 := congrArg (fun z : Sphere (n + 1) => z.1 0) h
  obtain rfl : t = t' := Subtype.ext (by linarith)
  refine ⟨rfl, fun hr => Subtype.ext (PiLp.ext fun i => mul_left_cancel₀ hr ?_)⟩
  exact congrArg (fun z : Sphere (n + 1) => z.1 i.succ) h

theorem suspend_surjective {n : ℕ} (y : Sphere (n + 1)) : ∃ x t, suspend (n := n) x t = y := by
  have hy : y.1 0 ^ 2 + ∑ i : Fin (n + 1), y.1 i.succ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq y.1
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_succ (n := n + 1)] at h
    rw [← h, mem_sphere_zero_iff_norm.1 y.2, one_pow]
  have hs : 0 ≤ ∑ i : Fin (n + 1), y.1 i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  let t : I := ⟨(y.1 0 + 1) / 2, by
    constructor <;> nlinarith [sq_nonneg (y.1 0 - 1), sq_nonneg (y.1 0 + 1)]⟩
  have ht : 2 * (t : ℝ) - 1 = y.1 0 := by
    change 2 * ((y.1 0 + 1) / 2) - 1 = y.1 0
    ring
  have hr : radius t ^ 2 = ∑ i : Fin (n + 1), y.1 i.succ ^ 2 := by
    rw [radius_sq, ht]
    linarith
  by_cases h : radius t = 0
  · refine ⟨pole n, t, Subtype.ext (PiLp.ext fun i => ?_)⟩
    refine Fin.cases ht (fun i => ?_) i
    rw [suspend_succ, h, zero_mul]
    rw [h, zero_pow two_ne_zero] at hr
    exact ((pow_eq_zero_iff two_ne_zero).1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => sq_nonneg _).1 hr.symm i (Finset.mem_univ i))).symm
  · refine ⟨⟨WithLp.toLp 2 fun i => (radius t)⁻¹ * y.1 i.succ, ?_⟩, t,
      Subtype.ext (PiLp.ext fun i => ?_)⟩
    · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum, ← hr]
      field_simp
    · refine Fin.cases ht (fun i => ?_) i
      exact mul_inv_cancel_left₀ h _

theorem radius_eq_zero_iff {t : I} : radius t = 0 ↔ t = 0 ∨ t = 1 := by
  rw [← pow_eq_zero_iff two_ne_zero, radius_sq,
    show 1 - (2 * (t : ℝ) - 1) ^ 2 = 4 * (t * (1 - t)) by ring, mul_eq_zero, mul_eq_zero,
    sub_eq_zero]
  constructor
  · rintro (h | h | h)
    exacts [absurd h four_ne_zero, .inl (Subtype.ext h), .inr (Subtype.ext h.symm)]
  · rintro (rfl | rfl)
    exacts [.inr (.inl rfl), .inr (.inr rfl)]

variable (d : ℕ)

/-- The sphere of dimension `d + 1`, and its pole for every other index. -/
abbrev SphereLink (k : ℕ) : Type := Link (pole (d + 1)) d k

/-- The sphere of dimension `d + 2` with whiskers. -/
abbrev WhiskeredSphere : Type := Total PUnit.unit (SphereLink d)

/-- The map from the whiskered sphere to the sphere. -/
def toSphere : C(WhiskeredSphere d, Sphere (d + 2)) :=
  desc (.const _ (suspend (pole (d + 1)) 1))
    (fun _ => ⟨fun p => suspend p.1.1 p.2, continuous_suspend.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩)
    (fun _ x => suspend_eq_of_radius (radius_eq_zero_iff.2 (.inr rfl)) x.1 _)
    fun _ x y => suspend_eq_of_radius (radius_eq_zero_iff.2 (.inl rfl)) x.1 y.1

theorem mem_part_iff {z : WhiskeredSphere d} :
    z ∈ part PUnit.unit (SphereLink d) {d} ↔ ∃ p, cyl PUnit.unit (SphereLink d) d p = z := by
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ | ⟨k, m, t, ht, rfl⟩ := cases z
    · exact ⟨(Classical.arbitrary _, 1), cyl_one d _⟩
    · obtain rfl : k = d := by_contra fun hk => ht ((height_cyl k m t).symm.trans (hz k hk))
      exact ⟨_, rfl⟩
  · rintro ⟨p, rfl⟩ k hk
    exact height_cyl_of_ne (Ne.symm hk) p

instance : CompactSpace (part PUnit.unit (SphereLink d) {d}) := by
  refine isCompact_iff_compactSpace.1 ?_
  have : CompactSpace (SphereLink d d) := (linkEquiv rfl).symm.compactSpace
  convert isCompact_range (cyl PUnit.unit (SphereLink d) d).continuous using 1
  ext z
  exact mem_part_iff d

/-- The part of the cone on the sphere is a sphere. -/
def partEquiv : part PUnit.unit (SphereLink d) {d} ≃ₜ Sphere (d + 2) :=
  ((toSphere d).continuous.comp continuous_subtype_val).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun z => toSphere d z.1) (by
      constructor
      · rintro ⟨z, hz⟩ ⟨w, hw⟩ h
        obtain ⟨⟨x, t⟩, rfl⟩ := (mem_part_iff d).1 hz
        obtain ⟨⟨y, s⟩, rfl⟩ := (mem_part_iff d).1 hw
        obtain ⟨rfl, hxy⟩ := suspend_injective (n := d + 1) (x := x.1) (x' := y.1) h
        refine Subtype.ext ?_
        by_cases ht : radius t = 0
        · obtain rfl | rfl := radius_eq_zero_iff.1 ht
          exacts [cyl_zero d x y, (cyl_one d x).trans (cyl_one d y).symm]
        · exact congrArg (fun m => cyl PUnit.unit (SphereLink d) d (m, t)) (Subtype.ext (hxy ht))
      · intro y
        obtain ⟨x, t, rfl⟩ := suspend_surjective y
        exact ⟨⟨cyl PUnit.unit (SphereLink d) d (⟨x, fun h => absurd rfl h⟩, t),
          (mem_part_iff d).2 ⟨_, rfl⟩⟩, rfl⟩))

/-- The whiskered sphere is homotopy equivalent to the sphere. -/
def sphereEquiv : ContinuousMap.HomotopyEquiv (WhiskeredSphere d) (Sphere (d + 2)) :=
  (homotopyEquiv (S := {d}) fun _ hk => subsingleton_link hk).trans (partEquiv d).toHomotopyEquiv

end ComplementaryLemmas.ConeSequence

end
