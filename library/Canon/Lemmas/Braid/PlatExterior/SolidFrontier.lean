/-
The boundary of the exterior of the trivial plat.
-/
import Canon.Lemmas.Braid.PlatExterior.FrontierLoops
import Canon.Lemmas.Braid.PlatExterior.Manifold
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The boundary of the exterior of the trivial plat

The frontier of `solid m` consists of the slices at the levels `-2` and `2`, the walls of the box
and the `m` tubes.  A map of it can be given on the tubes and off them separately.

## Main definitions

* `Braid.PlatExterior.boxWall`: the boundary of the rectangle.
* `Braid.PlatExterior.onTubes`: a map given on the tubes and off them.

## Main results

* `Braid.PlatExterior.straight_notMem_nhds_iff`, `Braid.PlatExterior.mem_frontier_solid_cases`:
  the points of the boundary.
-/

noncomputable section

open Set Filter Topology

namespace Braid

namespace PlatExterior

variable {m r n : ℕ}

/-- The boundary of the rectangle `box n`. -/
def boxWall (n : ℕ) : Set ℂ :=
  {p | p ∈ box n ∧ (p.re = -1 ∨ p.re = (n : ℝ) - 1 / 8 ∨ p.im = -3 ∨ p.im = 3)}

/-- The boundary of the rectangle is closed. -/
theorem isClosed_boxWall (n : ℕ) : IsClosed (boxWall n) :=
  (isClosed_box_and_convex n).1.inter
    ((isClosed_eq Complex.continuous_re continuous_const).union
      ((isClosed_eq Complex.continuous_re continuous_const).union
        ((isClosed_eq Complex.continuous_im continuous_const).union
          (isClosed_eq Complex.continuous_im continuous_const))))

/-- A point of the exterior of the empty word is a boundary point exactly where one of the
functions that cut it out vanishes. -/
theorem straight_notMem_nhds_iff {q : ℂ × ℝ} (hq : q ∈ straight m r) :
    straight m r ∉ 𝓝 q ↔ ∃ j, straightFun m r j q = 0 := by
  constructor
  · refine fun h => by_contra fun hne => h ?_
    simp only [not_exists] at hne
    refine mem_of_superset (eventually_all.2 fun j => ?_)
      fun p (hp : ∀ j, 0 < straightFun m r j p) => mem_straight_iff.2 fun j => (hp j).le
    exact (continuous_straightFun j).continuousAt.eventually
      (lt_mem_nhds (lt_of_le_of_ne (mem_straight_iff.1 hq j) (Ne.symm (hne j))))
  · rintro ⟨j, hj⟩ hnhds
    obtain ⟨v, U, -, hU, hqU, hmono⟩ := exists_vector_straightFun hq hj
    have ht : Tendsto (fun t : ℝ => q - t • v) (𝓝[>] 0) (𝓝 q) := by
      have : Continuous fun t : ℝ => q - t • v := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨htS, htU⟩, ht0⟩ :=
      ((ht.eventually (inter_mem hnhds (hU.mem_nhds hqU))).and self_mem_nhdsWithin).exists
    have := hmono j hj _ htU t ht0 (by rwa [sub_add_cancel])
    rw [sub_add_cancel, hj] at this
    exact absurd (mem_straight_iff.1 htS j) (not_le.2 this)

/-- The walls and the levels `-2` and `2` among the functions that cut out the exterior. -/
theorem exists_straightFun_inl_eq_zero_iff {q : ℂ × ℝ} (hq : q ∈ straight m r) :
    (∃ j, straightFun m r (Sum.inl j) q = 0) ↔
      q.1 ∈ boxWall (m + 2 * r) ∨ q.2 = -2 ∨ q.2 = 2 := by
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j <;>
      simp only [straightFun, Fin.isValue, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk] at hj
    · exact Or.inl ⟨hq.1, Or.inl (by linarith)⟩
    · exact Or.inl ⟨hq.1, Or.inr (Or.inl (by linarith))⟩
    · exact Or.inl ⟨hq.1, Or.inr (Or.inr (Or.inl (by linarith)))⟩
    · exact Or.inl ⟨hq.1, Or.inr (Or.inr (Or.inr (by linarith)))⟩
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (⟨-, h | h | h | h⟩ | h | h)
    exacts [⟨0, by simp [straightFun, h]⟩, ⟨1, by simp [straightFun, h]⟩,
      ⟨2, by simp [straightFun, h]⟩, ⟨3, by simp [straightFun, h]⟩,
      ⟨4, by simp [straightFun, h]⟩, ⟨5, by simp [straightFun, h]⟩]

/-- The frontier of the exterior of the trivial plat: walls, bottom, top and tubes. -/
theorem mem_frontier_solid_cases {q : ℂ × ℝ} :
    q ∈ frontier (solid m) ↔ q ∈ solid m ∧
      (q.1 ∈ boxWall m ∨ q.2 = -2 ∨ q.2 = 2 ∨ ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8) := by
  rw [mem_frontier_solid_iff, mem_frontier_slice_iff]
  simp only [solid, slice, boxWall, mem_prod, mem_ofPred_eq]
  tauto

/-- The tubes of the trivial plat are apart. -/
theorem eq_of_norm_sub_le {j k : Fin m} {p : ℂ} (hj : ‖p - (j.val : ℂ)‖ ≤ 1 / 8)
    (hk : ‖p - (k.val : ℂ)‖ ≤ 1 / 8) : j = k := by
  by_contra hne
  have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hne)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ) p (k.val : ℂ)
  rw [norm_sub_rev (j.val : ℂ) p] at h2
  linarith

/-- The tubes lie on the frontier. -/
theorem tube_mem_frontier_solid (k : Fin m) {u : ℂ} (hu : ‖u‖ = 1 / 8) {z : ℝ}
    (hz : z ∈ Icc (-2 : ℝ) 2) : (((k.val : ℂ) + u, z) : ℂ × ℝ) ∈ frontier (solid m) := by
  have hk : ‖(k.val : ℂ) + u - (k.val : ℂ)‖ = 1 / 8 := by rw [add_sub_cancel_left, hu]
  exact mem_frontier_solid_cases.2
    ⟨⟨mem_slice_of_norm_sub_eq k hk, hz⟩, Or.inr (Or.inr (Or.inr ⟨k, hk⟩))⟩

/-- Off the tubes and the two slices at `-2` and `2` the frontier is on the walls. -/
theorem mem_boxWall_of_mem_frontier {q : ℂ × ℝ} (hq : q ∈ frontier (solid m))
    (hk : ∀ k : Fin m, ‖q.1 - (k.val : ℂ)‖ ≠ 1 / 8) (h1 : q.2 ≠ -2) (h2 : q.2 ≠ 2) :
    q.1 ∈ boxWall m := by
  rcases (mem_frontier_solid_cases.1 hq).2 with h | h | h | ⟨k, h⟩
  exacts [h, absurd h h1, absurd h h2, absurd h (hk k)]

/-! ### Maps given on the tubes and off them -/

section OnTubes

variable {X : Type*} (g : ℂ × ℝ → X) (f : Fin m → ℂ → ℝ → X)

open Classical in
/-- The map which is `f k` on the tube `k`, in its vector and level, and `g` off the tubes. -/
def onTubes (q : ℂ × ℝ) : X :=
  if h : ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8 then f h.choose (q.1 - (h.choose.val : ℂ)) q.2
  else g q

variable {g f}

/-- On the circle about the place `k` a map given by tubes takes the value of that tube. -/
theorem onTubes_of_eq {q : ℂ × ℝ} (k : Fin m) (hk : ‖q.1 - (k.val : ℂ)‖ = 1 / 8) :
    onTubes g f q = f k (q.1 - (k.val : ℂ)) q.2 := by
  have h : ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8 := ⟨k, hk⟩
  rw [onTubes, dif_pos h, eq_of_norm_sub_le h.choose_spec.le hk.le]

/-- At a point written from the centre of its tube the map takes the value of that tube. -/
theorem onTubes_add (k : Fin m) {u : ℂ} (hu : ‖u‖ = 1 / 8) (z : ℝ) :
    onTubes g f ((k.val : ℂ) + u, z) = f k u z := by
  rw [onTubes_of_eq k (by rw [add_sub_cancel_left, hu]), add_sub_cancel_left]

/-- Off all tubes the map takes the outer value. -/
theorem onTubes_of_not {q : ℂ × ℝ} (h : ∀ k : Fin m, ‖q.1 - (k.val : ℂ)‖ ≠ 1 / 8) :
    onTubes g f q = g q :=
  dif_neg fun ⟨k, hk⟩ => h k hk

/-- The map agrees with `g` at the levels `-2` and `2` if the maps of the tubes do. -/
theorem onTubes_eq_of_level
    (hfg : ∀ (k : Fin m) (u : ℂ) (z : ℝ), ‖u‖ = 1 / 8 → z = -2 ∨ z = 2 →
      f k u z = g ((k.val : ℂ) + u, z))
    {q : ℂ × ℝ} (hq : q.2 = -2 ∨ q.2 = 2) : onTubes g f q = g q := by
  by_cases h : ∃ k : Fin m, ‖q.1 - (k.val : ℂ)‖ = 1 / 8
  · obtain ⟨k, hk⟩ := h
    rw [onTubes_of_eq k hk, hfg k _ _ hk hq, add_sub_cancel]
  · exact onTubes_of_not fun k hk => h ⟨k, hk⟩

/-- The map is continuous on the frontier. -/
theorem continuousOn_onTubes [TopologicalSpace X] (hg : Continuous g)
    (hf : ∀ k, Continuous fun p : Metric.sphere (0 : ℂ) (1 / 8) × ℝ => f k p.1 p.2)
    (hfg : ∀ (k : Fin m) (u : ℂ) (z : ℝ), ‖u‖ = 1 / 8 → z = -2 ∨ z = 2 →
      f k u z = g ((k.val : ℂ) + u, z)) :
    ContinuousOn (onTubes g f) (frontier (solid m)) := by
  set A : Set (ℂ × ℝ) := {q | q.2 = -2 ∨ q.2 = 2} ∪ Prod.fst ⁻¹' boxWall m with hA
  set T : Fin m → Set (ℂ × ℝ) := fun k => {q | ‖q.1 - (k.val : ℂ)‖ = 1 / 8} with hT
  have hAc : IsClosed A := ((isClosed_eq continuous_snd continuous_const).union
    (isClosed_eq continuous_snd continuous_const)).union
      ((isClosed_boxWall m).preimage continuous_fst)
  have hTc : ∀ k, IsClosed (T k) := fun k => isClosed_eq (by fun_prop) continuous_const
  have hA' : ContinuousOn (onTubes g f) A := by
    refine hg.continuousOn.congr fun q hq => ?_
    rcases hq with hq | hq
    · exact onTubes_eq_of_level hfg hq
    · refine onTubes_of_not fun k hk => ?_
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := strict_box_of_norm_sub_le k hk.le
      rcases hq.2 with e | e | e | e <;> linarith
  have hT' : ∀ k, ContinuousOn (onTubes g f) (T k) := fun k => by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((hf k).comp (f := fun q : T k => ((⟨(q : ℂ × ℝ).1 - (k.val : ℂ),
      mem_sphere_zero_iff_norm.2 q.2⟩ : Metric.sphere (0 : ℂ) (1 / 8)), (q : ℂ × ℝ).2))
      (by fun_prop)).congr fun q => (onTubes_of_eq k q.2).symm
  refine (hA'.union_of_isClosed ((locallyFinite_of_finite T).continuousOn_iUnion hTc hT') hAc
    (isClosed_iUnion_of_finite hTc)).mono fun q hq => ?_
  rcases (mem_frontier_solid_cases.1 hq).2 with h | h | h | ⟨k, h⟩
  exacts [Or.inl (Or.inr h), Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)),
    Or.inr (mem_iUnion.2 ⟨k, h⟩)]

end OnTubes

end PlatExterior

end Braid
