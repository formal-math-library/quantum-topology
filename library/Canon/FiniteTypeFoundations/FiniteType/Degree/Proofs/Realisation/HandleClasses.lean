/-
The loops of the handles of the placed handlebody in the complement of the cores of the leaves.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.CollarClasses
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.StandardPair.Placement
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups

/-!
# The placed handlebody less the cores of the leaves

The core, the parallel and the meridian of each leaf of the flat Y-clasper lie in the placed
handlebody of genus three.  Off the cores, the meridian of the handle over the leaf at the slot
`k` is homotopic to the meridian of the leaf, and the parallel of this handle, which is the handle
`k + 1`, to the parallel of the leaf run backwards.

## Main definitions and results

* `FiniteTypeFoundations.placedComplement`: the placed handlebody less the three cores.
* `FiniteTypeFoundations.flatYChart_leafCoreMap_mem_interior`: the cores lie inside.
* `FiniteTypeFoundations.exists_placedTop_classes`: the classes of the loops of the handles.
-/

open Set Clasper AlgebraicTopology
open scoped Real

noncomputable section

namespace FiniteTypeFoundations

/-- The point at height `h` with coordinates `x`, `y` seen from the slot `k`. -/
def slotPoint (k : Fin 3) (h x y : ℝ) : ℝ × ℂ :=
  slotRot k (h, (x : ℂ) + (y : ℂ) * Complex.I)

@[fun_prop]
theorem continuous_slotPoint {X : Type*} [TopologicalSpace X] (k : Fin 3) {h x y : X → ℝ}
    (hh : Continuous h) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun p => slotPoint k (h p) (x p) (y p) := by
  unfold slotPoint slotRot
  fun_prop

theorem slotRot_windowPlane (k : Fin 3) (h X z : ℝ) :
    slotRot k (h, windowPlane X z) =
      slotPoint k h (19 / 4 + 100 / 17 * z) (√3 * (147 / 40) * X) := by
  refine congrArg (slotRot k) (Prod.ext rfl ?_)
  apply Complex.ext <;> simp [windowPlane]

theorem slotPoint_eq_slotRot_windowPlane (k : Fin 3) (h x y : ℝ) :
    slotPoint k h x y =
      slotRot k (h, windowPlane (y / (√3 * (147 / 40))) ((x - 19 / 4) * (17 / 100))) := by
  rw [slotRot_windowPlane]
  congr 1
  · ring
  · field_simp

/-- The handle over the leaf at a slot. -/
theorem add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by
  revert k
  decide

/-- The part of the box facing a slot lies inside the placed handlebody. -/
theorem slotPoint_mem_box (k : Fin 3) {h x y : ℝ} (hh : |h| < 30) (hx : x ∈ Ico (2 : ℝ) (19 / 4))
    (hy : |√3 * y| ≤ 147 / 40) :
    slotPoint k h x y ∈ handlebodyPlacement '' interior (standardHandlebody 3) := by
  refine mem_image_of_mem_hexagon hh (w := slotDir k * ((x : ℂ) + (y : ℂ) * Complex.I)) fun b => ?_
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs0 : √3 ≠ 0 := by positivity
  have e : ∀ t : ℝ, 80 * t / √3 = 80 / 3 * (√3 * t) := fun t => by
    rw [div_eq_iff hs0]
    linear_combination (-(80 / 3) * t) * hs
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨hx1, hx2⟩ := hx
  fin_cases k <;> fin_cases b <;>
    simp [hexBound, planeFunctional_apply, slotDir_eq_cases, e] <;> nlinarith

/-- The top of the box over a foot lies in the placed handlebody. -/
theorem slotPoint_mem_foot (k : Fin 3) {h y : ℝ} (hh : |h| ≤ 30) (hy : |√3 * y| ≤ 147 / 40) :
    slotPoint k h (19 / 4) y ∈ handlebodyPlacement '' standardHandlebody 3 := by
  set X := y / (√3 * (147 / 40)) with hX
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have e : X = √3 * y / (3 * (147 / 40)) := by
    rw [hX]
    field_simp
    linear_combination (-y) * hs
  have hX3 : |X| ≤ 1 / 3 := by
    rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3 * (147 / 40)), div_le_iff₀ (by norm_num)]
    linarith
  set q : Space := !₂[(((k + 1 : Fin 3) : ℕ) - 1 + X) / 2, h / 30, 0]
  refine ⟨q, ⟨?_, ?_, Or.inl ⟨by simp [q], by simp [q]⟩⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hX3
    fin_cases k <;> simp [q, abs_le] <;> constructor <;> linarith
  · simpa [q, abs_div, div_le_one] using hh
  · rw [handlebodyPlacement_of_nonpos (by simp [q]), slotPoint_eq_slotRot_windowPlane, slotRot]
    refine Prod.ext (by simp [q]; ring) ?_
    have := boxPlane_foot (k + 1) hX3
    rw [add_one_add_two] at this
    simp only [sub_self, zero_mul]
    rw [← hX, ← this]
    simp [q]
    ring_nf

/-- A point of a window lies in the placed handlebody, and inside if it is strictly within. -/
theorem slotPoint_mem_window (k : Fin 3) {h x y lo hi : ℝ} (hx : 19 / 4 ≤ x) (hhi : 0 ≤ hi)
    (hl : lo ^ 2 ≤ y ^ 2 / (3 * (147 / 40) ^ 2) + ((x - 19 / 4) * (17 / 100)) ^ 2)
    (hh : y ^ 2 / (3 * (147 / 40) ^ 2) + ((x - 19 / 4) * (17 / 100)) ^ 2 ≤ hi ^ 2)
    (hl' : (lo - 1 / 4) ^ 2 + (h / 30) ^ 2 ≤ (1 / 12) ^ 2)
    (hh' : (hi - 1 / 4) ^ 2 + (h / 30) ^ 2 ≤ (1 / 12) ^ 2) :
    slotPoint k h x y ∈ handlebodyPlacement '' standardHandlebody 3 ∧
      ((lo - 1 / 4) ^ 2 + (h / 30) ^ 2 < (1 / 12) ^ 2 →
        (hi - 1 / 4) ^ 2 + (h / 30) ^ 2 < (1 / 12) ^ 2 →
        slotPoint k h x y ∈ handlebodyPlacement '' interior (standardHandlebody 3)) := by
  set X := y / (√3 * (147 / 40))
  set z := (x - 19 / 4) * (17 / 100)
  have hz : 0 ≤ z := mul_nonneg (by linarith) (by norm_num)
  have e : X ^ 2 + z ^ 2 = y ^ 2 / (3 * (147 / 40) ^ 2) + z ^ 2 := by
    simp [X, div_pow, mul_pow]
  have h1 : lo ≤ √(X ^ 2 + z ^ 2) := Real.le_sqrt_of_sq_le (e ▸ hl)
  have h2 : √(X ^ 2 + z ^ 2) ≤ hi := (Real.sqrt_le_left hhi).2 (e ▸ hh)
  have hd : (√(X ^ 2 + z ^ 2) - 1 / 4) ^ 2 ≤ max ((lo - 1 / 4) ^ 2) ((hi - 1 / 4) ^ 2) := by
    rcases le_total (√(X ^ 2 + z ^ 2)) (1 / 4) with h | h
    · exact le_max_of_le_left (by nlinarith)
    · exact le_max_of_le_right (by nlinarith)
  have hk := add_one_add_two k
  rw [slotPoint_eq_slotRot_windowPlane]
  refine ⟨?_, fun a b => ?_⟩
  · set q : Space := !₂[(X + (((k + 1 : Fin 3) : ℕ) - 1)) / 2, h / 30, z]
    have hc : handleCoord 3 (k + 1) q = X := by simp [handleCoord_three, q]; ring
    have hi' : coreDistSq 3 (k + 1) q ≤ (1 / 12) ^ 2 := by
      rw [coreDistSq, hc]
      simp only [q, Matrix.cons_val]
      rcases le_max_iff.1 hd with h | h <;> linarith
    have hX := abs_le.1 (hc ▸ abs_handleCoord_le hi')
    refine ⟨q, ⟨?_, ?_, Or.inr ⟨by simpa [q] using hz, _, hi'⟩⟩, ?_⟩
    · fin_cases k <;> simp [q, abs_le] <;> constructor <;> linarith
    · have : (h / 30) ^ 2 ≤ (1 / 12) ^ 2 := by nlinarith [sq_nonneg (lo - 1 / 4)]
      simpa [q] using (abs_le_of_sq_le_sq this (by norm_num)).trans (by norm_num)
    · rw [handlebodyPlacement_of_core (by simpa [q] using hz) hi', windowPoint, hc, hk]
      refine congrArg (slotRot k) (Prod.ext ?_ ?_) <;> simp [q, X, z]
      ring
  · have := mem_image_of_mem_window (k + 1) (h := h) (X := X) hz (by
      rcases le_max_iff.1 hd with h | h <;> linarith)
    rwa [hk] at this

/-- The ring about the core of a leaf lies inside the placed handlebody. -/
theorem slotPoint_mem_ring (k : Fin 3) {h x y : ℝ} (hh : |h| ≤ 1 / 50) (hx : 2 ≤ x)
    (hy : x < 19 / 4 → y ^ 2 ≤ 441 / 100)
    (hd : 19 / 4 ≤ x → (x - 19 / 4) ^ 2 + y ^ 2 ∈ Icc (11449 / 10000 : ℝ) (1911 / 500)) :
    slotPoint k h x y ∈ handlebodyPlacement '' interior (standardHandlebody 3) := by
  rcases lt_or_ge x (19 / 4) with hlt | hge
  · refine slotPoint_mem_box k (hh.trans_lt (by norm_num)) ⟨hx, hlt⟩ ?_
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [hy hlt]
  · obtain ⟨h1, h2⟩ := hd hge
    have h3 : (h / 30) ^ 2 ≤ (1 / 1500) ^ 2 := by
      have := sq_le_sq.2 (hh.trans (le_abs_self _))
      nlinarith
    norm_num at h3
    refine (slotPoint_mem_window k hge (lo := 168 / 1000) (hi := 3325 / 10000)
      (by norm_num) ?_ ?_ ?_ ?_).2 ?_ ?_
    all_goals
      norm_num [mul_pow]
      linarith [sq_nonneg y, sq_nonneg (x - 19 / 4)]

/-- The chart of a leaf seen from its slot. -/
theorem flatYChart_inl_eq (k : Fin 3) (h : ℝ) (ζ : ℂ) :
    flatYChart (Sum.inl k) (h, ζ) = slotPoint k h (26 / 5 - ζ.re) (-ζ.im) := by
  show slotRot k (stdFlip false (h, ζ)) = _
  refine congrArg (slotRot k) ?_
  simp only [stdFlip, Bool.false_eq_true, if_false]
  refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp

/-- The equation of the core in polar coordinates about the hole. -/
theorem leafRadius_sq (z : Circle) :
    leafRadius z ^ 2 = 3 + 2 * (leafRadius z * (z : ℂ).re) := by
  unfold leafRadius
  linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 3 + (z : ℂ).re ^ 2 by positivity)

theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

/-- The bounds on the core in Cartesian coordinates. -/
theorem leafRadius_mul_bounds (z : Circle) :
    -1 ≤ leafRadius z * (z : ℂ).re ∧ (leafRadius z * (z : ℂ).im) ^ 2 ≤ 4 ∧
      leafRadius z * (z : ℂ).re ≤ 3 := by
  have h := re_sq_add_im_sq z
  have e := leafRadius_sq z
  have hsum : (leafRadius z * (z : ℂ).re - 1) ^ 2 + (leafRadius z * (z : ℂ).im) ^ 2 = 4 := by
    linear_combination leafRadius z ^ 2 * h + e
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- **The cores of the leaves lie inside the placed handlebody.** -/
theorem flatYChart_leafCoreMap_mem_interior (k : Fin 3) (z : Circle) :
    flatYChart (Sum.inl k) (leafCoreMap z) ∈
      handlebodyPlacement '' interior (standardHandlebody 3) := by
  obtain ⟨h1, h2, -⟩ := leafRadius_mul_bounds z
  have e := leafRadius_sq z
  have h := re_sq_add_im_sq z
  show flatYChart (Sum.inl k) (0, (leafRadius z : ℂ) * z) ∈ _
  rw [flatYChart_inl_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  refine slotPoint_mem_ring k (by norm_num) (by linarith [(leafRadius_mul_bounds z).2.2])
    (fun _ => by nlinarith) fun hx => ?_
  have : (26 / 5 - leafRadius z * (z : ℂ).re - 19 / 4) ^ 2 + (-(leafRadius z * (z : ℂ).im)) ^ 2 =
      (81 / 400 : ℝ) + 3 + 11 / 10 * (leafRadius z * (z : ℂ).re) := by
    linear_combination leafRadius z ^ 2 * h + e
  rw [this]
  constructor <;> linarith

/-- The placed handlebody less the cores of the leaves. -/
def placedComplement : Set (ℝ × ℂ) :=
  handlebodyPlacement '' standardHandlebody 3 \
    ⋃ k : Fin 3, range fun z => flatYChart (Sum.inl k) (leafCoreMap z)

/-- A point in front of a slot is on a core only if it is on that of the slot. -/
theorem slotPoint_mem_placedComplement {k : Fin 3} {h x y : ℝ}
    (hm : slotPoint k h x y ∈ handlebodyPlacement '' standardHandlebody 3) (hx : 0 ≤ x)
    (hne : h ≠ 0 ∨ (x - 21 / 5) ^ 2 + y ^ 2 ≠ 4) :
    slotPoint k h x y ∈ placedComplement := by
  refine ⟨hm, fun hmem => ?_⟩
  obtain ⟨j, z, e⟩ := mem_iUnion.1 hmem
  set ζ : ℂ := 26 / 5 - (leafRadius z : ℂ) * z with hζdef
  have hζ : (ζ.re - 21 / 5) ^ 2 + ζ.im ^ 2 = 4 := by
    simp [ζ]
    linear_combination leafRadius z ^ 2 * re_sq_add_im_sq z + leafRadius_sq z
  replace e : slotRot j (0, ζ) = slotPoint k h x y := by
    simpa [leafCoreMap, flatYChart, stdFlip, ζ] using e
  simp only [slotPoint, slotRot, Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  obtain ⟨l, rfl⟩ : ∃ l, j = k + l := ⟨j - k, by abel⟩
  rw [slotDir_add, mul_assoc] at e
  have e' : slotDir l * ζ = (x : ℂ) + (y : ℂ) * Complex.I :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (slotDir_mul_conj k)) e
  have hre : (slotDir l * ζ).re = x := by simp [e']
  have him : (slotDir l * ζ).im = y := by simp [e']
  have hs : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases l <;> simp [slotDir_eq_cases] at hre him
  · rw [hre, him] at hζ
    simp [hζ] at hne
  all_goals nlinarith [sq_nonneg (√3 * (ζ.re - 21 / 5) - ζ.im),
    sq_nonneg (√3 * (ζ.re - 21 / 5) + ζ.im)]

theorem flatYChart_leafMeridianMap_mem (k : Fin 3) (z : Circle) :
    flatYChart (Sum.inl k) (leafMeridianMap z) ∈ placedComplement := by
  have h := re_sq_add_im_sq z
  obtain ⟨hr1, hr2⟩ := abs_le.1 (show |(z : ℂ).re| ≤ 1 from
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))
  have hi : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe z)
  show flatYChart (Sum.inl k) ((z : ℂ).im / 50, ((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ)) ∈ _
  rw [flatYChart_inl_eq, Complex.ofReal_re, Complex.ofReal_im, neg_zero]
  refine slotPoint_mem_placedComplement (image_mono interior_subset (slotPoint_mem_ring k
    (by rw [abs_div]; norm_num; linarith) (by linarith) (fun _ => by norm_num) fun _ => ?_))
    (by linarith) ?_
  · constructor <;> nlinarith
  · refine or_iff_not_imp_left.2 fun h0 => ?_
    have : (z : ℂ).im = 0 := by simpa using h0
    rw [this] at h
    intro h4
    nlinarith

theorem flatYChart_leafParallelMap_mem (k : Fin 3) (z : Circle) :
    flatYChart (Sum.inl k) (leafParallelMap z) ∈ placedComplement := by
  obtain ⟨h1, h2, h3⟩ := leafRadius_mul_bounds z
  have h := re_sq_add_im_sq z
  have e := leafRadius_sq z
  show flatYChart (Sum.inl k) (0, ((101 / 100 * leafRadius z : ℝ) : ℂ) * z) ∈ _
  rw [flatYChart_inl_eq]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero]
  refine slotPoint_mem_placedComplement (image_mono interior_subset (slotPoint_mem_ring k
    (by norm_num) (by linarith) (fun _ => by nlinarith) fun hx => ?_)) (by linarith) (Or.inr ?_)
  · constructor <;> nlinarith
  · intro h4
    nlinarith

/-- Loops joined by a family of loops in the complement of the cores have the same class. -/
theorem circleClass_eq_of_placedFamily (H : ℝ → Circle → ℝ × ℂ)
    (hc : Continuous fun p : unitInterval × Circle => H p.1 p.2)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, H s z ∈ placedComplement)
    (γ γ' : C(Circle, placedComplement)) (h0 : ∀ z, H 0 z = γ z) (h1 : ∀ z, H 1 z = γ' z) :
    circleClass γ = circleClass γ' :=
  LinearMap.congr_fun (firstHomologyMap_eq_of_homotopic
    ⟨{ toFun := fun p => ⟨H p.1 p.2, hm _ p.1.2 _⟩
       continuous_toFun := hc.subtype_mk _
       map_zero_left := fun z => Subtype.ext (h0 z)
       map_one_left := fun z => Subtype.ext (h1 z) }⟩) _

/-- The turned inverse of the circle reverses the class of a circle. -/
theorem circleClass_comp_turnInv {X : Type} [TopologicalSpace X] (L : C(Circle, X)) :
    circleClass (L.comp ⟨fun z => Circle.exp (-(π / 2)) * z⁻¹, by fun_prop⟩) = -circleClass L := by
  rw [← circleClass_comp_inv]
  exact LinearMap.congr_fun (firstHomologyMap_eq_of_homotopic
    ⟨{ toFun := fun p => L (Circle.exp (-(π / 2) * (1 - (p.1 : ℝ))) * p.2⁻¹)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩) _

/-- The meridian of the handle over a slot is pushed along to that of the leaf off the cores. -/
theorem meridianFamily_mem (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    slotPoint k ((1 - s) * (5 / 2 * (z : ℂ).im) + s * ((z : ℂ).im / 50))
      ((1 - s) * (19 / 4 + 100 / 17 * (1 / 4 + (z : ℂ).re / 12)) +
        s * (31 / 5 + (z : ℂ).re / 50)) 0 ∈ placedComplement := by
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have hz := re_sq_add_im_sq z
  set a := (z : ℂ).re
  set b := (z : ℂ).im
  set w := (1 - s) * (1 / 4 + a / 12) + s * ((29 / 20 + a / 50) * (17 / 100)) with hw
  have hx : (1 - s) * (19 / 4 + 100 / 17 * (1 / 4 + a / 12)) + s * (31 / 5 + a / 50) =
      19 / 4 + 100 / 17 * w := by rw [hw]; ring
  rw [hx]
  have hw0 : 0 ≤ w :=
    add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg s0 (by linarith))
  refine slotPoint_mem_placedComplement ?_ (by linarith) ?_
  · refine (slotPoint_mem_window k (lo := w) (hi := w) (by linarith) hw0
      (by ring_nf; exact le_rfl) (by ring_nf; exact le_rfl) ?_ ?_).1 <;>
    · rw [hw]
      nlinarith [mul_nonneg s0 (sub_nonneg.2 s1), mul_nonneg (mul_nonneg s0 (sub_nonneg.2 s1))
          (sub_nonneg.2 h2),
        mul_nonneg (mul_nonneg s0 (sub_nonneg.2 s1)) (show 0 ≤ a + 1 by linarith),
        mul_nonneg (mul_nonneg s0 s0) (sub_nonneg.2 h2)]
  · rw [← hx]
    by_cases hb : b = 0
    · refine Or.inr fun h4 => ?_
      have ha : a = 1 ∨ a = -1 := by
        rw [hb] at hz
        exact sq_eq_one_iff.1 (by linarith)
      rcases ha with ha | ha <;> rw [ha] at h4 <;> nlinarith
    · rw [show (1 - s) * (5 / 2 * b) + s * (b / 50) = ((1 - s) * (5 / 2) + s / 50) * b by ring]
      exact Or.inl (mul_ne_zero (by linarith) hb)

/-- The parallel of the handle over a slot is lowered and rounded off the cores. -/
theorem parallelFamily_mem (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    slotPoint k ((1 - s) * (10 * min 0 (z : ℂ).im) - s / 50)
      (19 / 4 + ((1 - s) * (100 / 51) * max 0 (z : ℂ).im + s * (3 / 2) * (z : ℂ).im))
      (((1 - s) * (√3 * (49 / 40)) + s * (3 / 2)) * (z : ℂ).re) ∈ placedComplement := by
  obtain ⟨s0, s1⟩ := hs
  have hre : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
  obtain ⟨u1, u2⟩ := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hl : (17 / 10 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hu : √3 ≤ (17321 / 10000 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hz := re_sq_add_im_sq z
  set a := (z : ℂ).re
  set b := (z : ℂ).im
  set Y := (1 - s) * (√3 * (49 / 40)) + s * (3 / 2) with hYdef
  have hY : 0 ≤ Y :=
    add_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg s0 (by norm_num))
  rcases le_total b 0 with hb | hb
  · rw [max_eq_left hb, min_eq_right hb, mul_zero, zero_add]
    refine slotPoint_mem_placedComplement ?_ (by nlinarith) ?_
    · have hh : |(1 - s) * (10 * b) - s / 50| < 30 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
      have hy : |√3 * (Y * a)| ≤ 147 / 40 := by
        rw [← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hY)]
        refine (mul_le_of_le_one_right (by positivity) hre).trans ?_
        rw [hYdef]
        nlinarith
      rcases (show s * (3 / 2) * b ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hb).lt_or_eq with hlt | heq
      · exact image_mono interior_subset
          (slotPoint_mem_box k hh ⟨by nlinarith, by linarith⟩ hy)
      · rw [heq, add_zero]
        exact slotPoint_mem_foot k hh.le hy
    · rcases eq_or_lt_of_le (show (1 - s) * (10 * b) - s / 50 ≤ 0 by nlinarith) with e | e
      · obtain rfl : s = 0 := by nlinarith
        have hb0 : b = 0 := by linarith
        refine Or.inr fun h4 => ?_
        rw [hYdef, hb0] at h4
        rw [hb0] at hz
        nlinarith
      · exact Or.inl e.ne
  · rw [max_eq_right hb, min_eq_left hb, mul_zero, mul_zero, zero_sub]
    set C := (1 - s) / 3 + s * (51 / 200) with hCdef
    set B := (1 - s) / 3 + s * (47 / 200) with hBdef
    have hx : (19 / 4 + ((1 - s) * (100 / 51) * b + s * (3 / 2) * b) - 19 / 4) * (17 / 100) =
        C * b := by rw [hCdef]; ring
    have hB : 0 ≤ B := by rw [hBdef]; linarith
    have hC : 0 ≤ C := by rw [hCdef]; linarith
    have hBY : √3 * (147 / 40) * B ≤ Y := by rw [hBdef, hYdef]; nlinarith
    have hYC : Y ≤ √3 * (147 / 40) * C := by rw [hCdef, hYdef]; nlinarith
    refine slotPoint_mem_placedComplement ?_ (by nlinarith) ?_
    · have hK : (0 : ℝ) < 3 * (147 / 40) ^ 2 := by norm_num
      refine (slotPoint_mem_window k (lo := B) (hi := C) (by nlinarith) hC ?_ ?_ ?_ ?_).1
      · have e1 : 3 * (147 / 40) ^ 2 * B ^ 2 ≤ Y ^ 2 := by
          calc 3 * (147 / 40) ^ 2 * B ^ 2 = (√3 * (147 / 40) * B) ^ 2 := by
                linear_combination -((147 / 40) ^ 2 * B ^ 2) * h3
            _ ≤ Y ^ 2 := pow_le_pow_left₀ (by positivity) hBY 2
        have e2 : B ^ 2 * a ^ 2 ≤ (Y * a) ^ 2 / (3 * (147 / 40) ^ 2) := by
          rw [le_div_iff₀ hK, mul_pow]
          linarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg a)]
        have e3 : B ^ 2 * b ^ 2 ≤ C ^ 2 * b ^ 2 := by
          refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB ?_ 2) (sq_nonneg b)
          rw [hBdef, hCdef]
          linarith
        rw [hx, show B ^ 2 = B ^ 2 * a ^ 2 + B ^ 2 * b ^ 2 by linear_combination -(B ^ 2) * hz,
          mul_pow C b]
        linarith
      · have e1 : Y ^ 2 ≤ 3 * (147 / 40) ^ 2 * C ^ 2 := by
          calc Y ^ 2 ≤ (√3 * (147 / 40) * C) ^ 2 := pow_le_pow_left₀ hY hYC 2
            _ = 3 * (147 / 40) ^ 2 * C ^ 2 := by
                linear_combination ((147 / 40) ^ 2 * C ^ 2) * h3
        have e2 : (Y * a) ^ 2 / (3 * (147 / 40) ^ 2) ≤ C ^ 2 * a ^ 2 := by
          rw [div_le_iff₀ hK, mul_pow]
          linarith [mul_le_mul_of_nonneg_right e1 (sq_nonneg a)]
        rw [hx, show C ^ 2 = C ^ 2 * a ^ 2 + C ^ 2 * b ^ 2 by linear_combination -(C ^ 2) * hz,
          mul_pow C b]
        linarith
      all_goals
        simp only [hBdef, hCdef]
        nlinarith [mul_nonneg s0 (sub_nonneg.2 s1)]
    · rcases s0.lt_or_eq with hs0 | rfl
      · exact Or.inl (by linarith)
      · refine Or.inr fun h4 => ?_
        rw [hYdef] at h4
        nlinarith [mul_nonneg hb (sub_nonneg.2 u2)]

/-- The rounded parallel of a handle is moved to the parallel of the leaf off the cores. -/
theorem roundFamily_mem (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z : Circle) :
    slotPoint k (-(1 - s) / 50)
      (19 / 4 + 9 / 20 * s - ((1 - s) * (3 / 2) + s * (101 / 100 * leafRadius z)) * (z : ℂ).re)
      (-(((1 - s) * (3 / 2) + s * (101 / 100 * leafRadius z)) * (z : ℂ).im)) ∈
        placedComplement := by
  obtain ⟨s0, s1⟩ := hs
  obtain ⟨b1, b2, b3⟩ := leafRadius_mul_bounds z
  obtain ⟨r1, r3⟩ := leafRadius_mem z
  obtain ⟨h1, h2⟩ := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  obtain ⟨u1, u2⟩ := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have hz := re_sq_add_im_sq z
  have e := leafRadius_sq z
  set a := (z : ℂ).re
  set b := (z : ℂ).im
  set R := leafRadius z
  set M := (1 - s) * (3 / 2) + s * (101 / 100 * R) with hM
  have hMa : M * a = (1 - s) * (3 / 2) * a + s * (101 / 100) * (R * a) := by rw [hM]; ring
  have hMb : M * b = (1 - s) * (3 / 2) * b + s * (101 / 100) * (R * b) := by rw [hM]; ring
  have hs1' : 0 ≤ 1 - s := by linarith
  have hx2 : 2 ≤ 19 / 4 + 9 / 20 * s - M * a := by
    rw [hMa]
    linarith [mul_le_mul_of_nonneg_left h2 hs1', mul_le_mul_of_nonneg_left b3 s0]
  refine slotPoint_mem_placedComplement (image_mono interior_subset
    (slotPoint_mem_ring k (abs_le.2 ⟨by linarith, by linarith⟩) hx2 (fun _ => ?_)
      fun hx => ⟨?_, ?_⟩)) (by linarith) ?_
  · obtain ⟨c1, c2⟩ := abs_le.1 (abs_le_of_sq_le_sq (by linarith : (R * b) ^ 2 ≤ 2 ^ 2) zero_le_two)
    have : |M * b| ≤ 21 / 10 := by
      rw [hMb, abs_le]
      constructor <;>
        linarith [mul_le_mul_of_nonneg_left u2 hs1', mul_le_mul_of_nonneg_left u1 hs1',
          mul_le_mul_of_nonneg_left c1 s0, mul_le_mul_of_nonneg_left c2 s0]
    rw [neg_sq, ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) this 2).trans (by norm_num)
  · have hd : (19 / 4 + 9 / 20 * s - M * a - 19 / 4) ^ 2 + (-(M * b)) ^ 2 =
        9 / 4 * (1 - s) ^ 2 + 3 * (1 - s) * s * (101 / 100 * R - 9 / 20 * a) +
          s ^ 2 * (32628 / 10000 + 11312 / 10000 * (R * a)) := by
      rw [hM]
      linear_combination ((1 - s) * (3 / 2) + s * (101 / 100 * R)) ^ 2 * hz +
        s ^ 2 * (10201 / 10000 : ℝ) * e
    rw [hd]
    linarith [mul_le_mul_of_nonneg_left (show (14 / 25 : ℝ) ≤ 101 / 100 * R - 9 / 20 * a by
        linarith) (mul_nonneg (mul_nonneg zero_le_three hs1') s0),
      mul_le_mul_of_nonneg_left (show (2131 / 1000 : ℝ) ≤ 32628 / 10000 + 11312 / 10000 * (R * a) by
        linarith) (sq_nonneg s), sq_nonneg (s - 13 / 25)]
  · have hd : (19 / 4 + 9 / 20 * s - M * a - 19 / 4) ^ 2 + (-(M * b)) ^ 2 =
        9 / 4 * (1 - s) + s * (32628 / 10000 + 11312 / 10000 * (R * a)) - (1 - s) * s *
          ((9 / 20 - 101 / 100 * (R * a) + 3 / 2 * a) ^ 2 +
            ((101 / 100 * R - 3 / 2) * b) ^ 2) := by
      rw [hM]
      linear_combination
        (9 / 4 * (1 - s) + s * (10201 / 10000) * R ^ 2) * hz + s * (10201 / 10000 : ℝ) * e
    rw [hd]
    have hp : 0 ≤ (1 - s) * s *
        ((9 / 20 - 101 / 100 * (R * a) + 3 / 2 * a) ^ 2 + ((101 / 100 * R - 3 / 2) * b) ^ 2) := by
      positivity
    rw [hMa] at hx
    have : s * (R * a) ≤ 9 / 20 * s := by
      rcases le_total a 0 with ha | ha
      · exact (mul_nonpos_of_nonneg_of_nonpos s0
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) ha)).trans (by linarith)
      · linarith [mul_nonneg (mul_nonneg hs1' (by norm_num : (0 : ℝ) ≤ 3 / 2)) ha,
          mul_nonneg s0 (mul_nonneg (by linarith : 0 ≤ R) ha)]
    linarith
  · rcases s1.lt_or_eq with hlt | rfl
    · exact Or.inl (ne_of_lt (by linarith))
    · refine Or.inr fun h4 => ?_
      have : (19 / 4 + 9 / 20 * 1 - M * a - 21 / 5) ^ 2 + (-(M * b)) ^ 2 =
          40603 / 10000 + 202 / 10000 * (R * a) := by
        rw [hM]
        linear_combination (101 / 100 * R) ^ 2 * hz + (10201 / 10000 : ℝ) * e
      linarith

/-- **The loops of the handles of the placed surface**, off the cores, are those of the
leaves. -/
theorem exists_placedTop_classes :
    ∃ top : C(standardSurface 3, placedComplement),
      (∀ x, (top x).1 = handlebodyPlacement x) ∧
      ∀ (k : Fin 3) (γm γp : C(Circle, placedComplement)),
        (∀ z, (γm z).1 = flatYChart (Sum.inl k) (leafMeridianMap z)) →
        (∀ z, (γp z).1 = flatYChart (Sum.inl k) (leafParallelMap z)) →
        firstHomologyMap top (loopClassInt (alphaLoop (k + 1))) = circleClass γm ∧
          firstHomologyMap top (loopClassInt (betaLoop (k + 1))) = -circleClass γp := by
  have hsub : ∀ x : standardSurface 3, (x : Space) ∈ standardHandlebody 3 := fun x =>
    standardSurface_subset_standardHandlebody 3 x.2
  have hmem : ∀ x : standardSurface 3, handlebodyPlacement x ∈ placedComplement := by
    refine fun x => ⟨mem_image_of_mem _ (hsub x), fun hx => ?_⟩
    obtain ⟨j, z, e⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hqe⟩ := flatYChart_leafCoreMap_mem_interior j z
    rw [injOn_handlebodyPlacement (interior_subset hq) (hsub x) (hqe.trans e)] at hq
    exact (notMem_interior_standardHandlebody_iff (hsub x)).2
      (mem_modelSurface_cap.2 (Or.inl x.2)) hq
  let top : C(standardSurface 3, placedComplement) :=
    ⟨fun x => ⟨_, hmem x⟩, (continuousOn_handlebodyPlacement.comp_continuous
      continuous_subtype_val hsub).subtype_mk _⟩
  refine ⟨top, fun x => rfl, fun k γm γp hγm hγp => ?_⟩
  have hk := add_one_add_two k
  have hcs := re_sq_add_im_sq
  have hre : ∀ z : Circle, |(z : ℂ).re| ≤ 1 := fun z =>
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z)
  constructor
  · -- the meridian of the handle
    have hm : ∀ z : Circle, handlePoint (k + 1) 0 ((z : ℂ).im / 12) (1 / 4 + (z : ℂ).re / 12) ∈
        standardSurface 3 := fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        meridianPoint] using meridianPoint_mem (k + 1) t
    let p : C(Circle, standardSurface 3) :=
      ⟨fun z => ⟨_, hm z⟩, by unfold handlePoint; fun_prop⟩
    have hp : ∀ t, (p (Circle.exp t) : Space) = meridianPoint (k + 1) t := fun t => by
      simp [p, meridianPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    have hval : ∀ z, (top.comp p z).1 = slotPoint k (5 / 2 * (z : ℂ).im)
        (19 / 4 + 100 / 17 * (1 / 4 + (z : ℂ).re / 12)) 0 := fun z => by
      obtain ⟨h1, h2⟩ := abs_le.1 (hre z)
      show handlebodyPlacement (handlePoint (k + 1) 0 ((z : ℂ).im / 12)
        (1 / 4 + (z : ℂ).re / 12)) = _
      have h0 : (0 : ℝ) ≤ 1 / 4 + (z : ℂ).re / 12 := by linarith
      rw [handlebodyPlacement_of_core (i := k + 1) (by simpa [handlePoint] using h0) ?_,
        windowPoint, handleCoord_handlePoint, hk, slotRot_windowPlane]
      · simp [handlePoint]
        ring_nf
      · rw [coreDistSq, handleCoord_handlePoint, sub_self, add_zero]
        simp only [handlePoint, PiLp.toLp_apply, Matrix.cons_val]
        rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq h0]
        nlinarith [hcs z]
    rw [← meridianClass_eq_loopClassInt_alphaLoop, meridianClass,
      ← circleClass_eq_loopHomology p hp, circleClass, ← firstHomologyMap_comp_apply]
    let H : ℝ → Circle → ℝ × ℂ := fun s z =>
      slotPoint k ((1 - s) * (5 / 2 * (z : ℂ).im) + s * ((z : ℂ).im / 50))
        ((1 - s) * (19 / 4 + 100 / 17 * (1 / 4 + (z : ℂ).re / 12)) +
          s * (31 / 5 + (z : ℂ).re / 50)) 0
    refine circleClass_eq_of_placedFamily H (by fun_prop)
      (fun s hs' z => meridianFamily_mem k hs' z) _ γm (fun z => ?_) fun z => ?_
    · rw [hval]
      simp [H]
    · rw [hγm]
      show _ = flatYChart (Sum.inl k) ((z : ℂ).im / 50, ((-(1 + (z : ℂ).re / 50) : ℝ) : ℂ))
      rw [flatYChart_inl_eq, Complex.ofReal_re, Complex.ofReal_im]
      simp only [H, sub_self, zero_mul, one_mul, zero_add, neg_zero]
      ring_nf
  · -- the parallel of the handle
    have hm : ∀ z : Circle, handlePoint (k + 1) ((z : ℂ).re / 3) (min 0 ((z : ℂ).im / 3))
        (max 0 ((z : ℂ).im / 3)) ∈ standardSurface 3 := fun z => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        parallelPoint] using parallelPoint_mem (k + 1) t
    let p : C(Circle, standardSurface 3) :=
      ⟨fun z => ⟨_, hm z⟩, by unfold handlePoint; fun_prop⟩
    have hp : ∀ t, (p (Circle.exp t) : Space) = parallelPoint (k + 1) t := fun t => by
      simp [p, parallelPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    have hval : ∀ z, (top.comp p z).1 = slotPoint k (10 * min 0 (z : ℂ).im)
        (19 / 4 + 100 / 51 * max 0 (z : ℂ).im) (√3 * (49 / 40) * (z : ℂ).re) := fun z => by
      obtain ⟨h1, h2⟩ := abs_le.1 (hre z)
      show handlebodyPlacement (handlePoint (k + 1) ((z : ℂ).re / 3) (min 0 ((z : ℂ).im / 3))
        (max 0 ((z : ℂ).im / 3))) = _
      rcases le_total 0 (z : ℂ).im with h | h
      · rw [handlebodyPlacement_of_core (i := k + 1) (by simp [handlePoint]) ?_, windowPoint,
          handleCoord_handlePoint, hk, slotRot_windowPlane, min_eq_left h, max_eq_right h,
          min_eq_left (by positivity), max_eq_right (by positivity)]
        · simp [handlePoint]
          ring_nf
        · rw [coreDistSq, handleCoord_handlePoint, min_eq_left (by positivity),
            max_eq_right (by positivity)]
          have e : ((z : ℂ).re / 3) ^ 2 + ((z : ℂ).im / 3) ^ 2 = (1 / 3) ^ 2 := by
            linear_combination (1 / 9 : ℝ) * hcs z
          simp [handlePoint, e, Real.sqrt_sq]
          norm_num
      · have h' : (z : ℂ).im / 3 ≤ 0 := by linarith
        rw [max_eq_left h', min_eq_right h', max_eq_left h, min_eq_right h,
          handlebodyPlacement_of_nonpos (by simp [handlePoint])]
        have hb := boxPlane_foot (k + 1) (X := (z : ℂ).re / 3) (abs_le.2 ⟨by linarith, by linarith⟩)
        rw [hk] at hb
        refine Prod.ext (by simp [handlePoint, slotPoint, slotRot]; ring) ?_
        have := congrArg Prod.snd
          (slotRot_windowPlane k (10 * (z : ℂ).im) ((z : ℂ).re / 3) 0)
        simp only [slotRot] at this
        rw [← hb] at this
        simp only [handlePoint, PiLp.toLp_apply, Matrix.cons_val]
        convert this using 2 <;> (push_cast; ring_nf)
    rw [← parallelClass_eq_loopClassInt_betaLoop, parallelClass,
      ← circleClass_eq_loopHomology p hp, circleClass, ← firstHomologyMap_comp_apply]
    let H : ℝ → Circle → ℝ × ℂ := fun s z =>
      slotPoint k ((1 - s) * (10 * min 0 (z : ℂ).im) - s / 50)
        (19 / 4 + ((1 - s) * (100 / 51) * max 0 (z : ℂ).im + s * (3 / 2) * (z : ℂ).im))
        (((1 - s) * (√3 * (49 / 40)) + s * (3 / 2)) * (z : ℂ).re)
    have hH : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, H s z ∈ placedComplement := fun s hs' z =>
      parallelFamily_mem k hs' z
    let L : C(Circle, placedComplement) :=
      ⟨fun z => ⟨H 1 z, hH 1 (right_mem_Icc.2 zero_le_one) z⟩, by fun_prop⟩
    refine (circleClass_eq_of_placedFamily H (by fun_prop) hH _ L
      (fun z => by rw [hval]; simp [H]) fun z => rfl).trans (neg_eq_iff_eq_neg.1 ?_)
    rw [← circleClass_comp_turnInv L]
    let H₂ : ℝ → Circle → ℝ × ℂ := fun s z => slotPoint k (-(1 - s) / 50)
      (19 / 4 + 9 / 20 * s - ((1 - s) * (3 / 2) + s * (101 / 100 * leafRadius z)) * (z : ℂ).re)
      (-(((1 - s) * (3 / 2) + s * (101 / 100 * leafRadius z)) * (z : ℂ).im))
    refine circleClass_eq_of_placedFamily H₂ (by simp only [H₂, leafRadius]; fun_prop)
      (fun s hs' z => roundFamily_mem k hs' z) _ γp (fun z => ?_) fun z => ?_
    · have key : ((Circle.exp (-(π / 2)) * z⁻¹ : Circle) : ℂ) =
          -Complex.I * (starRingEnd ℂ) (z : ℂ) := by
        rw [Circle.coe_mul, Circle.coe_exp, Circle.coe_inv_eq_conj, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp
      show _ = H 1 (Circle.exp (-(π / 2)) * z⁻¹)
      simp only [H, H₂, key]
      simp
      ring_nf
    · rw [hγp]
      show _ = flatYChart (Sum.inl k) (0, ((101 / 100 * leafRadius z : ℝ) : ℂ) * z)
      rw [flatYChart_inl_eq]
      simp only [H₂, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring_nf

end FiniteTypeFoundations

end
