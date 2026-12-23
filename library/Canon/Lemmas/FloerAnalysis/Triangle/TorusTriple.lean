/-
Three straight circles on the torus of two angles, with no common point.
-/
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# A triple diagram on the torus

On the torus of two angles `a`, `b` the circles `a = 0`, `b = 0` and `a + b = π` cross each other
pairwise in one point and have no common point.  They cut the torus into two triangles and a
hexagon.  The function `domain` takes the values `1`, `0`, `-1` on the first triangle, the
hexagon and the second triangle.

## Main results

* `FloerAnalysis.TorusTriple.curve`: the three circles.
* `FloerAnalysis.TorusTriple.isPeriodicDomain_domain`: for each of the circles against the
  other two, `domain` plus a constant has a boundary without end points.
* `FloerAnalysis.TorusTriple.crossing_relation`: a function with this property takes on the two
  triangles values whose sum is twice its value on the hexagon.
-/

noncomputable section

namespace FloerAnalysis

namespace TorusTriple

open Set Metric HeegaardFloer Manifold3
open scoped Manifold ContDiff Real Topology

/-- The three affine forms in the two angles whose zeros modulo `2π` are the three circles. -/
def form : Fin 3 → ℂ → ℝ :=
  ![Complex.re, Complex.im, fun z => z.re + z.im - π]

/-- The signs with which the three forms enter `domain`. -/
def weight : Fin 3 → ℤ := ![1, 1, -1]

/-- The circles `a = 0`, `b = 0` and `a + b = π`. -/
def curve : Fin 3 → Circle → AngleTorus :=
  ![fun u => AngleTorus.mk 1 u, fun u => AngleTorus.mk u 1,
    fun u => AngleTorus.mk u (Circle.exp π * u⁻¹)]

/-- The integer part of a real number in units of `2π`. -/
def turns (t : ℝ) : ℤ := ⌊t / (2 * π)⌋

/-- The weighted number of turns of the forms at a point of the plane. -/
def planeDomain (z : ℂ) : ℤ := ∑ j, weight j * turns (form j z)

/-- A point of the plane over a point of the torus. -/
def lift (p : AngleTorus) : ℂ := ⟨(p.1 : ℂ).arg, (p.2 : ℂ).arg⟩

/-- The domain with values `1`, `0`, `-1` on the first triangle, the hexagon and the second
triangle. -/
def domain (p : AngleTorus) : ℤ := planeDomain (lift p)

/-- The chosen point of the plane projects to the given point. -/
theorem proj_lift (p : AngleTorus) : AngleTorus.proj (lift p) = p := by
  simp only [AngleTorus.proj, lift, Circle.exp_arg, AngleTorus.mk]
  rfl

/-- Adding a whole number of full turns raises the integer part by this number. -/
theorem turns_add (t : ℝ) (k : ℤ) : turns (t + k * (2 * π)) = turns t + k := by
  have h : (t + k * (2 * π)) / (2 * π) = t / (2 * π) + k := by
    field_simp
  rw [turns, h, Int.floor_add_intCast]
  rfl

/-- The value of the plane function does not depend on the point over the point of the torus. -/
theorem planeDomain_eq_domain (z : ℂ) : planeDomain z = domain (AngleTorus.proj z) := by
  set w := lift (AngleTorus.proj z) with hw
  have h := (proj_lift (AngleTorus.proj z)).symm
  rw [← hw] at h
  have h1 : Circle.exp z.re = Circle.exp w.re := congrArg Prod.fst h
  have h2 : Circle.exp z.im = Circle.exp w.im := congrArg Prod.snd h
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h1
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 h2
  show planeDomain z = planeDomain w
  have hs : z.re + z.im - π = w.re + w.im - π + ((k + l : ℤ) : ℝ) * (2 * π) := by
    push_cast; linarith
  simp only [planeDomain, Fin.sum_univ_three, form, weight, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [hs, hk, hl, turns_add, turns_add, turns_add]
  ring

/-- A point of the plane lies over the `j`-th circle exactly when the `j`-th form is a whole
number of turns there. -/
theorem proj_mem_range_curve (z : ℂ) (j : Fin 3) :
    AngleTorus.proj z ∈ range (curve j) ↔ Circle.exp (form j z) = 1 := by
  fin_cases j
  · refine ⟨?_, fun h => ⟨Circle.exp z.im, ?_⟩⟩
    · rintro ⟨u, hu⟩
      exact (congrArg Prod.fst hu).symm
    · exact Prod.ext h.symm rfl
  · refine ⟨?_, fun h => ⟨Circle.exp z.re, ?_⟩⟩
    · rintro ⟨u, hu⟩
      exact (congrArg Prod.snd hu).symm
    · exact Prod.ext rfl h.symm
  · have key : Circle.exp (z.re + z.im - π) = 1 ↔
        Circle.exp π * (Circle.exp z.re)⁻¹ = Circle.exp z.im := by
      rw [Circle.exp_sub, Circle.exp_add, div_eq_one, mul_inv_eq_iff_eq_mul, mul_comm, eq_comm]
    refine ⟨?_, fun h => ⟨Circle.exp z.re, ?_⟩⟩
    · rintro ⟨u, hu⟩
      have h1 : u = Circle.exp z.re := congrArg Prod.fst hu
      have h2 : Circle.exp π * u⁻¹ = Circle.exp z.im := congrArg Prod.snd hu
      exact key.2 (h1 ▸ h2)
    · exact Prod.ext rfl (key.1 h)

/-- The three forms are continuous. -/
theorem continuous_form (j : Fin 3) : Continuous (form j) := by
  fin_cases j
  · exact Complex.continuous_re
  · exact Complex.continuous_im
  · exact (Complex.continuous_re.add Complex.continuous_im).sub continuous_const

/-- On a connected set on which a continuous function is never a whole number of turns, its
integer part in turns is constant. -/
theorem turns_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsPreconnected K) {f : X → ℝ} (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, Circle.exp (f x) ≠ 1) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    turns (f x) = turns (f y) := by
  have key : ∀ x ∈ K, ∀ y ∈ K, ¬ turns (f x) < turns (f y) := by
    intro x hx y hy hlt
    have hπ : (0 : ℝ) < 2 * π := by positivity
    have h1 : f x ≤ turns (f y) * (2 * π) := by
      have h2 := Int.lt_floor_add_one (f x / (2 * π))
      have h3 : ((turns (f x) + 1 : ℤ) : ℝ) ≤ turns (f y) := by exact_mod_cast hlt
      push_cast at h3
      rw [div_lt_iff₀ hπ] at h2
      exact h2.le.trans (mul_le_mul_of_nonneg_right h3 hπ.le)
    have h2 : (turns (f y) : ℝ) * (2 * π) ≤ f y := by
      rw [← le_div_iff₀ hπ]
      exact Int.floor_le _
    obtain ⟨z, hz, hzv⟩ := hK.intermediate_value hx hy hf ⟨h1, h2⟩
    exact h z hz (Circle.exp_eq_one.2 ⟨turns (f y), hzv⟩)
  exact le_antisymm (not_lt.1 (key y hy x hx)) (not_lt.1 (key x hx y hy))

/-- The union of the circles other than the `i`-th. -/
def others (i : Fin 3) : Set AngleTorus := ⋃ j ∈ {j : Fin 3 | j ≠ i}, range (curve j)

/-- A circle and the other two are all three circles. -/
theorem range_union_others (i : Fin 3) :
    range (curve i) ∪ others i = ⋃ j, range (curve j) := by
  ext p
  simp only [others, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro (h | ⟨j, -, h⟩) <;> exact ⟨_, h⟩
  · rintro ⟨j, h⟩
    by_cases hj : j = i
    · exact Or.inl (hj ▸ h)
    · exact Or.inr ⟨j, hj, h⟩

/-- The domain is constant on the regions of the three circles. -/
theorem domain_eq_of_mem_region {x y : AngleTorus}
    (hy : y ∈ connectedComponentIn (⋃ j, range (curve j))ᶜ x) : domain y = domain x := by
  set U := (⋃ j, range (curve j))ᶜ with hU
  set W := connectedComponentIn U x with hW
  have hxU : x ∈ U := by
    by_contra h
    rw [hW, connectedComponentIn_eq_empty h] at hy
    exact hy
  have hc : ContinuousOn domain W := by
    intro p hp
    have hpU : p ∈ U := connectedComponentIn_subset _ _ hp
    set C := AngleTorus.chart p
    set c₀ : ℂ := ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I with hc₀
    have hps : p ∈ C.source := _root_.mem_chart_source ℂ p
    have hL : ContinuousAt (fun q => C q + c₀) p :=
      (C.continuousAt hps).add continuousAt_const
    have hproj : ∀ q ∈ C.source, AngleTorus.proj (C q + c₀) = q := fun q hq => by
      rw [← AngleTorus.chart_symm_eq_proj, C.left_inv hq]
    have hev : ∀ᶠ q in 𝓝 p, ∀ j, turns (form j (C q + c₀)) = turns (form j (C p + c₀)) := by
      rw [Filter.eventually_all]
      intro j
      have hne : Circle.exp (form j (C p + c₀)) ≠ 1 := fun h => hpU (mem_iUnion.2
        ⟨j, by rw [← hproj p hps]; exact (proj_mem_range_curve _ j).2 h⟩)
      have hnz : ∀ n : ℤ, form j (C p + c₀) ≠ n * (2 * π) := fun n hn =>
        hne (Circle.exp_eq_one.2 ⟨n, hn⟩)
      set t := form j (C p + c₀) with ht
      have hπ : (0 : ℝ) < 2 * π := by positivity
      have hlo : (turns t : ℝ) * (2 * π) < t :=
        lt_of_le_of_ne ((le_div_iff₀ hπ).1 (Int.floor_le _)) (Ne.symm (hnz _))
      have hhi : t < ((turns t : ℝ) + 1) * (2 * π) :=
        (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one _)
      filter_upwards [((continuous_form j).continuousAt.comp hL).eventually_mem
        (Ioo_mem_nhds hlo hhi)] with q hq
      refine Int.floor_eq_iff.2 ⟨(le_div_iff₀ hπ).2 hq.1.le, ?_⟩
      exact (div_lt_iff₀ hπ).2 hq.2
    have : ∀ᶠ q in 𝓝 p, domain q = domain p := by
      filter_upwards [hev, C.open_source.mem_nhds hps] with q hq hqs
      have hd : domain q = planeDomain (C q + c₀) := by rw [planeDomain_eq_domain, hproj q hqs]
      have hd' : domain p = planeDomain (C p + c₀) := by rw [planeDomain_eq_domain, hproj p hps]
      simp only [hd, hd', planeDomain, hq]
    exact (continuousAt_const.congr (this.mono fun q hq => hq.symm)).continuousWithinAt
  exact isPreconnected_connectedComponentIn.constant hc hy (mem_connectedComponentIn hxU)

/-- A continuous lift to the plane of the inverse of a chart of the torus on the unit disc. -/
theorem exists_lift {c : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ}
    (hc : c.target = ball 0 1) :
    ∃ L : C(ball (0 : ℂ) 1, ℂ),
      ∀ z : ball (0 : ℂ) 1, AngleTorus.proj (L z) = (c.symm z : AngleTorus) := by
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
  have hs : Continuous fun z : ball (0 : ℂ) 1 => ((c.symm z : (univ : Set AngleTorus)) : AngleTorus) :=
    continuous_subtype_val.comp (c.continuousOn_symm.comp_continuous continuous_subtype_val
      fun z => hc.symm ▸ z.2)
  let f₁ : C(ball (0 : ℂ) 1, Circle) := ⟨_, AngleTorus.continuous_fst.comp hs⟩
  let f₂ : C(ball (0 : ℂ) 1, Circle) := ⟨_, AngleTorus.continuous_snd.comp hs⟩
  set z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
  obtain ⟨F₁, ⟨-, h₁⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₁ z₀
    ((f₁ z₀ : ℂ).arg) (Circle.exp_arg _)
  obtain ⟨F₂, ⟨-, h₂⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f₂ z₀
    ((f₂ z₀ : ℂ).arg) (Circle.exp_arg _)
  refine ⟨⟨fun z => (F₁ z : ℂ) + (F₂ z : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp F₁.continuous).add
      ((Complex.continuous_ofReal.comp F₂.continuous).mul continuous_const)⟩, fun z => ?_⟩
  rw [ContinuousMap.coe_mk, AngleTorus.proj_ofReal_add]
  exact Prod.ext (congrFun h₁ z) (congrFun h₂ z)

/-- For each circle against the other two, the domain raised by a constant has a boundary
without end points and avoids the points where it vanishes. -/
theorem isPeriodicDomain_domain (i : Fin 3) (m : ℤ) {b : Set AngleTorus}
    (hb : ∀ y ∈ b, domain y + m = 0) :
    IsPeriodicDomain univ (range (curve i)) (others i) b fun p => domain p + m := by
  refine ⟨fun x _ y hy => ?_, hb, fun p _ c hc q hq => ?_⟩
  · rw [range_union_others, ← compl_eq_univ_sdiff] at hy
    simp only [domain_eq_of_mem_region hy]
  · obtain ⟨L, hL⟩ := exists_lift hc.target_eq
    choose z hz hzq using hq
    have hn : ∀ j, ‖z j‖ < 1 := fun j => (hz j).1
    let w : ZMod 4 → ball (0 : ℂ) 1 := fun j => ⟨z j, mem_ball_zero_iff.2 (hn j)⟩
    have hq' : ∀ j, domain (q j) = planeDomain (L (w j)) := fun j => by
      rw [planeDomain_eq_domain, hL, ← hzq j]
    have half : ∀ (K : Set ℂ) (l : Fin 3), Convex ℝ K →
        (∀ t ∈ K, t ∈ ball (0 : ℂ) 1 → (c.symm t : AngleTorus) ∉ range (curve l)) →
        ∀ a a' : ball (0 : ℂ) 1, (a : ℂ) ∈ K → (a' : ℂ) ∈ K →
        turns (form l (L a)) = turns (form l (L a')) := by
      intro K l hK hl a a' ha ha'
      refine turns_eq_of_isPreconnected (K := Subtype.val ⁻¹' K) ?_
        (((continuous_form l).comp L.continuous).continuousOn) (fun t ht h => ?_) ha ha'
      · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
        exact ((convex_ball _ _).inter hK).isPreconnected
      · exact hl t ht t.2 (hL t ▸ (proj_mem_range_curve _ l).2 h)
    obtain ⟨-, a0, b0⟩ := (mem_sector_zero_iff _).1 (hz 0)
    obtain ⟨-, a1, b1⟩ := (mem_sector_one_iff _).1 (hz 1)
    obtain ⟨-, a2, b2⟩ := (mem_sector_two_iff _).1 (hz 2)
    obtain ⟨-, a3, b3⟩ := (mem_sector_three_iff _).1 (hz 3)
    have hmem : ∀ l : Fin 3, l ≠ i → range (curve l) ⊆ others i := fun l hl p hp =>
      mem_biUnion (s := {j : Fin 3 | j ≠ i}) hl hp
    have key : ∀ l, turns (form l (L (w 0))) - turns (form l (L (w 1))) +
        turns (form l (L (w 2))) - turns (form l (L (w 3))) = 0 := by
      intro l
      by_cases hl : l = i
      · subst hl
        have e1 := half {t | 0 < t.im} l (convex_halfSpace_im_gt 0) (fun t ht htb h =>
          (ne_of_gt ht) ((hc.mem_lower_iff htb).1 h)) (w 0) (w 1) b0 b1
        have e2 := half {t | t.im < 0} l (convex_halfSpace_im_lt 0) (fun t ht htb h =>
          (ne_of_lt ht) ((hc.mem_lower_iff htb).1 h)) (w 2) (w 3) b2 b3
        omega
      · have e1 := half {t | 0 < t.re} l (convex_halfSpace_re_gt 0) (fun t ht htb h =>
          (ne_of_gt ht) ((hc.mem_upper_iff htb).1 (hmem l hl h))) (w 0) (w 3) a0 a3
        have e2 := half {t | t.re < 0} l (convex_halfSpace_re_lt 0) (fun t ht htb h =>
          (ne_of_lt ht) ((hc.mem_upper_iff htb).1 (hmem l hl h))) (w 1) (w 2) a1 a2
        omega
    rw [sum_neg_one_pow_mul_quarter fun j => domain (q j) + m]
    simp only [hq', planeDomain, Fin.sum_univ_three]
    linear_combination weight 0 * key 0 + weight 1 * key 1 + weight 2 * key 2

/-- The first triangle, the hexagon and the second triangle: their parts of the square of the
two angles. -/
def piece : Fin 3 → Set ℂ :=
  ![{z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < π},
    {z | 0 < z.re ∧ z.re < 2 * π ∧ 0 < z.im ∧ z.im < 2 * π ∧ π < z.re + z.im ∧
      z.re + z.im < 3 * π},
    {z | z.re < 2 * π ∧ z.im < 2 * π ∧ 3 * π < z.re + z.im}]

/-- The three regions of the torus. -/
def regionSet (r : Fin 3) : Set AngleTorus := AngleTorus.proj '' piece r

/-- The point of the square over a point of the torus, with angles from `0` to `2π`. -/
theorem exists_mem_Ico (u : Circle) : ∃ a ∈ Ico 0 (2 * π), Circle.exp a = u := by
  rcases lt_or_ge (u : ℂ).arg 0 with h | h
  · refine ⟨(u : ℂ).arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg (u : ℂ)], by linarith⟩, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
  · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi (u : ℂ), Real.pi_pos]⟩, Circle.exp_arg u⟩

/-- Every point off the three circles lies in one of the three regions. -/
theorem exists_mem_regionSet {p : AngleTorus} (hp : p ∉ ⋃ j, range (curve j)) :
    ∃ r, p ∈ regionSet r := by
  obtain ⟨a, ⟨ha, ha'⟩, hpa⟩ := exists_mem_Ico p.1
  obtain ⟨b, ⟨hb, hb'⟩, hpb⟩ := exists_mem_Ico p.2
  set z : ℂ := ⟨a, b⟩
  have hz : AngleTorus.proj z = p := Prod.ext hpa hpb
  have hne : ∀ j, ∀ n : ℤ, form j z ≠ n * (2 * π) := fun j n h => hp (mem_iUnion.2
    ⟨j, hz ▸ (proj_mem_range_curve z j).2 (Circle.exp_eq_one.2 ⟨n, h⟩)⟩)
  have ha0 : 0 < a := lt_of_le_of_ne ha fun h => hne 0 0 (by simp [form, z, ← h])
  have hb0 : 0 < b := lt_of_le_of_ne hb fun h => hne 1 0 (by simp [form, z, ← h])
  rcases lt_trichotomy (a + b) π with h | h | h
  · exact ⟨0, z, ⟨ha0, hb0, h⟩, hz⟩
  · exact absurd (by simp [form, z, h]) (hne 2 0)
  rcases lt_trichotomy (a + b) (3 * π) with h' | h' | h'
  · exact ⟨1, z, ⟨ha0, ha', hb0, hb', h, h'⟩, hz⟩
  · refine absurd ?_ (hne 2 1)
    simp only [form, Matrix.cons_val, z, Int.cast_one, one_mul]
    linarith
  · exact ⟨2, z, ⟨ha', hb', h'⟩, hz⟩

/-- The integer part in turns of a number strictly between two consecutive whole numbers of
turns. -/
theorem turns_eq {t : ℝ} (n : ℤ) (h₁ : n * (2 * π) < t) (h₂ : t < (n + 1) * (2 * π)) :
    turns t = n :=
  Int.floor_eq_iff.2 ⟨((le_div_iff₀ (by positivity)).2 h₁.le),
    (div_lt_iff₀ (by positivity)).2 h₂⟩

/-- The values of the domain on the three regions. -/
theorem domain_of_mem_regionSet {r : Fin 3} {p : AngleTorus} (hp : p ∈ regionSet r) :
    domain p = ![1, 0, -1] r := by
  obtain ⟨z, hz, rfl⟩ := hp
  rw [← planeDomain_eq_domain]
  have hπ := Real.pi_pos
  fin_cases r
  · obtain ⟨h1, h2, h3⟩ := hz
    simp only [planeDomain, Fin.sum_univ_three, weight, form, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta]
    rw [turns_eq (t := z.re) 0 (by simpa using h1) (by simp; linarith),
      turns_eq (t := z.im) 0 (by simpa using h2) (by simp; linarith),
      turns_eq (t := z.re + z.im - π) (-1) (by push_cast; linarith) (by push_cast; linarith)]
    norm_num
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
    simp only [planeDomain, Fin.sum_univ_three, weight, form, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one]
    rw [turns_eq (t := z.re) 0 (by simpa using h1) (by simpa using h2),
      turns_eq (t := z.im) 0 (by simpa using h3) (by simpa using h4),
      turns_eq (t := z.re + z.im - π) 0 (by push_cast; linarith) (by push_cast; linarith)]
    norm_num
  · obtain ⟨h1, h2, h3⟩ := hz
    simp only [planeDomain, Fin.sum_univ_three, weight, form, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceFinMk]
    rw [turns_eq (t := z.re) 0 (by push_cast; linarith) (by simpa using h1),
      turns_eq (t := z.im) 0 (by push_cast; linarith) (by simpa using h2),
      turns_eq (t := z.re + z.im - π) 1 (by push_cast; linarith) (by push_cast; linarith)]
    norm_num

/-- The regions do not meet the circles. -/
theorem regionSet_subset (r : Fin 3) : regionSet r ⊆ (⋃ j, range (curve j))ᶜ := by
  rintro _ ⟨z, hz, rfl⟩ hmem
  obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 ((proj_mem_range_curve z j).1 hj)
  have hπ := Real.pi_pos
  have bounds : ∀ {a b : ℤ}, a * (2 * π) < form j z → form j z < b * (2 * π) → b ≤ a + 1 →
      False := by
    intro a b h1 h2 h3
    rw [hn] at h1 h2
    have h1' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℝ) ≤ 2 * π))
    have h2' := Int.cast_lt.1 (lt_of_mul_lt_mul_right h2 (by positivity : (0 : ℝ) ≤ 2 * π))
    omega
  fin_cases r <;> fin_cases j <;>
    simp only [piece, form, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_ofPred_eq] at hz bounds
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := -1) (b := 0) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 0) (b := 1) (by push_cast; linarith) (by push_cast; linarith) le_rfl
  · exact bounds (a := 1) (b := 2) (by push_cast; linarith) (by push_cast; linarith) le_rfl

/-- The regions are connected. -/
theorem isPreconnected_regionSet (r : Fin 3) : IsPreconnected (regionSet r) := by
  have hl : IsLinearMap ℝ fun z : ℂ => z.re + z.im :=
    ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩
  refine IsPreconnected.image (Convex.isPreconnected ?_) _ AngleTorus.continuous_proj.continuousOn
  fin_cases r
  · exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_im_gt 0).inter
      (convex_halfSpace_lt hl π))
  · exact (convex_halfSpace_re_gt 0).inter ((convex_halfSpace_re_lt _).inter
      ((convex_halfSpace_im_gt 0).inter ((convex_halfSpace_im_lt _).inter
        ((convex_halfSpace_gt hl π).inter (convex_halfSpace_lt hl (3 * π))))))
  · exact (convex_halfSpace_re_lt _).inter ((convex_halfSpace_im_lt _).inter
      (convex_halfSpace_gt hl (3 * π)))

/-- A function constant on the regions of the three circles is constant on each of the three
sets. -/
theorem eq_of_mem_regionSet {φ : AngleTorus → ℤ}
    (h : ∀ x ∈ (⋃ j, range (curve j))ᶜ, ∀ y ∈ connectedComponentIn (⋃ j, range (curve j))ᶜ x,
      φ y = φ x) {r : Fin 3} {p p' : AngleTorus} (hp : p ∈ regionSet r) (hp' : p' ∈ regionSet r) :
    φ p' = φ p :=
  h p (regionSet_subset r hp) p'
    ((isPreconnected_regionSet r).subset_connectedComponentIn hp (regionSet_subset r) hp')

/-- The crossing chart at the common point of the first two circles: the two angles on the unit
disc. -/
def cornerChart : OpenPartialHomeomorph (univ : Set AngleTorus) ℂ :=
  (Homeomorph.Set.univ AngleTorus).transOpenPartialHomeomorph
    ((AngleTorus.chart (AngleTorus.mk 1 1)).symm.restrOpen (ball 0 1) isOpen_ball).symm

/-- The inverse of the crossing chart is the projection. -/
theorem cornerChart_symm (z : ℂ) : (cornerChart.symm z : AngleTorus) = AngleTorus.proj z := by
  show (AngleTorus.chart (AngleTorus.mk 1 1)).symm z = _
  rw [AngleTorus.chart_symm_apply]
  show AngleTorus.mk (1 * Circle.exp z.re) (1 * Circle.exp z.im) = _
  rw [one_mul, one_mul]
  rfl

/-- The target of the crossing chart is the unit disc. -/
theorem cornerChart_target : cornerChart.target = ball 0 1 := by
  show ((AngleTorus.chart (AngleTorus.mk 1 1)).symm.restrOpen (ball 0 1) isOpen_ball).source = _
  rw [OpenPartialHomeomorph.restrOpen_source]
  refine inter_eq_right.2 fun z hz => ?_
  have hn := mem_ball_zero_iff.1 hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hn)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hn)
  have hπ := Real.pi_gt_three
  simp only [AngleTorus.chart, AngleTorus.angleChart]
  exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩

/-- Within the unit disc only the first two circles pass, along the two axes. -/
theorem proj_mem_range_curve_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) :
    (AngleTorus.proj z ∈ range (curve 1) ↔ z.im = 0) ∧
      (AngleTorus.proj z ∈ others 1 ↔ z.re = 0) := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt hz)
  have hπ := Real.pi_gt_three
  have small : ∀ t : ℝ, -(2 * π) < t → t < 2 * π → (Circle.exp t = 1 ↔ t = 0) := by
    refine fun t h h' => ⟨fun he => ?_, fun he => by rw [he, Circle.exp_zero]⟩
    obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 he
    have a := Int.cast_lt.1 (lt_of_mul_lt_mul_right (b := ((-1 : ℤ) : ℝ)) (c := (n : ℝ))
      (a := 2 * π) (by push_cast; linarith) (by positivity))
    have b := Int.cast_lt.1 (lt_of_mul_lt_mul_right (b := (n : ℝ)) (c := ((1 : ℤ) : ℝ))
      (a := 2 * π) (by push_cast; linarith) (by positivity))
    obtain rfl : n = 0 := by omega
    simp
  have e2 : ¬ AngleTorus.proj z ∈ range (curve 2) := by
    rw [proj_mem_range_curve, small _ (by simp [form]; linarith) (by simp [form]; linarith)]
    simp [form]
    linarith
  refine ⟨?_, ?_⟩
  · rw [proj_mem_range_curve, small _ (by simp [form]; linarith) (by simp [form]; linarith)]
    simp [form]
  · have e0 : AngleTorus.proj z ∈ range (curve 0) ↔ z.re = 0 := by
      rw [proj_mem_range_curve, small _ (by simp [form]; linarith) (by simp [form]; linarith)]
      simp [form]
    simp only [others, mem_iUnion, mem_ofPred_eq, exists_prop, Fin.exists_fin_succ]
    simp [e0, e2]

/-- The chart of the common point of the first two circles is a crossing chart for the second
circle against the other two. -/
theorem isCrossingChart_cornerChart :
    IsCrossingChart univ (range (curve 1)) (others 1) (AngleTorus.mk 1 1) cornerChart := by
  refine ⟨cornerChart_target, ?_, fun z hz => ?_⟩
  · rw [cornerChart_symm]
    simp [AngleTorus.proj]
  · rw [cornerChart_symm]
    exact proj_mem_range_curve_of_norm_lt (mem_ball_zero_iff.1 hz)

/-- A periodic domain of the second circle against the other two takes on the two triangles
values whose sum is twice its value on the hexagon. -/
theorem crossing_relation {φ : AngleTorus → ℤ} {b : Set AngleTorus}
    (hφ : IsPeriodicDomain univ (range (curve 1)) (others 1) b φ) {p₀ p₁ p₂ : AngleTorus}
    (h₀ : p₀ ∈ regionSet 0) (h₁ : p₁ ∈ regionSet 1) (h₂ : p₂ ∈ regionSet 2) :
    φ p₀ + φ p₂ = 2 * φ p₁ := by
  have hπ := Real.pi_gt_three
  have hconst : ∀ x ∈ (⋃ j, range (curve j))ᶜ,
      ∀ y ∈ connectedComponentIn (⋃ j, range (curve j))ᶜ x, φ y = φ x := fun x hx y hy => by
    refine hφ.1 x ?_ y ?_ <;> rw [range_union_others, ← compl_eq_univ_sdiff] <;> assumption
  let z : ZMod 4 → ℂ :=
    ![⟨1 / 2, 1 / 2⟩, ⟨-(1 / 2), 1 / 2⟩, ⟨-(1 / 2), -(1 / 2)⟩, ⟨1 / 2, -(1 / 2)⟩]
  have r0 : z 0 = ⟨1 / 2, 1 / 2⟩ := rfl
  have r1 : z 1 = ⟨-(1 / 2), 1 / 2⟩ := rfl
  have r2 : z 2 = ⟨-(1 / 2), -(1 / 2)⟩ := rfl
  have r3 : z 3 = ⟨1 / 2, -(1 / 2)⟩ := rfl
  have hz : ∀ j, ‖z j‖ < 1 := fun j => by
    have : ‖z j‖ ^ 2 < 1 := by
      rw [← Complex.normSq_eq_norm_sq]
      fin_cases j <;> norm_num [z, Complex.normSq_apply]
    nlinarith [norm_nonneg (z j)]
  have hq : ∀ j, AngleTorus.proj (z j) ∈ cornerSet cornerChart j := by
    refine fun j => ⟨z j, ?_, cornerChart_symm _⟩
    fin_cases j
    · exact (mem_sector_zero_iff _).2 ⟨hz 0, by norm_num [z], by norm_num [z]⟩
    · exact (mem_sector_one_iff _).2 ⟨hz 1, by norm_num [z], by norm_num [z]⟩
    · exact (mem_sector_two_iff _).2 ⟨hz 2, by norm_num [z], by norm_num [z]⟩
    · exact (mem_sector_three_iff _).2 ⟨hz 3, by norm_num [z], by norm_num [z]⟩
  have h := hφ.2.2 _ ⟨isCrossingChart_cornerChart.mem_lower,
    isCrossingChart_cornerChart.mem_upper⟩ cornerChart isCrossingChart_cornerChart _ hq
  rw [sum_neg_one_pow_mul_quarter fun j => φ (AngleTorus.proj (z j))] at h
  have shift : ∀ (w : ℂ) (k l : ℤ),
      AngleTorus.proj ⟨w.re + k * (2 * π), w.im + l * (2 * π)⟩ = AngleTorus.proj w :=
    fun w k l => Prod.ext (Circle.exp_eq_exp.2 ⟨k, rfl⟩) (Circle.exp_eq_exp.2 ⟨l, rfl⟩)
  have e0 : φ (AngleTorus.proj (z 0)) = φ p₀ := eq_of_mem_regionSet hconst h₀
    ⟨z 0, ⟨by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3]; linarith⟩, rfl⟩
  have e1 : φ (AngleTorus.proj (z 1)) = φ p₁ := eq_of_mem_regionSet hconst h₁
    ⟨_, ⟨by norm_num [r0, r1, r2, r3]; linarith, by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3],
      by norm_num [r0, r1, r2, r3]; linarith, by norm_num [r0, r1, r2, r3]; linarith, by norm_num [r0, r1, r2, r3]; linarith⟩,
      shift _ 1 0⟩
  have e2 : φ (AngleTorus.proj (z 2)) = φ p₂ := eq_of_mem_regionSet hconst h₂
    ⟨_, ⟨by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3]; linarith⟩, shift _ 1 1⟩
  have e3 : φ (AngleTorus.proj (z 3)) = φ p₁ := eq_of_mem_regionSet hconst h₁
    ⟨_, ⟨by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3]; linarith, by norm_num [r0, r1, r2, r3]; linarith,
      by norm_num [r0, r1, r2, r3], by norm_num [r0, r1, r2, r3]; linarith, by norm_num [r0, r1, r2, r3]; linarith⟩,
      shift _ 0 1⟩
  omega

end TorusTriple

end FloerAnalysis
