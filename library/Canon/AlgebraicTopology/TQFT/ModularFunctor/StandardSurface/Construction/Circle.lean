import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Base

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Circle

open Geometry Geometry.SimplicialComplex

/-- The vertex `e j = δ_j` of the standard simplex in `Fin n →₀ ℝ`. -/
abbrev e {n : ℕ} (j : Fin n) : Fin n →₀ ℝ := Finsupp.single j 1

lemma e_injective {n : ℕ} : Function.Injective (e (n := n)) :=
  Finsupp.single_left_injective one_ne_zero

/-- Faces of `∂Δⁿ` are the images of nonempty proper index sets. -/
lemma image_e_mem_stdSimplexBoundary (n : ℕ) (s : Finset (Fin (n + 1))) :
    s.image e ∈ (stdSimplexBoundary n).faces ↔ s.Nonempty ∧ s ≠ Finset.univ :=
  ⟨fun ⟨_, hw, h⟩ => Finset.image_injective e_injective h ▸ hw, fun h => ⟨s, h, rfl⟩⟩

lemma exists_image_e_of_mem_stdSimplexBoundary_two {t : Finset (Fin 3 →₀ ℝ)}
    (ht : t ∈ (stdSimplexBoundary 2).faces) :
    ∃ s : Finset (Fin 3), s.image e = t ∧ s.Nonempty ∧ s ≠ Finset.univ :=
  let ⟨s, hs, h⟩ := ht; ⟨s, h, hs⟩

lemma exists_of_mem_convexHull_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {p q x : E}
    (hx : x ∈ convexHull ℝ ({p, q} : Set E)) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c = 1 ∧ a • p + c • q = x := by
  rw [convexHull_pair] at hx
  exact hx

lemma smul_add_smul_mem_convexHull_pair {E : Type*} [AddCommGroup E] [Module ℝ E] (p q : E)
    {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1) :
    a • p + c • q ∈ convexHull ℝ ({p, q} : Set E) := by
  rw [convexHull_pair]
  exact ⟨a, c, ha, hc, hac, rfl⟩

/-- The normal form of a point of `|∂Δ²|`. -/
def NF (v : Fin 3 →₀ ℝ) : Prop :=
  (∀ k, 0 ≤ v k) ∧ v 0 + v 1 + v 2 = 1 ∧ (v 0 = 0 ∨ v 1 = 0 ∨ v 2 = 0)

lemma mem_pair_face {i j : Fin 3} (hij : ({i, j} : Finset (Fin 3)) ≠ Finset.univ)
    {v : Fin 3 →₀ ℝ} (hv : v = v i • e i + v j • e j) (hi : 0 ≤ v i) (hj : 0 ≤ v j)
    (h1 : v i + v j = 1) : v ∈ (stdSimplexBoundary 2).space := by
  rw [mem_space_iff]
  refine ⟨({i, j} : Finset (Fin 3)).image e,
    (image_e_mem_stdSimplexBoundary 2 _).2 ⟨Finset.insert_nonempty _ _, hij⟩, ?_⟩
  rw [Finset.image_insert, Finset.image_singleton, Finset.coe_insert, Finset.coe_singleton, hv]
  exact smul_add_smul_mem_convexHull_pair _ _ hi hj h1

lemma mem_space_iff_NF (v : Fin 3 →₀ ℝ) : v ∈ (stdSimplexBoundary 2).space ↔ NF v := by
  constructor
  · intro hv
    obtain ⟨t, ht, hx⟩ := mem_space_iff.1 hv
    obtain ⟨s, rfl, -, hs⟩ := exists_image_e_of_mem_stdSimplexBoundary_two ht
    obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
      by_contra h
      push Not at h
      exact hs (Finset.eq_univ_iff_forall.2 h)
    let C : Set (Fin 3 →₀ ℝ) := {w | (∀ k, 0 ≤ w k) ∧ w 0 + w 1 + w 2 = 1 ∧ w k = 0}
    have hC : Convex ℝ C := by
      rintro a ⟨ha0, ha1, ha2⟩ b ⟨hb0, hb1, hb2⟩ θ φ hθ hφ hθφ
      refine ⟨fun j => ?_, ?_, ?_⟩
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        have := ha0 j; have := hb0 j; positivity
      · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        linear_combination θ * ha1 + φ * hb1 + hθφ
      · simp [ha2, hb2]
    have hsub : ((s.image e : Finset _) : Set (Fin 3 →₀ ℝ)) ⊆ C := by
      rw [Finset.coe_image]
      rintro _ ⟨j, hj, rfl⟩
      have hjk : j ≠ k := fun h => hk (h ▸ hj)
      refine ⟨fun i => ?_, ?_, ?_⟩
      · simp only [e, Finsupp.single_apply]; split_ifs <;> norm_num
      · fin_cases j <;> simp [e]
      · simp [e, hjk]
    obtain ⟨h0, h1, h2⟩ := convexHull_min hsub hC hx
    refine ⟨h0, h1, ?_⟩
    fin_cases k
    · exact Or.inl h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h2)
  · rintro ⟨h0, h1, h | h | h⟩
    · refine mem_pair_face (i := 1) (j := 2) (by decide) ?_ (h0 _) (h0 _) (by linarith)
      ext i; fin_cases i <;> simp [e, h]
    · refine mem_pair_face (i := 0) (j := 2) (by decide) ?_ (h0 _) (h0 _) (by linarith)
      ext i; fin_cases i <;> simp [e, h]
    · refine mem_pair_face (i := 0) (j := 1) (by decide) ?_ (h0 _) (h0 _) (by linarith)
      ext i; fin_cases i <;> simp [e, h]

lemma nf (x : stdPLCircle) : NF (x : Fin 3 →₀ ℝ) := (mem_space_iff_NF _).1 x.2

lemma ang_mem (x : stdPLCircle) : ang x ∈ Ico (0 : ℝ) 3 := by
  obtain ⟨h0, h1, h⟩ := nf x
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  unfold ang
  split_ifs with c2 c0
  · exact ⟨a1, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
  · have c1 : (x : Fin 3 →₀ ℝ) 1 = 0 := by tauto
    have : 0 < (x : Fin 3 →₀ ℝ) 2 := lt_of_le_of_ne a2 (Ne.symm c2)
    exact ⟨by linarith, by linarith⟩

/-- the inverse of `ang`, as a vector -/
def ptV (a : ℝ) : Fin 3 →₀ ℝ :=
  if a ≤ 1 then (1 - a) • e 0 + a • e 1
  else if a ≤ 2 then (2 - a) • e 1 + (a - 1) • e 2
  else (3 - a) • e 2 + (a - 2) • e 0

lemma ptV_apply (a : ℝ) (k : Fin 3) : ptV a k =
    if a ≤ 1 then ![1 - a, a, 0] k
    else if a ≤ 2 then ![0, 2 - a, a - 1] k
    else ![a - 2, 0, 3 - a] k := by
  unfold ptV; split_ifs <;> fin_cases k <;> simp [e]

lemma ptV_mem {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 3) : ptV a ∈ (stdSimplexBoundary 2).space := by
  obtain ⟨ha0, ha3⟩ := ha
  rw [mem_space_iff_NF]
  simp only [NF, ptV_apply]
  refine ⟨fun k => ?_, ?_, ?_⟩
  · split_ifs <;> fin_cases k <;> simp <;> linarith
  · split_ifs <;> simp <;> ring
  · split_ifs <;> simp

lemma base_mem : e 0 ∈ (stdSimplexBoundary 2).space := by
  rw [mem_space_iff_NF]
  refine ⟨fun k => ?_, by simp [e], by simp [e]⟩
  fin_cases k <;> simp [e]

/-- the inverse of `ang` on `[0, 3)` (the vertex `e₀` off it) -/
def pt (a : ℝ) : stdPLCircle :=
  if h : a ∈ Ico (0 : ℝ) 3 then ⟨ptV a, ptV_mem h⟩ else ⟨e 0, base_mem⟩

/-- the four points at angles `0, π/2, π, 3π/2` -/
def q (m : Fin 4) : stdPLCircle := pt (3 * ((m : ℕ) : ℝ) / 4)

end Circle

open StandardSurfaceConstruction.Circle

theorem ang_pt {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 3) : ang (pt a) = a := by
  obtain ⟨ha0, ha3⟩ := ha
  simp only [pt, dif_pos (show a ∈ Ico (0 : ℝ) 3 from ⟨ha0, ha3⟩), ang]
  show (if Circle.ptV a 2 = 0 then Circle.ptV a 1 else if Circle.ptV a 0 = 0 then 1 + Circle.ptV a 2
    else 2 + Circle.ptV a 0) = a
  simp only [Circle.ptV_apply]
  split_ifs <;> simp_all <;> linarith

theorem pt_ang (x : stdPLCircle) : pt (ang x) = x := by
  obtain ⟨h0, h1, h⟩ := Circle.nf x
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  simp only [pt, dif_pos (Circle.ang_mem x)]
  apply Subtype.ext
  show Circle.ptV (ang x) = (x : Fin 3 →₀ ℝ)
  ext k
  rw [Circle.ptV_apply]
  unfold ang
  by_cases c2 : (x : Fin 3 →₀ ℝ) 2 = 0
  · rw [if_pos c2, if_pos (show (x : Fin 3 →₀ ℝ) 1 ≤ 1 by linarith)]
    fin_cases k <;> simp [c2]
    all_goals linarith
  · have p2 : 0 < (x : Fin 3 →₀ ℝ) 2 := lt_of_le_of_ne a2 (Ne.symm c2)
    rw [if_neg c2]
    by_cases c0 : (x : Fin 3 →₀ ℝ) 0 = 0
    · rw [if_pos c0, if_neg (by linarith), if_pos (by linarith)]
      fin_cases k <;> simp [c0]
      all_goals linarith
    · have c1 : (x : Fin 3 →₀ ℝ) 1 = 0 := by tauto
      have p0 : 0 < (x : Fin 3 →₀ ℝ) 0 := lt_of_le_of_ne a0 (Ne.symm c0)
      rw [if_neg c0, if_neg (by linarith), if_neg (by linarith)]
      fin_cases k <;> simp [c1]
      all_goals linarith

namespace Circle

lemma exp_inj {a b : ℝ} (ha : a ∈ Ico (0 : ℝ) 3) (hb : b ∈ Ico (0 : ℝ) 3)
    (h : Circle.exp (2 * π * a / 3) = Circle.exp (2 * π * b / 3)) : a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  have key : a - b = 3 * m := by
    have h0 : (a - b - 3 * m) * (2 * π / 3) = 0 := by linear_combination hm
    rcases mul_eq_zero.1 h0 with h0 | h0
    · linarith
    · exfalso; have : 0 < 2 * π / 3 := by positivity
      linarith
  have h1 : m < 1 := by
    have : (m : ℝ) < 1 := by linarith [ha.1, ha.2, hb.1, hb.2]
    exact_mod_cast this
  have h2 : -1 < m := by
    have : (-1 : ℝ) < m := by linarith [ha.1, ha.2, hb.1, hb.2]
    exact_mod_cast this
  have : m = 0 := by omega
  subst this
  simp at key
  linarith

lemma exp_surj (z : Circle) : ∃ a ∈ Ico (0 : ℝ) 3, Circle.exp (2 * π * a / 3) = z := by
  have h1 := neg_pi_lt_arg (z : ℂ)
  have h2 := arg_le_pi (z : ℂ)
  have hπ := Real.pi_pos
  by_cases h : 0 ≤ arg (z : ℂ)
  · refine ⟨3 * arg (z : ℂ) / (2 * π), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
    · conv_rhs => rw [← Circle.exp_arg z]
      congr 1; field_simp
  · push Not at h
    refine ⟨3 * (arg (z : ℂ) + 2 * π) / (2 * π), ⟨?_, ?_⟩, ?_⟩
    · apply div_nonneg <;> nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
    · have : 2 * π * (3 * (arg (z : ℂ) + 2 * π) / (2 * π)) / 3 = arg (z : ℂ) + 2 * π := by
        field_simp
      rw [this, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]

lemma reflect_apply (x : stdPLCircle) (k : Fin 3) :
    (stdPLCircle.reflect x : Fin 3 →₀ ℝ) k = (x : Fin 3 →₀ ℝ) (Equiv.swap 1 2 k) := by
  show stdPLCircle.reflectLinear x k = _
  rw [stdPLCircle.reflectLinear_apply, Finsupp.equivMapDomain_apply, Equiv.symm_swap]

lemma ang_reflect (x : stdPLCircle) :
    ang (stdPLCircle.reflect x) = 3 - ang x ∨ (ang (stdPLCircle.reflect x) = 0 ∧ ang x = 0) := by
  obtain ⟨h0, h1, h⟩ := nf x
  have a0 := h0 0; have a1 := h0 1; have a2 := h0 2
  have r0 := reflect_apply x 0
  have r1 := reflect_apply x 1
  have r2 := reflect_apply x 2
  rw [show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide] at r0
  rw [Equiv.swap_apply_left] at r1
  rw [Equiv.swap_apply_right] at r2
  unfold ang
  rw [r0, r1, r2]
  split_ifs <;> first
    | (left; linarith) | (right; constructor <;> linarith) | (exfalso; tauto)

end Circle

theorem circLaws : CircLaws := by
  have hinj : Function.Injective circ := fun x y hxy => by
    rw [← pt_ang x, ← pt_ang y, exp_inj (ang_mem x) (ang_mem y) hxy]
  have hsurj : Function.Surjective circ := fun z => by
    obtain ⟨a, ha, rfl⟩ := exp_surj z
    exact ⟨pt a, by rw [circ, ang_pt ha]⟩
  refine ⟨⟨Equiv.ofBijective circ ⟨hinj, hsurj⟩, fun _ => rfl⟩, ang_mem, ?_, ?_⟩
  · intro x k hx
    fin_cases k <;> (simp [ang, hx]; try norm_num)
  · intro x
    have hπ := Real.pi_pos
    rcases ang_reflect x with h | ⟨h, h'⟩
    · rw [circ, circ, h, show 2 * π * (3 - ang x) / 3 = 2 * π - 2 * π * ang x / 3 by ring,
        Circle.exp_sub, Circle.exp_two_pi, one_div]
    · rw [circ, circ, h, h']; simp

theorem circ_q (m : Fin 4) : circ (q m) = Circle.exp (π / 2 * ((m : ℕ) : ℝ)) := by
  have hm : ((m : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.1 m.isLt
  rw [circ, q, ang_pt ⟨by positivity, by linarith⟩]
  congr 1; ring

namespace Hexagon

/-- the ambient space of ∂Δ² -/
abbrev V := Fin (2 + 1) →₀ ℝ

/-- coordinates of the six vertices of the subdivision -/
def pc : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1/4, 3/4, 0], ![0, 1, 0], ![0, 1/2, 1/2], ![0, 0, 1], ![1/4, 0, 3/4]]

/-- the six vertices -/
def P (i : Fin 6) : V := Finsupp.equivFunOnFinite.symm (pc i)

@[simp] lemma P_apply (i : Fin 6) (k : Fin 3) : P i k = pc i k := by simp [P]

/-- the coordinate vanishing on the edge i -/
def oc : Fin 6 → Fin 3 := ![2, 2, 0, 0, 1, 1]
/-- the running coordinate on the edge i -/
def rc : Fin 6 → Fin 3 := ![1, 1, 2, 2, 0, 0]
/-- bounds of the running coordinate on the edge i -/
def lo : Fin 6 → ℝ := ![0, 3/4, 0, 1/2, 0, 1/4]
def hi : Fin 6 → ℝ := ![3/4, 1, 1/2, 1, 1/4, 1]
/-- reciprocal length of the interval [lo i, hi i] -/
def wd : Fin 6 → ℝ := ![4/3, 4, 2, 2, 4, 4/3]

/-- the edge [P i, P (i + 1)] in coordinates -/
def Seg (i : Fin 6) (x : V) : Prop :=
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 ∧ x (oc i) = 0 ∧ lo i ≤ x (rc i) ∧
    x (rc i) ≤ hi i

lemma mem_pair_of {p q x : V} (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hk : ∀ k, x k = p k + t * (q k - p k)) : x ∈ convexHull ℝ ({p, q} : Set V) := by
  rw [convexHull_pair]
  refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hk k]
  ring

lemma coord_of_mem_pair {p q x : V} (hx : x ∈ convexHull ℝ ({p, q} : Set V)) :
    ∃ a c : ℝ, 0 ≤ a ∧ 0 ≤ c ∧ a + c = 1 ∧ ∀ k, x k = a * p k + c * q k := by
  rw [convexHull_pair] at hx
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hx
  exact ⟨a, c, ha, hc, hac, fun k => by simp⟩

lemma seg_iff (i : Fin 6) (x : V) :
    x ∈ convexHull ℝ ({P i, P (i + 1)} : Set V) ↔ Seg i x := by
  constructor
  · intro hx
    obtain ⟨a, c, ha, hc, hac, hk⟩ := coord_of_mem_pair hx
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    fin_cases i <;> simp [Seg, pc, oc, rc, lo, hi] at h0 h1 h2 ⊢ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, hs, ho, hl, hh⟩
    refine mem_pair_of ((x (rc i) - lo i) * wd i) ?_ ?_ ?_
    · fin_cases i <;> simp [rc, lo, hi, wd] at hl hh ⊢ <;> linarith
    · fin_cases i <;> simp [rc, lo, hi, wd] at hl hh ⊢ <;> linarith
    · intro k
      fin_cases i <;> fin_cases k <;> simp [pc, oc, rc, lo, hi, wd] at ho hl hh ⊢ <;> linarith

lemma eq_P_iff (x : V) (j : Fin 6) : x = P j ↔ x 0 = pc j 0 ∧ x 1 = pc j 1 ∧ x 2 = pc j 2 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h0, h1, h2⟩
    ext k
    fin_cases k <;> simp [h0, h1, h2]

lemma P_ne (i : Fin 6) : P i ≠ P (i + 1) := by
  intro h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  fin_cases i <;> simp [pc] at h0 h1

lemma vert_seg (i j : Fin 6) (h : Seg j (P i)) : i = j ∨ i = j + 1 := by
  revert h
  fin_cases i <;> fin_cases j <;> simp [Seg, pc, oc, rc, lo, hi] <;> norm_num

lemma seg_seg (i j : Fin 6) (x : V) (hi : Seg i x) (hj : Seg j x) :
    i = j ∨ (j = i + 1 ∧ x = P j) ∨ (i = j + 1 ∧ x = P i) := by
  simp only [eq_P_iff]
  obtain ⟨a0, a1, a2, as, ao, al, ah⟩ := hi
  obtain ⟨b0, b1, b2, bs, bo, bl, bh⟩ := hj
  fin_cases i <;> fin_cases j <;> simp [pc, oc, rc, lo, hi] at ao al ah bo bl bh ⊢ <;>
    first
    | (exfalso; linarith)
    | (refine ⟨by linarith, by linarith, by linarith⟩)

lemma bd_iff (x : V) : x ∈ (Geometry.SimplicialComplex.stdSimplexBoundary 2).space ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 ∧ ∃ j, x j = 0 := by
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨_, ⟨u, ⟨-, hnu⟩, rfl⟩, hx⟩
    obtain ⟨j, hj⟩ : ∃ j, j ∉ u := by
      by_contra h
      exact hnu (Finset.eq_univ_of_forall fun j => by_contra fun hj => h ⟨j, hj⟩)
    have hC : Convex ℝ {y : V | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 = 1 ∧ y j = 0} := by
      rintro y ⟨y0, y1, y2, ys, yj⟩ z ⟨z0, z1, z2, zs, zj⟩ a b ha hb hab
      simp only [Set.mem_ofPred_eq, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, by positivity, by positivity, ?_, ?_⟩
      · linear_combination a * ys + b * zs + hab
      · rw [yj, zj]
        ring
    have hsub : ((u.image fun i => Finsupp.single i (1 : ℝ) : Finset V) : Set V) ⊆
        {y : V | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ 0 ≤ y 2 ∧ y 0 + y 1 + y 2 = 1 ∧ y j = 0} := by
      intro y hy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      have hkj : k ≠ j := fun h => hj (h ▸ hk)
      fin_cases j <;> fin_cases k <;> simp at hkj ⊢
    obtain ⟨h0, h1, h2, hs, hj⟩ := convexHull_min hsub hC hx
    exact ⟨h0, h1, h2, hs, j, hj⟩
  · rintro ⟨h0, h1, h2, hs, j, hj⟩
    refine ⟨({j + 1, j + 2} : Finset (Fin 3)).image fun i => Finsupp.single i (1 : ℝ),
      ⟨{j + 1, j + 2}, ⟨by simp, by fin_cases j <;> decide⟩, rfl⟩, ?_⟩
    rw [Finset.coe_image, Finset.coe_pair, Set.image_pair]
    refine mem_pair_of (x (j + 2)) (by fin_cases j <;> simp <;> assumption) ?_ ?_
    · fin_cases j <;> simp at hj ⊢ <;> linarith
    · intro k
      fin_cases j <;> fin_cases k <;> simp at hj ⊢ <;> linarith

lemma seg_exists (x : V) : (∃ i, Seg i x) ↔
    0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 0 + x 1 + x 2 = 1 ∧ ∃ j, x j = 0 := by
  constructor
  · rintro ⟨i, h0, h1, h2, hs, ho, -, -⟩
    exact ⟨h0, h1, h2, hs, oc i, ho⟩
  · rintro ⟨h0, h1, h2, hs, j, hj⟩
    fin_cases j
    · rcases le_total (x 2) (1 / 2) with h | h
      · exact ⟨2, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩
      · exact ⟨3, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩
    · rcases le_total (x 0) (1 / 4) with h | h
      · exact ⟨4, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩
      · exact ⟨5, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩
    · rcases le_total (x 1) (3 / 4) with h | h
      · exact ⟨0, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩
      · exact ⟨1, h0, h1, h2, hs, by simpa [oc] using hj, by simp [lo, rc]; linarith,
          by simp [hi, rc]; linarith⟩

/-- the faces of the hexagon: the six vertices and the six edges -/
def Fc : Set (Finset V) := {s | ∃ i, s = {P i} ∨ s = {P i, P (i + 1)}}

lemma sub_pair {a b : V} {t : Finset V} (h : t ⊆ {a, b}) (hn : t.Nonempty) :
    t = {a} ∨ t = {b} ∨ t = {a, b} := by
  have h' : (t : Set V) ⊆ {a, b} := by
    rw [← Finset.coe_pair]
    exact Finset.coe_subset.2 h
  rcases Set.subset_pair_iff_eq.1 h' with h | h | h | h
  · exact absurd (Finset.coe_eq_empty.1 h) hn.ne_empty
  · exact Or.inl (Finset.coe_eq_singleton.1 h)
  · exact Or.inr (Or.inl (Finset.coe_eq_singleton.1 h))
  · exact Or.inr (Or.inr (Finset.coe_eq_pair.1 h))

lemma sub_face {s : Finset V} (hs : s ∈ Fc) : ∃ i, s ⊆ {P i, P (i + 1)} := by
  obtain ⟨i, rfl | rfl⟩ := hs
  · exact ⟨i, by simp⟩
  · exact ⟨i, subset_rfl⟩

lemma mem_hull_face {s : Finset V} (hs : s ∈ Fc) {x : V} (hx : x ∈ convexHull ℝ (s : Set V)) :
    ∃ i, Seg i x := by
  obtain ⟨i, hi⟩ := sub_face hs
  refine ⟨i, (seg_iff i x).1 (convexHull_mono ?_ hx)⟩
  rw [← Finset.coe_pair]
  exact Finset.coe_subset.2 hi

lemma inter_claim {s t : Finset V} (hs : s ∈ Fc) (ht : t ∈ Fc) {x : V}
    (hxs : x ∈ convexHull ℝ (s : Set V)) (hxt : x ∈ convexHull ℝ (t : Set V)) :
    s = t ∨ (x ∈ s ∧ x ∈ t) := by
  obtain ⟨i, rfl | rfl⟩ := hs <;> obtain ⟨j, rfl | rfl⟩ := ht <;>
    simp only [Finset.coe_singleton, Finset.coe_pair, convexHull_singleton,
      Set.mem_singleton_iff] at hxs hxt
  · subst hxs
    exact Or.inr ⟨by simp, by simp [hxt]⟩
  · subst hxs
    rcases vert_seg i j ((seg_iff j _).1 hxt) with rfl | rfl <;> exact Or.inr ⟨by simp, by simp⟩
  · subst hxt
    rcases vert_seg j i ((seg_iff i _).1 hxs) with rfl | rfl <;> exact Or.inr ⟨by simp, by simp⟩
  · rcases seg_seg i j x ((seg_iff i x).1 hxs) ((seg_iff j x).1 hxt) with
      rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨by simp, by simp⟩
    · exact Or.inr ⟨by simp, by simp⟩

/-- ∂Δ² subdivided at the six points P i -/
def hex : Geometry.SimplicialComplex ℝ V where
  faces := Fc
  isRelLowerSet_faces := fun s hs => by
    refine ⟨?_, fun t hts htn => ?_⟩
    · obtain ⟨i, rfl | rfl⟩ := hs <;> simp
    · obtain ⟨i, rfl | rfl⟩ := hs
      · rcases Finset.subset_singleton_iff.1 hts with rfl | rfl
        · exact absurd htn (by simp)
        · exact ⟨i, Or.inl rfl⟩
      · rcases sub_pair hts htn with rfl | rfl | rfl
        · exact ⟨i, Or.inl rfl⟩
        · exact ⟨i + 1, Or.inl rfl⟩
        · exact ⟨i, Or.inr rfl⟩
  indep := by
    intro s hs
    obtain ⟨i, hi⟩ := sub_face hs
    refine (affineIndependent_of_ne ℝ (P_ne i)).range.mono ?_
    intro x hx
    rcases Finset.mem_insert.1 (hi hx) with rfl | h
    · exact ⟨0, by simp⟩
    · rw [Finset.mem_singleton.1 h]
      exact ⟨1, by simp⟩
  inter_subset_convexHull := by
    intro s t hs ht x ⟨hxs, hxt⟩
    rcases inter_claim hs ht hxs hxt with rfl | ⟨h1, h2⟩
    · rw [Set.inter_self]
      exact hxs
    · exact subset_convexHull ℝ _ ⟨h1, h2⟩

lemma hex_finite : hex.faces.Finite := by
  refine ((Set.finite_range fun i : Fin 6 => ({P i} : Finset V)).union
    (Set.finite_range fun i : Fin 6 => ({P i, P (i + 1)} : Finset V))).subset ?_
  rintro s ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inr ⟨i, rfl⟩

lemma hex_space : hex.space = (Geometry.SimplicialComplex.stdSimplexBoundary 2).space := by
  ext x
  rw [bd_iff, ← seg_exists, Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    exact mem_hull_face hs hx
  · rintro ⟨i, hi⟩
    refine ⟨{P i, P (i + 1)}, ⟨i, Or.inr rfl⟩, ?_⟩
    rw [Finset.coe_pair]
    exact (seg_iff i x).2 hi

/-- the affine map x ↦ 4/3 (c + x k) -/
def aff (c : ℝ) (k : Fin 3) : V →ᵃ[ℝ] ℝ where
  toFun x := 4 / 3 * (c + x k)
  linear := (4 / 3 : ℝ) • Finsupp.lapply k
  map_vadd' p v := by
    simp
    ring

@[simp] lemma aff_apply (c : ℝ) (k : Fin 3) (x : V) : aff c k x = 4 / 3 * (c + x k) := rfl

/-- the quarter containing the edge i -/
def mc : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]
/-- ang - (running coordinate) on the edge i -/
def cc : Fin 6 → ℝ := ![0, 0, 1, 1, 2, 2]

lemma piece (i : Fin 6) (x : stdPLCircle) (hx : Seg i x) :
    aff (cc i) (rc i) x ∈ Icc ((mc i : ℕ) : ℝ) ((mc i : ℕ) + 1) ∧
      (4 * ang x / 3 = aff (cc i) (rc i) x ∨ (ang x = 0 ∧ aff (cc i) (rc i) x = 4)) := by
  obtain ⟨h0, h1, h2, hs, ho, hl, hh⟩ := hx
  simp only [ang, aff_apply, Set.mem_Icc]
  fin_cases i <;> simp [oc, rc, lo, hi, cc, mc] at ho hl hh ⊢ <;> split_ifs with ha <;>
    first
    | (exfalso; linarith)
    | (exfalso; exact ha ho)
    | (exact ⟨⟨by linarith, by linarith⟩, Or.inl (by linarith)⟩)
    | (exact ⟨⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩⟩)

end Hexagon

open StandardSurfaceConstruction.Hexagon in
/-- the subdivision of ∂Δ² at the six points P i -/
theorem hexEx : HexEx := by
  refine ⟨hex, hex_finite, hex_space, fun s hs => ?_⟩
  obtain ⟨i, hi⟩ := sub_face hs
  refine ⟨mc i, aff (cc i) (rc i), fun x hx => piece i x ((seg_iff i x).1 ?_)⟩
  refine convexHull_mono ?_ hx
  rw [← Finset.coe_pair]
  exact Finset.coe_subset.2 hi

end StandardSurfaceConstruction

end
