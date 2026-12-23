/-
Cubes at an edge of a tetrahedron.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Checks.TubedPiece
import Canon.Lemmas.Topology.EmbeddingExchange

/-!
# Cubes at an edge of a tetrahedron

A tube that is parallel to an edge of a tetrahedron runs inside a cube which has a part of this edge
as one of its own edges, and two of its sides in the two faces there.  Between two flat discs all
these cubes are alike: a homeomorphism of the tetrahedron that preserves the faces and both discs
carries a straight cube to the given one, off the sides that are away from the edge.

For the proof the cube is made longer beyond both discs.  Then its two sides in the faces are pushed
inwards one after the other, which makes room for a straight cube.

## Main definitions and results

* `NormalSurface.Checks.IsEdgeCube`: a cube at an edge, between two sets.
* `NormalSurface.Checks.isOpen_image_cube`: such a cube is open off its other sides.
* `NormalSurface.Checks.IsEdgeCube.exists_straight`: the cube is straightened.
-/

open Set Function Topology unitInterval

namespace NormalSurface.Checks

variable {π : Equiv.Perm (Fin 4)} {h : Fin 4 → ℝ} {α β : ℝ}

/-- A point of the tetrahedron is told by three of its coordinates. -/
theorem ext_of_perm (π : Equiv.Perm (Fin 4)) {x y : stdSimplex ℝ (Fin 4)}
    (h1 : (x : Fin 4 → ℝ) (π 1) = (y : Fin 4 → ℝ) (π 1))
    (h2 : (x : Fin 4 → ℝ) (π 2) = (y : Fin 4 → ℝ) (π 2))
    (h3 : (x : Fin 4 → ℝ) (π 3) = (y : Fin 4 → ℝ) (π 3)) : x = y := by
  have hx := coord_sum x
  have hy := coord_sum y
  rw [← Equiv.sum_comp π, Fin.sum_univ_four] at hx hy
  refine DFunLike.ext _ _ fun i => ?_
  obtain ⟨k, rfl⟩ := π.surjective i
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · exact (by linarith : (x : Fin 4 → ℝ) (π 0) = (y : Fin 4 → ℝ) (π 0))
  exacts [h1, h2, h3]

/-- **A cube at an edge is open off its other sides.**  Two of its sides are in the two faces of the
tetrahedron at an edge. -/
theorem isOpen_image_cube (hαβ : α ≤ β) {c : I × I × Icc α β → stdSimplex ℝ (Fin 4)}
    (hc : Continuous c) (hi : Injective c) (h2 : ∀ p, (c p : Fin 4 → ℝ) (π 2) = 0 ↔ p.1 = 0)
    (h3 : ∀ p, (c p : Fin 4 → ℝ) (π 3) = 0 ↔ p.2.1 = 0) :
    IsOpen (c '' {p | p.1 = 1 ∨ p.2.1 = 1 ∨ (p.2.2 : ℝ) = α ∨ (p.2.2 : ℝ) = β}ᶜ) := by
  -- the map of space which has the mirror images of the cube beyond the two faces
  let P : ℝ × ℝ × ℝ → I × I × Icc α β := fun q =>
    (projIcc 0 1 zero_le_one |q.1|, projIcc 0 1 zero_le_one |q.2.1|, projIcc α β hαβ q.2.2)
  have hP : Continuous P := by fun_prop
  let q (k : Fin 4) (v : ℝ × ℝ × ℝ) : ℝ := (c (P v) : Fin 4 → ℝ) (π k)
  have hq : ∀ k, Continuous (q k) := fun k =>
    (continuous_apply (π k)).comp (continuous_subtype_val.comp (hc.comp hP))
  let G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun v =>
    (if 0 ≤ v.1 then q 2 v else -q 2 v, if 0 ≤ v.2.1 then q 3 v else -q 3 v, q 1 v)
  have hG : Continuous G := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (hq 1))
    · refine Continuous.if_le (hq 2) (hq 2).neg continuous_const continuous_fst fun v hv => ?_
      have h0 : q 2 v = 0 := (h2 _).2 (by simp [P, ← hv])
      rw [h0, neg_zero]
    · refine Continuous.if_le (hq 3) (hq 3).neg continuous_const
        (continuous_fst.comp continuous_snd) fun v hv => ?_
      have h0 : q 3 v = 0 := (h3 _).2 (by simp [P, ← hv])
      rw [h0, neg_zero]
  let U : Set (ℝ × ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-1) 1 ×ˢ Ioo α β
  have hU : IsOpen U := isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)
  have hPv : ∀ v ∈ U, ((P v).1 : ℝ) = |v.1| ∧ ((P v).2.1 : ℝ) = |v.2.1| ∧
      ((P v).2.2 : ℝ) = v.2.2 := fun v hv =>
    ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨abs_nonneg _, (abs_lt.2 hv.1).le⟩),
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨abs_nonneg _, (abs_lt.2 hv.2.1).le⟩),
      congrArg Subtype.val (projIcc_of_mem hαβ ⟨hv.2.2.1.le, hv.2.2.2.le⟩)⟩
  have hsign : ∀ {x x' a a' : ℝ}, |x| = |x'| → 0 ≤ a → 0 ≤ a' → (a = 0 → x = 0) →
      (if 0 ≤ x then a else -a) = (if 0 ≤ x' then a' else -a') → x = x' := by
    intro x x' a a' habs ha ha' h0 h
    by_contra hne
    have hx := (abs_eq_abs.1 habs).resolve_left hne
    have hx0 : x ≠ 0 := fun e => hne (by linarith)
    rcases lt_or_gt_of_ne hx0 with hlt | hlt
    · rw [if_neg (by linarith), if_pos (by linarith)] at h
      exact hx0 (h0 (by linarith))
    · rw [if_pos (by linarith), if_neg (by linarith)] at h
      exact hx0 (h0 (by linarith))
  have hinj : InjOn G U := by
    intro v hv v' hv' e
    obtain ⟨e1, e23⟩ := Prod.ext_iff.1 e
    obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e23
    have habs : ∀ (k : Fin 4) (s : Prop) [Decidable s] v, |if s then q k v else -q k v| = q k v :=
      fun k s _ v => by split_ifs <;> simp [abs_of_nonneg (coord_nonneg _ _), q]
    have hc' : P v = P v' := hi (ext_of_perm π e3
      (by simpa only [G, habs] using congrArg abs e1)
      (by simpa only [G, habs] using congrArg abs e2))
    obtain ⟨a1, a2, a3⟩ := hPv _ hv
    obtain ⟨b1, b2, b3⟩ := hPv _ hv'
    rw [hc'] at a1 a2 a3
    have h0 : ∀ k v, 0 ≤ q k v := fun k v => coord_nonneg _ _
    refine Prod.ext (hsign (a1.symm.trans b1) (h0 _ _) (h0 _ _) (fun h => ?_) e1)
      (Prod.ext (hsign (a2.symm.trans b2) (h0 _ _) (h0 _ _) (fun h => ?_) e2) (a3.symm.trans b3))
    · have := (h2 _).1 h
      rw [hc'] at this
      rw [this] at a1
      exact abs_eq_zero.1 a1.symm
    · have := (h3 _).1 h
      rw [hc'] at this
      rw [this] at a2
      exact abs_eq_zero.1 a2.symm
  have hopen := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hG.continuousOn hinj
  have hcoord : Continuous fun z : stdSimplex ℝ (Fin 4) =>
      ((z : Fin 4 → ℝ) (π 2), (z : Fin 4 → ℝ) (π 3), (z : Fin 4 → ℝ) (π 1)) := by
    have h : ∀ i, Continuous fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) i := fun i =>
      (continuous_apply i).comp continuous_subtype_val
    exact (h _).prodMk ((h _).prodMk (h _))
  convert hopen.preimage hcoord using 1
  ext z
  constructor
  · rintro ⟨⟨x, y, t⟩, hp, rfl⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_or] at hp
    have hx : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun e => hp.1 (Subtype.ext e)
    have hy : (y : ℝ) < 1 := lt_of_le_of_ne y.2.2 fun e => hp.2.1 (Subtype.ext e)
    have hPv' : P (x, y, t) = (x, y, t) := by
      simp only [P, abs_of_nonneg x.2.1, abs_of_nonneg y.2.1, projIcc_val]
    refine ⟨(x, y, t), ⟨⟨by linarith [x.2.1], hx⟩, ⟨by linarith [y.2.1], hy⟩,
      lt_of_le_of_ne t.2.1 (Ne.symm hp.2.2.1), lt_of_le_of_ne t.2.2 hp.2.2.2⟩, ?_⟩
    simp only [G, q, hPv', if_pos x.2.1, if_pos y.2.1]
  · rintro ⟨v, hv, e⟩
    obtain ⟨e1, e23⟩ := Prod.ext_iff.1 e
    obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e23
    obtain ⟨a1, a2, a3⟩ := hPv v hv
    have hpos : ∀ {s : Prop} [Decidable s] {a b : ℝ}, 0 ≤ a → 0 ≤ b → (if s then a else -a) = b →
        a = b := fun {s} _ {a b} ha hb h => by split_ifs at h <;> linarith
    refine ⟨P v, ?_, ext_of_perm π e3 (hpos (coord_nonneg _ _) (coord_nonneg _ _) e1)
      (hpos (coord_nonneg _ _) (coord_nonneg _ _) e2)⟩
    rintro (h | h | h | h)
    · rw [h] at a1
      exact (abs_lt.2 hv.1).ne a1.symm
    · rw [h] at a2
      exact (abs_lt.2 hv.2.1).ne a2.symm
    · exact hv.2.2.1.ne (h.symm.trans a3)
    · exact hv.2.2.2.ne (a3.symm.trans h)

/-- The value of an affine function, with the vertices in the order `π`. -/
theorem affineValue_perm (π : Equiv.Perm (Fin 4)) (c : Fin 4 → ℝ) (x : stdSimplex ℝ (Fin 4)) :
    affineValue c x = c (π 0) * (x : Fin 4 → ℝ) (π 0) + c (π 1) * (x : Fin 4 → ℝ) (π 1) +
      c (π 2) * (x : Fin 4 → ℝ) (π 2) + c (π 3) * (x : Fin 4 → ℝ) (π 3) := by
  rw [affineValue, ← Equiv.sum_comp π, Fin.sum_univ_four]

/-- The coordinates add up to one, with the vertices in the order `π`. -/
theorem sum_perm (π : Equiv.Perm (Fin 4)) (x : stdSimplex ℝ (Fin 4)) :
    (x : Fin 4 → ℝ) (π 0) + (x : Fin 4 → ℝ) (π 1) + (x : Fin 4 → ℝ) (π 2) +
      (x : Fin 4 → ℝ) (π 3) = 1 := by
  rw [← coord_sum x, ← Equiv.sum_comp π, Fin.sum_univ_four]

/-- The heights `h` of the vertices: the edge `π 0 π 1` goes from the height `0` to the height `2`,
and the other two vertices are not outside these bounds. -/
structure IsHeight (π : Equiv.Perm (Fin 4)) (h : Fin 4 → ℝ) : Prop where
  /-- The first end of the edge is at the bottom. -/
  fst : h (π 0) = 0
  /-- The second end of the edge is at the top. -/
  snd : h (π 1) = 2
  /-- All vertices are between. -/
  mem : ∀ i, h i ∈ Icc (0 : ℝ) 2

/-- A family of points away from the two faces opposite the ends of the edge is moved by small
amounts off the other two faces and upwards. -/
theorem IsHeight.exists_shift (hh : IsHeight π h) {K : Type*} [TopologicalSpace K] {m : ℝ}
    (hm : 0 < m) {z : K → stdSimplex ℝ (Fin 4)} (hz : Continuous z)
    (hz0 : ∀ p, m ≤ (z p : Fin 4 → ℝ) (π 0)) (hz1 : ∀ p, m ≤ (z p : Fin 4 → ℝ) (π 1))
    {a b s : K → ℝ} (ha : Continuous a) (hb : Continuous b) (hs : Continuous s)
    (ha' : ∀ p, a p ∈ Icc 0 (m / 8)) (hb' : ∀ p, b p ∈ Icc 0 (m / 8)) (hs' : ∀ p, |s p| ≤ m) :
    ∃ c : K → stdSimplex ℝ (Fin 4), Continuous c ∧ ∀ p,
      (c p : Fin 4 → ℝ) (π 2) = (z p : Fin 4 → ℝ) (π 2) + a p ∧
      (c p : Fin 4 → ℝ) (π 3) = (z p : Fin 4 → ℝ) (π 3) + b p ∧
      affineValue h (c p) = affineValue h (z p) + s p ∧
      0 < (c p : Fin 4 → ℝ) (π 0) ∧ 0 < (c p : Fin 4 → ℝ) (π 1) := by
  let t : K → ℝ := fun p => (s p - h (π 2) * a p - h (π 3) * b p) / 2
  let w : K → Fin 4 → ℝ := fun p => ![-(a p + b p) - t p, t p, a p, b p]
  have ht : Continuous t := by fun_prop
  have hw : ∀ i, Continuous fun p => w p i := fun i => by
    fin_cases i <;> simp only [w] <;> simp <;> fun_prop
  have hb0 : ∀ p, 0 < (z p : Fin 4 → ℝ) (π 0) + w p 0 ∧ 0 < (z p : Fin 4 → ℝ) (π 1) + w p 1 := by
    intro p
    have h2 := hh.mem (π 2)
    have h3 := hh.mem (π 3)
    obtain ⟨s1, s2⟩ := abs_le.1 (hs' p)
    have e2 : 0 ≤ h (π 2) * a p ∧ h (π 2) * a p ≤ 2 * (m / 8) :=
      ⟨mul_nonneg h2.1 (ha' p).1, mul_le_mul h2.2 (ha' p).2 (ha' p).1 (by norm_num)⟩
    have e3 : 0 ≤ h (π 3) * b p ∧ h (π 3) * b p ≤ 2 * (m / 8) :=
      ⟨mul_nonneg h3.1 (hb' p).1, mul_le_mul h3.2 (hb' p).2 (hb' p).1 (by norm_num)⟩
    have a1 := (ha' p).2
    have b1 := (hb' p).2
    constructor
    · simp only [w, t, Matrix.cons_val_zero]
      linarith [hz0 p]
    · simp only [w, t, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [hz1 p]
  have hmem : ∀ p, (fun i => (z p : Fin 4 → ℝ) i + w p (π.symm i)) ∈ stdSimplex ℝ (Fin 4) := by
    refine fun p => ⟨fun i => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := π.surjective i
      show 0 ≤ _ + w p (π.symm (π k))
      rw [π.symm_apply_apply]
      obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact (hb0 p).1.le
      · exact (hb0 p).2.le
      · exact add_nonneg (coord_nonneg _ _) (ha' p).1
      · exact add_nonneg (coord_nonneg _ _) (hb' p).1
    · rw [Finset.sum_add_distrib, coord_sum, Equiv.sum_comp π.symm (w p), Fin.sum_univ_four]
      simp [w]
  have hc : ∀ p k, ((⟨_, hmem p⟩ : stdSimplex ℝ (Fin 4)) : Fin 4 → ℝ) (π k) =
      (z p : Fin 4 → ℝ) (π k) + w p k := fun p k => by
    show (z p : Fin 4 → ℝ) (π k) + w p (π.symm (π k)) = _
    rw [π.symm_apply_apply]
  refine ⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk (continuous_pi fun i => ?_) _, fun p =>
    ⟨hc p 2, hc p 3, ?_, by rw [hc]; exact (hb0 p).1, by rw [hc]; exact (hb0 p).2⟩⟩
  · exact ((continuous_apply i).comp (continuous_subtype_val.comp hz)).add (hw _)
  · rw [affineValue_perm π, affineValue_perm π, hc, hc, hc, hc, hh.fst, hh.snd]
    simp [w, t]
    ring

/-- The frontier of a long cube at an edge. -/
def outerSides (m : ℝ) : Set (I × I × Icc (-m) (1 + m)) :=
  {p | p.1 = 1 ∨ p.2.1 = 1 ∨ (p.2.2 : ℝ) = -m ∨ (p.2.2 : ℝ) = 1 + m}

/-- The part of a number beyond the unit interval is as small as the number is near. -/
theorem abs_sub_projIcc_le {m : ℝ} (hm : 0 ≤ m) (t : Icc (-m) (1 + m)) :
    |(t : ℝ) - projIcc (0 : ℝ) 1 zero_le_one t| ≤ m := by
  rcases lt_or_ge (t : ℝ) 0 with h | h
  · rw [projIcc_of_le_left _ h.le, abs_le]
    constructor <;> simp <;> linarith [t.2.1]
  rcases le_or_gt (t : ℝ) 1 with h' | h'
  · rwa [projIcc_of_mem _ ⟨h, h'⟩, sub_self, abs_zero]
  · rw [projIcc_of_right_le _ h'.le, abs_le]
    constructor <;> simp <;> linarith [t.2.2]

/-- Room is made at the second side of the long cube. -/
theorem exists_push {m : ℝ} (hm : 0 < m) :
    ∃ (k : I × I × Icc (-m) (1 + m) → I × I × Icc (-m) (1 + m))
      (C : Set (I × I × Icc (-m) (1 + m))), Continuous k ∧ Injective k ∧ IsClosed C ∧
      (∀ p ∈ outerSides m, k p = p) ∧ (∀ p ∉ C, p ∈ range k) ∧ (∀ p, k p ∈ C → p.2.1 = 0) ∧
      (∀ p, (k p).2.1 = 0 → p.2.1 = 0) ∧ (∀ p, (k p).1 = p.1 ∧ (k p).2.2 = p.2.2) ∧
      ∀ p : I × I × Icc (-m) (1 + m), (p.1 : ℝ) ≤ 3 / 4 → (p.2.1 : ℝ) ≤ 3 / 4 →
        (p.2.2 : ℝ) ∈ Icc (0 : ℝ) 1 → p ∈ C := by
  let β : Icc (-m) (1 + m) → ℝ := fun t => 1 - |(t : ℝ) - projIcc (0 : ℝ) 1 zero_le_one t| / m
  have hβ : ∀ t, β t ∈ Icc (0 : ℝ) 1 := fun t => by
    have h1 := abs_sub_projIcc_le hm.le t
    have h2 : |(t : ℝ) - projIcc (0 : ℝ) 1 zero_le_one t| / m ≤ 1 := (div_le_one hm).2 h1
    exact ⟨sub_nonneg.2 h2, sub_le_self _ (by positivity)⟩
  let χ : I → Icc (-m) (1 + m) → ℝ := fun x t => β t * min (3 / 4) (3 * (1 - (x : ℝ)))
  have hχ : ∀ x t, χ x t ∈ Icc (0 : ℝ) (3 / 4) := fun x t => by
    have h0 : 0 ≤ min (3 / 4 : ℝ) (3 * (1 - (x : ℝ))) :=
      le_min (by norm_num) (by linarith [x.2.2])
    exact ⟨mul_nonneg (hβ t).1 h0, (mul_le_of_le_one_left h0 (hβ t).2).trans (min_le_left _ _)⟩
  have hχc : Continuous fun p : I × I × Icc (-m) (1 + m) => χ p.1 p.2.2 := by fun_prop
  let k : I × I × Icc (-m) (1 + m) → I × I × Icc (-m) (1 + m) := fun p =>
    (p.1, ⟨χ p.1 p.2.2 + (1 - χ p.1 p.2.2) * p.2.1, by
      have h := hχ p.1 p.2.2
      have h1 := p.2.1.2
      constructor <;> nlinarith [h.1, h.2, h1.1, h1.2]⟩, p.2.2)
  refine ⟨k, {p | (p.2.1 : ℝ) ≤ χ p.1 p.2.2}, by fun_prop, ?_, isClosed_le (by fun_prop) hχc,
    ?_, ?_, ?_, ?_, fun p => ⟨rfl, rfl⟩, ?_⟩
  · rintro ⟨x, y, t⟩ ⟨x', y', t'⟩ e
    obtain ⟨e1, e23⟩ := Prod.ext_iff.1 e
    obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e23
    obtain rfl : x = x' := e1
    obtain rfl : t = t' := e3
    have h2 : χ x t + (1 - χ x t) * (y : ℝ) = χ x t + (1 - χ x t) * y' := congrArg Subtype.val e2
    have h3 : (y : ℝ) = y' := mul_left_cancel₀ (a := 1 - χ x t)
      (by linarith [(hχ x t).2]) (by linarith)
    rw [Subtype.ext h3]
  · rintro ⟨x, y, t⟩ hp
    have h0 : y = 1 ∨ χ x t = 0 := by
      rcases hp with h | h | h | h
      · refine Or.inr (mul_eq_zero_of_right _ ?_)
        rw [show x = 1 from h, Icc.coe_one, sub_self, mul_zero]
        exact min_eq_right (by norm_num)
      · exact Or.inl h
      · refine Or.inr (mul_eq_zero_of_left ?_ _)
        have ht : (t : ℝ) = -m := h
        simp only [β, ht, projIcc_of_le_left _ (by linarith : -m ≤ (0 : ℝ)), sub_zero, abs_neg,
          abs_of_pos hm, div_self hm.ne', sub_self]
      · refine Or.inr (mul_eq_zero_of_left ?_ _)
        have ht : (t : ℝ) = 1 + m := h
        simp only [β, ht, projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 1 + m),
          add_sub_cancel_left, abs_of_pos hm, div_self hm.ne', sub_self]
    refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
    show χ x t + (1 - χ x t) * (y : ℝ) = y
    rcases h0 with rfl | h0
    · simp
    · rw [h0]
      ring
  · rintro ⟨x, y, t⟩ hp
    have hy : χ x t < y := not_le.1 hp
    have h1 : 0 < 1 - χ x t := by linarith [(hχ x t).2]
    refine ⟨(x, ⟨((y : ℝ) - χ x t) / (1 - χ x t), div_nonneg (by linarith) h1.le,
      (div_le_one h1).2 (by linarith [y.2.2])⟩, t), Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)⟩
    show χ x t + (1 - χ x t) * (((y : ℝ) - χ x t) / (1 - χ x t)) = y
    rw [mul_div_cancel₀ _ h1.ne']
    ring
  · rintro ⟨x, y, t⟩ hp
    have h1 : 0 < 1 - χ x t := by linarith [(hχ x t).2]
    have h2 : χ x t + (1 - χ x t) * (y : ℝ) ≤ χ x t := hp
    exact Subtype.ext (le_antisymm (nonpos_of_mul_nonpos_right (by linarith) h1) y.2.1)
  · rintro ⟨x, y, t⟩ hp
    have h1 : 0 < 1 - χ x t := by linarith [(hχ x t).2]
    have h2 : χ x t + (1 - χ x t) * (y : ℝ) = 0 := congrArg Subtype.val hp
    exact Subtype.ext (le_antisymm (nonpos_of_mul_nonpos_right (by linarith [(hχ x t).1]) h1)
      y.2.1)
  · rintro ⟨x, y, t⟩ hx hy ht
    have h1 : β t = 1 := by simp [β, projIcc_of_mem zero_le_one ht]
    have h2 : χ x t = 3 / 4 := by
      simp only [χ, h1, one_mul]
      exact min_eq_left (by linarith)
    exact hy.trans h2.ge

variable {D E : Set (stdSimplex ℝ (Fin 4))} {f : I × I × I → stdSimplex ℝ (Fin 4)}

/-- The map `f` embeds a cube along the edge `π 0 π 1` of the tetrahedron, between the sets `D` and
`E`.  The edge `(0, 0, t)` of the cube lies on that of the tetrahedron, and the two sides at it lie
in the two faces there.  The cube meets `D` in its bottom and `E` in its top. -/
structure IsEdgeCube (π : Equiv.Perm (Fin 4)) (D E : Set (stdSimplex ℝ (Fin 4)))
    (f : I × I × I → stdSimplex ℝ (Fin 4)) : Prop where
  /-- The cube is continuous. -/
  continuous : Continuous f
  /-- The cube is embedded. -/
  injective : Injective f
  /-- The cube meets the boundary of the tetrahedron in two sides, one in each face at the edge. -/
  apply_eq_zero_iff : ∀ p i, (f p : Fin 4 → ℝ) i = 0 ↔
    (i = π 2 ∧ p.1 = 0) ∨ (i = π 3 ∧ p.2.1 = 0)
  /-- The cube meets the first set in its bottom. -/
  mem_bottom : ∀ p, f p ∈ D ↔ p.2.2 = 0
  /-- The cube meets the second set in its top. -/
  mem_top : ∀ p, f p ∈ E ↔ p.2.2 = 1

/-- A point is told by its height and its distances from two faces. -/
theorem IsHeight.ext (hh : IsHeight π h) {x y : stdSimplex ℝ (Fin 4)}
    (h2 : (x : Fin 4 → ℝ) (π 2) = (y : Fin 4 → ℝ) (π 2))
    (h3 : (x : Fin 4 → ℝ) (π 3) = (y : Fin 4 → ℝ) (π 3))
    (hv : affineValue h x = affineValue h y) : x = y := by
  rw [affineValue_perm π, affineValue_perm π, hh.fst, hh.snd, h2, h3] at hv
  exact ext_of_perm π (by linarith) h2 h3

/-- A cube between two flat discs has its points between their heights. -/
theorem IsEdgeCube.height_mem
    (hf : IsEdgeCube π {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} f)
    (p : I × I × I) : affineValue h (f p) ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
  obtain ⟨x, y, t⟩ := p
  have hg : Continuous fun t : I => affineValue h (f (x, y, t)) :=
    (continuous_affineValue h).comp (hf.continuous.comp (by fun_prop))
  have h0 : affineValue h (f (x, y, 0)) = 1 / 2 := (hf.mem_bottom (x, y, 0)).2 rfl
  have h1 : affineValue h (f (x, y, 1)) = 3 / 2 := (hf.mem_top (x, y, 1)).2 rfl
  constructor
  · by_contra hlt
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (show t ≤ 1 from t.2.2) hg.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc (affineValue h (f (x, y, t))) (affineValue h (f (x, y, 1))) from
        ⟨(not_le.1 hlt).le, by rw [h1]; norm_num⟩)
    have hs0 : s = 0 := (hf.mem_bottom (x, y, s)).1 hs'
    have ht : t = 0 := le_antisymm (hs0 ▸ hs.1) t.2.1
    exact hlt (by rw [ht, h0])
  · by_contra hlt
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (show 0 ≤ t from t.2.1) hg.continuousOn
      (show (3 / 2 : ℝ) ∈ Icc (affineValue h (f (x, y, 0))) (affineValue h (f (x, y, t))) from
        ⟨by rw [h0]; norm_num, (not_le.1 hlt).le⟩)
    have hs1 : s = 1 := (hf.mem_top (x, y, s)).1 hs'
    have ht : t = 1 := le_antisymm t.2.2 (hs1 ▸ hs.2)
    exact hlt (by rw [ht, h1])

/-- The three cases of a height of the long cube. -/
theorem projIcc_cases {m : ℝ} (t : Icc (-m) (1 + m)) :
    ((t : ℝ) < 0 ∧ (projIcc (0 : ℝ) 1 zero_le_one t : I) = 0) ∨
      ((t : ℝ) ∈ Icc (0 : ℝ) 1 ∧ ((projIcc (0 : ℝ) 1 zero_le_one t : I) : ℝ) = t) ∨
        (1 < (t : ℝ) ∧ (projIcc (0 : ℝ) 1 zero_le_one t : I) = 1) := by
  rcases lt_or_ge (t : ℝ) 0 with ht | ht
  · exact Or.inl ⟨ht, projIcc_of_le_left _ ht.le⟩
  rcases le_or_gt (t : ℝ) 1 with ht' | ht'
  · exact Or.inr (Or.inl ⟨⟨ht, ht'⟩, congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨ht, ht'⟩)⟩)
  · exact Or.inr (Or.inr ⟨ht', projIcc_of_right_le _ ht'.le⟩)

/-- The point of the cube over which a point of the long cube lies.  In the directions marked by `i`
and `j` the long cube is straight, so only the side in the face counts. -/
noncomputable def longBase {m : ℝ} (i j : Bool) (p : I × I × Icc (-m) (1 + m)) : I × I × I :=
  (if i then 0 else p.1, if j then 0 else p.2.1, projIcc 0 1 zero_le_one p.2.2)

/-- The height of the point below. -/
theorem longBase_snd_snd {m : ℝ} (i j : Bool) (p : I × I × Icc (-m) (1 + m)) :
    (longBase i j p).2.2 = projIcc (0 : ℝ) 1 zero_le_one p.2.2 :=
  rfl

/-- A cube between two flat discs is made longer beyond them, and straight in the directions marked
by `i` and `j`. -/
theorem exists_longCube (hh : IsHeight π h)
    (hf : IsEdgeCube π {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} f) {m : ℝ}
    (hm : 0 < m) (hm0 : ∀ p, m ≤ (f p : Fin 4 → ℝ) (π 0))
    (hm1 : ∀ p, m ≤ (f p : Fin 4 → ℝ) (π 1)) (i j : Bool) :
    ∃ c : I × I × Icc (-m) (1 + m) → stdSimplex ℝ (Fin 4), Continuous c ∧ Injective c ∧
      (∀ p l, (c p : Fin 4 → ℝ) l = 0 ↔ (l = π 2 ∧ p.1 = 0) ∨ (l = π 3 ∧ p.2.1 = 0)) ∧
      (∀ p, affineValue h (c p) = 1 / 2 ↔ (p.2.2 : ℝ) = 0) ∧
      (∀ p, affineValue h (c p) = 3 / 2 ↔ (p.2.2 : ℝ) = 1) ∧
      (∀ p, (c p : Fin 4 → ℝ) (π 2) = (f (longBase i j p) : Fin 4 → ℝ) (π 2) +
        if i then m / 8 * p.1 else 0) ∧
      (∀ p, (c p : Fin 4 → ℝ) (π 3) = (f (longBase i j p) : Fin 4 → ℝ) (π 3) +
        if j then m / 8 * p.2.1 else 0) ∧
      ∀ p, affineValue h (c p) = affineValue h (f (longBase i j p)) +
        (p.2.2 - projIcc (0 : ℝ) 1 zero_le_one p.2.2) := by
  have hbase : Continuous (longBase (m := m) i j) := by
    unfold longBase
    cases i <;> cases j <;> simp only [if_true, if_false, Bool.false_eq_true] <;> fun_prop
  have hx : ∀ x : I, m / 8 * (x : ℝ) ∈ Icc 0 (m / 8) := fun x =>
    ⟨mul_nonneg (by positivity) x.2.1, mul_le_of_le_one_right (by positivity) x.2.2⟩
  have h0 : (0 : ℝ) ∈ Icc 0 (m / 8) := ⟨le_rfl, by positivity⟩
  obtain ⟨c, hc, hcc⟩ := hh.exists_shift hm (z := fun p => f (longBase i j p))
    (hf.continuous.comp hbase) (fun p => hm0 _)
    (fun p => hm1 _) (a := fun p => if i then m / 8 * p.1 else 0)
    (b := fun p => if j then m / 8 * p.2.1 else 0)
    (s := fun p => p.2.2 - projIcc (0 : ℝ) 1 zero_le_one p.2.2)
    (by cases i <;> simp <;> fun_prop) (by cases j <;> simp <;> fun_prop) (by fun_prop)
    (fun p => by cases i; exacts [h0, hx _]) (fun p => by cases j; exacts [h0, hx _])
    (fun p => abs_sub_projIcc_le hm.le _)
  -- the height above a point of the long cube
  have hH : ∀ p : I × I × I, (affineValue h (f p) = 1 / 2 ↔ p.2.2 = 0) ∧
      (affineValue h (f p) = 3 / 2 ↔ p.2.2 = 1) ∧ affineValue h (f p) ∈ Icc (1 / 2 : ℝ) (3 / 2) :=
    fun p => ⟨hf.mem_bottom p, hf.mem_top p, hf.height_mem p⟩
  have hv : ∀ p, ((p.2.2 : ℝ) < 0 ∧ affineValue h (c p) = 1 / 2 + p.2.2) ∨
      ((p.2.2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ affineValue h (c p) = affineValue h (f (longBase i j p))) ∨
        (1 < (p.2.2 : ℝ) ∧ affineValue h (c p) = 3 / 2 + (p.2.2 - 1)) := fun p => by
    rw [(hcc p).2.2.1]
    rcases projIcc_cases p.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      rw [(hH (longBase i j p)).1.2 h2, h2, Icc.coe_zero, sub_zero]
    · refine Or.inr (Or.inl ⟨h1, ?_⟩)
      rw [h2, sub_self, add_zero]
    · refine Or.inr (Or.inr ⟨h1, ?_⟩)
      rw [(hH (longBase i j p)).2.1.2 h2, h2, Icc.coe_one]
  refine ⟨c, hc, ?_, ?_, ?_, ?_, fun p => (hcc p).1, fun p => (hcc p).2.1, fun p => (hcc p).2.2.1⟩
  · intro p q e
    have hk : affineValue h (f (longBase i j p)) = affineValue h (f (longBase i j q)) ∧
        ((longBase i j p).2.2 = (longBase i j q).2.2 → p.2.2 = q.2.2) := by
      have hp := (hH (longBase i j p)).2.2
      have hq := (hH (longBase i j q)).2.2
      have he : affineValue h (c p) = affineValue h (c q) := by rw [e]
      have hsame : (p.2.2 : ℝ) = q.2.2 → _ := fun h' => by
        have h'' : p.2.2 = q.2.2 := Subtype.ext h'
        rw [(hcc p).2.2.1, (hcc q).2.2.1, h''] at he
        exact And.intro (add_right_cancel he) fun _ : (longBase i j p).2.2 =
          (longBase i j q).2.2 => h''
      rcases hv p with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hv q with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact hsame (by linarith)
      · linarith [hq.1]
      · linarith
      · linarith [hp.1]
      · refine ⟨by rw [← h2, ← k2, he], fun h' => ?_⟩
        rw [longBase_snd_snd, longBase_snd_snd, projIcc_of_mem _ h1, projIcc_of_mem _ k1] at h'
        exact Subtype.ext (Subtype.mk.inj h')
      · linarith [hp.2]
      · linarith
      · linarith [hq.2]
      · exact hsame (by linarith)
    have h2 : (f (longBase i j p) : Fin 4 → ℝ) (π 2) = (f (longBase i j q) : Fin 4 → ℝ) (π 2) ∧
        ((longBase i j p).1 = (longBase i j q).1 → p.1 = q.1) := by
      have e2 := congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) (π 2)) e
      simp only [(hcc _).1] at e2
      cases i
      · exact ⟨by simpa using e2, id⟩
      · have hz : ∀ r : I × I × Icc (-m) (1 + m), (f (longBase true j r) : Fin 4 → ℝ) (π 2) = 0 :=
          fun r => (hf.apply_eq_zero_iff _ _).2 (Or.inl ⟨rfl, rfl⟩)
        rw [hz, hz] at e2 ⊢
        exact ⟨rfl, fun _ => Subtype.ext
          (mul_left_cancel₀ (a := m / 8) (by positivity) (by simpa using e2))⟩
    have h3 : (f (longBase i j p) : Fin 4 → ℝ) (π 3) = (f (longBase i j q) : Fin 4 → ℝ) (π 3) ∧
        ((longBase i j p).2.1 = (longBase i j q).2.1 → p.2.1 = q.2.1) := by
      have e3 := congrArg (fun z : stdSimplex ℝ (Fin 4) => (z : Fin 4 → ℝ) (π 3)) e
      simp only [(hcc _).2.1] at e3
      cases j
      · exact ⟨by simpa using e3, id⟩
      · have hz : ∀ r : I × I × Icc (-m) (1 + m), (f (longBase i true r) : Fin 4 → ℝ) (π 3) = 0 :=
          fun r => (hf.apply_eq_zero_iff _ _).2 (Or.inr ⟨rfl, rfl⟩)
        rw [hz, hz] at e3 ⊢
        exact ⟨rfl, fun _ => Subtype.ext
          (mul_left_cancel₀ (a := m / 8) (by positivity) (by simpa using e3))⟩
    have hb := hf.injective (hh.ext h2.1 h3.1 hk.1)
    exact Prod.ext (h2.2 (congrArg Prod.fst hb)) (Prod.ext (h3.2 (congrArg (fun b => b.2.1) hb))
      (hk.2 (congrArg (fun b => b.2.2) hb)))
  · intro p l
    obtain ⟨k, rfl⟩ := π.surjective l
    simp only [π.injective.eq_iff]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · simp [(hcc p).2.2.2.1.ne']
    · simp [(hcc p).2.2.2.2.ne']
    · have h2 := hf.apply_eq_zero_iff (longBase i j p) (π 2)
      simp only [π.injective.eq_iff] at h2
      rw [(hcc p).1]
      cases i
      · simpa [longBase] using h2
      · rw [h2.2 (Or.inl ⟨trivial, rfl⟩)]
        simp [hm.ne']
    · have h3 := hf.apply_eq_zero_iff (longBase i j p) (π 3)
      simp only [π.injective.eq_iff] at h3
      rw [(hcc p).2.1]
      cases j
      · simpa [longBase] using h3
      · rw [h3.2 (Or.inr ⟨trivial, rfl⟩)]
        simp [hm.ne']
  · intro p
    rcases hv p with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> intro <;> linarith
    · rw [h2, (hH _).1, longBase_snd_snd, projIcc_of_mem _ h1, Subtype.ext_iff]
      rfl
    · constructor <;> intro <;> linarith
  · intro p
    rcases hv p with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor <;> intro <;> linarith
    · rw [h2, (hH _).2.1, longBase_snd_snd, projIcc_of_mem _ h1, Subtype.ext_iff]
      rfl
    · constructor <;> intro <;> linarith

/-- Room is made at the first side of the long cube. -/
theorem exists_push_fst {m : ℝ} (hm : 0 < m) :
    ∃ (k : I × I × Icc (-m) (1 + m) → I × I × Icc (-m) (1 + m))
      (C : Set (I × I × Icc (-m) (1 + m))), Continuous k ∧ Injective k ∧ IsClosed C ∧
      (∀ p ∈ outerSides m, k p = p) ∧ (∀ p ∉ C, p ∈ range k) ∧ (∀ p, k p ∈ C → p.1 = 0) ∧
      (∀ p, (k p).1 = 0 → p.1 = 0) ∧ (∀ p, (k p).2.1 = p.2.1 ∧ (k p).2.2 = p.2.2) ∧
      ∀ p : I × I × Icc (-m) (1 + m), (p.1 : ℝ) ≤ 3 / 4 → (p.2.1 : ℝ) ≤ 3 / 4 →
        (p.2.2 : ℝ) ∈ Icc (0 : ℝ) 1 → p ∈ C := by
  obtain ⟨k, C, hk, hki, hC, hkW, hCk, hk0, hk1, hk2, hC'⟩ := exists_push hm
  let s : I × I × Icc (-m) (1 + m) → I × I × Icc (-m) (1 + m) := fun p => (p.2.1, p.1, p.2.2)
  have hs : Continuous s := by fun_prop
  have hsi : Injective s := fun p q e => by
    obtain ⟨e1, e23⟩ := Prod.ext_iff.1 e
    obtain ⟨e2, e3⟩ := Prod.ext_iff.1 e23
    exact Prod.ext e2 (Prod.ext e1 e3)
  have hsW : ∀ p ∈ outerSides m, s p ∈ outerSides m := fun p hp => by
    rcases hp with h | h | h
    exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)]
  refine ⟨s ∘ k ∘ s, s ⁻¹' C, hs.comp (hk.comp hs), hsi.comp (hki.comp hsi), hC.preimage hs,
    fun p hp => ?_, fun p hp => ?_, fun p hp => hk0 (s p) hp, fun p hp => hk1 (s p) hp,
    fun p => hk2 (s p), fun p hx hy ht => hC' (s p) hy hx ht⟩
  · rw [comp_apply, comp_apply, hkW _ (hsW p hp)]
  · obtain ⟨q, hq⟩ := hCk _ hp
    exact ⟨s q, congrArg s hq⟩

/-- **A cube at an edge between two flat discs is straightened.**  A homeomorphism that preserves
the faces and both discs carries a straight cube to the given one, off the sides away from the
edge. -/
theorem IsEdgeCube.exists_straight (hh : IsHeight π h)
    (hf : IsEdgeCube π {z | affineValue h z = 1 / 2} {z | affineValue h z = 3 / 2} f) :
    ∃ (Ψ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)) (r : ℝ)
      (g : I × I × I → stdSimplex ℝ (Fin 4)), IsFacePreserving Ψ ∧
      (∀ z, affineValue h (Ψ z) = 1 / 2 ↔ affineValue h z = 1 / 2) ∧
      (∀ z, affineValue h (Ψ z) = 3 / 2 ↔ affineValue h z = 3 / 2) ∧ 0 < r ∧ 64 * r ≤ 1 ∧
      (∀ p : I × I × I, (p.1 : ℝ) ≤ 3 / 4 → (p.2.1 : ℝ) ≤ 3 / 4 → Ψ (g p) = f p) ∧
      ∀ p, (g p : Fin 4 → ℝ) (π 2) = 4 * r * p.1 ∧ (g p : Fin 4 → ℝ) (π 3) = 4 * r * p.2.1 ∧
        affineValue h (g p) = affineValue h (f (0, 0, p.2.2)) := by
  -- the distance from the faces opposite the ends of the edge
  have hcoord : ∀ i, Continuous fun p => (f p : Fin 4 → ℝ) i := fun i =>
    (continuous_apply i).comp (continuous_subtype_val.comp hf.continuous)
  obtain ⟨m, hm, hm2, hm0, hm1⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 / 2 ∧
      (∀ p, m ≤ (f p : Fin 4 → ℝ) (π 0)) ∧ ∀ p, m ≤ (f p : Fin 4 → ℝ) (π 1) := by
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      ((hcoord (π 0)).min (hcoord (π 1))).continuousOn
    have hpos : ∀ k : Fin 4, k ≠ 2 → k ≠ 3 → 0 < (f p₀ : Fin 4 → ℝ) (π k) := fun k h2 h3 =>
      lt_of_le_of_ne (coord_nonneg _ _) fun e => by
        rcases (hf.apply_eq_zero_iff p₀ (π k)).1 e.symm with h | h
        exacts [h2 (π.injective h.1), h3 (π.injective h.1)]
    refine ⟨_, lt_min (hpos 0 (by decide) (by decide)) (hpos 1 (by decide) (by decide)), ?_,
      fun p => (hp₀ (mem_univ p)).trans (min_le_left _ _),
      fun p => (hp₀ (mem_univ p)).trans (min_le_right _ _)⟩
    have hs := sum_perm π (f p₀)
    have h1 := min_le_left ((f p₀ : Fin 4 → ℝ) (π 0)) ((f p₀ : Fin 4 → ℝ) (π 1))
    have h2 := min_le_right ((f p₀ : Fin 4 → ℝ) (π 0)) ((f p₀ : Fin 4 → ℝ) (π 1))
    linarith [coord_nonneg (f p₀) (π 2), coord_nonneg (f p₀) (π 3)]
  obtain ⟨c₀, h₀, i₀, F₀, b₀, t₀, x₀, y₀, v₀⟩ := exists_longCube hh hf hm hm0 hm1 true true
  obtain ⟨c₁, h₁, i₁, F₁, b₁, t₁, x₁, y₁, v₁⟩ := exists_longCube hh hf hm hm0 hm1 true false
  obtain ⟨c₂, h₂, i₂, F₂, b₂, t₂, x₂, y₂, v₂⟩ := exists_longCube hh hf hm hm0 hm1 false false
  have hopen : ∀ c : I × I × Icc (-m) (1 + m) → stdSimplex ℝ (Fin 4), Continuous c → Injective c →
      (∀ p l, (c p : Fin 4 → ℝ) l = 0 ↔ (l = π 2 ∧ p.1 = 0) ∨ (l = π 3 ∧ p.2.1 = 0)) →
        IsOpen (c '' (outerSides m)ᶜ) := fun c hc hi hF =>
    isOpen_image_cube (by linarith) hc hi
      (fun p => (hF p (π 2)).trans (by simp [π.injective.eq_iff]))
      fun p => (hF p (π 3)).trans (by simp [π.injective.eq_iff])
  have h01 : ∀ p, p.2.1 = 0 → c₀ p = c₁ p := fun p hp => by
    have hb : longBase true true p = longBase true false p := by simp [longBase, hp]
    exact hh.ext (by rw [x₀, x₁, hb]) (by rw [y₀, y₁, hb]; simp [hp]) (by rw [v₀, v₁, hb])
  have h12 : ∀ p, p.1 = 0 → c₁ p = c₂ p := fun p hp => by
    have hb : longBase true false p = longBase false false p := by simp [longBase, hp]
    exact hh.ext (by rw [x₁, x₂, hb]; simp [hp]) (by rw [y₁, y₂, hb]) (by rw [v₁, v₂, hb])
  obtain ⟨k, C, hk, hki, hC, hkW, hCk, hk0, hk1, hk2, hC'⟩ := exists_push hm
  obtain ⟨k', B, hk', hki', hB, hkW', hBk, hk0', hk1', hk2', hB'⟩ := exists_push_fst hm
  obtain ⟨Ψ₁, hΨ₁, hZ₁⟩ := EmbeddingExchange.exists_homeomorph h₀ i₀ h₁ i₁ hk hki
    (hopen c₀ h₀ i₀ F₀) (hopen c₁ h₁ i₁ F₁) hkW hC hCk fun p hp => h01 p (hk0 p hp)
  obtain ⟨Ψ₂, hΨ₂, hZ₂⟩ := EmbeddingExchange.exists_homeomorph h₁ i₁ h₂ i₂ hk' hki'
    (hopen c₁ h₁ i₁ F₁) (hopen c₂ h₂ i₂ F₂) hkW' hB hBk fun p hp => h12 p (hk0' p hp)
  have hface₁ : IsFacePreserving Ψ₁ := fun z l => by
    refine hZ₁ {z | (z : Fin 4 → ℝ) l = 0}
      {p | (l = π 2 ∧ p.1 = 0) ∨ (l = π 3 ∧ p.2.1 = 0)} (fun p => F₀ p l) (fun p => F₁ p l)
      (fun p hp => ?_) (fun p hp => ?_) z
    · exact hp.imp (fun h => ⟨h.1, (hk2 p).1 ▸ h.2⟩) fun h => ⟨h.1, hk1 p h.2⟩
    · exact hp.imp (fun h => Or.inl ⟨h.1, (hk2 p).1.trans h.2⟩) fun h => h01 p h.2
  have hface₂ : IsFacePreserving Ψ₂ := fun z l => by
    refine hZ₂ {z | (z : Fin 4 → ℝ) l = 0}
      {p | (l = π 2 ∧ p.1 = 0) ∨ (l = π 3 ∧ p.2.1 = 0)} (fun p => F₁ p l) (fun p => F₂ p l)
      (fun p hp => ?_) (fun p hp => ?_) z
    · exact hp.imp (fun h => ⟨h.1, hk1' p h.2⟩) fun h => ⟨h.1, (hk2' p).1 ▸ h.2⟩
    · exact hp.symm.imp (fun h => Or.inr ⟨h.1, (hk2' p).1.trans h.2⟩) fun h => h12 p h.2
  have hlev₁ : ∀ a s : ℝ, (∀ p, affineValue h (c₀ p) = a ↔ (p.2.2 : ℝ) = s) →
      (∀ p, affineValue h (c₁ p) = a ↔ (p.2.2 : ℝ) = s) →
        ∀ z, affineValue h (Ψ₁ z) = a ↔ affineValue h z = a := fun a s e₀ e₁ =>
    hZ₁ {z | affineValue h z = a} {p | (p.2.2 : ℝ) = s} e₀ e₁
      (fun p hp => (congrArg Subtype.val (hk2 p).2).symm.trans hp)
      fun p hp => Or.inl ((congrArg Subtype.val (hk2 p).2).trans hp)
  have hlev₂ : ∀ a s : ℝ, (∀ p, affineValue h (c₁ p) = a ↔ (p.2.2 : ℝ) = s) →
      (∀ p, affineValue h (c₂ p) = a ↔ (p.2.2 : ℝ) = s) →
        ∀ z, affineValue h (Ψ₂ z) = a ↔ affineValue h z = a := fun a s e₀ e₁ =>
    hZ₂ {z | affineValue h z = a} {p | (p.2.2 : ℝ) = s} e₀ e₁
      (fun p hp => (congrArg Subtype.val (hk2' p).2).symm.trans hp)
      fun p hp => Or.inl ((congrArg Subtype.val (hk2' p).2).trans hp)
  let e : I × I × I → I × I × Icc (-m) (1 + m) := fun p =>
    (p.1, p.2.1, ⟨p.2.2, by linarith [p.2.2.2.1], by linarith [p.2.2.2.2]⟩)
  have he : ∀ p : I × I × I, projIcc (0 : ℝ) 1 zero_le_one (e p).2.2 = p.2.2 := fun p =>
    projIcc_val zero_le_one p.2.2
  have he' : ∀ p : I × I × I, ((e p).2.2 : ℝ) - projIcc (0 : ℝ) 1 zero_le_one (e p).2.2 = 0 :=
    fun p => by rw [he]; exact sub_self _
  refine ⟨Ψ₁.trans Ψ₂, m / 32, c₀ ∘ e, fun z l => (hface₂ _ l).trans (hface₁ z l),
    fun z => (hlev₂ _ _ b₁ b₂ _).trans (hlev₁ _ _ b₀ b₁ z),
    fun z => (hlev₂ _ _ t₁ t₂ _).trans (hlev₁ _ _ t₀ t₁ z), by positivity, by linarith,
    fun p hx hy => ?_, fun p => ⟨?_, ?_, ?_⟩⟩
  · have h1 : Ψ₁ (c₀ (e p)) = c₁ (e p) := hΨ₁ _ (hC' _ hx hy p.2.2.2)
    have h2 : Ψ₂ (c₁ (e p)) = c₂ (e p) := hΨ₂ _ (hB' _ hx hy p.2.2.2)
    show Ψ₂ (Ψ₁ (c₀ (e p))) = f p
    have hb : longBase false false (e p) = p := Prod.ext rfl (Prod.ext rfl (he p))
    rw [h1, h2]
    exact hh.ext (by rw [x₂, hb]; simp) (by rw [y₂, hb]; simp) (by rw [v₂, hb, he', add_zero])
  · rw [comp_apply, x₀, (hf.apply_eq_zero_iff _ _).2 (Or.inl ⟨rfl, rfl⟩), if_pos rfl]
    show 0 + m / 8 * (p.1 : ℝ) = _
    ring
  · rw [comp_apply, y₀, (hf.apply_eq_zero_iff _ _).2 (Or.inr ⟨rfl, rfl⟩), if_pos rfl]
    show 0 + m / 8 * (p.2.1 : ℝ) = _
    ring
  · rw [comp_apply, v₀, he', add_zero]
    exact congrArg (fun t => affineValue h (f (0, 0, t))) (he p)

end NormalSurface.Checks
