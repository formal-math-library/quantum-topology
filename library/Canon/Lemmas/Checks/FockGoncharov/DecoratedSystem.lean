import Canon.FockGoncharov.Atlas
import Canon.Lemmas.FockGoncharov.Cycles
import Canon.Lemmas.FockGoncharov.HoleRescaling
import Mathlib.Data.Fintype.Parity
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Twisted decorated local systems on a ribbon graph

The `A`-coordinates of Fock and Goncharov belong to twisted decorated `SL₂`-local systems on the
surface of a trivalent ribbon graph. The edges of the graph are dual to the sides of an ideal
triangulation, a decoration puts a vector of the plane at every corner of a triangle, and the
coordinate of an edge is the area spanned by the two vectors at the ends of its side. Here such
local systems are defined, and the coordinates are compared with `FockGoncharov.aFlip` and
`FockGoncharov.aAtlas`.

## Main definitions

* `Checks.LocalSystems.DecoratedSystem Γ K`: the twisted decorated local systems on the surface
  of `Γ`.
* `Checks.LocalSystems.DecoratedSystem.coordinate`: the coordinate of an edge.
* `Checks.LocalSystems.DecoratedSystem.chart`: the same local system on the triangulation that is
  reached by a sequence of flips.

## Main results

* `Checks.LocalSystems.exists_coordinate_eq`, `existsUnique_frame`: the coordinates that are not
  zero may be prescribed, and they determine the local system up to a unique isomorphism.
* `Checks.LocalSystems.DecoratedSystem.coordinate_flip`: a flip changes the coordinates by
  `aFlip`, the Ptolemy relation.
* `Checks.LocalSystems.exists_coordinate_chart_eq_aAtlas`: the functions of `aAtlas` are the
  coordinates of one local system over the field of rational functions, in all the charts.
-/

namespace Checks.LocalSystems

open FockGoncharov FockGoncharov.TrivalentRibbonGraph
open scoped MatrixGroups

variable {E K : Type*} [Field K]

/-- The area of the parallelogram of two vectors of the plane. -/
def area (v w : Fin 2 → K) : K := v 0 * w 1 - v 1 * w 0

/-- Matrices of determinant one keep the area. -/
theorem area_smul (g : SL(2, K)) (v w : Fin 2 → K) : area (g • v) (g • w) = area v w := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  simp only [area, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

/-- The negative of a matrix of determinant one acts by the negative. -/
theorem neg_smul_vec (g : SL(2, K)) (v : Fin 2 → K) : (-g) • v = -(g • v) := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]

/-- The entries of a matrix times a vector. -/
theorem smul_vec_apply (g : SL(2, K)) (v : Fin 2 → K) (i : Fin 2) :
    (g • v) i = g i 0 * v 0 + g i 1 * v 1 := by
  simp [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

/-- Two pairs of vectors with the same area, not zero, are carried into one another by exactly
one matrix of determinant one. -/
theorem existsUnique_smul_eq {v w v' w' : Fin 2 → K} (h : area v w = area v' w')
    (h0 : area v w ≠ 0) : ∃! g : SL(2, K), g • v = v' ∧ g • w = w' := by
  unfold area at *
  obtain ⟨g, hg⟩ : ∃ g : SL(2, K), (g : Matrix (Fin 2) (Fin 2) K) =
      !![(v' 0 * w 1 - w' 0 * v 1) / (v 0 * w 1 - v 1 * w 0),
        (w' 0 * v 0 - v' 0 * w 0) / (v 0 * w 1 - v 1 * w 0);
        (v' 1 * w 1 - w' 1 * v 1) / (v 0 * w 1 - v 1 * w 0),
        (w' 1 * v 0 - v' 1 * w 0) / (v 0 * w 1 - v 1 * w 0)] := by
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [Matrix.det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div,
      div_eq_one_iff_eq (mul_ne_zero h0 h0)]
    linear_combination -(v 0 * w 1 - v 1 * w 0) * h
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · funext i
    rw [smul_vec_apply, hg]
    fin_cases i <;> simp <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h0] <;> ring
  · funext i
    rw [smul_vec_apply, hg]
    fin_cases i <;> simp <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h0] <;> ring
  · rintro g' ⟨rfl, rfl⟩
    ext i j
    rw [hg]
    simp only [smul_vec_apply]
    fin_cases i <;> fin_cases j <;> simp <;> rw [eq_div_iff h0] <;> ring

/-- A twisted decorated `SL₂`-local system on the surface of the trivalent ribbon graph `Γ`, read
on the dual triangulation. A vertex of `Γ` is a triangle, whose fibre is the plane `K²`, and an edge
end `d` at this vertex is a side of the triangle; its two corners are the one before `d`, between
`Γ.rot⁻¹ d` and `d`, and the one after `d`, between `d` and `Γ.rot d`. The transport around a vertex
is `1`, and crossing an edge and coming back is `-1`. -/
structure DecoratedSystem (Γ : TrivalentRibbonGraph E) (K : Type*) [Field K] where
  /-- The transport across the edge of `d`, into the triangle of `d`. -/
  glue : E × Bool → SL(2, K)
  /-- The decoration at the corner before `d`, in the triangle of `d`. -/
  vec : E × Bool → Fin 2 → K
  /-- The local system is twisted. -/
  glue_mul_glue : ∀ d, glue d * glue (otherEnd d) = -1
  /-- The decoration of a hole is carried to itself along the hole. -/
  glue_smul_vec : ∀ d, glue d • vec (otherEnd d) = vec (Γ.rot d)

namespace DecoratedSystem

variable {Γ : TrivalentRibbonGraph E} (L : DecoratedSystem Γ K)

/-- The coordinate of an edge: the area of the decorations at the two ends of its side. -/
def coordinate (e : E) : K := area (L.vec (e, false)) (L.vec (Γ.rot (e, false)))

/-- The transport across an edge carries the decoration on the other side of the edge to the
negative of the decoration. -/
theorem glue_smul_vec_rot (d : E × Bool) :
    L.glue d • L.vec (Γ.rot (otherEnd d)) = -L.vec d := by
  have h := L.glue_smul_vec (otherEnd d)
  rw [otherEnd_otherEnd_eq] at h
  rw [← h, ← mul_smul, L.glue_mul_glue, neg_smul_vec, one_smul]

/-- The coordinate of an edge may be read in the triangles at both its ends. -/
theorem area_vec (d : E × Bool) : area (L.vec d) (L.vec (Γ.rot d)) = L.coordinate d.1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · have h1 := L.glue_smul_vec (e, false)
    have h2 := L.glue_smul_vec_rot (e, false)
    change L.glue (e, false) • L.vec (e, true) = _ at h1
    change L.glue (e, false) • L.vec (Γ.rot (e, true)) = _ at h2
    rw [← area_smul (L.glue (e, false)), h1, h2]
    simp only [coordinate, area, Pi.neg_apply]
    ring

end DecoratedSystem

section Existence

variable (Γ : TrivalentRibbonGraph E)

/-- Every triangle has three vectors at its corners with given areas along the sides. -/
theorem exists_vec (a : E → K) (ha : ∀ e, a e ≠ 0) :
    ∃ vec : E × Bool → Fin 2 → K, ∀ d, area (vec d) (vec (Γ.rot d)) = a d.1 := by
  classical
  let s := Equiv.Perm.SameCycle.setoid Γ.rot
  obtain ⟨b, hb⟩ : ∃ b : E × Bool → E × Bool, ∀ d, b d = Quotient.out (Quotient.mk s d) :=
    ⟨_, fun _ => rfl⟩
  have hrot (d : E × Bool) : b (Γ.rot d) = b d := by
    rw [hb, hb]
    exact congrArg Quotient.out
      (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)))
  have hmem (d : E × Bool) : d = b d ∨ d = Γ.rot (b d) ∨ d = Γ.rot (Γ.rot (b d)) := by
    have h1 : Γ.rot.SameCycle (b d) d := by
      rw [hb]
      exact Quotient.mk_out (s := s) d
    generalize b d = c at h1
    have h2 := apply_eq_of_sameCycle
      (f := fun x => x = c ∨ x = Γ.rot c ∨ x = Γ.rot (Γ.rot c)) (fun x => propext ?_) h1
    · exact h2 ▸ Or.inl rfl
    · have h3 : Γ.rot x = c ↔ x = Γ.rot (Γ.rot c) := by
        rw [← Γ.rot.injective.eq_iff (a := x), Γ.rot_rot_rot]
      rw [h3, Γ.rot.injective.eq_iff, Γ.rot.injective.eq_iff]
      tauto
  have hne (d : E × Bool) : Γ.rot (Γ.rot d) ≠ d := fun e =>
    Γ.rot_ne d (by simpa only [e] using Γ.rot_rot_rot d)
  refine ⟨fun d => if d = b d then ![1, 0] else if d = Γ.rot (b d) then ![0, a (b d).1] else
    ![-(a (Γ.rot (b d)).1 / a (b d).1), -a (Γ.rot (Γ.rot (b d))).1], fun d => ?_⟩
  have h0 := ha (b d).1
  have h1 := hmem d
  simp only [hrot]
  generalize b d = c at h0 h1
  obtain rfl | rfl | rfl := h1
  · simp [area, Γ.rot_ne]
  · simp only [hne, ↓reduceIte, Γ.rot_ne]
    simp [area, mul_div_cancel₀ _ h0]
  · simp [area, Γ.rot_ne, hne, Γ.rot_rot_rot]

/-- **The coordinates may be prescribed.** Every family of non-zero numbers on the edges is the
family of coordinates of a twisted decorated local system. -/
theorem exists_coordinate_eq (a : E → K) (ha : ∀ e, a e ≠ 0) :
    ∃ L : DecoratedSystem Γ K, L.coordinate = a := by
  obtain ⟨vec, hvec⟩ := exists_vec Γ a ha
  have h0 (d : E × Bool) : area (vec d) (vec (Γ.rot d)) ≠ 0 := (hvec d).symm ▸ ha d.1
  have h1 (d : E × Bool) : ∃ g : SL(2, K),
      g • vec (otherEnd d) = vec (Γ.rot d) ∧ g • vec (Γ.rot (otherEnd d)) = -vec d := by
    refine (existsUnique_smul_eq ?_ (h0 (otherEnd d))).exists
    rw [hvec, show (otherEnd d).1 = d.1 from rfl, ← hvec d]
    simp only [area, Pi.neg_apply]
    ring
  choose glue hl hr using h1
  refine ⟨⟨glue, vec, fun d => ?_, hl⟩, funext fun e => hvec (e, false)⟩
  have hl' := hl (otherEnd d)
  have hr' := hr (otherEnd d)
  rw [otherEnd_otherEnd_eq] at hl' hr'
  have h2 : area (-vec d) (-vec (Γ.rot d)) = area (vec d) (vec (Γ.rot d)) := by
    simp only [area, Pi.neg_apply]
    ring
  refine (existsUnique_smul_eq h2.symm (h0 d)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [mul_smul, hl', hr]
  · rw [mul_smul, hr', smul_neg, hl]
  · rw [neg_smul_vec, one_smul]
  · rw [neg_smul_vec, one_smul]

end Existence

namespace DecoratedSystem

variable {Γ : TrivalentRibbonGraph E}

/-- The three decorations at a triangle are linearly dependent, with the coordinates of the
opposite sides as coefficients. -/
theorem vec_relation (L : DecoratedSystem Γ K) (d : E × Bool) :
    L.coordinate d.1 • L.vec (Γ.rot (Γ.rot d)) =
      -(L.coordinate (Γ.rot d).1 • L.vec d +
        L.coordinate (Γ.rot (Γ.rot d)).1 • L.vec (Γ.rot d)) := by
  rw [← L.area_vec d, ← L.area_vec (Γ.rot d), ← L.area_vec (Γ.rot (Γ.rot d)), Γ.rot_rot_rot]
  funext i
  fin_cases i <;> simp [area] <;> ring

/-- **The coordinates determine the local system.** Two twisted decorated local systems with the
same coordinates, none of them zero, are carried into one another by exactly one family of changes
of frame of the triangles. -/
theorem existsUnique_frame (L L' : DecoratedSystem Γ K) (h : L.coordinate = L'.coordinate)
    (h0 : ∀ e, L.coordinate e ≠ 0) :
    ∃! g : E × Bool → SL(2, K), (∀ d, g (Γ.rot d) = g d) ∧ (∀ d, g d • L.vec d = L'.vec d) ∧
      ∀ d, L'.glue d * g (otherEnd d) = g d * L.glue d := by
  have ha (d : E × Bool) : area (L.vec d) (L.vec (Γ.rot d)) =
      area (L'.vec d) (L'.vec (Γ.rot d)) := by
    rw [L.area_vec, L'.area_vec, h]
  have h0' (d : E × Bool) : area (L.vec d) (L.vec (Γ.rot d)) ≠ 0 := by
    rw [L.area_vec]
    exact h0 _
  have hu (d : E × Bool) := existsUnique_smul_eq (ha d) (h0' d)
  choose g hg using fun d => (hu d).exists
  have hrot (d : E × Bool) : g (Γ.rot d) = g d := by
    refine (hu (Γ.rot d)).unique (hg _) ⟨(hg d).2, ?_⟩
    refine smul_right_injective _ (h0 d.1) ?_
    change L.coordinate d.1 • g d • L.vec _ = L.coordinate d.1 • L'.vec _
    rw [← smul_comm (g d), L.vec_relation, h, L'.vec_relation, smul_neg, smul_add,
      smul_comm (g d), smul_comm (g d), (hg d).1, (hg d).2]
  refine ⟨g, ⟨hrot, fun d => (hg d).1, fun d => ?_⟩, fun g' hg' => funext fun d => ?_⟩
  · have h1 : area (L.vec (otherEnd d)) (L.vec (Γ.rot (otherEnd d))) =
        area (L'.vec (Γ.rot d)) (-L'.vec d) := by
      rw [L.area_vec, show (otherEnd d).1 = d.1 from rfl, h, ← L'.area_vec d]
      simp only [area, Pi.neg_apply]
      ring
    refine (existsUnique_smul_eq h1 (h0' _)).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rw [mul_smul, (hg _).1, L'.glue_smul_vec]
    · rw [mul_smul, (hg _).2, L'.glue_smul_vec_rot]
    · rw [mul_smul, L.glue_smul_vec, (hg d).2]
    · rw [mul_smul, L.glue_smul_vec_rot, smul_neg, (hg d).1]
  · exact (hu d).unique ⟨hg'.2.1 d, hg'.1 d ▸ hg'.2.1 (Γ.rot d)⟩ (hg d)

end DecoratedSystem

section Flip

variable [DecidableEq E] (Γ : TrivalentRibbonGraph E) {k : E}

omit [DecidableEq E] in
/-- An end of another edge is not an end of `k`. -/
theorem ne_of_fst_ne {d : E × Bool} {b : Bool} (h : d.1 ≠ k) : d ≠ (k, b) :=
  fun e => h (congrArg Prod.fst e)

omit [DecidableEq E] in
/-- The six edge ends at the two vertices of an edge that is not a loop are different. -/
theorem nodup_ends (h : ¬ Γ.IsLoop k) :
    [(k, false), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)), (k, true), Γ.rot (k, true),
      Γ.rot (Γ.rot (k, true))].Nodup := by
  have h1 : Γ.rot (k, false) ≠ (k, true) := fun e => h (Or.inl e)
  have h2 : Γ.rot (k, true) ≠ (k, false) := fun e => h (Or.inr e)
  have h3 : Γ.rot (Γ.rot (k, false)) ≠ (k, true) := fun e => h2 (by rw [← e, Γ.rot_rot_rot])
  have h4 : Γ.rot (Γ.rot (k, true)) ≠ (k, false) := fun e => h1 (by rw [← e, Γ.rot_rot_rot])
  have h5 (d : E × Bool) : Γ.rot (Γ.rot d) ≠ d := fun e =>
    Γ.rot_ne d (by simpa only [e] using Γ.rot_rot_rot d)
  simp [h1, h3, (h5 _).symm, (Γ.rot_ne _).symm, h2.symm, h4.symm]

/-- The vertices of the flipped graph. Let the ends at the two vertices of `k` be
`(k, false), p, q` and `(k, true), r, s`; then the flipped graph has the vertices
`(k, false), q, r` and `(k, true), s, p`, and its other vertices are those of `Γ`. -/
theorem rot_flip (h : ¬ Γ.IsLoop k) :
    (Γ.flip k).rot (k, false) = Γ.rot (Γ.rot (k, false)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, false))) = Γ.rot (k, true) ∧
    (Γ.flip k).rot (Γ.rot (k, true)) = (k, false) ∧
    (Γ.flip k).rot (k, true) = Γ.rot (Γ.rot (k, true)) ∧
    (Γ.flip k).rot (Γ.rot (Γ.rot (k, true))) = Γ.rot (k, false) ∧
    (Γ.flip k).rot (Γ.rot (k, false)) = (k, true) ∧
    ∀ d ∉ [(k, false), Γ.rot (k, false), Γ.rot (Γ.rot (k, false)), (k, true), Γ.rot (k, true),
      Γ.rot (Γ.rot (k, true))], (Γ.flip k).rot d = Γ.rot d := by
  have hn := nodup_ends Γ h
  have hp := Γ.rot_rot_rot (k, false)
  have hr := Γ.rot_rot_rot (k, true)
  have hi := Γ.rot.injective
  have hc (g : Equiv.Perm (E × Bool)) (x : E × Bool) : (Γ.conj g).rot (g x) = g (Γ.rot x) := by
    simp [conj]
  rw [show Γ.flip k = _ from if_neg h]
  generalize hp' : Γ.rot (k, false) = p at *
  generalize hr' : Γ.rot (k, true) = r at *
  generalize hq : Γ.rot p = q at *
  generalize hs : Γ.rot r = s at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn ⊢
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hn
  generalize hg : Equiv.swap p q * Equiv.swap q r * Equiv.swap r s = g
  have g1 : g p = q := by
    rw [← hg]; simp [Equiv.swap_apply_of_ne_of_ne, n6, n8, n9]
  have g2 : g q = r := by
    rw [← hg]; simp [Equiv.swap_apply_of_ne_of_ne, n11, n12, Ne.symm n8, Ne.symm n11]
  have g3 : g r = s := by
    rw [← hg]; simp [Equiv.swap_apply_of_ne_of_ne, Ne.symm n9, Ne.symm n12, Ne.symm n15]
  have g4 : g s = p := by
    rw [← hg]; simp
  have g5 (x : E × Bool) (h1 : x ≠ p) (h2 : x ≠ q) (h3 : x ≠ r) (h4 : x ≠ s) : g x = x := by
    rw [← hg]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
  have g6 := g5 _ n1 n2 n4 n5
  have g7 := g5 _ (Ne.symm n7) (Ne.symm n10) n13 n14
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun d hd => ?_⟩
  · simpa only [g6, hp', g1] using hc g (k, false)
  · simpa only [g1, hq, g2] using hc g p
  · simpa only [g2, hp, g6] using hc g q
  · simpa only [g7, hr', g3] using hc g (k, true)
  · simpa only [g3, hs, g4] using hc g r
  · simpa only [g4, hr, g7] using hc g s
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hd
    have e := hc g d
    rwa [g5 d d2 d3 d5 d6, g5 (Γ.rot d) (fun e => d1 (hi (e.trans hp'.symm)))
      (fun e => d2 (hi (e.trans hq.symm))) (fun e => d4 (hi (e.trans hr'.symm)))
      (fun e => d5 (hi (e.trans hs.symm)))] at e

end Flip

namespace DecoratedSystem

variable [DecidableEq E] {Γ : TrivalentRibbonGraph E} (L : DecoratedSystem Γ K) (k : E)

/-- The change of frame at the edge end `d` when the two triangles at `k` are joined to a
quadrilateral that has the frame of the triangle of `(k, false)`, and the quadrilateral is cut along
its other diagonal. -/
def flipFrame (d : E × Bool) : SL(2, K) :=
  if d = Γ.rot (k, true) then -L.glue (k, false)
  else if d = Γ.rot (Γ.rot (k, true)) then L.glue (k, false) else 1

/-- The decorations at the corners of the triangulation after the flip at `k`. -/
def flipVec (d : E × Bool) : Fin 2 → K :=
  if d = (k, false) then -(L.glue (k, false) • L.vec (Γ.rot (Γ.rot (k, true))))
  else if d = (k, true) then L.vec (Γ.rot (Γ.rot (k, false)))
  else L.flipFrame k d • L.vec d

variable {k}

/-- The decoration after a side other than `k` is carried along by the change of frame. -/
theorem flipVec_rot (h : ¬ Γ.IsLoop k) (d : E × Bool) (hd : d.1 ≠ k) :
    L.flipVec k ((Γ.flip k).rot d) = L.flipFrame k d • L.vec (Γ.rot d) := by
  have hn := nodup_ends Γ h
  obtain ⟨-, e2, e3, -, e5, e6, e7⟩ := rot_flip Γ h
  have hp := Γ.rot_rot_rot (k, false)
  have hr := Γ.rot_rot_rot (k, true)
  have hi := Γ.rot.injective
  have v1 := L.glue_smul_vec (k, false)
  have v2 := L.glue_smul_vec_rot (k, false)
  change L.glue (k, false) • L.vec (k, true) = _ at v1
  change L.glue (k, false) • L.vec (Γ.rot (k, true)) = _ at v2
  have d1 : d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have d4 : d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  unfold flipVec flipFrame
  generalize hp' : Γ.rot (k, false) = p at *
  generalize hr' : Γ.rot (k, true) = r at *
  generalize hq : Γ.rot p = q at *
  generalize hs : Γ.rot r = s at *
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn e7
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨n6, n7, n8, n9⟩, ⟨n10, n11, n12⟩, ⟨n13, n14⟩, n15⟩ := hn
  by_cases dp : d = p
  · subst dp
    rw [e6, hq, if_neg (Ne.symm n3), if_pos rfl, if_neg n8, if_neg n9, one_smul]
  by_cases dq : d = q
  · subst dq
    rw [e2, hp, if_neg (Ne.symm n4), if_neg (Ne.symm n13), if_pos rfl, if_neg n11, if_neg n12,
      one_smul, neg_smul_vec, v2, neg_neg]
  by_cases dr : d = r
  · subst dr
    rw [e3, hs, if_pos rfl, if_pos rfl, neg_smul_vec]
  by_cases ds : d = s
  · subst ds
    rw [e5, hr, if_neg (Ne.symm n1), if_neg n7, if_neg n8, if_neg n9, if_neg (Ne.symm n15),
      if_pos rfl, one_smul, v1]
  rw [e7 d ⟨d1, dp, dq, d4, dr, ds⟩, if_neg dr, if_neg ds,
    if_neg fun e => dq (hi (e.trans hp.symm)), if_neg fun e => ds (hi (e.trans hr.symm)),
    if_neg fun e => d4 (hi (e.trans hr'.symm)), if_neg fun e => dr (hi (e.trans hs.symm))]

/-- The same local system on the graph flipped at an edge that is not a loop. -/
def flipOfNot (h : ¬ Γ.IsLoop k) : DecoratedSystem (Γ.flip k) K where
  glue d := if d = (k, false) then 1 else if d = (k, true) then -1
    else L.flipFrame k d * L.glue d * (L.flipFrame k (otherEnd d))⁻¹
  vec := L.flipVec k
  glue_mul_glue d := by
    by_cases hd : d.1 = k
    · obtain ⟨e, b⟩ := d
      subst hd
      cases b <;> simp [otherEnd]
    · have hd' : (otherEnd d).1 ≠ k := hd
      have h3 := L.glue_mul_glue d
      rw [if_neg (ne_of_fst_ne hd), if_neg (ne_of_fst_ne hd), if_neg (ne_of_fst_ne hd'),
        if_neg (ne_of_fst_ne hd'), otherEnd_otherEnd_eq]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc (L.glue _), h3]
      simp
  glue_smul_vec d := by
    by_cases hd : d.1 = k
    · obtain ⟨e, b⟩ := d
      subst hd
      obtain ⟨r1, -, -, r4, -⟩ := rot_flip Γ h
      have hn := nodup_ends Γ h
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true] at hn
      obtain ⟨⟨-, n2, n3, -, n5⟩, -, ⟨n10, n11, n12⟩, ⟨-, n14⟩, n15⟩ := hn
      cases b
      · rw [r1, if_pos rfl, one_smul]
        change L.flipVec e (e, true) = _
        simp only [flipVec, flipFrame, if_neg (Ne.symm n3), ↓reduceIte, if_neg (Ne.symm n2),
          if_neg n10, if_neg n11, if_neg n12, one_smul]
      · rw [r4, if_neg (Ne.symm n3), if_pos rfl, neg_smul_vec, one_smul]
        change -L.flipVec e (e, false) = _
        simp only [flipVec, flipFrame, ↓reduceIte, neg_neg, if_neg (Ne.symm n5),
          if_neg (Ne.symm n14), if_neg (Ne.symm n15)]
    · have hd' : (otherEnd d).1 ≠ k := hd
      rw [if_neg (ne_of_fst_ne hd), if_neg (ne_of_fst_ne hd), L.flipVec_rot h _ hd,
        ← L.glue_smul_vec, flipVec, if_neg (ne_of_fst_ne hd'), if_neg (ne_of_fst_ne hd'),
        ← mul_smul, inv_mul_cancel_right, mul_smul]

/-- The coordinates after the flip at an edge that is not a loop. -/
theorem coordinate_flipOfNot (h : ¬ Γ.IsLoop k) (hk : L.coordinate k ≠ 0) :
    (L.flipOfNot h).coordinate = aFlip Γ k L.coordinate := by
  funext e
  rw [aFlip, if_neg h]
  by_cases he : e = k
  · subst he
    rw [Function.update_self, eq_div_iff hk]
    have v1 := L.glue_smul_vec (e, false)
    have v2 := L.glue_smul_vec_rot (e, false)
    change L.glue (e, false) • L.vec (e, true) = _ at v1
    change L.glue (e, false) • L.vec (Γ.rot (e, true)) = _ at v2
    have v3 : L.flipVec e ((Γ.flip e).rot (e, false)) = L.vec (Γ.rot (Γ.rot (e, false))) := by
      refine ((L.flipOfNot h).glue_smul_vec (e, false)).symm.trans ?_
      simp [flipOfNot, otherEnd, flipVec]
    change area (L.flipVec e (e, false)) (L.flipVec e ((Γ.flip e).rot (e, false))) * _ = _
    rw [v3, flipVec, if_pos rfl, ← L.area_vec (Γ.rot (e, false)),
      ← L.area_vec (Γ.rot (Γ.rot (e, false))), ← L.area_vec (Γ.rot (e, true)),
      ← L.area_vec (Γ.rot (Γ.rot (e, true))), Γ.rot_rot_rot, Γ.rot_rot_rot,
      ← area_smul (L.glue (e, false)) (L.vec (Γ.rot (e, true))),
      ← area_smul (L.glue (e, false)) (L.vec (Γ.rot (Γ.rot (e, true)))), v1, v2, coordinate]
    simp only [area, Pi.neg_apply]
    ring
  · rw [Function.update_of_ne he]
    change area (L.flipVec k (e, false)) (L.flipVec k ((Γ.flip k).rot (e, false))) = _
    rw [L.flipVec_rot h _ he, flipVec, if_neg (ne_of_fst_ne he), if_neg (ne_of_fst_ne he),
      area_smul]
    rfl

variable (k) in
/-- The same local system on the flipped graph. -/
def flip : DecoratedSystem (Γ.flip k) K :=
  if h : Γ.IsLoop k then
    { glue := L.glue
      vec := L.vec
      glue_mul_glue := L.glue_mul_glue
      glue_smul_vec := fun d => by
        rw [show Γ.flip k = Γ from if_pos h]
        exact L.glue_smul_vec d }
  else L.flipOfNot h

/-- **The Ptolemy relation.** A flip changes the coordinates of a twisted decorated local system by
`aFlip`, the formula (12.10) of Fock and Goncharov. -/
theorem coordinate_flip (hk : L.coordinate k ≠ 0) :
    (L.flip k).coordinate = aFlip Γ k L.coordinate := by
  by_cases h : Γ.IsLoop k
  · funext e
    rw [aFlip, if_pos h, flip, dif_pos h]
    change area (L.vec _) (L.vec ((Γ.flip k).rot _)) = _
    rw [show Γ.flip k = Γ from if_pos h]
    rfl
  · rw [flip, dif_neg h, L.coordinate_flipOfNot h hk]

/-- The same local system on the graph reached by the flips of a list of edges. -/
def chart : {Γ : TrivalentRibbonGraph E} → DecoratedSystem Γ K → (w : List E) →
    DecoratedSystem (w.foldl (fun Γ k => Γ.flip k) Γ) K
  | _, L, [] => L
  | _, L, k :: w => (L.flip k).chart w

/-- The coordinates of a twisted decorated local system in the chart reached by the flips of `w` are
given by `aChart`, if no coordinate in these charts is zero. -/
theorem coordinate_chart {Γ : TrivalentRibbonGraph E} (L : DecoratedSystem Γ K)
    (h : ∀ w e, aChart Γ L.coordinate w e ≠ 0) (w : List E) :
    (L.chart w).coordinate = aChart Γ L.coordinate w := by
  induction w generalizing Γ with
  | nil => rfl
  | cons k w ih =>
    have hk := L.coordinate_flip (h [] k)
    refine (ih (L.flip k) fun w e => ?_).trans ?_
    · rw [hk]
      exact h (k :: w) e
    · rw [hk]
      rfl

end DecoratedSystem

/-- **The charts of `aAtlas` are coordinates of local systems.** There is a twisted decorated local
system over the field of rational functions whose coordinates, in the chart reached by any
sequence of flips, are the functions of `aAtlas`. -/
theorem exists_coordinate_chart_eq_aAtlas [DecidableEq E] (Γ : TrivalentRibbonGraph E) :
    ∃ L : DecoratedSystem Γ (FractionRing (MvPolynomial E ℤ)),
      ∀ w, (L.chart w).coordinate = aAtlas Γ w := by
  have hpos (w : List E) (e : E) : aChart Γ coord w e ≠ 0 :=
    (isPositiveIn_aChart Γ (fun e => IsPositiveIn.coord e) w e).ne_zero_of_coord
  obtain ⟨L, hL⟩ := exists_coordinate_eq Γ coord (hpos [])
  exact ⟨L, fun w => (L.coordinate_chart (hL ▸ hpos) w).trans (by rw [hL]; rfl)⟩

end Checks.LocalSystems
