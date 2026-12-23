/-
The signs of the crossings of a drawn diagram: pictures and changes of orientation.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Determinant

/-!
# The sign of a crossing and the orientation

A crossing of a drawn diagram is positive exactly when some affine change of the plane that keeps
the orientation of the plane turns it into the usual picture, in which both strands point up and
the strand from the lower left to the upper right passes over.  Reversing some components of a
diagram changes the signs of those crossings at which exactly one strand is reversed.  So the sign
of a crossing of a component with itself does not depend on the orientations of the components,
while the sign of a crossing of two components does.

## Main definitions

* `Checks.CrossingSigns.IsPicture`: the usual picture of a crossing.
* `Checks.CrossingSigns.OnOneComponent`: two segments of one component.
* `Checks.CrossingSigns.reorient`: the diagram with some components reversed.

## Main results

* `Checks.CrossingSigns.isPositive_iff_exists_picture`,
  `Checks.CrossingSigns.not_isPositive_iff_exists_picture`: the signs are those of the pictures.
* `Checks.CrossingSigns.isPositive_reorient`: the signs after reversing some components.
* `Checks.CrossingSigns.isPositive_reverse`: reversing everything keeps all signs.
* `Checks.CrossingSigns.forall_isPositive_reorient`: which signs are independent of orientations.
* `Checks.CrossingSigns.sum_sign`: the sum of the signs counts positive less negative crossings.
-/

open GlFoam Module

namespace Checks.CrossingSigns

/-! ### The pictures -/

/-- A linear map multiplies the determinant of two vectors by its own. -/
theorem det2_map (f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (u v : ℝ × ℝ) :
    det2 (f u) (f v) = LinearMap.det f * det2 u v := by
  have h : ∀ x y : ℝ × ℝ, det2 x y = (Basis.finTwoProd ℝ).det ![x, y] := fun x y => by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [det2, Basis.toMatrix_apply]
    ring
  rw [h, h, ← Basis.det_comp]
  congr 1
  ext i : 1
  fin_cases i <;> rfl

/-- The directed segments from `p` to `q` and from `r` to `s` are the strands of the usual picture
of a crossing: they point up and cross at the origin, the first on its way from the lower left to
the upper right, the second on its way from the lower right to the upper left. -/
def IsPicture (p q r s : ℝ × ℝ) : Prop :=
  ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    p = (-a, -a) ∧ q = (b, b) ∧ r = (c, -c) ∧ s = (-d, d)

/-- In the usual picture the second strand crosses the first from its right to its left. -/
theorem IsPicture.det2_pos {p q r s : ℝ × ℝ} (h : IsPicture p q r s) :
    0 < det2 (q - p) (s - r) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl, rfl, rfl, rfl⟩ := h
  simp only [det2, Prod.fst_sub, Prod.snd_sub]
  nlinarith [mul_pos (add_pos ha hb) (add_pos hc hd)]

/-- Of two segments that cross, the second runs from the right to the left of the first exactly
when an affine change of the plane that keeps the orientation turns them into the usual picture. -/
theorem det2_pos_iff_exists_picture {p q r s : ℝ × ℝ}
    (hx : (openSegment ℝ p q ∩ openSegment ℝ r s).Nonempty) :
    0 < det2 (q - p) (s - r) ↔ ∃ φ : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ,
      0 < LinearMap.det (φ.linear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧ IsPicture (φ p) (φ q) (φ r) (φ s) := by
  obtain ⟨x, ⟨a, b, ha, hb, hab, hpq⟩, ⟨c, d, hc, hd, hcd, hrs⟩⟩ := hx
  constructor
  · set u := q - p with hu
    set v := s - r with hv
    intro h
    have hδ : det2 u v ≠ 0 := h.ne'
    let L : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun z => ((det2 z v - det2 u z) / det2 u v, (det2 z v + det2 u z) / det2 u v)
        map_add' := fun y z => by ext <;> simp [det2] <;> ring
        map_smul' := fun t z => by ext <;> simp [det2] <;> ring
        invFun := fun w => ((w.1 + w.2) / 2) • u + ((w.2 - w.1) / 2) • v
        left_inv := fun z => by ext <;> simp <;> field_simp <;> simp [det2] <;> ring
        right_inv := fun w => by ext <;> simp <;> rw [div_eq_iff hδ] <;> simp [det2] <;> ring }
    have hLu : L u = (1, 1) := by
      ext <;> simp [L, hδ, show det2 u u = 0 by simp [det2]; ring]
    have hLv : L v = (-1, 1) := by
      ext <;> simp [L, hδ, show det2 v v = 0 by simp [det2]; ring]
    have key : ∀ {y z w : ℝ × ℝ} (t : ℝ), L w = z → y - x = t • w → L (y - x) = t • z :=
      fun t hz hy => by rw [hy, map_smul, hz]
    refine ⟨(AffineEquiv.vaddConst ℝ x).symm.trans L.toAffineEquiv, ?_,
      b, a, d, c, hb, ha, hd, hc, ?_, ?_, ?_, ?_⟩
    · have hdet := det2_map (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) u v
      rw [LinearEquiv.coe_coe, hLu, hLv, show det2 (1, 1) (-1, 1) = 2 by norm_num [det2]] at hdet
      exact pos_of_mul_pos_left (hdet ▸ two_pos) h.le
    · refine (key (-b) hLu ?_).trans (by simp)
      rw [← hpq, hu]
      match_scalars <;> linarith
    · refine (key a hLu ?_).trans (by simp)
      rw [← hpq, hu]
      match_scalars <;> linarith
    · refine (key (-d) hLv ?_).trans (by simp)
      rw [← hrs, hv]
      match_scalars <;> linarith
    · refine (key c hLv ?_).trans (by simp)
      rw [← hrs, hv]
      match_scalars <;> linarith
  · rintro ⟨φ, hφ, h⟩
    have hd : ∀ y z : ℝ × ℝ, φ y - φ z = φ.linear (y - z) := fun y z =>
      (φ.toAffineMap.linearMap_vsub y z).symm
    have := h.det2_pos
    rw [hd, hd, ← LinearEquiv.coe_coe, det2_map] at this
    exact pos_of_mul_pos_right this hφ.le

variable (D : DrawnDiagram) (c : Fin D.numCrossings)

/-- **A positive crossing is one that looks like the picture of a positive crossing**: an affine
change of the plane that keeps the orientation makes both strands point up, the over strand going
from the lower left to the upper right. -/
theorem isPositive_iff_exists_picture :
    D.IsPositive c ↔ ∃ φ : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ,
      0 < LinearMap.det (φ.linear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
      IsPicture (φ (D.tail (D.overEdge c))) (φ (D.head (D.overEdge c)))
        (φ (D.tail (D.underEdge c))) (φ (D.head (D.underEdge c))) :=
  det2_pos_iff_exists_picture (D.crosses c).2

/-- **A crossing that is not positive looks like the picture of a negative crossing**: an affine
change of the plane that keeps the orientation makes both strands point up, the under strand going
from the lower left to the upper right. -/
theorem not_isPositive_iff_exists_picture :
    ¬ D.IsPositive c ↔ ∃ φ : (ℝ × ℝ) ≃ᵃ[ℝ] ℝ × ℝ,
      0 < LinearMap.det (φ.linear : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) ∧
      IsPicture (φ (D.tail (D.underEdge c))) (φ (D.head (D.underEdge c)))
        (φ (D.tail (D.overEdge c))) (φ (D.head (D.overEdge c))) := by
  rw [← det2_pos_iff_exists_picture (Set.inter_comm _ _ ▸ (D.crosses c).2),
    DrawnDiagram.IsPositive, not_lt, (D.crosses c).1.le_iff_lt]
  simp only [det2]
  constructor <;> intro h <;> linarith

/-! ### Changes of orientation -/

/-- Two segments lie on one component: one comes from one to the other by going on to the next
segment and back to the one before. -/
def OnOneComponent (e e' : Fin D.numEdges) : Prop :=
  Relation.EqvGen (fun x y => D.tail y = D.head x) e e'

variable {D}

/-- The diagram with some of its components reversed: those whose segments form the set `S`. -/
noncomputable def reorient (S : Set (Fin D.numEdges))
    (hS : ∀ e e', D.tail e' = D.head e → (e' ∈ S ↔ e ∈ S)) : DrawnDiagram :=
  open Classical in
  { D with
    tail := fun e => if e ∈ S then D.head e else D.tail e
    head := fun e => if e ∈ S then D.tail e else D.head e
    tail_ne_head := fun e => by
      split_ifs
      exacts [(D.tail_ne_head e).symm, D.tail_ne_head e]
    existsUnique_next := fun e => by
      obtain ⟨n, hn, hn'⟩ := D.existsUnique_next e
      obtain ⟨m, hm, hm'⟩ := D.existsUnique_prev e
      by_cases he : e ∈ S
      · refine ⟨m, ?_, fun e' h => ?_⟩ <;> grind
      · refine ⟨n, ?_, fun e' h => ?_⟩ <;> grind
    existsUnique_prev := fun e => by
      obtain ⟨n, hn, hn'⟩ := D.existsUnique_next e
      obtain ⟨m, hm, hm'⟩ := D.existsUnique_prev e
      by_cases he : e ∈ S
      · refine ⟨n, ?_, fun e' h => ?_⟩ <;> grind
      · refine ⟨m, ?_, fun e' h => ?_⟩ <;> grind
    colour_next := fun e e' h => by
      obtain ⟨n, hn, -⟩ := D.existsUnique_next e
      obtain ⟨m, hm, -⟩ := D.existsUnique_prev e
      have := D.colour_next e e'
      have := D.colour_next e' e
      grind
    crosses := fun c => by
      obtain ⟨hd, hx⟩ := D.crosses c
      refine ⟨fun h => hd ?_, ?_⟩
      · simp only [det2, Prod.fst_sub, Prod.snd_sub] at h ⊢
        split_ifs at h <;> linarith
      · split_ifs <;> simpa only [openSegment_symm] using hx
    meet := fun e e' h hc => by
      have := D.meet e e' h hc
      split_ifs <;> simpa only [segment_symm, Set.pair_comm] using this
    quad_edge := fun c e h1 h2 => by
      have := D.quad_edge c e h1 h2
      split_ifs <;> simpa only [segment_symm, Set.pair_comm, Set.insert_comm] using this
    quad_quad := fun c c' h => by
      have := D.quad_quad c c' h
      split_ifs <;> simpa only [Set.pair_comm, Set.insert_comm] using this }

variable {c}

/-- **The signs after a change of orientation**: reversing some components changes the sign of a
crossing exactly when it reverses one of the two strands and not the other. -/
theorem isPositive_reorient (S : Set (Fin D.numEdges))
    (hS : ∀ e e', D.tail e' = D.head e → (e' ∈ S ↔ e ∈ S)) :
    (reorient S hS).IsPositive c ↔
      (D.IsPositive c ↔ (D.overEdge c ∈ S ↔ D.underEdge c ∈ S)) := by
  have hd := (D.crosses c).1
  simp only [reorient, DrawnDiagram.IsPositive, det2, Prod.fst_sub, Prod.snd_sub] at hd ⊢
  split_ifs with h1 h2 h2 <;> simp only [h1, h2] <;> grind

/-- **The sign of a crossing does not change if the orientation is reversed.** -/
theorem isPositive_reverse :
    (reorient (D := D) Set.univ fun _ _ _ => by simp).IsPositive c ↔ D.IsPositive c :=
  (isPositive_reorient _ _).trans (by simp)

/-- Segments of one component are reversed together. -/
theorem OnOneComponent.mem_iff {e e' : Fin D.numEdges} (h : OnOneComponent D e e')
    {S : Set (Fin D.numEdges)} (hS : ∀ e e', D.tail e' = D.head e → (e' ∈ S ↔ e ∈ S)) :
    e ∈ S ↔ e' ∈ S := by
  induction h with
  | rel x y h => exact (hS x y h).symm
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ h1 h2 => exact h1.trans h2

/-- **The choice of orientation matters at the crossings of two components**, and at no others: the
sign of a crossing is the same for all orientations of the components exactly when both strands lie
on one component. -/
theorem forall_isPositive_reorient :
    (∀ (S : Set (Fin D.numEdges)) (hS : ∀ e e', D.tail e' = D.head e → (e' ∈ S ↔ e ∈ S)),
      (reorient S hS).IsPositive c ↔ D.IsPositive c) ↔
      OnOneComponent D (D.overEdge c) (D.underEdge c) := by
  refine ⟨fun h => ?_, fun h S hS => (isPositive_reorient S hS).trans (by simp [h.mem_iff hS])⟩
  have h := h {e | OnOneComponent D (D.overEdge c) e} fun e e' he =>
    ⟨fun h' => h'.trans _ _ _ (.symm _ _ (.rel _ _ he)), fun h' => h'.trans _ _ _ (.rel _ _ he)⟩
  rw [isPositive_reorient] at h
  have hrefl : OnOneComponent D (D.overEdge c) (D.overEdge c) := .refl _
  simp only [Set.mem_ofPred_eq, hrefl] at h
  tauto

/-- **The writhe**: the sum of the signs of the crossings is the number of positive crossings less
the number of the others. -/
theorem sum_sign [DecidablePred D.IsPositive] :
    ∑ c, (SignType.sign (det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
      (D.head (D.underEdge c) - D.tail (D.underEdge c))) : ℤ) =
      Finset.card {c | D.IsPositive c} - Finset.card {c | ¬ D.IsPositive c} := by
  have h : ∀ c, (SignType.sign (det2 (D.head (D.overEdge c) - D.tail (D.overEdge c))
      (D.head (D.underEdge c) - D.tail (D.underEdge c))) : ℤ) =
      if D.IsPositive c then 1 else -1 := fun c => by
    split_ifs with h
    · simp [sign_pos h]
    · simp [sign_neg (lt_of_le_of_ne (not_lt.1 h) (D.crosses c).1)]
  simp_rw [h, Finset.sum_ite]
  simp [sub_eq_add_neg]

end Checks.CrossingSigns
