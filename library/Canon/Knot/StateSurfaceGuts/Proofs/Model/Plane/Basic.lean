/-
The faces of the plane off the state curves and the strips.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BoxStrip

/-!
# The faces of the plane system

The white discs of the plane system stand over the faces of the plane off the state curves and the
strips at the crossings.  At the level `s` a disc is horizontal, except over the collars of the
strips that the face enters, where it runs along the leaves of the level to the band and the tube.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.faceGraph`: the state curves with the strips.
* `SkeinStructure.StateSurface.BoxSystem.Enters`: a face enters a box on the inner side.
* `SkeinStructure.StateSurface.BoxSystem.levelMap`: a white disc at a level.
-/

open Real Set

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The strip at a crossing. -/
def strip (x : D.crossings) : Set (EuclideanSpace ℝ (Fin 2)) :=
  X.stripPlane x '' (Icc (-1) 1 ×ˢ Icc (-(3 / 2)) (3 / 2))

/-- The state curves with the strips at the crossings. -/
def faceGraph : Set (EuclideanSpace ℝ (Fin 2)) :=
  X.stateCurves ∪ ⋃ x, X.strip x

/-- A strip is compact. -/
theorem isCompact_strip (x : D.crossings) : IsCompact (X.strip x) :=
  (isCompact_Icc.prod isCompact_Icc).image (X.continuous_stripPlane x)

/-- The state curves with the strips are compact. -/
theorem isCompact_faceGraph : IsCompact X.faceGraph :=
  X.isCompact_stateCurves.union (isCompact_iUnion X.isCompact_strip)

/-- The coordinates of a box in the plane are continuous. -/
theorem continuous_boxPlane (x : D.crossings) : Continuous (X.boxPlane x) := by
  unfold boxPlane
  exact (X.continuous_box x).comp (by fun_prop)

/-- The seam of a band in the plane is on the state curves. -/
theorem boxPlane_mem_stateCurves (x : D.crossings) {p q : ℝ} (hp : |p| = 1) (hq : |q| ≤ 1) :
    X.boxPlane x (p, q) ∈ X.stateCurves := by
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  refine Or.inr (mem_iUnion.2 ⟨x, _, ⟨p, (1 - q / p) / 2, ?_, ?_, rfl⟩, ?_⟩)
  · exact (eq_or_eq_neg_of_abs_eq hp).imp id id
  · rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;> constructor <;> linarith
  · simp only [boxPlane]
    congr 1
    rcases eq_or_eq_neg_of_abs_eq hp with rfl | rfl <;> ext <;> simp <;> ring

/-- A set enters a box when it meets the collar of the strip strictly between the state curves. -/
def Enters (K : Set (EuclideanSpace ℝ (Fin 2))) (x : D.crossings) : Prop :=
  ∃ p ∈ Ioo (-1 : ℝ) 1, ∃ t, |t| ∈ Ioc (3 / 2) reach ∧ X.stripPlane x (p, t) ∈ K

/-- The coordinates of a point in the collar of a strip entered by `K`. -/
def IsCollar (K : Set (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2))
    (P : D.crossings × ℝ × ℝ) : Prop :=
  X.Enters K P.1 ∧ P.2.1 ∈ Icc (-1 : ℝ) 1 ∧ |P.2.2| ∈ Icc (3 / 2) reach ∧
    X.stripPlane P.1 P.2 = q

open Classical in
/-- The white disc over `K` at the level `s`. -/
def levelMap (K : Set (EuclideanSpace ℝ (Fin 2))) (r s : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : ∃ P, X.IsCollar K q P then
    X.boxSpace h.choose.1 (levelPoint bandProfile r crossingWidth s h.choose.2.1 h.choose.2.2)
  else lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + s))

/-- Collar coordinates are unique. -/
theorem isCollar_unique {K : Set (EuclideanSpace ℝ (Fin 2))} {q : EuclideanSpace ℝ (Fin 2)}
    {P Q : D.crossings × ℝ × ℝ} (hP : X.IsCollar K q P) (hQ : X.IsCollar K q Q) : P = Q := by
  obtain ⟨x, p, t⟩ := P
  obtain ⟨y, p', t'⟩ := Q
  obtain ⟨-, hp, ht, rfl⟩ := hP
  obtain ⟨-, hp', ht', e⟩ := hQ
  have hw : ∀ {z : D.crossings} {a b : ℝ}, a ∈ Icc (-1 : ℝ) 1 → |b| ∈ Icc (3 / 2) reach →
      X.stripPlane z (a, b) ∈ X.box z '' wide := fun {z a b} ha hb => by
    have h1 := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile ha
      (hb.2.trans (by norm_num [reach])))
    exact ⟨_, ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, by linarith [ha.2], by linarith [ha.1]⟩,
      rfl⟩
  obtain rfl : y = x := by
    by_contra hne
    exact disjoint_left.1 (X.disjoint_box hne) (hw hp' ht') (e ▸ hw hp ht)
  have hb : ∀ {b : ℝ}, |b| ∈ Icc (3 / 2) reach → b ∈ Icc (-(7 / 2) : ℝ) (7 / 2) := fun hb =>
    abs_le.1 (hb.2.trans (by norm_num [reach]))
  have := X.injOn_stripPlane y (mk_mem_prod hp' (hb ht')) (mk_mem_prod hp (hb ht)) e
  rw [Prod.mk.injEq] at this
  exact Prod.ext rfl (Prod.ext this.1.symm this.2.symm)

/-- A level in the collar of an entered strip. -/
theorem levelMap_of_isCollar {K : Set (EuclideanSpace ℝ (Fin 2))} {r s : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} {x : D.crossings} {p t : ℝ} (h : X.IsCollar K q (x, p, t)) :
    X.levelMap K r s q =
      X.boxSpace x (levelPoint bandProfile r crossingWidth s p t) := by
  have he : ∃ P, X.IsCollar K q P := ⟨_, h⟩
  rw [levelMap, dif_pos he, X.isCollar_unique he.choose_spec h]

/-- A level off the collars of the entered strips is horizontal. -/
theorem levelMap_of_forall_not {K : Set (EuclideanSpace ℝ (Fin 2))} {r s : ℝ}
    {q : EuclideanSpace ℝ (Fin 2)} (h : ∀ P, ¬ X.IsCollar K q P) :
    X.levelMap K r s q = lift q (SkeinStructure.Guts.BoxLeaf.floor (2 + s)) :=
  dif_neg fun ⟨P, hP⟩ => h P hP

end SkeinStructure.StateSurface.BoxSystem

end
