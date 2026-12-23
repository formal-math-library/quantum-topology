/-
Tests for the drawings of planar arc diagrams.
-/
import Canon.BarNatan.PlanarArcDiagram.Drawing
import Canon.Lemmas.BarNatan.ArcPicture.Uniqueness
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.PictureUnit

/-!
# Tests for the drawings of planar arc diagrams

* Every planar arc diagram has a drawing, and two drawings are isotopic exactly when they are
  drawings of one planar arc diagram.
* The arcs of a drawing join the marked points that the diagram joins, and it has as many closed
  arcs.
* The marked points are equally spaced, and the base points lie between the last and the first of
  them; so a ring with an arc from the left of the hole to the top of the disc is no drawing.
* The radial segments between two concentric circles are a drawing of the radial diagram.
-/

namespace BarNatan.DrawingSanity

open Set
open scoped Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}
  {D D' : PlanarArcDiagram ι ks k}

/-- Every planar arc diagram has a drawing. -/
theorem nonempty_drawing (D : PlanarArcDiagram ι ks k) : Nonempty D.Drawing :=
  D.nonempty_drawing

/-- Two drawings are isotopic exactly when they are drawings of one planar arc diagram. -/
theorem isotopic_iff (P : D.Drawing) (P' : D'.Drawing) :
    P.toArcPicture.Isotopic P'.toArcPicture ↔ D = D' := by
  obtain ⟨c, rfl, h⟩ := P.exists_isRecord
  obtain ⟨c', rfl, h'⟩ := P'.exists_isRecord
  rw [PlanarArcDiagram.mk_eq_mk_iff]
  exact ⟨fun hP => (hP.isRecord h).iso h', fun hc => (h.of_iso hc).isotopic h'⟩

/-- An arc of the drawing joins every marked point to the marked point to which the diagram joins
it. -/
theorem exists_isArc (P : D.Drawing) (x : ArcEnd ι ks k) :
    ∃ A ∈ P.arcs, Jordan.IsArc A (P.mark x) (P.mark (D.toArcDiagram.pair x)) := by
  obtain ⟨c, rfl, L, R, h⟩ := P.exists_isRecord
  exact h.pair x

/-- The drawing has as many closed arcs as the diagram. -/
theorem ncard_closed_arcs (P : D.Drawing) :
    {A ∈ P.arcs | Jordan.IsJordanCurve A}.ncard = D.toArcDiagram.loops := by
  obtain ⟨c, rfl, L, R, h⟩ := P.exists_isRecord
  rw [← h.closed_arcs.image_eq, h.closed_arcs.injOn.ncard_image, ncard_univ, Nat.card_fin]
  rfl

/-- The marked points on the outer circle are equally spaced, and the base point `1` lies half way
between the last and the first of them. -/
theorem mark_inl (P : D.Drawing) (q : Fin k) :
    P.mark (Sum.inl q) = Circle.exp (2 * π * (q + 1 / 2) / k) := by
  have h : P.angle (Sum.inl q) = 2 * π * (q + 1 / 2) / k := P.isCollared.angle_eq none q
  have h' : P.mark (Sum.inl q) =
    0 + 1 * (P.start none * Circle.exp (P.angle (Sum.inl q)) : Circle) := rfl
  rw [h', h, P.isCollared.start_none]
  simp

/-- Radial segments between two concentric circles are a drawing of the radial diagram. -/
theorem exists_drawing_radial {D : PlanarArcDiagram (Fin 1) (fun _ => k) k}
    (h : D.toArcDiagram = ArcDiagram.radial k) : ∃ P : D.Drawing, P.centre 0 = 0 ∧
      P.radius 0 = 1 / 2 ∧ ∀ z, z ∈ ⋃₀ P.arcs ↔
        ‖z‖ ∈ Icc (1 / 2) 1 ∧ ∃ q : Fin k, z = ‖z‖ * Circle.exp (2 * π * (q + 1 / 2) / k) := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep D
  obtain ⟨c', h'⟩ := (ArcPicture.spokes k).exists_isRecord
  refine ⟨⟨ArcPicture.spokes k, ArcPicture.isCollared_spokes k, c, rfl, h'.of_iso
    (PlanarArcCode.iso_of_radial _ _ (ArcPicture.toArcDiagram_eq_radial _ _ _ _ h') h)⟩,
    rfl, rfl, fun z => ?_⟩
  have hpt (q : Fin k) (s : ℝ) : ArcPicture.ringPoint (markAngle k q) (markAngle k q) s =
      s * Circle.exp (2 * π * (q + 1 / 2) / k) := by
    rw [ArcPicture.ringPoint, ArcPicture.ringAngle, AffineMap.lineMap_same_apply, markAngle]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, t, ht, rfl⟩
    have h0 := ArcPicture.norm_ringPoint (a := markAngle k q) (b := markAngle k q) (s := t)
      (by linarith [ht.1])
    exact ⟨h0.symm ▸ ht, q, by rw [h0, hpt]⟩
  · rintro ⟨hz, q, hq⟩
    exact ⟨_, ⟨q, rfl⟩, ‖z‖, hz, (hpt q _).trans hq.symm⟩

/-- A ring with an arc from the left of the hole to the top of the disc is no drawing. -/
theorem not_exists_drawing : ¬ ∃ (D : PlanarArcDiagram (Fin 1) (fun _ => 1) 1) (P : D.Drawing),
    P.mark (Sum.inl 0) = Complex.I := by
  rintro ⟨D, P, h⟩
  rw [mark_inl] at h
  have h1 : (2 * π * (((0 : Fin 1) : ℕ) + 1 / 2) / ((1 : ℕ) : ℝ) : ℝ) = π := by
    rw [Fin.val_zero, Nat.cast_zero, Nat.cast_one]
    ring
  rw [h1, Circle.coe_exp, Complex.exp_pi_mul_I] at h
  simpa using congrArg Complex.im h

end BarNatan.DrawingSanity
