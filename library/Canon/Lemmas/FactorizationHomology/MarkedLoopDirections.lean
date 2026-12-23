/-
Directions of the centre loop, the centre turn, the half-turn and the full turn of discs.
-/
import Canon.FactorizationHomology.MarkedPointModule

/-!
# Directions at the marked point

Two planes in a plane are seen, up to homotopy, by three directions: from the centre of the first
to that of the second, and the image in each of its first axis.  We compute them for the loop of a
disc round the centre, for the turn of the marked plane after the attachment, and for the standard
half-turn and full turn of discs.

* `Mfld2Op.centreLoop_eq_double_braidIsotopy_reversed`: the loop moves the disc as two half-turns
  run backwards, so with the half-turn as braiding it is the inverse double braiding.
* `Mfld2Op.centreTurn_frames`: the turn of the marked plane turns the axes of the centre and of
  the disc as the full turn of discs does, while the loop keeps those of the disc.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Mfld2Op

open IncreasingMap

/-- Each of two planes turned back by `t` half-turns, multiplied and turned by `t` half-turns has
its centre, relative to that of the other one, in the direction of the angle `πt`. -/
theorem braidIsotopy_centres (t : unitInterval) :
    (Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0 =
      (2 : ℝ) • !₂[Real.cos (Real.pi * t), Real.sin (Real.pi * t)] := by
  ext i
  fin_cases i <;>
    simp [Disk2Op.braidIsotopy, Disk2Op.PlanesEmbedding.comp, Disk2Op.turn, Disk2Op.mulMap,
      Disk2Op.strips, PlaneMap.rot, PlaneMap.prod] <;> ring

/-- In the middle third the loop has the components of two squares of side `2`, the second one
carried clockwise round the first. -/
theorem centreLoop_middle (s : unitInterval) :
    ∃ f₀ f₁ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (centreLoop.{u} ((1 + s) / 3)).1 0 = Sum.inr ⟨0, f₀⟩ ∧
        (centreLoop.{u} ((1 + s) / 3)).1 1 = Sum.inr ⟨0, f₁⟩ ∧
          ∀ x : ℝ,
            ModelDisk.toPlane ((Surface.forget false).map f₀ (ModelDisk.ofPlane !₂[x, 0])) =
                !₂[bounded x, 0] ∧
              ModelDisk.toPlane ((Surface.forget false).map f₁ (ModelDisk.ofPlane !₂[x, 0])) =
                !₂[bounded x + 4 * Real.cos (2 * Real.pi * s),
                  -(4 * Real.sin (2 * Real.pi * s))] := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hs : LoopTime.shrink ((1 + (s : ℝ)) / 3) = 1 :=
    LoopTime.shrink_of_mem (by linarith) (by linarith)
  have ha : LoopTime.angle ((1 + (s : ℝ)) / 3) = 2 * Real.pi * s := by
    rw [LoopTime.angle_of_mem (by linarith) (by linarith)]
    ring
  refine ⟨_, _, rfl, rfl, fun x => ⟨?_, ?_⟩⟩ <;>
  · refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
    rw [ModelDisk.toPlane_ofPlane]
    ext i
    fin_cases i <;> simp [PlaneMap.prod, hs, ha, mix_one, boxAround, bounded_zero]

/-- The loop is the double half-turn run backwards: at `s = 1 - t / 2` the disc is seen from the
centre as the second plane from the first in the half-turn at `t`, and at `s = (1 - t) / 2` as
the first from the second. -/
theorem centreLoop_eq_double_braidIsotopy_reversed (s t : unitInterval) :
    ∃ f₀ f₁ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (centreLoop.{u} ((1 + s) / 3)).1 0 = Sum.inr ⟨0, f₀⟩ ∧
        (centreLoop.{u} ((1 + s) / 3)).1 1 = Sum.inr ⟨0, f₁⟩ ∧
          ((s : ℝ) = 1 - t / 2 →
            ModelDisk.toPlane ((Surface.forget false).map f₁ (ModelDisk.ofPlane 0)) -
                ModelDisk.toPlane ((Surface.forget false).map f₀ (ModelDisk.ofPlane 0)) =
              (2 : ℝ) • ((Disk2Op.braidIsotopy t).map 1 0 - (Disk2Op.braidIsotopy t).map 0 0)) ∧
            ((s : ℝ) = (1 - t) / 2 →
              ModelDisk.toPlane ((Surface.forget false).map f₁ (ModelDisk.ofPlane 0)) -
                  ModelDisk.toPlane ((Surface.forget false).map f₀ (ModelDisk.ofPlane 0)) =
                (2 : ℝ) •
                  ((Disk2Op.braidIsotopy t).map 0 0 - (Disk2Op.braidIsotopy t).map 1 0)) := by
  obtain ⟨f₀, f₁, e₀, e₁, h⟩ := centreLoop_middle.{u} s
  refine ⟨f₀, f₁, e₀, e₁, ?_⟩
  have hz : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> simp
  have hf : ModelDisk.toPlane ((Surface.forget false).map f₁ (ModelDisk.ofPlane 0)) -
      ModelDisk.toPlane ((Surface.forget false).map f₀ (ModelDisk.ofPlane 0)) =
        !₂[4 * Real.cos (2 * Real.pi * s), -(4 * Real.sin (2 * Real.pi * s))] := by
    rw [hz, (h 0).1, (h 0).2, bounded_zero]
    ext i
    fin_cases i <;> simp
  have hd := braidIsotopy_centres t
  rw [← neg_sub ((Disk2Op.braidIsotopy t).map 1 0) ((Disk2Op.braidIsotopy t).map 0 0), hf, hd]
  refine ⟨fun hst => ?_, fun hst => ?_⟩ <;> rw [hst]
  · rw [show 2 * Real.pi * (1 - (t : ℝ) / 2) = 2 * Real.pi - Real.pi * t by ring]
    ext i
    fin_cases i <;> simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub] <;> ring
  · rw [show 2 * Real.pi * ((1 - (t : ℝ)) / 2) = Real.pi - Real.pi * t by ring]
    ext i
    fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub] <;> ring

/-- In the loop the axes of the two planes keep their direction. -/
theorem centreLoop_frames (s : unitInterval) (x : ℝ) (hx : 0 < x) :
    ∃ f₀ f₁ : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (centreLoop.{u} ((1 + s) / 3)).1 0 = Sum.inr ⟨0, f₀⟩ ∧
        (centreLoop.{u} ((1 + s) / 3)).1 1 = Sum.inr ⟨0, f₁⟩ ∧
          ∀ f, (f = f₀ ∨ f = f₁) → ∃ r : ℝ, 0 < r ∧
            ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane !₂[x, 0])) -
                ModelDisk.toPlane ((Surface.forget false).map f (ModelDisk.ofPlane !₂[0, 0])) =
              r • !₂[1, 0] := by
  obtain ⟨f₀, f₁, e₀, e₁, h⟩ := centreLoop_middle.{u} s
  have hb : 0 < bounded x := by simpa only [bounded_zero] using bounded.strictMono hx
  refine ⟨f₀, f₁, e₀, e₁, ?_⟩
  rintro f (rfl | rfl) <;> refine ⟨bounded x, hb, ?_⟩
  · rw [(h x).1, (h 0).1, bounded_zero]
    ext i
    fin_cases i <;> simp
  · rw [(h x).2, (h 0).2, bounded_zero]
    ext i
    fin_cases i <;> simp

/-- The turn of the marked plane after the attachment carries the axes of both planes round in
the direction of the full turn of discs at the same time: each plane is turned by the twist, so
the turn run backwards turns each by the inverse of the twist. -/
theorem centreTurn_frames (s : unitInterval) (x : ℝ) (hx : 0 < x) :
    ∃ g₀ g₁ h : Surface.plane.{u} false ⟶ Surface.plane.{u} false,
      (attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id).1 0 = Sum.inr ⟨0, g₀⟩ ∧
        (attachHom (𝟙 (Surface.plane.{u} false)) Surface.isProperAtEnd_id).1 1 =
            Sum.inr ⟨0, g₁⟩ ∧
          (centreTurn.{u} s).1 0 = Sum.inr ⟨0, h⟩ ∧
            ∀ g, (g = g₀ ∨ g = g₁) → ∃ r : ℝ, 0 < r ∧
              ModelDisk.toPlane
                  ((Surface.forget false).map (g ≫ h) (ModelDisk.ofPlane !₂[x, 0])) -
                ModelDisk.toPlane
                  ((Surface.forget false).map (g ≫ h) (ModelDisk.ofPlane !₂[0, 0])) =
              r • (Disk2Op.rotationIsotopy s).map 0 !₂[1, 0] := by
  refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
  have key : ∀ (a : IncreasingMap) (g : Surface.plane.{u} false ⟶ Surface.plane.{u} false),
      (∀ y : ℝ, ModelDisk.toPlane ((Surface.forget false).map g (ModelDisk.ofPlane !₂[y, 0])) =
        !₂[a y, 0]) →
      ∃ r : ℝ, 0 < r ∧
        ModelDisk.toPlane ((Surface.forget false).map
            (g ≫ Surface.planeRot (2 * Real.pi * s)) (ModelDisk.ofPlane !₂[x, 0])) -
          ModelDisk.toPlane ((Surface.forget false).map
            (g ≫ Surface.planeRot (2 * Real.pi * s)) (ModelDisk.ofPlane !₂[0, 0])) =
          r • (Disk2Op.rotationIsotopy s).map 0 !₂[1, 0] := fun a g hg => by
    refine ⟨a x - a 0, sub_pos.2 (a.strictMono hx), ?_⟩
    erw [(Surface.forget false).map_comp_apply, (Surface.forget false).map_comp_apply,
      Surface.forget_map_planeHom, Surface.forget_map_planeHom,
      ModelDisk.toPlane_planeMap, ModelDisk.toPlane_planeMap, hg, hg]
    ext i
    fin_cases i <;>
      simp [Disk2Op.rotationIsotopy, Disk2Op.turn, PlaneMap.rot] <;> ring
  rintro g (rfl | rfl)
  · refine key IncreasingMap.squeeze _ fun y => ?_
    change ModelDisk.toPlane ((Surface.forget false).map (Surface.push (𝟙 (Surface.plane false))
      Surface.isProperAtEnd_id squeeze fixesNonpos_squeeze) _) = _
    rw [Surface.push_id_collar _ fixesNonpos_squeeze]
    refine (Surface.toPlane_forget_map_planeProd _ _ _).trans ?_
    rw [ModelDisk.toPlane_ofPlane]
    ext i
    fin_cases i <;> simp [PlaneMap.prod]
  · refine key beyond _ fun y => ?_
    erw [(Surface.forget false).map_comp_apply, Surface.toPlane_forget_map_planeProd]
    rw [ModelDisk.toPlane_ofPlane]
    ext i
    fin_cases i <;> simp [PlaneMap.prod]

end FactorizationHomology.Mfld2Op

end
