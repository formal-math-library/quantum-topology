/-
A knot with Jones polynomial one has only the constant Fox colourings.
-/
import Canon.Lemmas.Knot.SeifertMatrixExistence
import Canon.Lemmas.Knot.Signature.Colourings
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.JonesSeifertDeterminant
import Mathlib.Analysis.Complex.Basic

/-!
# The Jones polynomial one leaves no colouring

If the Jones polynomial of a knot is `1`, its value at `t = -1`, up to sign the determinant of
`S + Sᵀ` for a Seifert matrix `S`, is `1` in absolute value, so the only Fox colourings of a
diagram are the constant ones.
-/

open scoped Manifold

namespace ConjectureProofs.JonesUnknot

open Diagram LinkPoly Matrix

variable {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD} {o : P.Orientation}

/-- A diagram of a knot with Jones polynomial `1` has exactly `p` Fox colourings modulo `p`. -/
theorem numFoxColourings_eq_of_jones_eq_one (hP : P.IsDiagramOf o L) (hV : jones P o = 1)
    (p : ℕ) [NeZero p] : P.numFoxColourings p = p := by
  obtain ⟨g, S, hS⟩ := Knot.exists_isSeifertMatrix L
  rw [Knot.IsSeifertMatrix.numFoxColourings_eq_mul_natCard_ker (m := 0) hS hP p]
  let y : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hy : (y : ℂ) ^ 2 = -1 := Complex.I_sq
  have h := norm_jonesAt_eq_natAbs_det_add_transpose Nat.one_pos hP hS y hy
  rw [← eval₂_jones_eq_jonesAt, hV, map_one, norm_one] at h
  have hdet : IsUnit (S + Sᵀ).det := Int.isUnit_iff_natAbs_eq.2 (by exact_mod_cast h.symm)
  have hu : IsUnit ((S + Sᵀ).map (Int.cast : ℤ → ZMod p)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have := hdet.map (Int.castRingHom (ZMod p))
    rwa [RingHom.map_det] at this
  have hsub : Subsingleton {x : Fin (2 * g) → ZMod p //
      (S + S.transpose).map Int.cast *ᵥ x = 0} :=
    ⟨fun a b => Subtype.ext (Matrix.mulVec_injective_of_isUnit hu (a.2.trans b.2.symm))⟩
  have : Nonempty {x : Fin (2 * g) → ZMod p // (S + S.transpose).map Int.cast *ᵥ x = 0} :=
    ⟨⟨0, Matrix.mulVec_zero _⟩⟩
  rw [Nat.card_of_subsingleton (Classical.arbitrary _), mul_one]

/-- A colouring with two colours excludes the Jones polynomial `1`. -/
theorem jones_ne_one_of_foxColouring (hP : P.IsDiagramOf o L) {p : ℕ} [NeZero p]
    (c : P.FoxColouring p) {d d' : P.Dart} (hne : c.dart d ≠ c.dart d') : jones P o ≠ 1 := by
  intro hV
  have h := numFoxColourings_eq_of_jones_eq_one hP hV p
  let const : ZMod p → P.FoxColouring p := fun a =>
    ⟨fun _ => a, fun _ => a, fun _ => rfl, fun _ _ => rfl, fun _ _ => (two_mul a).symm⟩
  have hinj : Function.Injective const := fun a b hab =>
    congrFun (congrArg PD.FoxColouring.dart hab) d
  have hpos : 0 < Nat.card (P.FoxColouring p) := by
    rw [PD.numFoxColourings] at h
    rw [h]
    exact Nat.pos_of_ne_zero (NeZero.ne p)
  have : Finite (P.FoxColouring p) := (Nat.card_pos_iff.1 hpos).2
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_zmod]
    exact le_of_eq h)
  obtain ⟨a, ha⟩ := hbij.2 c
  exact hne (by rw [← ha])

end ConjectureProofs.JonesUnknot
