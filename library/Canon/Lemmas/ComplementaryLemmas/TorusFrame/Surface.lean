/-
The torus without `n` open discs as a labeled surface.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Circles
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Homology
import Canon.Lemmas.ComplementaryLemmas.TorusFrame.Squares
import Canon.Topology.MappingClassGroup.CentralExtension

/-!
# The torus without `n` open discs as a labeled surface

A square of the torus without `n` open discs is positive when it is positive in the torus.  The
distinguished point of a boundary circle is its leftmost point.

## Main definitions

* `ComplementaryLemmas.TorusFrame.surface label`: the labeled surface.

## Main results

* `ComplementaryLemmas.TorusFrame.type_surface`: it has the components, the boundary circles and the first
  homology of a surface of genus one with `n` holes.

This file and the files `Curves`, `Frame` and `Winding` do not use the definitions of
`Canon/Topology/MappingClassGroup/Presentation.lean`; they state in full what these ask for.
-/

open Set Topology TorusWinding unitInterval AlgebraicTopology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.TorusFrame

universe v

variable {n : ℕ} {C : Type v}

/-- The inclusion of the torus without discs in the torus. -/
def incl : C(Holed n, T2) := ⟨Subtype.val, continuous_subtype_val⟩

/-- Near the upright circle of first coordinate `0` there is no disc. -/
theorem left_mem {a : ℝ} (ha : |a| ≤ 1 / 4) (y : UnitAddCircle) :
    ((a : UnitAddCircle), y) ∈ (holes n)ᶜ := by
  rintro ⟨z, -, hz⟩
  have h := squeeze_mem z.re
  rw [abs_le] at ha
  have h1 : squeeze z.re = a := eq_of_coe_eq (congrArg Prod.fst hz) (by linarith [h.2])
    (by linarith [h.1])
  linarith [h.1]

/-- Near the circle of height `0` there is no disc. -/
theorem low_mem {b : ℝ} (hb : |b| ≤ 1 / 4) (x : UnitAddCircle) :
    (x, (b : UnitAddCircle)) ∈ (holes n)ᶜ := by
  rintro ⟨z, -, hz⟩
  have h := squeeze_mem z.im
  rw [abs_le] at hb
  have h1 : squeeze z.im = b := eq_of_coe_eq (congrArg Prod.snd hz) (by linarith [h.2])
    (by linarith [h.1])
  linarith [h.1]

/-- A small square around the point `(a, 0)` of the torus without discs. -/
def cross (a : ℝ) : C(I × I, Holed n) :=
  ⟨fun p => ⟨((a + ((p.1 : ℝ) - 1 / 2) / 8 : ℝ), (((p.2 : ℝ) - 1 / 2) / 8 : ℝ)),
    low_mem (abs_le.2 ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩) _⟩, by fun_prop⟩

/-- The small squares are positive in the torus. -/
theorem cross_mem (a : ℝ) : incl.comp (cross (n := n) a) ∈ posSquares := by
  have hmono : StrictMono fun s : I => ((s : ℝ) - 1 / 2) / 8 := fun a b h =>
    div_lt_div_of_pos_right (sub_lt_sub_right (show (a : ℝ) < b from h) _) (by norm_num)
  exact grid_mem (f := fun s => a + ((s : ℝ) - 1 / 2) / 8) (g := fun s => ((s : ℝ) - 1 / 2) / 8)
    (by fun_prop) (by fun_prop) (hmono.const_add a) hmono (by norm_num) (by norm_num)
    fun _ => rfl

/-- The positive squares of the torus without `n` open discs: those that are positive in the
torus. -/
def discOrientation (n : ℕ) : DiscOrientation (Holed n) where
  discs := {φ | incl.comp φ ∈ posSquares}
  isEmbedding φ h := IsEmbedding.of_comp φ.continuous incl.continuous h.1
  isotopy_mem H hH h :=
    posSquares_isotopy (incl.comp H) (fun t => IsEmbedding.subtypeVal.comp (hH t)) h
  covers _ := ⟨cross 0, cross_mem 0, PathConnectedSpace.joined _ _⟩
  swap_notMem _ h := posSquares_swap h

/-- The torus without `n` open discs, with its boundary circles labeled by `label`. -/
def surface (label : Fin n → C) : LabeledSurface.{0} C where
  carrier := Holed n
  chartedSpace := charted n
  orientation := discOrientation n
  label i := label ((circles n).symm i)
  point i := marked ((circles n).symm i)
  mk_point i := (circles n).apply_symm_apply i

/-- The torus without `n` open discs is connected, has `n` boundary circles, and its first homology
is free of rank `2 + (n - 1)`. -/
theorem type_surface (label : Fin n → C) :
    ConnectedSpace (surface label) ∧
      Finite (ConnectedComponents ((𝓡∂ 2).boundary (surface label))) ∧
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary (surface label))) = n ∧
      Module.Free ℤ (integralSingularHomology 1 (surface label)) ∧
      Module.Finite ℤ (integralSingularHomology 1 (surface label)) ∧
      Module.finrank ℤ (integralSingularHomology 1 (surface label)) = 2 * 1 + (n - 1) := by
  obtain ⟨E⟩ := exists_linearEquiv n
  exact ⟨inferInstanceAs (ConnectedSpace (Holed n)), .of_equiv _ (circles n),
    (Nat.card_congr (circles n).symm).trans (Nat.card_fin n), .of_equiv E.symm, .equiv E.symm,
    E.finrank_eq.trans (Module.finrank_fin_fun ℤ)⟩

end ComplementaryLemmas.TorusFrame
