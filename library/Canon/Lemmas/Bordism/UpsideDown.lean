/-
Turning a bordism upside down.
-/
import Canon.Bordism.Morse
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Bordisms upside down

A bordism from `M` to `N`, with its orientation kept and its two collars exchanged, is a bordism
from `-N` to `-M`.  An adapted Morse function `f` turns into `1 - f`, whose indices are
complementary: this is how handles of index `k` are read as handles of index `m + 1 - k`.

## Main definitions

* `BordismB.upsideDown W`: the bordism from `N.reverse` to `M.reverse`.
* `BordismB.AdaptedMorseFunction.upsideDown F`: the function `1 - F` on it.

## Main results

* `BordismB.AdaptedMorseFunction.morseIndexB_upsideDown_add`: complementary indices.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The bordism `W` from `M` to `N` upside down: the same oriented manifold with the two collars
exchanged, a bordism from `N.reverse` to `M.reverse`. -/
def upsideDown (W : BordismB M N) : BordismB N.reverse M.reverse where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.outCollar
  outCollar := W.inCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_outCollar
  injective_inCollar := W.injective_outCollar
  preserves_inCollar := by
    show (halfLine.prod (-N.orientation)).Preserves W.orientation W.outCollar
    rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_preserves_iff]
    exact W.reverses_outCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_inCollar
  injective_outCollar := W.injective_inCollar
  reverses_outCollar := by
    show (halfLine.prod (-M.orientation)).Reverses W.orientation W.inCollar
    rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_reverses_iff]
    exact W.preserves_inCollar
  disjoint_range := W.disjoint_range.symm
  boundary_eq := by rw [W.boundary_eq, Set.union_comm]; rfl

namespace AdaptedMorseFunction

variable {W : BordismB M N} (F : AdaptedMorseFunction W)

/-- The function `1 - f` is adapted to the bordism turned upside down. -/
def upsideDown : AdaptedMorseFunction W.upsideDown where
  toFun x := 1 - F.toFun x
  contMDiff_toFun := (contDiff_const.sub contDiff_id).contMDiff.comp F.contMDiff_toFun
  preimage_zero := by
    show (fun x => 1 - F.toFun x) ⁻¹' {0} = W.outCollar '' {p | p.1.1 0 = 0}
    rw [← F.preimage_one]
    ext x
    show 1 - F.toFun x = 0 ↔ F.toFun x = 1
    rw [sub_eq_zero, eq_comm]
  preimage_one := by
    show (fun x => 1 - F.toFun x) ⁻¹' {1} = W.inCollar '' {p | p.1.1 0 = 0}
    rw [← F.preimage_zero]
    ext x
    show 1 - F.toFun x = 1 ↔ F.toFun x = 0
    exact sub_eq_self
  mem_Icc x := by
    obtain ⟨h0, h1⟩ := F.mem_Icc x
    exact ⟨by linarith, by linarith⟩
  nondegenerate x hx := (Manifold.isNondegenerateCriticalPoint_const_sub_iff 1).2
    (F.nondegenerate x ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx))
  isInteriorPoint x hx := F.isInteriorPoint x ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx)
  injOn x hx y hy h := F.injOn ((Manifold.isCriticalPoint_const_sub_iff 1).1 hx)
    ((Manifold.isCriticalPoint_const_sub_iff 1).1 hy) (sub_right_injective h)

/-- The indices of `f` and of `1 - f` at a critical point add up to the dimension. -/
theorem morseIndexB_upsideDown_add {x : W.carrier}
    (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
    Manifold.morseIndexB (𝓡∂ (m + 1)) F.upsideDown.toFun x +
      Manifold.morseIndexB (𝓡∂ (m + 1)) F.toFun x = m + 1 :=
  (Manifold.morseIndex_const_sub_add (F.isInteriorPoint x hx)
    ((F.contMDiff_toFun x).of_le (by norm_cast)) (F.nondegenerate x hx) 1).trans
    finrank_euclideanSpace_fin

end AdaptedMorseFunction

end BordismB

end
