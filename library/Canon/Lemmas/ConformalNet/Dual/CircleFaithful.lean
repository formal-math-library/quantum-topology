/-
Arcs act faithfully on the vacuum.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleBuild
import Canon.Lemmas.ConformalNet.Dual.CircleCovariance

/-!
# Arcs act faithfully on the vacuum

An affine map of the upper half onto an arc extends to a diffeomorphism of the circle, which is
implemented on a vacuum representation. So the arc acts as faithfully as the upper half.

## Main results

* `ConformalNet.Net.CircleRep.IsVacuum.act_injective`: arcs act faithfully on the vacuum.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet.Net.CircleRep

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net} {C : CircleRep A}

/-- Arcs act faithfully on a vacuum representation. -/
theorem IsVacuum.act_injective (hC : C.IsVacuum) (hA : A.IsConformal) (K : Interval)
    (hK : K.hi - K.lo < 4) : Function.Injective (C.act K hK) := by
  obtain ⟨G, hG, ε, hε, hGv⟩ := IsCircleDiffeo.exists_affine_extension (p := -1) (q := 1)
    (P := K.lo) (a := (K.hi - K.lo) / 2) (by norm_num) (by norm_num)
    (by linarith [K.lt]) (by linarith)
  obtain ⟨S, U, hl, -⟩ := hC.exists_unitary_reflected hA hG
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  let f : Interval.Emb upperHalf K := Interval.affine upperHalf K
  have hf : ∀ t, (f t : ℝ) = G t := fun t => by
    obtain ⟨h₁, h₂⟩ : -1 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := t.2
    rw [hGv t (by linarith) (by linarith), show (f t : ℝ) = _ from
      Interval.coe_affine_apply upperHalf K t]
    norm_num [upperHalf]
  have hz' : z = A.map f (A.map (Interval.affine K upperHalf) z) := by
    rw [← A.map_comp, Interval.affine_comp_affine_self, A.map_id]
  have h0 : A.map (Interval.affine K upperHalf) z = 0 :=
    S.rep_injective <| ContinuousLinearMap.ext fun v => U.injective <| by
      rw [hl hK f hf, ← hz', hz, zero_apply, _root_.map_zero, zero_apply, map_zero]
  rw [hz', h0, _root_.map_zero]

end ConformalNet.Net.CircleRep
