/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.SplittingUnion
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.HQFT.CircleModels
import Mathlib.Analysis.Convex.Contractible

/-!
# A splitting of the circle

The circle `ℝ / ℤ` with a map to a pointed space is split by the point `1 / 2`, which carries the
class of the map.

## Main definitions

* `ComplementaryLemmas.CircleSplitting.circleSplitting`: this splitting.

## Main results

* `ComplementaryLemmas.CircleSplitting.eilenbergMacLane_circle`: the circle is a space `K(ℤ, 1)`.
-/

open Canon.Models.Annulus Filter HQFT HQFT.Model Set Topology

universe v

noncomputable section

namespace ComplementaryLemmas.CircleSplitting

variable {X : Type v} [TopologicalSpace X] {x : X} (g : C(Circ, X)) (hg : g 0 = x)

/-- The loop once around the circle. -/
def loop : Path (0 : Circ) 0 where
  toFun s := ((s : ℝ) : Circ)
  continuous_toFun := (AddCircle.continuous_mk' 1).comp continuous_subtype_val
  source' := by simp
  target' := by simp

/-- The class of the map `g`. -/
def loopClass : (FundamentalGroup X x)ᵐᵒᵖ :=
  .op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((loop.map g.continuous).cast hg.symm hg.symm)))

/-- The circle with its map, split by one point. -/
def circleSplitting : (circleX g hg).Splitting where
  n _ := 1
  n_pos _ := one_pos
  point _ _ := ((1 / 2 : ℝ) : Circ)
  label _ _ := loopClass g hg
  isSplit := by
    rintro ⟨_, rfl⟩
    refine ⟨loop, fun _ => ⟨1 / 2, by norm_num, by norm_num⟩, fun a ha b hb h => ?_, ?_,
      fun s h0 h1 => ?_, Subsingleton.strictMono _, fun _ => ⟨?_, ?_, rfl⟩, ?_⟩
    · have h' := congrArg (L 0) (show ((a : ℝ) : Circ) = ((b : ℝ) : Circ) from h)
      have hm : ∀ c : unitInterval, c ∈ Iio (1 : unitInterval) → (c : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
        fun c hc => ⟨c.2.1, by simpa using hc⟩
      rw [L, L, AddCircle.equivIco_coe_of_mem (hm a ha),
        AddCircle.equivIco_coe_of_mem (hm b hb)] at h'
      exact Subtype.ext h'
    · refine Eq.trans (eq_univ_of_forall fun θ => ?_)
        (PreconnectedSpace.connectedComponent_eq_univ (X := Circ) 0).symm
      have hθ := L_mem 0 θ
      exact ⟨⟨L 0 θ, hθ.1, by simpa using hθ.2.le⟩, coe_L 0 θ⟩
    · obtain ⟨k, hk⟩ := L_eventually (ne_base ((s : ℝ) : Circ))
      have h := (continuous_subtype_val.tendsto s).eventually hk
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with r hr hr'
      change 0 < (((1 : ℤˣ) : ℤ) : ℝ) * (L (base ((s : ℝ) : Circ)) ((r : ℝ) : Circ) -
        L (base ((s : ℝ) : Circ)) ((s : ℝ) : Circ))
      rw [hr', hk.self_of_nhds]
      norm_num
      exact hr
    · exact Subtype.mk_lt_mk.2 (by norm_num)
    · exact Subtype.mk_lt_mk.2 (by norm_num)
    · rw [List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
      rfl

/-- The circle is a space `K(ℤ, 1)`: its universal covering is the line. -/
theorem eilenbergMacLane_circle : IsEilenbergMacLaneOne (Multiplicative ℤ) Circle where
  pathConnectedSpace := Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  nonempty_mulEquiv z := ⟨Circle.fundamentalGroupEquiv z⟩
  exists_contractible_cover :=
    ⟨ℝ, inferInstance, Circle.exp, Circle.isCoveringMap_exp, inferInstance⟩

end ComplementaryLemmas.CircleSplitting

end
