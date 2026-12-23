/-
Surfaces whose fundamental group injects into that of a product with a circle.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.Surface.PointPush.CentreTrivial

/-!
# Loops that are central in a product with a circle

A closed curve in `S × S¹` that is null-homotopic in `S` is central in the fundamental group.  If a
space maps to `S × S¹` with an injection on fundamental groups, then closed curves in it that are
homotopic there to such a curve are homotopic, and if it is a closed surface, then it has genus one
or the curve is null-homotopic.

## Main results

* `ComplementaryLemmas.PreferredClosure.homotopic_of_nullhomotopic_fst`
* `ComplementaryLemmas.PreferredClosure.nullhomotopic_of_nullhomotopic_fst`
-/

open Set Topology Function
open FundamentalGroup

noncomputable section

namespace ComplementaryLemmas.PreferredClosure

variable {B S : Type*} [TopologicalSpace B] [TopologicalSpace S]

/-- A class of `S × S¹` that is trivial in `S` is central. -/
theorem commute_of_map_fst_eq_one {x : S × Circle} {g : FundamentalGroup (S × Circle) x}
    (hg : FundamentalGroup.map ContinuousMap.fst x g = 1) (a : FundamentalGroup (S × Circle) x) :
    Commute a g := by
  refine (prodMulEquiv x.1 x.2).injective (Prod.ext ?_ ?_)
  · have h : (prodMulEquiv x.1 x.2 g).1 = 1 := hg
    rw [map_mul, map_mul, Prod.fst_mul, Prod.fst_mul, h, one_mul, mul_one]
  · refine (Circle.fundamentalGroupEquiv x.2).injective ?_
    rw [map_mul, map_mul, Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, mul_comm]

variable {E : C(B, S × Circle)}
  (hE : ∀ {y z : B} {p p' : Path y z},
    (p.map E.continuous).Homotopic (p'.map E.continuous) → p.Homotopic p')

include hE

/-- If homotopies between paths come from the larger space, the fundamental group injects. -/
theorem injective_map_of_homotopic (y : B) : Injective (FundamentalGroup.map E y) := by
  rintro ⟨p⟩ ⟨p'⟩ h
  exact Quotient.sound (hE (Quotient.exact h))

variable {u v : C(Circle, B)}

/-- **Closed curves that are central in `S × S¹` and homotopic there are homotopic.** -/
theorem homotopic_of_nullhomotopic_fst [PathConnectedSpace B]
    (huv : (E.comp u).Homotopic (E.comp v))
    (hu : (ContinuousMap.fst.comp (E.comp u)).Nullhomotopic) : u.Homotopic v := by
  obtain ⟨q⟩ := PathConnectedSpace.joined (u 1) (v 1)
  have h1 := representsLoop_circleClass u
  have h2 : RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass v)) v :=
    representsLoop_symm_circleClass q
  have h3 := (h1.map E).of_homotopic huv
  have h4 := (h1.map E).map ContinuousMap.fst |>.eq_one_iff_nullhomotopic.2 hu
  obtain ⟨a, ha⟩ := isConj_iff.1 (h3.isConj (h2.map E))
  rw [(commute_of_map_fst_eq_one h4 a).eq, mul_inv_cancel_right] at ha
  exact h1.homotopic (injective_map_of_homotopic hE _ ha ▸ h2)

/-- **A closed curve of a closed surface of genus at least two that is central in `S × S¹` is
null-homotopic.** -/
theorem nullhomotopic_of_nullhomotopic_fst {g : ℕ} (hB : Surface.IsOfType B g 0 0) (hg : 1 < g)
    (hu : (ContinuousMap.fst.comp (E.comp u)).Nullhomotopic) : u.Nullhomotopic := by
  have h1 := representsLoop_circleClass u
  have h4 := (h1.map E).map ContinuousMap.fst |>.eq_one_iff_nullhomotopic.2 hu
  refine h1.eq_one_iff_nullhomotopic.1 ?_
  rw [← Subgroup.mem_bot, ← hB.center_fundamentalGroup_eq_bot (by omega) (u 1),
    Subgroup.mem_center_iff]
  exact fun a => injective_map_of_homotopic hE _ (by
    rw [map_mul, map_mul]
    exact commute_of_map_fst_eq_one h4 _)

end ComplementaryLemmas.PreferredClosure
