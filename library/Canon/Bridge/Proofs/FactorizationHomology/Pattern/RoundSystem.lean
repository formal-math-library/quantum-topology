/-
The system of round discs of a developed surface.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Basic
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.RoundEquivalence

/-!
# The system of round discs

The round families of discs in a developing map are closed under configurations of smaller round
discs, so they form a system; its inclusion in the system of all families is a map of systems.

## Main definitions

* `FactorizationHomology.Bridge.DiscSystem.round`: the system.
* `FactorizationHomology.Bridge.DiscSystem.roundMap`: the inclusion.

## Main results

* `FactorizationHomology.Bridge.DiscSystem.isEquivalence_roundMap`: on the surface of a gluing
  pattern it gives equivalences of fundamental groupoids.
-/

open Set CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe v

variable {S : Type v} [TopologicalSpace S] (o : Canon.SurfaceOrientation S) (D : C(S, ℂ))

/-- The round families of discs in a developing map. -/
@[reducible]
def round : DiscSystem.{v} where
  Y r := RoundDiscs o D r
  pre c := RoundDiscs.precomp c
  pre_pre c d y := Subtype.ext ((disc o).pre_pre c d y.1)
  pre_one y := Subtype.ext ((disc o).pre_one y.1)
  continuous_pre :=
    ((disc o).continuous_pre.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- The inclusion of the round families in all families. -/
def roundMap : Map (round o D) (disc o) where
  toMap _ := ⟨Subtype.val, continuous_subtype_val⟩
  toMap_pre _ _ := rfl

theorem isEquivalence_roundMap {n : ℕ} (P : Surface.GluingPattern n) (r : ℕ) :
    (FundamentalGroupoid.map
      ((roundMap (ofPattern P).orientation (planeDevelop P)).toMap r)).IsEquivalence :=
  isEquivalence_roundInclusion P

end FactorizationHomology.Bridge.DiscSystem

end
