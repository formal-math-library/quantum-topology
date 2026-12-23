/-
Spaces which carry an edge inside a subset.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Classes
import Canon.Lemmas.Duality.SmallCochains

/-!
# Spaces carried over an edge

A space `C` under the edge `D` is carried by a subset `T` when it maps to `T` and `T` retracts to
it, both over the edge.  The cocycles of `C` are then, on the edge, the cochains closed on `T`.

## Main definitions

* `BordismPresentation.SignatureLayer.closedCochains T`: the one-cochains closed on `T`.
* `BordismPresentation.SignatureLayer.IsCarriedBy T η k`.
-/

open Set Function Module AlgebraicTopology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X D C : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace C]

/-- The one-cochains which are cocycles on a set. -/
def closedCochains (T : Set X) : Submodule ℝ (singularCochain X ℝ 1) where
  carrier := {θ | IsVanishingOn (singularCoboundary ℝ X ℝ 1 θ) T}
  add_mem' h h' := by
    show IsVanishingOn (singularCoboundary ℝ X ℝ 1 _) T
    rw [map_add]
    exact h.add h'
  zero_mem' := by
    show IsVanishingOn (singularCoboundary ℝ X ℝ 1 0) T
    rw [map_zero]
    exact isVanishingOn_zero _ T
  smul_mem' r θ h := by
    show IsVanishingOn (singularCoboundary ℝ X ℝ 1 _) T
    rw [map_smul]
    exact h.smul r

/-- The space `C` maps to `T` over the edge, and `T` retracts to it over the edge. -/
def IsCarriedBy (T : Set X) (η : C(D, X)) (k : C(D, C)) : Prop :=
  (∃ m : C(C, X), (∀ x, m x ∈ T) ∧ m.comp k = η) ∧
    ∃ r : C(T, C), ∀ y (hy : η y ∈ T), r ⟨η y, hy⟩ = k y

variable {T : Set X} {η : C(D, X)} {k : C(D, C)}

/-- The edge lies in a set which carries it. -/
theorem IsCarriedBy.mem (h : IsCarriedBy T η k) (y : D) : η y ∈ T := by
  obtain ⟨⟨m, hm, he⟩, -⟩ := h
  rw [← he]
  exact hm _

/-- A cocycle of the space is on the edge a cochain closed on the set. -/
theorem IsCarriedBy.exists_mem_closedCochains (h : IsCarriedBy T η k)
    {x : singularCochain C ℝ 1} (hx : singularCoboundary ℝ C ℝ 1 x = 0) :
    ∃ θ ∈ closedCochains T, singularCochainMap ℝ ℝ 1 η θ = singularCochainMap ℝ ℝ 1 k x := by
  obtain ⟨r, hr⟩ := h.2
  let ι := (ContinuousMap.id X).restrict T
  let θ := singularCochainExtend ℝ ℝ 1 ι (singularCochainMap ℝ ℝ 1 r x)
  have hι : singularCochainMap ℝ ℝ 1 ι θ = singularCochainMap ℝ ℝ 1 r x :=
    singularCochainMap_singularCochainExtend (R := ℝ) 1 ι Subtype.val_injective _
  refine ⟨θ, ?_, ?_⟩
  · refine (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_
    rw [singularCochainMap_singularCoboundary, hι, ← singularCochainMap_singularCoboundary, hx,
      map_zero]
  · let η' : C(D, T) := ⟨fun y => ⟨η y, h.mem y⟩, η.continuous.subtype_mk _⟩
    show singularCochainMap ℝ ℝ 1 (ι.comp η') θ = singularCochainMap ℝ ℝ 1 k x
    rw [singularCochainMap_comp, LinearMap.comp_apply, hι, ← LinearMap.comp_apply,
      ← singularCochainMap_comp, show r.comp η' = k from ContinuousMap.ext fun y => hr y _]

end BordismPresentation.SignatureLayer
