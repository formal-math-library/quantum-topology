/-
The regroupings of disjoint unions extend over the bounding 3-manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.Bicat.Operations
import Canon.Lemmas.BordismPresentation.Signature.Laws.Structural
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.TightMap

/-!
# Regroupings of disjoint unions are fillable

The regrouping of three summands, the removal of an empty summand and the exchange of two summands
of surfaces are fillable over those of the bounding surfaces of the ends, by the same maps of the
bounding 3-manifolds.  A product over the empty object has a bounding 3-manifold without points.
An inverse of fillable maps is fillable.

## Main results

* `IsFillable.of_rightInverse`.
* `isFillable_sumAssoc`, `isFillable_emptySum`, `isFillable_sumEmpty`, `isFillable_sumComm`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig
open BordismB.ClosedOrientedManifold (empty)

variable {A B A' B' A'' B'' : Obj}

/-- Inverses of fillable maps are fillable. -/
theorem IsFillable.of_rightInverse {f : Hom A B} {g : Hom A' B'}
    {Φ : A.bounding.carrier → A'.bounding.carrier} {Ψ : B.bounding.carrier → B'.bounding.carrier}
    {ψ : f.bordism.carrier → g.bordism.carrier} (h : IsFillable f g Φ Ψ ψ)
    {Φ' : A'.bounding.carrier → A.bounding.carrier} {Ψ' : B'.bounding.carrier → B.bounding.carrier}
    {ψ' : g.bordism.carrier → f.bordism.carrier} (hΦ : RightInverse Φ' Φ)
    (hΨ : RightInverse Ψ' Ψ) (hψ : RightInverse ψ' ψ) : IsFillable g f Φ' Ψ' ψ' := by
  obtain ⟨⟨r, hr, a₁, a₂, a₃⟩, ⟨s, hs, b₁, b₂, b₃⟩⟩ := h
  exact ⟨⟨s, hs, fun q => by simpa only [hΦ q] using b₁ (Φ' q),
      fun q => by simpa only [hψ q] using b₂ (ψ' q),
      fun q => by simpa only [hΨ q] using b₃ (Ψ' q)⟩,
    ⟨r, hr, fun q => by simpa only [hΦ q] using a₁ (Φ' q),
      fun q => by simpa only [hψ q] using a₂ (ψ' q),
      fun q => by simpa only [hΨ q] using a₃ (Ψ' q)⟩⟩

/-- The regrouping of three summands is fillable. -/
theorem isFillable_sumAssoc (f : Hom A B) (g : Hom A' B') (h : Hom A'' B'') :
    IsFillable ((f.sum g).sum h) (f.sum (g.sum h)) (TightMap.sumAssoc A A' A'').bound
      (TightMap.sumAssoc B B' B'').bound (sumAssocBordism f.bordism g.bordism h.bordism) := by
  let e := Homeomorph.sumAssoc f.bounding.carrier g.bounding.carrier h.bounding.carrier
  refine ⟨⟨e, e.continuous, ?_, ?_, ?_⟩, ⟨e.symm, e.symm.continuous, ?_, ?_, ?_⟩⟩ <;>
    rintro ((p | p) | p) <;> rfl

/-- The exchange of two summands is fillable. -/
theorem isFillable_sumComm (f : Hom A B) (g : Hom A' B') :
    IsFillable (f.sum g) (g.sum f) (TightMap.sumComm A A').bound (TightMap.sumComm B B').bound
      (sumCommBordism f.bordism g.bordism) := by
  refine ⟨⟨Sum.swap, continuous_sum_swap, ?_, ?_, ?_⟩,
    ⟨Sum.swap, continuous_sum_swap, ?_, ?_, ?_⟩⟩ <;> rintro (p | p) <;> rfl

section Empty

variable {d : HomOver Obj.empty Obj.empty (cylinder (empty 1))} (hd : d.toHom.IsProductOver id)

include hd

/-- The bounding 3-manifold of a product over the empty object has no points. -/
theorem isEmpty_bounding_of_isProductOver_empty : IsEmpty d.toHom.bounding.carrier := by
  obtain ⟨-, -, e, -⟩ := hd
  exact ⟨fun w => TightMap.isEmpty_bounding_empty.false (e.symm w).2⟩

/-- The removal of an empty summand on the left is fillable. -/
theorem isFillable_emptySum (f : Hom A B) :
    IsFillable (d.toHom.sum f) f (TightMap.emptySum A).bound (TightMap.emptySum B).bound
      (emptySumBordism f.bordism) := by
  have := isEmpty_bounding_of_isProductOver_empty hd
  have := TightMap.isEmpty_bounding_empty
  have := isEmpty_cylinder_empty 1
  refine ⟨⟨Sum.elim isEmptyElim id, continuous_of_discreteTopology.sumElim
    continuous_id, ?_, ?_, ?_⟩, ⟨Sum.inr, continuous_inr, ?_, ?_, ?_⟩⟩ <;>
    rintro (p | p) <;> first | exact isEmptyElim p | rfl

/-- The removal of an empty summand on the right is fillable. -/
theorem isFillable_sumEmpty (f : Hom A B) :
    IsFillable (f.sum d.toHom) f (TightMap.sumEmpty A).bound (TightMap.sumEmpty B).bound
      (sumEmptyBordism f.bordism) := by
  have := isEmpty_bounding_of_isProductOver_empty hd
  have := TightMap.isEmpty_bounding_empty
  have := isEmpty_cylinder_empty 1
  refine ⟨⟨Sum.elim id isEmptyElim, continuous_id.sumElim
    continuous_of_discreteTopology, ?_, ?_, ?_⟩, ⟨Sum.inl, continuous_inl, ?_, ?_, ?_⟩⟩ <;>
    rintro (p | p) <;> first | exact isEmptyElim p | rfl

end Empty

end BordismPresentation.Signature

end
