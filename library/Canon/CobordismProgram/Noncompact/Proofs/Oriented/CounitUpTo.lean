import Canon.CobordismProgram.Noncompact.Proofs.Oriented.PathTransport

/-!
# Counits up to an identification of the target

A 2-morphism out of the composite of two 1-morphisms may end at a 1-morphism that is only
isomorphic to an identity.  It is a counit up to this identification when an adjunction has a
counit which agrees with it up to invertible 2-morphisms at both ends.  In a space with Segal
columns this is the same as being, after some invertible 2-morphism at the target, a counit.

## Main definitions

* `CobordismProgram.Oriented.IsCounitUpTo X t e`: `e` is a counit up to the ends.

## Main results

* `CobordismProgram.Oriented.exists_isCounitArrow_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismProgram.Noncompact (isComposite_assoc isIso_of_isComposite)

noncomputable section

namespace CobordismProgram.Oriented

/-- The 2-morphism `e` is a counit up to invertible 2-morphisms at its ends: the images of the
counit of some adjunction and of `e` become equal after an isomorphism of the composable pairs at
the source and an invertible 2-morphism at the target. -/
def IsCounitUpTo (X : NUpleSimplicialSpace.{0} (1 + 1))
    (t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌) (e : HoArrow (pairLevels X _⦋1⦌)) : Prop :=
  ∃ (a : Fin 2 → X.Obj) (ω : (((twoObjects X a) _⦋4⦌) _⦋0⦌) _⦋0⦌)
    (η ε : HoArrow ((twoObjects X a) _⦋1⦌)) (W : HoArrow (pairLevels X _⦋2⦌))
    (v q : HoArrow (pairLevels X _⦋1⦌)),
    IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects X a) ω η ε ∧ W.IsIso ∧
    W.src = (((twoObjectsFst X a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (triangleOf (twoObjects X a) ω 0 1 2) ∧
    W.tgt = t ∧ HoArrow.IsComposite (W.map ((pairLevels X).δ 1)) e v ∧ q.IsIso ∧
    HoArrow.IsComposite (ε.map ((twoObjectsFst X a).app (op ⦋1⦌))) q v

variable {X : NUpleSimplicialSpace.{0} (1 + 1)} {t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌}
  {v : HoArrow (pairLevels X _⦋1⦌)}

/-- The last degenerate edge of a triangle is the one of the simplex it comes from. -/
theorem edgeOf_triangleOf_last {Y : SimplicialObject (SimplicialObject SSet.{0})}
    (ω : ((Y _⦋4⦌) _⦋0⦌) _⦋0⦌) :
    edgeOf Y (triangleOf Y ω 0 1 2) 2 2 = edgeOf Y ω 2 2 := by
  let f : (⦋2⦌ : SimplexCategory) ⟶ ⦋4⦌ :=
    SimplexCategory.mkOfLeComp (0 : Fin 5) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left le_sup_left
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
    SimplexCategory.mkOfLe (2 : Fin 3) (2 ⊔ 2) le_sup_left
  refine (congrArg (fun m : Y _⦋4⦌ ⟶ Y _⦋1⦌ ↦ (m.app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (Y.map_comp f.op g.op)).symm.trans ?_
  refine congrArg (fun g ↦ ((Y.map (Quiver.Hom.op g)).app (op ⦋0⦌)).app (op ⦋0⦌) ω) ?_
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))

/-- **Counits up to an identification of the target** are the 2-morphisms which become counits
after an invertible 2-morphism at the target. -/
theorem exists_isCounitArrow_iff (hX : IsCompleteNFoldSegal X)
    (hS : IsSegalSpace (pairLevels X _⦋1⦌)) :
    (∃ q e : HoArrow (pairLevels X _⦋1⦌), q.IsIso ∧ HoArrow.IsComposite v q e ∧
      IsCounitArrow X hX t e) ↔ IsCounitUpTo X t v := by
  constructor
  · rintro ⟨q, e, hq, hvq, -, a, ω, η, ε, W, z, hω, hW, hs, ht, hWe, hε⟩
    -- move the identification at the target to the side of the counit
    obtain ⟨q', hq', hqq', hq'q⟩ := exists_inverse hS hq
    let top := W.map ((pairLevels X).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)
    obtain ⟨x, hx⟩ := hS.exists_composite (f := W.map ((pairLevels X).δ 1)) (g := v)
      (hWe.endpoints.1.trans hvq.endpoints.2.1)
    have hxq : HoArrow.IsComposite x q z := (isComposite_assoc hS hx hvq).2 hWe
    obtain ⟨r, hr⟩ := hS.exists_composite (f := top) (g := q')
      (hε.endpoints.2.2.symm.trans (hxq.endpoints.2.2.trans hqq'.endpoints.1))
    obtain ⟨x', hx'⟩ := hS.exists_composite (f := z) (g := q')
      (hxq.endpoints.2.2.trans hqq'.endpoints.1)
    have hid := (isComposite_assoc hS hxq hqq').1 hx'
    rw [← hxq.endpoints.1] at hid
    obtain rfl := HoArrow.IsComposite.unique hS hid (hS.composite_id x)
    exact ⟨a, ω, η, ε, W, x', r, hω, hW, hs, ht, hx,
      isIso_of_isComposite hS hr (hW.map _) hq', (isComposite_assoc hS hε hr).1 hx'⟩
  · rintro ⟨a, ω, η, ε, W, x, r, hω, hW, hs, ht, hWv, hr, hεr⟩
    let top := W.map ((pairLevels X).map (SimplexCategory.mkOfLe (2 : Fin 3) 2 le_rfl).op)
    have hend : ε.tgt = edgeOf (twoObjects X a) ω 2 2 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hω
      exact h
    have htop : top.src = (ε.map ((twoObjectsFst X a).app (op ⦋1⦌))).tgt := by
      rw [HoArrow.tgt_map, hend, ← edgeOf_triangleOf_last]
      refine (HoArrow.src_map _ _).trans
        ((congrArg (fun y ↦ edgeOf (pairLevels X) y 2 2) hs).trans ?_)
      exact edgeOf_map (twoObjectsFst X a) _ 2 2
    obtain ⟨r', hr', hrr', hr'r⟩ := exists_inverse hS hr
    obtain ⟨q, hq⟩ := hS.exists_composite (f := r') (g := top)
      (hrr'.endpoints.2.2.symm.trans ((HoArrow.tgt_id _).trans
        (hεr.endpoints.1.symm.trans htop.symm)))
    obtain ⟨e, he⟩ := hS.exists_composite (f := v) (g := q)
      (hWv.endpoints.2.2.symm.trans (hεr.endpoints.2.2.trans
        (hrr'.endpoints.1.trans hq.endpoints.2.1.symm)))
    obtain ⟨z, hz⟩ := hS.exists_composite (f := x) (g := q)
      (hεr.endpoints.2.2.trans (hrr'.endpoints.1.trans hq.endpoints.2.1.symm))
    have hWe := (isComposite_assoc hS hWv he).1 hz
    obtain ⟨top', htop'⟩ := hS.exists_composite (f := r) (g := q)
      (hrr'.endpoints.1.trans hq.endpoints.2.1.symm)
    have hcancel := (isComposite_assoc hS hrr' hq).2 htop'
    rw [← hεr.endpoints.1, ← htop] at hcancel
    obtain rfl := HoArrow.IsComposite.unique hS hcancel (hS.id_composite top)
    have hεtop := (isComposite_assoc hS hεr htop').1 hz
    refine ⟨q, e, isIso_of_isComposite hS hq hr' (hW.map _), he, ?_, a, ω, η, ε, W, z, hω, hW, hs,
      ht, hWe, hεtop⟩
    rw [he.endpoints.2.2, hq.endpoints.2.2, HoArrow.tgt_map, ht]
    rfl

end CobordismProgram.Oriented

end
