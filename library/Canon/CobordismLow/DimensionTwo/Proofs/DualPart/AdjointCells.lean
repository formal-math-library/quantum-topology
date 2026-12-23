import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full

/-!
# Adjoints in a union of path components

A map of bisimplicial spaces that is levelwise an inclusion of path components, and whose image
contains a point as soon as it contains its vertices in the second direction, keeps the adjoints
whose adjunction cells lie in the image.

## Main results

* `CobordismLow.DimensionTwo.DualPart.π₀_triangleOf_eq`: the two outer triangles of an adjunction
  cell lie in one component.
* `CobordismLow.DimensionTwo.DualPart.admitsAdjointCells_of_componentInclusion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}

/-- In complete rows the two outer triangles of an adjunction cell lie in one component. -/
theorem π₀_triangleOf_eq (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hc : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (hz : AdmitsAdjoints.IsAdjunctionCell Y z) :
    SSet.π₀.mk (triangleOf Y z 0 1 2) = SSet.π₀.mk (triangleOf Y z 2 3 4) := by
  obtain ⟨q, η, ε, ⟨hqs, hqt, -⟩⟩ := exists_isLevelZigzag hrows hc hz
  exact ((congrArg SSet.π₀.mk hqt).symm.trans (π₀_eq_of_constArrow q).symm).trans
    (congrArg SSet.π₀.mk hqs)

variable {ψ : Y' ⟶ Y}

/-- The part on a union of path components has adjoints when its 1-morphisms have adjoints with
adjunction cells in it. -/
theorem admitsAdjointCells_of_componentInclusion
    (hψ : ∀ a b, IsComponentInclusion ((ψ.app a).app b))
    (kY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
    (cover : ∀ (a : SimplexCategoryᵒᵖ) {l : ℕ} (z : ((Y.obj a) _⦋l⦌) _⦋0⦌),
      (∀ w : Fin (l + 1), ((Y.obj a).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ w).op).app (op ⦋0⦌) z ∈
        Set.range ((ψ.app a).app (op ⦋0⦌) |>.app (op ⦋0⦌))) →
      z ∈ Set.range ((ψ.app a).app (op ⦋l⦌) |>.app (op ⦋0⦌)))
    (h : ∀ f : levelPoint Y' 1,
      (∃ z : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y z ∧
        SSet.π₀.mk (edgeOf Y z 1 2) = SSet.π₀.mk (mapPoint ψ f) ∧
          z ∈ Set.range (mapPoint ψ)) ∧
      ∃ z : levelPoint Y 4, AdmitsAdjoints.IsAdjunctionCell Y z ∧
        SSet.π₀.mk (edgeOf Y z 2 3) = SSet.π₀.mk (mapPoint ψ f) ∧
          z ∈ Set.range (mapPoint ψ)) : AdmitsAdjointCells Y' := by
  have harr : ∀ a, ContainsArrows (ψ.app a) := fun a e hs ht => cover a e fun w => by
    fin_cases w
    · exact hs
    · exact ht
  have htri : ∀ a, ContainsTriangles (ψ.app a) := fun a z hz => cover a z fun w => by
    have hw : ∀ v : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = v := by decide
    obtain ⟨j, c, hc⟩ := hw w
    obtain ⟨x, hx⟩ := hz j
    refine ⟨((Y'.obj a).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ c).op).app (op ⦋0⦌) x, ?_⟩
    rw [← NatTrans.comp_app_apply, (ψ.app a).naturality, NatTrans.comp_app_apply, hx,
      SimplicialObject.δ, ← NatTrans.comp_app_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]
    exact congrArg (fun r => ((Y.obj a).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ r).op).app
      (op ⦋0⦌) z) hc
  intro f
  have key : ∀ {i j : Fin 5} {z : levelPoint Y 4}, AdmitsAdjoints.IsAdjunctionCell Y z →
      SSet.π₀.mk (edgeOf Y z i j) = SSet.π₀.mk (mapPoint ψ f) → z ∈ Set.range (mapPoint ψ) →
      ∃ ω, AdmitsAdjoints.IsAdjunctionCell Y' ω ∧
        SSet.π₀.mk (edgeOf Y' ω i j) = SSet.π₀.mk f := by
    rintro i j _ hz e ⟨ω, rfl⟩
    refine ⟨ω, isAdjunctionCell_of_componentInclusion hψ kY harr htri hz, ?_⟩
    have := kY (op ⦋1⦌) (op ⦋0⦌)
    refine injective_mapπ₀_of_componentInclusion (hψ (op ⦋1⦌) (op ⦋0⦌)) ?_
    rw [← π₀_mk_edgeOf_map ψ, SSet.mapπ₀_mk]
    exact e
  obtain ⟨⟨z, hz, e, hr⟩, ⟨z', hz', e', hr'⟩⟩ := h f
  exact ⟨key hz e hr, key hz' e' hr'⟩

end CobordismLow.DimensionTwo.DualPart
