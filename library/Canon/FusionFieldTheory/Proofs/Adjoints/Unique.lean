/-
Uniqueness of adjoint 1-morphisms up to paths.
-/
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.Adjoints
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full

/-!
# Uniqueness of adjoint 1-morphisms

In a bisimplicial space that is complete Segal in its second direction and Segal in its first, two
right adjoints of one 1-morphism lie in one path component.

## Main results

* `FusionFieldTheory.π₀_mk_eq_of_isAdjointPair`
* `FusionFieldTheory.isAdjointPair_of_π₀_mk_eq`
* `FusionFieldTheory.isAdjointPair_of_componentInclusion`: inclusions of components reflect
  adjoint pairs between 1-morphisms that have adjoints in the part.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge Bicategory
open HigherCat.AdmitsAdjoints CobordismLow.DimensionTwo.DualPart CobordismGeneral.Algebras

namespace FusionFieldTheory

variable {Y : SimplicialObject (SimplicialObject SSet.{u})}
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))

include hr hc₁ in
/-- Being an adjoint pair depends on the path components of the two 1-morphisms only. -/
theorem isAdjointPair_of_π₀_mk_eq {l l' r r' : levelPoint Y 1} (h : IsAdjointPair Y l r)
    (el : SSet.π₀.mk l' = SSet.π₀.mk l) (er : SSet.π₀.mk r' = SSet.π₀.mk r) :
    IsAdjointPair Y l' r' := by
  obtain ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, ⟨e₂, he₂, hs₂, ht₂⟩⟩ := h
  have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  exact ⟨z, hz,
    exists_isIso_of_π₀_eq (el.trans ((congrArg SSet.π₀.mk hs₁).symm.trans
      ((π₀_eq_of_isIso_arrow hc₁ e₁ he₁).trans (congrArg SSet.π₀.mk ht₁)))),
    exists_isIso_of_π₀_eq (er.trans ((congrArg SSet.π₀.mk hs₂).symm.trans
      ((π₀_eq_of_isIso_arrow hc₁ e₂ he₂).trans (congrArg SSet.π₀.mk ht₂))))⟩

variable (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hr hc hc₁ hc₂ in
/-- Two right adjoints of a 1-morphism lie in one component. -/
theorem π₀_mk_eq_of_isAdjointPair {l r r' : levelPoint Y 1} (h : IsAdjointPair Y l r)
    (h' : IsAdjointPair Y l r') : SSet.π₀.mk r = SSet.π₀.mk r' := by
  obtain ⟨a, b, c, rfl⟩ := exists_markedArr_over hr hc l
  have key : ∀ {r : levelPoint Y 1}, IsAdjointPair Y (mapPoint (pinnedι Y) (MarkedArr.edge c)) r →
      ∃ g : b ⟶ a, Nonempty (c ⊣ g) ∧
        SSet.π₀.mk (mapPoint (pinnedι Y) (MarkedArr.edge g)) = SSet.π₀.mk r := by
    rintro r ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, ⟨e₂, he₂, hs₂, ht₂⟩⟩
    obtain ⟨ω, α, β, _, _, η, ε, hπ, hω, hd⟩ := exists_pinned_adjunction_left hr hc hc₂ hz
      (MarkedArr.edge c) ((congrArg SSet.π₀.mk hs₁).symm.trans
        ((π₀_eq_of_isIso_arrow hc₁ e₁ he₁).trans (congrArg SSet.π₀.mk ht₁)))
    obtain ⟨g, hg, adj⟩ := exists_adjunction_left c hπ hd
    refine ⟨g, adj, (congrArg (fun t => SSet.π₀.mk (mapPoint (pinnedι Y) t)) hg).trans
      (hω.trans ?_)⟩
    exact ((π₀_eq_of_isIso_arrow hc₁ e₂ he₂).trans (congrArg SSet.π₀.mk ht₂)).symm.trans
      (congrArg SSet.π₀.mk hs₂)
  obtain ⟨g, ⟨adj⟩, hg⟩ := key h
  obtain ⟨g', ⟨adj'⟩, hg'⟩ := key h'
  have i := conjugateIsoEquiv adj adj' (Iso.refl c)
  refine hg.symm.trans ((π₀_mapPoint_eq_of_iso hr hc hc₁ ?_).trans hg')
  exact (show MarkedArr.point g ≅ MarkedArr.point g' from
    ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩)

open CobordismLow.DualLink (IsComponentInclusion) in
include hr hc hc₁ hc₂ in
/-- An inclusion of path components reflects adjoint pairs whose left member has some right
adjoint in the part. -/
theorem isAdjointPair_of_componentInclusion {Y₀ : SimplicialObject (SimplicialObject SSet.{u})}
    (hr₀ : ∀ a, IsSegalSpace (Y₀.obj a)) (hc₀ : IsCompleteSegalSpace (Y₀ _⦋1⦌)) (ψ : Y₀ ⟶ Y)
    (hψ : IsComponentInclusion ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌))) {l r : levelPoint Y₀ 1}
    (hl : ∃ r', IsAdjointPair Y₀ l r')
    (h : IsAdjointPair Y (mapPoint ψ l) (mapPoint ψ r)) : IsAdjointPair Y₀ l r := by
  obtain ⟨r', hr'⟩ := hl
  have := (hr (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  have e := π₀_mk_eq_of_isAdjointPair hr hc hc₁ hc₂ h
    (exists_simplex_edges_map ψ (fun _ hω => UnitCounitCell.map ψ hω) 1 2 2 3 l r' hr')
  exact isAdjointPair_of_π₀_mk_eq hr₀ hc₀ hr' rfl
    (injective_mapπ₀_of_componentInclusion hψ
      ((SSet.mapπ₀_mk _ _).trans (e.trans (SSet.mapπ₀_mk _ _).symm)))

end FusionFieldTheory
