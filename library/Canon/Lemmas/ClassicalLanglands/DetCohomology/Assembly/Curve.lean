import Canon.ClassicalLanglands.WeilPairing
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Functorial

/-!
# Base change followed by an identification on a smooth projective curve

For a vector bundle on a family of smooth projective curves, base change followed by an
identification of the pullback of the bundle with another module exists as an isomorphism, is
unique and commutes with isomorphisms of modules.

## Main results

* `AlgebraicGeometry.DetCohomology.exists_isDetBaseChangeTo`,
  `AlgebraicGeometry.IsDetBaseChangeTo.unique`,
  `AlgebraicGeometry.IsDetBaseChangeTo.natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace ClassicalLanglands

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {S S' : Over (Spec (.of k))} {φ : S' ⟶ S}
  {E : (Total f S).Modules} {E₁ : (Total f S').Modules}

/-- For a vector bundle, base change followed by an identification of the pullback exists as an
isomorphism. -/
theorem DetCohomology.exists_isDetBaseChangeTo (φ : S' ⟶ S) (hE : E.IsVectorBundle)
    (u : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E₁) [IsIso u] :
    ∃ β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ≅ detCohomology f S' E₁,
      IsDetBaseChangeTo φ E u β.hom := by
  obtain ⟨β₀, hβ₀, -⟩ := existsUnique_isDetBaseChange_curve hE φ
  exact ⟨β₀ ≪≫ detCohomologyIso (asIso u), asIso u, β₀.hom, rfl, hβ₀, rfl⟩

/-- Base change followed by an identification is unique. -/
theorem IsDetBaseChangeTo.unique (hE : E.IsVectorBundle)
    {u : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E₁}
    {β β' : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E₁}
    (h : IsDetBaseChangeTo φ E u β) (h' : IsDetBaseChangeTo φ E u β') : β = β' := by
  obtain ⟨v, β₀, hv, hβ₀, rfl⟩ := h
  obtain ⟨v', β₀', hv', hβ₀', rfl⟩ := h'
  obtain rfl : v = v' := Iso.ext (hv.trans hv'.symm)
  rw [(existsUnique_isDetBaseChange (exists_resolution_curve hE) φ
    (isQuasiIso_pullback_curve hE φ)).unique hβ₀ hβ₀']

/-- Base change followed by identifications commutes with isomorphisms of modules. -/
theorem IsDetBaseChangeTo.natural (hE : E.IsVectorBundle) {E' : (Total f S).Modules}
    (hE' : E'.IsVectorBundle) {E₁' : (Total f S').Modules} (e : E ≅ E') (e₁ : E₁ ≅ E₁')
    {u : (Scheme.Modules.pullback (totalMap f φ)).obj E ⟶ E₁}
    {u' : (Scheme.Modules.pullback (totalMap f φ)).obj E' ⟶ E₁'}
    (hu : (Scheme.Modules.pullback (totalMap f φ)).map e.hom ≫ u' = u ≫ e₁.hom)
    {β : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E) ⟶ detCohomology f S' E₁}
    {β' : (Scheme.Modules.pullback φ.left).obj (detCohomology f S E') ⟶ detCohomology f S' E₁'}
    (h : IsDetBaseChangeTo φ E u β) (h' : IsDetBaseChangeTo φ E' u' β') :
    (Scheme.Modules.pullback φ.left).map (detCohomologyMap e) ≫ β' =
      β ≫ detCohomologyMap e₁ := by
  obtain ⟨v, β₀, rfl, hβ₀, rfl⟩ := h
  obtain ⟨v', β₀', rfl, hβ₀', rfl⟩ := h'
  rw [← Category.assoc, isDetBaseChange_natural φ e (exists_resolution_curve hE)
    (isQuasiIso_pullback_curve hE φ) (exists_resolution_curve hE')
    (isQuasiIso_pullback_curve hE' φ) hβ₀ hβ₀', Category.assoc,
    ← detCohomologyMap_comp, Category.assoc, ← detCohomologyMap_comp]
  exact congrArg (fun i => β₀ ≫ detCohomologyMap i) (Iso.ext hu)

end AlgebraicGeometry
