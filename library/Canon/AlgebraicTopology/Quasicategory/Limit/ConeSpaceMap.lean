import Canon.AlgebraicTopology.Quasicategory.Limit
/-!
# Images of cones

A map of simplicial sets takes the cones over a diagram to the cones over its image. It sends a cone
to a limit exactly when the image of the cone is a limit cone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- Postcomposition with `F` on `Δ¹`-paths commutes with evaluation at a vertex.

Catalogue: qt-def-left-exact-functor. -/
theorem coneSpaceMap_evVertex_naturality {X Y : SSet.{u}} (F : X ⟶ Y) (i : Fin 2) :
    eHomWhiskerLeft SSet Δ[1] F ≫ Y.evVertex i =
      X.evVertex i ≫ eHomWhiskerLeft SSet Δ[0] F :=
  eHom_whisker_exchange SSet _ F

/-- The identification `X ≅ X^{Δ⁰}` is natural in `X`.

Catalogue: qt-def-left-exact-functor. -/
theorem coneSpaceMap_toEHom_naturality {X Y : SSet.{u}} (F : X ⟶ Y) :
    F ≫ Y.toEHomStdSimplexZero = X.toEHomStdSimplexZero ≫ eHomWhiskerLeft SSet Δ[0] F := by
  have e (B : SSet.{u}) : B.toEHomStdSimplexZero = curry (snd _ _) := by ext n x; rfl
  rw [e, e]
  change F ≫ curry (snd _ _) = curry (snd _ _) ≫ (ihom Δ[0]).map F
  rw [← curry_natural_left, whiskerLeft_snd, ← curry_natural_right]

/-- Postcomposition with `F` sends the vertex of a diagram `q` to the vertex of `q ≫ F`.

Catalogue: qt-def-left-exact-functor. -/
theorem coneSpaceMap_diagramVertex {K X Y : SSet.{u}} (q : K ⟶ X) (F : X ⟶ Y) :
    ((ihom K).map F).app _ (diagramVertex q) = diagramVertex (q ≫ F) := by
  rw [diagramVertex, diagramVertex, ← yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- The map of cone spaces induced by `F : X ⟶ Y`: a cone over `p : K ⟶ X` with apex `x` and
legs `λ` goes to the cone over `p ≫ F` with apex `F x` and legs `F ∘ λ`. It is the map that
`SSet.MapsToLimit` reads implicitly; `SSet.coneApex_coneSpaceMap` and
`SSet.coneLegs_coneSpaceMap` compute it on vertices.
Not claimed: `X` and `Y` are any simplicial sets; that the map is a functor of quasi-categories
when `X` and `Y` are quasi-categories is not proved here.

Catalogue: qt-def-left-exact-functor. -/
noncomputable def coneSpaceMap {K X Y : SSet.{u}} (F : X ⟶ Y) (p : K ⟶ X) :
    coneSpace p ⟶ coneSpace (p ≫ F) :=
  pullback.map _ _ _ _ ((ihom K).map (eHomWhiskerLeft SSet Δ[1] F)) F
    ((ihom K).map (eHomWhiskerLeft SSet Δ[0] F) ⊗ₘ (ihom K).map (eHomWhiskerLeft SSet Δ[0] F))
    (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, tensorHom_fst, tensorHom_snd, lift_fst_assoc, lift_snd_assoc,
          lift_fst, lift_snd] <;>
        rw [← Functor.map_comp, ← Functor.map_comp, coneSpaceMap_evVertex_naturality])
    (by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc, lift_fst]
        rw [← curry_natural_right, Category.assoc, ← coneSpaceMap_toEHom_naturality,
          ← curry_natural_left, whiskerLeft_snd_assoc]
      · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc, lift_snd, comp_const]
        rw [const_comp, coneSpaceMap_diagramVertex, Category.assoc,
          ← coneSpaceMap_toEHom_naturality])

/-- The apex of the image cone is the image of the apex.

Catalogue: qt-def-left-exact-functor. -/
theorem coneApex_coneSpaceMap {K X Y : SSet.{u}} (F : X ⟶ Y) (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) :
    coneApex ((coneSpaceMap F p).app _ c) = F.app _ (coneApex c) := by
  change ((coneSpaceMap F p ≫ pullback.snd _ _).app _ c) = _
  rw [coneSpaceMap, pullback.lift_snd]
  rfl

/-- The legs of the image cone are the images of the legs.

Catalogue: qt-def-left-exact-functor. -/
theorem coneLegs_coneSpaceMap {K X Y : SSet.{u}} (F : X ⟶ Y) (p : K ⟶ X)
    (c : (coneSpace p) _⦋0⦌) :
    coneLegs ((coneSpaceMap F p).app _ c) =
      ((ihom K).map ((ihom Δ[1]).map F)).app _ (coneLegs c) := by
  change ((coneSpaceMap F p ≫ pullback.fst _ _).app _ c) = _
  rw [coneSpaceMap, pullback.lift_fst]
  rfl

/-- A cone is determined by its legs and its apex.

Catalogue: qt-def-left-exact-functor. -/
theorem coneSpace_ext_of_legs_apex {K X : SSet.{u}} {p : K ⟶ X} {c c' : (coneSpace p) _⦋0⦌}
    (h₁ : coneLegs c = coneLegs c') (h₂ : coneApex c = coneApex c') : c = c' := by
  apply yonedaEquiv.symm.injective
  apply pullback.hom_ext <;> apply yonedaEquiv.injective <;>
    simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exacts [h₁, h₂]

/-- `F` sends the cone `c` to a limit (`SSet.MapsToLimit`) exactly when the image of `c` under
`SSet.coneSpaceMap F p` is a limit cone (`SSet.IsLimitCone`).

Catalogue: qt-def-left-exact-functor. -/
theorem mapsToLimit_iff_isLimitCone_coneSpaceMap {K X Y : SSet.{u}} (F : X ⟶ Y) {p : K ⟶ X}
    (c : (coneSpace p) _⦋0⦌) :
    MapsToLimit F c ↔ IsLimitCone ((coneSpaceMap F p).app _ c) := by
  constructor
  · rintro ⟨c', h₁, h₂, h⟩
    have : c' = (coneSpaceMap F p).app _ c :=
      coneSpace_ext_of_legs_apex (h₂.trans (coneLegs_coneSpaceMap F p c).symm)
        (h₁.trans (coneApex_coneSpaceMap F p c).symm)
    exact this ▸ h
  · intro h
    exact ⟨_, coneApex_coneSpaceMap F p c, coneLegs_coneSpaceMap F p c, h⟩

end SSet
