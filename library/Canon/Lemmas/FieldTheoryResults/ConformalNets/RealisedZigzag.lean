/-
The zigzags of an adjunction of bimodules on realised composites.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalComposition
import Canon.VonNeumann.BimoduleAdjunction

/-!
# Zigzags on realised composites

Composites of bimodules are Connes fusions only up to chosen isomorphisms. An adjunction of
bimodules has a unit and a counit between any such composites, and they satisfy both zigzags.

## Main definitions

* `FieldTheoryResults.ConformalNets.Realisation.adjointUnit`,
  `FieldTheoryResults.ConformalNets.Realisation.adjointCounit`: the unit and the counit.

## Main results

* `FieldTheoryResults.ConformalNets.Realisation.zigzag_first`,
  `FieldTheoryResults.ConformalNets.Realisation.zigzag_second`: the zigzags.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

universe u

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Realisation

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {S : StandardForm M} {T : StandardForm N}
  {X : Bimodule M N} {Y : Bimodule N M} (a : Bimodule.Adjunction S T X Y)
  {L : Bimodule M M} {L' : Bimodule N N} {VS : Bimodule M M} {VT : Bimodule N N}
  (uS : S.toBimodule ≅ VS) (uT : T.toBimodule ≅ VT)
  (xy : Realisation T X Y L) (yx : Realisation S Y X L')

/-- The unit of an adjunction between realised composites. -/
def adjointUnit : VT ⟶ L' :=
  uT.inv ≫ a.unit ≫ fuseHom a.fusion' yx.product (𝟙 Y) (𝟙 X) ≫ yx.iso.hom

/-- The counit of an adjunction between realised composites. -/
def adjointCounit : L ⟶ VS :=
  xy.iso.inv ≫ fuseHom xy.product a.fusion (𝟙 X) (𝟙 Y) ≫ a.counit ≫ uS.hom

/-- **The zigzag on the first bimodule**, computed on realised composites. -/
theorem zigzag_first {C₁ : Bimodule M N} {C₂ : Bimodule M N} {C₃ : Bimodule M N}
    {C₄ : Bimodule M N} (xt : Realisation T X VT C₁) (x_yx : Realisation T X L' C₂)
    (xy_x : Realisation S L X C₃) (sx : Realisation S VS X C₄) :
    xt.map x_yx (𝟙 X) (adjointUnit a uT yx) ≫ (assoc xy xy_x yx x_yx).inv ≫
        xy_x.map sx (adjointCounit a uS xy) (𝟙 X) ≫ (sx.leftUnit uS).hom =
      (xt.rightUnit uT).hom := by
  obtain ⟨XT, X_YX, XY_X, SX, ρ, α, l, Xs, rX, hρ, hα, hl, hXs, hrX, hz⟩ := a.left_zigzag
  obtain rfl : Xs = fuseHom XT X_YX (𝟙 X) a.unit := hom_ext_tmul XT fun ξ η => by
    rw [hXs, fuseHom_tmul]
    exact congrArg (fun ζ => X_YX.tmul ζ _) (Subtype.ext (ContinuousLinearMap.id_comp ξ.1).symm)
  obtain rfl : rX = fuseHom XY_X SX a.counit (𝟙 X) := hom_ext_tmul XY_X fun ξ η => by
    rw [hrX, fuseHom_tmul]
    rfl
  have hρ' : ρ.hom = (fuseRightUnit XT).hom := hom_ext_tmul XT fun ξ v =>
    (hρ ξ v).trans (fuseRightUnit_tmul XT ξ v).symm
  have hl' : l.hom = (fuseLeftUnit SX).hom := hom_ext_tmul SX fun ξ η => by
    obtain ⟨n, hn⟩ := ConnesFusion.exists_rep_eq ξ
    rw [fuseLeftUnit_tmul SX ξ n η hn, ← hl n η]
    exact congrArg (fun ζ => l.hom.toCLM (SX.tmul ζ η)) (Subtype.ext hn.symm)
  have hα' : α.hom = (fuseAssoc a.fusion XY_X a.fusion' X_YX).hom :=
    eq_fuseAssoc_hom _ _ _ _ fun ξ η ζ => hα ξ η ζ
  let rxy : Realisation T X Y a.fusion.toBimodule := ⟨a.fusion, Iso.refl _⟩
  let ryx : Realisation S Y X a.fusion'.toBimodule := ⟨a.fusion', Iso.refl _⟩
  let rxt : Realisation T X T.toBimodule XT.toBimodule := ⟨XT, Iso.refl _⟩
  let rx_yx : Realisation T X a.fusion'.toBimodule X_YX.toBimodule := ⟨X_YX, Iso.refl _⟩
  let rxy_x : Realisation S a.fusion.toBimodule X XY_X.toBimodule := ⟨XY_X, Iso.refl _⟩
  let rsx : Realisation S S.toBimodule X SX.toBimodule := ⟨SX, Iso.refl _⟩
  have hassoc : (assoc rxy rxy_x ryx rx_yx).hom = α.hom := by
    rw [hα', assoc_hom rxy rxy_x ryx rx_yx XY_X X_YX]
    simp [rxy, ryx, rx_yx, rxy_x, fuseHom_id]
  have hn := assoc_natural rxy rxy_x ryx rx_yx xy xy_x yx x_yx (𝟙 X) (𝟙 Y) (𝟙 X)
  rw [hassoc] at hn
  have hn' : rx_yx.map x_yx (𝟙 X) (ryx.map yx (𝟙 Y) (𝟙 X)) ≫ (assoc xy xy_x yx x_yx).inv =
      α.inv ≫ rxy_x.map xy_x (rxy.map xy (𝟙 X) (𝟙 Y)) (𝟙 X) := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hrho : rxt.map xt (𝟙 X) uT.hom ≫ (xt.rightUnit uT).hom = ρ.hom := by
    rw [hρ']
    simpa [map, rxt] using rightUnit_hom xt uT XT
  have : IsIso (rxt.map xt (𝟙 X) uT.hom) := by
    rw [show rxt.map xt (𝟙 X) uT.hom =
      (fuseIso XT xt.product (Iso.refl X) uT ≪≫ xt.iso).hom by simp [map, rxt]]
    infer_instance
  refine (cancel_epi (rxt.map xt (𝟙 X) uT.hom)).1 ?_
  have hu : uT.hom ≫ adjointUnit a uT yx = a.unit ≫ ryx.map yx (𝟙 Y) (𝟙 X) := by
    simp [adjointUnit, map, ryx]
  have hp : rxy.map xy (𝟙 X) (𝟙 Y) ≫ adjointCounit a uS xy = a.counit ≫ uS.hom := by
    simp only [map, adjointCounit, rxy, Iso.refl_inv, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc, fuseHom_comp, Category.id_comp, Category.id_comp, fuseHom_id,
      Category.id_comp]
  have hlam : rsx.map sx uS.hom (𝟙 X) ≫ (sx.leftUnit uS).hom = l.hom := by
    rw [hl']
    simpa [map, rsx] using leftUnit_hom sx uS SX
  have hXs' : rxt.map rx_yx (𝟙 X) a.unit = fuseHom XT X_YX (𝟙 X) a.unit := by
    simp [map, rxt, rx_yx]
  have hrX' : rxy_x.map rsx a.counit (𝟙 X) = fuseHom XY_X SX a.counit (𝟙 X) := by
    simp [map, rxy_x, rsx]
  rw [hrho, reassoc_of% (map_comp rxt xt x_yx (𝟙 X) (𝟙 X) uT.hom (adjointUnit a uT yx)),
    hu, ← reassoc_of% (map_comp rxt rx_yx x_yx (𝟙 X) (𝟙 X) a.unit (ryx.map yx (𝟙 Y) (𝟙 X))), hXs',
    reassoc_of% hn',
    reassoc_of% (map_comp rxy_x xy_x sx (rxy.map xy (𝟙 X) (𝟙 Y)) (adjointCounit a uS xy)
      (𝟙 X) (𝟙 X)), hp, ← reassoc_of% (map_comp rxy_x rsx sx a.counit uS.hom (𝟙 X) (𝟙 X)), hrX',
    hlam]
  exact (ρ.inv_comp_eq.1 hz).trans (Category.comp_id _)

/-- **The zigzag on the second bimodule**, computed on realised composites. -/
theorem zigzag_second {C₁ : Bimodule N M} {C₂ : Bimodule N M} {C₃ : Bimodule N M}
    {C₄ : Bimodule N M} (ty : Realisation T VT Y C₁) (yx_y : Realisation T L' Y C₂)
    (y_xy : Realisation S Y L C₃) (ys : Realisation S Y VS C₄) :
    ty.map yx_y (adjointUnit a uT yx) (𝟙 Y) ≫ (assoc yx yx_y xy y_xy).hom ≫
        y_xy.map ys (𝟙 Y) (adjointCounit a uS xy) ≫ (ys.rightUnit uS).hom =
      (ty.leftUnit uT).hom := by
  obtain ⟨TY, YX_Y, Y_XY, YS, l, α, ρ, sY, Yr, hl, hα, hρ, hsY, hYr, hz⟩ := a.right_zigzag
  obtain rfl : sY = fuseHom TY YX_Y a.unit (𝟙 Y) := hom_ext_tmul TY fun ξ η => by
    rw [hsY, fuseHom_tmul]
    rfl
  obtain rfl : Yr = fuseHom Y_XY YS (𝟙 Y) a.counit := hom_ext_tmul Y_XY fun ξ η => by
    rw [hYr, fuseHom_tmul]
    exact congrArg (fun ζ => YS.tmul ζ _) (Subtype.ext (ContinuousLinearMap.id_comp ξ.1).symm)
  have hρ' : ρ.hom = (fuseRightUnit YS).hom := hom_ext_tmul YS fun ξ v =>
    (hρ ξ v).trans (fuseRightUnit_tmul YS ξ v).symm
  have hl' : l.hom = (fuseLeftUnit TY).hom := hom_ext_tmul TY fun ξ η => by
    obtain ⟨n, hn⟩ := ConnesFusion.exists_rep_eq ξ
    rw [fuseLeftUnit_tmul TY ξ n η hn, ← hl n η]
    exact congrArg (fun ζ => l.hom.toCLM (TY.tmul ζ η)) (Subtype.ext hn.symm)
  have hα' : α.hom = (fuseAssoc a.fusion' YX_Y a.fusion Y_XY).hom :=
    eq_fuseAssoc_hom _ _ _ _ fun ξ η ζ => hα ξ η ζ
  let rxy : Realisation T X Y a.fusion.toBimodule := ⟨a.fusion, Iso.refl _⟩
  let ryx : Realisation S Y X a.fusion'.toBimodule := ⟨a.fusion', Iso.refl _⟩
  let rty : Realisation T T.toBimodule Y TY.toBimodule := ⟨TY, Iso.refl _⟩
  let ryx_y : Realisation T a.fusion'.toBimodule Y YX_Y.toBimodule := ⟨YX_Y, Iso.refl _⟩
  let ry_xy : Realisation S Y a.fusion.toBimodule Y_XY.toBimodule := ⟨Y_XY, Iso.refl _⟩
  let rys : Realisation S Y S.toBimodule YS.toBimodule := ⟨YS, Iso.refl _⟩
  have hassoc : (assoc ryx ryx_y rxy ry_xy).hom = α.hom := by
    rw [hα', assoc_hom ryx ryx_y rxy ry_xy YX_Y Y_XY]
    simp [rxy, ryx, ry_xy, ryx_y, fuseHom_id]
  have hn := assoc_natural ryx ryx_y rxy ry_xy yx yx_y xy y_xy (𝟙 Y) (𝟙 X) (𝟙 Y)
  rw [hassoc] at hn
  have hlam : rty.map ty uT.hom (𝟙 Y) ≫ (ty.leftUnit uT).hom = l.hom := by
    rw [hl']
    simpa [map, rty] using leftUnit_hom ty uT TY
  have : IsIso (rty.map ty uT.hom (𝟙 Y)) := by
    rw [show rty.map ty uT.hom (𝟙 Y) =
      (fuseIso TY ty.product uT (Iso.refl Y) ≪≫ ty.iso).hom by simp [map, rty]]
    infer_instance
  refine (cancel_epi (rty.map ty uT.hom (𝟙 Y))).1 ?_
  have hu : uT.hom ≫ adjointUnit a uT yx = a.unit ≫ ryx.map yx (𝟙 Y) (𝟙 X) := by
    simp [adjointUnit, map, ryx]
  have hp : rxy.map xy (𝟙 X) (𝟙 Y) ≫ adjointCounit a uS xy = a.counit ≫ uS.hom := by
    simp only [map, adjointCounit, rxy, Iso.refl_inv, Category.id_comp, Category.assoc,
      Iso.hom_inv_id_assoc]
    rw [← Category.assoc, fuseHom_comp, Category.id_comp, Category.id_comp, fuseHom_id,
      Category.id_comp]
  have hrho : rys.map ys (𝟙 Y) uS.hom ≫ (ys.rightUnit uS).hom = ρ.hom := by
    rw [hρ']
    simpa [map, rys] using rightUnit_hom ys uS YS
  have hsY' : rty.map ryx_y a.unit (𝟙 Y) = fuseHom TY YX_Y a.unit (𝟙 Y) := by
    simp [map, rty, ryx_y]
  have hYr' : ry_xy.map rys (𝟙 Y) a.counit = fuseHom Y_XY YS (𝟙 Y) a.counit := by
    simp [map, ry_xy, rys]
  rw [hlam, reassoc_of% (map_comp rty ty yx_y uT.hom (adjointUnit a uT yx) (𝟙 Y) (𝟙 Y)),
    hu, ← reassoc_of% (map_comp rty ryx_y yx_y a.unit (ryx.map yx (𝟙 Y) (𝟙 X)) (𝟙 Y) (𝟙 Y)), hsY',
    reassoc_of% hn,
    reassoc_of% (map_comp ry_xy y_xy ys (𝟙 Y) (𝟙 Y) (rxy.map xy (𝟙 X) (𝟙 Y))
      (adjointCounit a uS xy)), hp,
    ← reassoc_of% (map_comp ry_xy rys ys (𝟙 Y) (𝟙 Y) a.counit uS.hom), hYr', hrho]
  exact (l.inv_comp_eq.1 hz).trans (Category.comp_id _)

end Realisation

end FieldTheoryResults.ConformalNets
