/-
Sectors and intertwiners read in a bicategory.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealisedZigzag
import Canon.FieldTheoryResults.ConformalNets.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Sectors and intertwiners read in a bicategory

A reading of the sectors between two finite nets sends defects to objects, sectors to 1-morphisms
and maps of their bimodules to 2-morphisms, realised Connes fusions being composites compatibly
with the associator and the unitors. Under a reading an adjunction of bimodules becomes an
adjunction in the bicategory.

## Main definitions

* `FieldTheoryResults.ConformalNets.SectorReading`: readings.

## Main results

* `FieldTheoryResults.ConformalNets.SectorReading.nonempty_adjunction`: the adjunction.
-/

open CategoryTheory Bicategory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

universe w v u

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- A reading of the sectors between two finite nets in a bicategory: defects become objects,
separable sectors 1-morphisms and maps of their bimodules 2-morphisms, realised Connes fusions
becoming composites and standard bimodules identities. -/
structure SectorReading (A B : FiniteNet) (W : Type u) [Bicategory.{w, v} W] where
  /-- The object of a defect. -/
  obj : Defect A B → W
  /-- The 1-morphism of a sector. -/
  two : ∀ {D E : Defect A B}, DefectSector D E → (obj D ⟶ obj E)
  /-- The 2-morphism of an intertwiner. -/
  three : ∀ {D E : Defect A B} {H K : DefectSector D E},
    (H.sector.toBimodule ⟶ K.sector.toBimodule) → (two H ⟶ two K)
  /-- The identity intertwiner becomes the identity. -/
  three_id : ∀ {D E : Defect A B} (H : DefectSector D E),
    three (𝟙 H.sector.toBimodule) = 𝟙 (two H)
  /-- Composites of intertwiners become composites. -/
  three_comp : ∀ {D E : Defect A B} {H K L : DefectSector D E}
    (f : H.sector.toBimodule ⟶ K.sector.toBimodule)
    (g : K.sector.toBimodule ⟶ L.sector.toBimodule), three (f ≫ g) = three f ≫ three g
  /-- An isometrically realised fusion is a composite. -/
  comp : ∀ {D E F : Defect A B} {S : StandardForm (E.net.alg BiInterval.standard).alg}
    {H : DefectSector D E} {K : DefectSector E F} {L : DefectSector D F}
    (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule),
    (∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖) → (two H ≫ two K ≅ two L)
  /-- The comparisons are natural. -/
  comp_natural : ∀ {D E F : Defect A B} {S : StandardForm (E.net.alg BiInterval.standard).alg}
    {H H' : DefectSector D E} {K K' : DefectSector E F} {L L' : DefectSector D F}
    (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖)
    (r' : Realisation S H'.sector.toBimodule K'.sector.toBimodule L'.sector.toBimodule)
    (hr' : ∀ v, ‖r'.iso.hom.toCLM v‖ = ‖v‖) (f : H.sector.toBimodule ⟶ H'.sector.toBimodule)
    (g : K.sector.toBimodule ⟶ K'.sector.toBimodule),
    (three f ▷ two K ≫ two H' ◁ three g) ≫ (comp r' hr').hom =
      (comp r hr).hom ≫ three (r.map r' f g)
  /-- A sector isometric to a standard bimodule is an identity. -/
  unit : ∀ {D : Defect A B} {S : StandardForm (D.net.alg BiInterval.standard).alg}
    {V : DefectSector D D} (u : S.toBimodule ≅ V.sector.toBimodule),
    (∀ v, ‖u.hom.toCLM v‖ = ‖v‖) → (𝟙 (obj D) ≅ two V)
  /-- The associator is the associator of Connes fusion. -/
  comp_assoc : ∀ {D E F G : Defect A B} {S : StandardForm (E.net.alg BiInterval.standard).alg}
    {T : StandardForm (F.net.alg BiInterval.standard).alg} {H : DefectSector D E}
    {K : DefectSector E F} {L : DefectSector F G} {P : DefectSector D F} {Q : DefectSector E G}
    {R R' : DefectSector D G}
    (xy : Realisation S H.sector.toBimodule K.sector.toBimodule P.sector.toBimodule)
    (hxy : ∀ v, ‖xy.iso.hom.toCLM v‖ = ‖v‖)
    (xy_z : Realisation T P.sector.toBimodule L.sector.toBimodule R.sector.toBimodule)
    (hxy_z : ∀ v, ‖xy_z.iso.hom.toCLM v‖ = ‖v‖)
    (yz : Realisation T K.sector.toBimodule L.sector.toBimodule Q.sector.toBimodule)
    (hyz : ∀ v, ‖yz.iso.hom.toCLM v‖ = ‖v‖)
    (x_yz : Realisation S H.sector.toBimodule Q.sector.toBimodule R'.sector.toBimodule)
    (hx_yz : ∀ v, ‖x_yz.iso.hom.toCLM v‖ = ‖v‖),
    (comp xy hxy).hom ▷ two L ≫ (comp xy_z hxy_z).hom ≫
        three (Realisation.assoc xy xy_z yz x_yz).hom =
      (α_ (two H) (two K) (two L)).hom ≫ two H ◁ (comp yz hyz).hom ≫ (comp x_yz hx_yz).hom
  /-- The left unitor is the left unitor of Connes fusion. -/
  comp_left : ∀ {D E : Defect A B} {S : StandardForm (D.net.alg BiInterval.standard).alg}
    {V : DefectSector D D} (u : S.toBimodule ≅ V.sector.toBimodule)
    (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) {K L : DefectSector D E}
    (r : Realisation S V.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖),
    (λ_ (two K)).hom = (unit u hu).hom ▷ two K ≫ (comp r hr).hom ≫ three (r.leftUnit u).hom
  /-- The right unitor is the right unitor of Connes fusion. -/
  comp_right : ∀ {D E : Defect A B} {S : StandardForm (E.net.alg BiInterval.standard).alg}
    {V : DefectSector E E} (u : S.toBimodule ≅ V.sector.toBimodule)
    (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) {H L : DefectSector D E}
    (r : Realisation S H.sector.toBimodule V.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖),
    (ρ_ (two H)).hom = two H ◁ (unit u hu).hom ≫ (comp r hr).hom ≫ three (r.rightUnit u).hom

namespace SectorReading

variable {A B : FiniteNet} {W : Type u} [Bicategory.{w, v} W] (Φ : SectorReading A B W)

/-- **An adjunction of bimodules becomes an adjunction in the bicategory**, provided fusions and
standard bimodules are realised by separable sectors. -/
theorem nonempty_adjunction
    (hfuse : ∀ {D E F : Defect A B} (S : StandardForm (E.net.alg BiInterval.standard).alg)
      (H : DefectSector D E) (K : DefectSector E F), ∃ (L : DefectSector D F)
      (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule),
        ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖)
    (hunit : ∀ {D : Defect A B} (S : StandardForm (D.net.alg BiInterval.standard).alg),
      ∃ (V : DefectSector D D) (u : S.toBimodule ≅ V.sector.toBimodule),
        ∀ v, ‖u.hom.toCLM v‖ = ‖v‖)
    {D E : Defect A B} {H : DefectSector D E} {K : DefectSector E D}
    {S : StandardForm (D.net.alg BiInterval.standard).alg}
    {T : StandardForm (E.net.alg BiInterval.standard).alg}
    (a : Bimodule.Adjunction S T H.sector.toBimodule K.sector.toBimodule) :
    Nonempty (Bicategory.Adjunction (Φ.two K) (Φ.two H)) := by
  obtain ⟨VS, uS, huS⟩ := hunit S
  obtain ⟨VT, uT, huT⟩ := hunit T
  obtain ⟨L, xy, hxy⟩ := hfuse T H K
  obtain ⟨L', yx, hyx⟩ := hfuse S K H
  obtain ⟨_, xt, hxt⟩ := hfuse T H VT
  obtain ⟨_, x_yx, hx_yx⟩ := hfuse T H L'
  obtain ⟨_, xy_x, hxy_x⟩ := hfuse S L H
  obtain ⟨_, sx, hsx⟩ := hfuse S VS H
  obtain ⟨_, ty, hty⟩ := hfuse T VT K
  obtain ⟨_, yx_y, hyx_y⟩ := hfuse T L' K
  obtain ⟨_, y_xy, hy_xy⟩ := hfuse S K L
  obtain ⟨_, ys, hys⟩ := hfuse S K VS
  let η : 𝟙 (Φ.obj E) ⟶ Φ.two K ≫ Φ.two H :=
    (Φ.unit uT huT).hom ≫ Φ.three (Realisation.adjointUnit a uT yx) ≫ (Φ.comp yx hyx).inv
  let ε : Φ.two H ≫ Φ.two K ⟶ 𝟙 (Φ.obj D) :=
    (Φ.comp xy hxy).hom ≫ Φ.three (Realisation.adjointCounit a uS xy) ≫ (Φ.unit uS huS).inv
  refine ⟨⟨η, ε, ?_, ?_⟩⟩
  · have n₁ := Φ.comp_natural ty hty yx_y hyx_y (Realisation.adjointUnit a uT yx) (𝟙 _)
    rw [Φ.three_id, whiskerLeft_id, Category.comp_id] at n₁
    have n₂ := Φ.comp_natural y_xy hy_xy ys hys (𝟙 _) (Realisation.adjointCounit a uS xy)
    rw [Φ.three_id, id_whiskerRight, Category.id_comp] at n₂
    have hA := Φ.comp_assoc yx hyx yx_y hyx_y xy hxy y_xy hy_xy
    have hA' : (α_ (Φ.two K) (Φ.two H) (Φ.two K)).hom ≫ Φ.two K ◁ (Φ.comp xy hxy).hom =
        (Φ.comp yx hyx).hom ▷ Φ.two K ≫ (Φ.comp yx_y hyx_y).hom ≫
          Φ.three (Realisation.assoc yx yx_y xy y_xy).hom ≫ (Φ.comp y_xy hy_xy).inv := by
      rw [reassoc_of% hA, Iso.hom_inv_id, Category.comp_id]
    rw [← cancel_mono (ρ_ (Φ.two K)).hom]
    calc leftZigzag η ε ≫ (ρ_ (Φ.two K)).hom
        = (Φ.unit uT huT).hom ▷ Φ.two K ≫ Φ.three (Realisation.adjointUnit a uT yx) ▷ Φ.two K ≫
            (Φ.comp yx hyx).inv ▷ Φ.two K ≫
            ((α_ (Φ.two K) (Φ.two H) (Φ.two K)).hom ≫ Φ.two K ◁ (Φ.comp xy hxy).hom) ≫
              Φ.two K ◁ Φ.three (Realisation.adjointCounit a uS xy) ≫
                Φ.two K ◁ (Φ.unit uS huS).inv ≫ (ρ_ (Φ.two K)).hom := by
          simp [leftZigzag, η, ε, bicategoricalComp]
      _ = (Φ.unit uT huT).hom ▷ Φ.two K ≫ (Φ.comp ty hty).hom ≫
            Φ.three (ty.leftUnit uT).hom := by
          rw [hA', Φ.comp_right uS huS ys hys, whiskerLeft_inv_hom_assoc]
          simp only [Category.assoc, inv_hom_whiskerRight_assoc]
          rw [reassoc_of% n₁, reassoc_of% n₂, Iso.inv_hom_id_assoc, ← Φ.three_comp,
            ← Φ.three_comp, ← Φ.three_comp,
            Realisation.zigzag_second a uS uT xy yx ty yx_y y_xy ys]
      _ = _ := by
          rw [← Φ.comp_left uT huT ty hty, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · have n₁ := Φ.comp_natural xt hxt x_yx hx_yx (𝟙 _) (Realisation.adjointUnit a uT yx)
    rw [Φ.three_id, id_whiskerRight, Category.id_comp] at n₁
    have n₂ := Φ.comp_natural xy_x hxy_x sx hsx (Realisation.adjointCounit a uS xy) (𝟙 _)
    rw [Φ.three_id, whiskerLeft_id, Category.comp_id] at n₂
    have hA := Φ.comp_assoc xy hxy xy_x hxy_x yx hyx x_yx hx_yx
    have hA' : Φ.two H ◁ (Φ.comp yx hyx).inv ≫ (α_ (Φ.two H) (Φ.two K) (Φ.two H)).inv ≫
        (Φ.comp xy hxy).hom ▷ Φ.two H = (Φ.comp x_yx hx_yx).hom ≫
          Φ.three (Realisation.assoc xy xy_x yx x_yx).inv ≫ (Φ.comp xy_x hxy_x).inv := by
      have h₁ : Φ.three (Realisation.assoc xy xy_x yx x_yx).hom ≫
          Φ.three (Realisation.assoc xy xy_x yx x_yx).inv = 𝟙 _ := by
        rw [← Φ.three_comp, Iso.hom_inv_id, Φ.three_id]
      have h₂ : (Φ.comp xy hxy).hom ▷ Φ.two H = (α_ (Φ.two H) (Φ.two K) (Φ.two H)).hom ≫
          Φ.two H ◁ (Φ.comp yx hyx).hom ≫ (Φ.comp x_yx hx_yx).hom ≫
            Φ.three (Realisation.assoc xy xy_x yx x_yx).inv ≫ (Φ.comp xy_x hxy_x).inv := by
        rw [← reassoc_of% hA, reassoc_of% h₁, Iso.hom_inv_id, Category.comp_id]
      rw [h₂, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
    rw [← cancel_mono (λ_ (Φ.two H)).hom]
    calc rightZigzag η ε ≫ (λ_ (Φ.two H)).hom
        = Φ.two H ◁ (Φ.unit uT huT).hom ≫ Φ.two H ◁ Φ.three (Realisation.adjointUnit a uT yx) ≫
            (Φ.two H ◁ (Φ.comp yx hyx).inv ≫ (α_ (Φ.two H) (Φ.two K) (Φ.two H)).inv ≫
              (Φ.comp xy hxy).hom ▷ Φ.two H) ≫
              Φ.three (Realisation.adjointCounit a uS xy) ▷ Φ.two H ≫
                (Φ.unit uS huS).inv ▷ Φ.two H ≫ (λ_ (Φ.two H)).hom := by
          simp [rightZigzag, η, ε, bicategoricalComp]
      _ = Φ.two H ◁ (Φ.unit uT huT).hom ≫ (Φ.comp xt hxt).hom ≫
            Φ.three (xt.rightUnit uT).hom := by
          rw [hA', Φ.comp_left uS huS sx hsx, inv_hom_whiskerRight_assoc]
          simp only [Category.assoc]
          rw [reassoc_of% n₁, reassoc_of% n₂, Iso.inv_hom_id_assoc, ← Φ.three_comp,
            ← Φ.three_comp, ← Φ.three_comp,
            Realisation.zigzag_first a uS uT xy yx xt x_yx xy_x sx]
      _ = _ := by
          rw [← Φ.comp_right uT huT xt hxt, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SectorReading

end FieldTheoryResults.ConformalNets
