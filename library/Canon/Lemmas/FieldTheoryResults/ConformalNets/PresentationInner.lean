/-
The inner reading of a presentation of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusedOperator
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.FieldTheoryResults.ConformalNets.ReadingSector
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.FieldTheoryResults.ConformalNets.Presentation

/-!
# Sectors read in a presentation

In a presentation of the 3-category of conformal nets the sectors between two nets and their
intertwiners are read in the homotopy 2-category of the hom space: an isometrically realised
fusion is a presented vertical fusion and a map of bimodules is an intertwiner.

## Main definitions

* `FieldTheoryResults.ConformalNets.CNPresentation.sectorReading`: the reading.

## Main results

* `FieldTheoryResults.ConformalNets.CNPresentation.sectorReading_obj`,
  `FieldTheoryResults.ConformalNets.CNPresentation.sectorReading_two`: its values are the labels.
-/

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace
open ConformalNet VonNeumannAlgebra TensorCat CobordismLurie

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

/-- Intertwiners of sectors are equal when their maps are. -/
theorem sectorHom_ext {A B : Net} {D E : BicolouredNet A B} {H K : Sector D E}
    {f g : Sector.Hom H K} (h : f.toCLM = g.toCLM) : f = g := by
  obtain ⟨T, _, _, _, _⟩ := f
  obtain ⟨T', _, _, _, _⟩ := g
  cases h
  rfl

section Translations

variable {X Y : FiniteNet} {D E F : Defect X Y}

/-- The intertwiner of a map of bimodules. -/
def homOfMap {H K : DefectSector D E} (f : H.sector.toBimodule ⟶ K.sector.toBimodule) :
    Sector.Hom H.sector K.sector :=
  (Sector.exists_hom X.isConformal Y.isConformal D.isDefect E.isDefect f).choose

/-- The map of that intertwiner. -/
theorem homOfMap_toCLM {H K : DefectSector D E} (f : H.sector.toBimodule ⟶ K.sector.toBimodule) :
    (homOfMap f).toCLM = f.toCLM :=
  (Sector.exists_hom X.isConformal Y.isConformal D.isDefect E.isDefect f).choose_spec

/-- An isometrically realised fusion as a presented vertical fusion. -/
def fusionOfRealisation {S : StandardForm (E.net.alg standard).alg} {H : DefectSector D E}
    {K : DefectSector E F} {L : DefectSector D F}
    (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖) : VerticalFusion S H.sector K.sector L.sector where
  product := r.product
  iso := (exists_unitary_of_iso r.iso hr).choose
  isBimoduleUnitary := by
    obtain hU := (exists_unitary_of_iso r.iso hr).choose_spec
    refine ⟨fun x ξ => ?_, fun y ξ => ?_⟩
    · rw [hU, hU]
      exact DFunLike.congr_fun (r.iso.hom.comp_left x) ξ
    · rw [hU, hU]
      exact DFunLike.congr_fun (r.iso.hom.comp_right y) ξ

/-- Its identification is that of the realisation. -/
theorem fusionOfRealisation_iso {S : StandardForm (E.net.alg standard).alg} {H : DefectSector D E}
    {K : DefectSector E F} {L : DefectSector D F}
    (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖) (v : r.product.toBimodule.space) :
    (fusionOfRealisation r hr).iso v = r.iso.hom.toCLM v :=
  (exists_unitary_of_iso r.iso hr).choose_spec v

/-- The unitary of an isometric identification with a standard bimodule. -/
def unitaryOfUnit {S : StandardForm (D.net.alg standard).alg} {V : DefectSector D D}
    (u : S.toBimodule ≅ V.sector.toBimodule) (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) :
    S.space ≃ₗᵢ[ℂ] V.sector.space :=
  (exists_unitary_of_iso u hu).choose

/-- Its values. -/
theorem unitaryOfUnit_apply {S : StandardForm (D.net.alg standard).alg} {V : DefectSector D D}
    (u : S.toBimodule ≅ V.sector.toBimodule) (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) (v : S.space) :
    unitaryOfUnit u hu v = u.hom.toCLM v :=
  (exists_unitary_of_iso u hu).choose_spec v

/-- It is a unitary of bimodules. -/
theorem isBimoduleUnitary_unitaryOfUnit {S : StandardForm (D.net.alg standard).alg}
    {V : DefectSector D D} (u : S.toBimodule ≅ V.sector.toBimodule)
    (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) :
    IsBimoduleUnitary S.toBimodule V.sector.toBimodule (unitaryOfUnit u hu) := by
  refine ⟨fun x ξ => ?_, fun y ξ => ?_⟩
  · exact (unitaryOfUnit_apply u hu _).trans ((DFunLike.congr_fun (u.hom.comp_left x) ξ).trans
      (congrArg _ (unitaryOfUnit_apply u hu ξ).symm))
  · exact (unitaryOfUnit_apply u hu _).trans ((DFunLike.congr_fun (u.hom.comp_right y) ξ).trans
      (congrArg _ (unitaryOfUnit_apply u hu ξ).symm))

/-- The composite of two maps of bimodules is their fused intertwiner. -/
theorem isFused_map {S : StandardForm (E.net.alg standard).alg} {H H' : DefectSector D E}
    {K K' : DefectSector E F} {L L' : DefectSector D F}
    (r : Realisation S H.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖)
    (r' : Realisation S H'.sector.toBimodule K'.sector.toBimodule L'.sector.toBimodule)
    (hr' : ∀ v, ‖r'.iso.hom.toCLM v‖ = ‖v‖) (f : H.sector.toBimodule ⟶ H'.sector.toBimodule)
    (g : K.sector.toBimodule ⟶ K'.sector.toBimodule) :
    (fusionOfRealisation r hr).IsFused (fusionOfRealisation r' hr') (homOfMap f) (homOfMap g)
      (homOfMap (r.map r' f g)) := by
  refine isFusedOperator_of_linear (fun n => by rw [homOfMap_toCLM]; exact f.comp_right n)
    (fun n => by rw [homOfMap_toCLM]; exact g.comp_left n) fun ξ ξ' η h => ?_
  show (fusionOfRealisation r' hr').iso.symm
    ((homOfMap (r.map r' f g)).toCLM ((fusionOfRealisation r hr).iso (r.product.tmul ξ η))) = _
  rw [fusionOfRealisation_iso, homOfMap_toCLM, homOfMap_toCLM]
  have h₁ := DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM (Realisation.iso_hom_map r r' f g))
    (r.product.tmul ξ η)
  have h₂ : pushVec S f ξ = ξ' := Subtype.ext (ContinuousLinearMap.ext fun v =>
    ((h v).trans (DFunLike.congr_fun (homOfMap_toCLM f) _)).symm)
  refine (fusionOfRealisation r' hr').iso.injective ?_
  refine ((fusionOfRealisation r' hr').iso.apply_symm_apply _).trans ?_
  refine h₁.trans ?_
  refine Eq.trans ?_ (fusionOfRealisation_iso r' hr' _).symm
  refine (congrArg r'.iso.hom.toCLM (fuseHom_tmul r.product r'.product f g ξ η)).trans ?_
  rw [h₂]
  rfl

/-- The associator of realisations is the vertical associator. -/
theorem isVerticalAssociator_assoc {G : Defect X Y} {S : StandardForm (E.net.alg standard).alg}
    {T : StandardForm (F.net.alg standard).alg} {H : DefectSector D E} {K : DefectSector E F}
    {L : DefectSector F G} {P : DefectSector D F} {Q : DefectSector E G} {R R' : DefectSector D G}
    (xy : Realisation S H.sector.toBimodule K.sector.toBimodule P.sector.toBimodule)
    (hxy : ∀ v, ‖xy.iso.hom.toCLM v‖ = ‖v‖)
    (xy_z : Realisation T P.sector.toBimodule L.sector.toBimodule R.sector.toBimodule)
    (hxy_z : ∀ v, ‖xy_z.iso.hom.toCLM v‖ = ‖v‖)
    (yz : Realisation T K.sector.toBimodule L.sector.toBimodule Q.sector.toBimodule)
    (hyz : ∀ v, ‖yz.iso.hom.toCLM v‖ = ‖v‖)
    (x_yz : Realisation S H.sector.toBimodule Q.sector.toBimodule R'.sector.toBimodule)
    (hx_yz : ∀ v, ‖x_yz.iso.hom.toCLM v‖ = ‖v‖) :
    IsVerticalAssociator (fusionOfRealisation xy hxy).product (fusionOfRealisation xy hxy).iso
      (fusionOfRealisation yz hyz).product (fusionOfRealisation yz hyz).iso
      (fusionOfRealisation xy_z hxy_z).product (fusionOfRealisation x_yz hx_yz).product
      (((fusionOfRealisation x_yz hx_yz).iso.symm.toContinuousLinearEquiv :
          R'.sector.space →L[ℂ] (fusionOfRealisation x_yz hx_yz).product.toBimodule.space) ∘L
        (homOfMap (Realisation.assoc xy xy_z yz x_yz).hom).toCLM ∘L
          ((fusionOfRealisation xy_z hxy_z).iso.toContinuousLinearEquiv :
            (fusionOfRealisation xy_z hxy_z).product.toBimodule.space →L[ℂ] R.sector.space)) := by
  refine ⟨(fusionOfRealisation xy hxy).isBimoduleUnitary,
    (fusionOfRealisation yz hyz).isBimoduleUnitary, fun ξ η θ ζ hθ => ?_⟩
  show (fusionOfRealisation x_yz hx_yz).iso.symm
    ((homOfMap (Realisation.assoc xy xy_z yz x_yz).hom).toCLM
      ((fusionOfRealisation xy_z hxy_z).iso (xy_z.product.tmul θ ζ))) =
    x_yz.product.tmul ξ ((fusionOfRealisation yz hyz).iso (yz.product.tmul η ζ))
  rw [fusionOfRealisation_iso, fusionOfRealisation_iso, homOfMap_toCLM]
  let Φ := VonNeumannAlgebra.ConnesFusion.fusion T xy.product.toBimodule L.sector.toBimodule
  let Φ' := VonNeumannAlgebra.ConnesFusion.fusion S H.sector.toBimodule yz.product.toBimodule
  have h₁ := DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM
    (Realisation.fuse_comp_assoc xy xy_z yz x_yz Φ Φ'))
      (Φ.tmul (ConnesFusion.pairVector xy.product ξ η) ζ)
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply] at h₁
  rw [fuseHom_tmul, fuseAssoc_tmul, fuseHom_tmul] at h₁
  have hθ' : pushVec T xy.iso.hom (ConnesFusion.pairVector xy.product ξ η) = θ :=
    Subtype.ext (ContinuousLinearMap.ext fun v =>
      ((hθ v).trans (fusionOfRealisation_iso xy hxy _)).symm)
  rw [hθ'] at h₁
  refine (fusionOfRealisation x_yz hx_yz).iso.injective ?_
  refine ((fusionOfRealisation x_yz hx_yz).iso.apply_symm_apply _).trans (h₁.trans ?_)
  refine Eq.trans ?_ (fusionOfRealisation_iso x_yz hx_yz _).symm
  exact congrArg (fun t => x_yz.iso.hom.toCLM (x_yz.product.tmul t _))
    (Subtype.ext (ContinuousLinearMap.id_comp ξ.1))

/-- The left unitor of realisations is the top identity. -/
theorem isTopIdentity_leftUnit {S : StandardForm (D.net.alg standard).alg} {V : DefectSector D D}
    (u : S.toBimodule ≅ V.sector.toBimodule) (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖)
    {K L : DefectSector D E}
    (r : Realisation S V.sector.toBimodule K.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖) :
    IsTopIdentity (unitaryOfUnit u hu) (fusionOfRealisation r hr).product
      ((homOfMap (r.leftUnit u).hom).toCLM ∘L
        ((fusionOfRealisation r hr).iso.toContinuousLinearEquiv :
          (fusionOfRealisation r hr).product.toBimodule.space →L[ℂ] L.sector.space)) := by
  refine ⟨isBimoduleUnitary_unitaryOfUnit u hu, fun ξ n η hξ => ?_⟩
  show (homOfMap (r.leftUnit u).hom).toCLM
    ((fusionOfRealisation r hr).iso (r.product.tmul ξ η)) = _
  rw [fusionOfRealisation_iso, homOfMap_toCLM]
  let Φ := VonNeumannAlgebra.ConnesFusion.fusion S S.toBimodule K.sector.toBimodule
  let ξ₀ : S.boundedVectors S.toBimodule :=
    ⟨S.rep n, StandardForm.mem_boundedVectors.2 (S.toBimodule.left_right_comm n)⟩
  have hξ₀ : pushVec S u.hom ξ₀ = ξ := Subtype.ext (ContinuousLinearMap.ext fun v =>
    ((hξ v).trans (unitaryOfUnit_apply u hu _)).symm)
  have h₁ := DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM
    (Realisation.leftUnit_hom r u Φ)) (Φ.tmul ξ₀ η)
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply] at h₁
  rw [fuseHom_tmul, hξ₀, fuseLeftUnit_tmul Φ ξ₀ n η rfl] at h₁
  exact h₁

/-- The right unitor of realisations is the bottom identity. -/
theorem isBottomIdentity_rightUnit {S : StandardForm (E.net.alg standard).alg}
    {V : DefectSector E E} (u : S.toBimodule ≅ V.sector.toBimodule)
    (hu : ∀ v, ‖u.hom.toCLM v‖ = ‖v‖) {H L : DefectSector D E}
    (r : Realisation S H.sector.toBimodule V.sector.toBimodule L.sector.toBimodule)
    (hr : ∀ v, ‖r.iso.hom.toCLM v‖ = ‖v‖) :
    IsBottomIdentity (unitaryOfUnit u hu) (fusionOfRealisation r hr).product
      ((homOfMap (r.rightUnit u).hom).toCLM ∘L
        ((fusionOfRealisation r hr).iso.toContinuousLinearEquiv :
          (fusionOfRealisation r hr).product.toBimodule.space →L[ℂ] L.sector.space)) := by
  refine ⟨isBimoduleUnitary_unitaryOfUnit u hu, fun ξ v => ?_⟩
  show (homOfMap (r.rightUnit u).hom).toCLM
    ((fusionOfRealisation r hr).iso (r.product.tmul ξ (unitaryOfUnit u hu v))) = _
  rw [fusionOfRealisation_iso, homOfMap_toCLM, unitaryOfUnit_apply]
  let Φ := VonNeumannAlgebra.ConnesFusion.fusion S H.sector.toBimodule S.toBimodule
  have h₁ := DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM
    (Realisation.rightUnit_hom r u Φ)) (Φ.tmul ξ v)
  simp only [comp_toCLM, ContinuousLinearMap.comp_apply] at h₁
  refine Eq.trans ?_ (h₁.trans (fuseRightUnit_tmul Φ ξ v))
  refine congrArg (r.rightUnit u).hom.toCLM (congrArg r.iso.hom.toCLM ?_)
  refine Eq.trans ?_ (fuseHom_tmul Φ r.product (𝟙 H.sector.toBimodule) u.hom ξ v).symm
  exact congrArg (fun t => r.product.tmul t _)
    (Subtype.ext (ContinuousLinearMap.id_comp ξ.1).symm)

end Translations

section Models

variable {X Y : FiniteNet} {W : NUpleSimplicialSpace.{0} 2} {hW : IsNFoldSegal W}
  {one : Defect X Y → W.Obj}
  {two : ∀ {D E : Defect X Y}, DefectSector D E → (W.homSpace (one D) (one E)).Obj}
  {three : ∀ {D E : Defect X Y} {H K : DefectSector D E}, Sector.Hom H.sector K.sector →
    ((W.homSpace (one D) (one E)).homSpace (two H) (two K)).Obj}

/-- Labels that turn compositions into vertical fusion and respect identities and composites of
intertwiners read sectors in the homotopy 2-category. -/
def readingOfModel (h : IsVerticalModel hW one two three)
    (hid : ∀ {D E : Defect X Y} (H : DefectSector D E),
      twoFoldFace hW (three (idHom H.sector)) = 𝟙 _)
    (hcomp : ∀ {D E : Defect X Y} {H K L : DefectSector D E} (f : Sector.Hom H.sector K.sector)
      (g : Sector.Hom K.sector L.sector),
      twoFoldFace hW (three (compHom f g)) = twoFoldFace hW (three f) ≫ twoFoldFace hW (three g)) :
    SectorReading X Y (HomotopyBicategory (n := 0) W hW) where
  obj D := twoFoldPt hW (one D)
  two H := twoFoldEdge hW (two H)
  three f := twoFoldFace hW (three (homOfMap f))
  three_id H := by
    rw [show homOfMap (𝟙 H.sector.toBimodule) = idHom H.sector from
      sectorHom_ext ((homOfMap_toCLM _).trans rfl)]
    exact hid H
  three_comp f g := by
    rw [show homOfMap (f ≫ g) = compHom (homOfMap f) (homOfMap g) from
      sectorHom_ext ((homOfMap_toCLM _).trans
        (congrArg₂ (fun a b => a.comp b) (homOfMap_toCLM g).symm (homOfMap_toCLM f).symm))]
    exact hcomp _ _
  comp r hr := h.choose (fusionOfRealisation r hr)
  comp_natural r hr r' hr' f g :=
    h.choose_spec.choose_spec.1 (fusionOfRealisation r hr)
      (fusionOfRealisation r' hr') _ _ _ (isFused_map r hr r' hr' f g)
  unit u hu := h.choose_spec.choose (unitaryOfUnit u hu) (isBimoduleUnitary_unitaryOfUnit u hu)
  comp_assoc xy hxy xy_z hxy_z yz hyz x_yz hx_yz :=
    (h.choose_spec.choose_spec.2.2.2 (fusionOfRealisation xy hxy)
      (fusionOfRealisation xy_z hxy_z) (fusionOfRealisation yz hyz)
      (fusionOfRealisation x_yz hx_yz) (homOfMap (Realisation.assoc xy xy_z yz x_yz).hom)
      (isVerticalAssociator_assoc xy hxy xy_z hxy_z yz hyz x_yz hx_yz)).symm
  comp_left u hu _ _ r hr :=
    (h.choose_spec.choose_spec.2.1 (unitaryOfUnit u hu) (isBimoduleUnitary_unitaryOfUnit u hu)
      (fusionOfRealisation r hr) (homOfMap (r.leftUnit u).hom)
      (isTopIdentity_leftUnit u hu r hr)).symm
  comp_right u hu _ _ r hr :=
    (h.choose_spec.choose_spec.2.2.1 (unitaryOfUnit u hu) (isBimoduleUnitary_unitaryOfUnit u hu)
      (fusionOfRealisation r hr) (homOfMap (r.rightUnit u).hom)
      (isBottomIdentity_rightUnit u hu r hr)).symm

end Models

namespace CNPresentation

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : CNPresentation A)

/-- The hom space between two labelled objects is a 2-fold Segal space. -/
theorem isNFoldSegal_oneHom (X Y : FiniteNet) :
    IsNFoldSegal (oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y)) :=
  (P.monoidal.2 _).1.homSpace _ _

/-- **The sectors between two nets, read in a presentation.** -/
def sectorReading (X Y : FiniteNet) : SectorReading X Y
    (HomotopyBicategory (n := 0) (oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
      (P.isNFoldSegal_oneHom X Y)) :=
  readingOfModel (W := oneHom (A.obj (1 : ℕ)) (P.obj X) (P.obj Y))
    (one := fun D => P.one D) (two := fun H => P.two H) (three := fun f => P.three f)
    (P.vertical X Y) (fun H => P.three_id H) (fun f g => P.three_comp f g)

/-- Defects are read as their labels. -/
theorem sectorReading_obj (X Y : FiniteNet) (D : Defect X Y) :
    (P.sectorReading X Y).obj D = twoFoldPt (P.isNFoldSegal_oneHom X Y) (P.one D) :=
  rfl

/-- Sectors are read as their labels. -/
theorem sectorReading_two {X Y : FiniteNet} {D E : Defect X Y} (H : DefectSector D E) :
    (P.sectorReading X Y).two H = twoFoldEdge (P.isNFoldSegal_oneHom X Y) (P.two H) :=
  rfl

end CNPresentation

end FieldTheoryResults.ConformalNets
