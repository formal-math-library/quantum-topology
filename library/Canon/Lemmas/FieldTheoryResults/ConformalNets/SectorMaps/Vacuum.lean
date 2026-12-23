/-
The vacuum sector as a functor.
-/
import Canon.FieldTheoryResults.ConformalNets.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.CanonicalUnitary
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves

/-!
# The vertical identity on morphisms

For chosen vacuum sectors an isomorphism of defects induces exactly one morphism of vacuum sectors,
by the canonical unitary of the standard forms. So the vertical identity is a functor from defects
to sectors, and the upper and lower defect of its values are the defect itself.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.vacuumFunctor`: the vertical identity as a functor.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_vacuumHom`: the morphism of an isomorphism.
* `FieldTheoryResults.ConformalNets.IsVacuumMap.unique`: it is unique.
* `FieldTheoryResults.ConformalNets.Operations.isVacuumMap_vacuumFunctor`: the functor takes these values.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

/-- The map of vacuum sectors of an isomorphism of algebras is unique. -/
theorem IsVacuumMap.unique {M M' : VonNeumannAlgCat.{0}} {X : Bimodule M.alg M.alg}
    {X' : Bimodule M'.alg M'.alg} {S : StandardForm M.alg} {S' : StandardForm M'.alg}
    {σ : NormalStarAlgHom M.alg M'.alg} {u : S.space ≃ₗᵢ[ℂ] X.space}
    {u' : S'.space ≃ₗᵢ[ℂ] X'.space} {T T' : X.space →L[ℂ] X'.space}
    (h : IsVacuumMap σ u u' T) (h' : IsVacuumMap σ u u' T') : T = T' := by
  obtain ⟨W, hW, hT⟩ := h.exists_isCanonicalUnitary
  obtain ⟨W', hW', hT'⟩ := h'.exists_isCanonicalUnitary
  obtain rfl := hW.unique h.bijective hW'
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := u.surjective v
  rw [hT, hT']

namespace Operations

variable (O : Operations)

/-- A map between the spaces of two vacuum sectors is the one of an isomorphism of the defects. -/
abbrev IsVacuumValue {X Y : DefectObj} (f : X ⟶ Y)
    (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space) : Prop :=
  IsVacuumMap (X := (O.vacuum X.defect).sector.toBimodule)
    (X' := (O.vacuum Y.defect).sector.toBimodule) (f.iso.hom BiInterval.standard)
    (O.vacuumIso X.defect) (O.vacuumIso Y.defect) T

variable {O} in
/-- A map that is the canonical unitary of the standard forms is a map of vacuum sectors. -/
theorem isVacuumValue {X Y : DefectObj} {f : X ⟶ Y}
    {W : (O.standard X.defect).space ≃ₗᵢ[ℂ] (O.standard Y.defect).space}
    {T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space}
    (hW : IsCanonicalUnitary (O.standard X.defect) (O.standard Y.defect)
      (f.iso.hom BiInterval.standard) W)
    (hT : ∀ v, T (O.vacuumIso X.defect v) = O.vacuumIso Y.defect (W v)) : O.IsVacuumValue f T :=
  ⟨f.iso.bijective _, O.isBimoduleUnitary_vacuumIso _, O.isBimoduleUnitary_vacuumIso _, W, hW, hT⟩

/-- The vacuum sector of a defect, an object of the category of sectors. -/
abbrev vacuumObj (X : DefectObj) : SectorObj :=
  ⟨X.src, X.tgt, X.defect, X.defect, O.vacuum X.defect⟩

/-- **An isomorphism of defects induces a morphism of vacuum sectors.** -/
theorem exists_vacuumHom {X Y : DefectObj} (f : X ⟶ Y) :
    ∃ k : O.vacuumObj X ⟶ O.vacuumObj Y,
      SectorObj.upperFunctor.map k = f ∧ SectorObj.lowerFunctor.map k = f ∧
        O.IsVacuumValue f (SectorHom.toCLM k) := by
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.standard X.defect) (O.standard Y.defect)
    (f.iso.hom BiInterval.standard) (f.iso.bijective BiInterval.standard)
  let u := O.vacuumIso X.defect
  let u' := O.vacuumIso Y.defect
  obtain ⟨hul, hur⟩ := O.isBimoduleUnitary_vacuumIso X.defect
  obtain ⟨hul', hur'⟩ := O.isBimoduleUnitary_vacuumIso Y.defect
  let T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space :=
    ((u.symm.trans W).trans u').toContinuousLinearEquiv.toContinuousLinearMap
  have hT : ∀ v, T (u v) = u' (W v) := fun v => congrArg (fun w => u' (W w)) (u.symm_apply_apply v)
  obtain ⟨k, hs, ht, hu, hl, hk⟩ := exists_sectorHom_of_bimodule (H := O.vacuumObj X)
    (K := O.vacuumObj Y) f.iso f.iso T
    (fun x => ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := u.surjective w
      show T ((O.vacuum X.defect).sector.toBimodule.left x (u v)) =
        (O.vacuum Y.defect).sector.toBimodule.left (f.iso.hom BiInterval.standard x) (T (u v))
      exact (congrArg T (hul x v).symm).trans <| (hT _).trans <| (congrArg u' (hW.1 x v)).trans <|
        (hul' _ _).trans (congrArg _ (hT v).symm))
    (fun y => ContinuousLinearMap.ext fun w => by
      obtain ⟨v, rfl⟩ := u.surjective w
      show T (((O.vacuum X.defect).sector.toBimodule.right y).unop (u v)) =
        ((O.vacuum Y.defect).sector.toBimodule.right (f.iso.hom BiInterval.standard y)).unop
          (T (u v))
      exact (congrArg T (hur y v).symm).trans <| (hT _).trans <|
        (congrArg u' (hW.right y v)).trans <|
        (hur' _ _).trans (congrArg _ (hT v).symm))
  exact ⟨k, DefectHom.ext hs ht hu, DefectHom.ext hs ht hl,
    isVacuumValue hW fun v => by rw [hk]; exact hT v⟩

/-- The morphism of vacuum sectors of an isomorphism of defects is the only one. -/
theorem vacuumHom_unique {X Y : DefectObj} {f : X ⟶ Y} {k k' : O.vacuumObj X ⟶ O.vacuumObj Y}
    (hu : SectorObj.upperFunctor.map k = f) (hl : SectorObj.lowerFunctor.map k = f)
    (hu' : SectorObj.upperFunctor.map k' = f) (hl' : SectorObj.lowerFunctor.map k' = f)
    (h : O.IsVacuumValue f (SectorHom.toCLM k))
    (h' : O.IsVacuumValue f (SectorHom.toCLM k')) : k = k' := by
  have hu'' := hu.trans hu'.symm
  have hl'' := hl.trans hl'.symm
  exact SectorHom.ext (congrArg DefectHom.src hu'' :) (congrArg DefectHom.tgt hu'' :)
    (fun I x => (congrArg (fun g : DefectHom X Y => g.iso.hom I x) hu'' :))
    (fun I x => (congrArg (fun g : DefectHom X Y => g.iso.hom I x) hl'' :))
    (h.unique h')

/-- The vertical identity as a functor. -/
def vacuumFunctor : DefectObj ⥤ SectorObj where
  obj := O.vacuumObj
  map f := (O.exists_vacuumHom f).choose
  map_id X := by
    obtain ⟨hu, hl, h⟩ := (O.exists_vacuumHom (𝟙 X)).choose_spec
    exact O.vacuumHom_unique (k' := 𝟙 (O.vacuumObj X)) hu hl rfl rfl h
      (isVacuumValue (isCanonicalUnitary_id _) fun _ => rfl)
  map_comp {X Y Z} f g := by
    obtain ⟨hu, hl, h⟩ := (O.exists_vacuumHom (f ≫ g)).choose_spec
    obtain ⟨hu₁, hl₁, -, -, -, W₁, hW₁, h₁⟩ := (O.exists_vacuumHom f).choose_spec
    obtain ⟨hu₂, hl₂, -, -, -, W₂, hW₂, h₂⟩ := (O.exists_vacuumHom g).choose_spec
    refine O.vacuumHom_unique hu hl ?_ ?_ h (isVacuumValue (hW₁.trans hW₂) fun v =>
      (congrArg (fun w => SectorHom.toCLM (O.exists_vacuumHom g).choose w) (h₁ v)).trans (h₂ _))
    · exact (SectorObj.upperFunctor.map_comp _ _).trans (congr_arg₂ (fun a b => a ≫ b) hu₁ hu₂)
    · exact (SectorObj.lowerFunctor.map_comp _ _).trans (congr_arg₂ (fun a b => a ≫ b) hl₁ hl₂)

/-- The values of the functor are the maps of vacuum sectors. -/
theorem isVacuumMap_vacuumFunctor {X Y : DefectObj} (f : X ⟶ Y) :
    O.IsVacuumValue f (SectorHom.toCLM (O.vacuumFunctor.map f)) :=
  (O.exists_vacuumHom f).choose_spec.2.2

/-- The upper defect of a vertical identity is the defect. -/
theorem vacuumFunctor_upper : O.vacuumFunctor ⋙ SectorObj.upperFunctor = 𝟭 DefectObj :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    exact (O.exists_vacuumHom f).choose_spec.1.trans
      ((Category.id_comp f).symm.trans (congrArg (fun k => 𝟙 X ≫ k) (Category.comp_id f).symm))

/-- The lower defect of a vertical identity is the defect. -/
theorem vacuumFunctor_lower : O.vacuumFunctor ⋙ SectorObj.lowerFunctor = 𝟭 DefectObj :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => by
    exact (O.exists_vacuumHom f).choose_spec.2.1.trans
      ((Category.id_comp f).symm.trans (congrArg (fun k => 𝟙 X ≫ k) (Category.comp_id f).symm))

end Operations

end FieldTheoryResults.ConformalNets

end
