/-
The values of all theories in the undercategory, moved along the paths of the lifts.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.FibreLoops
import Canon.FusionFieldTheory.Proofs.Powers.FamilyTheory
import Canon.FusionFieldTheory.Proofs.Powers.FibreFamilies

/-!
# Values of lifts along their paths

All theories of curves in the base have rows in the target at once, in a way which at one given
theory gives exactly its rows. All theories in the undercategory then have values in shifted cells
with first column at the unit and outer faces exactly the rows of their projections. Over the
lifts of the given theory these values move to values with outer faces exactly its rows along
the paths of the lifts themselves, so that no choice of a homotopy enters.

## Main results

* `FusionFieldTheory.CircleValue.exists_rowsTrack`: the rows of all theories in the base.
* `FusionFieldTheory.CircleValue.exists_universalLift`: the values of all theories.
* `FusionFieldTheory.CircleValue.exists_trackLift`: **the values of lifts along their paths.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord Canon.Bordism CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels decalage decalageProj proj rowCells
  constantColumns baseUnit joinIndex joinRestrict lifts)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The theories of curves in the undercategory. -/
abbrev underTheories : SSet.{0} :=
  coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))

/-- The theories of curves in the base. -/
abbrev baseTheories : SSet.{0} :=
  coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))

/-- The projection of theories. -/
abbrev projTheories : underTheories C ⟶ baseTheories C :=
  coherentNat.postcomp curves (Functor.uncurry.map (proj C))

/-- A map of parameters, on curves over the rectangles. -/
abbrev curvesMap {K L : SSet.{0}} (l : K ⟶ L) :
    joinCurves ⋙ tensorRight K ⟶ joinCurves ⋙ tensorRight L :=
  Functor.whiskerLeft joinCurves ((tensoringRight SSet.{0}).map l)

variable {C}

/-- All theories in the base, collapsed onto rows and restricted to the rectangles. -/
abbrev baseRead (e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj C)) ⟶ model C) :
    joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C :=
  Functor.whiskerLeft joinIndex (strictHom (familyTheory (F := curves) (𝟙 (baseTheories C))) ≫
    Canon.InjectiveReplacement.map (Functor.uncurry.map (Codiagonal.map (collapseCells C)))) ≫ e'

variable (hC : IsTarget C)
  (u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌)

include hC in
/-- **The rows of all theories in the base**, exactly those of `u` at the rows of `u`. -/
theorem exists_rowsTrack
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj C)) ⟶ model C}
    (he' : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
      Functor.whiskerLeft joinIndex (fromTotal C) ≫ joinRestrict C) :
    ∃ R : joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C,
      SSet.π₀.mk (Canon.mapSpace.ofHom R) = SSet.π₀.mk (Canon.mapSpace.ofHom (baseRead e')) ∧
        ∀ K : SSet.{0}, curvesMap (SSet.const ((coherentNat.postcomp curves (Functor.uncurry.map
            (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)) : K ⟶ baseTheories C) ≫ R =
          Canon.mapSpace.proj joinCurves K ≫ rowTrack (strictHom u) := by
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  have hT : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C))) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦
      Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hC.kan d)
  have := Canon.mapSpace.kanComplex (X := joinCurves) hM
  let w : baseTheories C _⦋0⦌ := (coherentNat.postcomp curves (Functor.uncurry.map
    (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)
  let ψ := Canon.mapSpace.homEquiv.symm (baseRead e')
  have hconst : ∀ (K : SSet.{0}) (t : joinCurves ⟶ model C),
      Canon.mapSpace.homEquiv (SSet.const (Canon.mapSpace.ofHom t) : K ⟶ _) =
        Canon.mapSpace.proj joinCurves K ≫ t := fun K t ↦ by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ ?_)
    rfl
  have hat : ψ.app (op ⦋0⦌) w = Canon.mapSpace.ofHom (Functor.whiskerLeft joinIndex
      (strictHom (rowsTheory u) ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map
        (baseUnit (rowCells C) ≫ Codiagonal.map (collapseCells C)))) ≫ e') := by
    refine (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_const _))
    refine Canon.mapSpace.homEquiv.injective (Eq.trans ?_ (hconst Δ[0] _).symm)
    rw [← SSet.const_comp w ψ, Canon.mapSpace.homEquiv_comp, Equiv.apply_symm_apply]
    have hw : Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map
        (SSet.const w : Δ[0] ⟶ baseTheories C)) ≫
          strictHom (familyTheory (F := curves) (𝟙 (baseTheories C))) =
        Canon.mapSpace.proj curves Δ[0] ≫ strictHom (rowsTheory u) ≫
          Canon.InjectiveReplacement.map (Functor.uncurry.map (baseUnit (rowCells C))) := by
      rw [← strictHom_familyTheory_comp, Category.comp_id, strictHom_familyTheory_const,
        ← strictHom_postcomp]
    change _ ≫ Functor.whiskerLeft joinIndex _ ≫ e' = _
    rw [Functor.map_comp, Canon.InjectiveReplacement.map_comp, Functor.whiskerLeft_comp,
      Category.assoc, Functor.whiskerLeft_comp, Functor.whiskerLeft_comp]
    refine NatTrans.ext (funext fun d ↦ ?_)
    have hd := congrArg (fun t : curves ⋙ tensorRight (Δ[0] : SSet.{0}) ⟶ _ ↦
      t.app (joinIndex.obj d)) hw
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc] at hd ⊢
    exact (reassoc_of% hd) _
  have hπ : SSet.π₀.mk (ψ.app (op ⦋0⦌) w) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (rowTrack (strictHom u))) := by
    rw [hat]
    refine (Canon.mapSpace.π₀_mk_ofHom_comp_right (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft joinIndex
      hT (π₀_mk_ofHom_strictHom_rowsTheory hC u)) e').trans ?_
    rw [Functor.whiskerLeft_comp, Category.assoc, he', ← Category.assoc,
      ← Functor.whiskerLeft_comp, rowValue_joinRestrict]
  obtain ⟨ψ', hψ, hψw⟩ := exists_isHomotopic_app_eq ψ w hπ
  refine ⟨Canon.mapSpace.homEquiv ψ', ?_, fun K ↦ ?_⟩
  · refine ((Canon.mapSpace.isHomotopic_iff_π₀_eq hM _ _).1 hψ).symm.trans ?_
    rw [Equiv.apply_symm_apply]
  · rw [← Canon.mapSpace.homEquiv_comp, SSet.const_comp]
    exact (congrArg (fun t ↦ Canon.mapSpace.homEquiv (SSet.const t : K ⟶ _)) hψw).trans
      (hconst K _)

include hC in
/-- **The values of all theories in the undercategory**, with outer faces exactly the rows of
their projections. -/
theorem exists_universalLift (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (he : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj C)) ⟶ model C}
    (he' : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
      Functor.whiskerLeft joinIndex (fromTotal C) ≫ joinRestrict C)
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C}
    (hg : g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hgt : SSet.π₀.mk (Canon.mapSpace.ofHom (g ≫ tailRestrict (model C))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (Codiagonal.modelMap (outerCells C))))
    {R : joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C}
    (hR : SSet.π₀.mk (Canon.mapSpace.ofHom R) = SSet.π₀.mk (Canon.mapSpace.ofHom (baseRead e'))) :
    ∃ (W : joinCurves ⋙ tensorRight (underTheories C) ⟶ onLevels shiftLevels ⋙ model C)
      (H : (joinCurves ⋙ tensorRight (underTheories C)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ model C),
      W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W ≫ tailRestrict (model C) = curvesMap (projTheories C) ≫ R ∧
        (∀ d, SSet.ι₀ ≫ H.app d = (Functor.whiskerLeft joinIndex
          (strictHom (familyTheory (F := curves) (𝟙 (underTheories C)))) ≫ e ≫ g).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
  let φ := strictHom (familyTheory (F := curves) (𝟙 (underTheories C)))
  have hW : (Functor.whiskerLeft joinIndex φ ≫ e ≫ g) ≫ headRestrict (model C) =
      pointFrom _ ≫ unitVertices C p := by
    rw [Category.assoc, Category.assoc, hg, ← Category.assoc e, ← Category.assoc,
      pointFrom_unique (Functor.whiskerLeft joinIndex φ ≫ e ≫ pointFrom _)]
  suffices ht : SSet.π₀.mk (Canon.mapSpace.ofHom
      ((Functor.whiskerLeft joinIndex φ ≫ e ≫ g) ≫ tailRestrict (model C))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (curvesMap (projTheories C) ≫ R)) by
    obtain ⟨W, H, h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_strictTail hC p _ hW (curvesMap (projTheories C) ≫ R) ht
    exact ⟨W, H, h₁, h₂, h₃, h₄, h₅⟩
  have hT : Canon.IsInjectivelyFibrant
      (Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C))) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦
      Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ hC.kan d)
  have hφ : SSet.π₀.mk (Canon.mapSpace.ofHom (φ ≫ Canon.InjectiveReplacement.map
        (Functor.uncurry.map (Codiagonal.map (outerCells C))))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (φ ≫ Canon.InjectiveReplacement.map
        (Functor.uncurry.map (proj C) ≫
          Functor.uncurry.map (Codiagonal.map (collapseCells C))))) := by
    have e₀ := congrFun (mapπ₀_postcomp_eq_of_pathGamma (C := C) (fun d ↦ hC.kan d) (decalagePath C)
      (curves ⋙ tensorRight (underTheories C)))
        (SSet.π₀.mk (familyTheory (F := curves) (𝟙 (underTheories C))))
    rw [decalagePath_ev.1, decalagePath_ev.2, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₀
    have k := congrArg (SSet.mapπ₀ (Bridge.coherentNatIso (curves ⋙ tensorRight (underTheories C))
      (Functor.uncurry.obj (Codiagonal.obj C))).hom) e₀
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← ofHom_strictHom, ← ofHom_strictHom, strictHom_postcomp,
      strictHom_postcomp] at k
    refine k.trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom
      (φ ≫ Canon.InjectiveReplacement.map t))) ?_)
    rw [← Functor.map_comp]
    rfl
  have hproj : φ ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map (proj C)) =
      Functor.whiskerLeft curves ((tensoringRight SSet.{0}).map (projTheories C)) ≫
        strictHom (familyTheory (F := curves) (𝟙 (baseTheories C))) := by
    rw [← strictHom_familyTheory_comp, ← strictHom_familyTheory_postcomp, Category.id_comp,
      Category.comp_id]
  rw [Category.assoc, Category.assoc]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left _
    (Canon.mapSpace.π₀_mk_ofHom_comp_left e hgt)).trans ?_
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_left _
    (π₀_mk_ofHom_map_extend hC (outerCells C) he he')).symm.trans ?_
  rw [← Category.assoc, ← Functor.whiskerLeft_comp]
  refine (Canon.mapSpace.π₀_mk_ofHom_comp_right
    (Canon.mapSpace.π₀_mk_ofHom_whiskerLeft joinIndex hT hφ) e').trans ?_
  refine Eq.trans ?_ (Canon.mapSpace.π₀_mk_ofHom_comp_left _ hR).symm
  rw [Canon.InjectiveReplacement.map_comp, ← Category.assoc φ, hproj, baseRead,
    Category.assoc, Functor.whiskerLeft_comp, Category.assoc]
  rfl

include hC in
/-- **The values of lifts along their paths.** The values of all theories, restricted to the lifts
of the rows of `u`, move keeping the first column to values with outer faces exactly the rows
of `u`, the outer faces following the paths of the lifts. -/
theorem exists_trackLift (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {R : joinCurves ⋙ tensorRight (baseTheories C) ⟶ model C}
    (hRw : ∀ K : SSet.{0}, curvesMap (SSet.const ((coherentNat.postcomp curves (Functor.uncurry.map
        (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)) : K ⟶ baseTheories C) ≫ R =
      Canon.mapSpace.proj joinCurves K ≫ rowTrack (strictHom u))
    (W₁ : joinCurves ⋙ tensorRight (underTheories C) ⟶ onLevels shiftLevels ⋙ model C)
    (hW₁ : W₁ ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (hW₁t : W₁ ≫ tailRestrict (model C) = curvesMap (projTheories C) ≫ R) :
    let z := (coherentNat.postcomp curves (Functor.uncurry.map
      (baseUnit (rowCells C)))).app (op ⦋0⦌) (rowsTheory u)
    ∃ (W : joinCurves ⋙ tensorRight (lifts (proj C) z) ⟶ onLevels shiftLevels ⋙ model C)
      (H : (joinCurves ⋙ tensorRight (lifts (proj C) z)) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
        onLevels shiftLevels ⋙ model C),
      W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves _ ≫ rowTrack (strictHom u) ∧
        (∀ d, SSet.ι₀ ≫ H.app d =
          (curvesMap (hoFiber.ι (projTheories C) z) ≫ W₁).app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        H ≫ tailRestrict (model C) = (Canon.mapSpace.assocEquiv joinCurves (model C)
          (lifts (proj C) z) Δ[1]).symm (curvesMap (fibreTrack (projTheories C) z) ≫ R) := by
  intro z
  let X := joinCurves ⋙ tensorRight (lifts (proj C) z)
  let K := (Canon.mapSpace.assocEquiv joinCurves (model C) (lifts (proj C) z) Δ[1]).symm
    (curvesMap (fibreTrack (projTheories C) z) ≫ R)
  have hend : ∀ (ι : lifts (proj C) z ⟶ lifts (proj C) z ⊗ (Δ[1] : SSet.{0})) (d : Index 2)
      (κ : (joinCurves.obj d ⊗ lifts (proj C) z) ⟶
        (joinCurves.obj d ⊗ lifts (proj C) z) ⊗ (Δ[1] : SSet.{0})),
      κ ≫ (α_ (joinCurves.obj d) (lifts (proj C) z) (Δ[1] : SSet.{0})).hom =
        joinCurves.obj d ◁ ι →
      κ ≫ K.app d = (curvesMap (ι ≫ fibreTrack (projTheories C) z) ≫ R).app d := fun ι d κ hκ ↦ by
    change κ ≫ _ ≫ _ ◁ _ ≫ R.app d = _ ◁ (ι ≫ _) ≫ R.app d
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hκ).trans ?_)
    rw [MonoidalCategory.whiskerLeft_comp_assoc]
  let i₀ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₀ }
  let i₁ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₁ }
  have : Mono i₀ :=
    have : ∀ d, Mono (i₀.app d) := fun d ↦
      have : IsSplitMono (i₀.app d) := ⟨⟨⟨fst _ _, SSet.ι₀_fst _⟩⟩⟩
      inferInstance
    NatTrans.mono_of_mono_app i₀
  let W₀ := curvesMap (hoFiber.ι (projTheories C) z) ≫ W₁
  have hW₀ : W₀ ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p := by
    rw [Category.assoc, hW₁, ← Category.assoc, pointFrom_unique (_ ≫ pointFrom _)]
  obtain ⟨H, hH₀, hHh, hHt⟩ := Codiagonal.exists_headed_tail_extension
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x) (unitVertices C p) i₀
    (fun _ ↦ (Canon.isWeakEquivalence_ι _).1) W₀
    (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hW₀) K (by
      refine Eq.trans ?_ (NatTrans.ext (funext fun d ↦ (hend SSet.ι₀ d SSet.ι₀
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by ext <;> simp))).symm))
      rw [ι₀_fibreTrack]
      change (_ ≫ W₁) ≫ tailRestrict (model C) = _
      rw [Category.assoc, hW₁t, ← Category.assoc, ← Functor.whiskerLeft_comp, ← Functor.map_comp])
  have hH : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p :=
    NatTrans.ext (funext hHh)
  refine ⟨i₁ ≫ H, H, ?_, ?_, fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hH₀, fun _ ↦ rfl, hH,
    hHt⟩
  · rw [Category.assoc, hH, ← Category.assoc, pointFrom_unique (i₁ ≫ pointFrom _)]
  · rw [Category.assoc]
    refine (congrArg (i₁ ≫ ·) hHt).trans ((NatTrans.ext (funext fun d ↦ hend SSet.ι₁ d SSet.ι₁
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by ext <;> simp)))).trans ?_)
    rw [ι₁_fibreTrack]
    exact hRw _

end FusionFieldTheory.CircleValue
