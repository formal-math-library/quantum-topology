import Canon.DerivedGeometry.DerivedQCohTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackReplacement
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Segal
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LocalizationInverse

/-!
# Complexes of quasi-coherent sheaves in the family of derived categories

On a quasi-compact separated scheme the Čech replacement by K-flat complexes extends the
localisation of K-flat complexes in a family of derived categories to a localisation of all
complexes of quasi-coherent sheaves, over the tuples of one complex.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.exists_isLocalization_quasicoherentComplexes`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.RelativeLocalization CobordismGeneral.Localisation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P}

/-- Naturally equivalent maps into a fibre are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_fibre_ι {D B C : SSet.{u + 1}} {r : D ⟶ B} [InnerFibration r]
    {b : B _⦋0⦌} {F G : C ⟶ (fibre r b : SSet.{u + 1})} (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver r (F ≫ (fibre r b).ι) (G ≫ (fibre r b).ι) := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  refine areNaturallyEquivalentOver_of_transformation (η ≫ (fibre r b).ι) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
  · simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]
  · obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hη k
    exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (fibre r b).ι)
      (((yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ η) (fibre r b).ι).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))))
      ⟨g.map _, l.map _, ⟨(σ.map (fibre r b).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩,
        ⟨(τ.map (fibre r b).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩

/-- **The K-flat replacement extends the localisation of K-flat complexes in a family to one of
all complexes of quasi-coherent sheaves.** -/
theorem IsDerivedQCohFamily.exists_isLocalization_quasicoherentComplexes
    {L : nerve (KFlatTuple P) ⟶ E} (h : IsDerivedQCohFamily P L q) (X : P.FullSubcategory)
    [X.obj.left.IsSeparated] [CompactSpace X.obj.left] :
    ∃ j : nerve (isQuasicoherentComplex X.obj.left).FullSubcategory ⟶
        (underlying (schemeFibreProj q X) : SSet.{u + 1}),
      InfinityCat.IsLocalization j
        {e | ((HomologicalComplex.quasiIso X.obj.left.Modules _).inverseImage
          (ObjectProperty.ι _)) (e : ComposableArrows _ 1).hom} ∧
      AreNaturallyEquivalentOver q
        (nerveMap (ObjectProperty.ιOfLE (isKFlatQuasicoherent_le X.obj.left)) ≫ j ≫
          (underlying (schemeFibreProj q X)).ι ≫ (schemeFibre q X).ι)
        (nerveMap (KFlatTuple.single X) ≫ L) := by
  have := h.quasicategory_derivedQCoh X
  have := h.isCoCartesianFibration.1
  let l := h.modelLocalization X
  have hl := h.modelLocalization_ι X
  have hloc := h.isLocalizationAt_modelLocalization X
  let Z := X.obj.left
  obtain ⟨n, V, hV₀, hcov₀⟩ := exists_finite_affine_cover Z
  let V' : ULift.{u} (Fin n) → Z.Opens := fun j ↦ V j.down
  have hcov : ⨆ j, V' j = ⊤ := top_le_iff.1 (hcov₀ ▸ iSup_le fun j ↦ le_iSup V' ⟨j⟩)
  have hV : ∀ j, IsAffineOpen (V' j) := fun j ↦ hV₀ j.down
  let s : (isKFlatQuasicoherent Z).FullSubcategory ⥤ (isQuasicoherentComplex Z).FullSubcategory :=
    ObjectProperty.ιOfLE (isKFlatQuasicoherent_le Z)
  let r : (isQuasicoherentComplex Z).FullSubcategory ⥤ (isKFlatQuasicoherent Z).FullSubcategory :=
    (isKFlatQuasicoherent Z).lift (cechResolution hV) (isKFlatQuasicoherent_cechResolution hV)
  let R' : (isQuasicoherentComplex Z).FullSubcategory ⥤
      (isQuasicoherentComplex Z).FullSubcategory :=
    (isQuasicoherentComplex Z).lift (cechSections hV) (hasQuasicoherentTerms_cechSections hV)
  let S' : (isKFlatQuasicoherent Z).FullSubcategory ⥤ (isKFlatQuasicoherent Z).FullSubcategory :=
    (isKFlatQuasicoherent Z).lift (s ⋙ cechSections hV)
      fun K ↦ isKFlatQuasicoherent_cechSections hV (s.obj K) K.property
  let T := (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)).inverseImage
    (isQuasicoherentComplex Z).ι
  let W := (HomologicalComplex.quasiIso Z.Modules (ComplexShape.up ℤ)).inverseImage
    (isKFlatQuasicoherent Z).ι
  let α : 𝟭 _ ⟶ R' :=
    { app := fun K ↦ ObjectProperty.homMk ((toCechSections hV).app K)
      naturality := fun K K' φ ↦ InducedCategory.hom_ext ((toCechSections hV).naturality φ) }
  let β : r ⋙ s ⟶ R' :=
    { app := fun K ↦ ObjectProperty.homMk ((resolutionToCechSections hV).app K)
      naturality := fun K K' φ ↦
        InducedCategory.hom_ext ((resolutionToCechSections hV).naturality φ) }
  let α' : 𝟭 _ ⟶ S' :=
    { app := fun K ↦ ObjectProperty.homMk ((toCechSections hV).app (s.obj K))
      naturality := fun K K' φ ↦
        InducedCategory.hom_ext ((toCechSections hV).naturality (s.map φ)) }
  let β' : s ⋙ r ⟶ S' :=
    { app := fun K ↦ ObjectProperty.homMk ((resolutionToCechSections hV).app (s.obj K))
      naturality := fun K K' φ ↦
        InducedCategory.hom_ext ((resolutionToCechSections hV).naturality (s.map φ)) }
  have hr : ∀ ⦃K K'⦄ (φ : K ⟶ K'), T φ → W (r.map φ) := fun K K' φ (_ : QuasiIso φ.hom) ↦ by
    change QuasiIso ((cechResolution hV).map φ)
    have := quasiIso_toCechSections hV hcov K
    have := quasiIso_toCechSections hV hcov K'
    have := quasiIso_resolutionToCechSections hV K
    have := quasiIso_resolutionToCechSections hV K'
    have : QuasiIso ((cechSections hV).map φ) := by
      rw [← quasiIso_iff_comp_left ((toCechSections hV).app K), ← (toCechSections hV).naturality φ]
      exact quasiIso_comp φ.hom _
    rw [← quasiIso_iff_comp_right _ ((resolutionToCechSections hV).app K'),
      (resolutionToCechSections hV).naturality φ]
    exact quasiIso_comp _ _
  have hA : NatEquiv (nerveMap (r ⋙ s) ≫ nerveMap r ≫ l) (nerveMap r ≫ l) :=
    natEquiv_trans
      (natEquiv_nerveMap_comp_of_app (loc := nerveMap r ≫ l) (T := T)
        (fun e he ↦ hloc.1 _ (hr _ he)) β fun K ↦ quasiIso_resolutionToCechSections hV K)
      (natEquiv_symm (natEquiv_nerveMap_comp_of_app (loc := nerveMap r ≫ l) (F := 𝟭 _) (T := T)
        (fun e he ↦ hloc.1 _ (hr _ he)) α fun K ↦ quasiIso_toCechSections hV hcov K))
  have hB : NatEquiv (nerveMap (s ⋙ r) ≫ l) l :=
    natEquiv_trans
      (natEquiv_nerveMap_comp_of_app hloc.1 β' fun K ↦
        quasiIso_resolutionToCechSections hV (s.obj K))
      (natEquiv_symm (natEquiv_nerveMap_comp_of_app (F := 𝟭 _) hloc.1 α' fun K ↦
        quasiIso_toCechSections hV hcov (s.obj K)))
  obtain ⟨D, i, hD, hi⟩ := InfinityCat.exists_isLocalizationAt (nerveEdges T)
  have hA' : NatEquiv (nerveMap (r ⋙ s) ≫ i) i :=
    natEquiv_trans
      (natEquiv_nerveMap_comp_of_app hi.1 β fun K ↦ quasiIso_resolutionToCechSections hV K)
      (natEquiv_symm (natEquiv_nerveMap_comp_of_app (F := 𝟭 _) hi.1 α fun K ↦
        quasiIso_toCechSections hV hcov K))
  obtain ⟨e, he, hie⟩ := exists_isEquivalence_of_inverse_functors hi hloc r s hr
    (fun _ _ _ h ↦ h) hA' hB
  obtain ⟨c, hc, hcι⟩ := exists_isIso_toPointsFibre q X 1
  have hj : IsLocalizationAt (nerveEdges T) (nerveMap r ≫ l) :=
    isLocalizationAt_of_natEquiv inferInstance ‹Quasicategory _›
      (isLocalizationAt_comp_of_isEquivalence hi he) hie
  have hjc := isLocalizationAt_comp_of_isEquivalence hj (isEquivalence_of_isIso c)
  have : Quasicategory (underlying (schemeFibreProj q X) : SSet.{u + 1}) :=
    quasicategory_of_iso (asIso c)
  refine ⟨(nerveMap r ≫ l) ≫ c, isLocalization_of_isLocalizationAt_mem hjc, ?_⟩
  rw [Category.assoc _ c, hcι, ← hl, ← Category.assoc]
  exact areNaturallyEquivalentOver_fibre_ι (areNaturallyEquivalent_of_natEquiv hB)

end AlgebraicGeometry.Scheme
