import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.Algebra.Homology.DerivedCategory.StabilisingTower
import Canon.Lemmas.Algebra.Homology.TruncationTower
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Comparison
import Canon.Lemmas.ClassicalLanglands.Fourier.ExtendAugmentation

/-!
# Sections of K-injective resolutions of quasi-coherent complexes

Sections over an affine open are exact on quasi-coherent modules. So they do not distinguish a
complex of quasi-coherent modules, bounded or not, from its K-injective resolution.

## Main results

* `AlgebraicGeometry.Scheme.Modules.quasiIso_openSections_map_resolution`
* `AlgebraicGeometry.Scheme.Modules.quasiIso_of_openSections`: a map of complexes of modules is a
  quasi-isomorphism if it is one on the sections over affine opens.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry ClassicalLanglands

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

instance (W : X.Opens) : PreservesLimitsOfShape (Discrete ℕ) (openSectionsFunctor W) :=
  have : PreservesLimitsOfSize.{0, 0} (openSectionsFunctor W) :=
    preservesLimitsOfSize_shrink.{0, u, 0, u} _
  inferInstance

/-- Modules without higher cohomology on an open form a class adapted to sections over it. -/
theorem isAcyclicClass_isAcyclicOn (W : X.Opens) :
    (openSectionsFunctor W).IsAcyclicClass (fun M : X.Modules ↦ M.IsAcyclicOn W) where
  of_isZero hM := isAcyclicOn_of_isZero hM W
  of_injective M _ := isAcyclicOn_of_injective M W
  of_iso e h := h.of_iso e
  biprod {M N} hM hN n α := by
    rw [← Abelian.Ext.comp_mk₀_id α, ← biprod.total, Abelian.Ext.mk₀_add, Abelian.Ext.comp_add,
      ← Abelian.Ext.mk₀_comp_mk₀, ← Abelian.Ext.mk₀_comp_mk₀,
      ← Abelian.Ext.comp_assoc_of_second_deg_zero, ← Abelian.Ext.comp_assoc_of_second_deg_zero,
      hM n (α.comp _ _), hN n (α.comp _ _), Abelian.Ext.zero_comp, Abelian.Ext.zero_comp, add_zero]
  epi_map hS h := (AddCommGrpCat.epi_iff_surjective _).2
    (app_surjective_of_openCohomology_eq_zero hS (h 0))
  of_shortExact hS h₁ h₂ := isAcyclicOn_of_shortExact hS h₁ h₂

/-- A map of complexes of modules is a quasi-isomorphism if it is one on the sections over affine
opens. -/
theorem quasiIso_of_openSections {K L : CochainComplex X.Modules ℤ} (φ : K ⟶ L)
    (h : ∀ W : X.Opens, IsAffineOpen W →
      QuasiIso (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)) :
    QuasiIso φ :=
  quasiIso_of_sectionsAt (R := X.ringCatSheaf) X.isBasis_affineOpens φ h

/-- The inclusion of complexes of quasi-coherent modules. -/
noncomputable abbrev qcComplexes (X : Scheme.{u}) :
    CochainComplex (qcProp X).FullSubcategory ℤ ⥤ CochainComplex X.Modules ℤ :=
  (qcProp X).ι.mapHomologicalComplex (ComplexShape.up ℤ)

/-- **Sections over an affine open do not distinguish a complex of quasi-coherent modules from its
K-injective resolution.** -/
theorem quasiIso_openSections_map_resolution
    {R : CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ} (η : 𝟭 _ ⟶ R)
    (hR : ∀ L, QuasiIso (η.app L) ∧ (R.obj L).IsKInjective)
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) {W : X.Opens} (hW : IsAffineOpen W) :
    QuasiIso (((openSectionsFunctor W).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (η.app ((qcComplexes X).obj K))) := by
  let Φ := qcComplexes X
  let a (l : ℕ) : ℤ := -(l : ℤ)
  have ha (l : ℕ) : a (l + 1) ≤ a l := by simp only [a]; omega
  have := (hR (Φ.obj K)).1
  have := (hR (Φ.obj K)).2
  have (l : ℕ) : (R.obj (Φ.obj (K.truncGE (a l)))).IsKInjective := (hR _).2
  refine CochainComplex.quasiIso_map_of_stabilising
    (π := fun l ↦ Φ.map (K.πTruncGE (a l))) (t := fun l ↦ Φ.map (K.truncGETransition (ha l)))
    (fun W : X.affineOpens ↦ openSectionsFunctor W.1) (fun φ hφ ↦ ?_) (fun l ↦ ?_) (fun m ↦ ?_)
    (η.app (Φ.obj K))
    (fun l ↦ R.map (Φ.map (K.πTruncGE (a l)))) (fun l ↦ η.app _)
    (fun l ↦ R.map (Φ.map (K.truncGETransition (ha l)))) (fun l ↦ ?_) (fun l ↦ ?_) (fun l ↦ ?_)
    (fun W l ↦ ?_) ⟨W, hW⟩
  · exact quasiIso_of_openSections φ fun W hW ↦ hφ ⟨W, hW⟩
  · exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map (K.πTruncGE_truncGETransition (ha l)))
  · refine ⟨(1 - m).toNat, fun l hl ↦ ?_⟩
    have := K.isIso_πTruncGE_f (a := m) (b := a l) (by simp only [a]; omega)
    exact inferInstanceAs (IsIso ((qcProp X).ι.map ((K.πTruncGE (a l)).f m)))
  · exact (η.naturality _).symm
  · exact η.naturality _
  · rw [← R.map_comp, ← Φ.map_comp, K.πTruncGE_truncGETransition]
  · have := (hR (Φ.obj (K.truncGE (a l)))).1
    have : ((𝟭 (CochainComplex X.Modules ℤ)).obj (Φ.obj (K.truncGE (a l)))).IsStrictlyGE (a l) :=
      inferInstanceAs ((Φ.obj (K.truncGE (a l))).IsStrictlyGE (a l))
    exact (isAcyclicClass_isAcyclicOn W.1).quasiIso_map_of_isKInjective (a l)
      (fun m ↦ isAcyclicOn_of_isAffineOpen (M := ((K.truncGE (a l)).X m).obj) W.2)
      (η.app (Φ.obj (K.truncGE (a l))))

end AlgebraicGeometry.Scheme.Modules
