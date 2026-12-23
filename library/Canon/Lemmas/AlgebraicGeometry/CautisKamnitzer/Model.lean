/-
The scheme of chains as a closed subscheme of projective space.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Plucker
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

/-!
# The scheme of chains

The intersection of the ideal sheaves of all charts cuts out a closed subscheme of projective
space in which every chart is open.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization Scheme

attribute [local instance] MvPolynomial.gradedAlgebra

namespace CautisKamnitzer

variable {N n m : ℕ} (fr : Fin (m + 1) → Chain.Frame N n)


theorem isSeparated_complexProjectiveSpace (m : ℕ) :
    IsSeparated (complexProjectiveSpace m).hom :=
  inferInstanceAs (IsSeparated (Proj.toSpecZero (homogeneousSubmodule (Fin (m + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (homogeneousSubmodule (Fin (m + 1)) ℂ 0)))))

theorem chartPlucker_quasiCompact (a : Fin (m + 1)) : QuasiCompact (chartPlucker fr a) := by
  have : IsSeparated (complexProjectiveSpace m).hom := isSeparated_complexProjectiveSpace m
  have : QuasiSeparated (complexProjectiveSpace m).hom := inferInstance
  have : QuasiCompact (chartPlucker fr a ≫ (complexProjectiveSpace m).hom) := by
    rw [chartPlucker_over]
    infer_instance
  exact @QuasiCompact.of_comp _ _ _ (chartPlucker fr a) (complexProjectiveSpace m).hom ‹_› ‹_›

/-- The ideal sheaf of the scheme of chains. -/
def chainIdeal : (Proj (projGrading m)).IdealSheafData :=
  ⨅ a, (chartPlucker fr a).ker

/-- The scheme of chains. -/
def chainScheme : Scheme.{0} := (chainIdeal fr).subscheme

/-- The inclusion of the scheme of chains in projective space. -/
def chainSchemeι : chainScheme fr ⟶ Proj (projGrading m) := (chainIdeal fr).subschemeι

instance : IsClosedImmersion (chainSchemeι fr) :=
  inferInstanceAs (IsClosedImmersion (chainIdeal fr).subschemeι)

/-- The structure morphism of the scheme of chains. -/
def chainSchemeStr : chainScheme fr ⟶ Spec (.of ℂ) :=
  chainSchemeι fr ≫ (complexProjectiveSpace m).hom

theorem isProjectiveOverComplex_chainScheme : IsProjectiveOverComplex (chainSchemeStr fr) :=
  ⟨m, chainSchemeι fr, (inferInstance : IsClosedImmersion (chainSchemeι fr)), rfl⟩

/-- The chart of `fr a` in the scheme of chains. -/
def chartMap (a : Fin (m + 1)) : Spec (.of (ChartRing (fr a))) ⟶ chainScheme fr :=
  IsClosedImmersion.lift (chainSchemeι fr) (chartPlucker fr a)
    (le_of_eq_of_le (IdealSheafData.ker_subschemeι _)
      (iInf_le (fun b => (chartPlucker fr b).ker) a))

theorem chartMap_ι (a : Fin (m + 1)) : chartMap fr a ≫ chainSchemeι fr = chartPlucker fr a :=
  IsClosedImmersion.lift_fac _ _ _

theorem chartMap_over (a : Fin (m + 1)) : chartMap fr a ≫ chainSchemeStr fr =
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (ChartRing (fr a)))) := by
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (fun f => f ≫ (complexProjectiveSpace m).hom) (chartMap_ι fr a)).trans
    (chartPlucker_over fr a)

variable {fr}

/-- Restricted to `D₊(X b)`, the ideal of the chart of `fr a` contains that of `fr b`. -/
theorem ker_chartHom_le_comap (a b : Fin (m + 1)) :
    (Spec.map (CommRingCat.ofHom (chartHom fr b))).ker ≤
      (chartPlucker fr a).ker.comap
        (Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos) := by
  let C := Localization.Away (chartCoords fr a b)
  let loc : ChartRing (fr a) →ₐ[ℂ] C := IsScalarTower.toAlgHom ℂ (ChartRing (fr a)) C
  have hu : IsUnit (loc (chartCoords fr a b)) :=
    IsLocalization.Away.algebraMap_isUnit (chartCoords fr a b)
  have hunit (i : Fin (n + 1)) :
      IsUnit (((chartMatrix (fr a) i).map loc.toRingHom).submatrix (fr b i) id).det := by
    have h2 : IsUnit ((loc.toRingHom ∘ minorCoords fr (chartMatrix (fr a))) b) := hu
    rw [map_minorCoords] at h2
    exact IsUnit.prod_iff.1 h2 i (Finset.mem_univ i)
  obtain ⟨ψ, hψ⟩ := exists_map_universalChain_eq (s := fr b)
    (L := (universalChain (fr a)).map loc.toRingHom)
    fun i => ((isFrameMatrix_map_universalChain loc i).isFramed_iff).2 (hunit i)
  let g := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (chartHom fr b))
  let iU := Spec.map (CommRingCat.ofHom (algebraMap (ChartRing (fr a)) C))
  have : IsOpenImmersion iU :=
    IsOpenImmersion.of_isLocalization (chartCoords fr a b)
  have hrange : chartPlucker fr a ⁻¹ᵁ
      (Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos).opensRange =
        iU.opensRange := by
    rw [Proj.opensRange_awayι, chartPlucker_preimage]
    exact TopologicalSpace.Opens.ext
      (PrimeSpectrum.localization_away_comap_range C (chartCoords fr a b)).symm
  have hcomm : iU ≫ chartPlucker fr a =
      g ≫ Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos := by
    rw [Category.assoc, ← chartPlucker_eq]
    exact specMap_chartPlucker_eq_of_map_eq (ψ := loc) hψ.symm
  have := chartPlucker_quasiCompact fr a
  have hpb := IsOpenImmersion.isPullback g iU _ (chartPlucker fr a) hcomm hrange
  have heq : (chartPlucker fr a).ker.comap
      (Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos) = g.ker :=
    IdealSheafData.ext (funext fun U => by
      rw [IdealSheafData.ideal_comap_of_isOpenImmersion,
        Scheme.ker_ideal_of_isPullback_of_isOpenImmersion _ g iU _ hpb U])
  rw [heq]
  exact Scheme.Hom.le_ker_comp _ _

theorem comap_chainIdeal (b : Fin (m + 1)) :
    (chainIdeal fr).comap (Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos) =
      (Spec.map (CommRingCat.ofHom (chartHom fr b))).ker := by
  refine le_antisymm ?_ ?_
  · have hself : chainIdeal fr ≤ (chartPlucker fr b).ker :=
      iInf_le (fun a => (chartPlucker fr a).ker) b
    refine (IdealSheafData.comap_mono (f := Proj.awayι (projGrading m) (X b) (X_mem_grading b)
      Nat.one_pos) hself).trans ?_
    rw [chartPlucker_eq, Scheme.Hom.ker_comp]
    exact IdealSheafData.comap_map_le _ _
  · intro U
    rw [IdealSheafData.ideal_comap_of_isOpenImmersion, chainIdeal, IdealSheafData.ideal_iInf,
      iInf_apply, Ideal.comap_iInf]
    refine le_iInf fun a => ?_
    have := ker_chartHom_le_comap (fr := fr) a b U
    rwa [IdealSheafData.ideal_comap_of_isOpenImmersion] at this

theorem isPullback_chartMap (hfr : Function.Surjective fr) (b : Fin (m + 1)) :
    IsPullback (Spec.map (CommRingCat.ofHom (chartHom fr b))) (chartMap fr b)
      (Proj.awayι (projGrading m) (X b) (X_mem_grading b) Nat.one_pos) (chainSchemeι fr) := by
  have := isClosedImmersion_chartHom hfr b
  refine isPullback_of_isClosedImmersion _ _ _ _ ?_ ?_
  · rw [chartMap_ι, ← chartPlucker_eq]
  · rw [show (chainSchemeι fr).ker = chainIdeal fr from IdealSheafData.ker_subschemeι _]
    exact comap_chainIdeal b

theorem isOpenImmersion_chartMap (hfr : Function.Surjective fr) (b : Fin (m + 1)) :
    IsOpenImmersion (chartMap fr b) :=
  MorphismProperty.of_isPullback (isPullback_chartMap hfr b) inferInstance

theorem range_chartMap (hfr : Function.Surjective fr) (b : Fin (m + 1)) :
    Set.range (chartMap fr b) =
      (chainSchemeι fr ⁻¹ᵁ Proj.basicOpen (projGrading m) (X b) : Set (chainScheme fr)) := by
  have h := isPullback_chartMap hfr b
  have e : h.isoPullback.hom ≫ Limits.pullback.snd _ _ = chartMap fr b := h.isoPullback_hom_snd
  rw [← e, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp]
  rw [Set.range_eq_univ.2 (by exact h.isoPullback.hom.homeomorph.surjective), Set.image_univ,
    IsOpenImmersion.range_pullbackSnd, Proj.opensRange_awayι]

/-- The charts cover the scheme of chains. -/
theorem exists_mem_range_chartMap (hfr : Function.Surjective fr) (y : chainScheme fr) :
    ∃ b, y ∈ Set.range (chartMap fr b) := by
  have h := Proj.iSup_basicOpen_eq_top' (projGrading m)
    (fun b : Fin (m + 1) => (X b : MvPolynomial (Fin (m + 1)) ℂ)) (fun b => ⟨1, X_mem_grading b⟩)
    (by
      refine top_le_iff.1 fun p _ => ?_
      induction p using MvPolynomial.induction_on with
      | C r =>
        exact (Algebra.adjoin _ _).algebraMap_mem
          (⟨C r, isHomogeneous_C (Fin (m + 1)) r⟩ : (projGrading m) 0)
      | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
      | mul_X p i hp => exact mul_mem (hp trivial) (Algebra.subset_adjoin ⟨i, rfl⟩))
  obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.1 (h.ge (Set.mem_univ (chainSchemeι fr y)))
  exact ⟨b, by rw [range_chartMap hfr b]; exact hb⟩

end CautisKamnitzer
