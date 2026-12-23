import Canon.Lemmas.Algebra.Homology.Totalisation
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.SingleHomology

/-!
# Totalisations of complex-valued functors with homology in degree zero

If the values of a complex-valued functor `Φ` on the terms of a complex have homology only in
degree `0`, the totalisation of `Φ` on that complex is quasi-isomorphic to the complex of the
`H⁰Φ`, by two natural maps through the truncations of the values.

## Main results

* `HomologicalComplex₂.truncationToTotalisation`,
  `HomologicalComplex₂.truncationToTermwiseHomology`, and the theorems that they are
  quasi-isomorphisms.
-/

noncomputable section

open CategoryTheory Limits

universe v u v' u'

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

lemma d_zero_one_eq_zero (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] : K.d 0 1 = 0 :=
  (K.isZero_of_isStrictlyLE 0 1).eq_of_tgt _ _

/-- The projection of a complex in degrees `≤ 0` to its homology in degree `0`. -/
def toTopHomology (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] :
    K ⟶ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (K.homology 0) :=
  HomologicalComplex.mkHomToSingle
    (K.liftCycles (𝟙 _) 1 (by simp) (by simp [d_zero_one_eq_zero]) ≫ K.homologyπ 0)
    fun i hi => by
      obtain rfl : i = -1 := by change i + 1 = 0 at hi; omega
      rw [K.comp_liftCycles_assoc _ _ _ _ (K.d (-1) 0)]
      simp only [Category.comp_id]
      exact K.toCycles_comp_homologyπ (-1) 0

lemma toTopHomology_f_zero (K : CochainComplex C ℤ) [K.IsStrictlyLE 0] :
    (toTopHomology K).f 0 =
      (K.liftCycles (𝟙 _) 1 (by simp) (by simp [d_zero_one_eq_zero]) ≫ K.homologyπ 0) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (K.homology 0)).inv := by
  simp [toTopHomology]

lemma toTopHomology_naturality {K L : CochainComplex C ℤ} [K.IsStrictlyLE 0] [L.IsStrictlyLE 0]
    (φ : K ⟶ L) :
    φ ≫ toTopHomology L = toTopHomology K ≫
      (HomologicalComplex.single C (ComplexShape.up ℤ) 0).map
        (HomologicalComplex.homologyMap φ 0) := by
  refine HomologicalComplex.to_single_hom_ext ?_
  simp only [HomologicalComplex.comp_f, toTopHomology_f_zero, HomologicalComplex.single_map_f_self,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [HomologicalComplex.homologyπ_naturality_assoc,
    K.liftCycles_comp_cyclesMap_assoc, L.comp_liftCycles_assoc]
  simp

/-- The projection to the top homology is a quasi-isomorphism when nothing lies below. -/
theorem quasiIso_toTopHomology (K : CochainComplex C ℤ) [K.IsStrictlyLE 0]
    (h : ∀ i, i ≠ 0 → K.ExactAt i) : QuasiIso (toTopHomology K) := by
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · subst hi
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have e : K.iCycles 0 ≫ K.liftCycles (𝟙 _) 1 (by simp) (by simp [d_zero_one_eq_zero]) = 𝟙 _ := by
      rw [← cancel_mono (K.iCycles 0), Category.assoc, HomologicalComplex.liftCycles_i]
      simp
    have h₀ : HomologicalComplex.homologyMap (toTopHomology K) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).hom = 𝟙 _ := by
      rw [← cancel_epi (K.homologyπ 0), HomologicalComplex.homologyπ_naturality_assoc,
        HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom, Category.comp_id,
        HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.cyclesMap_i_assoc,
        toTopHomology_f_zero, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        reassoc_of% e]
    have : IsIso (HomologicalComplex.homologyMap (toTopHomology K) 0 ≫
        (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).hom) := by
      rw [h₀]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _).hom
  · exact (quasiIsoAt_iff_exactAt _ _ (h i hi)).2
      (HomologicalComplex.exactAt_single_obj _ 0 _ i hi)

end CochainComplex

namespace HomologicalComplex₂

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B] [Abelian B]
  [∀ K : HomologicalComplex₂ B (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]
  (Φ : A ⥤ CochainComplex B ℤ) [Φ.PreservesZeroMorphisms]

/-- The truncation in degrees `≤ 0` of the values of a complex-valued functor. -/
abbrev truncatedValues : A ⥤ CochainComplex B ℤ :=
  Φ ⋙ (ComplexShape.embeddingUpIntLE 0).truncLEFunctor B

instance : (truncatedValues Φ).PreservesZeroMorphisms where
  map_zero M N := by
    change CochainComplex.truncLEMap (Φ.map 0) 0 = 0
    have : Mono ((Φ.obj N).ιTruncLE 0) :=
      inferInstanceAs (Mono (HomologicalComplex.ιTruncLE (Φ.obj N) _))
    rw [← cancel_mono ((Φ.obj N).ιTruncLE 0), CochainComplex.ιTruncLE_naturality, Φ.map_zero,
      comp_zero, zero_comp]

/-- The truncated values map to the values. -/
abbrev truncatedValuesι : truncatedValues Φ ⟶ Φ :=
  Functor.whiskerLeft Φ ((ComplexShape.embeddingUpIntLE 0).ιTruncLENatTrans B)

/-- The truncated values map to their homology in degree `0`, which is that of the values. -/
def truncatedValuesπ : truncatedValues Φ ⟶
    (Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0) ⋙
      HomologicalComplex.single B (ComplexShape.up ℤ) 0 where
  app M := CochainComplex.toTopHomology ((Φ.obj M).truncLE 0) ≫
    (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map
      (HomologicalComplex.homologyMap ((Φ.obj M).ιTruncLE 0) 0)
  naturality M N φ := by
    change CochainComplex.truncLEMap (Φ.map φ) 0 ≫ _ ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CochainComplex.toTopHomology_naturality _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
    exact ((HomologicalComplex.single B _ 0).map_comp _ _).symm.trans
      ((congrArg _ ((HomologicalComplex.homologyMap_comp _ _ 0).symm.trans
        ((congrArg (HomologicalComplex.homologyMap · 0) (CochainComplex.ιTruncLE_naturality _ _)).trans
          (HomologicalComplex.homologyMap_comp _ _ 0)))).trans
        ((HomologicalComplex.single B _ 0).map_comp _ _))

/-- The totalisation of the truncated values maps to the totalisation. -/
abbrev truncationToTotalisation : totalisation (truncatedValues Φ) ⟶ totalisation Φ :=
  totalisationMap (truncatedValuesι Φ)

/-- The totalisation of the truncated values maps to the termwise homology. -/
def truncationToTermwiseHomology : totalisation (truncatedValues Φ) ⟶
    (Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0).mapHomologicalComplex
      (ComplexShape.up ℤ) :=
  totalisationMap (truncatedValuesπ Φ) ≫
    (totalisationSingleIso (Φ ⋙ HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) 0)).hom

variable [EnoughInjectives B] (K : CochainComplex A ℤ)

/-- The truncation computes the totalisation if the values have no homology above degree `0`. -/
theorem quasiIso_truncationToTotalisation_app {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p i, 0 < i → (Φ.obj (K.X p)).ExactAt i) :
    QuasiIso ((truncationToTotalisation Φ).app K) :=
  quasiIso_totalisationMap_app _ K hK fun p => by
    have : CochainComplex.IsLE (Φ.obj (K.X p)) 0 :=
      (CochainComplex.isLE_iff _ _).2 fun i hi => h p i hi
    exact inferInstanceAs (QuasiIso ((Φ.obj (K.X p)).ιTruncLE 0))

/-- The truncation computes the termwise homology if the values have no homology outside
degree `0`. -/
theorem quasiIso_truncationToTermwiseHomology_app {b : ℤ} (hK : ∀ p, b < p → IsZero (K.X p))
    (h : ∀ p i, i ≠ 0 → (Φ.obj (K.X p)).ExactAt i) :
    QuasiIso ((truncationToTermwiseHomology Φ).app K) := by
  have hπ : ∀ p, QuasiIso ((truncatedValuesπ Φ).app (K.X p)) := fun p => by
    have : CochainComplex.IsLE (Φ.obj (K.X p)) 0 :=
      (CochainComplex.isLE_iff _ _).2 fun i hi => h p i hi.ne'
    have := CochainComplex.quasiIso_toTopHomology ((Φ.obj (K.X p)).truncLE 0) fun i hi =>
      (exactAt_iff_of_quasiIsoAt ((Φ.obj (K.X p)).ιTruncLE 0) i).2 (h p i hi)
    have := (quasiIsoAt_iff_isIso_homologyMap ((Φ.obj (K.X p)).ιTruncLE 0) 0).1 inferInstance
    have := (HomologicalComplex.mem_quasiIso_iff ((HomologicalComplex.single B (ComplexShape.up ℤ)
      0).map (HomologicalComplex.homologyMap ((Φ.obj (K.X p)).ιTruncLE 0) 0))).1
      ((HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).of_isIso _)
    rw [← HomologicalComplex.mem_quasiIso_iff]
    exact (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).comp_mem _ _
      ((HomologicalComplex.mem_quasiIso_iff _).2 ‹_›) ((HomologicalComplex.mem_quasiIso_iff _).2 ‹_›)
  rw [← HomologicalComplex.mem_quasiIso_iff]
  exact (HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).comp_mem _ _
    ((HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_totalisationMap_app _ K hK hπ))
    ((HomologicalComplex.quasiIso B (ComplexShape.up ℤ)).of_isIso _)

end HomologicalComplex₂
