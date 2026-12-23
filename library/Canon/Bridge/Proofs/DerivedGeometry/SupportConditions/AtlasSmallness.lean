import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.EssentiallySmall
import Canon.Lemmas.DerivedGeometry.QCohSmall.Proofs.QCohSmall
import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SmoothDescent.TupleDiagram
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SectionsSmall.CoCartesianSectionClasses
import Canon.Lemmas.InfinityCat.SectionsSmall.SmallBase

/-!
# Smallness of quasi-coherent sheaves on a prestack with a smooth atlas

When sheaves descend along a small diagram of smooth dg points, as they do on a prestack with a
smooth atlas by flat descent, the quasi-coherent sheaves have small fillers and the coherent ones
with prescribed support fall into a small set of isomorphism classes.

See more: Lurie, *Higher topos theory*, Proposition 5.4.7.11.

## Main results

* `DerivedGeometry.exists_small_classes_coherentWithSupport`
* `DerivedGeometry.Prestack.hasSmallFillers_qcoh_of_tupleDescends`
* `DerivedGeometry.Prestack.exists_small_classes_supportedCoherent_of_descends`
* `DerivedGeometry.Prestack.smallness_of_isSmoothAtlas`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet hiding fullSubcomplex
open InfinityCat.MarkedPair (Descends baseAt sectionsAt sectionFamily sectionsOver exists_restrict)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- The modules at one algebra and one position that underlie coherent modules with some support
fall into a small set of isomorphism classes. -/
theorem exists_small_classes_coherentWithSupport (v : (DGAlgebra k) _⦋0⦌) :
    ∃ P : Set ((fibre (moduleFamilyProj k) (v, NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋0⦌),
      Small.{u} P ∧ ∀ N (y : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
        IsCoherentWithSupport (algebraOf v) N y.1.1 → ∀ z, z.1 = y.1.1 →
          ∃ x ∈ P, Nonempty (hoObj z ≅ hoObj x) := by
  obtain ⟨R, rfl⟩ : ∃ R, v = algebraVertex R := ⟨_, CoherentNerve.eq_ofNerve_zero v⟩
  obtain ⟨S, hS, hmodel⟩ := SemifreeModule.exists_small_models R.1.obj
  have h : moduleCategoryIncl R ≫ moduleFamilyProj k =
      SSet.const ((algebraVertex R, NFin.pt.{u + 1} 1) :
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [moduleFamilyProj, Category.assoc, lift_fst]
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (fibre_ι_comp
        (moduleFamilyToAlgebra k) (algebraVertex R)))).trans ?_
      exact (comp_const _ _).trans (SSet.const_comp _ _).symm
    · rw [moduleFamilyProj, Category.assoc, lift_snd]
      refine (Category.assoc _ _ _).trans ?_
      exact (fibre_ι_comp _ _).trans (SSet.const_comp ((algebraVertex R, NFin.pt.{u + 1} 1) :
        (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) _⦋0⦌) (snd _ _)).symm
  let Ψ : moduleCategory R ⟶
      (fibre (moduleFamilyProj k) (algebraVertex R, NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (moduleCategoryIncl R) (range_le_fibre _ _ _ h)
  refine ⟨Set.range fun G : S => Ψ.app _ (moduleObject R G.1), small_range _, fun N y hy z hz => ?_⟩
  obtain rfl : z = Ψ.app _ y := Subtype.ext hz
  obtain ⟨M, rfl⟩ := exists_eq_moduleObject y
  obtain ⟨hR, ha⟩ := hy
  obtain ⟨G, hG, H, f, g, hf, hg⟩ := hmodel M (ha (0 : Fin 1)).1.2
  obtain ⟨e₁⟩ := vertexIso_moduleObject hf
  obtain ⟨e₂⟩ := vertexIso_moduleObject hg
  exact ⟨_, ⟨⟨G, hG⟩, rfl⟩, ⟨(hoFunctor.map Ψ).toFunctor.mapIso (e₁.symm ≪≫ e₂)⟩⟩

namespace Prestack

variable {Y : Prestack k} {K : SSet.{u + 1}} [Quasicategory K] (hK : ∀ d, Small.{u} (K.obj d))
  {j : K ⟶ (dgPoints Y : SSet.{u + 1})}
  (hd : Descends (moduleFamilyProj k)
    (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) j)

include hK hd

/-- **Quasi-coherent sheaves have small fillers when they descend along a small diagram.** -/
theorem hasSmallFillers_qcoh_of_tupleDescends : HasSmallFillers.{u} (QCoh Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let M := j ≫ baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  obtain ⟨F, hF⟩ := exists_restrict (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := fst K Δ[0] ≫ M) (t' := stdSimplex.obj₀Equiv.symm 0) j (by rw [MarkedPair.baseAt_fst])
  let ι₀ := (sectionsAt (moduleFamilyProj k) (fst K Δ[0] ≫ M) (stdSimplex.obj₀Equiv.symm 0)).ι
  have : IsIso ι₀ := ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)),
    (cancel_mono ι₀).1 (by rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]), Subcomplex.lift_ι _ _⟩
  refine ((hasSmallFillers_coCartesianSections_of_small hq M hK fun x => ?_).of_iso
    (asIso ι₀)).of_isEquivalence
      ((MarkedPair.Descends.iff_isEquivalence hq.1 rfl (MarkedPair.baseAt_fst _) hF).2 hd)
  exact hasSmallFillers_fibre_moduleFamilyProj
    ((dgPoints.algebra Y).app _ (j.app _ x))

/-- **The coherent sheaves with prescribed support have a small set of representatives when
sheaves descend along a small diagram of smooth points.** -/
theorem exists_small_classes_supportedCoherent_of_descends (N : SupportCondition Y)
    (hj : ∀ x, IsSmoothPoint Y ((dgPoints.point Y).app (op ⦋0⦌) (j.app _ x))) :
    ∃ (ι : Type u) (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌),
      ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
        ∃ a, Nonempty (hoObj (g a).1 ≅ hoObj s.1) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_qcoh Y
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  let M := j ≫ baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
  let g := fst K (Δ[0] : SSet.{u + 1}) ≫ M
  let t₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨F, hF⟩ := exists_restrict (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) (t := NFin.pt.{u + 1} 1)
    (g' := g) (t' := t₀) j (by rw [MarkedPair.baseAt_fst])
  let ι₀ := (sectionsAt (moduleFamilyProj k) g t₀).ι
  have : IsIso ι₀ := ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)),
    (cancel_mono ι₀).1 (by rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id,
      Category.id_comp]), Subcomplex.lift_ι _ _⟩
  let E : (QCoh Y : SSet.{u + 1}) ⟶
      (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) := F ≫ ι₀
  have hE : InfinityCat.IsEquivalence E := by
    have := MarkedPair.quasicategory_sectionsAt (q := moduleFamilyProj k) (g := g) (t := t₀) hq.1
    have := quasicategory_of_iso (asIso ι₀)
    exact ((MarkedPair.Descends.iff_isEquivalence hq.1 rfl (MarkedPair.baseAt_fst _) hF).2 hd).comp
      (isEquivalence_of_isIso_map ι₀)
  let v : K _⦋0⦌ → (DGAlgebra k) _⦋0⦌ := fun x => (dgPoints.algebra Y).app _ (j.app _ x)
  choose P hP hPcov using fun x => exists_small_classes_coherentWithSupport (v x)
  have hev : ∀ x, coCartesianSectionsEval (moduleFamilyProj k) g x ≫ moduleFamilyProj k =
      SSet.const (M.app _ x) := fun x => by
    rw [coCartesianSectionsEval_comp, lift_fst_assoc, SSet.const_comp]
  let ev : ∀ x, (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1}) ⟶
      (fibre (moduleFamilyProj k) (M.app _ x) : SSet.{u + 1}) := fun x =>
    SSet.Subcomplex.lift _ (range_le_fibre _ _ _ (hev x))
  let P' : ∀ x, Set ((fibre (moduleFamilyProj k) (M.app _ x) : SSet.{u + 1}) _⦋0⦌) := P
  have : ∀ x, Small.{u} (P' x) := hP
  obtain ⟨T, hT, hTcov⟩ := exists_small_coCartesianSection_classes hq (g := g) (M := M) rfl hK
    (fun x => hasSmallFillers_fibre_moduleFamilyProj (v x)) ev (fun x => rfl) P'
  have hval : ∀ (s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌) x,
      ∃ z ∈ P x, Nonempty (hoObj ((ev x).app _ (E.app _ s.1)) ≅ hoObj z) := fun s x => by
    let w : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌ :=
      ⟨j.app _ x, mem_smoothPoints_of_isSmoothPoint (hj x)⟩
    have hs := (vertex_mem_fullSubcomplex_iff s.1).1 s.2 w
    rw [sectionValue_eq_underlyingEvaluation] at hs
    refine hPcov x _ _ hs _ ?_
    refine Eq.trans ?_ (sectionValue_eq_underlyingEvaluation s.1 (j.app _ x))
    let w' : (K ⊗ (sectionsAt (moduleFamilyProj k) (dgPoints.algebra Y ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) : SSet.{u + 1})) _⦋0⦌ := (x, s.1)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋0⦌)) w')
    rw [MarkedPair.sectionFamily, MonoidalClosed.uncurry_natural_left]
    exact congrArg (fun w => (MonoidalClosed.uncurry ((coCartesianSections (moduleFamilyProj k) g).ι ≫
      fst _ _)).app (op ⦋0⦌) (w, ι₀.app _ (F.app _ s.1))) (InfinityCat.const_app_vertex
        (X := (coCartesianSections (moduleFamilyProj k) g : SSet.{u + 1})) x
        (ι₀.app _ (F.app _ s.1)))
  let T' : Set T := fun t => ∃ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
    Nonempty (hoObj (E.app _ s.1) ≅ hoObj t.1)
  choose pick hpick using fun t : T' => t.2
  refine ⟨Shrink.{u} T', fun a => pick ((equivShrink T').symm a), fun s => ?_⟩
  obtain ⟨t, ht, ⟨e⟩⟩ := hTcov (E.app _ s.1) (hval s)
  refine ⟨equivShrink T' ⟨⟨t, ht⟩, s, ⟨e⟩⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have := isEquivalence_hoFunctor_map hE
  exact ⟨(hoFunctor.map E).toFunctor.preimageIso ((hpick ⟨⟨t, ht⟩, s, ⟨e⟩⟩).some ≪≫ e.symm)⟩

omit hK hd

/-- **Quasi-coherent sheaves on a prestack with a smooth atlas have small fillers, and the
coherent ones with prescribed support a small set of representatives**, given flat descent. -/
theorem smallness_of_isSmoothAtlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFaithfullyFlatMap φ →
      ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
        IsAugmentedCechConerve (algebraEdge φ) X →
        X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
            (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))
    (Y : Prestack k) {ι : Type (u + 1)} [Small.{u} ι] (v : ι → Y.points _⦋0⦌)
    (hv : IsSmoothAtlas Y v) :
    HasSmallFillers.{u} (QCoh Y : SSet.{u + 1}) ∧
      ∀ N : SupportCondition Y, ∃ (ι : Type u)
        (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌),
        ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
          ∃ a, Nonempty (hoObj (g a).1 ≅ hoObj s.1) := by
  obtain ⟨K, _, hK, j, hj, hd⟩ := exists_tupleDiagram_descends hT hflat Y v hv
  exact ⟨hasSmallFillers_qcoh_of_tupleDescends hK hd,
    fun N => exists_small_classes_supportedCoherent_of_descends hK hd N hj⟩

end Prestack

end DerivedGeometry

end
