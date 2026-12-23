import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.FlatDescent.SingleModules
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamily
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport

/-!
# Sheaves as sections of the modules along a diagram of dg points

When sheaves descend along a diagram of dg points, they are the coCartesian sections of the single
modules along it, and the map of a section is that of the sheaf along the diagram.

## Main results

* `DerivedGeometry.Prestack.exists_isEquivalence_familySections`: the comparison.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt sectionsAt sectionFamily)
open InfinityCat.MappingFamily (family toBase toFamily isPullback_toFamily_toBase)

namespace InfinityCat.MarkedPair

variable {K T X S : SSet.{u}}

/-- The map of a section at a vertex of the parameters is the family of sections at it. -/
theorem homVertexEquiv_symm_sectionsAt {q : X ⟶ S} {g : K ⊗ T ⟶ S} {t : T _⦋0⦌}
    (y : (sectionsAt q g t : SSet.{u}) _⦋0⦌) :
    (homVertexEquiv K X).symm y.1.1.1 = lift (𝟙 K) (SSet.const y) ≫ sectionFamily q g t :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((sectionsAt q g t).ι ≫ (coCartesianSections q g).ι ≫ fst _ _) y

end InfinityCat.MarkedPair

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {I : Type (u + 1)} [SmallCategory I]

/-- **Sheaves are the sections of the single modules along a diagram along which they descend.** -/
theorem exists_isEquivalence_familySections (Y : Prestack k)
    (d : nerve I ⟶ (dgPoints Y : SSet.{u + 1}))
    (hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) d) :
    ∃ Φ : (QCoh Y : SSet.{u + 1}) ⟶
        (coCartesianSections (toBase (singleModulesProj k) (d ≫ dgPoints.algebra Y))
          (fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)) : SSet.{u + 1}),
      InfinityCat.IsEquivalence Φ ∧
      ∀ F, InfinityCat.sectionMap (Φ.app (op ⦋0⦌) F) ≫
          toFamily (singleModulesProj k) (d ≫ dgPoints.algebra Y) ≫ (singleModules k).ι =
        d ≫ sectionMap Y F := by
  let g := d ≫ dgPoints.algebra Y
  let gY := dgPoints.algebra Y ▷ NFin.{u + 1}
  let g' := g ▷ NFin.{u + 1}
  let pt₁ := NFin.pt.{u + 1} 1
  let g₁ := fst (nerve I) (Δ[0] : SSet.{u + 1}) ≫ nerveMap (𝟭 I)
  let t₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hg : d ≫ baseAt gY pt₁ = baseAt g' pt₁ := by
    simp only [gY, g', g, baseAt, lift_whiskerRight, Category.id_comp, SSet.comp_const, comp_lift]
  -- restriction along the diagram
  obtain ⟨R, hR⟩ := MarkedPair.exists_restrict (q := moduleFamilyProj k) d hg
  have hRe : InfinityCat.IsEquivalence R := (MarkedPair.Descends.iff_isEquivalence
    (isCoCartesianFamily_moduleFamilyProj k).1.1 rfl hg.symm hR).2 hd
  -- the sections of the single modules over the index category
  obtain ⟨φ, hφ, hφθ⟩ := MarkedPair.exists_isIso_sectionsAt_of_isPullback
    ((isPullback_toFamily_toBase (singleModulesProj k) g).paste_horiz isPullback_moduleOneProj) hM
    g₁ t₀ g' pt₁ (by
      rw [MarkedPair.baseAt_fst, show nerveMap (𝟭 I) = 𝟙 (nerve I) from rfl, Category.id_comp]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [g', pt₁])
  have : IsIso (sectionsAt (toBase (singleModulesProj k) g) g₁ t₀).ι :=
    ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _)), rfl, rfl⟩
  have := hRe.2.1
  have := quasicategory_of_iso (asIso φ).symm
  have := quasicategory_of_iso (asIso (sectionsAt (toBase (singleModulesProj k) g) g₁ t₀).ι)
  refine ⟨R ≫ inv φ ≫ (sectionsAt (toBase (singleModulesProj k) g) g₁ t₀).ι,
    hRe.comp ((isEquivalence_of_isIso_map _).comp (isEquivalence_of_isIso_map _)), fun F => ?_⟩
  let y := (inv φ).app (op ⦋0⦌) (R.app _ F)
  have hy : φ.app (op ⦋0⦌) y = R.app _ F := by
    change (inv φ ≫ φ).app _ (R.app _ F) = _
    rw [IsIso.inv_hom_id]
    rfl
  have key : ∀ {L L' : SSet.{u + 1}} (f : L ⟶ L') (x : L _⦋0⦌),
      lift (𝟙 (nerve I)) (SSet.const x) ≫ nerve I ◁ f =
        lift (𝟙 (nerve I)) (SSet.const (f.app _ x)) := fun f x => by
    rw [lift_whiskerLeft, SSet.const_comp]
  have e₁ := (key φ y).trans ((congrArg (fun z => lift (𝟙 (nerve I)) (SSet.const z)) hy).trans
    (key R F).symm)
  have e₃ : lift (𝟙 (nerve I)) (SSet.const F) ≫ d ▷ (QCoh Y : SSet.{u + 1}) =
      d ≫ lift (𝟙 _) (SSet.const F) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  rw [sectionMap_eq_homVertexEquiv, sectionMap]
  refine (congrArg (· ≫ toFamily (singleModulesProj k) g ≫ (singleModules k).ι)
    (MarkedPair.homVertexEquiv_symm_sectionsAt y)).trans ?_
  refine Eq.trans ?_ (congrArg (d ≫ ·) (MarkedPair.homVertexEquiv_symm_sectionsAt F)).symm
  refine (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hφθ.symm).trans ?_)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₁)).trans ?_
  refine ((Category.assoc _ _ _).trans (congrArg (lift _ _ ≫ ·) hR)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e₃)).trans (Category.assoc _ _ _)

end DerivedGeometry.Prestack
