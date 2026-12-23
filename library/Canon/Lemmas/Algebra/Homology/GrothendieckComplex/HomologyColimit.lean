import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Homology commutes with exact colimits

If colimits of shape `J` are exact in an abelian category `C`, the homology functors on short
complexes and on homological complexes in `C` preserve colimits of shape `J`.
-/

open CategoryTheory Category Limits

universe v' v u' u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {J : Type u'} [Category.{v'} J]
  [HasColimitsOfShape J C]

/-- The natural map from the value at `j` to the colimit, as a natural transformation of functors
on `J ⥤ C`. -/
noncomputable def evaluationToColim (j : J) :
    (evaluation J C).obj j ⟶ (colim : (J ⥤ C) ⥤ C) where
  app F := colimit.ι F j
  naturality _ _ φ := (ι_colimMap φ j).symm

variable [HasExactColimitsOfShape J C]

/-- The homology of short complexes preserves exact colimits. -/
instance homologyFunctor_preservesColimitsOfShape :
    PreservesColimitsOfShape J (ShortComplex.homologyFunctor C) where
  preservesColimit {F} := by
    have := HasExactColimitsOfShape.preservesFiniteLimits (J := J) (C := C)
    let S : ShortComplex (J ⥤ C) := (FunctorEquivalence.inverse J C).obj F
    let e : F ⋙ ShortComplex.homologyFunctor C ≅ S.homology :=
      NatIso.ofComponents (fun j ↦ S.mapHomologyIso ((evaluation J C).obj j)) (fun {i j} f ↦ by
        have h := NatTrans.app_homology ((evaluation J C).map f) S
        change ShortComplex.homologyMap (S.mapNatTrans ((evaluation J C).map f)) ≫
            (S.mapHomologyIso ((evaluation J C).obj j)).hom =
          (S.mapHomologyIso ((evaluation J C).obj i)).hom ≫
            ((evaluation J C).map f).app S.homology
        rw [h]
        simp only [Iso.hom_inv_id_assoc])
    refine preservesColimit_of_preserves_colimit_cocone (isColimitColimitCocone F) ?_
    refine IsColimit.ofIsoColimit
      ((IsColimit.precomposeHomEquiv e _).symm (colimit.isColimit S.homology))
      (Cocone.ext (S.mapHomologyIso (colim : (J ⥤ C) ⥤ C)).symm (fun j ↦ ?_))
    have h := NatTrans.app_homology (evaluationToColim (C := C) j) S
    change ((S.mapHomologyIso ((evaluation J C).obj j)).hom ≫
        (evaluationToColim j).app S.homology) ≫
          (S.mapHomologyIso (colim : (J ⥤ C) ⥤ C)).inv =
      ShortComplex.homologyMap (S.mapNatTrans (evaluationToColim j))
    rw [h]
    simp only [assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, comp_id]

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} (c : ComplexShape ι)
  {J : Type u'} [Category.{v'} J] [HasColimitsOfShape J C]

/-- The short complex at a given degree preserves colimits. -/
instance shortComplexFunctor_preservesColimitsOfShape (i : ι) :
    PreservesColimitsOfShape J (shortComplexFunctor C c i) where
  preservesColimit := ⟨fun hs ↦ ⟨ShortComplex.isColimitOfIsColimitπ _
    (isColimitOfPreserves (eval C c (c.prev i)) hs) (isColimitOfPreserves (eval C c i) hs)
    (isColimitOfPreserves (eval C c (c.next i)) hs)⟩⟩

variable [HasExactColimitsOfShape J C]

/-- The homology of homological complexes preserves exact colimits. -/
instance homologyFunctor_preservesColimitsOfShape (i : ι) :
    PreservesColimitsOfShape J (homologyFunctor C c i) :=
  preservesColimitsOfShape_of_natIso (homologyFunctorIso C c i).symm

variable {c}

/-- A colimit of acyclic complexes is acyclic when colimits of that shape are exact; more
generally it suffices that the transition maps out of each object eventually kill homology. -/
lemma exactAt_of_isColimit {F : J ⥤ HomologicalComplex C c} {s : Cocone F} (hs : IsColimit s)
    (i : ι) (h : ∀ j, ∃ (k : J) (f : j ⟶ k), homologyMap (F.map f) i = 0) :
    s.pt.ExactAt i := by
  rw [exactAt_iff_isZero_homology, IsZero.iff_id_eq_zero]
  refine (isColimitOfPreserves (homologyFunctor C c i) hs).hom_ext (fun j ↦ ?_)
  obtain ⟨k, f, hf⟩ := h j
  have hw := ((homologyFunctor C c i).mapCocone s).w f
  change homologyMap (F.map f) i ≫ homologyMap (s.ι.app k) i = homologyMap (s.ι.app j) i at hw
  change homologyMap (s.ι.app j) i ≫ 𝟙 _ = homologyMap (s.ι.app j) i ≫ 0
  rw [← hw, hf]
  simp

/-- A map between colimits induced by componentwise quasi-isomorphisms is a quasi-isomorphism
when colimits of that shape are exact. -/
lemma quasiIso_of_isColimit {F G : J ⥤ HomologicalComplex C c} (φ : F ⟶ G)
    [∀ j, QuasiIso (φ.app j)] {s : Cocone F} (hs : IsColimit s) {t : Cocone G} (ht : IsColimit t)
    (f : s.pt ⟶ t.pt) (hf : ∀ j, s.ι.app j ≫ f = φ.app j ≫ t.ι.app j) : QuasiIso f := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let ψ := Functor.whiskerRight φ (homologyFunctor C c i)
  have : ∀ j, IsIso (ψ.app j) := fun j ↦ inferInstanceAs (IsIso (homologyMap (φ.app j) i))
  have : IsIso ψ := NatIso.isIso_of_isIso_app ψ
  let hs' := isColimitOfPreserves (homologyFunctor C c i) hs
  let ht' := isColimitOfPreserves (homologyFunctor C c i) ht
  have heq : homologyMap f i = (IsColimit.coconePointsIsoOfNatIso hs' ht' (asIso ψ)).hom :=
    hs'.hom_ext (fun j ↦ by
      have e := IsColimit.comp_coconePointsIsoOfNatIso_hom hs' ht' (asIso ψ) j
      refine Eq.trans ?_ e.symm
      change homologyMap (s.ι.app j) i ≫ homologyMap f i =
        homologyMap (φ.app j) i ≫ homologyMap (t.ι.app j) i
      rw [← homologyMap_comp, hf, homologyMap_comp])
  rw [heq]
  exact Iso.isIso_hom _

end HomologicalComplex
