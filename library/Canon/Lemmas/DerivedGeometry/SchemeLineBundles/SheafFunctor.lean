import Canon.DerivedGeometry.CrystalComparison
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.DGPoints
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.CocartesianEdges
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsComparison
import Canon.Lemmas.InfinityCat.EquivalenceOverBase

/-!
# Sheaves on the stack of a scheme from K-flat complexes

Tuples of K-flat complexes of quasi-coherent sheaves on a scheme give quasi-coherent sheaves on its
stack, with their tensor products; at an affine point the value is the pullback.

## Main results

* `DerivedGeometry.exists_isSheafFunctor`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

section Pairs

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

theorem pointPairs.range_atScheme_le (X : P.FullSubcategory) :
    Subcomplex.range (lift (snd ((affinePointsDiagram P).obj X) (kFlatFibre X) ≫
        (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι)
      (fst _ _ ≫ diagramMappingSimplex.inclusion (affinePointsDiagram P) X)) ≤ pointPairs P := by
  rintro d _ ⟨⟨σ, t, ht⟩, rfl⟩
  obtain ⟨φ, hφ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
  exact hφ.symm.trans rfl

/-- The pairs of an affine point of one scheme and a tuple on it. -/
def pointPairs.atScheme (X : P.FullSubcategory) :
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗ kFlatFibre X ⟶
      (pointPairs P : SSet.{u + 1}) :=
  Subcomplex.lift _ (pointPairs.range_atScheme_le X)

end Pairs

variable {k : Type u} [Field k] [CharZero k]
  (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  (X : (qcsSchemes k).FullSubcategory)

/-- The positions of tuples on one scheme. -/
abbrev tuplePositions {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    (X : P.FullSubcategory) : kFlatFibre X ⟶ NFin.{u + 1} :=
  (operatorFibre (Scheme.KFlatTuple.proj (P := P)) X).ι ≫
    operatorToNFin (Scheme.KFlatTuple.proj (P := P))

/-- The modules of global sections of the pullbacks of tuples to affine points. -/
abbrev tupleValues : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
    kFlatFibre X ⟶ moduleFamily k :=
  pointPairs.atScheme X ≫ pointPairs.family (qcsSchemes k) le_rfl c

/-- The values lie over the resolved algebras and the positions. -/
theorem tupleValues_proj : tupleValues c X ≫ moduleFamilyProj k =
    nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ◁ tuplePositions X ≫
      schemePointAlgebras X.obj ▷ NFin.{u + 1} := by
  refine (Category.assoc _ _ _).trans ((congrArg (pointPairs.atScheme X ≫ ·)
    (pointPairs.family_proj _ le_rfl c)).trans ?_)
  rfl

/-- CoCartesian maps of tuples have coCartesian edges as values. -/
theorem isCoCartesianEdge_tupleValues
    (w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋1⦌)
    (h : (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).map
        (show ComposableArrows (Scheme.KFlatTuple (qcsSchemes k)) 1 from w.2.1).hom)
      (show ComposableArrows (Scheme.KFlatTuple (qcsSchemes k)) 1 from w.2.1).hom) :
    IsCoCartesianEdge (moduleFamilyProj k) ((tupleValues c X).app (op ⦋1⦌) w) := by
  rw [tupleValues, NatTrans.comp_app_apply]
  exact pointPairs.isCoCartesianEdge_family (qcsSchemes k) le_rfl c
    ((pointPairs.atScheme X).app (op ⦋1⦌) w) h

/-- Tuples on one scheme give coCartesian sections over its affine points. -/
theorem exists_tupleSections :
    ∃ Ψ : kFlatFibre X ⟶ (coCartesianSections (moduleFamilyProj k)
        (schemePointAlgebras X.obj ▷ NFin.{u + 1}) : SSet.{u + 1}),
      MonoidalClosed.uncurry (Ψ ≫ (coCartesianSections (moduleFamilyProj k)
        (schemePointAlgebras X.obj ▷ NFin.{u + 1})).ι ≫ fst _ _) = tupleValues c X ∧
      Ψ ≫ coCartesianSectionsProj (moduleFamilyProj k) (schemePointAlgebras X.obj ▷ NFin.{u + 1}) =
        tuplePositions X :=
  exists_hom_coCartesianSections (tupleValues c X) (tuplePositions X) (tupleValues_proj c X)
    fun e y => isCoCartesianEdge_tupleValues c X (e, (kFlatFibre X).σ 0 y) (by
      have : IsIso (show ComposableArrows (Scheme.KFlatTuple (qcsSchemes k)) 1 from
          ((kFlatFibre X).σ 0 y).1).hom :=
        (inferInstance : IsIso ((show ComposableArrows _ 0 from y.1).map (𝟙 (0 : Fin 1))))
      infer_instance)

variable {Z : Prestack k}

/-- A functor from tuples of complexes on a scheme to quasi-coherent sheaves on a prestack, with
their tensor products, whose values at the dg points `s` are the pullbacks to the affine points. -/
structure IsSheafFunctor
    (s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
      (Prestack.dgPoints Z : SSet.{u + 1}))
    (Λ : kFlatFibre X ⟶ (Prestack.QCohTensor Z : SSet.{u + 1})) : Prop where
  comp_proj : Λ ≫ Prestack.qcohProj Z = tuplePositions X
  isCoCartesianEdge : ∀ e : (kFlatFibre X) _⦋1⦌,
    (Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).IsStronglyCocartesian
        ((Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)).map
          (show ComposableArrows (Scheme.KFlatTuple (qcsSchemes k)) 1 from e.1).hom)
        (show ComposableArrows (Scheme.KFlatTuple (qcsSchemes k)) 1 from e.1).hom →
      IsCoCartesianEdge (Prestack.qcohProj Z) (Λ.app _ e)
  values : ∀ x, AreNaturallyEquivalentOver (moduleFamilyProj k)
    (Λ ≫ coCartesianSectionsEval (moduleFamilyProj k)
      (Prestack.dgPoints.algebra Z ▷ NFin.{u + 1}) (s.app _ x))
    (lift (SSet.const x) (𝟙 _) ≫ tupleValues c X)

variable {η : (schemeOrdinaryPoints k).obj X.obj ⟶ Z.obj}

/-- **Tuples of complexes on a scheme give sheaves on its stack.** -/
theorem exists_isSheafFunctor (hη : IsUniversalMapTo IsDerivedStack η)
    (s : nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⟶
      (Prestack.dgPoints Z : SSet.{u + 1}))
    (hs₀ : s ≫ Prestack.dgPoints.algebra Z = schemePointAlgebras X.obj)
    (hs : AreNaturallyEquivalent (η.left : nerve _ ⟶ Z.points)
      (s ≫ (Prestack.dgPoints Z).ι ≫ fst _ _)) : ∃ Λ, IsSheafFunctor c X s Λ := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have hM : IsCoCartesianFibration (moduleFamilyProj k) := isCoCartesianFibration_moduleFamilyProj k
  have := hM.1
  obtain ⟨Ψ, hΨ, hΨ₀⟩ := exists_tupleSections c X
  have hg : s ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Z ▷ NFin.{u + 1} =
      schemePointAlgebras X.obj ▷ NFin.{u + 1} := by rw [← comp_whiskerRight, hs₀]
  let r := coCartesianSectionsRestrictTo (moduleFamilyProj k) s hg
  have hr : IsEquivalenceOver (Prestack.qcohProj Z) (coCartesianSectionsProj (moduleFamilyProj k)
      (schemePointAlgebras X.obj ▷ NFin.{u + 1})) r :=
    IsEquivalence.isEquivalenceOver ((isEquivalence_restrict_schemeDGPoints hη s hs).comp
      (isEquivalence_homOfLE_of_eq hg _)) hM.isCoCartesianFibration_familiesProj
        hM.isCoCartesianFibration_familiesProj (coCartesianSectionsRestrictTo_proj _ _)
  obtain ⟨-, -, G, hG, hGc, -, hGr⟩ := CatTransfer.exists_inverse_preserving
    hM.isCoCartesianFibration_familiesProj hM.isCoCartesianFibration_familiesProj hr
  refine ⟨Ψ ≫ G, (Category.assoc _ _ _).trans ((congrArg (Ψ ≫ ·) hG).trans hΨ₀), fun e he => ?_,
    fun x => ?_⟩
  · refine hGc (Ψ.app (op ⦋1⦌) e) ((hM.isCoCartesianEdge_familiesProj_iff _).2 fun x => ?_)
    let N : SSet.{u + 1} := nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements
    let w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋1⦌ := (N.σ 0 x, e)
    exact (congrArg (fun f => IsCoCartesianEdge (moduleFamilyProj k) (f.app (op ⦋1⦌) w))
      ((uncurry_eq_familiesMap (q := moduleFamilyProj k) Ψ).symm.trans hΨ)).mpr
      (isCoCartesianEdge_tupleValues c X w he)
  · have h₁ := AreNaturallyEquivalentOver.comp_of_comm
      (CatTransfer.areNaturallyEquivalentOver_comp_left Ψ hGr)
      (coCartesianSectionsEval (moduleFamilyProj k) (schemePointAlgebras X.obj ▷ NFin.{u + 1}) x)
      (lift (SSet.const x) (𝟙 _) ≫ schemePointAlgebras X.obj ▷ NFin.{u + 1})
      (q := moduleFamilyProj k) ((coCartesianSectionsEval_comp _ _ x).trans ?_)
    · refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mpr h₁
      · have hx : ∀ {g₁} (h : s ▷ NFin.{u + 1} ≫ Prestack.dgPoints.algebra Z ▷ NFin.{u + 1} = g₁),
            coCartesianSectionsRestrictTo (moduleFamilyProj k) s h ≫
              coCartesianSectionsEval _ g₁ x = coCartesianSectionsEval _ _ (s.app _ x) := by
          rintro _ rfl
          exact coCartesianSectionsRestrict_comp_eval _ _ s x
        exact (congrArg ((Ψ ≫ G) ≫ ·) (hx hg).symm).trans (by simp only [Category.assoc]; rfl)
      · rw [← hΨ, Category.comp_id, coCartesianSectionsEval, MonoidalClosed.uncurry_natural_left,
          comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc, Category.id_comp]
    · rw [comp_lift_assoc, comp_const, Category.comp_id]

end DerivedGeometry

end
