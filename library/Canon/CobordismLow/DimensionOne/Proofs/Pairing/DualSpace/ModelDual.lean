import Canon.Bridge.Proofs.HigherCat.Completion.Replacement
import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.CobordismLow.DimensionOne.Proofs.Setting
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CobordismLow.DimensionOne.Dualizable
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Dualizability in the cobar construction

The cobar construction on a symmetric monoidal complete Segal space is symmetric monoidal, and
the comparison with it is a braided equivalence of homotopy categories, so it keeps and reflects
dualizable objects.  A coherent transformation has, up to a path, the values of its map into the
cobar construction.

## Main definitions and results

* `CobordismLow.DimensionOne.modelUnit`: the comparison with the cobar construction.
* `CobordismLow.DimensionOne.vertexNatTrans`: the map of diagrams of a vertex of a mapping space.
* `CobordismLow.DimensionOne.π₀_mk_vertexNatTrans`: the values of a coherent transformation.
* `CobordismLow.DimensionOne.isDualizable_iff_map_modelUnit`
* `CobordismLow.DimensionOne.nonempty_iso_pairingPoints`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge (coherentNatIso)
open Canon (mapSpace)

namespace CobordismLow.DimensionOne

open Local

variable {X G Y F : Diagram} {d : Index} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The map of diagrams of a vertex of a mapping space. -/
noncomputable def vertexNatTrans (φ : (mapSpace X G) _⦋0⦌) : X ⟶ G where
  app d := lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ φ.app d
  naturality d d' u := by
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (lift (𝟙 _) _ ≫ ·) (φ.naturality u))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ φ.app d') ?_
    change X.map u ≫ lift (𝟙 _) _ = lift (𝟙 _) _ ≫ (X.map u ▷ Δ[0])
    rw [comp_lift, lift_whiskerRight, Category.id_comp, Category.comp_id]
    exact congrArg (lift _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The value of the restriction of a vertex at a corepresented diagram. -/
theorem evalCorep_precomp_eq_vertexNatTrans {d : Index} (f : corep d ⟶ X)
    (φ : (mapSpace X G) _⦋0⦌) :
    (Canon.mapSpace.precomp f G ≫ (Canon.mapSpace.evalCorep d G).hom).app (op ⦋0⦌) φ =
      ((vertexNatTrans φ).app d).app (op ⦋0⦌) ((f.app d).app (op ⦋0⦌) (𝟙 d)) :=
  congrArg (fun s => (φ.app d).app (op ⦋0⦌) ((f.app d).app (op ⦋0⦌) (𝟙 d), s))
    (@Subsingleton.elim _ (@Equiv.subsingleton _ _ (SSet.stdSimplex.obj₀Equiv (n := 0))
      (inferInstanceAs (Subsingleton (Fin 1)))) _ _)

/-- The value at an index of a point of the cobar construction there: the prism of the string of
one index. -/
noncomputable def cobarValue (Y : Diagram) (d : Index) :
    (Canon.InjectiveReplacement.obj Y).obj d ⟶ Y.obj d :=
  lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
    Canon.InjectiveReplacement.prism (𝟙 ((Canon.InjectiveReplacement.obj Y).obj d))
      (ComposableArrows.mk₀ d) (𝟙 d)

/-- The value of a constant family is the point. -/
theorem cobarValue_unit (y : (Y.obj d) _⦋0⦌) :
    (cobarValue Y d).app (op ⦋0⦌)
        (((Canon.InjectiveReplacement.unit Y).app d).app (op ⦋0⦌) y) = y := by
  change ((SSet.yonedaEquiv.symm y ≫
    Y.map (𝟙 d ≫ (ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le (Fin.last 0))))).app
      (op ⦋0⦌)) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) = y
  have e : (𝟙 d : d ⟶ d) ≫ (ComposableArrows.mk₀ d).map (homOfLE (Fin.zero_le (Fin.last 0))) =
      𝟙 d := (Category.id_comp _).trans ((ComposableArrows.mk₀ d).map_id 0)
  rw [e]
  erw [Y.map_id, Category.comp_id]
  exact SSet.yonedaEquiv.apply_symm_apply y

/-- A coherent transformation and its map into the cobar construction have the same values at
vertices. -/
theorem cobarValue_vertexNatTrans (Z : (coherentNat F Y) _⦋0⦌) (x : (F.obj d) _⦋0⦌) :
    (cobarValue Y d).app (op ⦋0⦌)
        (((vertexNatTrans ((coherentNatIso F Y).hom.app (op ⦋0⦌) Z)).app d).app (op ⦋0⦌) x) =
      (coherentNat.evalAt d x).app (op ⦋0⦌) Z := by
  let φ := (coherentNatIso F Y).hom.app (op ⦋0⦌) Z
  have h : Canon.InjectiveReplacement.prism (φ.app d) (ComposableArrows.mk₀ d) (𝟙 d) =
      (HigherCat.Bridge.exchange _ _ _).hom ≫ F.map (𝟙 d) ▷ _ ≫
        Z.1 0 (ComposableArrows.mk₀ d) :=
    Canon.InjectiveReplacement.prism_homEquiv _ _ _
  have hs : ∀ a b : (Δ[0] : SSet.{0}) _⦋0⦌, a = b := fun a b =>
    @Subsingleton.elim _ (@Equiv.subsingleton _ _ (SSet.stdSimplex.obj₀Equiv (n := 0))
      (inferInstanceAs (Subsingleton (Fin 1)))) a b
  erw [F.map_id, id_whiskerRight, Category.id_comp] at h
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
    (((x, SSet.stdSimplex.obj₀Equiv.symm 0), SSet.stdSimplex.obj₀Equiv.symm 0) :
      ((F.obj d) _⦋0⦌ × (Δ[0] : SSet.{0}) _⦋0⦌) × (Δ[0] : SSet.{0}) _⦋0⦌)
  refine Eq.trans ?_ (e.trans ?_)
  · exact congrArg₂ (fun s t => (((φ.app d).app (op ⦋0⦌) (x, s)).app (ComposableArrows.mk₀ d)
      (𝟙 d)).app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _), t)) (hs _ _) (hs _ _)
  · refine congrArg ((Z.1 0 (ComposableArrows.mk₀ d)).app (op ⦋0⦌))
      (Prod.ext ?_ (Prod.ext (hs _ _) (hs _ _)))
    change x = (F.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The map into the cobar construction takes a vertex to a point in the component of the constant
family at the value of the coherent transformation. -/
theorem π₀_mk_vertexNatTrans (Z : (coherentNat F Y) _⦋0⦌) (x : (F.obj d) _⦋0⦌) :
    SSet.π₀.mk (((Canon.InjectiveReplacement.unit Y).app d).app (op ⦋0⦌)
        ((coherentNat.evalAt d x).app (op ⦋0⦌) Z)) =
      SSet.π₀.mk (((vertexNatTrans ((coherentNatIso F Y).hom.app (op ⦋0⦌) Z)).app d).app
        (op ⦋0⦌) x) := by
  set y := ((vertexNatTrans ((coherentNatIso F Y).hom.app (op ⦋0⦌) Z)).app d).app (op ⦋0⦌) x
  obtain ⟨c, hc⟩ := ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit Y d)).bijective_mapπ₀.2
      (SSet.π₀.mk y)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have h := congrArg (SSet.mapπ₀ (cobarValue Y d)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, cobarValue_unit, cobarValue_vertexNatTrans] at h
  exact ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg _ h.symm).trans (SSet.mapπ₀_mk _ _))).trans hc

/-- The comparison of a symmetric monoidal Segal space with its cobar construction. -/
noncomputable def modelUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) :
    C ⟶ levelsOf (model C) :=
  Functor.currying.unitIso.hom.app C ≫
    Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))

/-- The comparison with the cobar construction is a levelwise weak equivalence. -/
theorem isWeakEquivalence_modelUnit (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (m : SegalGamma)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (((modelUnit C).app m).app K) :=
  (isWeakEquivalence_of_isIso _).comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, K)))

/-- The cobar construction on a symmetric monoidal complete Segal space is symmetric monoidal. -/
theorem isSymmetricMonoidal_model (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidal (levelsOf (model C)) :=
  (isSymmetricMonoidal_iff_of_levelwise (modelUnit C)
    (fun m k => (isTarget_of_isSymmetricMonoidalComplete hC).kan (m, k))
    (fun m k =>
      (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj
        (m, k))
    (isWeakEquivalence_modelUnit C)).1 hC.1

/-- The comparison with the cobar construction is an equivalence of homotopy categories. -/
theorem isEquivalence_hoCat_map_modelUnit (hC : IsSymmetricMonoidalComplete C) :
    (hoCat.map (n := 0) ((modelUnit C).app (1 : ℕ))).IsEquivalence :=
  HigherCat.Bridge.isEquivalence_hoCat_map_app hC.1 (isSymmetricMonoidal_model hC) _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun K => (isTarget_of_isSymmetricMonoidalComplete hC).kan (((1 : ℕ) : SegalGamma), K))
      (fun K =>
        (isInjectivelyFibrant_model (isTarget_of_isSymmetricMonoidalComplete hC)).kanComplex_obj
          (((1 : ℕ) : SegalGamma), K))
      (fun K => isWeakEquivalence_modelUnit C (1 : ℕ) K))

/-- An object is dualizable exactly when its image in the cobar construction has a right dual, for
any symmetric monoidal structure read off the cobar construction. -/
theorem isDualizable_iff_map_modelUnit (hC : IsSymmetricMonoidalComplete C)
    {x : (C.obj (1 : ℕ)).Obj} [MonoidalCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    [SymmetricCategory (hoCat ((levelsOf (model C)).obj (1 : ℕ)))]
    (h : InducedComparisons (n := 0) (levelsOf (model C))) :
    IsDualizable hC.1 x ↔
      Nonempty (HasRightDual ((hoCat.map ((modelUnit C).app (1 : ℕ))).obj (hoCat.mk x))) := by
  let _ := (hoSymmMonoidal hC.1).1
  let _ := (hoSymmMonoidal hC.1).2
  let Φ : hoCat (C.obj (1 : ℕ)) ⥤ hoCat ((levelsOf (model C)).obj (1 : ℕ)) :=
    hoCat.map ((modelUnit C).app (1 : ℕ))
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map
    (hoSymmMonoidal_nonempty_comparisons hC.1) hC.1 ⟨h⟩ (modelUnit C)
  have : Φ.Braided := b
  refine ⟨fun ⟨d⟩ => ?_, fun ⟨d⟩ => ?_⟩
  · have := d.exact
    let p := Functor.Monoidal.mapExactPairing Φ (hoCat.mk x) d.rightDual
    exact ⟨{ rightDual := Φ.obj d.rightDual, exact := p }⟩
  · have : Φ.IsEquivalence := isEquivalence_hoCat_map_modelUnit hC
    have : Φ.asEquivalence.functor.Braided := b
    have : HasRightDual (Φ.asEquivalence.functor.obj (hoCat.mk x)) := d
    exact ⟨hasRightDualOfEquivalence Φ.asEquivalence.toAdjunction (hoCat.mk x)⟩

/-- The positive object of a pairing goes to the first of the points of its map into the cobar
construction, up to isomorphism. -/
theorem nonempty_iso_pairingPoints (Z : (coherentNat dualBase (Functor.uncurry.obj C)) _⦋0⦌) :
    Nonempty ((hoCat.map ((modelUnit C).app (1 : ℕ))).obj
        (hoCat.mk (X := C.obj (1 : ℕ)) ((coherentNat.evalAt (G := Functor.uncurry.obj C)
          (Index.mk 1 0) dualBase.positive).app (op ⦋0⦌) Z)) ≅
      (hoCat.map ((levelsOf (model C)).map (SegalGamma.segalMorphism 2 0))).obj
        (hoCat.mk (X := (levelsOf (model C)).obj (2 : ℕ))
          (pairingPoints ((coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app _ Z)))) := by
  refine nonempty_hoCat_iso_of_π₀_mk_eq ((π₀_mk_vertexNatTrans Z dualBase.positive).trans
    (congrArg SSet.π₀.mk ?_))
  let φ := (coherentNatIso dualBase (Functor.uncurry.obj C)).hom.app (op ⦋0⦌) Z
  refine Eq.trans ?_ (congrArg (((model C).map (pointArrow 0)).app (op ⦋0⦌))
    (evalCorep_precomp_eq_vertexNatTrans dualBase.points φ)).symm
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((vertexNatTrans φ).naturality (pointArrow 0)) (op ⦋0⦌)) _)
  refine congrArg (((vertexNatTrans φ).app _).app (op ⦋0⦌)) ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app
    (dualBase.points.naturality (pointArrow 0)) (op ⦋0⦌)) (𝟙 (Index.mk 2 0))
  exact (congrArg ((dualBase.points.app _).app (op ⦋0⦌)) (Category.id_comp _).symm).trans e

end CobordismLow.DimensionOne
