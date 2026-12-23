import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DGModule.CellQuotientExact
import Canon.Lemmas.DerivedGeometry.DGModule.CylinderQuotient
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomologyNerve
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.CompactTriangulated
import Canon.Lemmas.InfinityCat.Stable.ExactImage
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.StableIso
import Canon.Lemmas.SSet.FunctorComplexHo
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Homology of modules is exact on null pushout squares

A null pushout square of modules over a semifree algebra has, up to an isomorphism of cofibre
diagrams, the inclusion and the projection of a quotient by cells as upper and right edge.  So
homology in degree zero is exact at its upper right corner: it is a homological functor.

## Main results

* `DerivedGeometry.moduleHomologyHo R`: homology of degree zero on the homotopy category;
* `DerivedGeometry.exact_moduleHomologyHo`: its exactness;
* `DerivedGeometry.isHomological_moduleHomologyHo`: it is homological after any exact functor.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations
open CategoryTheory.Pretriangulated CategoryTheory.Limits
open SSet.Truncated (HomotopyCategory)

attribute [local instance 2000] Preorder.smallCategory

namespace DerivedGeometry

open DGModule (homCycles homCycleOfHom homologyMap cycleHomologyMap)

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

variable (R) in
/-- Homology of degree zero, on the homotopy category of modules. -/
noncomputable abbrev moduleHomologyHo :
    hoFunctor.obj (moduleCategory R) ⥤ ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1) :=
  homotopyLift (moduleHomology R)

/-- The edges of composable chain maps have exact homology exactly when the chain maps have. -/
theorem exactImage_chainMapEdge_iff {L K P : SemifreeModule R.1.obj}
    (a : L.toDGModule ⟶ K.toDGModule) (b : K.toDGModule ⟶ P.toDGModule) :
    ExactImage (C := moduleCategory R) (moduleHomologyHo R)
        (HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom a)).toTruncated)
        (HomotopyCategory.homMk (chainMapEdge (R := R) (homCycleOfHom b)).toTruncated) ↔
      Function.Exact (homologyMap a) (homologyMap b) := by
  obtain ⟨hL, hK, ha⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (homCycleOfHom a)).map (moduleHomology R))
    (moduleHomology_chainMapEdge (homCycleOfHom a))
  obtain ⟨hK', hP, hb⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (homCycleOfHom b)).map (moduleHomology R))
    (moduleHomology_chainMapEdge (homCycleOfHom b))
  exact exact_iff_of_eqToHom ha hb

/-- **Homology of degree zero is exact on null pushout squares of modules.** -/
theorem exact_moduleHomologyHo (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleCategory R)
    (hzero : IsZeroVertex (moduleCategory R) (z.app _ (unitSquareVertex 0 1)))
    (hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    ExactImage (C := moduleCategory R) (moduleHomologyHo R)
      (HomotopyCategory.homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated)
      (HomotopyCategory.homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated) := by
  have := quasicategory_moduleCategory R
  have hC := isStableCategory_moduleCategory R
  obtain ⟨L, hL⟩ := exists_eq_moduleObject (z.app _ (unitSquareVertex 0 0))
  obtain ⟨N, hN⟩ := exists_eq_moduleObject (z.app _ (unitSquareVertex 1 0))
  obtain ⟨c, hc⟩ := exists_chainMapEdge_eq (((unitSquareEdge 0 0 1 0).map z).ofEq hL hN)
  obtain ⟨f, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨K, P, i, q, hb, e, r, hq, hir, hr⟩ := SemifreeModule.exists_cylinder_quotient f
  obtain ⟨z₀, hz₀, hpo₀, -, htop, hright⟩ := exists_biCartesian_quotient
    (L := (L : (semifreeModules R).Obj)) (K := (K : (semifreeModules R).Obj))
    (P := (P : (semifreeModules R).Obj)) hq
  obtain ⟨D, hD, hDz⟩ := exists_cofibreDiagram_of_square hC z hzero hpo
  obtain ⟨D₀, hD₀, hDz₀⟩ := exists_cofibreDiagram_of_square hC (z₀ ≫ toModuleCategory R)
    (isZeroVertex_app_iso (moduleNerveIso R) hz₀) ((isPushoutSquare_comp_iso_iff _ _).2 hpo₀)
  have h₀ : ExactImage (C := moduleCategory R) (moduleHomologyHo R)
      (HomotopyCategory.homMk
        ((unitSquareEdge 0 0 1 0).map (z₀ ≫ toModuleCategory R)).toTruncated)
      (HomotopyCategory.homMk
        ((unitSquareEdge 1 0 1 1).map (z₀ ≫ toModuleCategory R)).toTruncated) :=
    exactImage_of_edge_eq _
      ((toModuleCategory_edge i).symm.trans
        (congrArg ((toModuleCategory R).app _) (SSet.yonedaEquiv.symm.injective htop).symm))
      ((toModuleCategory_edge q).symm.trans
        (congrArg ((toModuleCategory R).app _) (SSet.yonedaEquiv.symm.injective hright).symm))
      ((exactImage_chainMapEdge_iff i q).2 (exact_homologyMap_cellQuotient hq))
  obtain ⟨b, hb'⟩ := CoherentNerve.exists_invertibleEdge_edgeMap
    (C := (semifreeModules R).Obj) (g := moduleHom (M := (L : (semifreeModules R).Obj))
      (N := (K : (semifreeModules R).Obj)) i)
    (g' := moduleHom (M := (L : (semifreeModules R).Obj)) (N := (N : (semifreeModules R).Obj)) f)
    (s := 𝟙 _) (t := moduleHom r) ((moduleHom_comp i r).symm.trans ((congrArg moduleHom hir).trans (Category.id_comp _).symm))
    (CoherentNerve.invertsEdge_id _) (invertsEdge_moduleHom hr)
  obtain ⟨I⟩ := hb'
  let Φ := (ihom (Δ[1] : SSet.{u + 1})).map (toModuleCategory R)
  have hΦ : ∀ (M M' : (semifreeModules R).Obj) (g : M ⟶ M'),
      Φ.app _ (homVertexEquiv _ _ (CoherentNerve.edgeMap g)) =
        homVertexEquiv _ _ (CoherentNerve.edgeMap g ≫ toModuleCategory R) :=
    fun _ _ g => ihom_map_app_diagramVertex (CoherentNerve.edgeMap g) (toModuleCategory R)
  have htop₀ : Φ.app _ (homVertexEquiv _ _ (CoherentNerve.edgeMap (moduleHom i))) =
      (firstArrow _).app _ (cofibreDiagramVertex hD₀) := by
    refine (hΦ _ _ _).trans (Eq.trans (congrArg _ ?_) (firstArrow_cofibreDiagramVertex hD₀ hDz₀).symm)
    exact (congrArg (· ≫ toModuleCategory R) htop.symm).trans (SSet.yonedaEquiv_symm_comp _ _)
  have htop₁ : Φ.app _ (homVertexEquiv _ _ (CoherentNerve.edgeMap (moduleHom f))) =
      (firstArrow _).app _ (cofibreDiagramVertex hD) := by
    refine (hΦ _ _ _).trans (Eq.trans (congrArg _ ?_) (firstArrow_cofibreDiagramVertex hD hDz).symm)
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
    exact (toModuleCategory_edge f).trans (congrArg Edge.edge hc).symm
  obtain ⟨e₀, e₁, e₂, w₁, w₂⟩ := exists_cornerIso_of_firstArrow_iso hC
    (cofibreDiagramVertex hD₀) (cofibreDiagramVertex hD) ((b.map Φ).ofEq htop₀ htop₁)
    ⟨(I.map Φ).ofEq rfl⟩
  exact (exactImage_cornerHom_iff _ hD hDz).1
    (((exactImage_cornerHom_iff _ hD₀ hDz₀).2 h₀).of_iso _ e₀ e₁ e₂ w₁ w₂)

/-- Zero modules have no homology. -/
theorem subsingleton_moduleHomologyHo_of_isZeroVertex {v : (moduleCategory R) _⦋0⦌}
    (hv : IsZeroVertex (moduleCategory R) v) :
    Subsingleton ((moduleHomologyHo R).obj (hoObj v)) := by
  let Z : SemifreeModule R.1.obj :=
    SemifreeModule.sigma fun j : PEmpty.{u + 1} => (j.elim : SemifreeModule R.1.obj)
  have hZ : IsEmpty Z.basis := ⟨fun x => (x : Σ _ : PEmpty.{u + 1}, _).1.elim⟩
  have hz : IsZeroVertex (moduleCategory R) (moduleObject R Z) := toModuleCategory_vertexOf Z ▸
    isZeroVertex_app_iso (moduleNerveIso R)
      (isZeroVertex_of_isEmpty (Z := (Z : (semifreeModules R).Obj)) _ rfl)
  obtain ⟨h₀, -, -⟩ := exists_homEquiv_eq
    ((chainMapEdge (R := R) (homCycleOfHom (𝟙 Z.toDGModule))).map (moduleHomology R))
    (moduleHomology_chainMapEdge (homCycleOfHom (𝟙 Z.toDGModule)))
  have : Subsingleton Z.toDGModule.carrier := ⟨fun x y => Finsupp.ext fun b => hZ.elim b⟩
  have : Subsingleton ((moduleHomologyHo R).obj (hoObj (moduleObject R Z))) :=
    (eqToIso h₀).toLinearEquiv.toEquiv.subsingleton_congr.2 ⟨fun x y => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      exact congrArg QuotientAddGroup.mk (Subtype.ext (Subsingleton.elim _ _))⟩
  have := quasicategory_moduleCategory R
  obtain ⟨e⟩ := nonempty_iso_of_isZeroVertex hv hz
  exact ((moduleHomologyHo R).mapIso e).toLinearEquiv.toEquiv.subsingleton

variable {C : SSet.{u + 1}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
  [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]
  {φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ))}

/-- **Degree zero homology is homological** after a functor to modules that keeps zero objects
and pushout squares. -/
theorem isHomological_moduleHomologyHo
    (hdist : ∀ T : Triangle (hoFunctor.obj C), T ∈ distTriang (hoFunctor.obj C) ↔
      IsCofiberTriangle φ T)
    (G : C ⟶ moduleCategory R) (hG : PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) G)
    (hG₀ : ∀ v, IsZeroVertex C v → IsZeroVertex (moduleCategory R) (G.app _ v))
    (hzero : ∃ z, IsZeroVertex C z) :
    (((hoFunctor.map G).toFunctor ⋙ moduleHomologyHo R) ⋙
      forget₂ (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) AddCommGrpCat.{u}).IsHomological := by
  have := quasicategory_moduleCategory R
  let F := ((hoFunctor.map G).toFunctor ⋙ moduleHomologyHo R) ⋙
    forget₂ (ModuleCat.{u} (CommDGAlgCat.zeroHomology R.1)) AddCommGrpCat.{u}
  obtain ⟨o, ho⟩ := hzero
  have : Subsingleton (F.obj (hoObj o)) :=
    subsingleton_moduleHomologyHo_of_isZeroVertex (hG₀ o ho)
  have : F.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_map_zero_object
    (F.mapIso (isZero_hoObj_of_isZeroVertex ho).isoZero.symm ≪≫
      (AddCommGrpCat.isZero_of_subsingleton _).isoZero)
  refine Functor.IsHomological.mk' _ fun T hT => ?_
  obtain ⟨D, hD, ⟨i⟩⟩ := (hdist T).1 hT
  refine ⟨hD.triangle φ, i, (ShortComplex.ab_exact_iff_function_exact _).2 ?_⟩
  let z := cofiberShapeSquare D 2 ≫ G
  have hpo : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
    have h := hD.isPushout_left
    rw [IsPushoutDiagram, isPushoutSquare_iff_isColimitCocone] at h
    rw [isPushoutSquare_iff_isColimitCocone]
    have := hG _ _ h
    rwa [Category.assoc] at this
  have h₀₁ : IsZeroVertex (moduleCategory R) (z.app _ (unitSquareVertex 0 1)) := by
    refine hG₀ _ ((congrArg (IsZeroVertex C) ?_).mpr hD.isZero_lower)
    exact congrArg (D.app _) (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  have h := exactImage_of_edge_eq (moduleHomologyHo R)
    (e' := ((cofiberShapeEdge 0 0 1 0).map D).map G) (f' := ((cofiberShapeEdge 1 0 1 1).map D).map G)
    (congrArg (G.app _) (congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))))
    (congrArg (G.app _) (congrArg (D.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))))
    (exact_moduleHomologyHo z h₀₁ hpo)
  exact h

end DerivedGeometry
