import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.RestrictionCartesian
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.FamilyTransportAdjunction

/-!
# Restriction of scalars is right adjoint to base change

Along a map of semifree algebras the transport of modules is a symmetric monoidal functor, and on
single modules it has a right adjoint, which is restriction of scalars.

## Main results

* `DerivedGeometry.exists_transport_restriction`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An object of the modules over `S` is the vertex of a tuple over `S` with one position. -/
theorem exists_tupleVertex_eq_incl (S : {R : CommDGAlgCat.{u} k // IsSemifree R})
    (d : (moduleCategory S) _⦋0⦌) :
    ∃ Y : SemifreeTuple k, Y.alg = S ∧ Y.index.card = 1 ∧
      tupleVertex Y = (moduleCategoryIncl S).app _ d := by
  refine ⟨tupleOf ((moduleCategoryIncl S).app _ d), ?_, ?_,
    (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) _).symm⟩
  · have h : moduleCategoryIncl S ≫ moduleFamilyToAlgebra k = SSet.const (algebraVertex S) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d
    exact congrArg (fun v : (DGAlgebra k) _⦋0⦌ =>
      (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (semifreeAlgebras k).Obj from v).obj ⟨⟨0⟩⟩)
      (h'.trans (by simp [SimplexCategory.const_eq_id] : _ = algebraVertex S))
  · have h : moduleCategoryIncl S ≫ moduleFamilyToNFin k = SSet.const (NFin.pt 1) :=
      (Category.assoc _ _ _).trans (fibre_ι_comp _ _)
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d
    exact congrArg (fun v : ComposableArrows FinPtd.{u + 1} 0 => (v.obj 0).card)
      ((CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).symm.trans
        ((congrArg ((moduleFamilyToNFin k).app _)
          (CoherentNerve.eq_vertexOf_obj.{u} (C := (moduleTuples k).Obj) _).symm).trans
          (h'.trans (by simp [SimplexCategory.const_eq_id] : _ = NFin.pt 1))))

variable [Algebra ℚ k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)

/-- Every module over `S` is the target of a Cartesian quasi-isomorphism over `φ`. -/
theorem exists_cartesianEdge_moduleCategory (d : (moduleCategory S) _⦋0⦌) :
    ∃ e : (moduleFamily k) _⦋1⦌,
      (moduleFamilyToAlgebra k).app (op ⦋1⦌) e = (algebraEdge φ).edge ∧
      (moduleFamilyToNFin k).app (op ⦋1⦌) e = NFin.{u + 1}.σ 0 (NFin.pt 1) ∧
      (moduleFamily k).δ 0 e = (moduleCategoryIncl S).app _ d ∧
      SSet.IsCartesianEdge (moduleFamilyProj k) e ∧ IsQuasiIsoEdge e := by
  obtain ⟨Y, rfl, hc, hY⟩ := exists_tupleVertex_eq_incl S d
  obtain ⟨e, h₁, h₂, h₀, h₃, h₄⟩ := exists_cartesianEdge_restriction Y φ
  refine ⟨e, h₁, h₂.trans ?_, h₀.trans hY, h₃, h₄⟩
  rw [hc]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Along a map of semifree algebras the transport of modules is a symmetric monoidal functor
whose underlying functor is left adjoint to restriction of scalars. -/
theorem exists_transport_restriction :
    ∃ (F : (Mod (algebraVertex R) : SSet.{u + 1}) ⟶ Mod (algebraVertex S))
      (F₁ : moduleCategory R ⟶ moduleCategory S) (G : moduleCategory S ⟶ moduleCategory R),
      IsAssociatedFunctor (moduleFamilyToAlgebra k) (algebraEdge φ) F ∧
        IsSymMonFunctor (modProj (algebraVertex R)) (modProj (algebraVertex S)) F ∧
        F₁ ≫ (underlying (modProj (algebraVertex S))).ι =
          (underlying (modProj (algebraVertex R))).ι ≫ F ∧
        IsRestrictionOfScalars φ G ∧
        ∃ (hR : Quasicategory (moduleCategory R)) (hS : Quasicategory (moduleCategory S)),
          Nonempty (InfinityCat.Adjunction (C := ⟨moduleCategory R, hR⟩)
            (D := ⟨moduleCategory S, hS⟩) (InducedCategory.homMk F₁)
              (InducedCategory.homMk G)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (lift (moduleFamilyToAlgebra k) (moduleFamilyToNFin k)) :=
    innerFibration_moduleFamilyProj k
  obtain ⟨H, F, h₁, h₂, h₀, hF, hc⟩ :=
    (isCoCartesianFibration_moduleFamilyProj k).exists_fibre_transport (algebraEdge φ)
  obtain ⟨hFa, hFm⟩ := IsCoCartesianFibration.isAssociatedFunctor_isSymMonFunctor_of_transport
    (isCoCartesianFibration_moduleFamilyProj k) h₁ h₂ h₀ hF hc
  have hF₁ : ((underlying (modProj (algebraVertex R))).ι ≫ F) ≫ modProj (algebraVertex S) =
      SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hFm.1).trans (fibre_ι_comp _ _))
  choose q hq₁ hq₂ hq₀ hq hqi using exists_cartesianEdge_moduleCategory φ (S := S)
  obtain ⟨G, h, hadj, hh₁, hh₂, hh₀, hh₁', hhd⟩ := exists_adjunction_of_fibre_transport
    (b := NFin.pt 1) h₁ h₂ h₀ hF hc
    (Subcomplex.lift ((underlying (modProj (algebraVertex R))).ι ≫ F)
      (range_le_fibre _ _ _ hF₁)) (Subcomplex.lift_ι _ _)
    (quasicategory_moduleCategory R) (quasicategory_moduleCategory S) q hq₁ hq₂ hq₀ hq
  exact ⟨F, _, G, hFa, hFm, Subcomplex.lift_ι _ _,
    ⟨h, hh₁, hh₂, hh₀, hh₁', fun x => (congrArg IsQuasiIsoEdge (hhd x)).mpr (hqi x)⟩,
    quasicategory_moduleCategory R, quasicategory_moduleCategory S, hadj⟩

end DerivedGeometry
