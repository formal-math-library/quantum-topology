import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingKan
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.Segal.FamilySegal

/-!
# Edges of sheaves

A homotopy of families of tuples of modules over the dg points, over one edge of pointed finite sets
and made of coCartesian edges, is a coCartesian edge of tuples of sheaves.

## Main results

* `DerivedGeometry.Prestack.exists_coCartesian_edge`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- A homotopy of coCartesian edges is a coCartesian edge of sheaves. -/
theorem exists_coCartesian_edge {w t : (QCohTensor Y : SSet.{u + 1}) _⦋0⦌}
    (T : (dgPoints Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleFamily k) (c : SSet.Edge w.1.2 t.1.2)
    (hT : T ≫ moduleFamilyProj k =
      (dgPoints Y : SSet.{u + 1}) ◁ yonedaEquiv.symm c.edge ≫ dgPoints.algebra Y ▷ NFin.{u + 1})
    (hw : ι₀ ≫ T = (homVertexEquiv _ _).symm w.1.1) (ht : ι₁ ≫ T = (homVertexEquiv _ _).symm t.1.1)
    (hc : ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
      (T.app _ ((dgPoints Y : SSet.{u + 1}).σ 0 y, yonedaEquiv (𝟙 Δ[1])))) :
    ∃ e : SSet.Edge w t,
      IsCoCartesianEdge (qcohProj Y) e.edge ∧ (qcohProj Y).app _ e.edge = c.edge := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let v (i : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  have ends (i : Fin 2) : lift (𝟙 _) (SSet.const (v i)) ≫ T =
      (homVertexEquiv _ _).symm (![w, t] i).1.1 := by
    fin_cases i
    · exact hw
    · exact ht
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := moduleFamilyProj k)
    (g := dgPoints.algebra Y ▷ NFin.{u + 1}) T (yonedaEquiv.symm c.edge) hT (fun e y => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp
        ((vertex_mem_fullSubcomplex_iff _).1 (![w, t] i).2.2 e)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (ends i).symm _) e).trans
        (congrArg (T.app _) (lift_id_const_app_one (v i) e)))
  have hv (i : Fin 2) : h.app _ (v i) = ![w, t] i := by
    refine Subtype.ext (Prod.ext ((homVertexEquiv _ _).symm.injective ?_) ?_)
    · exact (homVertexEquiv_symm_app_eq_lift_comp_uncurry (h ≫ (QCohTensor Y).ι ≫ fst _ _) _).trans
        ((congrArg (lift _ _ ≫ ·) h₁).trans (ends i))
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) (v i)).trans ?_
      fin_cases i
      · exact (yonedaEquiv_symm_app_zero _).trans c.src_eq
      · exact (yonedaEquiv_symm_app_one _).trans c.tgt_eq
  obtain ⟨e, rfl⟩ := yonedaEquiv.symm.surjective h
  refine ⟨⟨e, (yonedaEquiv_symm_app_zero e).symm.trans (hv 0),
    (yonedaEquiv_symm_app_one e).symm.trans (hv 1)⟩,
      (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj _ fun y => ?_, ?_⟩
  · refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mp (hc y)
    have h₃ := (uncurry_eq_familiesMap (yonedaEquiv.symm e)).symm.trans h₁
    refine (congrArg (fun φ : (dgPoints Y : SSet.{u + 1}) ⊗ Δ[1] ⟶ moduleFamily k =>
      φ.app (op ⦋1⦌) ((dgPoints Y : SSet.{u + 1}).σ 0 y, yonedaEquiv (𝟙 Δ[1]))) h₃).symm.trans ?_
    exact congrArg (fun z => (familiesMap (moduleFamilyProj k)
      (dgPoints.algebra Y ▷ NFin.{u + 1})).app (op ⦋1⦌) ((dgPoints Y : SSet.{u + 1}).σ 0 y, z))
        (yonedaEquiv_symm_app_id e)
  · refine (congrArg ((qcohProj Y).app _) (yonedaEquiv_symm_app_id e)).symm.trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) _).trans
      (yonedaEquiv_symm_app_id c.edge)

end DerivedGeometry.Prestack
