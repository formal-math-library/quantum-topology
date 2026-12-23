import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.InfinityCat.Conservative
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.InfinityCat.CoCartesianSectionsConservative
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Values of sections of modules at an initial vertex

For `g : K ⟶ DGAlgebra k` over a field of characteristic zero, the value at a strongly initial
vertex is an equivalence from the sections of modules with one position to the modules over the
algebra there.  The value at a vertex with edges to all vertices is conservative, and, when the
modules over each algebra are presentable, the sections have small colimits and the values
preserve them.

## Main results

* `DerivedGeometry.isEquivalence_moduleSectionsEval_of_isStronglyInitial`;
* `DerivedGeometry.isConservative_moduleSectionsEval`;
* `DerivedGeometry.isCocomplete_moduleSectionsUnderlying`;
* `DerivedGeometry.preservesColimitsOfShape_moduleSectionsEval`;
* `DerivedGeometry.moduleSectionsValueAt g a h`: the value, in the modules over a given algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {K : SSet.{u + 1}} (g : K ⟶ DGAlgebra k)

/-- **The value at a strongly initial vertex is an equivalence.** -/
theorem isEquivalence_moduleSectionsEval_of_isStronglyInitial {v : K _⦋0⦌}
    (hv : IsStronglyInitial v) : InfinityCat.IsEquivalence (moduleSectionsEval g v) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have hg : lift (SSet.const v) (𝟙 NFin.{u + 1}) ≫ g ▷ NFin.{u + 1} =
      lift (SSet.const (g.app _ v)) (𝟙 _) := by
    rw [lift_whiskerRight, SSet.const_comp]
  obtain ⟨e, heπ, het, her⟩ := hM.exists_evaluation_trivialFibration_of_isStronglyInitial hv
    (hg ▸ Prestack.isPullback_mod (g.app _ v))
  have hle : moduleSectionsUnderlying g =
      (underlying (modProj (g.app _ v))).preimage e := by
    change underlying (coCartesianSectionsProj (moduleFamilyProj k) (g ▷ NFin.{u + 1})) = _
    rw [show coCartesianSectionsProj (moduleFamilyProj k) (g ▷ NFin.{u + 1}) =
      e ≫ modProj (g.app _ v) from heπ.symm]
    rfl
  have hf := rlp_fibreComp her (modProj (g.app _ v)) (NFin.pt 1)
  have : IsIso (Subcomplex.homOfLE hle.le) := ⟨Subcomplex.homOfLE hle.ge, rfl, rfl⟩
  let f : (moduleSectionsUnderlying g : SSet.{u + 1}) ⟶
      (underlying (modProj (g.app _ v)) : SSet.{u + 1}) :=
    Subcomplex.homOfLE hle.le ≫ (underlying (modProj (g.app _ v))).fromPreimage e
  have hf' : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp f :=
    MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hf
  have heq : moduleSectionsEval g v = f := by
    rw [← cancel_mono ((underlying (modProj (g.app _ v))).ι ≫ (Mod (g.app _ v)).ι),
      moduleSectionsEval_ι]
    simp only [f, Category.assoc, Subcomplex.fromPreimage_ι_assoc]
    rw [het]
    rfl
  have : Quasicategory (underlying (modProj (g.app _ v)) : SSet.{u + 1}) := by
    obtain ⟨R, hR⟩ := exists_algebraVertex_eq (g.app _ v)
    rw [← hR]
    exact (isStableCategory_moduleCategory R).quasicategory
  have := quasicategory_of_trivialFibrations hf'
  rw [heq]
  exact isEquivalence_of_trivialFibration _ fun n =>
    hf' _ (MorphismProperty.monomorphisms.infer_property _)

/-- **The value at a vertex with edges to all vertices is conservative.** -/
theorem isConservative_moduleSectionsEval {a : K _⦋0⦌} (ha : ∀ b, Nonempty (Edge a b)) :
    IsConservative (moduleSectionsEval g a) := by
  intro x y e he
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have := hM.1
  have hp : IsCoCartesianFibration
      (coCartesianSectionsProj (moduleFamilyProj k) (g ▷ NFin.{u + 1})) :=
    hM.isCoCartesianFibration_familiesProj
  have := hp.1
  have hε : (coCartesianSectionsProj (moduleFamilyProj k) (g ▷ NFin.{u + 1})).app _ e.edge.1 =
      NFin.σ 0 (NFin.pt.{u + 1} 1) := by
    refine (congrArg (fun φ : (moduleSectionsUnderlying g : SSet.{u + 1}) ⟶ NFin.{u + 1} =>
      φ.app (op ⦋1⦌) e.edge) (fibre_ι_comp _ _)).trans ?_
    exact const_app_one _ _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have h₀ := (he.map (underlying (modProj (g.app _ a))).ι).map (Mod (g.app _ a)).ι
  have h₁ : (coCartesianSections (moduleFamilyProj k) (g ▷ NFin.{u + 1}) :
      SSet.{u + 1}).IsInvertibleEdge e.edge.1 := by
    refine isInvertibleEdge_coCartesianFamilies_of_eval ha
      (e.map (moduleSectionsUnderlying g).ι) hε ?_
    exact (isInvertibleEdge_iff_edge _).1 h₀
  exact isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (Straightening.isInvertibleEdge_fibre hp e.edge
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _) h₁))

variable (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
  ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

include hpres

/-- **Sections of modules have small colimits.** -/
theorem isCocomplete_moduleSectionsUnderlying :
    SSet.IsCocomplete.{u} (moduleSectionsUnderlying g : SSet.{u + 1}) := by
  intro L hL p
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM g
  have := (isStableCategory_moduleSectionsUnderlying g hpres).quasicategory
  obtain ⟨h, x, rfl, hh⟩ := HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections
    (L := L) (hM.of_isPullback isPullback_moduleOneProj) rfl
    (fun v => hasColimitsOfShape_moduleOne hpres v hL) fun f =>
      let ⟨G, hG, hGc, _⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
      ⟨G, hG, hGc L hL⟩) p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨c, hh.sset⟩

/-- **The values of sections of modules preserve small colimits.** -/
theorem preservesColimitsOfShape_moduleSectionsEval (a : K _⦋0⦌) {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) :
    PreservesColimitsOfShape L (moduleSectionsEval g a) :=
  fun _ _ hd => (isColimitCocone_moduleSections_iff g hpres hL hd.1).1 hd a

omit hpres

/-- The value at a vertex, in the modules over the algebra `v` there. -/
noncomputable def moduleSectionsValueAt (a : K _⦋0⦌) {v : (DGAlgebra k) _⦋0⦌}
    (h : g.app _ a = v) :
    (moduleSectionsUnderlying g : SSet.{u + 1}) ⟶ (underlying (modProj v) : SSet.{u + 1}) :=
  moduleSectionsEval g a ≫
    eqToHom (congrArg (fun w => (underlying (modProj w) : SSet.{u + 1})) h)

omit [CharZero k] in
/-- The value in the modules over the algebra there is that of the family. -/
theorem moduleSectionsValueAt_ι (a : K _⦋0⦌) {v : (DGAlgebra k) _⦋0⦌} (h : g.app _ a = v) :
    moduleSectionsValueAt g a h ≫ (underlying (modProj v)).ι ≫ (Mod v).ι =
      (moduleSectionsUnderlying g).ι ≫
        coCartesianSectionsEval (moduleFamilyProj k) (g ▷ NFin.{u + 1}) a := by
  subst h
  rw [moduleSectionsValueAt, eqToHom_refl, Category.comp_id, moduleSectionsEval_ι]

/-- At a strongly initial vertex the value is an equivalence. -/
theorem isEquivalence_moduleSectionsValueAt {a : K _⦋0⦌} (ha : IsStronglyInitial a)
    {v : (DGAlgebra k) _⦋0⦌} (h : g.app _ a = v) :
    InfinityCat.IsEquivalence (moduleSectionsValueAt g a h) := by
  subst h
  rw [moduleSectionsValueAt, eqToHom_refl, Category.comp_id]
  exact isEquivalence_moduleSectionsEval_of_isStronglyInitial g ha

/-- At a vertex with edges to all vertices the value is conservative. -/
theorem isConservative_moduleSectionsValueAt {a : K _⦋0⦌} (ha : ∀ b, Nonempty (Edge a b))
    {v : (DGAlgebra k) _⦋0⦌} (h : g.app _ a = v) :
    IsConservative (moduleSectionsValueAt g a h) := by
  subst h
  rw [moduleSectionsValueAt, eqToHom_refl, Category.comp_id]
  exact isConservative_moduleSectionsEval g ha

include hpres in
/-- The value preserves small colimits. -/
theorem preservesColimitsOfShape_moduleSectionsValueAt (a : K _⦋0⦌)
    {v : (DGAlgebra k) _⦋0⦌} (h : g.app _ a = v) {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) :
    PreservesColimitsOfShape L (moduleSectionsValueAt g a h) := by
  subst h
  rw [moduleSectionsValueAt, eqToHom_refl, Category.comp_id]
  exact preservesColimitsOfShape_moduleSectionsEval g hpres a hL

end DerivedGeometry
