import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.TensorLaw

/-!
# Tensor products of pullbacks of the exponential crystal

The pullback of the exponential crystal along a map to the de Rham prestack of the line is the
tensor product of its pullbacks along two others when the point of the first is the sum of those of
the two others at every dg point.

## Main results

* `LanglandsStatement.isTensorOf_pullback_exponentialCrystal`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace InfinityCat

/-- CoCartesian edges over one map followed by ones over an identity. -/
theorem exists_comp_coCartesian {V : SSet.{u}} {p : V ⟶ NFin.{u}} (hp : InnerFibration p)
    {w x y : V _⦋0⦌} (e : Edge w x) (g : Edge x y) (he : IsCoCartesianEdge p e.edge)
    (hg : IsCoCartesianEdge p g.edge) (hgp : p.app _ g.edge = NFin.{u}.σ 0 (p.app _ x)) :
    ∃ f : Edge w y, IsCoCartesianEdge p f.edge ∧ p.app _ f.edge = p.app _ e.edge := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_triangle_over (q := p) e.edge g.edge
    (e.tgt_eq.trans g.src_eq.symm) (NFin.{u}.σ 1 (p.app _ e.edge))
    (δ_comp_σ_succ_apply (1 : Fin 2) _) (by
      refine Eq.trans ?_ hgp.symm
      refine (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_of_le NFin.{u} (i := (0 : Fin
        2))
        (j := (0 : Fin 1)) le_rfl) (p.app _ e.edge)).trans (congrArg (NFin.{u}.σ 0) ?_)
      exact (SSet.δ_naturality_apply p 0 e.edge).symm.trans (congrArg (p.app _) e.tgt_eq))
  refine ⟨Edge.mk (V.δ 1 σ) ?_ ?_, IsCoCartesianEdge.long_of_triangle hp σ (hσ₂.symm ▸ he)
    (hσ₀.symm ▸ hg), ?_⟩
  · exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ V (i := (1 : Fin 2))
      (j := (1 : Fin 2)) le_rfl) σ).symm.trans ((congrArg (fun b => V.δ 1 b) hσ₂).trans e.src_eq)
  · exact (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ V (i := (0 : Fin 2))
      (j := (0 : Fin 2)) le_rfl) σ).trans ((congrArg (fun b => V.δ 0 b) hσ₀).trans g.tgt_eq)
  · exact (SSet.δ_naturality_apply p 1 σ).trans ((congrArg (NFin.{u}.δ 1) hσp).trans
      (δ_comp_σ_self_apply (1 : Fin 2) _))

end InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

open CyclePoint PlanePoint in
/-- **The exponential crystal takes sums to tensor products.** -/
theorem isTensorOf_pullback_exponentialCrystal
    (c₁ c₂ c₃ : Z ⟶ (ClassicalPrestack.affineLine k).deRham)
    (H : ∀ (z : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) (X : PlanePoint k),
      (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.left.toClasses) =
          (Prestack.dgPointsMap c₁).app _ z →
      (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.right.toClasses) =
          (Prestack.dgPointsMap c₂).app _ z →
      (linePoints k).app (op ⦋0⦌) (nerveEquiv.symm X.sum.toClasses) =
          (Prestack.dgPointsMap c₃).app _ z) :
    IsTensorOf (Prestack.qcohProj Z)
      ![((Prestack.underlyingPullback c₁).app _ (exponentialCrystal k)).1,
        ((Prestack.underlyingPullback c₂).app _ (exponentialCrystal k)).1]
      ((Prestack.underlyingPullback c₃).app _ (exponentialCrystal k)).1 := by
  let t (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) := Prestack.dgPointsMap c ≫ pathPoints k
  have hval (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) :
      (homVertexEquiv _ _).symm ((Prestack.underlyingPullback c).app _ (exponentialCrystal
        k)).1.1.1 =
        t c ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1} :=
    (congrArg (Prestack.dgPointsMap c ≫ ·) (sectionMap_exponentialCrystal k) :)
  have halg (c : Z ⟶ (ClassicalPrestack.affineLine k).deRham) :
      t c ≫ mapOfEnriched (CyclePoint.toAlgebras k) = Prestack.dgPoints.algebra Z := by
    have h : pathPoints k ≫ mapOfEnriched (CyclePoint.toAlgebras k) = Prestack.dgPoints.algebra _ :=
      (congrArg (pathPoints k ≫ ·) (mapOfEnriched_toFrames_toAlgebras k)).symm.trans
        (exists_pathPoints k).choose_spec.1
    exact (congrArg (Prestack.dgPointsMap c ≫ ·) h).trans (Prestack.dgPointsMap_algebra c)
  obtain ⟨s, hl, hr⟩ := exists_pair (t c₁) (t c₂) ((halg c₁).trans (halg c₂).symm)
  have hs : s ≫ mapOfEnriched ((toLeft k).comp SSet (CyclePoint.toAlgebras k)) =
      Prestack.dgPoints.algebra Z :=
    (congrArg (· ≫ mapOfEnriched (CyclePoint.toAlgebras k)) hl).trans (halg c₁)
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hp : IsCoCartesianFibration (Prestack.qcohProj Z) :=
    (isCoCartesianFibration_moduleFamilyProj k).isCoCartesianFibration_familiesProj
  have hc (x) : IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched (toLines (k := k) (FinPtd.fold.{u} 2))).app (op ⦋1⦌) x) :=
    (congrArg (fun F => IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched F).app (op ⦋1⦌) x)) toLines_fold).mpr
        (isCoCartesianEdge_path ((mapOfEnriched (toSum k)).app _ x))
  let r : (Prestack.QCohTensor Z : SSet.{u + 1}) _⦋0⦌ := ⟨_, lines_mem s hs (FinPtd.fold.{u} 2) hc⟩
  obtain ⟨e, he, hep⟩ := exists_edge_lines s hs (FinPtd.fold.{u} 2) (t := r)
    ((homVertexEquiv _ _).symm_apply_apply _) rfl
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_of_classes (s ≫ mapOfEnriched (toSum k)) (t c₃)
    (hs.trans (halg c₃).symm) (fun z => by
      let X : PlanePoint k := ForgetEnrichment.to SSet.{u} ((s.app (op ⦋0⦌) z).obj ⟨⟨0⟩⟩)
      have h₁ : X.left = lift ((Prestack.dgPointsMap c₁).app _ z) :=
        (congrArg (fun φ : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ SimplicialNerve
          (ForgetEnrichment SSet.{u} (CyclePoint k)) => (φ.app (op ⦋0⦌) z).obj ⟨⟨0⟩⟩) hl).trans
            (pathPoints_obj _)
      have h₂ : X.right = lift ((Prestack.dgPointsMap c₂).app _ z) :=
        (congrArg (fun φ : (Prestack.dgPoints Z : SSet.{u + 1}) ⟶ SimplicialNerve
          (ForgetEnrichment SSet.{u} (CyclePoint k)) => (φ.app (op ⦋0⦌) z).obj ⟨⟨0⟩⟩) hr).trans
            (pathPoints_obj _)
      have h₃ : ((t c₃).app (op ⦋0⦌) z).obj ⟨⟨0⟩⟩ = lift ((Prestack.dgPointsMap c₃).app _ z) :=
        pathPoints_obj _
      refine linePoints_injective ((H z X ?_ ?_).trans ?_)
      · rw [h₁]
        exact linePoints_lift _
      · rw [h₂]
        exact linePoints_lift _
      · exact ((congrArg (fun Y : CyclePoint k => (linePoints k).app (op ⦋0⦌)
          (nerveEquiv.symm Y.toClasses)) h₃).trans (linePoints_lift _)).symm)
  obtain ⟨g, hg, hgp⟩ := Prestack.exists_coCartesian_edge (w := r)
    (t := ((Prestack.underlyingPullback c₃).app _ (exponentialCrystal k)).1)
    (G ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1})
    (SSet.Edge.id (NFin.pt.{u + 1} 1)) (CartesianMonoidalCategory.hom_ext _ _ (by
      have h := congrArg (G ≫ ·) (mapOfEnriched_toFrames_toAlgebras k)
      exact h.trans (hG.trans (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) hs))) (by
      have h := congrArg ((G ≫ mapOfEnriched (toFrames k)) ≫ ·)
        (Frame.toFamily_toNFin (k := k) (ι := PUnit.{u + 1}))
      have h₁ : yonedaEquiv.symm (NFin.{u + 1}.σ 0 (NFin.pt.{u + 1} 1)) =
          (SSet.const (NFin.pt.{u + 1} 1) : Δ[1] ⟶ _) :=
        (Equiv.symm_apply_eq _).2 (yonedaEquiv_const_one _).symm
      exact h.trans (congrArg (CartesianMonoidalCategory.snd _ _ ≫ ·) h₁).symm)) (by
      have h : s ≫ mapOfEnriched (toLines (k := k) (FinPtd.fold.{u} 2)) =
          (s ≫ mapOfEnriched (toSum k)) ≫ mapOfEnriched (toFrames k) ≫
            Frame.toFamily k PUnit.{u + 1} :=
        congrArg (fun F => s ≫ mapOfEnriched F) toLines_fold
      refine Eq.trans ?_ (h.symm.trans ((homVertexEquiv _ _).symm_apply_apply _).symm)
      exact congrArg (· ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}) hG₀)
    ((congrArg (· ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}) hG₁).trans
      (hval c₃).symm) (fun z => isCoCartesianEdge_path _)
  obtain ⟨f, hf, hfp⟩ := exists_comp_coCartesian hp.1 e g he hg hgp
  refine ⟨pairSheaf s hs, fun i => ?_, f, hf, hfp.trans hep⟩
  fin_cases i
  · refine exists_edge_lines s hs (FinPtd.rho.{u} 2 0) ((hval c₁).trans (Eq.trans ?_
      (congrArg (fun F => s ≫ mapOfEnriched F) toLines_rho_zero).symm)) rfl
    exact congrArg (· ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}) hl.symm
  · refine exists_edge_lines s hs (FinPtd.rho.{u} 2 1) ((hval c₂).trans (Eq.trans ?_
      (congrArg (fun F => s ≫ mapOfEnriched F) toLines_rho_one).symm)) rfl
    exact congrArg (· ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}) hr.symm

end LanglandsStatement
