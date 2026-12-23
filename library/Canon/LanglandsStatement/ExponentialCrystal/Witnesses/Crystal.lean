import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Generators
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.LiftedPoints
import Canon.Lemmas.DerivedGeometry.StructureSheaf

/-!
# The exponential crystal

Over a ring containing `ℚ`, lifts of the dg points of the de Rham prestack of the line and paths of
exponentials of their displacements give lines at the points and coCartesian maps of these: the
exponential crystal.

## Main definitions and results

* `LanglandsStatement.exponentialCrystal k`: the crystal.
* `LanglandsStatement.isExponentialDModule_exponentialCrystal`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.CyclePoint

variable {k : Type u} [CommRing k]

variable (k) in
/-- The maps of algebras of the maps of lines and of the paths agree. -/
theorem mapOfEnriched_toFrames_toAlgebras :
    mapOfEnriched (toFrames k) ≫ mapOfEnriched (Frame.toAlgebras k PUnit.{u + 1}) =
      mapOfEnriched (forgetPaths k) ≫ mapOfEnriched (nilpotentMaps k).inclusion := by
  ext d T
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    (ForgetEnrichment SSet.{u} (CyclePoint k)) := T
  exact functor_ext_values (fun _ => rfl) fun a b e s => Subtype.ext
    (algebraPart_frameSimplex (X := ForgetEnrichment.to SSet.{u} (S.obj ⟨a⟩))
      (Y := ForgetEnrichment.to SSet.{u} (S.obj ⟨b⟩)) ((S.map ⟨a⟩ ⟨b⟩).app e s))

variable [Algebra ℚ k]

variable (k) in
/-- The dg points of the de Rham prestack of the line lift to simplices of paths. -/
theorem exists_pathPoints :
    ∃ s : Points k ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k)),
      s ≫ mapOfEnriched (toFrames k) ≫ mapOfEnriched (Frame.toAlgebras k PUnit.{u + 1}) =
          Prestack.dgPoints.algebra _ ∧
        ∀ y, (s.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩ = lift y := by
  obtain ⟨F, hF, hl⟩ := exists_liftedPoints k
  have h := rlp_monomorphisms_mapOfEnriched (forgetPaths k) (fun X => ⟨X, rfl⟩) rlp_forget
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Points k).Subcomplex).ι
      (mapOfEnriched (forgetPaths k)) F := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have : sq.HasLift := (h _ (inferInstanceAs (Mono _))).sq_hasLift sq
  refine ⟨sq.lift, ?_, fun y => Eq.trans ?_ (hl y)⟩
  · rw [mapOfEnriched_toFrames_toAlgebras, sq.fac_right_assoc, hF]
  · exact congrArg (fun φ : Points k ⟶ SimplicialNerve (nilpotentMaps k).Obj =>
      (φ.app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩) sq.fac_right

variable (k) in
/-- The dg points of the de Rham prestack of the line, as simplices of paths. -/
def pathPoints : Points k ⟶ SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k)) :=
  (exists_pathPoints k).choose

theorem pathPoints_obj (y : (Points k) _⦋0⦌) :
    ((pathPoints k).app (op ⦋0⦌) y).obj ⟨⟨0⟩⟩ = lift y :=
  (exists_pathPoints k).choose_spec.2 y

variable (k) in
/-- The lines of the exponential crystal. -/
def lines : Points k ⟶ moduleFamily k :=
  pathPoints k ≫ mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}

variable (k) in
theorem lines_mem :
    ((homVertexEquiv _ _ (lines k), NFin.pt.{u + 1} 1) :
      ((ihom (Points k)).obj (moduleFamily k) ⊗ NFin.{u + 1}) _⦋0⦌) ∈
        (Prestack.QCohTensor (ClassicalPrestack.affineLine k).deRham).obj (op ⦋0⦌) :=
  Prestack.vertex_mem_QCohTensor _ _ _ (exists_pathPoints k).choose_spec.1
    (by
      rw [lines, Category.assoc, Category.assoc, Frame.toFamily_toNFin, SSet.comp_const,
        SSet.comp_const])
    (fun _ => isCoCartesianEdge_path _)

variable (k) in
/-- The exponential crystal. -/
def _root_.LanglandsStatement.exponentialCrystal :
    (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌ :=
  ⟨⟨_, lines_mem k⟩, (vertex_mem_fibre_iff _ _ _).2 rfl⟩

variable (k) in
theorem sectionMap_exponentialCrystal : Prestack.sectionMap _ (exponentialCrystal k) = lines k :=
  (homVertexEquiv _ _).symm_apply_apply _

/-- The line over a point is the value of the crystal. -/
theorem linePair_lift (p : (semifreeClasses k).Elements) :
    linePair (lift ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p))) =
      classesPair (exponentialCrystal k) p := by
  refine SemifreePair.eq_of_tuple_eq (Eq.trans ?_ (tupleOf_classesFamily (exponentialCrystal k) p))
  refine (congrArg (fun X : CyclePoint k => (linePair X).tuple) (pathPoints_obj _).symm).trans ?_
  exact congrArg (fun φ : Points k ⟶ moduleFamily k => tupleOf (φ.app (op ⦋0⦌)
    ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)))) (sectionMap_exponentialCrystal k).symm

/-- The ends of the edge of paths at a map of points. -/
theorem pathPoints_edge_obj {p q : (semifreeClasses k).Elements} (φ : p ⟶ q) :
    ((pathPoints k).app (op ⦋1⦌) ((linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))).obj ⟨⟨0⟩⟩ =
        lift ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm p)) ∧
      ((pathPoints k).app (op ⦋1⦌) ((linePoints k).app (op ⦋1⦌)
          (ComposableArrows.mk₁ φ))).obj ⟨⟨1⟩⟩ =
        lift ((linePoints k).app (op ⦋0⦌) (nerveEquiv.symm q)) := by
  let f := linePoints k ≫ pathPoints k
  constructor
  · refine Eq.trans ?_ (pathPoints_obj _)
    refine congrArg (fun T : (SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) _⦋0⦌ =>
      T.obj ⟨⟨0⟩⟩) ((SSet.δ_naturality_apply f 1 (ComposableArrows.mk₁ φ)).symm.trans ?_)
    exact congrArg (f.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine Eq.trans ?_ (pathPoints_obj _)
    refine congrArg (fun T : (SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) _⦋0⦌ =>
      T.obj ⟨⟨0⟩⟩) ((SSet.δ_naturality_apply f 0 (ComposableArrows.mk₁ φ)).symm.trans ?_)
    exact congrArg (f.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- The maps of the crystal multiply the generators by the exponential of the displacement. -/
theorem classesPush_generatorOf {p q : (semifreeClasses k).Elements} (φ : p ⟶ q) :
    IsNilpotent (CommDGAlgCat.toZeroHomology q.1.1 (zeroCyclesMap (underlyingAlgMap φ.val)
        (cycleOf (linePair_lift p)) - cycleOf (linePair_lift q))) ∧
      classesPush (exponentialCrystal k) φ (QuotientAddGroup.mk (generatorOf (linePair_lift p))) =
        nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology q.1.1
            (zeroCyclesMap (underlyingAlgMap φ.val) (cycleOf (linePair_lift p)) -
              cycleOf (linePair_lift q))) •
          (QuotientAddGroup.mk (generatorOf (linePair_lift q)) :
            (classesPair (exponentialCrystal k) q).module.toDGModule.homology 0) := by
  have h := pushClass_generatorOf (classesEdge (exponentialCrystal k) φ) _
    ((edge_classesEdge (exponentialCrystal k) φ).trans
      (congrArg (fun ψ : Points k ⟶ moduleFamily k =>
        ψ.app (op ⦋1⦌) ((linePoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
          (sectionMap_exponentialCrystal k)))
    (pathPoints_edge_obj φ).1 (pathPoints_edge_obj φ).2 (linePair_lift p) (linePair_lift q)
  have e := congrArg (fun ψ => zeroCyclesMap ψ (cycleOf (linePair_lift p)) -
    cycleOf (linePair_lift q)) (algMap_classesEdge (exponentialCrystal k) φ)
  exact ⟨(congrArg (fun x => IsNilpotent (CommDGAlgCat.toZeroHomology q.1.1 x)) e).mp h.1,
    h.2.trans (congrArg (fun x => nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology q.1.1 x) • _)
      e)⟩

variable (k) in
/-- **The exponential crystal exists.** -/
theorem _root_.LanglandsStatement.isExponentialDModule_exponentialCrystal :
    IsExponentialDModule (exponentialCrystal k) := by
  refine isExponentialDModule_of_relation (isFrame_generatorOf (linePair_lift (linePoint k)))
    fun A f₀ f₁ x F₀ F₁ _ _ => ?_
  have hl : cycleOf (linePair_lift (linePoint k)) = lineCycle k :=
    (cycleOf_mk _ _).trans (cycle_lift_universalPoint k)
  obtain ⟨h₀, e₀⟩ := classesPush_generatorOf F₀
  obtain ⟨h₁, e₁⟩ := classesPush_generatorOf F₁
  rw [hl] at h₀ h₁ e₀ e₁
  have h : IsNilpotent (CommDGAlgCat.toZeroHomology _
      (zeroCyclesMap (underlyingAlgMap F₁.val) (lineCycle k) -
        zeroCyclesMap (underlyingAlgMap F₀.val) (lineCycle k))) := by
    rw [← sub_sub_sub_cancel_right, map_sub]
    exact (Commute.all _ _).isNilpotent_sub h₁ h₀
  rw [e₁, e₀, smul_smul]
  refine congrArg (· • _) ?_
  let : Module ℚ ((RanContractible.resolution k).obj A).1.zeroHomology :=
    Module.compHom _ (algebraMap ℚ k)
  refine Eq.trans ?_ (IsNilpotent.exp_add_of_commute (Commute.all _ _) h h₀)
  rw [← map_add, sub_add_sub_cancel]

end LanglandsStatement.CyclePoint
