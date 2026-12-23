import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Frames
import Canon.Lemmas.DerivedGeometry.DG.LevelZeroHomology
import Canon.Lemmas.LanglandsStatement.Whittaker.ExponentialLaws

/-!
# The maps of lines given by paths of exponentials

The end of a path of exponentials is a unit in homology, so it gives a coCartesian edge of modules.
On generators this edge multiplies by the exponential of the displacement.

## Main definitions and results

* `LanglandsStatement.CyclePoint.isCoCartesianEdge_path`.
* `LanglandsStatement.CyclePoint.generatorOf h`, with `isFrame_generatorOf` and
  `pushClass_generatorOf`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.CyclePoint

variable {k : Type u} [CommRing k]

/-- A matrix with one entry is invertible when the entry is. -/
theorem isUnit_of_entry {R : Type u} [CommRing R] {r : R} (h : IsUnit r) :
    IsUnit (Matrix.of fun (_ _ : PUnit.{u + 1}) => r) := by
  rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]

/-- The line over the algebra of a point. -/
abbrev linePair (X : CyclePoint k) : SemifreePair k := ⟨X.alg, SemifreeModule.unit X.alg.1.obj⟩

/-- Its generator. -/
def generator (X : CyclePoint k) : (linePair X).module.toDGModule.cycles 0 :=
  ⟨((SemifreeModule.unit X.alg.1.obj).gen PUnit.unit).val, SemifreeModule.gen_mem _ _,
    SemifreeModule.d_gen _ _⟩

/-- The generator is a frame. -/
theorem isFrame_generator (X : CyclePoint k) :
    IsFrame (R := X.alg.1) (linePair X).module.toDGModule (generator X) := by
  refine (isFrame_iff_quasiIsomorphisms_cycleLift _).2 ?_
  have h : cycleLift (generator X) = 𝟙 (SemifreeModule.unit X.alg.1.obj).toDGModule :=
    SemifreeModule.hom_ext _ fun _ => (cycleLift_single _ 1).trans (one_smul _ _)
  exact h ▸ fun _ => ⟨fun z hz => ⟨z, hz, (sub_self z).symm ▸ zero_mem _⟩, fun _ _ h => h⟩

/-- The generator of a pair which is the line of a point. -/
def generatorOf {X : CyclePoint k} {P : SemifreePair k} (h : linePair X = P) :
    P.module.toDGModule.cycles 0 :=
  h ▸ generator X

/-- The cycle of a pair which is the line of a point. -/
def cycleOf {X : CyclePoint k} {P : SemifreePair k} (h : linePair X = P) : zeroCycles P.alg.1 :=
  h ▸ X.cycle

/-- The cycle of a pair over the algebra of a point is that of the point. -/
theorem cycleOf_mk (X : CyclePoint k) {M : SemifreeModule X.alg.1.obj}
    (h : linePair X = ⟨X.alg, M⟩) : cycleOf h = X.cycle := by
  obtain ⟨A, x⟩ := X
  cases h
  rfl

/-- The generator of a line is a frame. -/
theorem isFrame_generatorOf {X : CyclePoint k} {P : SemifreePair k} (h : linePair X = P) :
    IsFrame (R := P.alg.1) P.module.toDGModule (generatorOf h) := by
  subst h
  exact isFrame_generator X

variable [Algebra ℚ k]

/-- The exponential of a nilpotent is a unit. -/
theorem isUnit_nilpotentExp {R : Type u} [CommRing R] [Algebra k R] {a : R} (ha : IsNilpotent a) :
    IsUnit (nilpotentExp (k := k) a) :=
  let : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  IsUnit.of_mul_eq_one (nilpotentExp (k := k) (-a))
    ((IsNilpotent.exp_add_of_commute (Commute.all a (-a)) ha ha.neg).symm.trans
      ((congrArg _ (add_neg_cancel a)).trans IsNilpotent.exp_zero))

/-- The matrix of a path in homology. -/
theorem classMatrix_frameSimplex {X Y : CyclePoint k} (p : (paths X Y) _⦋0⦌) :
    Frame.classMatrix (R := X.alg) (S := Y.alg) (frameSimplex p) = fun _ _ =>
      nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology _ (shift X Y p.1.1)) := by
  refine (congrArg (fun M => Matrix.map M _) (simplexMatrix_frameSimplex p)).trans ?_
  exact funext fun _ => funext fun _ => p.2.toZeroHomology_value

/-- The edges of lines of paths are coCartesian. -/
theorem isCoCartesianEdge_path
    (x : (SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}).app _ x) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : ForgetEnrichment SSet.{u} (CyclePoint k)) (f : X ⟶ Y),
      (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = x :=
    ⟨_, _, _, (eq_ofOrderFunctor_mk₁ x).symm⟩
  refine (congrArg (fun z => IsCoCartesianEdge (moduleFamilyProj k)
    ((Frame.toFamily k PUnit.{u + 1}).app _ z)) (Frame.mapOfEnriched_edge (toFrames k) f)).mpr ?_
  refine (Frame.isCoCartesianEdge_toFamily_iff _).2 ?_
  have h : homEquiv' _ _ ((underlying (toFrames k)).map f) =
      frameSimplex (X := ForgetEnrichment.to SSet.{u} X) (Y := ForgetEnrichment.to SSet.{u} Y)
        (homEquiv' X Y f) :=
    (congrArg (homEquiv' _ _) (underlying_map (toFrames k) f)).trans (Equiv.apply_symm_apply _ _)
  rw [h]
  exact (congrArg IsUnit (classMatrix_frameSimplex _)).mpr
    (isUnit_of_entry (isUnit_nilpotentExp ⟨_, (homEquiv' X Y f).2.pow_eq_zero⟩))

/-- A map of lines that is the end of a path takes the generator to its multiple by the exponential
of the displacement. -/
theorem pushClass_generator {X Y : CyclePoint k} (p : (paths X Y) _⦋0⦌)
    (g : linePair X ⟶ linePair Y)
    (hg : (tupleExtension (SemifreePair.tupleHom g) (op ⦋0⦌) :
        (frameTuple PUnit.{u + 1} X.alg).level (op ⦋0⦌) ⟶
          (frameTuple PUnit.{u + 1} Y.alg).level (op ⦋0⦌)) =
      (frameSimplex p).1.app (op ⦋0⦌) (𝟙 _)) :
    IsNilpotent (CommDGAlgCat.toZeroHomology Y.alg.1
        (zeroCyclesMap (SemifreePair.algMap g) X.cycle - Y.cycle)) ∧
      SemifreePair.pushClass g (QuotientAddGroup.mk (generator X)) =
        nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology Y.alg.1
            (zeroCyclesMap (SemifreePair.algMap g) X.cycle - Y.cycle)) •
          (QuotientAddGroup.mk (generator Y) : (linePair Y).module.toDGModule.homology 0) := by
  obtain ⟨r, hr, hz⟩ := exists_eq_single_of_mem (pushCycle g (generator X)).2.1
  have hdr : Y.alg.1.obj.d r = 0 := by
    refine Finsupp.single_eq_zero.1 ((extendD_unit_single r).symm.trans ?_)
    exact hz ▸ (pushCycle g (generator X)).2.2
  let c : zeroCycles Y.alg.1 := ⟨r, hr, hdr⟩
  have hA : SemifreePair.algMap g ≫ constants Y.alg.1 (op ⦋0⦌) =
      mapsUnderFormsEquiv X.alg.1 Y.alg.1 (op ⦋0⦌) p.1.1 := by
    have h₁ : component p.1.1 = formsMap (SemifreePair.algMap g) (op ⦋0⦌) := by
      refine Eq.trans ?_ (tupleExtension_algHom (SemifreePair.tupleHom g) (op ⦋0⦌))
      refine Eq.trans ?_ (congrArg ModuleTuple.Hom.algHom hg.symm)
      exact congrArg (fun ψ => ψ.app (op ⦋0⦌) (𝟙 _)) (algebraPart_frameSimplex p).symm
    refine (constIncl_formsMap (SemifreePair.algMap g) (op ⦋0⦌)).symm.trans ?_
    exact congrArg (constants X.alg.1 (op ⦋0⦌) ≫ ·) h₁.symm
  have hs : shift X Y p.1.1 = zeroCyclesMap (constants Y.alg.1 (op ⦋0⦌))
      (zeroCyclesMap (SemifreePair.algMap g) X.cycle - Y.cycle) := by
    refine Eq.trans ?_ (map_sub _ _ _).symm
    refine congrArg (· - _) ?_
    exact (congrArg (fun φ => zeroCyclesMap φ X.cycle) hA).symm
  have hc : zeroCyclesMap (constants Y.alg.1 (op ⦋0⦌)) c = p.2.value := by
    let G : (frameTuple PUnit.{u + 1} X.alg).level (op ⦋0⦌) ⟶
      (frameTuple PUnit.{u + 1} Y.alg).level (op ⦋0⦌) :=
        tupleExtension (SemifreePair.tupleHom g) (op ⦋0⦌)
    have hG : G.indexHom = 𝟙 _ := tupleExtension_indexHom _ _
    have h₁ : Frame.matrix G hG PUnit.unit PUnit.unit = p.2.value :=
      (congrFun₂ (Frame.matrix_congr G hG hg ((frameSimplex p).2.2 _ _)) _ _).trans
        (congrFun₂ (simplexMatrix_frameSimplex p) _ _)
    refine Eq.trans (Subtype.ext ?_) h₁
    have h₂ := SemifreePair.coe_onDegree_tupleExtension g (op ⦋0⦌) (0 : Fin 1)
      (Frame.fibre_eq G hG) (generator X).2.1
    have h₃ : ((frameTuple PUnit.{u + 1} X.alg).levelGen (op ⦋0⦌) (0 : Fin 1) PUnit.unit).1 =
        (SemifreeModule.unit X.alg.1.obj).toBaseChange ((constIncl X.alg.1).app (op ⦋0⦌)).hom
          (generator X).1 :=
      (congrArg (Finsupp.single PUnit.unit)
        (map_one ((constIncl X.alg.1).app (op ⦋0⦌)).hom.toAlgHom).symm).trans
          (Finsupp.mapRange_single (hf := map_zero _)).symm
    have h₄ : (Frame.image G hG PUnit.unit).1 =
        (SemifreeModule.unit Y.alg.1.obj).toBaseChange ((constIncl Y.alg.1).app (op ⦋0⦌)).hom
          (pushCycle g (generator X)).1 :=
      (congrArg (fun u => (ModuleTuple.onDegree G (Frame.fibre_eq G hG) 0 u).1)
        (Subtype.ext h₃)).trans h₂
    refine Eq.trans ?_ (congrArg (fun u : PUnit.{u + 1} →₀ _ => u PUnit.unit) h₄).symm
    refine Eq.trans ?_ (Finsupp.mapRange_apply (hf := map_zero _)).symm
    refine congrArg ((constIncl Y.alg.1).app (op ⦋0⦌)).hom.toAlgHom ?_
    exact ((congrArg (fun u : PUnit.{u + 1} →₀ _ => u PUnit.unit) hz).trans
      Finsupp.single_eq_same).symm
  have hn : IsNilpotent (CommDGAlgCat.toZeroHomology Y.alg.1
      (zeroCyclesMap (SemifreePair.algMap g) X.cycle - Y.cycle)) := by
    refine (IsNilpotent.map_iff (zeroHomologyMap_constIncl_bijective Y.alg.1).1).1 ?_
    exact (congrArg (fun x => IsNilpotent (CommDGAlgCat.toZeroHomology _ x)) hs).mp
      ⟨_, p.2.pow_eq_zero⟩
  have he : CommDGAlgCat.toZeroHomology Y.alg.1 c = nilpotentExp (k := k)
      (CommDGAlgCat.toZeroHomology Y.alg.1
        (zeroCyclesMap (SemifreePair.algMap g) X.cycle - Y.cycle)) := by
    refine (zeroHomologyMap_constIncl_bijective Y.alg.1).1 ?_
    refine Eq.trans ?_ (map_nilpotentExp _ hn).symm
    refine (congrArg (CommDGAlgCat.toZeroHomology _) hc).trans (p.2.toZeroHomology_value.trans ?_)
    exact congrArg (fun x => nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology _ x)) hs
  refine ⟨hn, ?_⟩
  rw [SemifreePair.pushClass_mk, ← he]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (hz.trans ?_))
  exact ((Finsupp.smul_single _ _ _).trans (congrArg _ (mul_one r))).symm

/-- A map of pairs whose edge is that of a path takes the generator to its multiple by the
exponential of the displacement. -/
theorem pushClass_generatorOf {P Q : SemifreePair k} (g : P ⟶ Q)
    (T : (SimplicialNerve (ForgetEnrichment SSet.{u} (CyclePoint k))) _⦋1⦌)
    (hT : SemifreePair.edge g =
      (mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}).app _ T)
    {X Y : CyclePoint k} (hX : T.obj ⟨⟨0⟩⟩ = X) (hY : T.obj ⟨⟨1⟩⟩ = Y) (hP : linePair X = P)
    (hQ : linePair Y = Q) :
    IsNilpotent (CommDGAlgCat.toZeroHomology Q.alg.1
        (zeroCyclesMap (SemifreePair.algMap g) (cycleOf hP) - cycleOf hQ)) ∧
      SemifreePair.pushClass g (QuotientAddGroup.mk (generatorOf hP)) =
        nilpotentExp (k := k) (CommDGAlgCat.toZeroHomology Q.alg.1
            (zeroCyclesMap (SemifreePair.algMap g) (cycleOf hP) - cycleOf hQ)) •
          (QuotientAddGroup.mk (generatorOf hQ) : Q.module.toDGModule.homology 0) := by
  subst hP hQ hX hY
  refine pushClass_generator ((T.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌)
    (homEquiv' _ _ (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))) g ?_
  refine (SemifreePair.moduleEdgeMap_edge g).symm.trans
    (eq_of_heq ((congr_arg_heq moduleEdgeMap hT).trans (heq_of_eq ?_)))
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (moduleTuples k).Obj := (mapOfEnriched (toFrames k) ≫ Frame.toFamily k PUnit.{u + 1}).app _ T
  refine (congrArg (fun f => f.1.app (op ⦋0⦌)) (underlying_map S
    (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))).trans ?_
  exact congrArg (((S.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _
    (edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))))).1.app (op ⦋0⦌))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))

end LanglandsStatement.CyclePoint
