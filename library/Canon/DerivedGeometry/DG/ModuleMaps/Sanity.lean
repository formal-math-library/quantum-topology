import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.DG.ModuleObjects.Sanity

/-!
# Tests for semifree modules and their chain maps in the modules

Every object of the modules is the object of exactly one semifree module, the algebra itself
giving the unit; an edge of a chain map extends it from the constants, determines it, and for the
identity is degenerate; edges compose as chain maps do.
-/

namespace DerivedGeometry.ModuleMapsSanity

universe u

open CategoryTheory Opposite Simplicial InfinityCat DGModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The tuple of the object of a module is that one module. -/
theorem tupleOf_moduleObject (P : SemifreeModule R.1.obj) :
    tupleOf ((moduleCategoryIncl R).app _ (moduleObject R P)) = ⟨R, FinPtd.of 1, fun _ => P⟩ :=
  rfl

/-- Different modules give different objects. -/
theorem moduleObject_injective : Function.Injective (moduleObject R) := fun P Q h => by
  have h' := (tupleOf_moduleObject P).symm.trans
    ((congrArg (fun x => tupleOf ((moduleCategoryIncl R).app (op ⦋0⦌) x)) h).trans
      (tupleOf_moduleObject Q))
  injection h' with _ _ h'
  exact congrFun h' 0

/-- The algebra itself gives the unit. -/
theorem moduleObject_unit :
    moduleObject R (SemifreeModule.unit R.1.obj) = unitObject R :=
  rfl

/-- Every object of the modules comes from a semifree module. -/
theorem exists_eq_moduleObject (x : (moduleCategory R) _⦋0⦌) :
    ∃ P, x = moduleObject R P := by
  obtain ⟨hA, hc⟩ := ModuleObjectsSanity.tupleOf_moduleCategory x
  have hx := ModuleObjectsSanity.tupleVertex_tupleOf ((moduleCategoryIncl R).app _ x)
  have key : ∀ X : SemifreeTuple k, X.alg = R → X.index.card = 1 →
      tupleVertex X = (moduleCategoryIncl R).app _ x → ∃ P, x = moduleObject R P := by
    rintro ⟨A, ⟨n⟩, M⟩ hA hn h
    subst hA
    obtain rfl : n = 1 := hn
    refine ⟨M 0, Subtype.ext (Subtype.ext (h.symm.trans ?_))⟩
    exact congrArg tupleVertex (congrArg (SemifreeTuple.mk A (FinPtd.of 1))
      (funext fun j : Fin 1 => congrArg M (Fin.fin_one_eq_zero j)))
  exact key _ hA hc hx

variable {P Q T : SemifreeModule R.1.obj}

/-- The cycle of the identity. -/
def idCycle (M : DGModule R.1.obj) : homCycles M M 0 :=
  ⟨AddMonoidHom.id M.carrier, ⟨fun hx => by rwa [add_zero], fun _ _ => by simp⟩, by
    change homD M M 0 (AddMonoidHom.id M.carrier) = 0
    ext x
    simp⟩

/-- The identity gives the identity map of tuples. -/
theorem chainMapHom_id (P : SemifreeModule R.1.obj) :
    chainMapHom (idCycle P.toDGModule) = 𝟙 _ :=
  Subtype.ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)

/-- The edge of the identity is degenerate. -/
theorem chainMapEdge_id (P : SemifreeModule R.1.obj) :
    (chainMapEdge (idCycle P.toDGModule)).edge =
      (moduleCategory R).σ 0 (moduleObject R P) := by
  refine Subtype.ext ?_
  show (constantForms R).app (op ⦋1⦌) (ComposableArrows.mk₁ (chainMapHom (idCycle P.toDGModule))) =
    (Mod (algebraVertex R) : SSet.{u + 1}).σ 0 (moduleObject R P).1
  rw [chainMapHom_id]
  have h : (ComposableArrows.mk₁ (𝟙 (⟨FinPtd.of 1, fun _ => P⟩ : SemifreeOperators R.1))) =
      (nerve (SemifreeOperators R.1)).σ 0 (ComposableArrows.mk₀ ⟨FinPtd.of 1, fun _ => P⟩) :=
    ComposableArrows.ext₁ rfl rfl ((((Category.id_comp _).trans (Category.comp_id _)).trans
      ((ComposableArrows.mk₀ _).map_id (0 : Fin 1))).symm)
  rw [h]
  refine (SSet.σ_naturality_apply (constantForms R) (n := 0) 0 _).trans ?_
  refine congrArg _ (Subtype.ext ?_)
  exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- On the constants the extension of a chain map is the chain map. -/
theorem constants_extension (g : homCycles P.toDGModule Q.toDGModule 0) (n : SimplexCategoryᵒᵖ)
    (x : ∀ _ : Fin 1, P.toDGModule.Homog) :
    (((⟨R, FinPtd.of 1, fun _ => P⟩ : SemifreeTuple k).constants n ≫
        ((constantFormsFunctor R).map (chainMapHom g)).1.app n).maps (0 : Fin 1)).toFun x =
      Q.toBaseChange ((constIncl R.1).app n).hom (g.1 (x 0).val) := by
  refine (congrArg (fun F => (ModuleTuple.Hom.maps F (0 : Fin 1)).toFun x)
    (constants_levelExtension (chainMapHom g) n)).trans ?_
  show ((Koszul.crossing _ _ _).negOnePow : ℤ) • _ = _
  rw [show Koszul.crossing (chainMapHom g).1.indexHom _ _ = 0 from Koszul.crossing_id_eq_zero _ _,
    Int.negOnePow_zero, Units.val_one, one_smul]
  rfl

/-- On the constants the edge of a chain map is the chain map. -/
theorem chainMapEdge_constants (g : homCycles P.toDGModule Q.toDGModule 0) :
    ∃ f : (show (moduleTuples k).Obj from (⟨R, FinPtd.of 1, fun _ => P⟩ : SemifreeTuple k)) ⟶
        (⟨R, FinPtd.of 1, fun _ => Q⟩ : SemifreeTuple k),
      ModuleObjectsSanity.homEdge f =
          (moduleCategoryIncl R).app (op ⦋1⦌) (chainMapEdge g).edge ∧
        ∀ (n : SimplexCategoryᵒᵖ) (x : ∀ _ : Fin 1, P.toDGModule.Homog),
          (((⟨R, FinPtd.of 1, fun _ => P⟩ : SemifreeTuple k).constants n ≫ f.1.app n).maps
              (0 : Fin 1)).toFun x =
            Q.toBaseChange ((constIncl R.1).app n).hom (g.1 (x 0).val) := by
  refine ⟨(constantFormsFunctor R).map (chainMapHom g), ?_, fun n x => ?_⟩
  · refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact constants_extension g n x

/-- The edge determines the chain map. -/
theorem chainMapEdge_injective :
    Function.Injective fun g : homCycles P.toDGModule Q.toDGModule 0 => (chainMapEdge g).edge := by
  intro g g' h
  have h' := congrArg Subtype.val (congrArg Subtype.val h)
  have h'' := CoherentNerve.ofNerve_app_injective (moduleTuples k).Obj (op ⦋1⦌) h'
  have hm : (constantFormsFunctor R).map (chainMapHom g) =
      (constantFormsFunctor R).map (chainMapHom g') :=
    eq_of_heq (congr_arg_heq (fun x : ComposableArrows (moduleTuples k).Obj 1 => x.hom) h'')
  let := P.toDGModule.isInternal.chooseDecomposition
  refine Subtype.ext (AddMonoidHom.ext fun u => ?_)
  induction u using DirectSum.Decomposition.inductionOn P.toDGModule.deg with
  | zero => rw [map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | @homogeneous m u =>
    refine Finsupp.mapRange_injective ((constIncl R.1).app (op ⦋0⦌)).hom.toAlgHom (map_zero _)
      (DGAlgebraSanity.tensorLeft_point_bijective R.1).1 ?_
    let x : ∀ _ : Fin 1, P.toDGModule.Homog := fun _ => ⟨m, u.1, u.2⟩
    refine ((constants_extension g (op ⦋0⦌) x).symm.trans ?_).trans
      (constants_extension g' (op ⦋0⦌) x)
    rw [hm]

/-- The edge of `g` is, in the family, the edge of the extensions of `g` to the forms. -/
theorem chainMapEdge_homEdge (g : homCycles P.toDGModule Q.toDGModule 0) :
    (moduleCategoryIncl R).app _ (chainMapEdge g).edge =
      ModuleObjectsSanity.homEdge ((constantFormsFunctor R).map (chainMapHom g)) :=
  congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The map of tuples of a composite is the composite. -/
theorem chainMapHom_comp (g : homCycles P.toDGModule Q.toDGModule 0)
    (g' : homCycles Q.toDGModule T.toDGModule 0) :
    chainMapHom (⟨g'.1.comp g.1, comp_mem_homCycles (add_zero 0) g'.2 g.2⟩ :
      homCycles P.toDGModule T.toDGModule 0) = chainMapHom g ≫ chainMapHom g' := by
  refine Subtype.ext (ModuleTuple.Hom.ext (Category.id_comp _).symm (Category.id_comp _).symm
    fun a x => ?_)
  obtain rfl := Fin.fin_one_eq_zero a
  refine Eq.symm ?_
  show (Int.negOnePow (Koszul.crossing _ _ _) : ℤ) • g'.1 (g.1 (x ⟨0, Nat.one_pos⟩).val) = g'.1 (g.1 (x ⟨0, Nat.one_pos⟩).val)
  refine Eq.trans (congrArg (fun t : ℤ => (t.negOnePow : ℤ) • _)
    (Koszul.crossing_eq_zero _ fun a _ b _ => ?_)) (one_smul _ _)
  rintro ⟨-, i, i', -, -, hlt⟩
  exact absurd hlt (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero i']; exact lt_irrefl _)

/-- Chain maps compose as their edges do: a triangle has the edges of `g`, `g'` and `g' ∘ g` as
its sides. -/
theorem chainMapEdge_comp (g : homCycles P.toDGModule Q.toDGModule 0)
    (g' : homCycles Q.toDGModule T.toDGModule 0) :
    ∃ t : (moduleFamily k) _⦋2⦌,
      (moduleFamily k).δ 2 t = (moduleCategoryIncl R).app _ (chainMapEdge g).edge ∧
      (moduleFamily k).δ 0 t = (moduleCategoryIncl R).app _ (chainMapEdge g').edge ∧
      (moduleFamily k).δ 1 t = (moduleCategoryIncl R).app _
        (chainMapEdge (⟨g'.1.comp g.1, comp_mem_homCycles (add_zero 0) g'.2 g.2⟩ :
          homCycles P.toDGModule T.toDGModule 0)).edge := by
  refine ⟨(CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋2⦌) (ComposableArrows.mk₂
    ((constantFormsFunctor R).map (chainMapHom g))
    ((constantFormsFunctor R).map (chainMapHom g'))), ?_, ?_, ?_⟩
  all_goals refine ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
    (n := 1) _ _).symm.trans ?_).trans (chainMapEdge_homEdge _).symm
  all_goals
    refine congrArg _ (ComposableArrows.ext₁ rfl rfl ?_)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    rw [chainMapHom_comp, CategoryTheory.Functor.map_comp]
    rfl

/-- Over a nonzero ground ring the edge of the zero map on the unit is not the degenerate one. -/
theorem chainMapEdge_zero_ne [Nontrivial k] :
    (chainMapEdge (0 : homCycles
        (SemifreeModule.unit (ModuleObjectsSanity.ground k).1.obj).toDGModule
        (SemifreeModule.unit (ModuleObjectsSanity.ground k).1.obj).toDGModule 0)).edge ≠
      (moduleCategory (ModuleObjectsSanity.ground k)).σ 0
        (unitObject (ModuleObjectsSanity.ground k)) := by
  intro h
  have e := chainMapEdge_injective (h.trans (chainMapEdge_id
    (SemifreeModule.unit (ModuleObjectsSanity.ground k).1.obj)).symm)
  have e' : (0 : PUnit.{u + 1} →₀ k) = Finsupp.single PUnit.unit 1 :=
    congrArg (fun f : homCycles
        (SemifreeModule.unit (ModuleObjectsSanity.ground k).1.obj).toDGModule
        (SemifreeModule.unit (ModuleObjectsSanity.ground k).1.obj).toDGModule 0 =>
      f.1 (Finsupp.single PUnit.unit (1 : k) : PUnit.{u + 1} →₀ k)) e
  exact one_ne_zero (α := k)
    ((DFunLike.congr_fun e' PUnit.unit).trans Finsupp.single_eq_same).symm

/-- The identity gives the identity, however it is shown to be a chain map. -/
theorem chainMapHom_of_id (P : SemifreeModule R.1.obj) (hP : AddMonoidHom.id P.toDGModule.carrier ∈
    homCycles P.toDGModule P.toDGModule 0) : chainMapHom ⟨_, hP⟩ = 𝟙 _ :=
  chainMapHom_id P

end DerivedGeometry.ModuleMapsSanity
