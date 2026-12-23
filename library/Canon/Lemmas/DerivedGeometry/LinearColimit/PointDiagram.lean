import Canon.Lemmas.DerivedGeometry.DGModule.Cells
import Canon.Lemmas.DerivedGeometry.LinearColimit.ComplexCocones
import Canon.Lemmas.DerivedGeometry.LinearColimit.DiagramEquivalence

/-!
# The complex of a diagram on a point

The normalised complex of a diagram of modules on a point is the module. Followed by this
identification, the cocone of the complex consists of identities, so that the maps out of the
complex and the cocones are compared through the maps out of the module.

* `DerivedGeometry.pointModule q W`, `DerivedGeometry.pointProjection q W`.
* `DerivedGeometry.pointLabelling q W`, with `DerivedGeometry.complexDiagram_point` and
  `DerivedGeometry.toStrictCocone_pointLabelling`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry

open DGModule (LevelHom levelMod levelHom toLevel)

variable {k : Type u} [Field k] {𝔄 : Type} [Category.{u} 𝔄]

/-- The Whitney form of a vertex of a point is the constant one. -/
theorem whitneyForm_point (I : Fin (0 + 1) → Fin (0 + 1)) :
    PolynomialForm.whitneyForm k I = 1 := by
  rw [PolynomialForm.whitneyForm, Nat.factorial_zero, one_smul,
    ← Fin.cons_self_tail (PolynomialForm.vertexCoordinate ∘ I),
    PolynomialForm.alternatingSum_cons, PolynomialForm.wedgeGradients_zero,
    PolynomialForm.alternatingSum_zero, mul_zero, sub_zero, mul_one]
  have h : PolynomialForm.vertexCoordinate (k := k) (I 0) = 1 := by
    rw [← PolynomialForm.sum_vertexCoordinate (k := k) (m := 0), Fin.sum_univ_one,
      Subsingleton.elim (α := Fin 1) (I 0) 0]
  rw [Function.comp_apply, h]
  exact map_one (IsScalarTower.toAlgHom k (MvPolynomial (Fin 0) k) (PolynomialForm k 0))

/-- The cycle of an element over a vertex is the element. -/
theorem diagramCycle_zero {K : SSet.{u}} (p : K ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)
    (a : DiagramBasis p W (op ⦋0⦌) →₀ k) :
    diagramCycle p W (op ⦋0⦌) a =
      toLevel (diagramComplex p W) (op ⦋0⦌) (diagramComplexIncl p W 0 (diagramProj p W 0 a)) := by
  rw [diagramCycle_of_hasNoFaces p W (n := 0) (a := a) trivial, topWhitney, whitneyForm_point,
    chainSign, Nat.choose_zero_succ, pow_zero, one_smul, formTimes_apply]
  exact (congrArg (· • toLevel (diagramComplex p W) (op ⦋0⦌) _)
    (map_one ((formsIncl (groundAlgebra k)).app (op ⦋0⦌)).hom.toAlgHom)).trans (one_smul _ _)

variable (q : (Δ[0] : SSet.{u}) ⟶ nerve 𝔄) (W : 𝔄 ⥤ ModuleCat.{u} k)

/-- The vertex of the point. -/
abbrev pointTop : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))

/-- The object of a diagram on the point. -/
abbrev pointObject : 𝔄 :=
  firstVertex q ((Δ[0] : SSet.{u}).elementsMk (op ⦋0⦌) pointTop)

/-- The complex of the module of a diagram on the point. -/
abbrev pointModule : SemifreeModule (groundAlgebra k).obj :=
  moduleComplex (W.obj (pointObject q))

theorem eq_map_pointTop {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d) :
    σ = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op pointTop :=
  SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _

/-- The chains of a diagram on the point consist of identities. -/
theorem chain_point {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d)
    (i j : Fin (d.unop.len + 1)) (h : i ≤ j) :
    (∃ e : (q.app d σ : ComposableArrows 𝔄 d.unop.len).obj i =
        (q.app d σ : ComposableArrows 𝔄 d.unop.len).obj j,
      (q.app d σ : ComposableArrows 𝔄 d.unop.len).map (homOfLE h) = eqToHom e) ∧
      (q.app d σ : ComposableArrows 𝔄 d.unop.len).obj i = pointObject q := by
  rw [eq_map_pointTop σ, NatTrans.naturality_apply q]
  exact ⟨⟨rfl, (q.app _ pointTop : ComposableArrows 𝔄 0).map_id _⟩, rfl⟩

/-- The generators of the complex of a diagram on the point. -/
def pointGenerator (b : (pointModule q W).basis) : (diagramComplex q W).basis :=
  ⟨0, ⟨pointTop, b⟩, show pointTop ∈ (Δ[0] : SSet.{u}).nonDegenerate 0 by simp⟩

theorem bijective_pointGenerator : Function.Bijective (pointGenerator q W) := by
  constructor
  · intro a b h
    exact eq_of_heq (Sigma.mk.inj_iff.1
      (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2))).2
  · rintro ⟨l, ⟨σ, b⟩, hσ⟩
    cases l with
    | zero =>
      obtain rfl : σ = pointTop := SSet.stdSimplex.ext _ _ fun _ =>
        Subsingleton.elim (α := Fin 1) _ _
      exact ⟨b, rfl⟩
    | succ l =>
      have h : σ ∈ (Δ[0] : SSet.{u}).degenerate (l + 1) := by
        rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
          SSet.stdSimplex.mem_nonDegenerate_iff_mono, SimplexCategory.mono_iff_injective]
        exact fun h' => absurd (h' (a₁ := 0) (a₂ := 1) (Subsingleton.elim (α := Fin 1) _ _))
          (by simp)
      exact absurd h hσ

theorem differential_pointGenerator (b : (pointModule q W).basis) :
    (diagramComplex q W).differential (pointGenerator q W b) =
      Finsupp.mapDomain (pointGenerator q W) ((pointModule q W).differential b) :=
  Finsupp.mapDomain_zero.symm

/-- The module as a complex of the diagram on the point. -/
def pointInclusion : (pointModule q W).toDGModule ⟶ (diagramComplex q W).toDGModule :=
  SemifreeModule.mapBasis (M := pointModule q W) (M' := diagramComplex q W) (pointGenerator q W)
    (fun _ => rfl) (differential_pointGenerator q W)

/-- The generator of the module under a generator of the complex. -/
def pointGeneratorInv (i : (diagramComplex q W).basis) : (pointModule q W).basis :=
  (Equiv.ofBijective _ (bijective_pointGenerator q W)).symm i

theorem pointGenerator_inv (i : (diagramComplex q W).basis) :
    pointGenerator q W (pointGeneratorInv q W i) = i :=
  (Equiv.ofBijective _ (bijective_pointGenerator q W)).apply_symm_apply i

/-- The complex of a diagram on the point, as the module. -/
def pointProjection : (diagramComplex q W).toDGModule ⟶ (pointModule q W).toDGModule :=
  SemifreeModule.mapBasis (M := diagramComplex q W) (M' := pointModule q W)
    (pointGeneratorInv q W)
    (fun i => ((congrArg (diagramComplex q W).degree (pointGenerator_inv q W i)).symm.trans rfl).symm)
    (fun i => by
      rw [← pointGenerator_inv q W i, differential_pointGenerator]
      exact (congrArg _ Finsupp.mapDomain_zero).trans Finsupp.mapDomain_zero |>.symm)

theorem pointInclusion_projection : pointInclusion q W ≫ pointProjection q W = 𝟙 _ :=
  SemifreeModule.hom_ext (M := pointModule q W) fun b => by
    refine (congrArg (pointProjection q W).toLinearMap
      (SemifreeModule.mapBasis_gen (M := pointModule q W) (M' := diagramComplex q W)
        (pointGenerator q W) (fun _ => rfl) (differential_pointGenerator q W) b)).trans ?_
    refine (SemifreeModule.mapBasis_gen (M := diagramComplex q W) (M' := pointModule q W)
      _ _ _ _).trans ?_
    rw [pointGeneratorInv, Equiv.ofBijective_symm_apply_apply]
    rfl

theorem pointProjection_inclusion : pointProjection q W ≫ pointInclusion q W = 𝟙 _ :=
  SemifreeModule.hom_ext (M := diagramComplex q W) fun i => by
    refine (congrArg (pointInclusion q W).toLinearMap
      (SemifreeModule.mapBasis_gen (M := diagramComplex q W) (M' := pointModule q W)
        (pointGeneratorInv q W) _ _ i)).trans ?_
    refine (SemifreeModule.mapBasis_gen (M := pointModule q W) (M' := diagramComplex q W)
      _ _ _ _).trans ?_
    rw [pointGenerator_inv]
    rfl

/-- The point of the vertex is the inclusion of the module. -/
theorem cyclePointHom_pointTop :
    cyclePointHom q W pointTop = levelHom (pointInclusion q W) (op ⦋0⦌) := by
  refine (levelMod (pointModule q W) (op ⦋0⦌)).hom_ext fun b => ?_
  refine (cyclePointHom_gen q W pointTop b).trans ((diagramCycle_zero q W _).trans ?_)
  refine Eq.trans ?_ (DGModule.levelHom_gen (pointInclusion q W) b).symm
  refine congrArg (toLevel (diagramComplex q W) (op ⦋0⦌)) ?_
  exact (diagramElement_val q W (pointGenerator q W b).2).trans
    (SemifreeModule.mapBasis_gen (M := pointModule q W) (M' := diagramComplex q W)
      (pointGenerator q W) (fun _ => rfl) (differential_pointGenerator q W) b).symm

/-- The points followed by the projection to the module are identifications. -/
theorem cyclePointHom_projection {d : SimplexCategoryᵒᵖ} (σ : (Δ[0] : SSet.{u}).obj d)
    (h : firstVertex q ((Δ[0] : SSet.{u}).elementsMk d σ) = pointObject q) :
    cyclePointHom q W σ ≫ levelHom (pointProjection q W) d =
      levelHom (moduleCoordsHom (W.map (eqToHom h))) d := by
  let θ : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ d := (SimplexCategory.const d.unop ⦋0⦌ 0).op
  obtain rfl : σ = (Δ[0] : SSet.{u}).map θ pointTop := eq_map_pointTop σ
  let g := CategoryOfElements.homMk ((Δ[0] : SSet.{u}).elementsMk _ pointTop)
    ((Δ[0] : SSet.{u}).elementsMk d ((Δ[0] : SSet.{u}).map θ pointTop)) θ rfl
  have hg : (firstVertexFunctor q).map g = eqToHom h.symm := by
    show firstVertexMap q g = _
    have key : ∀ (c : ComposableArrows 𝔄 0) (i : Fin 1) (e : c.obj 0 = c.obj i),
        c.map (homOfLE (Fin.zero_le i)) = eqToHom e := by
      intro c i e
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact c.map_id 0
    rw [firstVertexMap]
    refine (congrArg (· ≫ eqToHom _) (key (q.app _ pointTop) _
      (by rw [Subsingleton.elim (α := Fin 1) (g.1.unop.toOrderHom 0) 0]))).trans ?_
    exact eqToHom_trans _ _
  have h₁ : levelHom (moduleCoordsHom ((firstModules q W).map g)) d ≫
      (cyclePointHom q W ((Δ[0] : SSet.{u}).map θ pointTop) ≫
        levelHom (pointProjection q W) d) = 𝟙 _ := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      ((pullbackMap_cyclePointHom q W θ pointTop).symm.trans
        ((congrArg (DGModule.pullbackMap θ) (cyclePointHom_pointTop q W)).trans
          (DGModule.pullbackMap_levelHom θ _)))).trans ?_)
    exact (DGModule.levelHom_comp _ _).symm.trans
      ((congrArg (fun φ => levelHom φ d) (pointInclusion_projection q W)).trans
        DGModule.levelHom_id)
  have h₂ : levelHom (moduleCoordsHom (W.map (eqToHom h))) d ≫
      levelHom (moduleCoordsHom ((firstModules q W).map g)) d = 𝟙 _ := by
    refine (congrArg (fun φ => levelHom (moduleCoordsHom (W.map (eqToHom h))) d ≫
      levelHom (moduleCoordsHom φ) d) (congrArg W.map hg)).trans
        ((DGModule.levelHom_comp _ _).symm.trans ?_)
    have e := congrArg (fun φ => levelHom φ.hom d)
      ((moduleInclusion k).map_comp (W.map (eqToHom h)) (W.map (eqToHom h.symm))).symm
    refine e.trans ?_
    rw [← W.map_comp, eqToHom_trans, eqToHom_refl, W.map_id, (moduleInclusion k).map_id]
    exact DGModule.levelHom_id
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h₂.symm)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.comp_id _)))

/-- The module in the simplicial category of semifree modules. -/
abbrev pointTarget : (semifreeModules (groundSemifree k)).Obj :=
  (W ⋙ discreteModuleObjects k).obj (pointObject q)

/-- The labelling of the point by the identity of the module. -/
def pointLabelling : CoherentNerve.PointsLabelling (W ⋙ discreteModuleObjects k) (pointTarget q W)
    (Δ[0] : SSet.{u}) where
  chain {d} σ := q.app d σ
  chain_map θ σ := NatTrans.naturality_apply q θ σ
  point {d} σ := simplexOfLevelHom (cyclePointHom q W σ ≫ levelHom (pointProjection q W) d)
  map_point {d d'} θ σ h := by
    refine toMapSimplex_injective ?_
    refine (toMapSimplex_map θ _).trans ?_
    refine Eq.trans ?_ (toMapSimplex_sComp _ _).symm
    refine (congrArg (DGModule.pullbackMap θ) (toMapSimplex_simplexOfLevelHom _)).trans ?_
    refine (DGModule.pullbackMap_comp θ _ _).trans ?_
    refine (congrArg₂ (· ≫ ·) (pullbackMap_cyclePointHom q W θ σ)
      (DGModule.pullbackMap_levelHom θ _)).trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg₂ (· ≫ ·) (toMapSimplex_constSimplex_moduleHom _)
      (toMapSimplex_simplexOfLevelHom _)).symm

/-- A diagram on the point is constant at its module. -/
theorem complexDiagram_point :
    complexDiagram q W = SSet.const (CoherentNerve.vertexOf (pointTarget q W)) := by
  ext d ⟨σ⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' s => ?_
  refine Eq.trans ?_ (CoherentNerve.vertexOf_sigma _ _ _ (CoherentNerve.Chains.push
    (SimplexCategory.const d.unop ⦋0⦌ 0).toOrderHom.uliftMap s)).symm
  have hij : i.down ≤ j.down := ULift.down_le.2 (SimplicialThickening.Path.le (s.obj 0))
  obtain ⟨⟨e, he⟩, e'⟩ := chain_point q σ i.down j.down hij
  refine (show _ = (⟨_, _, CoherentNerve.constSimplex ((W ⋙ discreteModuleObjects k).map
      ((q.app d σ : ComposableArrows 𝔄 d.unop.len).map (homOfLE hij))) d'⟩ :
        Σ A B : (semifreeModules (groundSemifree k)).Obj, (sHom A B).obj d') from rfl).trans ?_
  have key : ∀ (x y : 𝔄) (f : x ⟶ y) (h : x = y), f = eqToHom h → x = pointObject q →
      (⟨(W ⋙ discreteModuleObjects k).obj x, (W ⋙ discreteModuleObjects k).obj y,
        CoherentNerve.constSimplex ((W ⋙ discreteModuleObjects k).map f) d'⟩ :
          Σ A B : (semifreeModules (groundSemifree k)).Obj, (sHom A B).obj d') =
        ⟨_, _, CoherentNerve.sId (pointTarget q W) d'⟩ := by
    rintro _ _ _ rfl rfl rfl
    exact congrArg (fun f => (⟨pointTarget q W, pointTarget q W, f⟩ :
      Σ A B : (semifreeModules (groundSemifree k)).Obj, (sHom A B).obj d'))
      ((congrArg (fun f => CoherentNerve.constSimplex f d')
        ((W ⋙ discreteModuleObjects k).map_id (pointObject q))).trans (CoherentNerve.constSimplex_id _ _))
  exact key _ _ _ e he e'

/-- The strict cocone of the point consists of identities. -/
theorem toStrictCocone_pointLabelling {d' : SimplexCategoryᵒᵖ}
    (σ : (Δ[0] : SSet.{u}).obj d') (j : ULift.{u} (Fin (d'.unop.len + 1)))
    {d : SimplexCategoryᵒᵖ}
    (s : (CoherentNerve.Chains (↑j : WithTop (ULift.{u} (Fin (d'.unop.len + 1)))) ⊤).obj d) :
    (⟨_, (pointLabelling q W).toStrictCocone.app σ j s⟩ :
      Σ x : (semifreeModules (groundSemifree k)).Obj, (sHom x _).obj d) =
      ⟨pointTarget q W, CoherentNerve.sId _ d⟩ := by
  let θ := CoherentNerve.PointsLabelling.lastOperator s
  have hj : j.down ≤ θ.unop.toOrderHom 0 := CoherentNerve.PointsLabelling.le_lastOperator s
  obtain ⟨⟨e, he⟩, -⟩ := chain_point q σ j.down (θ.unop.toOrderHom 0) hj
  have hσ := (chain_point q ((Δ[0] : SSet.{u}).map θ σ) 0 0 le_rfl).2
  have key : ∀ (x y : 𝔄) (f : x ⟶ y) (h : y = pointObject q) (g : x = y), f = eqToHom g →
      ∀ P : (sHom ((W ⋙ discreteModuleObjects k).obj y) (pointTarget q W)).obj d,
      toMapSimplex P = levelHom (moduleCoordsHom (W.map (eqToHom h))) d →
      (⟨(W ⋙ discreteModuleObjects k).obj x, CoherentNerve.sComp (CoherentNerve.constSimplex
          ((W ⋙ discreteModuleObjects k).map f) d) P⟩ :
        Σ x : (semifreeModules (groundSemifree k)).Obj, (sHom x _).obj d) =
        ⟨pointTarget q W, CoherentNerve.sId _ d⟩ := by
    rintro _ _ _ rfl rfl rfl P hP
    rw [eqToHom_refl] at hP
    have hP' : P = CoherentNerve.constSimplex ((W ⋙ discreteModuleObjects k).map (𝟙 (pointObject q))) d :=
      toMapSimplex_injective (hP.trans (toMapSimplex_constSimplex_moduleHom
        (M := pointTarget q W) (N := pointTarget q W)
        (moduleCoordsHom (W.map (𝟙 (pointObject q))))).symm)
    rw [eqToHom_refl, hP']
    refine congrArg (fun f => (⟨pointTarget q W, f⟩ :
      Σ x : (semifreeModules (groundSemifree k)).Obj, (sHom x _).obj d)) ?_
    refine (congrArg₂ CoherentNerve.sComp ?_ ?_).trans (CoherentNerve.sId_comp _)
    all_goals exact (congrArg (fun f => CoherentNerve.constSimplex f d)
      ((W ⋙ discreteModuleObjects k).map_id (pointObject q))).trans (CoherentNerve.constSimplex_id _ _)
  refine key _ _ _ hσ (e.trans ((pointLabelling q W).chain_left θ σ)) ?_ _
    ((toMapSimplex_simplexOfLevelHom _).trans (cyclePointHom_projection q W _ hσ))
  exact (congrArg (· ≫ _) he).trans (eqToHom_trans _ _)

variable {S : (semifreeModules (groundSemifree k)).Obj}

/-- On the point the cocones of maps out of the complex are those of maps out of the module. -/
theorem complexPrismCocone_point {m : SimplexCategory}
    (F : LevelHom (diagramComplex q W) S (op m)) :
    complexPrismCocone q W F = CoherentNerve.StrictCocone.prismCylinder
      ((pointLabelling q W).toStrictCocone.postcompPrism
        (simplexOfLevelHom (M := pointTarget q W) (levelHom (pointInclusion q W) (op m) ≫ F))) := by
  have hF : simplexOfLevelHom (M := pointTarget q W) (levelHom (pointInclusion q W) (op m) ≫ F) =
      CoherentNerve.sComp (CoherentNerve.constSimplex (moduleHom (M := pointTarget q W)
        (pointInclusion q W)) (op m)) (simplexOfLevelHom F) :=
    toMapSimplex_injective ((toMapSimplex_simplexOfLevelHom _).trans
      ((toMapSimplex_sComp _ _).trans (congrArg₂ (· ≫ ·) (toMapSimplex_constSimplex_moduleHom _)
        (toMapSimplex_simplexOfLevelHom F))).symm)
  rw [complexPrismCocone, hF]
  refine congrArg (CoherentNerve.StrictCocone.lowerPrism (Δ[0] : SSet.{u}) m ▷ Δ[1] ≫ ·)
    (cylinder_eq_of_app (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => rfl) _ _
      fun e σ j d s => heq_of_eq ?_)
  refine (sComp_map_sComp_constSimplex _ _ _ ?_).symm
  refine (CoherentNerve.sComp_assoc _ _ _).trans (congrArg (CoherentNerve.sComp _) ?_)
  refine toMapSimplex_injective ((toMapSimplex_sComp _ _).trans ?_)
  refine (congrArg₂ (· ≫ ·) (toMapSimplex_simplexOfLevelHom _)
    (toMapSimplex_constSimplex_moduleHom _)).trans ?_
  refine ((Category.assoc _ _ _).trans ?_).trans (toMapSimplex_simplexOfLevelHom _).symm
  exact (congrArg (_ ≫ ·) ((DGModule.levelHom_comp _ _).symm.trans
    ((congrArg (fun φ => levelHom φ _) (pointProjection_inclusion q W)).trans
      DGModule.levelHom_id))).trans (Category.comp_id _)

end DerivedGeometry
