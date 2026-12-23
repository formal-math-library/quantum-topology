import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.HomFlatBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SupportedEdges
import Canon.Lemmas.InfinityCat.PullbackFibreHo

/-!
# Squares between values of supported modules

Maps of semifree pairs over the arrows of the diagram give arrows between values, and commuting
squares of them give commuting squares.  So along an arrow the base change of classes of chain
maps completes the squares with the arrows to the base changes.

## Main definitions and results

* `DerivedGeometry.Prestack.pairArrow`: the arrow of a map of supported pairs.
* `DerivedGeometry.Prestack.map_pairMap_comp_pairArrow`: squares.
* `DerivedGeometry.Prestack.map_pairMap_comp_baseChangeArrow`: base change of classes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

namespace DerivedGeometry.Prestack

open DGModule (homClass homCycleOfHom homCycles homId homHomology)

variable {k : Type u} [CommRing k] {Y : Prestack k} [Algebra ℚ k] {D : Type (u + 1)}
  [Category.{u + 1} D] {j : nerve D ⟶ (smoothPoints Y : SSet.{u + 1})} {N : SupportCondition Y}
  {d d' : D} {M M₁ : SemifreeModule (levelAlgebra j d).1.obj}
  {M' M₁' : SemifreeModule (levelAlgebra j d').1.obj}

omit [Algebra ℚ k] in
/-- The algebra below a map over the algebra at an object. -/
theorem algebraEdge_algMap_ofHom (g : M.toDGModule ⟶ M₁.toDGModule) :
    (algebraEdge (SemifreePair.algMap (SemifreePair.ofHom g))).edge =
      (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk (𝟙 d)).edge) := by
  have h : algebraMapHom (SemifreePair.algMap (SemifreePair.ofHom g)) =
      𝟙 (show (semifreeAlgebras k).Obj from levelAlgebra j d) :=
    (algebraConstantForms k).map_id (levelAlgebra j d)
  have hd : (nerve.edgeMk (𝟙 d)).edge = (nerve D).σ 0 (nerveEquiv.symm d) :=
    congrArg Edge.edge (nerve.edgeMk_id d)
  refine Eq.trans ?_ ((congrArg (fun e => (smoothPoints.algebra Y).app (op ⦋1⦌)
    (j.app (op ⦋1⦌) e)) hd).trans ((congrArg ((smoothPoints.algebra Y).app (op ⦋1⦌))
      (σ_naturality_apply j 0 _)).trans (σ_naturality_apply (smoothPoints.algebra Y) 0 _))).symm
  refine Eq.trans ?_ (congrArg ((DGAlgebra k).σ 0) (algebraVertex_algebraOf _))
  refine Eq.trans ?_ (σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) 0 _)
  rw [algebraEdge, h]
  exact congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌))
    (nerve.σ₀_mk₀_eq _).symm

/-- The vertex of a supported pair is that of its module. -/
theorem supportedFibreMap_levelVertex (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩) :
    (supportedFibreMap Y N _).app _ (levelVertex hM) = pairVertex hM := by
  refine Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
  · show ((SSet.const (j.app (op ⦋0⦌) (nerveEquiv.symm d)).1 :
      (levelModules j N d : SSet.{u + 1}) ⟶ (dgPoints Y : SSet.{u + 1}))).app _ (levelVertex hM) = _
    exact InfinityCat.const_app_vertex _ _
  · refine ((CoherentNerve.eq_vertexOf_obj _).trans ?_)
    exact (CoherentNerve.eq_vertexOf_obj ((SemifreePair.toFamily k).app (op ⦋0⦌)
      (nerveEquiv.symm (⟨levelAlgebra j d, M⟩ : SemifreePair k)))).symm

variable {Z : SSet.{u + 1}} {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})}
  {i : (supportedModules Y N : SSet.{u + 1}) ⟶ Z} (hi : i ≫ q = supportedModulesProj Y N)
  (hM : IsSupportedPair j N d ⟨levelAlgebra j d, M⟩)
  (hM₁ : IsSupportedPair j N d ⟨levelAlgebra j d, M₁⟩)
  (hM' : IsSupportedPair j N d' ⟨levelAlgebra j d', M'⟩)
  (hM₁' : IsSupportedPair j N d' ⟨levelAlgebra j d', M₁'⟩)
  (l : d ⟶ d') (f : (⟨levelAlgebra j d, M⟩ : SemifreePair k) ⟶ ⟨levelAlgebra j d', M'⟩)
  (hf : (algebraEdge (SemifreePair.algMap f)).edge =
    (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))

/-- The value of the vertex of a supported module. -/
theorem toFibre_levelVertex :
    ((toFibre d hi).app _ (levelVertex hM)).1 = i.app _ (pairVertex hM).1 :=
  congrArg (fun z => i.app (op ⦋0⦌) (Subtype.val z)) (supportedFibreMap_levelVertex hM)

/-- The edge of the values of a map of supported pairs. -/
noncomputable def pairValueEdge :
    Edge ((toFibre d hi).app _ (levelVertex hM)).1 ((toFibre d' hi).app _ (levelVertex hM')).1 :=
  Edge.mk (i.app _ (pairEdge hM hM' l f hf).edge)
    (((pairEdge hM hM' l f hf).map i).src_eq.trans (toFibre_levelVertex hi hM).symm)
    (((pairEdge hM hM' l f hf).map i).tgt_eq.trans (toFibre_levelVertex hi hM').symm)

include hi in
/-- The edge of values lies over the arrow. -/
theorem app_pairValueEdge :
    q.app _ (pairValueEdge hi hM hM' l f hf).edge = j.app _ (nerve.edgeMk l).edge :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋1⦌))
    (pairEdge hM hM' l f hf).edge).trans (proj_pairEdge hM hM' l f hf)

/-- **The arrow of a map of supported pairs.** -/
noncomputable def pairArrow :
    (mapHo (fibreTo q j d)).obj (pairValue hi hM) ⟶
      (mapHo (fibreTo q j d')).obj (pairValue hi hM') :=
  edgeArrow (pairValueEdge hi hM hM' l f hf) (app_pairValueEdge hi hM hM' l f hf)

/-- The arrow lies over the arrow of the diagram. -/
theorem isHomLift_pairArrow :
    (indexFunctor (Limits.pullback.snd q j)).IsHomLift l (pairArrow hi hM hM' l f hf) :=
  isHomLift_edgeArrow _ _

/-- The map of values of a chain map is the arrow of its map of pairs. -/
theorem map_pairMap_eq_pairArrow (g : M.toDGModule ⟶ M₁.toDGModule) :
    (mapHo (fibreTo q j d)).map (pairMap hi hM hM₁ (homClass (homCycleOfHom g))) =
      pairArrow hi hM hM₁ (𝟙 d) (SemifreePair.ofHom g) (algebraEdge_algMap_ofHom g) := by
  have hedge : (((levelEdge hM hM₁ (homCycleOfHom g)).map (toFibre d hi)).map
      (fibre q (j.app _ (nerveEquiv.symm d))).ι) =
        pairValueEdge hi hM hM₁ (𝟙 d) (SemifreePair.ofHom g) (algebraEdge_algMap_ofHom g) := by
    refine Edge.ext (congrArg (i.app (op ⦋1⦌)) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))))
    · refine Eq.trans ?_ (congrArg Subtype.val ((congrArg (j.app (op ⦋1⦌))
        (congrArg Edge.edge (nerve.edgeMk_id d))).trans (σ_naturality_apply j 0 _))).symm
      exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (dgPoints Y : SSet.{u + 1}).map θ.op _)
        (Subsingleton.elim _ (SimplexCategory.σ 0))
    · exact (SemifreePair.edge_ofHom g).symm
  rw [pairArrow]
  refine Eq.trans (edgeArrow_map_ι ((levelEdge hM hM₁ (homCycleOfHom g)).map (toFibre d hi))
    ?_).symm ?_
  · rw [hedge]
    exact app_pairValueEdge hi hM hM₁ _ _ _
  · congr 1

variable {f} in
/-- A composite of maps of pairs gives a composite of arrows. -/
theorem pairArrow_comp {d'' : D} {M'' : SemifreeModule (levelAlgebra j d'').1.obj}
    (hM'' : IsSupportedPair j N d'' ⟨levelAlgebra j d'', M''⟩) {l' : d' ⟶ d''} {l'' : d ⟶ d''}
    (hl : l ≫ l' = l'')
    {f' : (⟨levelAlgebra j d', M'⟩ : SemifreePair k) ⟶ ⟨levelAlgebra j d'', M''⟩}
    {f'' : (⟨levelAlgebra j d, M⟩ : SemifreePair k) ⟶ ⟨levelAlgebra j d'', M''⟩}
    (h : f ≫ f' = f'') (hf' hf'')
    (ht : (moduleFamilyToAlgebra k).app _ ((SemifreePair.toFamily k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f f')) =
      (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌)
        ((ComposableArrows.mk₂ l l' :) : (nerve D) _⦋2⦌))) :
    pairArrow hi hM hM' l f hf ≫ pairArrow hi hM' hM'' l' f' hf' =
      pairArrow hi hM hM'' l'' f'' hf'' :=
  let t := pairTriangle hM hM' hM'' l l' l'' hl f f' f'' h hf hf' hf'' ht
  edgeArrow_comp _ _ _ _ _ _ hl (Edge.CompStruct.mk (t.map i).simplex (t.map i).d₂ (t.map i).d₀
      (t.map i).d₁)
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋2⦌)) t.simplex).trans
      (proj_pairTriangle hM hM' hM'' l l' l'' hl f f' f'' h hf hf' hf'' ht))

omit [Algebra ℚ k] in
/-- A map over one algebra does not change the map of algebras of a composite. -/
theorem algMap_ofHom_comp {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P P₁ : SemifreeModule R.1.obj} {Q : SemifreeModule S.1.obj} (g : P.toDGModule ⟶ P₁.toDGModule)
    (f₁ : (⟨R, P₁⟩ : SemifreePair k) ⟶ ⟨S, Q⟩) :
    SemifreePair.algMap (SemifreePair.ofHom g ≫ f₁) = SemifreePair.algMap f₁ :=
  ObjectProperty.hom_ext _ (Category.id_comp _)

omit [Algebra ℚ k] in
include hf in
/-- The algebras below a map over the algebra at the source followed by a map over an arrow. -/
theorem toAlgebra_mk₂_left {M₀ : SemifreeModule (levelAlgebra j d).1.obj}
    (g : M₀.toDGModule ⟶ M.toDGModule) :
    (moduleFamilyToAlgebra k).app _ ((SemifreePair.toFamily k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ (SemifreePair.ofHom g) f)) =
      (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌)
        ((ComposableArrows.mk₂ (𝟙 d) l :) : (nerve D) _⦋2⦌)) := by
  have hσ : ((ComposableArrows.mk₂ (𝟙 d) l :) : (nerve D) _⦋2⦌) =
      (nerve D).σ 0 (nerve.edgeMk l).edge :=
    nerve_ext_two ((nerve.δ₂_mk₂_eq _ _).trans (Eq.trans
        ((nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve _).σ 0) (nerve.edgeMk l).src_eq.symm))
        (δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).symm))
      ((nerve.δ₀_mk₂_eq _ _).trans (δ_comp_σ_self_apply (S := nerve D) (0 : Fin 2) _).symm)
  exact (SemifreePair.toAlgebra_mk₂_ofHom_left g f).trans <|
    (congrArg ((DGAlgebra k).σ 0) hf).trans <|
      ((congrArg (fun e => (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌) e)) hσ).trans
        ((congrArg ((smoothPoints.algebra Y).app (op ⦋2⦌)) (σ_naturality_apply j 0 _)).trans
          (σ_naturality_apply (smoothPoints.algebra Y) 0 _))).symm

omit [Algebra ℚ k] in
include hf in
/-- The algebras below a map over an arrow followed by a map over the algebra at the target. -/
theorem toAlgebra_mk₂_right {M₀ : SemifreeModule (levelAlgebra j d').1.obj}
    (g : M'.toDGModule ⟶ M₀.toDGModule) :
    (moduleFamilyToAlgebra k).app _ ((SemifreePair.toFamily k).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f (SemifreePair.ofHom g))) =
      (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌)
        ((ComposableArrows.mk₂ l (𝟙 d') :) : (nerve D) _⦋2⦌)) := by
  have hσ : ((ComposableArrows.mk₂ l (𝟙 d') :) : (nerve D) _⦋2⦌) =
      (nerve D).σ 1 (nerve.edgeMk l).edge :=
    nerve_ext_two ((nerve.δ₂_mk₂_eq _ _).trans
        (δ_comp_σ_succ_apply (S := nerve D) (1 : Fin 2) _).symm)
      ((nerve.δ₀_mk₂_eq _ _).trans (Eq.trans
        ((nerve.σ₀_mk₀_eq _).symm.trans (congrArg ((nerve _).σ 0) (nerve.edgeMk l).tgt_eq.symm))
        (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm))
  exact (SemifreePair.toAlgebra_mk₂_ofHom_right f g).trans <|
    (congrArg ((DGAlgebra k).σ 1) hf).trans <|
      ((congrArg (fun e => (smoothPoints.algebra Y).app (op ⦋2⦌) (j.app (op ⦋2⦌) e)) hσ).trans
        ((congrArg ((smoothPoints.algebra Y).app (op ⦋2⦌)) (σ_naturality_apply j 1 _)).trans
          (σ_naturality_apply (smoothPoints.algebra Y) 1 _))).symm

/-- **Squares of maps of pairs give squares of values.** -/
theorem map_pairMap_comp_pairArrow (g : M.toDGModule ⟶ M₁.toDGModule)
    (g' : M'.toDGModule ⟶ M₁'.toDGModule)
    (f₁ : (⟨levelAlgebra j d, M₁⟩ : SemifreePair k) ⟶ ⟨levelAlgebra j d', M₁'⟩) (hf₁)
    (h : SemifreePair.ofHom g ≫ f₁ = f ≫ SemifreePair.ofHom g') :
    (mapHo (fibreTo q j d)).map (pairMap hi hM hM₁ (homClass (homCycleOfHom g))) ≫
        pairArrow hi hM₁ hM₁' l f₁ hf₁ =
      pairArrow hi hM hM' l f hf ≫
        (mapHo (fibreTo q j d')).map (pairMap hi hM' hM₁' (homClass (homCycleOfHom g'))) := by
  have hf'' : (algebraEdge (SemifreePair.algMap (SemifreePair.ofHom g ≫ f₁))).edge =
      (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge) :=
    (congrArg (fun φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1 => (algebraEdge φ).edge)
      (algMap_ofHom_comp g f₁)).trans hf₁
  have e₁ := pairArrow_comp (hi := hi) (hM := hM) (hM' := hM₁) (l := 𝟙 d)
    (hf := algebraEdge_algMap_ofHom g) (hM'' := hM₁') (hl := Category.id_comp l) (h := rfl)
    (hf' := hf₁) (hf'' := hf'') (ht := toAlgebra_mk₂_left l f₁ hf₁ g)
  have e₂ := pairArrow_comp (hi := hi) (hM := hM) (hM' := hM') (l := l) (hf := hf)
    (hM'' := hM₁') (hl := Category.comp_id l) (h := h.symm)
    (hf' := algebraEdge_algMap_ofHom g') (hf'' := hf'') (ht := toAlgebra_mk₂_right l f hf g')
  rw [map_pairMap_eq_pairArrow hi hM hM₁ g, map_pairMap_eq_pairArrow hi hM' hM₁' g']
  exact e₁.trans e₂.symm

variable (φ : (levelAlgebra j d).1 ⟶ (levelAlgebra j d').1)
  (hφ : (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (j.app _ (nerve.edgeMk l).edge))
  (hB : IsSupportedPair j N d' ⟨levelAlgebra j d', M.baseChange φ.hom⟩)
  (hB₁ : IsSupportedPair j N d' ⟨levelAlgebra j d', M₁.baseChange φ.hom⟩)

omit [Algebra ℚ k] in
/-- The base change of a chain map is a chain map commuting with the maps to base changes. -/
theorem exists_baseChange_square (g : M.toDGModule ⟶ M₁.toDGModule) :
    ∃ g' : (M.baseChange φ.hom).toDGModule ⟶ (M₁.baseChange φ.hom).toDGModule,
      SemifreeModule.baseChangeHomHomology φ M M₁ 0 (homClass (homCycleOfHom g)) =
          homClass (homCycleOfHom g') ∧
        SemifreePair.ofHom g ≫ SemifreePair.toBaseChange φ M₁ =
          SemifreePair.toBaseChange φ M ≫ SemifreePair.ofHom g' := by
  obtain ⟨g', hg'⟩ := exists_homCycleOfHom_eq
    (SemifreeModule.homCyclesBaseChange φ M M₁ 0 (homCycleOfHom g))
  refine ⟨g', congrArg homClass hg'.symm, DGModuleOver.hom_ext
    ((Category.id_comp _).trans (Category.comp_id _).symm) fun x => Eq.symm ?_⟩
  exact (DFunLike.congr_fun (congrArg Subtype.val hg') _).trans
    (SemifreeModule.homBaseChange_toBaseChange (homCycleOfHom g).2.1 x)

/-- **Base change of classes completes the squares with the arrows to base changes.** -/
theorem map_pairMap_comp_baseChangeArrow (y : homHomology M.toDGModule M₁.toDGModule 0) :
    (mapHo (fibreTo q j d)).map (pairMap hi hM hM₁ y) ≫
        pairArrow hi hM₁ hB₁ l (SemifreePair.toBaseChange φ M₁) hφ =
      pairArrow hi hM hB l (SemifreePair.toBaseChange φ M) hφ ≫
        (mapHo (fibreTo q j d')).map
          (pairMap hi hB hB₁ (SemifreeModule.baseChangeHomHomology φ M M₁ 0 y)) := by
  obtain ⟨c, rfl⟩ : ∃ c, homClass c = y := QuotientAddGroup.mk_surjective y
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  obtain ⟨g', hg, h⟩ := exists_baseChange_square φ g
  rw [hg]
  exact map_pairMap_comp_pairArrow (hi := hi) (hM := hM) (hM₁ := hM₁) (hM' := hB) (hM₁' := hB₁)
    (l := l) (f := SemifreePair.toBaseChange φ M) (hf := hφ) g g'
    (f₁ := SemifreePair.toBaseChange φ M₁) (hf₁ := hφ) h

end DerivedGeometry.Prestack
