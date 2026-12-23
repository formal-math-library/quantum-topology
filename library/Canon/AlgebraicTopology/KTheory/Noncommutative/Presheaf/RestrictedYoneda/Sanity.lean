import Canon.AlgebraicTopology.KTheory.Noncommutative.Presheaf.RestrictedYoneda
import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.SimplicialCategory.DwyerKan.Sanity
import Canon.Lemmas.ComplementaryLemmas.YonedaFields.Value
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence
import Canon.Lemmas.InfinityCat.Stable.ZeroCategory
import Canon.Lemmas.InfinityCat.TerminalSquare
import Canon.Lemmas.FurtherNotions.YonedaRigid.SingularProducts
import Canon.Lemmas.Quasicategory.EvalAtRestriction
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Models.FinalPoint.Vertex

/-!
# Tests: the presheaves of K-theory
-/

namespace ComplementaryLemmas.RestrictedYonedaSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet SSet.ZeroCategory

/-! ### Presheaves on exact functors -/

/-- The object of `Cat^perf` beneath an object of the ordinary category. -/
noncomputable abbrev vertex.{u} {P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop} (B : PerfCatOn P) :
    (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}) _⦋0⦌ :=
  (toCatPerfOn P).app (op ⦋0⦌) (.mk₀ B)

/-- The ordinary category has the same objects. -/
theorem vertex_bijective.{u} (P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop) :
    Function.Bijective (vertex (P := P)) := by
  have hobj (v w : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌) (h : v.1.obj ⟨⟨0⟩⟩ = w.1.obj ⟨⟨0⟩⟩) : v = w :=
    Subtype.ext ((CoherentNerve.eq_vertexOf_obj v.1).trans
      ((congrArg CoherentNerve.vertexOf h).trans (CoherentNerve.eq_vertexOf_obj w.1).symm))
  refine ⟨fun B B' h => ObjectProperty.FullSubcategory.ext (Subtype.ext (congrArg
    (fun v : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}) _⦋0⦌ =>
      (v.1.1.obj ⟨⟨0⟩⟩).obj) h)), fun v => ?_⟩
  have h₀ := v.1.2.1 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h₀
  have h₁ : toCatPerf.app (op ⦋0⦌) (ComposableArrows.mk₀ (C := PerfCat) ⟨_, h₀⟩) = v.1 :=
    hobj _ _ rfl
  exact ⟨⟨⟨_, h₀⟩, (congrArg P h₁).mpr ((vertex_mem_fullSubcomplex_iff_pred _ v.1).1 v.2)⟩,
    Subtype.ext h₁⟩

/-- The restriction of a presheaf has its values. -/
theorem exactRestriction_app.{u} {P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop}
    (F : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}).op ⟶ kanComplexNerve.{u})
    (B : PerfCatOn P) :
    (exactRestriction F).app (op ⦋0⦌) (.mk₀ (op B)) = F.app _ (opObjEquiv.symm (vertex B)) := by
  have h : (nerveOppositeIso (PerfCatOn P)).hom.app (op ⦋0⦌) (.mk₀ (op B)) =
      opObjEquiv.symm (ComposableArrows.mk₀ B) :=
    opObjEquiv.injective (ComposableArrows.ext₀ rfl)
  exact congrArg (fun x => F.app _ ((opFunctor.map (toCatPerfOn P)).app _ x)) h

/-- A presheaf that restricts to `K` has the homotopy types of `K` as its values. -/
theorem exists_homotopyEquivalence.{u} {P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop}
    {F : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}).op ⟶ kanComplexNerve.{u}}
    {K : PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
    (h : RestrictsTo F K) (B : PerfCatOn P) :
    ∃ f : ((F.app _ (opObjEquiv.symm (vertex B))).obj ⟨⟨0⟩⟩).obj ⟶ (K.obj (op B.obj)).obj,
      InfinityCat.IsHomotopyEquivalence f := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let k : (nerve (PerfCatOn P)ᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ (op B)
  let e := (InfinityCat.componentEdge H h₀ h₁ k).ofEq (exactRestriction_app F B) rfl
  have he : InfinityCat.IsInvertibleEdge e := by
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ (hH k)
    exact InfinityCat.component_eq_app_σ H k
  obtain ⟨f, hf⟩ := InfinityCat.exists_isHomotopyEquivalence_of_isInvertibleEdge he
  exact ⟨f.hom, hf⟩

/-- Up to homotopy, the maps of a strict functor are those that it has. -/
theorem ofNerve_homotopyClassMap.{u} :
    CoherentNerve.ofNerve InfinityCat.Kan.{u} ≫ InfinityCat.homotopyClassMap =
      nerveMap (Quotient.functor InfinityCat.homotopicRel.{u}) := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _

/-- **The maps of a presheaf that restricts to `K` are those of `K`**, in the homotopy category of
spaces. -/
theorem exists_natural_iso.{u} {P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop}
    {F : (fullSubcomplex (catPerf.{u} : SSet.{u + 1}) P : SSet.{u + 1}).op ⟶ kanComplexNerve.{u}}
    {K : PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
    (h : RestrictsTo F K) :
    ∃ a : ∀ B : (PerfCatOn P)ᵒᵖ,
      nerveEquiv ((exactRestriction F ≫ InfinityCat.homotopyClassMap).app (op ⦋0⦌)
        (nerveEquiv.symm B)) ≅
          (Quotient.functor InfinityCat.homotopicRel.{u}).obj (K.obj (op B.unop.obj)),
      ∀ {B B' : (PerfCatOn P)ᵒᵖ} (φ : B ⟶ B'),
        nerve.homEquiv ((nerve.edgeMk φ).map (exactRestriction F ≫ InfinityCat.homotopyClassMap)) ≫
          (a B').hom = (a B).hom ≫
            (Quotient.functor InfinityCat.homotopicRel.{u}).map (K.map φ.unop.hom.op) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have h₀' : ι₀ ≫ H ≫ InfinityCat.homotopyClassMap =
      exactRestriction F ≫ InfinityCat.homotopyClassMap := by rw [← h₀, Category.assoc]
  have h₁' : ι₁ ≫ H ≫ InfinityCat.homotopyClassMap =
      nerveMap (((ObjectProperty.ι _).op ⋙ K) ⋙ Quotient.functor InfinityCat.homotopicRel.{u}) := by
    rw [← Category.assoc, h₁, Category.assoc, ofNerve_homotopyClassMap]
    rfl
  have hi (B : (PerfCatOn P)ᵒᵖ) : IsIso (nerve.homEquiv
      (InfinityCat.componentEdge _ h₀' h₁' (nerveEquiv.symm B))) := by
    refine (InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).1 ?_
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_
      ((hH (nerveEquiv.symm B)).map InfinityCat.homotopyClassMap)
    exact congrArg (InfinityCat.homotopyClassMap.app (op ⦋1⦌)) (InfinityCat.component_eq_app_σ H _)
  refine ⟨fun B => @asIso _ _ _ _ _ (hi B), fun {B B'} φ => ?_⟩
  have key := InfinityCat.homEquiv_map_comp_componentEdge _ h₀' h₁' (nerve.edgeMk φ)
  rw [nerve.homEquiv_edgeMk_map_nerveMap] at key
  exact key

/-! ### The values -/

/-- The value at `B` of the presheaf of K-theory is `|(S_•^∞ Fun^ex(B, Idem A))^iso|`. -/
theorem exists_value.{u} {A : SSet.{u}} {I : IdempotentCompletion A}
    (K : WaldhausenKTheoryPresheaf I) (B : (catPerfCompact.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ f : realizationH (sInftyIso (exactFunctors (B.1.1.obj ⟨⟨0⟩⟩).obj I.carrier : SSet.{u})) ⟶
      presheafValue ((pointedPresheaves.forget (catPerfCompact.{u} : SSet.{u + 1})).app _ K.obj) B,
      HigherCat.IsWeakEquivalence f := by
  obtain ⟨B, rfl⟩ := (vertex_bijective _).2 B
  obtain ⟨f, g, h, h'⟩ := exists_homotopyEquivalence K.restrictsTo B
  have hg : InfinityCat.IsHomotopyEquivalence g := ⟨f, h', h⟩
  unfold presheafValue
  rw [evalAt_app_eq_homOfVertex_app]
  exact ⟨sSetTopAdj.unit.app _ ≫ g,
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _).comp hg.isWeakEquivalence⟩

/-- The spaces of the K-theory spectrum of `Fun^ex(B, Idem A)` are the realizations of the iterated
`S`-constructions. -/
theorem exists_spectrumSpace.{u} {A : SSet.{u}} {I : IdempotentCompletion A}
    (K : KTheoryPresheaf I) (B : (catPerfCompact.{u} : SSet.{u + 1}) _⦋0⦌) (q : ℕ) :
    ∃ f : realizationH (multiGapDiag (exactFunctors (B.1.1.obj ⟨⟨0⟩⟩).obj I.carrier : SSet.{u})
        (q + 1) ⋙ coreFunctor) ⟶
      spectrumSpace ((evalAt _ (opObjEquiv.symm B)).app _ K.obj) (q + 1),
      HigherCat.IsWeakEquivalence f := by
  obtain ⟨B, rfl⟩ := (vertex_bijective _).2 B
  obtain ⟨f, g, h, h'⟩ := exists_homotopyEquivalence (K.restrictsTo q) B
  have hg : InfinityCat.IsHomotopyEquivalence g := ⟨f, h', h⟩
  unfold spectrumSpace
  rw [evalAt_app_eq_homOfVertex_app]
  exact ⟨sSetTopAdj.unit.app _ ≫ g,
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit _).comp hg.isWeakEquivalence⟩

/-- The value at `B` of the pointed presheaf of `A` is the space of maps from `B` to `A`. -/
theorem exists_value_toPointed.{u} {D : (catPerf.{u} : SSet.{u + 1}).Subcomplex}
    (φ : PointedRestrictedYoneda D) (B : (D : SSet.{u + 1}) _⦋0⦌)
    (A : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ f : homSpace (catPerf.{u} : SSet.{u + 1}) B.1 A ⟶ uliftFunctor.{u + 1, u}.obj
      (presheafValue ((pointedPresheaves.forget _).app _ (φ.toPointed.app _ A)) B),
        IsWeakEquivalence f := by
  have := φ.yoneda.quasicategory
  have h : φ.toPointed ≫ pointedPresheaves.forget _ ≫ evalAt _ (opObjEquiv.symm B) =
      φ.yoneda.yo ≫ evalAt _ (opObjEquiv.symm B.1) := by
    rw [← Category.assoc, φ.forget_toPointed, Category.assoc]
    exact congrArg (φ.yoneda.yo ≫ ·) (pre_app_comp_evalAt _ _ _)
  change ∃ f : _ ⟶ uliftFunctor.{u + 1, u}.obj (((φ.toPointed ≫ pointedPresheaves.forget _ ≫
    evalAt _ (opObjEquiv.symm B)).app _ A).obj ⟨⟨0⟩⟩).obj, IsWeakEquivalence f
  rw [h]
  exact exists_isWeakEquivalence_homSpace_value
    ⟨SatakeTheory.leftFibrations_twistedDiagonal _, φ.yoneda.classifies⟩ B.1 A

/-! ### The zero ∞-category -/

universe u

variable {Y E : SSet.{u}}

/-- A simplicial subset of a point that has a vertex is a point. -/
noncomputable def isTerminalSubcomplex (h : IsTerminal Y) {S : Y.Subcomplex} {v : Y _⦋0⦌}
    (hv : v ∈ S.obj (op ⦋0⦌)) : IsTerminal (S : SSet.{u}) :=
  .ofUniqueHom (fun Z => stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm ⟨v, hv⟩)
    fun _ _ => by
      rw [← cancel_mono S.ι]
      exact h.hom_ext _ _

/-- The core of a point is a point. -/
noncomputable def isTerminalCore (h : IsTerminal Y) : IsTerminal (coreFunctor.obj Y) :=
  isTerminalSubcomplex h (v := SSet.yonedaEquiv (h.from _)) fun f => by
    obtain rfl : f = SimplexCategory.σ 0 := SimplexCategory.isTerminalZero.hom_ext _ _
    exact ⟨trivial, ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩

/-- Every functor to zero is exact. -/
theorem isExactFunctor_of_isTerminal {X : SSet.{u}} (h : IsTerminal Y) (F : X ⟶ Y) :
    IsExactFunctor F :=
  ⟨fun _ _ => isZeroVertex_of_isTerminal h _, fun _ _ _ _ _ _ _ _ _ _ _ _ =>
    isPushoutSquare_of_isTerminal h _ _⟩

/-- The exact functors to zero form a point. -/
noncomputable def isTerminalExactFunctors (h : IsTerminal E) (B : SSet.{u}) :
    IsTerminal (exactFunctors B E : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalIhom B h) (v := diagramVertex (h.from B))
    ((vertex_mem_fullSubcomplex_iff_pred _ _).2 (isExactFunctor_of_isTerminal h _))

/-- The gap diagrams in zero form a point. -/
noncomputable def isTerminalGap {P : Type u} [Preorder P] (h : IsTerminal E) (Z : P → Prop)
    (S : (Fin 3 →o P) → (Fin 3 →o P) → Prop) : IsTerminal (gapSubcomplex E Z S : SSet.{u}) :=
  isTerminalSubcomplex (isTerminalIhom _ h) (v := diagramVertex (h.from (nerve P)))
    ((vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨fun _ _ => isZeroVertex_of_isTerminal h _,
      fun _ _ _ =>
        let v : E _⦋0⦌ := SSet.yonedaEquiv (h.from _)
        ⟨v, v, v, v, .id v, .id v, .id v, .id v, .id v, .idComp _, .idComp _,
          simplex_eq h _ _, simplex_eq h _ _, isPushoutSquare_of_isTerminal h _ _⟩⟩)

/-- The realization of points is a point. -/
noncomputable def isTerminalRealization (X : SimplicialObject SSet.{u})
    (h : ∀ n, IsTerminal (X.obj n)) :
    IsTerminal (realizationKanComplex.obj (realizationFunctor.obj X)).obj := by
  let e : X ≅ horizontallyConstant Δ[0] := NatIso.ofComponents
    (fun n => (h n).uniqueUpToIso stdSimplex.isTerminalObj₀)
    fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (IsTerminal.ofIso stdSimplex.isTerminalObj₀ (realizationFunctor.mapIso e ≪≫
    HomotopyColimitSanity.realizationHHorizontallyConstantIso _).symm).isTerminalObj
      FurtherNotions.YonedaRigid.singular _

/-- The constant presheaf at a point restricts to a functor with points as its values. -/
theorem restrictsTo_const {P : (catPerf.{u} : SSet.{u + 1}) _⦋0⦌ → Prop}
    {K : PerfCat.{u}ᵒᵖ ⥤ ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y}
    (h : ∀ B, IsTerminal (K.obj B).obj) {v : kanComplexNerve.{u} _⦋0⦌}
    (hv : IsTerminal (v.obj ⟨⟨0⟩⟩).obj) : RestrictsTo (P := P) (const v) K := by
  let G : (PerfCatOn P)ᵒᵖ ⥤ _ := (ObjectProperty.ι _).op ⋙ K
  let pt := v.obj ⟨⟨0⟩⟩
  have e : (Functor.const _).obj pt ≅ G := NatIso.ofComponents
    (fun B => ObjectProperty.isoMk _ (hv.uniqueUpToIso (h _)))
    fun _ => ObjectProperty.hom_ext _ ((h _).hom_ext _ _)
  have hv : (CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm pt) = v :=
    (CoherentNerve.eq_vertexOf_obj _).trans (CoherentNerve.eq_vertexOf_obj v).symm
  have h₀ : exactRestriction (P := P) (const v) =
      nerveMap ((Functor.const _).obj pt) ≫ CoherentNerve.ofNerve _ :=
    ((congrArg (· ≫ CoherentNerve.ofNerve _) (InfinityCat.nerveMap_const pt)).trans
      ((const_comp _ _).trans (congrArg const hv))).symm
  rw [RestrictsTo, h₀]
  exact (CoherentNerve.areNaturallyEquivalent_nerveMap e).comp_right _

/-- Each object can be pointed by its identity. -/
theorem exists_forget_eq (t : Y _⦋0⦌) :
    ∃ x : (pointedObjects Y t) _⦋0⦌, (pointedObjects.forget Y t).app _ x = t := by
  have h (i : Fin 2) : eHomWhiskerRight SSet (stdSimplex.isTerminalObj₀.from Δ[1]) Y ≫
      Y.evVertex i = 𝟙 _ := by
    rw [evVertex, ← eHomWhiskerRight_comp, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _),
      eHomWhiskerRight_id]
  let f : Δ[0] ⟶ pointedObjects Y t := pullback.lift
    (const t ≫ Y.toEHomStdSimplexZero ≫
      eHomWhiskerRight SSet (stdSimplex.isTerminalObj₀.from Δ[1]) Y)
    (lift (𝟙 _) (const t)) (by
      rw [comp_lift, lift_map, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h, h]
      simp)
  have hf : f ≫ pointedObjects.forget Y t = const t :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd Δ[0] Y) (pullback.lift_snd _ _ _)).trans
      (lift_snd _ _))
  exact ⟨SSet.yonedaEquiv f, (SSet.yonedaEquiv_comp f _).symm.trans
    ((congrArg SSet.yonedaEquiv hf).trans (yonedaEquiv_const t))⟩

/-- **The zero ∞-category has a presheaf of K-theory**, and it is the constant one at a point. -/
theorem nonempty_presheaf {A : SSet.{u}} {I : IdempotentCompletion A} (h : IsTerminal I.carrier) :
    ∃ K : WaldhausenKTheoryPresheaf I,
      (pointedPresheaves.forget (catPerfCompact.{u} : SSet.{u + 1})).app _ K.obj =
        terminalPresheaf _ := by
  obtain ⟨x, hx⟩ := exists_forget_eq (terminalPresheaf (catPerfCompact.{u} : SSet.{u + 1}))
  have hF := (congrArg homOfVertex hx).trans (homOfVertex_diagramVertex_eq _)
  exact ⟨⟨isStableCategory_of_isTerminal h, x, (congrArg (fun F => RestrictsTo F _) hF).mpr
    (restrictsTo_const (fun B => isTerminalRealization _ fun _ => isTerminalCore
      (isTerminalGap (isTerminalExactFunctors h B.unop.1) _ _)) stdSimplex.isTerminalObj₀)⟩, hx⟩

/-- The constant diagram at a final object is a spectrum object. -/
theorem const_mem_stabilization {C : SSet.{u}} [Quasicategory C] {z : C _⦋0⦌}
    (hz : IsHomTerminal C z) : diagramVertex (const z) ∈ (stabilization C).obj (op ⦋0⦌) := by
  refine (vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨fun i j _ => ?_, fun i => ?_⟩ <;>
    rw [homOfVertex_diagramVertex_eq]
  · exact (congrArg (IsHomTerminal C) (const_app_vertex _ _)).mpr hz
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, rfl,
      InfinityCat.isPullbackSquare_map_of_isHomTerminal (const z) fun _ _ =>
        (congrArg (IsHomTerminal C) (const_app_vertex _ _)).mpr hz⟩

/-- **The zero ∞-category has a presheaf of K-theory spectra.** -/
theorem nonempty_spectralPresheaf {A : SSet.{u}} {I : IdempotentCompletion A}
    (h : IsTerminal I.carrier) : Nonempty (KTheoryPresheaf I) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  have : Quasicategory infinityCategoryOfPointedSpaces.{u} := fullSubcomplex_isQuasicategory _
  let t : infinityCategoryOfPointedSpaces.{u} _⦋0⦌ :=
    InfinityCat.constPointedObject isHomTerminal_pt
  let Z : infinityCategoryOfSpectra.{u} _⦋0⦌ := ⟨diagramVertex (const t),
    const_mem_stabilization (InfinityCat.isZeroVertex_constPointedObject isHomTerminal_pt).2⟩
  refine ⟨⟨isStableCategory_of_isTerminal h, diagramVertex (const Z), fun q => ?_⟩⟩
  have hZ : (stabilizationEval infinityCategoryOfPointedSpaces.{u} (q + 1)).app _ Z = t :=
    (evalAt_app_diagramVertex (const t) (gridVertex ((q : ℤ) + 1, (q : ℤ) + 1))).trans
      (const_app_vertex t _)
  have ht : (pointedObjectCategory.forget infinityCategoryOfSpaces.{u}).app _ t =
      (pt.{u} : kanComplexNerve.{u} _⦋0⦌) :=
    (evalAt_app_diagramVertex (const pt.{u} : Δ[1] ⟶ _) (stdSimplex.obj₀Equiv.symm 1)).trans
      (const_app_vertex _ _)
  have hF {D : SSet.{u + 1}} : homOfVertex (diagramVertex (const Z : D ⟶ _)) ≫
      stabilizationEval infinityCategoryOfPointedSpaces.{u} (q + 1) ≫
        pointedObjectCategory.forget infinityCategoryOfSpaces.{u} =
          const (pt.{u} : kanComplexNerve.{u} _⦋0⦌) := by
    rw [homOfVertex_diagramVertex_eq, const_comp]
    exact congrArg const ((congrArg ((pointedObjectCategory.forget _).app _) hZ).trans ht)
  exact (congrArg (fun F => RestrictsTo F _) hF).mpr (restrictsTo_const (fun B =>
    isTerminalRealization _ fun _ => isTerminalCore
      (isTerminalGap (isTerminalExactFunctors h B.unop.1) _ _)) stdSimplex.isTerminalObj₀)

/-- The zero ∞-category is its own idempotent completion. -/
noncomputable def zeroCompletion (h : IsTerminal Y) : IdempotentCompletion Y where
  carrier := Y
  quasicategory := (isStableCategory_of_isTerminal h).quasicategory
  isIdempotentComplete p := ⟨SSet.yonedaEquiv ((isTerminalCoconeSpace h p).from _),
    (isZeroVertex_of_isTerminal (isTerminalCoconeSpace h p) _).1⟩
  incl := 𝟙 Y
  fullyFaithful := by
    have hS := isTerminalSubcomplex h (v := SSet.yonedaEquiv (h.from _)) (S := fullSubcomplex Y
      fun d => ∃ c, Nonempty (hoObj ((𝟙 Y : Y ⟶ Y).app _ c) ≅ hoObj d))
      ((vertex_mem_fullSubcomplex_iff_pred _ _).2 ⟨_, ⟨Iso.refl _⟩⟩)
    have := isIso_of_isTerminal h hS (hS.from Y)
    exact ⟨hS.from Y, h.hom_ext _ _, DwyerKanSanity.isWeakCategoricalEquivalence_of_isIso _⟩
  retract d := ⟨d, 𝟙 _, 𝟙 _, Category.comp_id _⟩

end ComplementaryLemmas.RestrictedYonedaSanity
