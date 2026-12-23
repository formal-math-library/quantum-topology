/-
Free actions recognised at one cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.ColourUniversalArrows
import Canon.ChainFactorization.DefectTriple.Proofs.Actions.SingleCubeEvaluation
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Free.PairUniversal

/-!
# Free actions recognised at one cube

An arrow from an object and an algebra to those of an action is universal as soon as it is
invertible on the algebra and, at one cube, some pair of the values of the algebra and the object
maps to the value of the action at an algebra colour beside the module colour as the arrow
prescribes and coCartesian followed by the absorption (Lurie, *Higher algebra*, Proposition
4.2.4.2 and 4.2.1.13).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.algebraAtCube`, `objectAtCube`, `actionAtCube`: the values at one cube.
* `FieldTheoryResults.DefectTriple.algebraComponentAtCube`, `objectComponentAtCube`: components of an arrow.
* `FieldTheoryResults.DefectTriple.actionEdgeAtCube`: the value of an action at a morphism and one cube.
* `FieldTheoryResults.DefectTriple.isUniversalArrow_colours_of_pair`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat InfinityCat.SectionKan ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A curried map at a vertex and at one cube. -/
theorem evalVertex_evalOneCube_of_curried {J T : SSet.{u}}
    (g : T ⟶ (ihom J).obj (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}))
    {F : (J ⊗ (singleCubes.{u} d : SSet.{u})) ⊗ T ⟶ V}
    (h : powerVariables J (singleCubes.{u} d : SSet.{u}) T ≫
      (singleCubes.{u} d : SSet.{u}) ◁ (uncurry g ≫
        (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι) ≫ powers.eval q _ = F)
    (k : J _⦋0⦌) :
    g ≫ evalVertex _ k ≫ evalOneCube q d =
      lift (SSet.const ((k, oneCube d) : (J ⊗ (singleCubes.{u} d : SSet.{u})) _⦋0⦌)) (𝟙 T) ≫
        F := by
  subst h
  ext n t
  rfl

/-- A curried map at a point and at one cube. -/
theorem comp_evalOneCube_of_curried {J T : SSet.{u}}
    (g : T ⟶ (ihom J).obj (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}))
    {F : (J ⊗ (singleCubes.{u} d : SSet.{u})) ⊗ T ⟶ V}
    (h : powerVariables J (singleCubes.{u} d : SSet.{u}) T ≫
      (singleCubes.{u} d : SSet.{u}) ◁ (uncurry g ≫
        (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)).ι) ≫ powers.eval q _ = F)
    (t : T _⦋0⦌) :
    (homVertexEquiv J _).symm (g.app _ t) ≫ evalOneCube q d =
      lift (lift (𝟙 J) (SSet.const (oneCube d))) (SSet.const t) ≫ F := by
  subst h
  rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  ext n x
  rfl

/-- The algebra colour among the families of algebra colours. -/
abbrev algebraColour : hasNoModulePoint.{u}.FullSubcategory :=
  ⟨NonAbsorbing.inclusion.obj NonAbsorbing.algebraPoint.{u},
    Set.eq_empty_iff_forall_notMem.2 NonAbsorbing.isAlgebra_algebraPoint.{u}⟩

variable (q d)

/-- The value of an algebra at the algebra colour and one cube. -/
abbrev algebraAtCube :
    (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶ V :=
  (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q).ι ≫
    evalVertex V ((nerveEquiv.symm algebraColour.{u}, (oneCube.{u} d).1) :
      (nerve hasNoModulePoint.{u}.FullSubcategory ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋0⦌)

/-- The value of an object at one cube. -/
abbrev objectAtCube : (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶ V :=
  (FunTensor (cubeFamilies.proj.{u} d) q).ι ≫ evalVertex V (oneCube.{u} d).1

/-- The value of an action at a family of colours and one cube. -/
abbrev actionAtCube (Y : ModuleFamily.{u}) :
    (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶ V :=
  (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι ≫
    evalVertex V ((nerveEquiv.symm Y, (oneCube.{u} d).1) :
      (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋0⦌)

/-- The value of the algebra of an action is that of the action. -/
theorem restrictToAlgebraFamilies_algebraAtCube :
    restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q ≫ algebraAtCube d q =
      actionAtCube d q algebraColour.obj :=
  restrict_comp_evalVertex (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)
    (SectionKan.restrict_ι _ _ _) _ (Prod.ext (ComposableArrows.ext₀ rfl) rfl)

/-- The value of the object of an action is that of the action. -/
theorem restrictToModuleColour_objectAtCube :
    restrictToModuleColour (cubeFamilies.proj.{u} d) q ≫ objectAtCube d q =
      actionAtCube d q ModuleFamily.module :=
  restrict_comp_evalVertex (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
    (SectionKan.restrict_ι _ _ _) _ (by
      refine Prod.ext ?_ rfl
      change (SSet.const (nerveEquiv.symm ModuleFamily.module.{u}) :
        (cubeFamilies.{u} d : SSet.{u}) ⟶ nerve ModuleFamily.{u}).app _ _ = _
      exact const_app_zero _ _)

variable {q d}

/-- The value of an action at a morphism of families of colours and one cube. -/
def actionEdgeAtCube
    (z : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌)
    {Y Y' : ModuleFamily.{u}} (f : Y ⟶ Y') :
    Edge ((actionAtCube d q Y).app _ z) ((actionAtCube d q Y').app _ z) :=
  ((Edge.mk (X := nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u}))
    (ComposableArrows.mk₁ f, (cubeFamilies.{u} d : SSet.{u}).σ 0 (oneCube.{u} d).1)
    (x₀ := (nerveEquiv.symm Y, (oneCube.{u} d).1)) (x₁ := (nerveEquiv.symm Y', (oneCube.{u} d).1))
    (Prod.ext (nerve.edgeMk f).src_eq (δ_comp_σ_succ_apply (i := 0) (oneCube.{u} d).1))
    (Prod.ext (nerve.edgeMk f).tgt_eq (δ_comp_σ_self_apply (i := 0) (oneCube.{u} d).1))).map
      ((homVertexEquiv (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u})) V).symm z.1)).ofEq
        (evalVertex_app_vertex _ _).symm (evalVertex_app_vertex _ _).symm

variable {x : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
    (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) _⦋0⦌}
  {z : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) _⦋0⦌}

/-- The algebra component at one cube of an arrow to the object and the algebra of an action. -/
def algebraComponentAtCube
    (e : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)).app _ z)) :
    Edge ((algebraAtCube d q).app _ x.2) ((actionAtCube d q algebraColour.obj).app _ z) :=
  (e.map (snd _ _ ≫ algebraAtCube d q)).ofEq rfl (congrArg
    (fun φ : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶ V => φ.app _ z)
    (restrictToAlgebraFamilies_algebraAtCube d q))

/-- The object component at one cube of an arrow to the object and the algebra of an action. -/
def objectComponentAtCube
    (e : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)).app _ z)) :
    Edge ((objectAtCube d q).app _ x.1) ((actionAtCube d q ModuleFamily.module).app _ z) :=
  (e.map (fst _ _ ≫ objectAtCube d q)).ofEq rfl (congrArg
    (fun φ : (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ⟶ V => φ.app _ z)
    (restrictToModuleColour_objectAtCube d q))

/-- A triangle with the same edges is a triangle. -/
theorem nonempty_compStruct_of_edge_eq {X : SSet.{u}} {a b c a' b' c' : X _⦋0⦌} {f : Edge a b}
    {g : Edge b c} {h : Edge a c} {f' : Edge a' b'} {g' : Edge b' c'} {h' : Edge a' c'}
    (s : Edge.CompStruct f g h) (hf : f.edge = f'.edge) (hg : g.edge = g'.edge)
    (hh : h.edge = h'.edge) : Nonempty (Edge.CompStruct f' g' h') :=
  ⟨Edge.CompStruct.mk s.simplex (s.d₂.trans hf) (s.d₀.trans hg) (s.d₁.trans hh)⟩

/-- **An arrow to the object and the algebra of an action is universal when it is invertible on
the algebra and coCartesian at the absorption out of a pair at one cube.** -/
theorem isUniversalArrow_colours_of_pair (hq : IsSymmetricMonoidal q)
    (e : Edge x ((lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)).app _ z))
    (halg : InfinityCat.IsInvertibleEdge (e.map (snd _ _)))
    {W : V _⦋0⦌} (p₁ : Edge W ((algebraAtCube d q).app _ x.2))
    (p₂ : Edge W ((objectAtCube d q).app _ x.1))
    (hp₁ : IsCoCartesianEdge q p₁.edge) (hp₂ : IsCoCartesianEdge q p₂.edge)
    (h₁ : q.app _ p₁.edge =
      ComposableArrows.mk₁ (NonAbsorbing.index.map (NonAbsorbing.toPoint doubledModule addedPoint)))
    (h₂ : q.app _ p₂.edge =
      ComposableArrows.mk₁ (NonAbsorbing.index.map (NonAbsorbing.toModule doubledModule keptPoint)))
    (ε : Edge W ((actionAtCube d q (splitInclusion.obj (doubled moduleColour))).app _ z))
    {f₁ : Edge W ((actionAtCube d q algebraColour.obj).app _ z)}
    {f₂ α : Edge W ((actionAtCube d q ModuleFamily.module).app _ z)}
    (k₁ : Edge.CompStruct p₁ (algebraComponentAtCube e) f₁)
    (k₁' : Edge.CompStruct ε
      (actionEdgeAtCube z (NonAbsorbing.toPoint doubledModule addedPoint).hom.hom) f₁)
    (k₂ : Edge.CompStruct p₂ (objectComponentAtCube e) f₂)
    (k₂' : Edge.CompStruct ε
      (actionEdgeAtCube z (NonAbsorbing.toModule doubledModule keptPoint).hom.hom) f₂)
    (kα : Edge.CompStruct ε (actionEdgeAtCube z (absorption moduleColour).hom) α)
    (hα : IsCoCartesianEdge q α.edge) :
    IsUniversalArrow (lift (restrictToModuleColour (cubeFamilies.proj.{u} d) q)
      (restrictToAlgebraFamilies (cubeFamilies.proj.{u} d) q)) e := by
  obtain ⟨R, kA, kd, hsq, hR, ⟨i, hi, hvA⟩, hvd, -, hkA, hkd, hu⟩ :=
    exists_isUniversalArrow_colours d hq
  have hqp := isSymmetricMonoidal_cubePowers d hq
  have := hq.isCoCartesianFibration.1
  have := hqp.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let qp := partPowers.proj (cubeFamilies.proj.{u} d) q (singleCubes.{u} d)
  have : Quasicategory (partPowers (cubeFamilies.proj.{u} d) q (singleCubes.{u} d) : SSet.{u}) :=
    quasicategory_of_innerFibration qp
  let κ := lift (snd (FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u})
    (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) ≫ kA) (fst _ _ ≫ kd)
  -- the values of the transported data at one cube
  have hobjA : i.obj ⟨NonAbsorbing.algebraPoint, NonAbsorbing.isAlgebra_algebraPoint⟩ =
      algebraColour.{u} :=
    ObjectProperty.FullSubcategory.ext (congrArg (fun F => F.obj
      ⟨NonAbsorbing.algebraPoint, NonAbsorbing.isAlgebra_algebraPoint⟩) hi)
  have hA : κ ≫ algebraValue qp ≫ evalOneCube q d = snd _ _ ≫ algebraAtCube d q := by
    have h := evalVertex_evalOneCube_of_curried (kA ≫ (NonAbsorbing.algebraSections qp).ι) hvA
      algebraVertex.{u}
    rw [← Category.assoc κ, lift_fst_assoc, fullSectionsValue_comp_ι_evalVertex]
    simp only [Category.assoc] at h ⊢
    rw [h]
    refine congrArg (snd _ _ ≫ ·) ?_
    have hv : (nerveMap i).app _ algebraVertex.{u} = nerveEquiv.symm algebraColour.{u} :=
      ComposableArrows.ext₀ hobjA
    rw [algebraAtCube, ← hv]
    ext n t
    rfl
  have hM : κ ≫ objectValue qp ≫ evalOneCube q d = fst _ _ ≫ objectAtCube d q := by
    rw [← Category.assoc κ, lift_snd_assoc, Category.assoc, Category.assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    have h := congrArg (fun φ => lift (SSet.const (oneCube d)) (𝟙 _) ≫ φ) hvd
    refine (Eq.trans ?_ h).trans ?_ <;> ext n t <;> rfl
  -- the values of the section of the action at one cube
  let D := splitMap (R.app _ z)
  have hD : D ≫ evalOneCube q d = lift (nerveMap splitInclusion.{u})
      (SSet.const (oneCube.{u} d).1) ≫ (homVertexEquiv _ V).symm z.1 := by
    refine (comp_evalOneCube_of_curried (R ≫ Subfunctor.ι _) hR z).trans ?_
    rw [show (homVertexEquiv (nerve ModuleFamily.{u} ⊗ (cubeFamilies.{u} d : SSet.{u})) V).symm
      z.1 =
      lift (𝟙 _) (SSet.const z) ≫
        uncurry (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι from
      homVertexEquiv_symm_app_eq_lift_comp_uncurry
        (FunBitensor moduleEnvelope (cubeFamilies.proj.{u} d) q).ι z]
    ext n t
    rfl
  have hval : ∀ Y : SplitFamily.{u}, (actionAtCube d q (splitInclusion.obj Y)).app _ z =
      (evalOneCube q d).app _ (D.app (op ⦋0⦌) (nerveEquiv.symm Y)) := fun Y => by
    refine (evalVertex_app_vertex _ _).trans ?_
    refine Eq.trans ?_ (congrArg (fun φ : nerve SplitFamily.{u} ⟶ V =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm Y)) hD).symm
    exact congrArg (((homVertexEquiv _ V).symm z.1).app (op ⦋0⦌))
      (Prod.ext (ComposableArrows.ext₀ rfl)
        (show (oneCube.{u} d).1 =
          (SSet.const (oneCube.{u} d).1 : nerve SplitFamily.{u} ⟶ _).app (op ⦋0⦌)
          (nerveEquiv.symm Y) from (const_app_zero _ _).symm))
  have hedge : ∀ {Y Y' : SplitFamily.{u}} (f : Y ⟶ Y'),
      (actionEdgeAtCube z f.hom).edge = ((sectionEdge D f).map (evalOneCube q d)).edge :=
    fun f => by
    refine Eq.trans ?_ (congrArg (fun φ : nerve SplitFamily.{u} ⟶ V =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hD).symm
    exact congrArg (((homVertexEquiv _ V).symm z.1).app (op ⦋1⦌))
      (Prod.ext (nerveMap_app_mk₁ splitInclusion f).symm
        (show (cubeFamilies.{u} d : SSet.{u}).σ 0 (oneCube.{u} d).1 = (SSet.const
          (oneCube.{u} d).1 :
          nerve SplitFamily.{u} ⟶ _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) from
          (const_app_one _ _).symm))
  have happA : ∀ {k : SimplexCategoryᵒᵖ} (w : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}).obj k),
      (evalOneCube q d).app k ((algebraValue qp).app k (κ.app k w)) =
        (snd _ _ ≫ algebraAtCube d q).app k w := fun {k} w =>
    congrArg (fun φ : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶ V =>
        φ.app k w) hA
  have happM : ∀ {k : SimplexCategoryᵒᵖ} (w : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}).obj k),
      (evalOneCube q d).app k ((objectValue qp).app k (κ.app k w)) =
        (fst _ _ ≫ objectAtCube d q).app k w := fun {k} w =>
    congrArg (fun φ : ((FunTensor (cubeFamilies.proj.{u} d) q : SSet.{u}) ⊗
      (FunBitensor algebraEnvelope (cubeFamilies.proj.{u} d) q : SSet.{u}) : SSet.{u}) ⟶ V =>
        φ.app k w) hM
  refine hu e fun a ε' f hf hs => ?_
  obtain ⟨s⟩ := hs
  refine isUniversalArrow_restrictNonAbsorbing_of_pairs hqp hq
    (fun _ : Unit => evalOneCube q d) (fun _ => evalOneCube_comp q)
    (fun _ _ h => isCoCartesianEdge_evalOneCube hq.isCoCartesianFibration h)
    (fun _ h => isCoCartesianEdge_of_evalOneCube hq _ (h ())) _ ε' f hf s ?_ fun _ => ?_
  · have := hkA.1
    have := hkA.2.1
    have h := (halg.map (kA ≫ (fullSectionsValue qp _ _ algebraVertex.{u} ≫
      (fibre qp _).ι)))
    have h' := (isInvertibleEdge_iff_edge _).1 h
    exact h'
  · refine ⟨W, p₁.ofEq rfl (happA x).symm, p₂.ofEq rfl (happM x).symm, ε.ofEq rfl (hval _),
      f₁.ofEq rfl (hval NonAbsorbing.algebraPoint.obj), f₂.ofEq rfl (hval moduleColour),
      α.ofEq rfl (hval moduleColour), ⟨hp₁, h₁⟩, ⟨hp₂, h₂⟩, ?_, ?_, ?_, ?_, ?_, hα⟩
    · exact nonempty_compStruct_of_edge_eq k₁ rfl (happA e.edge).symm rfl
    · exact nonempty_compStruct_of_edge_eq k₁' rfl (hedge _) rfl
    · exact nonempty_compStruct_of_edge_eq k₂ rfl (happM e.edge).symm rfl
    · exact nonempty_compStruct_of_edge_eq k₂' rfl (hedge _) rfl
    · exact nonempty_compStruct_of_edge_eq kα rfl (hedge _) rfl

end FieldTheoryResults.DefectTriple

end
