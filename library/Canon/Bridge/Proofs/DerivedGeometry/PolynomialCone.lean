import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Bridge.Proofs.DerivedGeometry.PowerColimit
import Canon.Bridge.Proofs.InfinityCat.NerveCone.StrictTransport
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.CorollaColimits
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.StepOneCones
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.DegreeZeroTuples
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.LinearStage
import Canon.Lemmas.DerivedGeometry.AlgebraDiagram.OperationEdges
import Canon.Lemmas.DerivedGeometry.SymmetricPowers.SquareZero

/-!
# The polynomials at the corolla of the stage of semi-inert maps

The diagram on the stage of semi-inert maps of the linear map of `k ⊕ kι` to the polynomials in
`ι` has a colimit cone at `{*, 1}` at time `1`: over a field of characteristic zero the tensor
powers with units have the polynomials as colimit.

## Main results

* `DerivedGeometry.SymmetricPowers.isColimitOver_polynomialCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan InfinityCat.NerveCone DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [Field k]

/-- A module as a tuple in degree zero with one member. -/
def moduleZeroTuples : ModuleCat.{u} k ⥤ (IsZeroTuple k).FullSubcategory :=
  ObjectProperty.lift _ (moduleOperators k) fun V => isZeroTuple_moduleTuple fun _ => ⟨V, rfl⟩

namespace SymmetricPowers

variable (ι : Type u) [Fintype ι]

/-- The polynomials, as an algebra. -/
abbrev polynomials : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial ι k)

/-- The stage of semi-inert maps. -/
abbrev SemiInertStage : Type (u + 1) :=
  Stage (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert.{u + 1}

/-- The diagram on the stage of the linear map of the square-zero extension. -/
def squareZeroStage : SemiInertStage.{u} ⥤ (IsZeroTuple k).FullSubcategory :=
  ObjectProperty.lift _
    (linearStage (A := squareZero k ι) (P := polynomials k ι) (squareZeroLift k ι)
      (squareZeroLift_one k ι))
    fun w => isZeroTuple_moduleTuple <| by
      obtain ⟨b, t, h⟩ := w
      match t, h with
      | 0, _ => exact fun _ => ⟨(algebraToModule k).obj (squareZero k ι), rfl⟩
      | 1, _ => exact fun _ => ⟨(algebraToModule k).obj (polynomials k ι), rfl⟩

/-- The cone of the active objects at `{*, 1}` at time `1`. -/
abbrev shapeCone : Join Shapes.{u} (Fin 1) ⥤ SemiInertStage.{u} :=
  Join.mapPair (activeBack (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert FinPtd.active
      (fun _ => trivial) (FinPtd.of 1)) (𝟭 _) ⋙
    Reflective.inclFull (activeBelow (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert FinPtd.active
      (FinPtd.of 1)) 0 ⋙
    KanExtension.cone (Stage.IsBottom (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert)
      (ComposableArrows.mk₀
        ((Stage.top (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert).obj (FinPtd.of 1)))

/-- The cone of the words, as tuples. -/
abbrev wordCone : Join Shapes.{u} (Fin 1) ⥤ (IsZeroTuple k).FullSubcategory :=
  coneOfCocone (tensorCocone ι k) ⋙ moduleZeroTuples k

variable {k ι} in
theorem mem_fibre_hom (a : Shapes.{u}) (j : Fin 1) (i : Fin (size a)) :
    i ∈ fibre (indexMap a.obj.hom) j :=
  mem_fibre.2 ((hom_eq_some_zero a i).trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 j)))

/-- The coordinates at the words, from the tuple of a shape to the module of its words. -/
def wordHom (a : Shapes.{u}) :
    moduleTuple (size a) (algebraFamily (squareZero k ι) (size a)) ⟶
      moduleTuple 1 fun _ => ModuleCat.of k ((Fin (size a) → Option ι) →₀ k) :=
  moduleTupleHom (indexMap a.obj.hom) fun j => wordCoords k ι (fibre (indexMap a.obj.hom) j)

/-- The coordinates at the words are natural. -/
theorem wordHom_naturality {a b : Shapes.{u}} (g : a ⟶ b) :
    linearTupleHom (LinearMap.id : squareZero k ι →ₗ[k] squareZero k ι)
        (indexMap g.hom.left.hom) ≫ wordHom k ι b =
      wordHom k ι a ≫ moduleHomTuple ((tensorDiagram ι k).map g) := by
  refine Eq.trans ?_ (moduleTupleHom_comp_moduleHomTuple (k := k) _ _).symm
  refine moduleTupleHom_comp_eq (k := k)
    (show indexMap g.hom.left.hom ≫ indexMap b.obj.hom = indexMap a.obj.hom from
      CostructuredArrow.w g.hom) _ _ _ fun j v => ?_
  refine (congrArg _ (funext fun c => linearProduct_apply _ _ _)).trans ?_
  refine wordCoords_push (emb g) (mem_fibre_hom a j) (mem_fibre_hom b j)
    (fun c => fibre (indexMap g.hom.left.hom) c) (fun i c => ?_) v
  rw [mem_fibre]
  exact ⟨fun h => Option.some.inj ((hom_eq_some_emb g i).symm.trans h),
    fun h => (hom_eq_some_emb g i).trans (congrArg some h)⟩

/-- The cocone of the words takes the products of the images. -/
theorem wordHom_comp_tensorCocone (a : Shapes.{u}) :
    wordHom k ι a ≫ moduleHomTuple ((tensorCocone ι k).app a) =
      linearTupleHom (A := squareZero k ι) (P := polynomials k ι) (squareZeroLift k ι)
        (indexMap a.obj.hom) :=
  (moduleTupleHom_comp_moduleHomTuple _ _).trans
    (moduleTupleHom_congr fun j v => linearCombination_wordCoords (mem_fibre_hom a j) v)

/-- The coordinates at the words, from the cone of tuples to that of words. -/
def toWordCone : shapeCone.{u} ⋙ squareZeroStage k ι ⟶ wordCone k ι where
  app z := match z with
    | .left a => ObjectProperty.homMk (wordHom k ι a)
    | .right j => eqToHom (by
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        rfl)
  naturality z z' f := by
    cases f with
    | left a b g =>
      refine ObjectProperty.hom_ext _ ?_
      exact (congrArg (· ≫ wordHom k ι b) (algebraTuples_map (squareZero k ι) g.hom.left.hom)).trans
        (wordHom_naturality k ι g)
    | right i j g =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : g = 𝟙 0 := Subsingleton.elim _ _
      change (shapeCone.{u} ⋙ squareZeroStage k ι).map (𝟙 (Join.right 0)) ≫ _ =
        _ ≫ (wordCone k ι).map (𝟙 (Join.right 0))
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | edge a j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (Category.comp_id _).trans (ObjectProperty.hom_ext _ ?_)
      refine Eq.trans ?_ (wordHom_comp_tensorCocone k ι a).symm
      exact (congrArg (linearStage _ _).map (Stage.hom_ext (Category.comp_id _))).trans
        (linearStage_map_cross _ _ a.obj.hom)

/-- The coordinates at the words are coCartesian. -/
theorem isCoCartesianEdge_toWordCone [CharZero k] (z : Join Shapes.{u} (Fin 1)) :
    IsCoCartesianEdge (connectiveVectProj k)
      ((zeroTupleForms k).app (op ⦋1⦌) (ComposableArrows.mk₁ ((toWordCone k ι).app z))) := by
  refine isCoCartesianEdge_zeroTupleForms _ ?_
  cases z with
  | left a =>
    exact isCoCartesianEdge_moduleTupleHom (indexMap a.obj.hom) _
      fun j => bijective_lift_wordCoords (mem_fibre_hom a j)
  | right j =>
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact isCoCartesianEdge_of_isIso (𝟙 _)

/-- The shapes are small. -/
theorem small_nerve_shapes (n : SimplexCategoryᵒᵖ) : Small.{u} ((nerve Shapes.{u}).obj n) := by
  have : Countable FinPtd.{u + 1} := inferInstanceAs (Countable (ULift ℕ))
  have : ∀ a a' : FinPtd.{u + 1}, Countable (a ⟶ a') := fun a a' ↦
    inferInstanceAs (Countable (Fin a.card → Option (Fin a'.card)))
  obtain ⟨_, _⟩ := countable_active (W := FinPtd.semiInert.{u + 1}) (act := FinPtd.active.{u + 1})
    (FinPtd.of.{u + 1} 1)
  have := countable_nerve_obj (C := Shapes.{u}) n
  exact Countable.toSmall _

variable [CharZero k]

/-- **The polynomials are the colimit at `{*, 1}`** of the diagram of the square-zero extension. -/
theorem isColimitOver_polynomialCone (hsm : IsSymmetricMonoidal (connectiveVectProj k))
    (hC : SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      (⟨connectiveVect k, connectiveVectProj k, hsm⟩ : SymmetricMonoidalInfinityCategory.{u + 1})) :
    IsColimitOver (connectiveVectProj k)
      (nerveMap (KanExtension.cone (Stage.IsBottom (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert)
          (ComposableArrows.mk₀
            ((Stage.top (fun _ : FinPtd.{u + 1} => True) FinPtd.semiInert).obj (FinPtd.of 1)))) ≫
        diagramChains (squareZeroStage k ι) ≫ zeroTupleForms k) := by
  have := quasicategory_connectiveComplexes k
  obtain ⟨hz⟩ := FinPtd.nonempty_isInitial_active_zero.{u + 1}
  have hsum := isColimitCocone_tensorCocone k ι (moduleComplexes k)
    (fun hL _ _ c hc => isColimitCocone_moduleComplexes_of_discrete hL c hc) (by
      obtain ⟨h, x, h₀, hh⟩ := hC.fibre_colimits small_nerve_shapes (NFin.pt 1)
        (diagramChains (tensorDiagram ι k) ≫ moduleComplexes k)
      exact ⟨h, x, h₀, hh⟩)
  have hword : IsColimitOver (connectiveVectProj k)
      (diagramChains (wordCone k ι) ≫ zeroTupleForms k) := by
    have h := isColimitOver_of_isColimitCocone_corolla hC hz small_nerve_shapes
      (F := diagramChains (coneOfCocone (tensorCocone ι k)) ≫ moduleComplexes k) ?_
    · exact h
    · rw [cylinder_diagramChains]
      exact hsum
  have hγ' : wordCone k ι ⋙ (IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k) =
      position Shapes.{u} 0 ⋙ Join.inclRight Shapes.{u} (Fin 1) ⋙ shapeCone.{u} ⋙
        Stage.proj _ _ := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' f => ?_
    · cases z <;> rfl
    · cases f <;> rfl
  have hγ : (shapeCone.{u} ⋙ squareZeroStage k ι) ⋙ (IsZeroTuple k).ι ⋙
      SemifreeOperators.toFinPtd (groundAlgebra k) = shapeCone.{u} ⋙ Stage.proj _ _ := by
    refine CategoryTheory.Functor.hext (fun z => ?_) fun z z' f => ?_
    · cases z <;> rfl
    · cases f <;> rfl
  have h := isColimitOver_of_strict_transport (p := (connectiveVectProj k :
      (connectiveVect k : SSet.{u + 1}) ⟶ nerve FinPtd.{u + 1}))
    (zeroTupleForms k) ((IsZeroTuple k).ι ⋙ SemifreeOperators.toFinPtd (groundAlgebra k))
    (zeroTupleForms_app_proj k) hsm.isCoCartesianFibration (shapeCone.{u} ⋙ Stage.proj _ _)
    (toWordCone k ι) (isCoCartesianEdge_toWordCone k ι) hγ hγ'
    (fun z => ?_) hword
  · have : Quasicategory NFin.{u + 1} :=
      inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
    refine (Reflective.isColimitOver_iff (hasReflections_isActiveBelow (fun _ => trivial)
      (not_isBottom_top _ _ (FinPtd.of 1)) fun f => FinPtd.factor f)).2 ?_
    refine (isColimitOver_comp_iff (activeBack _ FinPtd.semiInert FinPtd.active (fun _ => trivial)
      (FinPtd.of.{u + 1} 1)) (bijective_activeBack _ _ _ _ _)).1 ?_
    exact h
  · cases z with
    | left a => exact heq_of_eq (Category.comp_id a.obj.hom).symm
    | right j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl

end SymmetricPowers

end DerivedGeometry
