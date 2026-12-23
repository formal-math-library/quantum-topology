import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows

/-!
# The maps between strict base changes in the arrows between their sections

The cylinder of the maps between the base changes of two modules along a family of semifree
algebras under the ground is vertical over semifree algebras and pointed finite sets, so the
relative nerve of these maps goes to the arrows between the two sections.

## Main results

* `DerivedGeometry.StrictModels.cylinder_proj`: the cylinder is vertical.
* `DerivedGeometry.StrictModels.exists_comparison`: the map.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.StrictModels

open CoherentNerve (constSimplex enrichedFunctor_ext_of_sigma)
open CoherentNerve.StrictArrows (endObj)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type (u + 1)} [SmallCategory J]
  {A : J ⥤ SemifreeAlgebraMaps k}
  {φ : (Functor.const J).obj R ⟶ A ⋙ inducedFunctor _} {M N : SemifreeModule R.obj}

/-- The algebra part of the constant simplex at a map of base changes. -/
theorem algebra_constSimplex {i j : J} (g : i ⟶ j) (d : SimplexCategoryᵒᵖ) :
    ((moduleTuplesToAlgebras k).map _ _).app d
        (constSimplex ((strictFamily φ M ⋙ tupleConstantForms k).map g) d) =
      constSimplex ((A ⋙ algebraConstantForms k).map g) d :=
  Subtype.ext (Functor.functorHom_ext fun n _ => tupleExtension_algHom _ n)

/-- The algebra part of a value between two ends is constant. -/
theorem sigma_algebra_endApp (s t : Fin 2) (h : s ≤ t) {i j : J} (g : i ⟶ j)
    {d : SimplexCategoryᵒᵖ} (x : s = 0 → t = 1 → ((valueDiagram φ M N).obj j).obj d) :
    (⟨_, _, ((moduleTuplesToAlgebras k).map _ _).app d ((valueArrows φ M N).endApp s t h g x)⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
      ⟨_, _, constSimplex ((A ⋙ algebraConstantForms k).map g) d⟩ := by
  fin_cases s <;> fin_cases t
  · exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (algebra_constSimplex g d)
  · refine congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d)) ?_
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    refine Eq.trans (congrArg (_ ≫ ·) (moduleSimplices_algHom (A.obj j) (moduleAt φ M j)
      (moduleAt φ N j) (x rfl rfl).down n θ)) ?_
    exact (Category.comp_id _).trans (tupleExtension_algHom _ n)
  · exact absurd h (by decide)
  · exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (algebra_constSimplex g d)

/-- The ends have one module. -/
theorem index_endObj (s : Fin 2) (i : J) :
    SemifreeTuple.index (endObj (C := (moduleTuples k).Obj)
      (strictFamily φ M ⋙ tupleConstantForms k) (strictFamily φ N ⋙ tupleConstantForms k) s i) =
        InfinityCat.FinPtd.of 1 := by
  fin_cases s <;> rfl

/-- The map of positions of a value between two ends is the identity. -/
theorem heq_indexHom_endApp (s t : Fin 2) (h : s ≤ t) {i j : J} (g : i ⟶ j)
    {d : SimplexCategoryᵒᵖ} (x : s = 0 → t = 1 → ((valueDiagram φ M N).obj j).obj d)
    (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) :
    HEq (((valueArrows φ M N).endApp s t h g x).1.app n θ).indexHom
      (𝟙 (InfinityCat.FinPtd.of.{u} 1)) := by
  fin_cases s <;> fin_cases t
  · exact heq_of_eq (tupleExtension_indexHom _ n)
  · refine heq_of_eq (Eq.trans (congrArg (_ ≫ ·) (((mapSpaceIso (R := A.obj j)
      (moduleAt φ M j) (moduleAt φ N j)).inv.app d (x rfl rfl).down).2 n θ).2) ?_)
    exact (Category.comp_id _).trans (tupleExtension_indexHom _ n)
  · exact absurd h (by decide)
  · exact heq_of_eq (tupleExtension_indexHom _ n)

/-- The cylinder is constant on algebras. -/
theorem cylinder_algebra :
    (valueArrows φ M N).cylinder ≫ moduleFamilyToAlgebra k =
      snd _ _ ≫ Export.relativeNerve.proj _ ≫ strictSection φ M ≫ moduleFamilyToAlgebra k := by
  ext d ⟨t, z⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
  let z' : Export.RelativeNerveSimplex (valueDiagram φ M N) d.unop := z
  let τ := SSet.stdSimplex.asOrderHom t
  have hab := CoherentNerve.StrictArrows.down_le w
  refine (sigma_algebra_endApp (τ a.down) (τ b.down) (τ.monotone hab)
    (z'.chain.map (homOfLE hab)) (fun ha _ =>
      CoherentNerve.StrictArrows.crossValue z' τ w ha)).trans
      (Eq.symm ?_)
  refine congrArg (fun y => (⟨_, _, y⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d')) ?_
  refine Eq.trans ?_ (algebra_constSimplex (φ := φ) (M := M) (z'.chain.map (homOfLE hab)) d')
  exact congrArg (((moduleTuplesToAlgebras k).map _ _).app d') rfl

/-- The cylinder is constant on pointed finite sets. -/
theorem cylinder_toNFin :
    (valueArrows φ M N).cylinder ≫ moduleFamilyToNFin k =
      SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  ext d ⟨t, z⟩
  refine CategoryTheory.Functor.ext
    (fun i => congrArg (fun m : InfinityCat.FinPtd.{u} => InfinityCat.FinPtd.of.{u + 1} m.card)
      (index_endObj (φ := φ) (M := M) (N := N) _ _)) fun i j f => ?_
  let z' : Export.RelativeNerveSimplex (valueDiagram φ M N) d.unop := z
  let τ := SSet.stdSimplex.asOrderHom t
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj := (valueArrows φ M N).cylinder.app d (t, z)
  change (moduleTuplesToFinPtd k).map ((CoherentNerve.underlying F).map
    (CoherentNerve.edgePath _ _ (show ULift.up.{u} i ≤ ULift.up j from ULift.up_le.mpr
      (leOfHom f)))) = _
  refine (congrArg (moduleTuplesToFinPtd k).map (CoherentNerve.underlying_map F _)).trans ?_
  have key : ∀ {X Y : InfinityCat.FinPtd.{u}} (v : X ⟶ Y) {X' Y' : InfinityCat.FinPtd.{u + 1}}
      (hX : InfinityCat.FinPtd.of.{u + 1} X.card = X')
      (hY : Y' = InfinityCat.FinPtd.of.{u + 1} Y.card) (v' : X' ⟶ Y'),
      X = InfinityCat.FinPtd.of.{u} 1 → Y = InfinityCat.FinPtd.of.{u} 1 →
      HEq v (𝟙 (InfinityCat.FinPtd.of.{u} 1)) →
      X' = InfinityCat.FinPtd.of.{u + 1} 1 → HEq v' (𝟙 (InfinityCat.FinPtd.of.{u + 1} 1)) →
      (show InfinityCat.FinPtd.of.{u + 1} X.card ⟶ InfinityCat.FinPtd.of.{u + 1} Y.card from v) =
        eqToHom hX ≫ v' ≫ eqToHom hY := by
    intro X Y v X' Y' hX hY v' h₁ h₂ hv h₃ hv'
    subst h₁ h₂ h₃
    obtain rfl := eq_of_heq hv
    subst hY
    obtain rfl := eq_of_heq hv'
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  refine key _ _ _ _ (index_endObj _ _) (index_endObj _ _) ?_ rfl HEq.rfl
  exact heq_indexHom_endApp _ _ _ _ _ _ _

variable (φ M N) in
/-- **The cylinder is vertical.** -/
theorem cylinder_proj :
    (valueArrows φ M N).cylinder ≫ moduleFamilyProj k =
      snd _ _ ≫ Export.relativeNerve.proj _ ≫ strictSection φ M ≫ moduleFamilyProj k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (cylinder_algebra.trans ?_))
    simp only [moduleFamilyProj, Category.assoc, lift_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (cylinder_toNFin.trans (Eq.symm ?_)))
    simp only [moduleFamilyProj, Category.assoc, lift_snd, strictSection_toNFin, SSet.comp_const]

variable (φ M N) in
/-- **The map from the maps between base changes to the arrows between the sections.** -/
theorem exists_comparison :
    ∃ m : Export.relativeNerve (valueDiagram φ M N) ⟶
        InfinityCat.sectionArrows (moduleFamilyProj k) (strictSection φ M) (strictSection φ N),
      m ≫ InfinityCat.sectionArrows.proj _ _ _ = Export.relativeNerve.proj _ ∧
        InfinityCat.sectionArrows.arrow m = (valueArrows φ M N).cylinder := by
  refine InfinityCat.sectionArrows.exists_lift _ _ ?_ ?_ (cylinder_proj φ M N)
  · exact (valueArrows φ M N).lift_zero_cylinder
  · exact (valueArrows φ M N).lift_one_cylinder

end DerivedGeometry.StrictModels
