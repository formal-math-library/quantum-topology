import Canon.Lemmas.DerivedGeometry.RanContractible.MapArrows
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows

/-!
# The maps between base changes in the arrows between the two sections

The cylinder of the maps between the base changes of two complexes along a family of semifree
algebras is vertical over the semifree algebras and the pointed finite sets, so it gives a map
from their relative nerve to the arrows between the two sections, over the nerve of the family.

## Main results

* `DerivedGeometry.RanContractible.cylinder_proj`: the cylinder is vertical.
* `DerivedGeometry.RanContractible.exists_comparison`: the map.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry.RanContractible

open CoherentNerve (StrictArrows constSimplex enrichedFunctor_ext_of_sigma)
open CoherentNerve.StrictArrows (endObj)

variable {k : Type u} [CommRing k] {V W : SemifreeModule (groundAlgebra k).obj}
  {J : Type (u + 1)} [Category.{u} J] {ι : J ⥤ CommDGAlgCat.{u} k}
  {hι : ∀ j, IsSemifree (ι.obj j)}

/-- The sections of a complex along the family, in the family of modules. -/
abbrev familySection (V : SemifreeModule (groundAlgebra k).obj) (ι : J ⥤ CommDGAlgCat.{u} k)
    (hι : ∀ j, IsSemifree (ι.obj j)) : nerve (ULiftHom.{u + 1} J) ⟶ moduleFamily k :=
  CoherentNerve.nerveToCoherent (baseChangeFamily V ι hι)

/-- A constant simplex at a map of base changes has the map of algebras as algebra part. -/
theorem algebra_constSimplex {i j : ULiftHom.{u + 1} J} (g : i ⟶ j) (d : SimplexCategoryᵒᵖ) :
    ((moduleTuplesToAlgebras k).map _ _).app d
        (constSimplex ((baseChangeFamily V ι hι).map g) d) =
      constSimplex ((semifreeFamily ι hι).map (ULiftHom.down.map g)) d :=
  Subtype.ext (Functor.functorHom_ext fun _ _ => rfl)

/-- The algebra part of a value between two ends is constant. -/
theorem sigma_algebra_endApp (s t : Fin 2) (h : s ≤ t) {i j : ULiftHom.{u + 1} J} (g : i ⟶ j)
    {d : SimplexCategoryᵒᵖ} (x : s = 0 → t = 1 → ((mapDiagram V W ι).obj j).obj d) :
    (⟨_, _, ((moduleTuplesToAlgebras k).map _ _).app d ((mapArrows V W ι hι).endApp s t h g x)⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
      ⟨_, _, constSimplex ((semifreeFamily ι hι).map (ULiftHom.down.map g)) d⟩ := by
  fin_cases s <;> fin_cases t
  · exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (algebra_constSimplex g d)
  · refine congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d)) ?_
    refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
    exact (congrArg (_ ≫ ·) (tupleSimplices_algHom V W
      ⟨ι.obj (ULiftHom.objDown j), hι _⟩ (x rfl rfl).down n θ)).trans (Category.comp_id _)
  · exact absurd h (by decide)
  · exact congrArg (fun z => (⟨_, _, z⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d))
      (algebra_constSimplex g d)

/-- The ends have one module. -/
theorem index_endObj (s : Fin 2) (i : ULiftHom.{u + 1} J) :
    SemifreeTuple.index
      (endObj (C := (moduleTuples k).Obj) (baseChangeFamily V ι hι) (baseChangeFamily W ι hι) s i) =
        InfinityCat.FinPtd.of 1 := by
  fin_cases s <;> rfl

/-- The map of positions of a value between two ends is the identity. -/
theorem heq_indexHom_endApp (s t : Fin 2) (h : s ≤ t) {i j : ULiftHom.{u + 1} J} (g : i ⟶ j)
    {d : SimplexCategoryᵒᵖ} (x : s = 0 → t = 1 → ((mapDiagram V W ι).obj j).obj d)
    (n : SimplexCategoryᵒᵖ) (θ : d ⟶ n) :
    HEq (((mapArrows V W ι hι).endApp s t h g x).1.app n θ).indexHom
      (𝟙 (InfinityCat.FinPtd.of.{u} 1)) := by
  fin_cases s <;> fin_cases t
  · exact HEq.rfl
  · refine heq_of_eq ((congrArg (_ ≫ ·) (((mapSpaceIso (R := ⟨ι.obj (ULiftHom.objDown j), hι _⟩)
      (coefficients V (ι.obj (ULiftHom.objDown j)))
      (coefficients W (ι.obj (ULiftHom.objDown j)))).inv.app d (x rfl rfl).down).2 n θ).2).trans
      (Category.comp_id _))
  · exact absurd h (by decide)
  · exact HEq.rfl

/-- The cylinder is constant on algebras. -/
theorem cylinder_algebra :
    (mapArrows V W ι hι).cylinder ≫ moduleFamilyToAlgebra k =
      snd _ _ ≫ Export.relativeNerve.proj _ ≫ familySection V ι hι ≫
        moduleFamilyToAlgebra k := by
  ext d ⟨t, z⟩
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
  let z' : Export.RelativeNerveSimplex (mapDiagram V W ι) d.unop := z
  let τ := SSet.stdSimplex.asOrderHom t
  have hab := CoherentNerve.StrictArrows.down_le w
  refine (sigma_algebra_endApp (hι := hι) (τ a.down) (τ b.down) (τ.monotone hab)
    (z'.chain.map (homOfLE hab)) (fun ha _ => CoherentNerve.StrictArrows.crossValue z' τ w ha)).trans
      (Eq.symm ?_)
  refine congrArg (fun y => (⟨_, _, y⟩ : Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d')) ?_
  refine Eq.trans ?_ (algebra_constSimplex (V := V) (hι := hι) (z'.chain.map (homOfLE hab)) d')
  exact congrArg (((moduleTuplesToAlgebras k).map _ _).app d') rfl

/-- The cylinder is constant on pointed finite sets. -/
theorem cylinder_toNFin :
    (mapArrows V W ι hι).cylinder ≫ moduleFamilyToNFin k =
      SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
  ext d ⟨t, z⟩
  refine CategoryTheory.Functor.ext
    (fun i => congrArg (fun m : InfinityCat.FinPtd.{u} => InfinityCat.FinPtd.of.{u + 1} m.card)
      (index_endObj (V := V) (W := W) (hι := hι) _ _)) fun i j f => ?_
  let z' : Export.RelativeNerveSimplex (mapDiagram V W ι) d.unop := z
  let τ := SSet.stdSimplex.asOrderHom t
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
      (moduleTuples k).Obj := (mapArrows V W ι hι).cylinder.app d (t, z)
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
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  refine key _ _ _ _ (index_endObj _ _) (index_endObj _ _) ?_ rfl HEq.rfl
  exact heq_indexHom_endApp _ _ _ _ _ _ _

variable (V W ι hι) in
/-- **The cylinder is vertical.** -/
theorem cylinder_proj :
    (mapArrows V W ι hι).cylinder ≫ moduleFamilyProj k =
      snd _ _ ≫ Export.relativeNerve.proj _ ≫ familySection V ι hι ≫ moduleFamilyProj k := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (cylinder_algebra.trans ?_))
    simp only [moduleFamilyProj, Category.assoc, lift_fst]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (cylinder_toNFin.trans (Eq.symm ?_)))
    simp only [moduleFamilyProj, Category.assoc, lift_snd]
    have h : familySection V ι hι ≫ moduleFamilyToNFin k =
        SSet.const (InfinityCat.NFin.pt.{u + 1} 1) := by
      ext d x
      refine CategoryTheory.Functor.ext (fun i => rfl) fun i j f => ?_
      rfl
    rw [h, SSet.comp_const, SSet.comp_const]

variable (V W ι hι) in
/-- **The map from the maps between base changes to the arrows between the sections.** -/
theorem exists_comparison :
    ∃ m : Export.relativeNerve (mapDiagram V W ι) ⟶
        InfinityCat.sectionArrows (moduleFamilyProj k) (familySection V ι hι)
          (familySection W ι hι),
      m ≫ InfinityCat.sectionArrows.proj _ _ _ = Export.relativeNerve.proj _ ∧
        InfinityCat.sectionArrows.arrow m = (mapArrows V W ι hι).cylinder := by
  refine InfinityCat.sectionArrows.exists_lift _ _ ?_ ?_ (cylinder_proj V W ι hι)
  · exact (mapArrows V W ι hι).lift_zero_cylinder
  · exact (mapArrows V W ι hι).lift_one_cylinder

end DerivedGeometry.RanContractible
