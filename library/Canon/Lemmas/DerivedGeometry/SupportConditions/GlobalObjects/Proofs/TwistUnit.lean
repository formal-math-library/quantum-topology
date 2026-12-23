import Canon.Lemmas.CategoryTheory.FiberedCategory.CocartesianComparison
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CylinderFamily
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.Proofs.UnitResolution
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# The unit modules along a homotopy from models are the pushed rings

Over a homotopy from models of a diagram of rings the unit modules of the algebras form a family
with coCartesian components, and at the start they are the resolved rings, strictly naturally.
So at the end they are the pushed rings, naturally in the index.

## Main results

* `DerivedGeometry.unitSection_comp_moduleFamilyProj`: the family of unit modules.
* `DerivedGeometry.exists_unit_comparison`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat
open Limits (pullback)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

/-- Lifts from ends identified along an invertible transformation have identified targets. -/
theorem exists_natIso_of_transformation {𝒮 𝒳 C : Type*} [Category 𝒮] [Category 𝒳] [Category C]
    (π : 𝒳 ⥤ 𝒮) {P Q : C ⥤ 𝒮} (θ : P ⟶ Q) {A A₀ B₀ B A' B' : C ⥤ 𝒳} (hl : A = A₀) (t : A₀ ⟶ B₀)
    (hr : B₀ = B) (hlift : ∀ c, π.IsHomLift (𝟙 (P.obj c)) (t.app c))
    (hiso : ∀ c, IsIso (t.app c)) (a : A ⟶ A') (b : B ⟶ B')
    (ha : ∀ c, π.IsStronglyCocartesian (θ.app c) (a.app c))
    (hb : ∀ c, π.IsStronglyCocartesian (θ.app c) (b.app c))
    (hA : ∀ {c c' : C} (f : c ⟶ c'), π.IsHomLift (Q.map f) (A'.map f))
    (hB : ∀ {c c' : C} (f : c ⟶ c'), π.IsHomLift (Q.map f) (B'.map f)) :
    ∃ ν : A' ≅ B', (∀ c, a.app c ≫ ν.hom.app c = eqToHom (Functor.congr_obj hl c) ≫ t.app c ≫
        eqToHom (Functor.congr_obj hr c) ≫ b.app c) ∧
      ∀ c, π.IsHomLift (𝟙 (Q.obj c)) (ν.hom.app c) := by
  subst hl hr
  have : IsIso t := NatIso.isIso_of_isIso_app _
  obtain ⟨ν, hν', hν⟩ := Functor.exists_natIso_of_isStronglyCocartesian π θ (asIso t) hlift a b ha
    hb hA hB
  exact ⟨ν, fun c => by simpa using NatTrans.congr_app hν' c, hν⟩

variable {k : Type u} [Field k] [CharZero k] {J : Type (u + 1)} [SmallCategory J]

omit [CharZero k] in
/-- The unit modules lie over their algebras and one point. -/
theorem unitSection_comp_moduleFamilyProj (H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k) :
    (H ≫ unitSection k) ≫ moduleFamilyProj k =
      lift (nerveMap (𝟭 J) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)) := by
  rw [moduleFamilyProj, comp_lift, Category.assoc, Category.assoc, unitSection_algebra,
    unitSection_toNFin, Category.comp_id, comp_const]
  rw [show nerveMap (𝟭 J) = 𝟙 (nerve J) from rfl, id_whiskerRight, Category.id_comp]

/-- A diagram of pairs, as a map to the family of modules. -/
def pairFamily {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k) :
    nerve K ⟶ moduleFamily k :=
  CoherentNerve.nerveToCoherent (P ⋙ SemifreePair.toTuples k ⋙ tupleConstantForms k)

omit [CharZero k] in
/-- Restricting a diagram of pairs. -/
theorem nerveMap_pairFamily {K L : Type (u + 1)} [SmallCategory K] [SmallCategory L] (F : K ⥤ L)
    (P : L ⥤ SemifreePair k) : nerveMap F ≫ pairFamily P = pairFamily (F ⋙ P) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg CoherentNerve.ofOrderFunctor rfl

omit [CharZero k] in
/-- Restricting a diagram of modules. -/
theorem nerveMap_sectionMap {K L : Type (u + 1)} [SmallCategory K] [SmallCategory L] (F : K ⥤ L)
    (D : L ⥤ DGModulePair k) :
    nerveMap F ≫ DGModulePair.sectionMap D = pairFamily (F ⋙ D ⋙ DGModulePair.resolution k) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    congrArg CoherentNerve.ofOrderFunctor rfl

omit [CharZero k] in
/-- The edges of a diagram of pairs are the edges of its maps. -/
theorem pairFamily_app_one {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k)
    {i j : K} (f : i ⟶ j) :
    (pairFamily P).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = SemifreePair.edge (P.map f) :=
  congrArg (fun y => CoherentNerve.ofOrderFunctor (CoherentNerve.down.{u} 1 ⋙ y))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

omit [CharZero k] in
/-- A diagram of pairs lies over the chains of its algebras. -/
theorem pairFamily_algebra {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k) :
    pairFamily P ≫ moduleFamilyToAlgebra k =
      CoherentNerve.nerveToCoherent
        ((P ⋙ SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k) ⋙ algebraConstantForms k) := by
  ext d x
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext e σ
  refine Subtype.ext (Functor.functorHom_ext fun n θ => ?_)
  exact tupleExtension_algHom _ n

omit [CharZero k] in
/-- A diagram of pairs lies over the set with one point. -/
theorem pairFamily_toNFin {K : Type (u + 1)} [SmallCategory K] (P : K ⥤ SemifreePair k) :
    pairFamily P ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j g => heq_of_eq ?_
  exact tupleExtension_indexHom _ (op ⦋0⦌)

omit [CharZero k] in
/-- Along strict families the unit modules are the unit pairs. -/
theorem nerveToCoherent_unitSection {K : Type (u + 1)} [SmallCategory K]
    (F : K ⥤ SemifreeAlgebraMaps k) :
    CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k) ≫ unitSection k =
      pairFamily (F ⋙ SemifreePair.unitPairs k) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let x' : ComposableArrows K d.unop.len := x
  refine (CoherentNerve.ofOrderFunctor_comp_enriched (unitFunctor k)
    (CoherentNerve.down.{u} _ ⋙ x' ⋙ F ⋙ algebraConstantForms k)).trans ?_
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  exact congrArg (fun G : SemifreeAlgebraMaps k ⥤ (moduleTuples k).Obj =>
    CoherentNerve.down.{u} _ ⋙ x' ⋙ F ⋙ G) (CategoryTheory.Functor.hext (fun _ => rfl)
      fun R S φ => heq_of_eq (SemifreePair.map_tupleConstantForms_unitPairMap φ).symm :
      algebraConstantForms k ⋙ CoherentNerve.underlying (unitFunctor k) =
        (SemifreePair.unitPairs k ⋙ SemifreePair.toTuples k) ⋙ tupleConstantForms k)

variable {r : J ⥤ CommAlgCat.{u} k} {F : J ⥤ SemifreeAlgebraMaps k}
  (π : F ⋙ inducedFunctor _ ⟶ r ⋙ degreeZeroAlgebras k)

/-- The models and the resolved rings with the map between them, as pairs. -/
def unitPairPath : J × ULift.{u + 1} (Fin 2) ⥤ SemifreePair k :=
  Functor.uncurry.obj (CoherentNerve.down.{u + 1} 1 ⋙
    ComposableArrows.mk₁ (IndexedModule.unitTransformation π)).flip

omit [CharZero k] in
/-- They lie over the models. -/
theorem unitPairPath_toAlgebra :
    unitPairPath π ⋙ SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k =
      CategoryTheory.Prod.fst J _ ⋙ F := by
  refine CategoryTheory.Functor.hext (fun x => ?_) fun x y f => ?_
  · obtain ⟨j, ⟨i⟩⟩ := x
    fin_cases i <;> rfl
  · obtain ⟨j, ⟨i⟩⟩ := x
    obtain ⟨j', ⟨i'⟩⟩ := y
    fin_cases i <;> fin_cases i'
    · refine heq_of_eq ?_
      change (SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k).map
        ((F ⋙ SemifreePair.unitPairs k).map f.1 ≫ 𝟙 _) = F.map f.1
      rw [Category.comp_id]
      rfl
    · refine heq_of_eq ?_
      change (SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k).map
        ((F ⋙ SemifreePair.unitPairs k).map f.1 ≫
          (IndexedModule.unitTransformation π).app j') = F.map f.1
      exact InducedCategory.hom_ext (InducedCategory.hom_ext (Category.comp_id _))
    · exact absurd (show (1 : Fin 2) ≤ 0 from
        (leOfHom f.2 : ULift.up.{u + 1} (1 : Fin 2) ≤ ULift.up 0)) (by decide)
    · refine heq_of_eq ?_
      change (SemifreePair.toTuples k ⋙ SemifreeTuples.toAlgebra k).map
        ((IndexedModule.ringSection r ⋙ IndexedModule.toPair π ⋙
          DGModulePair.resolution k).map f.1 ≫ 𝟙 _) = F.map f.1
      rw [Category.comp_id]
      rfl

omit [CharZero k] in
/-- At the start are the models. -/
theorem sectL_zero_unitPairPath :
    CategoryTheory.Prod.sectL J (ULift.up 0) ⋙ unitPairPath π =
      F ⋙ SemifreePair.unitPairs k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j θ => heq_of_eq <| by
    exact Category.comp_id ((F ⋙ SemifreePair.unitPairs k).map θ)

omit [CharZero k] in
/-- At the end are the resolved rings. -/
theorem sectL_one_unitPairPath :
    CategoryTheory.Prod.sectL J (ULift.up 1) ⋙ unitPairPath π =
      IndexedModule.ringSection r ⋙ IndexedModule.toPair π ⋙ DGModulePair.resolution k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun i j θ => heq_of_eq <| by
    exact Category.comp_id ((IndexedModule.ringSection r ⋙ IndexedModule.toPair π ⋙
      DGModulePair.resolution k).map θ)

omit [CharZero k] in
/-- Along the interval are the maps to the resolved rings. -/
theorem unitPairPath_cylinderArrow (j : J) :
    (unitPairPath π).map (cylinderArrow J j) =
      SemifreePair.ofHom (R := F.obj j) (IndexedModule.unitToResolved π j) := by
  change (F ⋙ SemifreePair.unitPairs k).map (𝟙 j) ≫
    (IndexedModule.unitTransformation π).app j = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

variable {H : nerve J ⊗ Δ[1] ⟶ DGAlgebra k}
  (h₀ : ι₀ ≫ H = CoherentNerve.nerveToCoherent (F ⋙ algebraConstantForms k))

omit [CharZero k] in
/-- They form a family of single modules. -/
theorem range_le_unitPairPath :
    Subcomplex.range (pairFamily (unitPairPath π)) ≤
      InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) :=
  range_le_fibre _ _ _ (pairFamily_toNFin _)

/-- The start, in the family over the cylinder. -/
def unitPairMap₀ : nerve (J × ULift.{u + 1} (Fin 2)) ⟶ cylinderFamily H :=
  pullback.lift (Subcomplex.lift _ (range_le_unitPairPath π))
    (nerveMap (CategoryTheory.Prod.fst J _ ⋙ CategoryTheory.Prod.sectL J (ULift.up 0))) (by
      change Subcomplex.lift _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι ≫
          moduleFamilyToAlgebra k = _
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ moduleFamilyToAlgebra k) (Subcomplex.lift_ι _ _)).trans ?_
      refine (pairFamily_algebra _).trans ?_
      rw [unitPairPath_toAlgebra]
      change _ = nerveMap (CategoryTheory.Prod.fst J _) ≫
          nerveMap (CategoryTheory.Prod.sectL J (ULift.up 0)) ≫ (nerveCylinderIso J).hom ≫ H
      rw [reassoc_of% (nerveMap_sectL_zero_nerveCylinderIso J), h₀]
      rfl)

omit [CharZero k] in
/-- Its values. -/
theorem unitPairMap₀_fst :
    unitPairMap₀ π h₀ ≫ pullback.fst _ _ ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      pairFamily (unitPairPath π) := by
  rw [unitPairMap₀, pullback.lift_fst_assoc, Subcomplex.lift_ι]

omit [CharZero k] in
/-- It lies over the start. -/
theorem unitPairMap₀_proj :
    unitPairMap₀ π h₀ ≫ cylinderProj H =
      nerveMap (CategoryTheory.Prod.fst J _ ⋙ CategoryTheory.Prod.sectL J (ULift.up 0)) :=
  pullback.lift_snd _ _ _

variable (hπ : ∀ j, IsHomologyBijective (π.app j))
  {G : nerve (IndexedModule r) ⊗ Δ[1] ⟶ moduleFamily k}
  (hG : G ≫ moduleFamilyProj k =
    lift (nerveMap (IndexedModule.proj r) ▷ Δ[1] ≫ H) (SSet.const (NFin.pt.{u + 1} 1)))
  (hG₀ : ι₀ ≫ G = DGModulePair.sectionMap (IndexedModule.toPair π))
  (hGc : ∀ x : (nerve (IndexedModule r)) _⦋0⦌, IsCoCartesianEdge (moduleFamilyProj k)
    (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))

omit [CharZero k] in
include h₀ in
/-- The unit modules start at the pairs of the models. -/
theorem sectL_zero_cylinderFunctor_unit :
    CategoryTheory.Prod.sectL J (ULift.up 0) ⋙
        cylinderFunctor (unitSection_comp_moduleFamilyProj H) =
      CategoryTheory.Prod.sectL J (ULift.up 0) ⋙ nerveHoFunctor (unitPairMap₀ π h₀) := by
  rw [cylinderFunctor, comp_nerveHoFunctor, comp_nerveHoFunctor]
  refine congrArg nerveHoFunctor (cylinderFamily_hom_ext ?_ ?_)
  · rw [Category.assoc, toCylinder_fst, Category.assoc, unitPairMap₀_fst,
      reassoc_of% (nerveMap_sectL_zero_nerveCylinderIso J), reassoc_of% h₀,
      nerveMap_pairFamily, sectL_zero_unitPairPath]
    exact nerveToCoherent_unitSection F
  · rw [Category.assoc, toCylinder_proj, Category.assoc, unitPairMap₀_proj]
    rfl

omit [CharZero k] in
include hG₀ in
/-- The pushed rings start at the resolved rings. -/
theorem sectL_one_unitPairMap₀ :
    CategoryTheory.Prod.sectL J (ULift.up 1) ⋙ nerveHoFunctor (unitPairMap₀ π h₀) =
      IndexedModule.ringSection r ⋙ CategoryTheory.Prod.sectL _ (ULift.up 0) ⋙
        cylinderFunctor hG := by
  rw [cylinderFunctor, comp_nerveHoFunctor, comp_nerveHoFunctor, comp_nerveHoFunctor]
  refine congrArg nerveHoFunctor (cylinderFamily_hom_ext ?_ ?_)
  · rw [Category.assoc, unitPairMap₀_fst, Category.assoc, Category.assoc, toCylinder_fst,
      reassoc_of% (nerveMap_sectL_zero_nerveCylinderIso (IndexedModule r)), hG₀,
      nerveMap_pairFamily, sectL_one_unitPairPath, nerveMap_sectionMap]
  · rw [Category.assoc, unitPairMap₀_proj, Category.assoc, Category.assoc, toCylinder_proj]
    rfl

omit [CharZero k] in
/-- Along the interval are the edges of the maps to the resolved rings. -/
theorem unitPairMap₀_cylinderArrow (j : J) :
    (pullback.fst _ _ ≫ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι).app
        (op ⦋1⦌) ((unitPairMap₀ π h₀).app (op ⦋1⦌) (ComposableArrows.mk₁ (cylinderArrow J j))) =
      SemifreePair.edge (SemifreePair.ofHom (R := F.obj j)
        (IndexedModule.unitToResolved π j)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (unitPairMap₀_fst π h₀) (op ⦋1⦌))
    (ComposableArrows.mk₁ (cylinderArrow J j))).trans ?_
  exact (pairFamily_app_one _ _).trans (congrArg SemifreePair.edge (unitPairPath_cylinderArrow π j))

include h₀ hπ hG₀ hGc in
/-- **At the end the unit modules are the pushed rings**, naturally, compatibly with the maps to
the resolved rings at the start. -/
theorem exists_unit_comparison :
    ∃ e : CategoryTheory.Prod.sectL J (ULift.up 1) ⋙
          cylinderFunctor (unitSection_comp_moduleFamilyProj H) ≅
        IndexedModule.ringSection r ⋙ CategoryTheory.Prod.sectL _ (ULift.up 1) ⋙
          cylinderFunctor hG,
      (∀ j, (cylinderFunctor (unitSection_comp_moduleFamilyProj H)).map (cylinderArrow J j) ≫
          e.hom.app j =
        eqToHom (Functor.congr_obj (sectL_zero_cylinderFunctor_unit π h₀) j) ≫
          (nerveHoFunctor (unitPairMap₀ π h₀)).map (cylinderArrow J j) ≫
            eqToHom (Functor.congr_obj (sectL_one_unitPairMap₀ π h₀ hG hG₀) j) ≫
              (cylinderFunctor hG).map
                (cylinderArrow (IndexedModule r) ((IndexedModule.ringSection r).obj j))) ∧
        ∀ j, (indexFunctor (cylinderProj H)).IsHomLift (𝟙 (j, ULift.up 1)) (e.hom.app j) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_dgAlgebra k
  have := quasicategory_cylinderFamily H
  have := quasicategory_tensorObj (DGAlgebra k) NFin.{u + 1}
  let hU := unitSection_comp_moduleFamilyProj H
  let P := nerveHoFunctor (unitPairMap₀ π h₀)
  have hl := sectL_zero_cylinderFunctor_unit π h₀
  have hr := sectL_one_unitPairMap₀ π h₀ hG hG₀
  -- the transformation at the start is invertible
  have hlift : ∀ j, (indexFunctor (cylinderProj H)).IsHomLift (𝟙 (j, ULift.up 0))
      (P.map (cylinderArrow J j)) := fun j =>
    isHomLift_homMk _ _ _ ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (unitPairMap₀_proj π h₀) (op ⦋1⦌))
        (nerve.edgeMk (cylinderArrow J j)).edge).trans
      (ComposableArrows.ext₁ (G := ComposableArrows.mk₁ (𝟙 (j, ULift.up 0))) rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hiso : ∀ j, IsIso (P.map (cylinderArrow J j)) := fun j => by
    have : (indexFunctor (cylinderProj H)).IsStronglyCocartesian (𝟙 (j, ULift.up 0))
        (P.map (cylinderArrow J j)) := by
      refine isStronglyCocartesian_nerveHoFunctor_map (unitPairMap₀_proj π h₀) (cylinderArrow J j)
        (isCoCartesianEdge_cylinderFamily H ?_)
      refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) ?_).mpr
        (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_moduleFamilyProj k)
          (Edge.mk' (SemifreePair.edge (SemifreePair.ofHom (R := F.obj j)
            (IndexedModule.unitToResolved π j))))
          (SemifreePair.isInvertibleEdge_edge_ofHom
            (IndexedModule.quasiIsomorphisms_unitToResolved π hπ j)))
      exact unitPairMap₀_cylinderArrow π h₀ j
    exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (indexFunctor (cylinderProj H))
      (𝟙 (j, ULift.up (0 : Fin 2))) _
  obtain ⟨e, hc, he⟩ := exists_natIso_of_transformation
    (indexFunctor (cylinderProj H)) (cylinderTrans J) hl (Functor.whiskerRight (cylinderTrans J) P)
    hr hlift hiso
    (Functor.whiskerRight (cylinderTrans J) (cylinderFunctor hU))
    (Functor.whiskerLeft (IndexedModule.ringSection r)
      (Functor.whiskerRight (cylinderTrans (IndexedModule r)) (cylinderFunctor hG)))
    (fun j => isStronglyCocartesian_cylinderArrow hU j (by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact isCoCartesianEdge_unitSection _))
    (fun j => isStronglyCocartesian_cylinderArrow hG ((IndexedModule.ringSection r).obj j)
      (hGc _))
    (fun f => isHomLift_cylinderFunctor_map hU
      ((CategoryTheory.Prod.sectL J (ULift.up.{u + 1} (1 : Fin 2))).map f))
    (fun f => by
      have h := isHomLift_cylinderFunctor_map hG ((CategoryTheory.Prod.sectL _
        (ULift.up.{u + 1} (1 : Fin 2))).map ((IndexedModule.ringSection r).map f))
      exact h)
  exact ⟨e, hc, he⟩

end DerivedGeometry
