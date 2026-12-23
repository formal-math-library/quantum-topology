import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.Lemmas.ComplementaryLemmas.FibrationsOver
import Canon.Lemmas.ComplementaryLemmas.SegalSuspension.Basic
import Canon.Topology.Category.DeltaGenerated.ModelCategory
import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The suspension of a discrete commutative group

The suspension of a discrete commutative group `A` is a category with two objects and `A` as the set
of maps from the first to the second. It is a commutative group over the suspension of a point, the
category `0 → 1`.

## Main definitions

* `ComplementaryLemmas.suspensionFibration`: the suspension of `A` over the category `0 → 1`.
* `ComplementaryLemmas.suspensionMapsEquiv`: maps from a space over `0 → 1` to it are functions to `A`.
* `ComplementaryLemmas.suspensionGroup`: the suspension of `A` as a commutative group over `0 → 1`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory
open scoped DeltaGenerated.modelCategoryQuillen

noncomputable section

namespace ComplementaryLemmas

/-- A simplicial space as a 1-fold simplicial space. -/
abbrev oneFold (X : SimplicialObject DeltaGenerated.{0}) :
    NFoldSimplicialObject 1 DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ X

/-- A map of discrete spaces is a Serre fibration. -/
theorem serreFibrations_of_discrete {X Y : DeltaGenerated.{0}} [DiscreteTopology X]
    [DiscreteTopology Y] (f : X ⟶ Y) : DeltaGenerated.serreFibrations f := by
  refine fun n g H h => ⟨g.comp .fst, fun c => rfl, ContinuousMap.ext fun ⟨c, t⟩ => ?_⟩
  exact (h c).symm.trans (PreconnectedSpace.constant inferInstance
    (f := fun t : unitInterval => H (c, t)) (by fun_prop))

/-- A simplex of the category `0 → 1` that goes from `0` to `1`. -/
abbrev Crosses {n : ℕ} (p : ULift.{0} (Fin (n + 1) →o Fin 2)) : Prop :=
  p.down 0 < p.down (Fin.last _)

theorem apply_congr {A T : Type} {P : T → Prop} (u : ∀ t, PLift (P t) → A) {x y : T} (h : x = y)
    (i) : u x i = u y ⟨h ▸ i.down⟩ := by
  subst h
  rfl

/-- A simplex of a suspension as a pair of a simplex of `0 → 1` and a function to `A`. -/
theorem suspensionLevel_eq_mk {A : Type} {n : ℕ} (x : SuspensionLevel A n) {p} (h : x.1 = p) :
    x = ⟨p, fun i => x.2 ⟨h ▸ i.down⟩⟩ := by
  subst h
  rfl

section Shadow

variable {D D' : FibrationsOver (oneFold (suspension PUnit.{1}))}

variable (D) in
/-- The simplex of `0 → 1` beneath a point of a space over it. -/
def shadow (k) (d : D.obj.left.obj k) : ULift.{0} (Fin ((k 0).unop.len + 1) →o Fin 2) :=
  ((D.obj.hom.app k).hom.hom d : SuspensionLevel PUnit.{1} (k 0).unop.len).1

theorem shadow_map {k k' : Fin 1 → SimplexCategoryᵒᵖ} (f : k ⟶ k') (d : D.obj.left.obj k) :
    shadow D k' ((D.obj.left.map f).hom.hom d) =
      ⟨(shadow D k d).down.comp (f 0).unop.toOrderHom⟩ :=
  congrArg (fun g => (show SuspensionLevel PUnit.{1} _ from g.hom.hom d).1)
    (D.obj.hom.naturality f)

theorem shadow_comp (g : D ⟶ D') (k) (d : D.obj.left.obj k) :
    shadow D' k ((g.hom.left.app k).hom.hom d) = shadow D k d :=
  congrArg (fun g => (show SuspensionLevel PUnit.{1} _ from (g.app k).hom.hom d).1) (Over.w g.hom)

theorem Crosses.of_map {k k' : Fin 1 → SimplexCategoryᵒᵖ} (f : k ⟶ k') {d : D.obj.left.obj k}
    (h : Crosses (shadow D k' ((D.obj.left.map f).hom.hom d))) : Crosses (shadow D k d) := by
  rw [shadow_map] at h
  exact ((shadow D k d).down.monotone (Fin.zero_le _)).trans_lt
    (h.trans_le ((shadow D k d).down.monotone (Fin.le_last _)))

end Shadow

section Fibration

variable (A : Type) [TopologicalSpace A]

/-- The suspension of `A` over the suspension of a point. -/
def suspensionProj : oneFold (suspension A) ⟶ oneFold (suspension PUnit.{1}) :=
  Functor.whiskerLeft _ (suspensionMap (ContinuousMap.const _ PUnit.unit))

instance [DiscreteTopology A] (k) : DiscreteTopology ((oneFold (suspension A)).obj k) :=
  .of_continuous_injective (β := SuspensionLevel A (k 0).unop.len)
    (DeltaGenerated.coreflectorAdjunction.counit.app _).hom.continuous fun _ _ h => h

variable {A} in
theorem continuous_suspensionLevel_const (D : FibrationsOver (oneFold (suspension PUnit.{1}))) (k)
    (a : A) : Continuous fun d : D.obj.left.obj k =>
      (⟨shadow D k d, fun _ => a⟩ : SuspensionLevel A _) :=
  (continuous_of_discreteTopology (α := (oneFold (suspension PUnit.{1})).obj k)
    (f := fun x => (⟨(show SuspensionLevel PUnit.{1} _ from x).1, fun _ => a⟩ :
      SuspensionLevel A _))).comp (D.obj.hom.app k).hom.hom.continuous

variable [DiscreteTopology A]

/-- The suspension of `A` as a fibration over the suspension of a point. -/
def suspensionFibration : FibrationsOver (oneFold (suspension PUnit.{1})) :=
  ⟨Over.mk (suspensionProj A), fun k => serreFibrations_of_discrete
    (X := (oneFold (suspension A)).obj k) (Y := (oneFold (suspension PUnit.{1})).obj k) _⟩

variable {A}

theorem fst_suspensionFibration {D : FibrationsOver (oneFold (suspension PUnit.{1}))}
    (s : D ⟶ suspensionFibration A) (k) (d : D.obj.left.obj k) :
    ((s.hom.left.app k).hom.hom d : SuspensionLevel A (k 0).unop.len).1 = shadow D k d :=
  shadow_comp s k d

/-- Functions to the levels of a suspension that are combined pointwise are continuous. -/
theorem continuous_suspensionLevel {T : Type} [TopologicalSpace T] {n : ℕ}
    {p : T → ULift.{0} (Fin (n + 1) →o Fin 2)} {u v : ∀ t, PLift (Crosses (p t)) → A}
    (hu : Continuous fun t => (⟨p t, u t⟩ : SuspensionLevel A n))
    (hv : Continuous fun t => (⟨p t, v t⟩ : SuspensionLevel A n)) (op : A → A → A) :
    Continuous fun t => (⟨p t, fun h => op (u t h) (v t h)⟩ : SuspensionLevel A n) := by
  classical
  let F (x : SuspensionLevel A n × SuspensionLevel A n) : SuspensionLevel A n :=
    if h : x.1.1 = x.2.1 then ⟨x.1.1, fun i => op (x.1.2 i) (x.2.2 ⟨h ▸ i.down⟩)⟩ else x.1
  exact ((continuous_of_discreteTopology (f := F)).comp (hu.prodMk hv)).congr fun t => dif_pos rfl

end Fibration

section MappingSpace

open NFoldSimplicialObject

/-- The mapping spaces of a levelwise discrete space are discrete. -/
instance discreteTopology_homObject {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    [∀ k, DiscreteTopology (X.obj k)] (x y k) : DiscreteTopology ((homObject X x y).obj k) := by
  have hd (i : ℕ) : DiscreteTopology ((level X i).obj k) :=
    inferInstanceAs (DiscreteTopology (X.obj ((insertCoordinate 0).obj (op ⦋i⦌, k))))
  have h : Continuous fun p : homSpace X x y k => p.1.2.1 := by fun_prop
  have hc (c : C(unitInterval, (level X 0).obj k)) (s t) : c s = c t :=
    PreconnectedSpace.constant inferInstance c.continuous
  refine .of_continuous_injective (β := (level X 1).obj k)
    (h.comp (DeltaGenerated.coreflectorAdjunction.counit.app _).hom.continuous) fun p q h =>
      Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
        (Prod.ext h (ContinuousMap.ext fun t => ?_)))
  · exact (hc _ t 0).trans (p.2.1.trans (q.2.1.symm.trans (hc _ 0 t)))
  · exact (hc _ t 1).trans (p.2.2.2.2.trans (q.2.2.2.2.symm.trans (hc _ 1 t)))

variable (A : Type) [TopologicalSpace A]

/-- The maps from the first object of the suspension of `A` to the second. -/
def suspensionEdge (a : A) : (homObject (oneFold (suspension A)) (suspensionObj A 0)
    (suspensionObj A 1)).obj fun i => i.elim0 :=
  (⟨(.const _ (suspensionObj A 0), (⟨⟨OrderHom.id⟩, fun _ => a⟩ : SuspensionLevel A 1),
    .const _ (suspensionObj A 1)), suspensionLevel_ext rfl, suspensionLevel_ext rfl,
      suspensionLevel_ext rfl, suspensionLevel_ext rfl⟩ :
    homSpace (oneFold (suspension A)) (suspensionObj A 0) (suspensionObj A 1) fun i => i.elim0)

theorem eq_of_joined_suspensionEdge [DiscreteTopology A] {a b : A}
    (h : Joined (suspensionEdge A a) (suspensionEdge A b)) : a = b := by
  have := discreteTopology_homObject (oneFold (suspension A)) (suspensionObj A 0)
    (suspensionObj A 1) fun i => i.elim0
  obtain ⟨γ⟩ := h
  have h := γ.source.symm.trans
    ((PreconnectedSpace.constant inferInstance γ.continuous).trans γ.target)
  exact apply_congr (T := SuspensionLevel A 1) Sigma.snd
    (congrArg (fun p : homSpace (oneFold (suspension A)) _ _ _ => p.1.2.1) h) ⟨zero_lt_one⟩

end MappingSpace

section Group

variable (A : Type) [CommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  (D : FibrationsOver (oneFold (suspension PUnit.{1})))

/-- The maps from a space over `0 → 1` to the suspension of `A`, as functions to `A`. -/
def suspensionMaps : Subgroup (∀ k (d : D.obj.left.obj k), PLift (Crosses (shadow D k d)) → A) where
  carrier u := (∀ k, Continuous fun d => (⟨shadow D k d, u k d⟩ : SuspensionLevel A _)) ∧
    ∀ {k k'} (f : k ⟶ k') d h, u k' ((D.obj.left.map f).hom.hom d) h = u k d ⟨.of_map f h.down⟩
  mul_mem' hu hv := ⟨fun k => continuous_suspensionLevel (hu.1 k) (hv.1 k) (· * ·),
    fun f d h => congrArg₂ (· * ·) (hu.2 f d h) (hv.2 f d h)⟩
  one_mem' := ⟨fun k => (continuous_suspensionLevel_const D k 1).congr fun _ => rfl,
    fun _ _ _ => rfl⟩
  inv_mem' hu := ⟨fun k => continuous_suspensionLevel (hu.1 k) (hu.1 k) fun a _ => a⁻¹,
    fun f d h => congrArg _ (hu.2 f d h)⟩

variable {A D} {D' : FibrationsOver (oneFold (suspension PUnit.{1}))}

/-- Maps to the suspension of `A` over `0 → 1` are functions to `A`. -/
def suspensionMapsEquiv : (D ⟶ suspensionFibration A) ≃ suspensionMaps A D where
  toFun s := ⟨fun k d h => ((s.hom.left.app k).hom.hom d : SuspensionLevel A (k 0).unop.len).2
      ⟨(fst_suspensionFibration s k d).symm ▸ h.down⟩,
    fun k => ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.of
      (SuspensionLevel A (k 0).unop.len))).hom.continuous.comp
        (s.hom.left.app k).hom.hom.continuous).congr fun d =>
          suspensionLevel_eq_mk _ (fst_suspensionFibration s k d),
    fun {k k'} f d h => apply_congr (T := SuspensionLevel A (k' 0).unop.len) Sigma.snd
      (congrArg (fun g => g.hom.hom d) (s.hom.left.naturality f)) _⟩
  invFun u := ObjectProperty.homMk (Over.homMk
    { app k := ObjectProperty.homMk (TopCat.ofHom ⟨fun d =>
        (⟨shadow D k d, u.1 k d⟩ : SuspensionLevel A (k 0).unop.len),
          (continuous_of_discreteTopology (α := SuspensionLevel A (k 0).unop.len)
            (β := (oneFold (suspension A)).obj k) (f := id)).comp (u.2.1 k)⟩)
      naturality k k' f := by
        ext d
        exact (suspensionLevel_eq_mk ⟨shadow D k' _, u.1 k' _⟩ (shadow_map f d)).trans
          (congrArg (Sigma.mk _) (funext fun h => u.2.2 f d _)) })
  left_inv s := by
    ext k d
    exact (suspensionLevel_eq_mk _ (fst_suspensionFibration s k d)).symm
  right_inv u := rfl

variable (A) in
/-- Composition of functions to `A` with a map of spaces over `0 → 1`. -/
def suspensionMapsComp (g : D ⟶ D') : suspensionMaps A D' →* suspensionMaps A D where
  toFun u := ⟨fun k d h => u.1 k ((g.hom.left.app k).hom.hom d) ⟨shadow_comp g k d ▸ h.down⟩,
    fun k => ((u.2.1 k).comp (g.hom.left.app k).hom.hom.continuous).congr fun d =>
      suspensionLevel_eq_mk ⟨shadow D' k _, u.1 k _⟩ (shadow_comp g k d),
    fun {_ k'} f d _ => (apply_congr (u.1 k')
      (congrArg (fun g => g.hom.hom d) (g.hom.left.naturality f)) _).trans (u.2.2 f _ _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (A) in
/-- The commutative groups of maps to the suspension of `A`. -/
def suspensionMapsFunctor : (FibrationsOver (oneFold (suspension PUnit.{1})))ᵒᵖ ⥤ CommGrpCat where
  obj D := .of (suspensionMaps A D.unop)
  map g := CommGrpCat.ofHom (suspensionMapsComp A g.unop)

attribute [local instance] Over.cartesianMonoidalCategory

local instance : BraidedCategory (FibrationsOver (oneFold (suspension PUnit.{1}))) :=
  .ofCartesianMonoidalCategory

variable (A) in
/-- The suspension of a discrete commutative group as a commutative group over `0 → 1`. -/
def suspensionGroup : CommGrp (FibrationsOver (oneFold (suspension PUnit.{1}))) :=
  letI := CommGrpObj.ofRepresentableBy (suspensionFibration A) (suspensionMapsFunctor A)
    { homEquiv := suspensionMapsEquiv
      homEquiv_comp _ _ := rfl }
  { X := suspensionFibration A }

open scoped MonObj in
variable (A D) in
/-- The group of maps to the suspension of `A` is the group of functions to `A`. -/
def suspensionGroupEquiv : (D ⟶ (suspensionGroup A).X) ≃* suspensionMaps A D :=
  ((yonedaMonObjIsoOfRepresentableBy _ ((suspensionMapsFunctor A ⋙ forget₂ CommGrpCat GrpCat) ⋙
    forget₂ GrpCat MonCat) { homEquiv := suspensionMapsEquiv, homEquiv_comp _ _ := rfl }).app
      (op D)).monCatIsoToMulEquiv

/-- The map of the category `0 → 1` that is not an identity. -/
def crossing :
    (𝟙_ (FibrationsOver (oneFold (suspension PUnit.{1})))).obj.left.obj fun _ => op ⦋1⦌ :=
  (⟨⟨OrderHom.id⟩, fun _ => PUnit.unit⟩ : SuspensionLevel PUnit.{1} 1)

theorem crosses_crossing : Crosses (shadow (𝟙_ _) _ crossing) :=
  zero_lt_one (α := Fin 2)

variable (A) in
/-- The sections of the suspension of `A` are the elements of `A`. -/
def suspensionSections : suspensionMaps A (𝟙_ _) ≃* A where
  toFun u := u.1 _ crossing ⟨crosses_crossing⟩
  invFun a := ⟨fun _ _ _ => a, fun k => continuous_suspensionLevel_const _ k a, fun _ _ _ => rfl⟩
  left_inv u := by
    ext k d h
    let f : (fun _ => op ⦋1⦌) ⟶ k := fun i => match i with
      | 0 => (SimplexCategory.mkHom (shadow _ k d).down).op
    exact (u.2.2 f crossing h).symm
  right_inv _ := rfl
  map_mul' _ _ := rfl

end Group

end ComplementaryLemmas
