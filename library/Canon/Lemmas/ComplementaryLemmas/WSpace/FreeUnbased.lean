import Canon.Topology.PointedTop
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.CompactOpen

/-!
# The free continuous functor on a topological space

Let `W` be a full subcategory of the category of based spaces. A functor from `W` to based spaces is
continuous if it carries continuous families of based maps over compact Hausdorff spaces to
continuous families, and constant maps to constant maps. For `A` in `W` the evaluation of such
functors at `A` has a left adjoint on all topological spaces: the free functor on `X` has at `B` the
value `W(A, B) × X` with `{const} × X` collapsed to the base point, where `W(A, B) × X` carries the
finest topology for which the families over compact Hausdorff spaces are continuous.

## Main statements

* `ComplementaryLemmas.WSpace.freeOnSpace`: the functor.
* `ComplementaryLemmas.WSpace.freeOnSpace_continuous`, `ComplementaryLemmas.WSpace.freeOnSpace_const`: it is
  continuous.
* `ComplementaryLemmas.WSpace.existsUnique_hom`: its universal property.
-/

universe u v w

open CategoryTheory Topology

noncomputable section

namespace ComplementaryLemmas.WSpace

/-- A continuous family of based maps `A → B` over a compact Hausdorff space. -/
structure Family (A B : PointedTop.{u}) where
  /-- The space of parameters. -/
  T : Type u
  [top : TopologicalSpace T]
  [compact : CompactSpace T]
  [t2 : T2Space T]
  /-- The maps of the family. -/
  map : T → (A ⟶ B)
  /-- The family is jointly continuous. -/
  continuous_map : Continuous fun p : T × A => (map p.1).1 p.2

instance {A B : PointedTop.{u}} (φ : Family A B) : TopologicalSpace φ.T := φ.top

instance {A B : PointedTop.{u}} (φ : Family A B) : CompactSpace φ.T := φ.compact

instance {A B : PointedTop.{u}} (φ : Family A B) : T2Space φ.T := φ.t2

/-- A pair of a based map `A → B` and a point of `X`. -/
structure MapProd (A : PointedTop.{u}) (X : Type v) (B : PointedTop.{u}) where
  /-- The map. -/
  map : A ⟶ B
  /-- The point. -/
  pt : X

variable {A : PointedTop.{u}} {X : Type v} [TopologicalSpace X] {B B' : PointedTop.{u}}

/-- The finest topology on the pairs for which the families over compact Hausdorff spaces are
continuous. -/
instance : TopologicalSpace (MapProd A X B) :=
  ⨆ φ : Family A B, TopologicalSpace.coinduced (fun p : φ.T × X => ⟨φ.map p.1, p.2⟩) inferInstance

/-- A map out of the space of pairs is continuous if it is so on all families. -/
theorem continuous_mapProd_iff {Z : Type*} [TopologicalSpace Z] {g : MapProd A X B → Z} :
    Continuous g ↔ ∀ φ : Family A B, Continuous fun p : φ.T × X => g ⟨φ.map p.1, p.2⟩ :=
  continuous_iSup_dom.trans (forall_congr' fun _ => continuous_coinduced_dom)

/-- The families over compact Hausdorff spaces are continuous. -/
theorem continuous_family (φ : Family A B) :
    Continuous fun p : φ.T × X => (⟨φ.map p.1, p.2⟩ : MapProd A X B) :=
  continuous_mapProd_iff.1 continuous_id φ

/-- The composite of two families, over the product of the spaces of parameters. -/
def Family.comp (φ : Family A B) (ψ : Family B B') : Family A B' where
  T := φ.T × ψ.T
  map t := φ.map t.1 ≫ ψ.map t.2
  continuous_map := ψ.continuous_map.comp ((continuous_snd.comp continuous_fst).prodMk
    (φ.continuous_map.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))

/-- Composition with a continuous family is continuous on the pairs. -/
theorem continuous_mapProd_comp (ψ : Family B B') :
    Continuous fun p : ψ.T × MapProd A X B =>
      (⟨p.2.map ≫ ψ.map p.1, p.2.pt⟩ : MapProd A X B') := by
  have h (φ : Family A B) : Continuous fun p : (φ.T × X) × ψ.T =>
      (⟨φ.map p.1.1 ≫ ψ.map p.2, p.1.2⟩ : MapProd A X B') :=
    (continuous_family (φ.comp ψ)).comp (((continuous_fst.comp continuous_fst).prodMk
      continuous_snd).prodMk (continuous_snd.comp continuous_fst))
  have hs (q : MapProd A X B) : Continuous fun t => (⟨q.map ≫ ψ.map t, q.pt⟩ : MapProd A X B') :=
    (h ⟨PUnit, fun _ => q.map, q.map.1.continuous.comp continuous_snd⟩).comp
      (Continuous.prodMk_right (PUnit.unit, q.pt))
  let c : MapProd A X B → C(ψ.T, MapProd A X B') := fun q => ⟨_, hs q⟩
  have hc : Continuous c := continuous_mapProd_iff.2 fun φ =>
    (ContinuousMap.curry ⟨_, h φ⟩).continuous
  exact (continuous_eval (F := C(ψ.T, MapProd A X B'))).comp
    ((hc.comp continuous_snd).prodMk continuous_fst)

/-- The constant based map. -/
def constMap (A B : PointedTop.{u}) : A ⟶ B := ⟨ContinuousMap.const A B.base, rfl⟩

variable (A X) in
/-- The value of the free functor at `B`: the pairs of a map `A → B` and a point of `X`, with an
added base point to which the pairs with the constant map are collapsed. -/
def freeValue (B : PointedTop.{u}) : PointedTop.{max u v} :=
  ⟨Quot fun p q : MapProd A X B ⊕ PUnit.{1} =>
    (∃ x, p = Sum.inl ⟨constMap A B, x⟩) ∧ q = Sum.inr PUnit.unit, Quot.mk _ (Sum.inr PUnit.unit)⟩

/-- The point of the free functor given by a map `A → B` and a point of `X`. -/
def freeMk (f : A ⟶ B) (x : X) : freeValue A X B := Quot.mk _ (Sum.inl ⟨f, x⟩)

/-- The constant map gives the base point. -/
theorem freeMk_const (x : X) : freeMk (constMap A B) x = (freeValue A X B).base :=
  Quot.sound ⟨⟨x, rfl⟩, rfl⟩

/-- The points of the free functor are continuous in the pair. -/
theorem continuous_freeMk : Continuous fun q : MapProd A X B => freeMk q.map q.pt :=
  continuous_quot_mk.comp continuous_inl

/-- A property of the points of the free functor holds if it holds for the base point and for the
points of pairs. -/
theorem freeValue_ind {p : freeValue A X B → Prop} (hb : p (freeValue A X B).base)
    (h : ∀ f x, p (freeMk f x)) (z : freeValue A X B) : p z := by
  obtain ⟨q | ⟨⟩⟩ := z
  · exact h q.map q.pt
  · exact hb

/-- A family of maps out of the free functor is continuous if it is so on the pairs. -/
theorem continuous_freeValue_prod {T Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Z] {g : T × freeValue A X B → Z}
    (hb : Continuous fun t => g (t, (freeValue A X B).base))
    (h : Continuous fun p : T × MapProd A X B => g (p.1, freeMk p.2.map p.2.pt)) :
    Continuous g := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  refine (Homeomorph.prodSumDistrib.symm.comp_continuous_iff').1 ?_
  exact continuous_sum_dom.2 ⟨h, hb.comp continuous_fst⟩

/-- Composition with a map is continuous on the pairs. -/
theorem continuous_mapProd_postcomp (g : B ⟶ B') :
    Continuous fun q : MapProd A X B => (⟨q.map ≫ g, q.pt⟩ : MapProd A X B') :=
  (continuous_mapProd_comp ⟨PUnit, fun _ => g, g.1.continuous.comp continuous_snd⟩).comp
    (Continuous.prodMk_right PUnit.unit)

/-- The map of values of the free functor given by a based map. -/
def freeMap (g : B ⟶ B') : freeValue A X B ⟶ freeValue A X B' :=
  ⟨⟨Quot.map (Sum.map (fun q => ⟨q.map ≫ g, q.pt⟩) id) (by
    rintro _ _ ⟨⟨x, rfl⟩, rfl⟩
    refine ⟨⟨x, congrArg Sum.inl ?_⟩, rfl⟩
    exact congrArg (MapProd.mk · x) (Subtype.ext (ContinuousMap.ext fun _ => g.2))),
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((continuous_mapProd_postcomp g).sumMap continuous_id))⟩, rfl⟩

/-- The map of values acts by composition. -/
theorem freeMap_freeMk (g : B ⟶ B') (f : A ⟶ B) (x : X) :
    (freeMap g).1 (freeMk f x) = freeMk (f ≫ g) x := rfl

variable {P : ObjectProperty PointedTop.{u}}

/-- The free continuous functor on a topological space `X`, for the evaluation at `A`. -/
def freeOnSpace (A : P.FullSubcategory) (X : Type v) [TopologicalSpace X] :
    P.FullSubcategory ⥤ PointedTop.{max u v} where
  obj B := freeValue A.obj X B.obj
  map g := freeMap g.hom
  map_id _ := Subtype.ext (ContinuousMap.ext (freeValue_ind rfl fun _ _ => rfl))
  map_comp _ _ := Subtype.ext (ContinuousMap.ext (freeValue_ind rfl fun _ _ => rfl))

/-- The free functor carries continuous families over compact Hausdorff spaces to continuous
families. -/
theorem freeOnSpace_continuous (A K L : P.FullSubcategory) (T : Type u) [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : T → (K.obj ⟶ L.obj))
    (hf : Continuous fun p : T × K.obj => (f p.1).1 p.2) :
    Continuous fun p : T × (freeOnSpace A X).obj K =>
      ((freeOnSpace A X).map (ObjectProperty.homMk (f p.1))).1 p.2 :=
  continuous_freeValue_prod (continuous_const (y := (freeValue A.obj X L.obj).base))
    (continuous_freeMk.comp (continuous_mapProd_comp ⟨T, f, hf⟩))

/-- The free functor carries constant maps to constant maps. -/
theorem freeOnSpace_const (A K L : P.FullSubcategory) :
    (freeOnSpace A X).map (ObjectProperty.homMk (constMap K.obj L.obj)) = constMap _ _ :=
  Subtype.ext (ContinuousMap.ext (freeValue_ind rfl fun _ x => freeMk_const x))

/-- The universal map of `X` to the value of the free functor at `A`. -/
def freeOnSpaceUnit (A : P.FullSubcategory) (X : Type v) [TopologicalSpace X] :
    C(X, (freeOnSpace A X).obj A) :=
  ⟨fun x => freeMk (𝟙 A.obj) x, continuous_freeMk.comp
    ((continuous_family (A := A.obj) (B := A.obj) ⟨PUnit, fun _ => 𝟙 _, continuous_snd⟩).comp
      (Continuous.prodMk_right PUnit.unit))⟩

/-- The universal property: a map of `X` to the value at `A` of a continuous functor `Y` extends to
exactly one map of functors. -/
theorem existsUnique_hom (A : P.FullSubcategory) {X : Type (max u v)} [TopologicalSpace X]
    (Y : P.FullSubcategory ⥤ PointedTop.{max u v})
    (hY : ∀ (K L : P.FullSubcategory) (T : Type u) [TopologicalSpace T] [CompactSpace T]
      [T2Space T] (f : T → (K.obj ⟶ L.obj)), (Continuous fun p : T × K.obj => (f p.1).1 p.2) →
        Continuous fun p : T × Y.obj K => (Y.map (ObjectProperty.homMk (f p.1))).1 p.2)
    (hYc : ∀ K L : P.FullSubcategory,
      Y.map (ObjectProperty.homMk (constMap K.obj L.obj)) = constMap _ _) (g : C(X, Y.obj A)) :
    ∃! φ : freeOnSpace A X ⟶ Y, ∀ x, (φ.app A).1 (freeOnSpaceUnit A X x) = g x := by
  have hg (B : P.FullSubcategory) : Continuous fun q : MapProd A.obj X B.obj =>
      (Y.map (ObjectProperty.homMk q.map)).1 (g q.pt) :=
    continuous_mapProd_iff.2 fun ψ => (hY A B ψ.T ψ.map ψ.continuous_map).comp
      (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  let desc (B : P.FullSubcategory) : freeValue A.obj X B.obj ⟶ Y.obj B :=
    ⟨⟨Quot.lift (Sum.elim (fun q => (Y.map (ObjectProperty.homMk q.map)).1 (g q.pt))
        fun _ => (Y.obj B).base) (by
      rintro _ _ ⟨⟨x, rfl⟩, rfl⟩
      exact congrArg (fun h : Y.obj A ⟶ Y.obj B => h.1 (g x)) (hYc A B)),
      continuous_quot_lift _ (continuous_sum_dom.2 ⟨hg B, continuous_const⟩)⟩, rfl⟩
  refine ⟨⟨desc, fun B B' h => Subtype.ext (ContinuousMap.ext (freeValue_ind ?_ fun f x => ?_))⟩,
    fun x => ?_, fun φ hφ => NatTrans.ext (funext fun B =>
      Subtype.ext (ContinuousMap.ext (freeValue_ind (φ.app B).2 fun f x => ?_)))⟩
  · exact (Y.map h).2.symm
  · exact congrArg (fun k : Y.obj A ⟶ Y.obj B' => k.1 (g x))
      (Y.map_comp (ObjectProperty.homMk f : A ⟶ B) h)
  · exact congrArg (fun k : Y.obj A ⟶ Y.obj A => k.1 (g x)) (Y.map_id A)
  · have h := congrArg (fun k : freeValue A.obj X A.obj ⟶ Y.obj B => k.1 (freeOnSpaceUnit A X x))
      (φ.naturality (ObjectProperty.homMk f : A ⟶ B))
    exact h.trans (congrArg (Y.map (ObjectProperty.homMk f : A ⟶ B)).1 (hφ x))

end ComplementaryLemmas.WSpace
