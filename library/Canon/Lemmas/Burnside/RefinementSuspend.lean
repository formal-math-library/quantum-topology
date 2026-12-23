/-
The suspension of a spatial refinement: one more dimension for the little boxes.
-/
import Canon.Burnside.Realization
import Canon.Lemmas.BoxMap.WedgeSuspension
import Canon.Lemmas.HomotopyCoherent.HocolimOfSuspension
import Canon.Lemmas.Topology.FormalSuspension

/-!
# The suspension of a spatial refinement

A `k`-dimensional box gives a `(k + 1)`-dimensional one, its product with the full interval
`[0, 1]` in a new last coordinate. Doing this to all the boxes of a `k`-dimensional spatial
refinement `R` of a diagram `F` in the Burnside category gives a `(k + 1)`-dimensional spatial
refinement `R.suspend` of `F`. Under the homeomorphisms of the wedges of spheres of dimension
`k + 1` with the reduced suspensions of the wedges of dimension `k`, its maps are the
suspensions of the maps of `R`. For a diagram of the shape of a cube, the space of the
realisation of `R.suspend` is therefore the reduced suspension of the space of the realisation
of `R`, and, as the first is desuspended formally once more, the two realisations are stably
homotopy equivalent. So the dimension of a spatial refinement may be raised without changing
the realisation.

## Main definitions

* `BoxMap.Config.suspend e`: the collection of the boxes of `e` times `[0, 1]`.
* `Burnside.SpatialRefinement.suspend R`: the suspension of the spatial refinement `R`.
* `Burnside.SpatialRefinement.realizationSuspensionHomeomorph R`: the homeomorphism from the
  reduced suspension of the space of the realisation of `R` to that of `R.suspend`.

## Main results

* `BoxMap.induced_suspend`: the disjoint box map of `e.suspend` is the suspension of the
  disjoint box map of `e`.
* `Burnside.SpatialRefinement.suspend_map_ofCylinder`: the maps of `R.suspend` are the
  suspensions of the maps of `R`.
* `Burnside.SpatialRefinement.suspend_realization_stablyEquivalent`: the realisations of
  `R.suspend` and of `R` are stably homotopy equivalent.
* `Burnside.SpatialRefinement.exists_realization_stablyEquivalent_of_le`: a spatial refinement
  of every larger dimension with a stably homotopy equivalent realisation.
-/

universe v₁ u₁ u v

open CategoryTheory unitInterval

namespace BoxMap

variable {k : ℕ} {A : Type*} {X : Type u} {Y : Type v}

namespace Config

variable {s : A → X}

/-- The collection of little boxes of dimension `k + 1` whose boxes are the products of the
boxes of a collection `e` of dimension `k` with the full interval `[0, 1]` in the new last
coordinate. -/
def suspend (e : Config k s) : Config (k + 1) s :=
  ofCoord s (fun a => Fin.snoc (α := fun _ => ℝ) (e.lower a) 0)
    (fun a => Fin.snoc (α := fun _ => ℝ) (e.upper a) 1)
    (fun a j => by
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using e.lower_nonneg a j)
    (fun a j => by
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using e.lower_lt_upper a j)
    (fun a j => by
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using e.upper_le_one a j)
    (fun a b hab hs => by
      obtain ⟨j, hj⟩ := e.exists_lt_of_ne hab hs
      exact ⟨j.castSucc, by simpa using hj⟩)

/-- The lower corners of the products with `[0, 1]` in the coordinates of the boxes. -/
@[simp]
theorem suspend_lower_castSucc (e : Config k s) (a : A) (j : Fin k) :
    e.suspend.lower a j.castSucc = e.lower a j :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ j

/-- The lower corners of the products with `[0, 1]` in the new coordinate. -/
@[simp]
theorem suspend_lower_last (e : Config k s) (a : A) : e.suspend.lower a (Fin.last k) = 0 :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The upper corners of the products with `[0, 1]` in the coordinates of the boxes. -/
@[simp]
theorem suspend_upper_castSucc (e : Config k s) (a : A) (j : Fin k) :
    e.suspend.upper a j.castSucc = e.upper a j :=
  Fin.snoc_castSucc (α := fun _ => ℝ) _ _ j

/-- The upper corners of the products with `[0, 1]` in the new coordinate. -/
@[simp]
theorem suspend_upper_last (e : Config k s) (a : A) : e.suspend.upper a (Fin.last k) = 1 :=
  Fin.snoc_last (α := fun _ => ℝ) _ _

/-- The product with `[0, 1]` depends continuously on the collection of little boxes. -/
theorem continuous_suspend : Continuous (suspend : Config k s → Config (k + 1) s) :=
  continuous_iff.2
    ⟨continuous_pi fun a => Continuous.finSnoc (A := fun _ => ℝ)
        ((continuous_apply a).comp continuous_lower) continuous_const,
      continuous_pi fun a => Continuous.finSnoc (A := fun _ => ℝ)
        ((continuous_apply a).comp continuous_upper) continuous_const⟩

end Config

/-- The standard identification of the product of a box with `[0, 1]` with the unit box keeps
the last coordinate and identifies the box with the unit box in the other coordinates. -/
theorem rescale_suspend {s : A → X} (e : Config k s) (a : A) (p : Fin k → I) (r : I) :
    rescale (e.suspend.lower a, e.suspend.upper a) (Fin.snoc (α := fun _ => I) p r) =
      Fin.snoc (α := fun _ => I) (rescale (e.lower a, e.upper a) p) r := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    apply Subtype.ext
    rw [coe_rescale_of_mem _ _ _ (by simp) (by simpa using r.2.1) (by simpa using r.2.2)]
    simp
  | cast j =>
    rw [Fin.snoc_castSucc]
    simp [rescale]

/-- **The disjoint box map of the boxes times `[0, 1]` is the suspension of the disjoint box
map**: it sends the point of the wedge of dimension `k + 1` over a point `z` of the wedge of
dimension `k`, at the height `r`, to the point over the image of `z` at the same height. -/
theorem induced_suspend [Finite A] (s : A → X) (t : A → Y) (e : Config k s) (z : Wedge X k)
    (r : I) :
    induced s t e.suspend (Wedge.ofCylinder X k (z, r)) =
      Wedge.ofCylinder Y k (induced s t e z, r) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    rw [Wedge.ofCylinder_mk]
    by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower a j < p j ∧ (p j : ℝ) < e.upper a j
    · obtain ⟨a, rfl, hp⟩ := h
      rw [induced_mk_of_mem s t e a p hp, Wedge.ofCylinder_mk, ← rescale_suspend]
      refine induced_mk_of_mem_Icc s t e.suspend a _ fun j => ?_
      induction j using Fin.lastCases with
      | last =>
        rw [Config.suspend_lower_last, Config.suspend_upper_last, Fin.snoc_last]
        exact r.2
      | cast j =>
        rw [Config.suspend_lower_castSucc, Config.suspend_upper_castSucc, Fin.snoc_castSucc]
        exact ⟨(hp j).1.le, (hp j).2.le⟩
    · rw [induced_mk_of_forall_not s t e x p fun a ha hp => h ⟨a, ha, hp⟩]
      refine (induced_mk_of_forall_not s t e.suspend x _ fun a ha hp => h ⟨a, ha, fun j => ?_⟩)
      simpa using hp j.castSucc

/-- Every point of the wedge of dimension `k + 1` lies over a point of the wedge of dimension
`k`, at some height. -/
theorem Wedge.exists_ofCylinder_eq (z : Wedge X (k + 1)) :
    ∃ (a : Wedge X k) (r : I), Wedge.ofCylinder X k (a, r) = z := by
  induction z using Wedge.ind with
  | hbase => exact ⟨Wedge.base, 0, rfl⟩
  | hmk x p => exact ⟨Wedge.mk x (Fin.init p), p (Fin.last k), congrArg (Wedge.mk x)
      (Fin.snoc_init_self p)⟩

end BoxMap

namespace Burnside

open BoxMap

section Boxes

variable {k : ℕ} {X Y Z : FiniteSet.{u}}

/-- Relabelling commutes with the product of the boxes with `[0, 1]`. -/
theorem relabel_suspend {A B : X ⟶ Y} (η : A ⟶ B) (e : Config k A.source) :
    relabel η e.suspend = (relabel η e).suspend :=
  rfl

/-- The composite of the products with `[0, 1]` of two collections of little boxes is the
product with `[0, 1]` of their composite. -/
theorem boxComp_suspend {A : X ⟶ Y} {B : Y ⟶ Z} (e₂ : Config k B.source)
    (e₁ : Config k A.source) :
    boxComp e₂.suspend e₁.suspend = (boxComp e₂ e₁).suspend := by
  refine Config.ext' (funext fun p => funext fun j => ?_) (funext fun p => funext fun j => ?_)
  · change e₁.suspend.lower p.1.2 j + (e₁.suspend.upper p.1.2 j - e₁.suspend.lower p.1.2 j) *
      e₂.suspend.lower p.1.1 j = (boxComp e₂ e₁).suspend.lower p j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [Config.suspend_lower_castSucc, Config.suspend_lower_castSucc,
        Config.suspend_lower_castSucc, Config.suspend_upper_castSucc]
      rfl
  · change e₁.suspend.lower p.1.2 j + (e₁.suspend.upper p.1.2 j - e₁.suspend.lower p.1.2 j) *
      e₂.suspend.upper p.1.1 j = (boxComp e₂ e₁).suspend.upper p j
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [Config.suspend_lower_castSucc, Config.suspend_upper_castSucc,
        Config.suspend_upper_castSucc, Config.suspend_upper_castSucc]
      rfl

/-- The product with `[0, 1]` of the collection of full unit boxes is the collection of full
unit boxes. -/
theorem unitBox_suspend (k : ℕ) (X : FiniteSet.{u}) :
    (unitBox k X).suspend = unitBox (k + 1) X := by
  refine Config.ext' (funext fun a => funext fun j => ?_) (funext fun a => funext fun j => ?_)
  · induction j using Fin.lastCases with
    | last => exact Config.suspend_lower_last _ a
    | cast j => exact Config.suspend_lower_castSucc _ a j
  · induction j using Fin.lastCases with
    | last => exact Config.suspend_upper_last _ a
    | cast j => exact Config.suspend_upper_castSucc _ a j

end Boxes

namespace SpatialRefinement

section Suspend

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  (R : SpatialRefinement F k)

/-- The collections of little boxes of the suspension of a spatial refinement: the products of
the boxes of the refinement with `[0, 1]`. -/
def suspendBoxes : LittleBoxes F (k + 1) := fun _ _ p =>
  ⟨fun t => (R.boxes p t).suspend, Config.continuous_suspend.comp (R.boxes p).continuous⟩

/-- The maps of the suspension of a spatial refinement: the disjoint box maps of the products
of its boxes with `[0, 1]`. -/
noncomputable def suspendMap {x y : C} (p : Quiver.Path x y) :
    C((Fin (p.length - 1) → I) × Wedge (F.obj ⟨x⟩).carrier (k + 1),
      Wedge (F.obj ⟨y⟩).carrier (k + 1)) :=
  ⟨fun q => induced (F.map (composePath p).toLoc).source (F.map (composePath p).toLoc).target
      (R.suspendBoxes p q.1) q.2,
    have := (F.map (composePath p).toLoc).finite
    continuous_induced _ _ (fun t => R.suspendBoxes p t) (R.suspendBoxes p).continuous⟩

/-- The maps of the suspension of a spatial refinement are the suspensions of its maps. -/
theorem suspendMap_ofCylinder {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I)
    (a : Wedge (F.obj ⟨x⟩).carrier k) (r : I) :
    R.suspendMap p (t, Wedge.ofCylinder _ k (a, r)) =
      Wedge.ofCylinder _ k (R.diagram.map p (t, a), r) := by
  rw [R.map_eq]
  exact induced_suspend _ _ (R.boxes p t) a r

/-- The homotopy coherent diagram of the suspension of a spatial refinement: the wedges of
spheres of one more dimension, with the suspensions of the maps of the refinement. -/
noncomputable def suspendDiagram :
    HomotopyCoherentDiagram (fun c : C => Wedge (F.obj ⟨c⟩).carrier (k + 1))
      fun _ => Wedge.base where
  map p := R.suspendMap p
  map_base _ _ := rfl
  map_nil x t a := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, R.diagram.map_nil]
  map_zero p q t a ht := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, suspendMap_ofCylinder, suspendMap_ofCylinder,
      R.diagram.map_zero p q t b ht]
  map_one p f g q t a ht := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, suspendMap_ofCylinder, R.diagram.map_one p f g q t b ht]
  map_id_first q t a := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, suspendMap_ofCylinder, R.diagram.map_id_first q t b]
  map_id_middle p q t a hp hq := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, suspendMap_ofCylinder, R.diagram.map_id_middle p q t b hp hq]
  map_id_last p t a := by
    obtain ⟨b, r, rfl⟩ := Wedge.exists_ofCylinder_eq a
    rw [suspendMap_ofCylinder, suspendMap_ofCylinder, R.diagram.map_id_last p t b]

/-- **The suspension of a spatial refinement**: the `(k + 1)`-dimensional spatial refinement of
the same diagram `F` whose boxes are the products of the boxes of the `k`-dimensional spatial
refinement `R` with the full interval `[0, 1]` in the new last coordinate. -/
noncomputable def suspend : SpatialRefinement F (k + 1) where
  diagram := R.suspendDiagram
  boxes := R.suspendBoxes
  map_eq _ _ _ := rfl
  boxes_nil x t := by
    change (R.boxes Quiver.Path.nil t).suspend = _
    rw [R.boxes_nil, ← unitBox_suspend, relabel_suspend]
    rfl
  boxes_zero p f g q t ht := by
    change (R.boxes _ fun j => t j).suspend = _
    rw [R.boxes_zero p f g q t ht, ← relabel_suspend, ← boxComp_suspend]
    rfl
  boxes_one p f g q t ht := by
    change (R.boxes _ fun j => t j).suspend = _
    rw [R.boxes_one p f g q t ht]
    rfl
  boxes_id_first q t := by
    change (R.boxes _ fun j => t j).suspend = _
    rw [R.boxes_id_first q t]
    rfl
  boxes_id_middle p q t hp hq := by
    change (R.boxes _ fun j => t j).suspend = _
    rw [R.boxes_id_middle p q t hp hq]
    rfl
  boxes_id_last p t := by
    change (R.boxes _ fun j => t j).suspend = _
    rw [R.boxes_id_last p t]
    rfl

/-- The maps of the suspension of a spatial refinement are the suspensions of its maps: the
point over `a` at the height `r` goes to the point over the image of `a` at the height `r`. -/
theorem suspend_map_ofCylinder {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → I)
    (a : Wedge (F.obj ⟨x⟩).carrier k) (r : I) :
    R.suspend.diagram.map p (t, Wedge.ofCylinder _ k (a, r)) =
      Wedge.ofCylinder _ k (R.diagram.map p (t, a), r) :=
  R.suspendMap_ofCylinder p t a r

end Suspend

section Realization

variable {n : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  {k : ℕ} (R : SpatialRefinement F k)

/-- The homeomorphisms from the reduced suspensions of the spaces of the diagram on `2^n_+` of
a `k`-dimensional spatial refinement to the spaces of the diagram of a `(k + 1)`-dimensional
one: at a vertex, the homeomorphism of the reduced suspension of a wedge of spheres with the
wedge of spheres of one more dimension; at `∗`, the map of the suspension of a point to the
point. -/
def extendSuspensionHomeomorph (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n))
    FiniteSet.{u}) (k : ℕ) : ∀ x : CubePlus n,
    (PointedTopCat.suspension.obj (PointedTopCat.of
      (CubePlus.Space (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier k) x)
      (CubePlus.Space.base (fun _ => Wedge.base) x))).right ≃ₜ
      CubePlus.Space (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier (k + 1)) x
  | CubePlus.vertex v => Wedge.suspensionHomeomorph (F.obj ⟨v⟩).carrier k
  | CubePlus.star =>
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => (PointedTopCat.suspension.obj (PointedTopCat.of PUnit PUnit.unit)).pt
      left_inv := fun z => by
        induction z using Quot.ind with
        | mk q => exact Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩
      right_inv := fun _ => rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }

/-- The homeomorphisms of the spaces of the diagrams on `2^n_+` keep the base points. -/
theorem extendSuspensionHomeomorph_pt (x : CubePlus n) :
    extendSuspensionHomeomorph F k x (PointedTopCat.suspension.obj (PointedTopCat.of
      (CubePlus.Space (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier k) x)
      (CubePlus.Space.base (fun _ => Wedge.base) x))).pt =
      CubePlus.Space.base (fun _ => Wedge.base) x := by
  cases x with
  | vertex v => rfl
  | star => rfl

/-- The maps of the diagram on `2^n_+` of the suspension of a spatial refinement are the
suspensions of the maps of the diagram on `2^n_+` of the refinement. -/
theorem extend_suspend_map {x y : CubePlus n} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → I)
    (a : CubePlus.Space (fun v : Cube n => Wedge (F.obj ⟨v⟩).carrier k) x) (s : I) :
    (CubePlus.extend R.suspend.diagram).map p
        (t, extendSuspensionHomeomorph F k x (Quot.mk _ (a, s))) =
      extendSuspensionHomeomorph F k y
        (Quot.mk _ ((CubePlus.extend R.diagram).map p (t, a), s)) := by
  cases y with
  | star => rfl
  | vertex w =>
    cases x with
    | star => rfl
    | vertex v => exact R.suspend_map_ofCylinder _ _ a s

/-- **The space of the realisation of the suspension of a spatial refinement is the reduced
suspension of the space of the realisation**: the homeomorphism from the reduced suspension of
the homotopy colimit of the diagram on `2^n_+` of `R` to that of `R.suspend`. -/
noncomputable def realizationSuspensionHomeomorph :
    (PointedTopCat.suspension.obj R.realization.space).right ≃ₜ
      R.suspend.realization.space.right :=
  HomotopyCoherentDiagram.Hocolim.suspensionHomeomorph (CubePlus.extend R.diagram)
    (CubePlus.extend R.suspend.diagram) (extendSuspensionHomeomorph F k)
    extendSuspensionHomeomorph_pt (extend_suspend_map R)

/-- The homeomorphism from the reduced suspension of the space of the realisation to the space
of the realisation of the suspension keeps the base points. -/
theorem realizationSuspensionHomeomorph_pt :
    R.realizationSuspensionHomeomorph (PointedTopCat.suspension.obj R.realization.space).pt =
      R.suspend.realization.space.pt :=
  rfl

/-- **Suspending a spatial refinement does not change the realisation**: the realisation of the
`(k + 1)`-dimensional spatial refinement `R.suspend` is stably homotopy equivalent to the
realisation of the `k`-dimensional spatial refinement `R`. -/
theorem suspend_realization_stablyEquivalent :
    R.suspend.realization.StablyEquivalent R.realization := by
  have h₁ : Topology.FormalSuspension.StablyEquivalent
      ⟨PointedTopCat.suspension.obj R.realization.space, -((k + 1 : ℕ) : ℤ)⟩
      R.suspend.realization :=
    Topology.FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph
        R.realizationSuspensionHomeomorph R.realizationSuspensionHomeomorph_pt)
  have h₂ := Topology.FormalSuspension.stablyEquivalent_suspension R.realization.space
    (-((k + 1 : ℕ) : ℤ))
  have h₃ : (⟨R.realization.space, -((k + 1 : ℕ) : ℤ) + 1⟩ : Topology.FormalSuspension) =
      R.realization := by
    change (⟨R.realization.space, -((k + 1 : ℕ) : ℤ) + 1⟩ : Topology.FormalSuspension) =
      ⟨R.realization.space, -(k : ℤ)⟩
    congr 1
    push_cast
    ring
  rw [h₃] at h₂
  exact h₁.symm.trans h₂

/-- **The dimension of a spatial refinement may be raised**: for a `k`-dimensional spatial
refinement `R` of `F` and every `K ≥ k` there is a `K`-dimensional spatial refinement of `F`
whose realisation is stably homotopy equivalent to the realisation of `R`. -/
theorem exists_realization_stablyEquivalent_of_le {K : ℕ} (hK : k ≤ K) :
    ∃ R' : SpatialRefinement F K, R'.realization.StablyEquivalent R.realization := by
  induction K, hK using Nat.le_induction with
  | base => exact ⟨R, Topology.FormalSuspension.StablyEquivalent.refl _⟩
  | succ K _ ih =>
    obtain ⟨R', hR'⟩ := ih
    exact ⟨R'.suspend, R'.suspend_realization_stablyEquivalent.trans hR'⟩

end Realization

end SpatialRefinement

end Burnside
