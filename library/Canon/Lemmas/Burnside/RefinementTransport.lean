/-
Transport of a spatial refinement along an isomorphism of diagrams in the Burnside category.
-/
import Canon.Lemmas.BoxMap.WedgeMap
import Canon.Lemmas.Burnside.LaxIso
import Canon.Lemmas.Burnside.RefinementOfBoxes

/-!
# Transport of a spatial refinement along an isomorphism

Let `Ψ` be an isomorphism from `F` to `F'`, two strictly unitary lax 2-functors from a category
`C` to the Burnside category. A spatial refinement of `F'` gives a spatial refinement of `F` of
the same dimension: the box of an element `a` of `F f` is the box of its image in `F' f`. The
bijections `F x ≃ F' x` of `Ψ` induce homeomorphisms of the wedges of spheres, and they carry
the homotopy coherent diagram of the new refinement to that of the given one.

## Main definitions

* `Burnside.LaxIso.config Ψ f e`: the collection of little boxes labelled by `F f` of a
  collection `e` labelled by `F' f`.
* `Burnside.LaxIso.transport Ψ R'`: the spatial refinement of `F` of a spatial refinement `R'`
  of `F'`.

## Main results

* `BoxMap.map_induced_reindex`: the disjoint box map of a collection relabelled along
  bijections of the labels, of the sources and of the targets.
* `Burnside.LaxIso.transport_map`: the homeomorphisms of the wedges carry the maps of
  `Ψ.transport R'` to the maps of `R'`.
-/

universe v₁ u₁ u

open CategoryTheory Bicategory BoxMap HomotopyCoherentDiagram

namespace BoxMap

variable {k : ℕ} {A A' : Type*} {X X' Y Y' : Type u}

/-- The disjoint box map of a collection of little boxes that is relabelled along a bijection
`φ` of the sets of labels, over bijections `ψ` of the sources and `χ` of the targets, is the
disjoint box map of the collection, conjugated by the maps of wedges of `ψ` and `χ`. -/
theorem map_induced_reindex [Finite A] [Finite A'] (s : A → X) (t : A → Y) (s' : A' → X')
    (t' : A' → Y')
    (e : Config k s') (φ : A ≃ A') (ψ : X ≃ X') (χ : Y ≃ Y') (hs : ∀ a, s' (φ a) = ψ (s a))
    (ht : ∀ a, t' (φ a) = χ (t a)) (z : Wedge X k) :
    Wedge.map χ (induced s t
        (e.reindex φ φ.injective s fun a b h => by rw [hs, hs, h]) z) =
      induced s' t' e (Wedge.map ψ z) := by
  induction z using Wedge.ind with
  | hbase => rfl
  | hmk x p =>
    by_cases h : ∃ a, s a = x ∧ ∀ j, e.lower (φ a) j < p j ∧ (p j : ℝ) < e.upper (φ a) j
    · obtain ⟨a, rfl, hp⟩ := h
      rw [induced_mk_of_mem s t _ a p hp, Wedge.map_mk, Wedge.map_mk, ← hs a, ← ht a]
      exact (induced_mk_of_mem s' t' e (φ a) p hp).symm
    · rw [induced_mk_of_forall_not s t _ x p fun a ha hp => h ⟨a, ha, hp⟩, Wedge.map_base,
        Wedge.map_mk]
      refine (induced_mk_of_forall_not s' t' e _ p fun a' ha' hp => ?_).symm
      obtain ⟨a, rfl⟩ := φ.surjective a'
      exact h ⟨a, ψ.injective ((hs a).symm.trans ha'), hp⟩

end BoxMap

namespace Burnside

variable {C : Type u₁} [Category.{v₁} C]
  {F F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}

namespace LaxIso

variable (Ψ : LaxIso F F')

/-- The collection of little boxes labelled by `F f` of a collection labelled by `F' f`, for an
isomorphism `Ψ` from `F` to `F'`: the box of `a` is the box of the image of `a`. -/
def config {x y : C} (f : x ⟶ y) (e : Config k (F'.map f.toLoc).source) :
    Config k (F.map f.toLoc).source :=
  e.reindex (Ψ.map f) (Ψ.map f).injective (F.map f.toLoc).source fun a b h => by
    rw [Ψ.source_map, Ψ.source_map, h]

/-- The lower corner of the box of `a` in `Ψ.config f e` is that of the box of the image of `a`
in `e`. -/
theorem config_lower {x y : C} (f : x ⟶ y) (e : Config k (F'.map f.toLoc).source)
    (a : (F.map f.toLoc).carrier) : (Ψ.config f e).lower a = e.lower (Ψ.map f a) :=
  rfl

/-- The upper corner of the box of `a` in `Ψ.config f e` is that of the box of the image of `a`
in `e`. -/
theorem config_upper {x y : C} (f : x ⟶ y) (e : Config k (F'.map f.toLoc).source)
    (a : (F.map f.toLoc).carrier) : (Ψ.config f e).upper a = e.upper (Ψ.map f a) :=
  rfl

/-- The collection `Ψ.config f e` depends continuously on the collection `e`. -/
theorem continuous_config {x y : C} (f : x ⟶ y) :
    Continuous (Ψ.config (k := k) f) := by
  unfold config
  exact Config.continuous_reindex _ _ _ _

/-- The disjoint box map of the collection `Ψ.config f e` is that of `e`, conjugated by the
homeomorphisms of the wedges of spheres that the bijections of `Ψ` induce. -/
theorem induced_config {x y : C} (f : x ⟶ y) (e : Config k (F'.map f.toLoc).source)
    (z : Wedge (F.obj ⟨x⟩).carrier k) :
    Wedge.homeomorphOfEquiv (Ψ.obj y)
        (induced (F.map f.toLoc).source (F.map f.toLoc).target (Ψ.config f e) z) =
      induced (F'.map f.toLoc).source (F'.map f.toLoc).target e
        (Wedge.homeomorphOfEquiv (Ψ.obj x) z) :=
  map_induced_reindex (F.map f.toLoc).source (F.map f.toLoc).target (F'.map f.toLoc).source
    (F'.map f.toLoc).target e (Ψ.map f) (Ψ.obj x) (Ψ.obj y) (Ψ.source_map f) (Ψ.target_map f) z

/-- The collections of an isomorphism commute with the relabelling along the 2-morphisms of
the equalities of morphisms. -/
theorem config_relabel_castHom {x y : C} {f f' : x ⟶ y} (h : f = f')
    (e : Config k (F'.map f.toLoc).source) :
    Ψ.config f' (relabel (castHom F' h) e) = relabel (castHom F h) (Ψ.config f e) := by
  subst h
  rfl

/-- The collections of an isomorphism commute with the composition of collections of little
boxes, relabelled along the structure 2-morphisms. -/
theorem config_relabel_compHom {x y z : C} (f : x ⟶ y) (g : y ⟶ z) (fg : x ⟶ z)
    (h : f ≫ g = fg) (e₂ : Config k (F'.map g.toLoc).source)
    (e₁ : Config k (F'.map f.toLoc).source) :
    Ψ.config fg (relabel (compHom F' f g fg h) (boxComp e₂ e₁)) =
      relabel (compHom F f g fg h) (boxComp (Ψ.config g e₂) (Ψ.config f e₁)) := by
  refine config_ext_of_hom (compHom F f g fg h) (fun p => ?_) (fun p => ?_)
  · rw [relabel_lower, config_lower, Ψ.map_compHom f g fg h p, relabel_lower]
    rfl
  · rw [relabel_upper, config_upper, Ψ.map_compHom f g fg h p, relabel_upper]
    rfl

/-- The collection of an isomorphism of the full boxes of an identity morphism consists of
the full boxes. -/
theorem config_unitBox (x : C) :
    Ψ.config (𝟙 x) (relabel (F'.mapId ⟨x⟩) (unitBox k (F'.obj ⟨x⟩))) =
      relabel (F.mapId ⟨x⟩) (unitBox k (F.obj ⟨x⟩)) :=
  Config.ext' rfl rfl

/-- The collections of little boxes of the transport of a spatial refinement along an
isomorphism. -/
def transportBoxes (R' : SpatialRefinement F' k) : LittleBoxes F k := fun _ _ p =>
  ⟨fun t => Ψ.config (composePath p) (R'.boxes p t),
    (Ψ.continuous_config (composePath p)).comp (R'.boxes p).continuous⟩

/-- The transport of a spatial refinement of `F'` along an isomorphism `Ψ` from `F` to `F'`:
the spatial refinement of `F` of the same dimension in which the box of an element of `F f` is
the box of its image in `F' f`. -/
noncomputable def transport (R' : SpatialRefinement F' k) : SpatialRefinement F k :=
  SpatialRefinement.ofBoxes (Ψ.transportBoxes R')
    (fun x t => (congrArg (Ψ.config (𝟙 x)) (R'.boxes_nil x t)).trans (Ψ.config_unitBox x))
    (fun p f g q t ht => (congrArg (Ψ.config _) (R'.boxes_zero p f g q t ht)).trans
      (Ψ.config_relabel_compHom _ _ _ _ _ _))
    (fun p f g q t ht => (congrArg (Ψ.config _) (R'.boxes_one p f g q t ht)).trans
      (Ψ.config_relabel_castHom _ _))
    (fun q t => (congrArg (Ψ.config _) (R'.boxes_id_first q t)).trans
      (Ψ.config_relabel_castHom _ _))
    (fun p q t hp hq => (congrArg (Ψ.config _) (R'.boxes_id_middle p q t hp hq)).trans
      (Ψ.config_relabel_castHom _ _))
    (fun p t => (congrArg (Ψ.config _) (R'.boxes_id_last p t)).trans
      (Ψ.config_relabel_castHom _ _))

/-- The homeomorphisms of the wedges of spheres that the bijections of an isomorphism induce
carry the maps of the transported spatial refinement to the maps of the given one. -/
theorem transport_map (R' : SpatialRefinement F' k) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : Wedge (F.obj ⟨x⟩).carrier k) :
    Wedge.homeomorphOfEquiv (Ψ.obj y) ((Ψ.transport R').diagram.map p (t, a)) =
      R'.diagram.map p (t, Wedge.homeomorphOfEquiv (Ψ.obj x) a) := by
  rw [R'.map_eq]
  exact Ψ.induced_config (composePath p) (R'.boxes p t) a

end LaxIso

end Burnside
