import Canon.Burnside.IsSpatialRefinement
import Canon.Burnside.SpatialRefinement.Sanity
import Canon.Lemmas.ComplementaryLemmas.Burnside.StrictBoxes
import Canon.Lemmas.Bicategory.PosetLax
import Canon.Lemmas.BoxMap.Continuity
import Canon.Lemmas.BoxMap.Induced
import Canon.Lemmas.Burnside.ChainLength
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.HomotopyCoherent.Basic

/-!
# Tests for the diagrams that are spatial refinements

The diagrams of the existence theorem are examples in every dimension that the chains of the
category allow; the maps are box maps that refine the correspondences of the composites; the
spheres that the maps reach and the degrees of the maps, which are the numbers of elements of the
correspondences; dimension zero, where the source maps must be injective; a diagram on the chain
`0 < 1` with a refinement of dimension one and none of dimension zero, of degree two; the diagram
of constant maps, which is a homotopy coherent diagram of the right wedges and refines no diagram
with a nonempty correspondence; the map of a sequence of two morphisms with empty correspondences,
which is constant at every parameter; a refinement on the chain `0 < 1 < 2` whose maps depend on
the parameter.

The bijections of the functor count: two functors on the square with the same correspondences, one
with a refinement of dimension one and one without, so that a diagram which refines the first does
not refine the second.
-/

namespace Burnside

namespace IsSpatialRefinementSanity

open CategoryTheory

universe v₁ u₁ u

variable {C : Type u₁} [Category.{v₁} C]
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}} {k : ℕ}
  {G : HomotopyCoherentDiagram (fun c : C => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
    fun _ => BoxMap.Wedge.base}

/-- Example (Proposition 5.22 (1) of the source). Let the sequences of composable non-identity
morphisms of `C` have length at most `m`. Every strictly unitary lax 2-functor from `C` to the
Burnside category has a spatial refinement of every dimension `k ≥ m`. -/
theorem exists_isSpatialRefinement {m : ℕ} (hC : ChainLengthLE C m)
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) (k : ℕ) (hk : m ≤ k) :
    ∃ G, IsSpatialRefinement F k G := by
  obtain ⟨R⟩ := nonempty_spatialRefinement hC F k hk
  exact ⟨R.diagram, R, rfl⟩

/-- The correspondence that the diagram `F` gives to the composite of a sequence `p` of
composable morphisms. -/
abbrev ofPath (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {x y : C}
    (p : Quiver.Path x y) : F.obj ⟨x⟩ ⟶ F.obj ⟨y⟩ :=
  F.map (composePath p).toLoc

/-- Property. In a spatial refinement the maps of a sequence of composable morphisms are the
disjoint box maps of a continuous family of collections of little boxes for the correspondence of
the composite. -/
theorem exists_map_eq_induced (h : IsSpatialRefinement F k G) {x y : C} (p : Quiver.Path x y) :
    ∃ e : C(Fin (p.length - 1) → unitInterval, BoxMap.Config k (ofPath F p).source),
      ∀ t a, G.map p (t, a) =
        BoxMap.induced (ofPath F p).source (ofPath F p).target (e t) a := by
  obtain ⟨R, rfl⟩ := h
  exact R.refines p

/-- Property (the case `n = 1`). In a spatial refinement the map of a morphism `f` is a
disjoint box map that refines the correspondence `F f`. -/
theorem exists_map_toPath_eq_induced (h : IsSpatialRefinement F k G) {x y : C} (f : x ⟶ y) :
    ∃ e : BoxMap.Config k (F.map f.toLoc).source, ∀ a,
      G.map f.toPath (fun _ => 0, a) =
        BoxMap.induced (F.map f.toLoc).source (F.map f.toLoc).target e a := by
  have key : ∀ g : x ⟶ y, g = f →
      (∃ e : BoxMap.Config k (F.map g.toLoc).source, ∀ z, G.map f.toPath (fun _ => 0, z) =
        BoxMap.induced (F.map g.toLoc).source (F.map g.toLoc).target e z) →
      ∃ e : BoxMap.Config k (F.map f.toLoc).source, ∀ a,
        G.map f.toPath (fun _ => 0, a) =
          BoxMap.induced (F.map f.toLoc).source (F.map f.toLoc).target e a := by
    rintro g rfl hg
    exact hg
  obtain ⟨e, he⟩ := exists_map_eq_induced h f.toPath
  exact key (composePath f.toPath) (composePath_toPath f) ⟨e fun _ => 0, fun z => he _ z⟩

/-- Property. In a spatial refinement, for every sequence `p` of composable
morphisms and every value `t` of the parameters, the map of `p` at `t` sends the sphere of the
source of an element of the correspondence of the composite of `p` onto the sphere of its
target. -/
theorem exists_map_eq_mk (h : IsSpatialRefinement F k G) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (a : (ofPath F p).carrier)
    (q₀ : Fin k → unitInterval) :
    ∃ q : Fin k → unitInterval,
      G.map p (t, BoxMap.Wedge.mk ((ofPath F p).source a) q) =
        BoxMap.Wedge.mk ((ofPath F p).target a) q₀ := by
  obtain ⟨e, he⟩ := exists_map_eq_induced h p
  obtain ⟨q, hq⟩ := BoxMap.exists_induced_eq_mk _ (ofPath F p).target (e t) a q₀
  exact ⟨q, (he t _).trans hq⟩

/-- Property. The maps of a spatial refinement reach only the spheres that the
correspondences reach: if the map of a sequence `p`, at some value of the parameters,
sends a point of the sphere of `u` to a point of the sphere of `v` other than the base point,
then some element of the correspondence of the composite of `p` has source `u` and target
`v`. -/
theorem exists_source_target_of_map_eq_mk (h : IsSpatialRefinement F k G) {x y : C}
    (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval) (u : (F.obj ⟨x⟩).carrier)
    (v : (F.obj ⟨y⟩).carrier) (q q' : Fin k → unitInterval)
    (hq : G.map p (t, BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q')
    (hq' : BoxMap.Wedge.mk v q' ≠ (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨y⟩).carrier k)) :
    ∃ a : (ofPath F p).carrier, (ofPath F p).source a = u ∧ (ofPath F p).target a = v := by
  obtain ⟨e, he⟩ := exists_map_eq_induced h p
  rw [he] at hq
  by_cases hex : ∃ a, (ofPath F p).source a = u ∧
      ∀ j, (e t).lower a j < q j ∧ (q j : ℝ) < (e t).upper a j
  · obtain ⟨a, rfl, ha⟩ := hex
    rw [BoxMap.induced_mk_of_mem _ _ (e t) a q ha] at hq
    rcases (BoxMap.Wedge.mk_eq_mk_iff _ _ _ _).1 hq with ⟨hv, -⟩ | ⟨-, hb⟩
    · exact ⟨a, rfl, hv⟩
    · exact absurd (BoxMap.Wedge.mk_eq_base v hb) hq'
  · rw [BoxMap.induced_mk_of_forall_not _ _ (e t) u q fun a ha hq => hex ⟨a, ha, hq⟩] at hq
    exact absurd hq.symm hq'

/-- Value. A spatial refinement has the matrix of the diagram as its degrees: for a sequence `p`
of composable morphisms and a value `t` of the parameters, the points of the
sphere of `u` that the map of `p` at `t` sends to a given point of the sphere of `v`, other
than the base point, are as many as the elements of the correspondence of the composite of
`p` with source `u` and target `v`. -/
theorem card_map_fibre (h : IsSpatialRefinement F k G) {x y : C} (p : Quiver.Path x y)
    (t : Fin (p.length - 1) → unitInterval) (u : (F.obj ⟨x⟩).carrier)
    (v : (F.obj ⟨y⟩).carrier) (q₀ : Fin k → unitInterval)
    (hq₀ : BoxMap.Wedge.mk v q₀ ≠ (BoxMap.Wedge.base : BoxMap.Wedge (F.obj ⟨y⟩).carrier k)) :
    Nat.card {q : Fin k → unitInterval //
        G.map p (t, BoxMap.Wedge.mk u q) = BoxMap.Wedge.mk v q₀} =
      Nat.card {a : (ofPath F p).carrier //
        (ofPath F p).source a = u ∧ (ofPath F p).target a = v} := by
  obtain ⟨e, he⟩ := exists_map_eq_induced h p
  rw [← SpatialRefinementSanity.card_induced_fibre _ _ (e t) u v q₀ hq₀]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => by rw [he])

/-- Property. A diagram with a spatial refinement of dimension zero sends every morphism to a
correspondence with an injective source map: two disjoint boxes do not fit in a point. -/
theorem source_injective_of_zero
    {G : HomotopyCoherentDiagram (fun c : C => BoxMap.Wedge (F.obj ⟨c⟩).carrier 0)
      fun _ => BoxMap.Wedge.base}
    (h : IsSpatialRefinement F 0 G) {x y : C} (f : x ⟶ y) :
    Function.Injective (F.map f.toLoc).source := by
  obtain ⟨e, -⟩ := exists_map_eq_induced h f.toPath
  have h' : Function.Injective (F.map (composePath f.toPath).toLoc).source :=
    BoxMap.Config.injective_of_zero (e fun _ => 0)
  rwa [composePath_toPath] at h'

/-- The correspondence with two elements from a point to a point. -/
def twoPoints : (⟨PUnit.{1}, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨PUnit.{1}, inferInstance⟩ :=
  ⟨Bool, inferInstance, fun _ => PUnit.unit, fun _ => PUnit.unit⟩

/-- Non-example. The diagram on the chain `0 < 1` that sends the morphism to the
correspondence with two elements from a point to a point has no spatial refinement of
dimension zero: no homotopy coherent diagram of the wedges of spheres of dimension zero is
one. -/
theorem not_exists_isSpatialRefinement_twoPoints_zero :
    ¬ ∃ G, IsSpatialRefinement (PosetLax.arrowFunctor twoPoints) 0 G := by
  rintro ⟨G, h⟩
  have hinj := source_injective_of_zero h (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)
  rw [PosetLax.arrowFunctor_map] at hinj
  exact Bool.noConfusion (hinj (a₁ := true) (a₂ := false) rfl)

/-- Example. The same diagram has a spatial refinement of dimension one. -/
theorem exists_isSpatialRefinement_twoPoints_one :
    ∃ G, IsSpatialRefinement (PosetLax.arrowFunctor twoPoints) 1 G :=
  exists_isSpatialRefinement (chainLengthLE_fin 1) _ 1 le_rfl

/-- Value. Every spatial refinement of that diagram has degree two: every point of the sphere
at `1` other than the base point is the image of exactly two points of the sphere at `0`. -/
theorem card_map_fibre_twoPoints {k : ℕ}
    {G : HomotopyCoherentDiagram
      (fun c : Fin 2 => BoxMap.Wedge ((PosetLax.arrowFunctor twoPoints).obj ⟨c⟩).carrier k)
      fun _ => BoxMap.Wedge.base}
    (h : IsSpatialRefinement (PosetLax.arrowFunctor twoPoints) k G) (f : (0 : Fin 2) ⟶ 1)
    (q₀ : Fin k → unitInterval)
    (hq₀ : BoxMap.Wedge.mk PUnit.unit q₀ ≠ (BoxMap.Wedge.base : BoxMap.Wedge PUnit.{1} k)) :
    Nat.card {q : Fin k → unitInterval //
        G.map f.toPath (fun _ => 0, BoxMap.Wedge.mk PUnit.unit q) =
          BoxMap.Wedge.mk PUnit.unit q₀} = 2 := by
  have key : ∀ A : (⟨PUnit.{1}, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨PUnit.{1}, inferInstance⟩,
      A = twoPoints →
        Nat.card {a : A.carrier // A.source a = PUnit.unit ∧ A.target a = PUnit.unit} = 2 := by
    rintro A rfl
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun a => ⟨rfl, rfl⟩)]
    exact (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool
  have hA : (PosetLax.arrowFunctor twoPoints).map (composePath f.toPath).toLoc = twoPoints := by
    rw [composePath_toPath]
    exact PosetLax.arrowFunctor_map twoPoints _
  exact (card_map_fibre h f.toPath (fun _ => 0) PUnit.unit PUnit.unit q₀
    hq₀).trans (key _ hA)

/-- The point of the unit box with all coordinates equal to `1/2`. -/
noncomputable def centre (k : ℕ) : Fin k → unitInterval :=
  fun _ => ⟨1 / 2, by norm_num, by norm_num⟩

/-- The centre of a box is not collapsed to the base point. -/
theorem mk_centre_ne_base {X : Type u} (x : X) (k : ℕ) :
    BoxMap.Wedge.mk x (centre k) ≠ (BoxMap.Wedge.base : BoxMap.Wedge X k) := by
  intro h
  obtain ⟨j, hj | hj⟩ := (BoxMap.Wedge.mk_eq_base_iff _ _).1 h
  · have h0 := congrArg Subtype.val hj
    change (1 / 2 : ℝ) = 0 at h0
    norm_num at h0
  · have h1 := congrArg Subtype.val hj
    change (1 / 2 : ℝ) = 1 at h1
    norm_num at h1

/-- Non-example. On a partially ordered set, the maps between different elements that are
constant at the base points form a homotopy coherent diagram of the wedges. If this diagram is
a spatial refinement of `F`, then the correspondence of every morphism between different
elements is empty: a box map with a box is not constant. -/
theorem isEmpty_of_isSpatialRefinement_constant {P : Type u₁} [PartialOrder P]
    {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete P) FiniteSet.{u}} {k : ℕ}
    (h : IsSpatialRefinement F k
      (HomotopyCoherentDiagram.constant (fun c : P => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
        fun _ => BoxMap.Wedge.base))
    {x y : P} (hxy : x ≠ y) (f : x ⟶ y) : IsEmpty (ofPath F f.toPath).carrier := by
  refine ⟨fun a => ?_⟩
  obtain ⟨q, hq⟩ := exists_map_eq_mk h f.toPath (fun _ => 0) a (centre k)
  rw [HomotopyCoherentDiagram.constant_map_of_ne _ _ hxy] at hq
  exact mk_centre_ne_base _ k hq.symm

/-- Non-example. The diagram of constant maps on the chain `0 < 1` is not a spatial
refinement, of any dimension, of the diagram that sends the morphism to the correspondence
with two elements from a point to a point. -/
theorem not_isSpatialRefinement_constant_twoPoints (k : ℕ) :
    ¬ IsSpatialRefinement (PosetLax.arrowFunctor twoPoints) k
      (HomotopyCoherentDiagram.constant
        (fun c : Fin 2 => BoxMap.Wedge ((PosetLax.arrowFunctor twoPoints).obj ⟨c⟩).carrier k)
        fun _ => BoxMap.Wedge.base) := by
  intro h
  have hf : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hE := isEmpty_of_isSpatialRefinement_constant h (by decide) hf
  have hA : (PosetLax.arrowFunctor twoPoints).map (composePath hf.toPath).toLoc = twoPoints := by
    rw [composePath_toPath]
    exact PosetLax.arrowFunctor_map twoPoints _
  have key : ∀ A : (⟨PUnit.{1}, inferInstance⟩ : FiniteSet.{0}) ⟶ ⟨PUnit.{1}, inferInstance⟩,
      A = twoPoints → ¬ IsEmpty A.carrier := by
    rintro A rfl
    exact fun hE => hE.false true
  exact key _ hA hE

/-- A set with one element, as an object of the Burnside category. -/
def point : FiniteSet.{0} :=
  ⟨PUnit.{1}, inferInstance⟩

/-- The empty correspondence from a point to a point. -/
def noPoints : point ⟶ point :=
  ⟨PEmpty.{1}, inferInstance, fun a => a.elim, fun a => a.elim⟩

/-- The data, on the chain `0 < 1 < 2`, of the diagram that sends every element to the set
with one element and every strict inequality to the empty correspondence. -/
def emptyChainData : PosetLax.Data (Fin 3) FiniteSet.{0} where
  obj _ := point
  map _ := noPoints
  mapComp _ _ := ⟨⟨fun p => p.1.1, fun a => a.elim, fun p => p.1.1.elim, fun a => a.elim⟩,
    fun p => p.1.1.elim, fun p => p.1.1.elim⟩
  assoc {a b c d} h₁ h₂ h₃ := absurd (show a.val + 3 ≤ d.val from by
    have h₁' : a.val < b.val := h₁
    have h₂' : b.val < c.val := h₂
    have h₃' : c.val < d.val := h₃
    omega) (by have := d.isLt; omega)

/-- The diagram on the chain `0 < 1 < 2` with a set with one element at every object and the
empty correspondence on every non-identity morphism. -/
noncomputable def emptyChain : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 3))
    FiniteSet.{0} :=
  emptyChainData.toFunctor

/-- A collection of little boxes without boxes induces the constant map. -/
theorem induced_eq_base_of_isEmpty {k : ℕ} {A X Y : Type} [IsEmpty A] (s : A → X) (t : A → Y)
    (e : BoxMap.Config k s) (z : BoxMap.Wedge X k) :
    BoxMap.induced s t e z = BoxMap.Wedge.base := by
  induction z using BoxMap.Wedge.ind with
  | hbase => exact BoxMap.induced_base s t e
  | hmk x p => exact BoxMap.induced_mk_of_forall_not s t e x p fun a => isEmptyElim a

/-- Property (the maps of the longer sequences are constrained, not only those of the
morphisms). In a spatial refinement of the diagram on the chain `0 < 1 < 2` with empty
correspondences, the map of the sequence of the two morphisms `0 < 1` and `1 < 2` is constant
at the base point at every value of the parameter, not only at `0` and `1`: it is a box map
without boxes. -/
theorem map_comp_eq_base_of_emptyChain {k : ℕ}
    {G : HomotopyCoherentDiagram
      (fun c : Fin 3 => BoxMap.Wedge (emptyChain.obj ⟨c⟩).carrier k)
      fun _ => BoxMap.Wedge.base}
    (h : IsSpatialRefinement emptyChain k G) (f : (0 : Fin 3) ⟶ 1) (g : (1 : Fin 3) ⟶ 2)
    (t : Fin ((f.toPath.comp g.toPath).length - 1) → unitInterval)
    (a : BoxMap.Wedge (emptyChain.obj ⟨0⟩).carrier k) :
    G.map (f.toPath.comp g.toPath) (t, a) = BoxMap.Wedge.base := by
  obtain ⟨e, he⟩ := exists_map_eq_induced h (f.toPath.comp g.toPath)
  have hA : emptyChain.map (composePath (f.toPath.comp g.toPath)).toLoc = noPoints :=
    emptyChainData.toFunctor_map_of_lt _ (by decide : (0 : Fin 3) < 2)
  have key : ∀ A : point ⟶ point, A = noPoints → ∀ (e : BoxMap.Config k A.source) z,
      BoxMap.induced A.source A.target e z = BoxMap.Wedge.base := by
    rintro A rfl e z
    have : IsEmpty noPoints.carrier := inferInstanceAs (IsEmpty PEmpty.{1})
    exact induced_eq_base_of_isEmpty _ _ e z
  exact (he t a).trans (key _ hA (e t) a)

/-- The map of one morphism in a homotopy coherent diagram. -/
def mapOf (G : HomotopyCoherentDiagram (fun c : C => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
    fun _ => BoxMap.Wedge.base) {x y : C} (f : x ⟶ y) :
    BoxMap.Wedge (F.obj ⟨x⟩).carrier k → BoxMap.Wedge (F.obj ⟨y⟩).carrier k :=
  fun a => G.map f.toPath (fun _ => 0, a)

/-- Property. For two composable morphisms `f` and `g`, a spatial refinement joins the
composite of the maps of `f` and of `g` to the map of `f ≫ g` by a path of disjoint box maps
that refine the correspondence of the composite: a continuous path of collections of little
boxes whose box map is the composite of the two maps at `0` and the map of the composite at
`1`. -/
theorem exists_path_config (h : IsSpatialRefinement F k G) {x y z : C} (f : x ⟶ y)
    (g : y ⟶ z) :
    ∃ e : C(unitInterval, BoxMap.Config k (ofPath F (f.toPath.comp g.toPath)).source),
      BoxMap.induced (ofPath F (f.toPath.comp g.toPath)).source
          (ofPath F (f.toPath.comp g.toPath)).target (e 0) = mapOf G g ∘ mapOf G f ∧
      BoxMap.induced (ofPath F (f.toPath.comp g.toPath)).source
          (ofPath F (f.toPath.comp g.toPath)).target (e 1) = mapOf G (f ≫ g) := by
  obtain ⟨e, he⟩ := exists_map_eq_induced h (f.toPath.comp g.toPath)
  refine ⟨e.comp ⟨fun s _ => s, continuous_pi fun _ => continuous_id⟩, funext fun a => ?_,
    funext fun a => ?_⟩
  · exact (he (fun _ => 0) a).symm.trans (G.map_zero f.toPath g.toPath (fun _ => 0) a rfl)
  · have h1 := G.map_one Quiver.Path.nil f g Quiver.Path.nil (fun _ => 1) a rfl
    have hl : G.map (f.toPath.comp g.toPath) (fun _ => 1, a) =
        G.map ((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil))
          (fun _ : Fin (((Quiver.Path.nil.cons f).comp (g.toPath.comp Quiver.Path.nil)).length - 1)
            => (1 : unitInterval), a) := rfl
    refine (he (fun _ => 1) a).symm.trans (hl.trans (h1.trans ?_))
    change G.map (f ≫ g).toPath _ = G.map (f ≫ g).toPath _
    congr 2
    funext j
    exact j.elim0

/-- Example. The maps of a spatial refinement depend on the parameters. There are a diagram
`F` on the chain `0 < 1 < 2` and a spatial refinement of `F` of dimension two in which the
composite of the maps of `0 < 1` and of `1 < 2` is not the map of `0 < 2`: the map of the
sequence of the two morphisms is the first of them at the parameter `0` and the second at the
parameter `1`. -/
theorem exists_isSpatialRefinement_not_commutative :
    ∃ (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Fin 3)) FiniteSet.{0})
      (G : HomotopyCoherentDiagram (fun c : Fin 3 => BoxMap.Wedge (F.obj ⟨c⟩).carrier 2)
        fun _ => BoxMap.Wedge.base),
      IsSpatialRefinement F 2 G ∧
        ∃ (f : (0 : Fin 3) ⟶ 1) (g : (1 : Fin 3) ⟶ 2) (a : BoxMap.Wedge (F.obj ⟨0⟩).carrier 2),
          G.map g.toPath (fun _ => 0, G.map f.toPath (fun _ => 0, a)) ≠
            G.map (f ≫ g).toPath (fun _ => 0, a) := by
  obtain ⟨R, f, g, a, hne⟩ := SpatialRefinementSanity.exists_not_commutative
  exact ⟨_, R.diagram, ⟨R, rfl⟩, f, g, a, hne⟩

section Square

open Published3.BurnsideFunctor

/-- In dimension one the interval of a pair `(b, a)` in a composite of collections lies in the
interval of `a`; so the order of two such intervals is that of the intervals of the second
elements, if these are different. -/
theorem boxComp_upper_lt_lower_iff {X Y Z : FiniteSet.{u}} {A : X ⟶ Y} {B : Y ⟶ Z}
    (e₂ : BoxMap.Config 1 B.source) (e₁ : BoxMap.Config 1 A.source) (c c' : (A ≫ B).carrier)
    (hne : c.1.2 ≠ c'.1.2) (hs : A.source c.1.2 = A.source c'.1.2) :
    (boxComp e₂ e₁).upper c 0 < (boxComp e₂ e₁).lower c' 0 ↔
      e₁.upper c.1.2 0 < e₁.lower c'.1.2 0 := by
  have hu : (boxComp e₂ e₁).upper c 0 =
      e₁.lower c.1.2 0 + (e₁.upper c.1.2 0 - e₁.lower c.1.2 0) * e₂.upper c.1.1 0 := rfl
  have hl : (boxComp e₂ e₁).lower c' 0 =
      e₁.lower c'.1.2 0 + (e₁.upper c'.1.2 0 - e₁.lower c'.1.2 0) * e₂.lower c'.1.1 0 := rfl
  rw [hu, hl]
  have w := sub_pos.2 (e₁.lower_lt_upper c.1.2 0)
  have w' := sub_pos.2 (e₁.lower_lt_upper c'.1.2 0)
  have b₁ := (e₂.lower_nonneg c.1.1 0).trans (e₂.lower_lt_upper c.1.1 0).le
  have b₂ := e₂.upper_le_one c.1.1 0
  have b₁' := e₂.lower_nonneg c'.1.1 0
  have b₂' := (e₂.lower_lt_upper c'.1.1 0).le.trans (e₂.upper_le_one c'.1.1 0)
  obtain ⟨j, hj⟩ := e₁.exists_lt_of_ne hne hs
  obtain rfl : j = 0 := Subsingleton.elim _ _
  constructor
  · intro h
    refine hj.resolve_right fun hj' => ?_
    nlinarith
  · intro h
    nlinarith

/-- In a refinement of dimension one of a functor on the square: the interval of the element `d` of
the diagonal or of an edge lies to the left of the interval of `d'`. -/
def Before {θ : Bool → (Bool × Bool ≃ Bool × Bool)} (R : SpatialRefinement (squareFunctor θ) 1)
    {u v : Cube 2} (f : u ⟶ v) (h : coords v < coords u)
    (d d' : SquareElements (coords u) (coords v)) : Prop :=
  (SpatialRefinementSanity.boxesOf R f).upper ((squareElementsEquiv θ f h).symm d) 0 <
    (SpatialRefinementSanity.boxesOf R f).lower ((squareElementsEquiv θ f h).symm d') 0

/-- The intervals of two different elements are ordered in exactly one of the two ways. -/
theorem before_iff_not_before {θ : Bool → (Bool × Bool ≃ Bool × Bool)}
    (R : SpatialRefinement (squareFunctor θ) 1) {u v : Cube 2} (f : u ⟶ v)
    (h : coords v < coords u) {d d' : SquareElements (coords u) (coords v)} (hd : d ≠ d') :
    Before R f h d d' ↔ ¬ Before R f h d' d := by
  unfold Before
  set e := SpatialRefinementSanity.boxesOf R f
  obtain ⟨j, hj⟩ := e.exists_lt_of_ne ((squareElementsEquiv θ f h).symm.injective.ne hd) rfl
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h₁ := e.lower_lt_upper ((squareElementsEquiv θ f h).symm d) 0
  have h₂ := e.lower_lt_upper ((squareElementsEquiv θ f h).symm d') 0
  constructor
  · intro h₃ h₄
    linarith
  · exact hj.resolve_right

/-- The order of the intervals on the diagonal: for two edges `f` and `g` one after the other, the
intervals of two pairs with different elements of `f` are ordered as the intervals of these
elements. -/
theorem before_squareComp_iff {θ : Bool → (Bool × Bool ≃ Bool × Bool)}
    (R : SpatialRefinement (squareFunctor θ) 1) {u v w : Cube 2} (f : u ⟶ v) (g : v ⟶ w)
    (h₁ : coords v < coords u) (h₂ : coords w < coords v)
    (b b' : SquareElements (coords v) (coords w)) {a a' : SquareElements (coords u) (coords v)}
    (ha : a ≠ a') :
    Before R (f ≫ g) (h₂.trans h₁) (squareComp (θ (v.vertex 0)) h₁ h₂ (b, a))
        (squareComp (θ (v.vertex 0)) h₁ h₂ (b', a')) ↔ Before R f h₁ a a' := by
  have hc : ∀ b a, (squareElementsEquiv θ (f ≫ g) (h₂.trans h₁)).symm
      (squareComp (θ (v.vertex 0)) h₁ h₂ (b, a)) =
        ((squareFunctor θ).mapComp f.toLoc g.toLoc).toEquiv
          ⟨((squareElementsEquiv θ g h₂).symm b, (squareElementsEquiv θ f h₁).symm a), rfl⟩ := by
    intro b a
    rw [Equiv.symm_apply_eq, squareFunctor_mapComp θ f g h₁ h₂, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  unfold Before
  rw [hc, hc]
  let c (b a) : (SpatialRefinementSanity.compOf (squareFunctor θ) f g).carrier :=
    ⟨((squareElementsEquiv θ g h₂).symm b, (squareElementsEquiv θ f h₁).symm a), rfl⟩
  exact (SpatialRefinementSanity.upper_lt_lower_mapComp_iff R f g (c b a) (c b' a') rfl).symm.trans
    (boxComp_upper_lt_lower_iff _ _ (c b a) (c b' a')
      ((squareElementsEquiv θ f h₁).symm.injective.ne ha) rfl)

/-- The bijections of the exchange: the elements on the diagonal of the square are the pairs of
elements of two edges, written in one order for one way around the square and in the other order
for the other way. -/
def exchange (b : Bool) : Bool × Bool ≃ Bool × Bool :=
  bif b then Equiv.refl _ else Equiv.prodComm Bool Bool

/-- **The bijections of the functor matter.**  The functor on the square with the bijections of the
exchange has no spatial refinement of dimension one: the two ways around the square order the four
intervals on the diagonal by rows and by columns. -/
theorem not_exists_isSpatialRefinement_exchange :
    ¬ ∃ G, IsSpatialRefinement (squareFunctor exchange) 1 G := by
  rintro ⟨-, R, -⟩
  have lt : ∀ {v w : Cube 2}, (coords w ≤ coords v ∧ ¬ coords v ≤ coords w) →
    coords w < coords v := lt_iff_le_not_ge.2
  let f : (⟨![true, true]⟩ : Cube 2) ⟶ ⟨![true, false]⟩ := ⟨⟨by decide⟩⟩
  let g : (⟨![true, false]⟩ : Cube 2) ⟶ ⟨![false, false]⟩ := ⟨⟨by decide⟩⟩
  let f' : (⟨![true, true]⟩ : Cube 2) ⟶ ⟨![false, true]⟩ := ⟨⟨by decide⟩⟩
  let g' : (⟨![false, true]⟩ : Cube 2) ⟶ ⟨![false, false]⟩ := ⟨⟨by decide⟩⟩
  have hf := lt (v := ⟨![true, true]⟩) (w := ⟨![true, false]⟩) (by decide)
  have hg := lt (v := ⟨![true, false]⟩) (w := ⟨![false, false]⟩) (by decide)
  have hf' := lt (v := ⟨![true, true]⟩) (w := ⟨![false, true]⟩) (by decide)
  have hg' := lt (v := ⟨![false, true]⟩) (w := ⟨![false, false]⟩) (by decide)
  have rows : ∀ b b' a a' : Bool, a ≠ a' →
      (Before R (f ≫ g) (hg.trans hf) (b, a) (b', a') ↔ Before R f hf a a') :=
    fun b b' a a' ha => before_squareComp_iff R f g hf hg b b' ha
  have columns : ∀ b b' a a' : Bool, a ≠ a' →
      (Before R (f ≫ g) (hg.trans hf) (a, b) (a', b') ↔ Before R f' hf' a a') :=
    fun b b' a a' ha => before_squareComp_iff R f' g' hf' hg' b b' ha
  have h₁ := (rows false true false true (by decide)).symm.trans
    (columns false true false true (by decide))
  have h₂ := (rows true false false true (by decide)).symm.trans
    (columns false true true false (by decide))
  have h₃ := before_iff_not_before R f' hf' (show (false : Bool) ≠ true by decide)
  exact iff_not_self ((h₁.symm.trans h₂).symm.trans h₃)

/-- Example. The functor with the same correspondences, in which the elements of the diagonal are
written in one order for both ways around the square, has a spatial refinement of dimension one. -/
theorem exists_isSpatialRefinement_square_one :
    ∃ G, IsSpatialRefinement (squareFunctor fun _ => Equiv.refl _) 1 G := by
  obtain ⟨R⟩ := ComplementaryLemmas.StrictBoxes.nonempty_spatialRefinement_square
  exact ⟨R.diagram, R, rfl⟩

/-- Example. In dimension two the functor of the exchange has a spatial refinement too. -/
theorem exists_isSpatialRefinement_exchange_two :
    ∃ G, IsSpatialRefinement (squareFunctor exchange) 2 G :=
  exists_isSpatialRefinement (chainLengthLE_cube 2) _ 2 le_rfl

end Square

end IsSpatialRefinementSanity

end Burnside
