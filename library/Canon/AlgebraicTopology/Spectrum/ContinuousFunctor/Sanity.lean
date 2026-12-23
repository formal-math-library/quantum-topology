/-
Tests for `PointedTop`, the category of based spaces and based maps, and for its full subcategory
of finite based CW-spaces.
-/
import Canon.AlgebraicTopology.Spectrum.ContinuousFunctor
import Canon.Lemmas.ComplementaryLemmas.ContinuousFunctor.Discretize
import Canon.Lemmas.ComplementaryLemmas.ContinuousFunctor.SmashCopies
import Canon.Lemmas.ComplementaryLemmas.WSpace.Instances
import Canon.Lemmas.Topology.CWComplex.FiniteSpaces
import Canon.Topology.Homotopy.FiniteCW
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Topology.Compactification.StoneCech

/-!
# Tests for the category of based spaces

An object of `PointedTop` is a topological space with a base point, and a morphism is a
continuous map which sends the base point to the base point.  The examples are the real line
based at `0`, the circle based at `1`, the two-point space `S⁰` and the one-point space.

* The morphisms `X ⟶ Y` are exactly the continuous maps which preserve the base point
  (`exists_hom_iff`).
* The one-point space is a zero object, and the constant maps are the zero morphisms.

A finite based CW-space (`PointedTop.IsFiniteCW`) is a based space whose underlying space is
Hausdorff and has a CW structure with finitely many cells; these are the objects of the category
`PointedTop.FiniteCW`.

* A finite based CW-space is compact and has finitely many connected components.  The property
  does not depend on the base point, it is carried along homeomorphisms, and it holds for products.
* Examples: the finite discrete spaces, among them the point and `S⁰`, the circle, the torus and
  the spheres of the sphere spectrum.
* The line and the discrete space of the natural numbers are CW complexes with infinitely many
  cells, and they are not finite based CW-spaces; neither is the Cantor space, which is compact
  and Hausdorff; neither is the Sierpiński space, which has a finite cell structure in Mathlib's
  sense and is not Hausdorff.
* The morphisms of `PointedTop.FiniteCW` are the based continuous maps (`exists_finiteCW_hom_iff`),
  so that the category is a full subcategory of `PointedTop`; there are two morphisms from `S⁰`
  to `S⁰`, and the point is a zero object.
* The category is equivalent to `PointedTopCat.FiniteCW`, the category of finite based CW-spaces
  among the spaces under the one-point space.

For continuous functors (`PointedTop.ContinuousFunctorOn`) and functors which are continuous in each
of two variables (`PointedTop.BiContinuousFunctor`):

* On the finite based CW-spaces, for compactly generated values, the condition is continuity for the
  compact-open topologies (`exists_continuousFunctorOn_iff`).
* A continuous functor carries homotopic maps to homotopic maps and a point to a point.
* The functor which sends `K` to a wedge of countably many copies of `K` is an example, though its
  value `F f x` is not continuous in `(f, x)` for the product topology; the same with `K ∧ L` is an
  example with two variables.
* Giving a space the discrete topology is not continuous, and adding a point does not carry constant
  maps to constant maps.
* The diagonal of a functor of two variables is a continuous functor, and the inclusion of the
  finite based CW-spaces is not such a diagonal.

For continuous triples (`PointedTop.ContinuousTriple`) the identity and the square `X ↦ X × X`
are examples on all based spaces, and their multiplications along a pairing are computed; adding
a disjoint point is a triple which is not pointed, and the Stone–Čech compactification is a
pointed triple which is not continuous.
-/

noncomputable section

namespace PointedTop.Sanity

universe u

open CategoryTheory Topology

/-! ### Objects -/

/-- The real line based at `a`. -/
abbrev line (a : ℝ) : PointedTop.{0} := ⟨ℝ, a⟩

/-- The circle based at `1`. -/
abbrev circle : PointedTop.{0} := ⟨Circle, 1⟩

/-- The two-point space `S⁰`, based at `false`. -/
abbrev sphereZero : PointedTop.{0} := ⟨Bool, false⟩

/-- The one-point space. -/
abbrev point : PointedTop.{0} := ⟨PUnit, PUnit.unit⟩

/-! ### Morphisms -/

/-- A morphism of based spaces sends the base point to the base point. -/
theorem hom_base {X Y : PointedTop.{u}} (f : X ⟶ Y) : f.1 X.base = Y.base :=
  f.2

/-- A morphism of based spaces is continuous. -/
theorem continuous_hom {X Y : PointedTop.{u}} (f : X ⟶ Y) : Continuous f.1 :=
  f.1.continuous

/-- Two morphisms of based spaces with the same values are equal. -/
theorem hom_ext {X Y : PointedTop.{u}} {f g : X ⟶ Y} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- **The morphisms are the based continuous maps.**  A map between the underlying spaces of two
objects of `PointedTop` underlies a morphism exactly when it is continuous and sends the base
point to the base point. -/
theorem exists_hom_iff (X Y : PointedTop.{u}) (φ : X → Y) :
    (∃ f : X ⟶ Y, ∀ x, f.1 x = φ x) ↔ Continuous φ ∧ φ X.base = Y.base := by
  constructor
  · rintro ⟨f, hf⟩
    have e : φ = f.1 := funext fun x => (hf x).symm
    rw [e]
    exact ⟨f.1.continuous, f.2⟩
  · rintro ⟨hc, hb⟩
    exact ⟨⟨⟨φ, hc⟩, hb⟩, fun _ => rfl⟩

/-! ### The zero object and the zero morphisms -/

/-- The constant map to the base point is a morphism, with the value the base point. -/
theorem const_apply (X Y : PointedTop.{u}) (x : X) : (PointedTop.const X Y).1 x = Y.base :=
  rfl

/-- A constant map followed by a morphism is the constant map. -/
theorem const_comp {X Y Z : PointedTop.{u}} (g : Y ⟶ Z) :
    PointedTop.const X Y ≫ g = PointedTop.const X Z :=
  hom_ext fun _ => g.2

/-- A morphism followed by a constant map is the constant map. -/
theorem comp_const {X Y Z : PointedTop.{u}} (f : X ⟶ Y) :
    f ≫ PointedTop.const Y Z = PointedTop.const X Z :=
  hom_ext fun _ => rfl

/-- The one-point space is a zero object of `PointedTop`: there is exactly one morphism from it
to any based space, and exactly one from any based space to it. -/
theorem isZero_point : Limits.IsZero (point : PointedTop.{0}) := by
  refine ⟨fun Y => ⟨⟨⟨PointedTop.const point Y⟩, fun f => hom_ext fun x => ?_⟩⟩,
    fun Y => ⟨⟨⟨PointedTop.const Y point⟩, fun f => hom_ext fun x => rfl⟩⟩⟩
  cases x
  exact f.2

/-- The circle is not a zero object of `PointedTop`: its identity is not constant. -/
theorem not_isZero_circle : ¬ Limits.IsZero (circle : PointedTop.{0}) := fun h => by
  have e : (𝟙 circle : circle ⟶ circle) = PointedTop.const circle circle :=
    h.eq_of_src _ _
  have h1 := congrArg (fun f : circle ⟶ circle => f.1 (-1 : Circle)) e
  have h2 : (-1 : Circle) = 1 := h1
  have h3 := congrArg (fun z : Circle => (z : ℂ)) h2
  simp only [Circle.coe_neg, Circle.coe_one] at h3
  norm_num at h3

/-! ### Isomorphisms -/

/-- An isomorphism of based spaces is a homeomorphism of the underlying spaces which sends the
base point to the base point. -/
def homeomorphOfIso {X Y : PointedTop.{u}} (e : X ≅ Y) : X ≃ₜ Y where
  toFun := e.hom.1
  invFun := e.inv.1
  left_inv x := congrArg (fun f : X ⟶ X => f.1 x) e.hom_inv_id
  right_inv y := congrArg (fun f : Y ⟶ Y => f.1 y) e.inv_hom_id
  continuous_toFun := e.hom.1.continuous
  continuous_invFun := e.inv.1.continuous

/-! ### Finite based CW-spaces: properties -/

/-- A finite based CW-space is a Hausdorff space. -/
theorem t2Space_of_isFiniteCW {X : PointedTop.{u}} (h : IsFiniteCW X) : T2Space X :=
  h.1

/-- A finite based CW-space is compact: it is the union of its finitely many closed cells. -/
theorem compactSpace_of_isFiniteCW {X : PointedTop.{u}} (h : IsFiniteCW X) : CompactSpace X := by
  obtain ⟨-, _, _⟩ := h
  exact CWComplex.compactSpace_of_finite

/-- A finite based CW-space has finitely many connected components: every closed cell is
connected. -/
theorem finite_connectedComponents_of_isFiniteCW {X : PointedTop.{u}} (h : IsFiniteCW X) :
    Finite (ConnectedComponents X) := by
  obtain ⟨-, _, _⟩ := h
  exact CWComplex.finite_connectedComponents

/-- A based space whose underlying space is homeomorphic to that of a finite based CW-space is a
finite based CW-space.  The homeomorphism need not respect the base points: the CW structure is
not part of the data, and the base point plays no role. -/
theorem isFiniteCW_of_homeomorph {X Y : PointedTop.{u}} (e : X ≃ₜ Y) (h : IsFiniteCW X) :
    IsFiniteCW Y :=
  ⟨have := h.1; e.t2Space, exists_finite_cwComplex_of_homeomorph h.2 e⟩

/-- Any point of a finite based CW-space may be taken as the base point. -/
theorem isFiniteCW_of_point {X : PointedTop.{u}} (h : IsFiniteCW X) (x : X) :
    IsFiniteCW (⟨X, x⟩ : PointedTop.{u}) :=
  isFiniteCW_of_homeomorph (X := X) (Y := ⟨X, x⟩) (Homeomorph.refl X) h

/-- A based space isomorphic to a finite based CW-space is a finite based CW-space. -/
theorem isFiniteCW_of_iso {X Y : PointedTop.{u}} (e : X ≅ Y) (h : IsFiniteCW X) : IsFiniteCW Y :=
  isFiniteCW_of_homeomorph (homeomorphOfIso e) h

/-- The product of two finite based CW-spaces, based at the pair of the base points, is a finite
based CW-space. -/
theorem isFiniteCW_prod {X Y : PointedTop.{u}} (hX : IsFiniteCW X) (hY : IsFiniteCW Y) :
    IsFiniteCW (⟨X × Y, (X.base, Y.base)⟩ : PointedTop.{u}) :=
  ⟨have := hX.1; have := hY.1; inferInstance, exists_finite_cwComplex_prod hX.2 hY.2⟩

/-! ### Finite based CW-spaces: examples -/

/-- A finite discrete based space is a finite based CW-space: its points are the cells. -/
theorem isFiniteCW_of_finite_discrete (X : PointedTop.{u}) [DiscreteTopology X] [Finite X] :
    IsFiniteCW X :=
  ⟨inferInstance, CWComplex.exists_finite_of_finite_discrete X⟩

/-- The one-point space is a finite based CW-space. -/
theorem isFiniteCW_point : IsFiniteCW point :=
  isFiniteCW_of_finite_discrete point

/-- The two-point space `S⁰` is a finite based CW-space. -/
theorem isFiniteCW_sphereZero : IsFiniteCW sphereZero :=
  isFiniteCW_of_finite_discrete sphereZero

/-- The circle is a finite based CW-space, with one cell of dimension zero and one of dimension
one. -/
theorem isFiniteCW_circle : IsFiniteCW circle :=
  ⟨inferInstance, exists_finite_cwComplex_of_homeomorph UnitAddCircle.exists_finite_cwComplex
    (AddCircle.homeomorphCircle one_ne_zero)⟩

/-- The torus is a finite based CW-space. -/
theorem isFiniteCW_torus : IsFiniteCW (⟨Circle × Circle, (1, 1)⟩ : PointedTop.{0}) :=
  isFiniteCW_prod isFiniteCW_circle isFiniteCW_circle

/-- The sphere `Sⁿ`, the one-point compactification of `ℝⁿ` based at the point at infinity, which
is the `n`-th space of the sphere spectrum, is a finite based CW-space, with two cells. -/
theorem isFiniteCW_sphere (n : ℕ) : IsFiniteCW ((MatrixGroupSpectrum.sphere ℝ).level n) :=
  ⟨inferInstanceAs (T2Space (OnePoint (Fin n → ℝ))), OnePoint.exists_finite_cwComplex n⟩

/-! ### Finite based CW-spaces: spaces which are not -/

/-- The real line is not a finite based CW-space, whatever the base point: it is a CW complex,
with infinitely many cells, and it is not compact. -/
theorem not_isFiniteCW_line (a : ℝ) : ¬ IsFiniteCW (line a) := fun h =>
  not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) (compactSpace_of_isFiniteCW h)

/-- The discrete space of the natural numbers is a CW complex, with one cell of dimension zero
for each number, and it is not a finite based CW-space: it is not compact. -/
theorem not_isFiniteCW_nat :
    Nonempty (CWComplex (Set.univ : Set ℕ)) ∧ ¬ IsFiniteCW (⟨ℕ, 0⟩ : PointedTop.{0}) :=
  ⟨⟨CWComplex.ofDiscreteTopology⟩, fun h =>
    not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℕ) (compactSpace_of_isFiniteCW h)⟩

/-- The Cantor space is not a finite based CW-space, although it is compact and Hausdorff: it
has infinitely many connected components. -/
theorem not_isFiniteCW_cantor :
    ¬ IsFiniteCW (⟨ℕ → Bool, fun _ => false⟩ : PointedTop.{0}) := fun h => by
  have hfin : Finite (_root_.ConnectedComponents (ℕ → Bool)) :=
    finite_connectedComponents_of_isFiniteCW h
  have hinf : Infinite (_root_.ConnectedComponents (ℕ → Bool)) :=
    infinite_connectedComponents_of_totallyDisconnected
  exact not_finite (_root_.ConnectedComponents (ℕ → Bool))

/-- A set of points of the Sierpiński space, the two-point space `{False, True}` in which
`{True}` is open and `{False}` is not, is closed as soon as it meets each one-point set in a
closed set. -/
theorem isClosed_of_inter_singleton_sierpinski (A : Set Prop)
    (hA : ∀ p : Prop, IsClosed (A ∩ {p})) : IsClosed A := by
  have hT : True ∉ A := fun hmem => by
    have hcl : IsClosed ({True} : Set Prop) := by
      have e : A ∩ {True} = {True} := Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hmem)
      exact e ▸ hA True
    have hmem' : ({True}ᶜ : Set Prop) ∈ 𝓝 False := hcl.isOpen_compl.mem_nhds (by simp)
    rw [nhds_false, Filter.mem_top] at hmem'
    exact (hmem' ▸ Set.mem_univ True : True ∈ ({True}ᶜ : Set Prop)) rfl
  have e : A ∩ {False} = A := Set.inter_eq_left.2 fun p hp => by
    by_cases hp' : p
    · exact absurd (eq_true hp' ▸ hp) hT
    · exact eq_false hp'
  exact e ▸ hA False

/-- The two points of the Sierpiński space are the cells of a finite cell structure in Mathlib's
sense, which does not ask a CW complex to be Hausdorff, and the Sierpiński space is not a finite
based CW-space: it is not a Hausdorff space. -/
theorem not_isFiniteCW_sierpinski :
    (∃ _ : CWComplex (Set.univ : Set Prop), RelCWComplex.Finite (Set.univ : Set Prop)) ∧
      ¬ IsFiniteCW (⟨Prop, False⟩ : PointedTop.{0}) := by
  refine ⟨exists_finite_cwComplex_of_points isClosed_of_inter_singleton_sierpinski, fun h => ?_⟩
  have ht : T2Space Prop := t2Space_of_isFiniteCW h
  obtain ⟨U, V, hU, -, hFU, hTV, hUV⟩ := t2_separation (show (False : Prop) ≠ True by simp)
  have hU' : U ∈ 𝓝 False := hU.mem_nhds hFU
  rw [nhds_false, Filter.mem_top] at hU'
  exact Set.disjoint_left.1 hUV (hU' ▸ Set.mem_univ True) hTV

/-! ### The category of finite based CW-spaces -/

/-- The objects of the category of finite based CW-spaces are the based spaces which are finite
based CW-spaces: a based space underlies an object exactly when it is one. -/
theorem exists_finiteCW_space_eq_iff (X : PointedTop.{u}) :
    (∃ Z : FiniteCW.{u}, Z.space = X) ↔ IsFiniteCW X :=
  ⟨fun ⟨Z, hZ⟩ => hZ ▸ Z.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-- The circle, with any base point, is an object of the category of finite based CW-spaces. -/
theorem exists_finiteCW_space_eq_circle (z : Circle) :
    ∃ Z : FiniteCW.{0}, Z.space = (⟨Circle, z⟩ : PointedTop.{0}) :=
  (exists_finiteCW_space_eq_iff _).2 (isFiniteCW_of_point isFiniteCW_circle z)

/-- The two-point space `S⁰` is an object of the category of finite based CW-spaces: the objects
need not be connected. -/
theorem exists_finiteCW_space_eq_sphereZero : ∃ Z : FiniteCW.{0}, Z.space = sphereZero :=
  (exists_finiteCW_space_eq_iff _).2 isFiniteCW_sphereZero

/-- The real line is not an object of the category of finite based CW-spaces, whatever the base
point: not every based space is an object. -/
theorem not_exists_finiteCW_space_eq_line (a : ℝ) : ¬ ∃ Z : FiniteCW.{0}, Z.space = line a :=
  fun h => not_isFiniteCW_line a ((exists_finiteCW_space_eq_iff _).1 h)

/-- **The morphisms of the category of finite based CW-spaces are the based continuous maps.**  A
map between the underlying spaces of two objects underlies a morphism exactly when it is
continuous and sends the base point to the base point. -/
theorem exists_finiteCW_hom_iff (X Y : FiniteCW.{u}) (φ : X.space → Y.space) :
    (∃ f : X ⟶ Y, ∀ x, f.hom.1 x = φ x) ↔ Continuous φ ∧ φ X.space.base = Y.space.base := by
  rw [← exists_hom_iff]
  exact ⟨fun ⟨f, hf⟩ => ⟨f.hom, hf⟩, fun ⟨f, hf⟩ => ⟨ObjectProperty.homMk f, hf⟩⟩

/-- Two morphisms of finite based CW-spaces with the same values are equal. -/
theorem finiteCW_hom_ext {X Y : FiniteCW.{u}} {f g : X ⟶ Y} (h : ∀ x, f.hom.1 x = g.hom.1 x) :
    f = g :=
  ObjectProperty.hom_ext _ (hom_ext h)

/-- Composition in the category of finite based CW-spaces is composition of maps, and the
identity morphisms are the identity maps. -/
theorem finiteCW_comp_apply {X Y Z : FiniteCW.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.space) :
    (f ≫ g).hom.1 x = g.hom.1 (f.hom.1 x) ∧ (𝟙 X : X ⟶ X).hom.1 x = x :=
  ⟨rfl, rfl⟩

/-- The category of finite based CW-spaces is a full subcategory of the category of based spaces:
the inclusion sends an object to its underlying based space, it is full and it is faithful. -/
theorem full_faithful_finiteCW_ι :
    (ObjectProperty.ι IsFiniteCW.{u}).Full ∧ (ObjectProperty.ι IsFiniteCW.{u}).Faithful ∧
      ∀ X : FiniteCW.{u}, (ObjectProperty.ι IsFiniteCW.{u}).obj X = X.space :=
  ⟨inferInstance, inferInstance, fun _ => rfl⟩

/-- There are exactly two morphisms of finite based CW-spaces from `S⁰` to `S⁰`: the identity and
the constant map. -/
theorem card_finiteCW_hom_sphereZero :
    Nat.card ((⟨sphereZero, isFiniteCW_sphereZero⟩ : FiniteCW.{0}) ⟶
      ⟨sphereZero, isFiniteCW_sphereZero⟩) = 2 := by
  have e : ((⟨sphereZero, isFiniteCW_sphereZero⟩ : FiniteCW.{0}) ⟶
      ⟨sphereZero, isFiniteCW_sphereZero⟩) ≃ Bool :=
    { toFun := fun f => f.hom.1 true
      invFun := fun b => ObjectProperty.homMk
        ⟨⟨fun c : Bool => c && b, continuous_of_discreteTopology⟩, rfl⟩
      left_inv := fun f => finiteCW_hom_ext fun c => by
        cases c
        · exact f.hom.2.symm
        · exact Bool.true_and _
      right_inv := fun b => Bool.true_and b }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The one-point space is a zero object of the category of finite based CW-spaces. -/
theorem isZero_finiteCW_point :
    Limits.IsZero (⟨point, isFiniteCW_point⟩ : FiniteCW.{0}) := by
  refine ⟨fun Y => ⟨⟨⟨ObjectProperty.homMk (PointedTop.const point Y.obj)⟩,
      fun f => finiteCW_hom_ext fun x => ?_⟩⟩,
    fun Y => ⟨⟨⟨ObjectProperty.homMk (PointedTop.const Y.obj point)⟩,
      fun f => finiteCW_hom_ext fun x => rfl⟩⟩⟩
  cases x
  exact f.hom.2

/-! ### The same category over spaces under the point -/

/-- A based space is a finite based CW-space exactly when the corresponding space under the
one-point space satisfies `PointedTopCat.IsFiniteCW`, the condition on the objects of the
category `PointedTopCat.FiniteCW`. -/
theorem isFiniteCW_iff_toPointedTopCat (X : PointedTop.{u}) :
    IsFiniteCW X ↔ PointedTopCat.IsFiniteCW (toPointedTopCat.obj X) :=
  ⟨fun ⟨h, c⟩ => ⟨h, c⟩, fun ⟨h, c⟩ => ⟨h, c⟩⟩

/-- The category of finite based CW-spaces is equivalent to the category
`PointedTopCat.FiniteCW` of finite based CW-spaces among the spaces under the one-point space, by
an equivalence which keeps the underlying space and the base point. -/
theorem exists_equivalence_pointedTopCat_finiteCW :
    ∃ e : FiniteCW.{u} ≌ PointedTopCat.FiniteCW.{u}, ∀ X : FiniteCW.{u},
      (e.functor.obj X).obj = toPointedTopCat.obj X.space := by
  have : PointedTopCat.IsFiniteCW.{u}.IsClosedUnderIsomorphisms := ⟨fun {X Y} i hX => by
    obtain ⟨h, hc⟩ := hX
    let e : X.right ≃ₜ Y.right := TopCat.homeoOfIso ((Under.forget _).mapIso i)
    exact ⟨e.t2Space, exists_finite_cwComplex_of_homeomorph hc e⟩⟩
  exact ⟨equivPointedTopCat.congrFullSubcategory (P := IsFiniteCW)
    (Q := PointedTopCat.IsFiniteCW)
    (funext fun X => propext (isFiniteCW_iff_toPointedTopCat X).symm), fun _ => rfl⟩

/-! ### Continuous triples -/

/-- The identity triple on based spaces. -/
def identityTriple : ContinuousTriple.{u} where
  toMonad := Monad.id _
  continuous_map _ _ := continuous_id
  map_const _ _ := rfl

/-- The multiplication of the identity triple along a pairing is the pairing. -/
theorem mulMap_identityTriple {K L M : PointedTop.{u}} (φ : Pairing K L M) (k : K) (l : L) :
    identityTriple.mulMap φ k l = φ.toFun k l := rfl

/-- The identity monad underlies a continuous triple. -/
theorem exists_continuousTriple_id :
    ∃ T : ContinuousTriple.{0}, T.toMonad = Monad.id PointedTop.{0} :=
  ⟨identityTriple, rfl⟩

/-- The set `X × X` with the indiscrete topology, based at the pair of base points. -/
def indiscreteSquare (X : PointedTop.{u}) : PointedTop.{u} :=
  @PointedTop.mk (X × X) ⊤ (X.base, X.base)

/-- The square `X ↦ X × X` with the indiscrete topology: the diagonal is the unit and
`((a, b), (c, d)) ↦ (a, d)` the multiplication. -/
def squareMonad : Monad PointedTop.{u} where
  obj := indiscreteSquare
  map {_ _} f := ⟨⟨Prod.map f.1 f.1, continuous_top⟩, Prod.ext f.2 f.2⟩
  η := { app X := ⟨⟨fun x => (x, x), continuous_top⟩, rfl⟩ }
  μ := { app X := ⟨⟨fun p => (p.1.1, p.2.2), continuous_top⟩, rfl⟩ }

/-- The square is a continuous triple on all based spaces. -/
def squareTriple : ContinuousTriple.{u} where
  toMonad := squareMonad
  continuous_map K L := by
    refine continuous_induced_rng.2 (ContinuousMap.continuous_compactOpen.2 fun C _ U hU => ?_)
    rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
    · rcases C.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
      · simp
      · convert isOpen_empty
        exact Set.eq_empty_iff_forall_notMem.2 fun f hf => hf hc
    · simp
  map_const _ _ := rfl

/-- The multiplication of the square along a pairing pairs the first coordinates and the second
coordinates. -/
theorem mulMap_squareTriple {K L M : PointedTop.{u}} (φ : Pairing K L M) (a b : K) (c d : L) :
    squareTriple.mulMap φ (a, b) (c, d) = (φ.toFun a c, φ.toFun b d) := rfl

/-- `X` with one more point, based at the base point of `X`: the unit is the inclusion and the
multiplication identifies the two new points. -/
def addPointMonad : Monad PointedTop.{u} where
  obj X := ⟨X ⊕ PUnit.{u + 1}, Sum.inl X.base⟩
  map {_ _} f := ⟨⟨Sum.map f.1 id, f.1.continuous.sumMap continuous_id⟩, congrArg Sum.inl f.2⟩
  η := { app X := ⟨⟨Sum.inl, continuous_inl⟩, rfl⟩ }
  μ := { app X := ⟨⟨Sum.elim id Sum.inr, continuous_id.sumElim continuous_inr⟩, rfl⟩
         naturality _ _ _ := Subtype.ext (ContinuousMap.ext fun x => by
           rcases x with (x | x) | x <;> rfl) }
  map_id _ := Subtype.ext (ContinuousMap.ext fun x => by rcases x with x | x <;> rfl)
  map_comp _ _ := Subtype.ext (ContinuousMap.ext fun x => by rcases x with x | x <;> rfl)
  assoc _ := Subtype.ext (ContinuousMap.ext fun x => by
    rcases x with ((x | x) | x) | x <;> rfl)
  left_unit _ := Subtype.ext (ContinuousMap.ext fun x => by rcases x with x | x <;> rfl)
  right_unit _ := Subtype.ext (ContinuousMap.ext fun x => by rcases x with x | x <;> rfl)

/-- Adding a point is no continuous triple: it does not carry a constant map to a constant
map, so it is not pointed. -/
theorem not_exists_continuousTriple_addPoint :
    ¬ ∃ T : ContinuousTriple.{0}, T.toMonad = addPointMonad.{0} := by
  rintro ⟨⟨m, hc, hp⟩, rfl⟩
  have h := congrArg (fun f => f.1 (Sum.inr PUnit.unit)) (hp point point)
  exact Sum.inr_ne_inl h

/-- The Stone–Čech compactification of a based space, based at the image of the base point. -/
def stoneCech (X : PointedTop.{u}) : PointedTop.{u} := ⟨StoneCech X, stoneCechUnit X.base⟩

instance (X : PointedTop.{u}) : T2Space (stoneCech X) := inferInstanceAs (T2Space (StoneCech X))

instance (X : PointedTop.{u}) : CompactSpace (stoneCech X) :=
  inferInstanceAs (CompactSpace (StoneCech X))

/-- The extension of a continuous map `X → Y` to the Stone–Čech compactifications. -/
def stoneCechFun {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(StoneCech X, StoneCech Y) :=
  ⟨stoneCechExtend (continuous_stoneCechUnit.comp f.continuous), continuous_stoneCechExtend _⟩

/-- The extension agrees with the map on the image of the unit. -/
theorem stoneCechFun_unit {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x : X) : stoneCechFun f (stoneCechUnit x) = stoneCechUnit (f x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp f.continuous) x

/-- The map induced by a based map on the Stone–Čech compactifications. -/
def stoneCechMap {X Y : PointedTop.{u}} (f : X ⟶ Y) : stoneCech X ⟶ stoneCech Y :=
  ⟨stoneCechFun f.1, (stoneCechFun_unit f.1 X.base).trans (congrArg stoneCechUnit f.2)⟩

/-- The induced map on the image of the unit. -/
theorem stoneCechMap_unit {X Y : PointedTop.{u}} (f : X ⟶ Y) (x : X) :
    (stoneCechMap f).1 (stoneCechUnit x) = stoneCechUnit (f.1 x) :=
  stoneCechFun_unit f.1 x

/-- The map `ββX → βX` which is the identity on `βX`. -/
def stoneCechMul (X : PointedTop.{u}) : stoneCech (stoneCech X) ⟶ stoneCech X :=
  ⟨⟨stoneCechExtend (β := stoneCech X) (g := id) continuous_id, continuous_stoneCechExtend _⟩,
    stoneCechExtend_stoneCechUnit (β := stoneCech X) (g := id) continuous_id _⟩

/-- The multiplication undoes the unit. -/
theorem stoneCechMul_unit {X : PointedTop.{u}} (x : stoneCech X) :
    (stoneCechMul X).1 (stoneCechUnit x) = x :=
  stoneCechExtend_stoneCechUnit (β := stoneCech X) (g := id) continuous_id x

/-- Maps out of the Stone–Čech compactification into a Hausdorff space agree once they agree on
the image of the unit. -/
theorem stoneCechHom_ext {X : PointedTop.{u}} {Y : PointedTop.{u}} [T2Space Y]
    {f g : stoneCech X ⟶ Y} (h : ∀ x : X, f.1 (stoneCechUnit x) = g.1 (stoneCechUnit x)) :
    f = g :=
  Subtype.ext (ContinuousMap.ext (congrFun
    (stoneCech_hom_ext f.1.continuous g.1.continuous (funext h))))

/-- The Stone–Čech compactification as a monad on based spaces. -/
def stoneCechMonad : Monad PointedTop.{u} where
  obj := stoneCech
  map := stoneCechMap
  map_id X := stoneCechHom_ext fun x => stoneCechMap_unit (𝟙 X) x
  map_comp f g := stoneCechHom_ext fun x => by
    change (stoneCechMap (f ≫ g)).1 _ = (stoneCechMap g).1 ((stoneCechMap f).1 _)
    rw [stoneCechMap_unit, stoneCechMap_unit, stoneCechMap_unit]
    rfl
  η := { app X := ⟨⟨stoneCechUnit, continuous_stoneCechUnit⟩, rfl⟩
         naturality X Y f := Subtype.ext (ContinuousMap.ext fun x =>
           (stoneCechMap_unit f x).symm) }
  μ := { app := stoneCechMul
         naturality X Y f := stoneCechHom_ext fun x => by
           change (stoneCechMul Y).1 ((stoneCechMap (stoneCechMap f)).1 _) =
             (stoneCechMap f).1 ((stoneCechMul X).1 _)
           rw [stoneCechMap_unit, stoneCechMul_unit, stoneCechMul_unit] }
  assoc X := stoneCechHom_ext fun x => by
    change (stoneCechMul X).1 ((stoneCechMap (stoneCechMul X)).1 _) =
      (stoneCechMul X).1 ((stoneCechMul _).1 _)
    rw [stoneCechMap_unit, stoneCechMul_unit, stoneCechMul_unit]
  left_unit X := Subtype.ext (ContinuousMap.ext fun x => stoneCechMul_unit x)
  right_unit X := stoneCechHom_ext fun x => by
    change (stoneCechMul X).1 ((stoneCechMap _).1 _) = stoneCechUnit x
    rw [stoneCechMap_unit, stoneCechMul_unit]
    rfl

/-- The Stone–Čech compactification is no continuous triple, although it is pointed: the maps
`ℕ → ℝ` with value `1` at `n + 1` and `0` elsewhere tend to the constant map for the compact-open
topology, and their extensions all take the value of `1`. -/
theorem not_exists_continuousTriple_stoneCech :
    ¬ ∃ T : ContinuousTriple.{0}, T.toMonad = stoneCechMonad.{0} := by
  rintro ⟨⟨m, hc, hp⟩, rfl⟩
  let N : PointedTop.{0} := ⟨ℕ, 0⟩
  let g : OnePoint ℕ → ℕ → ℝ := fun y k =>
    y.elim (0 : ℝ) fun n : ℕ => if k = n + 1 then (1 : ℝ) else 0
  have hg : Continuous fun p : OnePoint ℕ × ℕ => g p.1 p.2 := by
    refine continuous_prod_of_discrete_right.2 fun k => (OnePoint.continuous_iff_from_discrete _).2 ?_
    refine tendsto_const_nhds.congr' ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_Iic k).subset fun n hn => ?_
    by_contra h
    exact hn (by simp only [Set.mem_Iic, not_le] at h; simp [g, show k ≠ n + 1 by omega])
  let F : C(OnePoint ℕ, N ⟶ line 0) := ofFamily (K := N) (L := line 0) g hg fun y => by
    induction y using OnePoint.rec <;> simp [g, N, line]
  let e : stoneCech (line 0) → Set.Icc (0 : ℝ) 1 :=
    stoneCechExtend (g := Set.projIcc (0 : ℝ) 1 zero_le_one) continuous_projIcc
  have hU : IsOpen (e ⁻¹' {t | (t : ℝ) < 1 / 2}) :=
    (isOpen_lt continuous_subtype_val continuous_const).preimage (continuous_stoneCechExtend _)
  have hV : IsOpen {y : OnePoint ℕ |
      Set.MapsTo (fun x : stoneCech N => e ((stoneCechMonad.map (F y)).1 x)) Set.univ
        {t | (t : ℝ) < 1 / 2}} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_univ (X := stoneCech N)) hU).preimage
      (continuous_subtype_val.comp ((hc N (line 0)).comp F.continuous))
  have hinf : OnePoint.infty ∈ {y : OnePoint ℕ |
      Set.MapsTo (fun x : stoneCech N => e ((stoneCechMonad.map (F y)).1 x)) Set.univ
        {t | (t : ℝ) < 1 / 2}} := fun x _ => by
    show (e ((stoneCechMonad.map (F OnePoint.infty)).1 x) : ℝ) < 1 / 2
    rw [show F OnePoint.infty = const N (line 0) from Subtype.ext (ContinuousMap.ext fun _ => rfl),
      hp]
    have h0 : e (stoneCechUnit (0 : ℝ)) = Set.projIcc (0 : ℝ) 1 zero_le_one 0 :=
      stoneCechExtend_stoneCechUnit (g := Set.projIcc (0 : ℝ) 1 zero_le_one) continuous_projIcc _
    show (e (stoneCechUnit (0 : ℝ)) : ℝ) < 1 / 2
    rw [h0]
    simp [Set.projIcc]
  obtain ⟨n, hn⟩ := OnePoint.denseRange_coe.exists_mem_open hV ⟨_, hinf⟩
  have h : (e ((stoneCechMap (F n)).1 (stoneCechUnit ((n + 1 : ℕ) : N))) : ℝ) < 1 / 2 :=
    hn (Set.mem_univ _)
  rw [stoneCechMap_unit] at h
  have h' : e (stoneCechUnit ((F n).1 ((n + 1 : ℕ) : N))) =
      Set.projIcc (0 : ℝ) 1 zero_le_one (g n (n + 1)) :=
    stoneCechExtend_stoneCechUnit (g := Set.projIcc (0 : ℝ) 1 zero_le_one) continuous_projIcc _
  rw [h'] at h
  simp [g, Set.projIcc] at h
  norm_num at h

end PointedTop.Sanity

/-! ### Continuous functors -/

namespace ComplementaryLemmas.ContinuousFunctor

universe w v u

open CategoryTheory PointedTop PointedTop.Sanity MatrixGroupSpectrum Topology unitInterval

variable {P : ObjectProperty PointedTop.{u}}

/-- A continuous functor sends a one-point space to a one-point space. -/
theorem subsingleton_obj (F : ContinuousFunctorOn.{u, v} P) (K : P.FullSubcategory)
    [Subsingleton K.obj] : Subsingleton (F.obj K) := by
  have h : (𝟙 K : K ⟶ K) = ObjectProperty.homMk (const K.obj K.obj) :=
    ObjectProperty.hom_ext _ (hom_ext fun _ => Subsingleton.elim _ _)
  have h' : 𝟙 (F.obj K) = const (F.obj K) (F.obj K) := by
    rw [← F.map_id, h, F.map_const]
  have key (x : F.obj K) : x = (F.obj K).base := congrArg (fun f : F.obj K ⟶ F.obj K => f.1 x) h'
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- A continuous functor carries homotopies through based maps to homotopies. -/
theorem homotopic_map (F : ContinuousFunctorOn.{u, v} P) (K L : P.FullSubcategory)
    (f : I → (K.obj ⟶ L.obj)) (hf : Continuous fun p : I × K.obj => (f p.1).1 p.2) :
    (F.map (ObjectProperty.homMk (f 0))).1.Homotopic (F.map (ObjectProperty.homMk (f 1))).1 :=
  ⟨{ toFun := fun p => (F.map (ObjectProperty.homMk (f p.1))).1 p.2
     continuous_toFun := continuous_map_family F K L f hf
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl }⟩

/-- **Agreement with the compact-open topologies.** A functor from the finite based CW-spaces to
compactly generated based spaces which carries constant maps to constant maps is a continuous
functor exactly when it is continuous on the spaces of based maps, with the compact-open topologies.
-/
theorem exists_continuousFunctorOn_iff (F : FiniteCW.{u} ⥤ PointedTop.{v})
    [∀ K, UCompactlyGeneratedSpace.{w} (F.obj K)]
    (h : ∀ K L : FiniteCW.{u}, F.map (ObjectProperty.homMk (const K.obj L.obj)) = const _ _) :
    (∃ G : ContinuousFunctorOn.{u, v} IsFiniteCW, G.toFunctor = F) ↔
      ∀ K L : FiniteCW.{u}, Continuous fun f : K.obj ⟶ L.obj => F.map (ObjectProperty.homMk f) := by
  constructor
  · rintro ⟨G, rfl⟩
    exact G.toCompactOpenFunctorOn.continuous_map
  · intro hc
    exact ⟨CompactOpenFunctorOn.toContinuousFunctorOn.{w} ⟨F, hc, h⟩, rfl⟩

/-- A functor from the finite based CW-spaces to compactly generated based spaces underlies a
`ContinuousFunctorOn` exactly when it underlies a `CompactOpenFunctorOn`. -/
theorem exists_continuousFunctorOn_iff_compactOpen (F : FiniteCW.{u} ⥤ PointedTop.{v})
    [∀ K, UCompactlyGeneratedSpace.{w} (F.obj K)] :
    (∃ G : ContinuousFunctorOn.{u, v} IsFiniteCW, G.toFunctor = F) ↔
      ∃ G : CompactOpenFunctorOn.{u, v} IsFiniteCW, G.toFunctor = F := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨G.toCompactOpenFunctorOn, rfl⟩
  · rintro ⟨G, rfl⟩
    exact ⟨CompactOpenFunctorOn.toContinuousFunctorOn.{w} G, rfl⟩

/-- The inclusion of a full subcategory of the based spaces is a continuous functor. -/
def inclusion (P : ObjectProperty PointedTop.{u}) : ContinuousFunctorOn.{u, u} P where
  toFunctor := P.ι
  continuous_map _ _ _ _ _ _ _ hf := hf
  map_const _ _ := rfl

/-- The wedge of copies of a constant map is a constant map. -/
theorem copiesMap_const (K L : PointedTop.{u}) : copiesMap (const K L) = const _ _ :=
  hom_ext fun x => Quot.inductionOn x fun p => inCopy_base p.2

/-- The functor which sends a based space to the wedge of countably many copies of it is a
continuous functor. -/
def wedgeOfCopies (P : ObjectProperty PointedTop.{u}) : ContinuousFunctorOn.{u, u} P where
  toFunctor := P.ι ⋙ copiesFunctor
  continuous_map _ _ _ _ _ _ _ hf := continuous_copiesMap_family hf
  map_const _ _ := copiesMap_const _ _

/-- The wedge of countably many copies is a continuous functor on the finite based CW-spaces. -/
theorem exists_continuousFunctorOn_copies :
    ∃ F : ContinuousFunctorOn.{0, 0} IsFiniteCW, F.toFunctor = IsFiniteCW.ι ⋙ copiesFunctor :=
  ⟨wedgeOfCopies IsFiniteCW, rfl⟩

/-- The value `F f x` of this functor is not continuous in `(f, x)` for the product topology,
already on the based self-maps of the circle. -/
theorem not_continuous_wedgeOfCopies :
    ¬ Continuous fun p : ((sphere ℝ).level 1 ⟶ (sphere ℝ).level 1) × copies ((sphere ℝ).level 1) =>
      ((wedgeOfCopies ⊤).map (ObjectProperty.homMk (X := ⟨_, trivial⟩) (Y := ⟨_, trivial⟩) p.1)).1
        p.2 :=
  not_continuous_copies_eval (Fin 1 → ℝ)

/-- The assembly map of this functor along a pairing `K ∧ L → M` pairs the points of each copy of
`K` with the points of `L`. -/
theorem assembly_wedgeOfCopies {K M : P.FullSubcategory} {L : PointedTop.{u}}
    [LocallyCompactSpace L] [T2Space L] (φ : Pairing K.obj L M.obj) (n : ℕ) (x : K.obj) (l : L) :
    ((wedgeOfCopies P).assembly φ).toFun (inCopy n x) l = inCopy n (φ.toFun x l) := rfl

/-- The based maps from `S⁰` to the circle which send the point `true` to `exp (π t)`, for `t` in
the unit interval. -/
def pathMap (t : I) : sphereZero ⟶ circle :=
  ⟨⟨fun b => if b then Circle.exp (Real.pi * t) else 1, continuous_of_discreteTopology⟩, rfl⟩

/-- These maps form a continuous family. -/
theorem continuous_pathMap : Continuous fun p : I × sphereZero => (pathMap p.1).1 p.2 :=
  continuous_prod_of_discrete_right.2 fun b => by
    cases b
    · exact continuous_const
    · exact Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

/-- The path `exp (π t)` is not continuous for the discrete topology on the circle. -/
theorem not_continuous_discretize_pathMap :
    ¬ Continuous fun t : I => (discretize.map (pathMap t)).1 true := fun h => by
  have : DiscreteTopology (discretize.obj circle) := ⟨rfl⟩
  have h1 : Circle.exp (Real.pi * (0 : I)) = Circle.exp (Real.pi * (1 : I)) :=
    PreconnectedSpace.constant inferInstance h
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp at h2
  norm_num at h2

/-- Giving the points of a space the discrete topology is no continuous functor on the finite based
CW-spaces: a path in the circle is a continuous family of based maps from `S⁰`. -/
theorem not_exists_continuousFunctorOn_discretize :
    ¬ ∃ F : ContinuousFunctorOn.{0, 0} IsFiniteCW, F.toFunctor = IsFiniteCW.ι ⋙ discretize := by
  rintro ⟨⟨F, hc, h0⟩, rfl⟩
  exact not_continuous_discretize_pathMap ((hc ⟨_, isFiniteCW_sphereZero⟩ ⟨_, isFiniteCW_circle⟩
    pathMap continuous_pathMap).comp (continuous_id.prodMk continuous_const))

/-- Adding a point to a based space is no continuous functor: it does not carry constant maps to
constant maps. -/
theorem not_exists_continuousFunctorOn_addPoint :
    ¬ ∃ F : ContinuousFunctorOn.{0, 0} IsFiniteCW,
      F.toFunctor = IsFiniteCW.ι ⋙ addPointMonad.toFunctor := by
  rintro ⟨⟨F, hc, h0⟩, rfl⟩
  exact Sum.inr_ne_inl (congrArg (fun f => f.1 (Sum.inr PUnit.unit))
    (h0 ⟨point, isFiniteCW_point⟩ ⟨point, isFiniteCW_point⟩))

/-! ### Functors of two variables -/

/-- The functor which sends based spaces `K` and `L` to the wedge of countably many copies of
`K ∧ L` is continuous in each variable. -/
def wedgeOfSmashes (P : ObjectProperty PointedTop.{u}) : BiContinuousFunctor.{u, u} P where
  toFunctor := P.ι.prod P.ι ⋙ smashFunctor ⋙ copiesFunctor
  continuous_left _ _ L _ _ _ _ f hf := continuous_copiesMap_family
    (f := fun t => smashMap (f t) (𝟙 L.obj)) (continuous_smashMap_left hf)
  continuous_right K _ _ _ _ _ _ f hf := continuous_copiesMap_family
    (f := fun t => smashMap (𝟙 K.obj) (f t)) (continuous_smashMap_right hf)
  map_const_left K K' L :=
    (congrArg copiesMap (hom_ext (f := smashMap (const K.obj K'.obj) (𝟙 L.obj)) (g := const _ _)
      fun x => Quot.inductionOn x fun _ => Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩)).trans
        (copiesMap_const _ _)
  map_const_right K L L' :=
    (congrArg copiesMap (hom_ext (f := smashMap (𝟙 K.obj) (const L.obj L'.obj)) (g := const _ _)
      fun x => Quot.inductionOn x fun _ => Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩)).trans
        (copiesMap_const _ _)

/-- The wedge of countably many copies of the smash product is continuous in each variable on the
finite based CW-spaces. -/
theorem exists_biContinuousFunctor_copies :
    ∃ F : BiContinuousFunctor.{0, 0} IsFiniteCW,
      F.toFunctor = IsFiniteCW.ι.prod IsFiniteCW.ι ⋙ smashFunctor ⋙ copiesFunctor :=
  ⟨wedgeOfSmashes IsFiniteCW, rfl⟩

/-- The diagonal `K ↦ G (K, K)` of a functor which is continuous in each variable is a continuous
functor. -/
def diagonal (G : BiContinuousFunctor.{u, v} P) : ContinuousFunctorOn.{u, v} P where
  toFunctor := Functor.diag _ ⋙ G.toFunctor
  continuous_map K L T _ _ _ f hf := by
    refine ((G.continuous_right L K L f hf).comp
      (continuous_fst.prodMk (G.continuous_left K L K f hf))).congr fun p => ?_
    exact congrArg (fun g : G.obj (K, K) ⟶ G.obj (L, L) => g.1 p.2) (G.map_comp _ _).symm
  map_const K L := by
    let c : K ⟶ L := ObjectProperty.homMk (const K.obj L.obj)
    have h : G.map (X := (K, K)) (Y := (L, L)) (c ≫ 𝟙 L, 𝟙 K ≫ c) = const _ _ := by
      refine (G.map_comp (X := (K, K)) (Y := (L, K)) (Z := (L, L)) (c, 𝟙 K) (𝟙 L, c)).trans ?_
      rw [G.map_const_left]
      exact const_comp _
    rwa [Category.comp_id, Category.id_comp] at h

/-- The diagonal of a functor which is continuous in each variable is diagonalizable, by this
functor. -/
def diagonalizationDiagonal (G : BiContinuousFunctor.{u, v} P) : Diagonalization (diagonal G) :=
  ⟨G, Iso.refl _⟩

/-- The diagonal of a functor which is continuous in each variable is diagonalizable. -/
theorem isDiagonalizable_diagonal (G : BiContinuousFunctor.{u, v} P) :
    IsDiagonalizable (diagonal G) :=
  ⟨diagonalizationDiagonal G⟩

/-- The inclusion of the finite based CW-spaces into the based spaces is not diagonalizable. For the
wedge `{0, 1, 2}` of two copies of `S⁰`, a functor of two variables with diagonal the inclusion
would give a point which each of the two retractions to `S⁰` sends to the base point, and which the
fold map does not. -/
theorem not_isDiagonalizable_inclusion : ¬ IsDiagonalizable (inclusion IsFiniteCW.{0}) := by
  rintro ⟨G, e⟩
  let S : FiniteCW.{0} := ⟨sphereZero, isFiniteCW_sphereZero⟩
  let X : FiniteCW.{0} := ⟨⟨Fin 3, 0⟩, isFiniteCW_of_finite_discrete _⟩
  let i (j : Fin 3) : S ⟶ X :=
    ObjectProperty.homMk ⟨⟨fun b : Bool => if b then j else 0, continuous_of_discreteTopology⟩, rfl⟩
  let a : Fin 3 := (e.inv.app X).1 ((G.map (X := (S, S)) (Y := (X, X)) (i 1, i 2)).1
    ((e.hom.app S).1 true))
  have key (q : X ⟶ S) : q.hom.1 a = (e.inv.app S).1
      ((G.map (X := (S, S)) (Y := (S, S)) (i 1 ≫ q, i 2 ≫ q)).1 ((e.hom.app S).1 true)) := by
    have h1 := congrArg (fun f : G.obj (X, X) ⟶ S.obj => f.1 ((G.map (X := (S, S)) (Y := (X, X))
      (i 1, i 2)).1 ((e.hom.app S).1 true))) (e.inv.naturality q)
    have h2 := congrArg (fun f : G.obj (S, S) ⟶ G.obj (S, S) => f.1 ((e.hom.app S).1 true))
      (G.map_comp (X := (S, S)) (Y := (X, X)) (Z := (S, S)) (i 1, i 2) (q, q))
    exact h1.symm.trans (congrArg (e.inv.app S).1 h2.symm)
  let q (s : Finset (Fin 3)) (hs : 0 ∉ s) : X ⟶ S :=
    ObjectProperty.homMk ⟨⟨fun j : Fin 3 => decide (j ∈ s), continuous_of_discreteTopology⟩,
      decide_eq_false hs⟩
  have hi (j : Fin 3) (s : Finset (Fin 3)) (hs : 0 ∉ s) :
      (j ∈ s → i j ≫ q s hs = 𝟙 S) ∧ (j ∉ s → i j ≫ q s hs = ObjectProperty.homMk (const _ _)) := by
    refine ⟨fun h => finiteCW_hom_ext fun b => ?_, fun h => finiteCW_hom_ext fun b => ?_⟩
    · cases b
      · exact decide_eq_false hs
      · exact decide_eq_true h
    · cases b
      · exact decide_eq_false hs
      · exact decide_eq_false h
  have n1 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have n2 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have n3 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
  have h1 : (q {1} n1).hom.1 a = false := by
    rw [key, (hi 1 _ n1).1 (by decide), (hi 2 _ n1).2 (by decide), G.map_const_right]
    exact (e.inv.app S).2
  have h2 : (q {2} n2).hom.1 a = false := by
    rw [key, (hi 1 _ n2).2 (by decide), (hi 2 _ n2).1 (by decide), G.map_const_left]
    exact (e.inv.app S).2
  have h3 : (q {1, 2} n3).hom.1 a = true := by
    rw [key, (hi 1 _ n3).1 (by decide), (hi 2 _ n3).1 (by decide)]
    refine (congrArg (fun f : G.obj (S, S) ⟶ G.obj (S, S) => (e.inv.app S).1
      (f.1 ((e.hom.app S).1 true))) (G.map_id (S, S))).trans ?_
    exact congrArg (fun f : S.obj ⟶ S.obj => f.1 true) (e.hom_inv_id_app S)
  have h : ∀ j : Fin 3, decide (j ∈ ({1} : Finset (Fin 3))) = false →
      decide (j ∈ ({2} : Finset (Fin 3))) = false →
        decide (j ∈ ({1, 2} : Finset (Fin 3))) ≠ true := by
    decide
  exact h a h1 h2 h3

/-- The smash product `Kᵟ ∧ L`, with the discrete topology on the points of `K`, is not continuous
in the first variable. -/
theorem not_exists_biContinuousFunctor_discretize_left :
    ¬ ∃ F : BiContinuousFunctor.{0, 0} IsFiniteCW,
      F.toFunctor = (IsFiniteCW.ι ⋙ discretize).prod IsFiniteCW.ι ⋙ smashFunctor := by
  rintro ⟨⟨F, hl, hr, h0, h1⟩, rfl⟩
  have h := (hl ⟨_, isFiniteCW_sphereZero⟩ ⟨_, isFiniteCW_circle⟩ ⟨_, isFiniteCW_sphereZero⟩
    pathMap continuous_pathMap).comp (continuous_id.prodMk
      (continuous_const (y := SmashProduct.mk (discretize.obj sphereZero).base false true true)))
  refine not_continuous_discretize_pathMap (((smashRetraction (discretize.obj circle)
    (L := sphereZero) (l := true) nofun).1.continuous.comp h).congr fun t => ?_)
  exact if_pos rfl

/-- The smash product `K ∧ Lᵟ`, with the discrete topology on the points of `L`, is not continuous
in the second variable. -/
theorem not_exists_biContinuousFunctor_discretize_right :
    ¬ ∃ F : BiContinuousFunctor.{0, 0} IsFiniteCW,
      F.toFunctor = IsFiniteCW.ι.prod (IsFiniteCW.ι ⋙ discretize) ⋙ smashFunctor := by
  rintro ⟨⟨F, hl, hr, h0, h1⟩, rfl⟩
  have h := (hr ⟨_, isFiniteCW_sphereZero⟩ ⟨_, isFiniteCW_sphereZero⟩ ⟨_, isFiniteCW_circle⟩
    pathMap continuous_pathMap).comp (continuous_id.prodMk
      (continuous_const (y := SmashProduct.mk false (discretize.obj sphereZero).base true true)))
  refine not_continuous_discretize_pathMap (((smashRetraction (discretize.obj circle)
    (L := sphereZero) (l := true) nofun).1.continuous.comp
      ((smashTwist sphereZero (discretize.obj circle)).1.continuous.comp h)).congr fun t => ?_)
  exact if_pos rfl

/-- The projection `(K, L) ↦ K` is not continuous in each variable: it does not carry constant maps
of the second variable to constant maps. -/
theorem not_exists_biContinuousFunctor_fst :
    ¬ ∃ F : BiContinuousFunctor.{0, 0} IsFiniteCW,
      F.toFunctor = CategoryTheory.Prod.fst _ _ ⋙ IsFiniteCW.ι := by
  rintro ⟨⟨F, hl, hr, h0, h1⟩, rfl⟩
  have h : (true : Bool) = false := DFunLike.congr_fun (congrArg Subtype.val
    (h1 ⟨sphereZero, isFiniteCW_sphereZero⟩ ⟨point, isFiniteCW_point⟩
      ⟨point, isFiniteCW_point⟩)) true
  exact Bool.noConfusion h

end ComplementaryLemmas.ContinuousFunctor

end
