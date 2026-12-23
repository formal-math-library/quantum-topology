/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.TrivialisedTorsor
import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# The Beilinson–Drinfeld Grassmannian

Let `X` be a separated scheme over `k`, let `G` be a group scheme over `k` and let `I` be a finite
set.  A point of the Grassmannian `Gr_I` over a scheme `T` is a point `x` of `X^I` over `T` and an
isomorphism class of torsors on `X × T` trivialised away from the union of the graphs of the
coordinates of `x`.

## Main definitions

* `AlgebraicGeometry.BeilinsonDrinfeld.power`: the power `X^I`, with its diagonals `powerMap`.
* `AlgebraicGeometry.BeilinsonDrinfeld.offGraphs`: the complement of the union of the graphs.
* `AlgebraicGeometry.BeilinsonDrinfeld.grassmannian`: `Gr_I` as a functor on `k`-algebras, with
  its projection `proj` to `X^I`, its unit section `unit` and the diagonal maps `diagonal`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits

namespace AlgebraicGeometry

section Opens

variable {B : Scheme.{u}} {Y Y' Y'' : Over B}

/-- The inclusion of an open subscheme, as a map of schemes over `B`. -/
abbrev openInclusion (U : Y.left.Opens) : Over.mk (U.ι ≫ Y.hom) ⟶ Y :=
  Over.homMk U.ι

/-- The map of open subschemes induced by a map that sends the first open set into the second. -/
def openRestriction (f : Y' ⟶ Y) {U : Y.left.Opens} {U' : Y'.left.Opens}
    (h : U' ≤ f.left ⁻¹ᵁ U) : Over.mk (U'.ι ≫ Y'.hom) ⟶ Over.mk (U.ι ≫ Y.hom) :=
  Over.homMk (f.left.resLE U U' h) (by simp)

@[reassoc (attr := simp)]
theorem openRestriction_comp_inclusion (f : Y' ⟶ Y) {U : Y.left.Opens} {U' : Y'.left.Opens}
    (h : U' ≤ f.left ⁻¹ᵁ U) :
    openRestriction f h ≫ openInclusion U = openInclusion U' ≫ f :=
  Over.OverMorphism.ext (Scheme.Hom.resLE_comp_ι _ _)

theorem hom_ext_openInclusion {T : Over B} {U : Y.left.Opens}
    {a b : T ⟶ Over.mk (U.ι ≫ Y.hom)} (h : a ≫ openInclusion U = b ≫ openInclusion U) : a = b :=
  Over.OverMorphism.ext ((cancel_mono U.ι).1 (congrArg CommaMorphism.left h))

namespace TrivialisedTorsor.Class

variable {G : Over B} [GrpObj G] {U : Y.left.Opens} {U' : Y'.left.Opens} {U'' : Y''.left.Opens}

/-- The inverse image of a class of torsors trivialised on an open set, along a map that sends an
open set into it. -/
def pullbackOpen (c : Class G (openInclusion U)) (f : Y' ⟶ Y) (h : U' ≤ f.left ⁻¹ᵁ U) :
    Class G (openInclusion U') :=
  c.pullback f (openRestriction f h) (openRestriction_comp_inclusion f h)

theorem pullbackOpen_id (c : Class G (openInclusion U)) (h : U ≤ (𝟙 Y : Y ⟶ Y).left ⁻¹ᵁ U) :
    c.pullbackOpen (𝟙 Y) h = c := by
  rw [pullbackOpen, c.pullback_congr rfl (show openRestriction (𝟙 Y) h = 𝟙 _ from
    hom_ext_openInclusion (by simp))]
  exact c.pullback_id _

theorem pullbackOpen_pullbackOpen (c : Class G (openInclusion U)) (f : Y' ⟶ Y)
    (h : U' ≤ f.left ⁻¹ᵁ U) (f' : Y'' ⟶ Y') (h' : U'' ≤ f'.left ⁻¹ᵁ U') :
    (c.pullbackOpen f h).pullbackOpen f' h' =
      c.pullbackOpen (f' ≫ f) (h'.trans (f'.left.preimage_mono h)) := by
  rw [pullbackOpen, pullbackOpen, pullback_pullback, pullbackOpen]
  exact c.pullback_congr rfl (hom_ext_openInclusion (by simp)) _

theorem pullbackOpen_congr (c : Class G (openInclusion U)) {f f' : Y' ⟶ Y} (hf : f = f')
    (h : U' ≤ f.left ⁻¹ᵁ U) : c.pullbackOpen f h = c.pullbackOpen f' (hf ▸ h) := by
  subst hf
  rfl

theorem pullbackOpen_trivial [Flat G.hom] [LocallyOfFinitePresentation G.hom] (f : Y' ⟶ Y)
    (h : U' ≤ f.left ⁻¹ᵁ U) :
    (Class.unit G (openInclusion U)).pullbackOpen f h = Class.unit G (openInclusion U') :=
  pullback_trivial _ _ _

end TrivialisedTorsor.Class

end Opens

instance (k H : Type u) [CommRing k] [CommRing H] [Algebra k H] [Algebra.FinitePresentation k H] :
    LocallyOfFinitePresentation
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom := by
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap k H)))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.finitePresentation_algebraMap.2 inferInstance

namespace BeilinsonDrinfeld

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The power `X^I` of a scheme over `k` for a finite set `I`: the product over `k` of copies of
`X` indexed by `I`.

See more: standard textbooks -/
def power (I : Type u) [Finite I] : Over (Spec k) :=
  ∏ᶜ fun _ : I => X

variable {X}

/-- The coordinate `i` of a point of the power. -/
def coord {I : Type u} [Finite I] {T : Over (Spec k)} (x : T ⟶ power X I) (i : I) : T ⟶ X :=
  x ≫ Pi.π (fun _ : I => X) i

/-- The point of the power with given coordinates. -/
def tuple {I : Type u} [Finite I] {T : Over (Spec k)} (x : I → (T ⟶ X)) : T ⟶ power X I :=
  Pi.lift x

@[simp]
theorem coord_tuple {I : Type u} [Finite I] {T : Over (Spec k)} (x : I → (T ⟶ X)) (i : I) :
    coord (tuple x) i = x i :=
  Pi.lift_π _ _

@[simp]
theorem coord_comp {I : Type u} [Finite I] {T T' : Over (Spec k)} (f : T' ⟶ T)
    (x : T ⟶ power X I) (i : I) : coord (f ≫ x) i = f ≫ coord x i :=
  Category.assoc _ _ _

theorem power_hom_ext {I : Type u} [Finite I] {T : Over (Spec k)} {x y : T ⟶ power X I}
    (h : ∀ i, coord x i = coord y i) : x = y :=
  Pi.hom_ext x y h

variable (X) in
/-- The map `X^I ⟶ X^J` of powers along a map `φ : J → I`, sending `(x_i)` to `(x_{φ j})`; for
surjective `φ` it is the diagonal `Δ_φ`.

See more: zhu-intro-affine-grassmannians p.44 -/
def powerMap {I J : Type u} [Finite I] [Finite J] (φ : J → I) : power X I ⟶ power X J :=
  tuple fun j => coord (𝟙 _) (φ j)

@[simp]
theorem coord_comp_powerMap {I J : Type u} [Finite I] [Finite J] (φ : J → I) {T : Over (Spec k)}
    (x : T ⟶ power X I) (j : J) : coord (x ≫ powerMap X φ) j = coord x (φ j) := by
  rw [powerMap, coord_comp, coord_tuple, ← coord_comp, Category.comp_id]

@[simp]
theorem powerMap_comp {I J K : Type u} [Finite I] [Finite J] [Finite K] (φ : J → I) (ψ : K → J) :
    powerMap X φ ≫ powerMap X ψ = powerMap X (φ ∘ ψ) :=
  power_hom_ext fun l => by
    rw [coord_comp_powerMap]
    simp [powerMap]

section Graphs

variable {I : Type u} [Finite I] {T T' : Over (Spec k)}

/-- The graph of a point of `X`, as a section of `X × T ⟶ T`. -/
def graph (y : T ⟶ X) : T ⟶ X ⊗ T :=
  lift y (𝟙 T)

@[reassoc]
theorem graph_comp_whiskerLeft (f : T' ⟶ T) (y : T ⟶ X) :
    graph (f ≫ y) ≫ X ◁ f = f ≫ graph y := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [graph]

variable [IsSeparated X.hom]

/-- For a point `x` of `X^I` over `T`, the open complement in `X × T` of the union of the graphs
of the coordinates of `x`. -/
def offGraphs (x : T ⟶ power X I) : (X ⊗ T).left.Opens :=
  letI := Fintype.ofFinite I
  ClassicalLanglands.graphsComplementOpens (coord x)

theorem mem_offGraphs {x : T ⟶ power X I} {z : (X ⊗ T).left} :
    z ∈ offGraphs x ↔ ∀ i, z ∉ Set.range (graph (coord x i)).left :=
  letI := Fintype.ofFinite I
  ClassicalLanglands.mem_graphsComplementOpens (coord x) z

/-- Over a changed test scheme the complement of the graphs is sent into that complement. -/
theorem offGraphs_comp_le (f : T' ⟶ T) (x : T ⟶ power X I) :
    offGraphs (f ≫ x) ≤ (X ◁ f).left ⁻¹ᵁ offGraphs x := by
  let := Fintype.ofFinite I
  rw [offGraphs, offGraphs, ClassicalLanglands.preimage_graphsComplementOpens,
    funext (coord_comp f x)]

/-- Fewer points leave a larger complement. -/
theorem offGraphs_le_powerMap {J : Type u} [Finite J] (φ : J → I) (x : T ⟶ power X I) :
    offGraphs x ≤ offGraphs (x ≫ powerMap X φ) := fun z hz =>
  mem_offGraphs.2 fun j => by
    rw [coord_comp_powerMap]
    exact mem_offGraphs.1 hz (φ j)

/-- Repeating coordinates does not change the complement of the graphs. -/
theorem offGraphs_powerMap_le {J : Type u} [Finite J] {φ : J → I} (hφ : Function.Surjective φ)
    (x : T ⟶ power X I) : offGraphs (x ≫ powerMap X φ) ≤ offGraphs x := fun z hz =>
  mem_offGraphs.2 fun i => by
    obtain ⟨j, rfl⟩ := hφ i
    simpa only [coord_comp_powerMap] using mem_offGraphs.1 hz j

end Graphs

variable [IsSeparated X.hom] (G : Over (Spec k)) [GrpObj G]

variable (X) in
/-- A point of the Beilinson–Drinfeld Grassmannian `Gr_I` over a scheme `T`: a point `x` of `X^I`
over `T` and an isomorphism class of `G`-torsors on `X × T` with a trivialisation on the
complement of the union of the graphs of `x`.

See more: zhu-intro-affine-grassmannians p.38
Convention: `G` is a group over `k`, standing for the constant group scheme over `X`, whose torsors are those of `G`. -/
structure Point (I : Type u) [Finite I] (T : Over (Spec k)) where
  /-- The point of `X^I`. -/
  x : T ⟶ power X I
  /-- The class of the trivialised torsor. -/
  cls : TrivialisedTorsor.Class G (openInclusion (offGraphs x))

namespace Point

variable {G} {I J : Type u} [Finite I] [Finite J] {T T' T'' : Over (Spec k)}

omit [IsSeparated X.hom] in
theorem ext_of_pullbackOpen {a b : Point X G I T} (hx : a.x = b.x)
    (h : a.cls.pullbackOpen (𝟙 _) (hx ▸ le_rfl : offGraphs b.x ≤ offGraphs a.x) = b.cls) :
    a = b := by
  obtain ⟨x, c⟩ := a
  obtain ⟨y, d⟩ := b
  obtain rfl : x = y := hx
  exact congrArg (Point.mk x)
    ((TrivialisedTorsor.Class.pullbackOpen_id c le_rfl).symm.trans h)

/-- The inverse image of a point along a map of test schemes. -/
def map (f : T' ⟶ T) (a : Point X G I T) : Point X G I T' :=
  ⟨f ≫ a.x, a.cls.pullbackOpen (X ◁ f) (offGraphs_comp_le f a.x)⟩

theorem map_id (a : Point X G I T) : a.map (𝟙 T) = a := by
  refine ext_of_pullbackOpen (Category.id_comp a.x) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact (TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _).trans
    (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl)

theorem map_map (f : T' ⟶ T) (g : T'' ⟶ T') (a : Point X G I T) :
    (a.map f).map g = a.map (g ≫ f) := by
  refine ext_of_pullbackOpen (Category.assoc g f a.x).symm ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

/-- The point with repeated coordinates and the same trivialised torsor. -/
def repeatCoordinates {φ : J → I} (hφ : Function.Surjective φ) (a : Point X G I T) :
    Point X G J T :=
  ⟨a.x ≫ powerMap X φ, a.cls.pullbackOpen (𝟙 _) (offGraphs_powerMap_le hφ a.x)⟩

theorem map_repeatCoordinates {φ : J → I} (hφ : Function.Surjective φ) (f : T' ⟶ T)
    (a : Point X G I T) : (a.map f).repeatCoordinates hφ = (a.repeatCoordinates hφ).map f := by
  refine ext_of_pullbackOpen (Category.assoc f a.x _) ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).symm
  exact TrivialisedTorsor.Class.pullbackOpen_congr _ (by simp) _

end Point

variable (X) (I : Type u) [Finite I]

/-- The **Beilinson–Drinfeld Grassmannian** `Gr_I` of `G` over the separated scheme `X`, as a
functor on commutative `k`-algebras: `R` goes to the pairs of a point `x` of `X^I(R)` and an
isomorphism class of torsors on `X_R` trivialised away from the union of the graphs of `x`.

See more: zhu-intro-affine-grassmannians p.38
Convention: `G` is a group over `k`, standing for the constant group scheme over `X`, and the value at `R` is the set of isomorphism classes of triples. -/
def grassmannian : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj R := Point X G I ((algSpec k).rightOp.obj R).unop
  map f := ↾fun a => a.map ((algSpec k).rightOp.map f).unop
  map_id R := by
    ext a
    exact (congrArg (a.map ·) (congrArg Quiver.Hom.unop ((algSpec k).rightOp.map_id R))).trans
      a.map_id
  map_comp f g := by
    ext a
    exact (congrArg (a.map ·)
      (congrArg Quiver.Hom.unop ((algSpec k).rightOp.map_comp f g))).trans (a.map_map _ _).symm

/-- The projection of `Gr_I` to `X^I`.

See more: zhu-intro-affine-grassmannians p.38 -/
def proj : grassmannian X G I ⟶
    (Scheme.schemePoints k).obj (power X I) ⋙ uliftFunctor.{u + 1} where
  app _ := ↾fun a => ULift.up a.x
  naturality _ _ _ := rfl

/-- The unit section `e_I` of `Gr_I`: a point of `X^I` goes to the trivial torsor with its unit
section.

See more: zhu-intro-affine-grassmannians p.44 -/
def unit [Flat G.hom] [LocallyOfFinitePresentation G.hom] :
    (Scheme.schemePoints k).obj (power X I) ⋙ uliftFunctor.{u + 1} ⟶ grassmannian X G I where
  app _ := ↾fun x => ⟨x.down, TrivialisedTorsor.Class.unit G (openInclusion (offGraphs _))⟩
  naturality R S f := by
    ext x
    exact (congrArg (Point.mk _) (TrivialisedTorsor.Class.pullbackOpen_trivial _ _)).symm

/-- The map `Δ_φ : Gr_I ⟶ Gr_J` of a surjection `φ : J → I`: it repeats the coordinates along
`φ` and leaves the torsor and its trivialisation unchanged, the union of the graphs being the
same.

See more: zhu-intro-affine-grassmannians p.44 -/
def diagonal {J : Type u} [Finite J] {φ : J → I} (hφ : Function.Surjective φ) :
    grassmannian X G I ⟶ grassmannian X G J where
  app R := ↾fun a => Point.repeatCoordinates hφ a
  naturality R S f := by
    ext a
    exact a.map_repeatCoordinates hφ _

end BeilinsonDrinfeld

end AlgebraicGeometry
