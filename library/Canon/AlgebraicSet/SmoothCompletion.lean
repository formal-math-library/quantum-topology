/-
The smooth completion of a curve: the places of its field of rational functions with the
cofinite topology and the sheaf of regular functions, and the map from the curve to it.
-/
import Canon.AlgebraicSet.Curve
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.Geometry.RingedSpace.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The smooth completion of a curve

Let `K` be a field over a field `k`. The places of `K` over `k` (`AlgebraicSet.Place k K`) are the
discrete valuation rings of `K` that contain `k`.

* `AlgebraicSet.Place.space k K`: the places with the cofinite topology; `Place.toPoint` and
  `Place.ofPoint` pass between a place and its point.
* `AlgebraicSet.Place.regularFunctions k K U`: for a set `U` of points, the ring of the functions
  regular on `U`.
* `AlgebraicSet.Place.restrict k K h`: restriction of regular functions to a smaller set.
* `AlgebraicSet.Place.structurePresheaf k K`: the presheaf of regular functions on the space of
  places; it is a sheaf (`AlgebraicSet.Place.isSheaf_structurePresheaf`).
* `AlgebraicSet.smoothCompletion.ofField k K`: the ringed space of the places of `K` over `k`,
  the smooth completion of the field `K`.
* `AlgebraicSet.functionFieldAlgebra f`: the field of rational functions of an integral scheme
  over `k` as a field over `k`.
* `AlgebraicSet.Place.ofStalk f u`: the place that a point `u` of an integral scheme over `k` is,
  when its local ring is a discrete valuation ring.
* `AlgebraicSet.smoothCompletion f`: the smooth completion of an integral scheme `U` over `k`
  with structure morphism `f`, and the map to it from the points of `U` whose local ring is a
  discrete valuation ring.
-/

universe u v

open CategoryTheory TopologicalSpace Opposite Topology

namespace AlgebraicSet

section Field

variable (k : Type u) (K : Type v) [Field k] [Field K] [Algebra k K]

namespace Place

/-- The space of the places of `K` over `k`, in the topology whose closed sets are the whole
space and its finite subsets. -/
def space : TopCat.{v} :=
  TopCat.of (CofiniteTopology (Place k K))

variable {k K} in
/-- The point of the space of places that a place is. -/
def toPoint (P : Place k K) : space k K :=
  WithTopology.toTopology _ P

variable {k K} in
/-- The place that a point of the space of places is. -/
def ofPoint (x : space k K) : Place k K :=
  WithTopology.ofTopology x

/-- The ring of the functions regular on a set `U` of points of the space of places: the
locally constant functions `U → K` whose value at each place of `U` lies in the ring of that
place. When there are infinitely many places and `U` is open and nonempty, such a function is
constant, and this is a copy of the intersection in `K` of the rings of the places in `U`; for
`U` empty it is the zero ring. -/
def regularFunctions (U : Set (space k K)) : Subring (U → K) where
  carrier := {s | IsLocallyConstant s ∧ ∀ x : U, s x ∈ (ofPoint x.1).ring}
  mul_mem' ha hb := ⟨ha.1.mul hb.1, fun x => mul_mem (ha.2 x) (hb.2 x)⟩
  one_mem' := ⟨IsLocallyConstant.const 1, fun _ => one_mem _⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, fun x => add_mem (ha.2 x) (hb.2 x)⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ => zero_mem _⟩
  neg_mem' ha := ⟨ha.1.neg, fun x => neg_mem (ha.2 x)⟩

/-- A function regular on a set of places is regular on every subset: restriction of functions,
as a homomorphism of the rings of regular functions. -/
def restrict {U V : Set (space k K)} (h : V ⊆ U) :
    regularFunctions k K U →+* regularFunctions k K V :=
  (RingHom.pi fun x : V => Pi.evalRingHom (fun _ : U => K) (Set.inclusion h x)).restrict
    (regularFunctions k K U) (regularFunctions k K V) (fun _ hs =>
      ⟨hs.1.comp_continuous (continuous_inclusion h), fun x => hs.2 (Set.inclusion h x)⟩)

/-- The presheaf of rings on the space of places of `K` over `k` whose sections over an open set
are the functions regular on it and whose restriction maps restrict functions. -/
def structurePresheaf : TopCat.Presheaf CommRingCat.{v} (space k K) where
  obj U := CommRingCat.of (regularFunctions k K (U.unop : Set (space k K)))
  map i := CommRingCat.ofHom (restrict k K (SetLike.coe_subset_coe.2 (leOfHom i.unop)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The regular functions on the open sets of the space of places form a sheaf: functions
regular on the sets of an open cover that agree on the overlaps come from exactly one function
regular on the union. -/
theorem isSheaf_structurePresheaf : (structurePresheaf k K).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  -- the index of a set of the cover through a given point of the union
  have hex : ∀ y : (iSup U : Opens (space k K)), ∃ i, y.1 ∈ U i := fun y => Opens.mem_iSup.1 y.2
  choose idx hidx using hex
  -- the values of the sections at a point do not depend on the set of the cover
  have hval : ∀ (y : (iSup U : Opens (space k K))) (j : ι) (hj : y.1 ∈ U j),
      (sf (idx y)).1 ⟨y.1, hidx y⟩ = (sf j).1 ⟨y.1, hj⟩ := fun y j hj =>
    congrArg (fun r => r.1 (⟨y.1, hidx y, hj⟩ : (U (idx y) ⊓ U j : Opens _))) (hsf (idx y) j)
  have hloc : IsLocallyConstant fun y : (iSup U : Opens (space k K)) =>
      (sf (idx y)).1 ⟨y.1, hidx y⟩ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro y
    have hemb := Opens.isOpenEmbedding_of_le (le_iSup U (idx y))
    have hy : y = Set.inclusion (SetLike.coe_subset_coe.2 (le_iSup U (idx y))) ⟨y.1, hidx y⟩ := rfl
    rw [hy, ← hemb.map_nhds_eq, Filter.eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 (sf (idx y)).2.1 ⟨y.1, hidx y⟩]
      with z hz
    exact (hval _ (idx y) z.2).trans hz
  refine ⟨⟨_, hloc, fun y => (sf (idx y)).2.2 ⟨y.1, hidx y⟩⟩, fun j => ?_, fun t ht => ?_⟩
  · exact Subtype.ext (funext fun y => hval ⟨y.1, Opens.mem_iSup.2 ⟨j, y.2⟩⟩ j y.2)
  · exact Subtype.ext (funext fun y =>
      congrArg (fun r => r.1 (⟨y.1, hidx y⟩ : U (idx y))) (ht (idx y)))

end Place

/-- The smooth completion of a field `K` over `k`: the ringed space of the places of `K` over
`k`, that is the space of the places with the sheaf of the regular functions. -/
def smoothCompletion.ofField : AlgebraicGeometry.RingedSpace.{v} where
  carrier := Place.space k K
  presheaf := Place.structurePresheaf k K
  IsSheaf := Place.isSheaf_structurePresheaf k K

end Field

section Scheme

open AlgebraicGeometry

variable {k : Type u} [Field k] {U : Scheme.{u}} [IsIntegral U] (f : U ⟶ Spec (CommRingCat.of k))

/-- The field of rational functions of an integral scheme `U` over a field `k`, with structure
morphism `f`, as a field over `k`: a constant is sent to the germ at the generic point of the
constant function that it gives on `U`. -/
@[reducible]
noncomputable def functionFieldAlgebra : Algebra k U.functionField :=
  ((U.presheaf.germ ⊤ (genericPoint U) (Opens.mem_top _)).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom).toAlgebra

/-- The place of the field of rational functions of an integral scheme `U` over `k` that a point
`u` of `U` gives when its local ring is a discrete valuation ring: the image of the local ring
`𝒪_{U,u}` in the field of rational functions. -/
noncomputable def Place.ofStalk (u : U) [IsDiscreteValuationRing (U.presheaf.stalk u)] :
    @Place k U.functionField _ _ (functionFieldAlgebra f) :=
  letI := functionFieldAlgebra f
  { ring :=
      { (algebraMap (U.presheaf.stalk u) U.functionField).range with
        mem_or_inv_mem' := fun x => by
          rcases ValuationRing.isInteger_or_isInteger (U.presheaf.stalk u) x with ⟨a, ha⟩ | ⟨a, ha⟩
          · exact Or.inl ⟨a, ha⟩
          · exact Or.inr ⟨a, ha⟩ }
    algebraMap_mem := fun c =>
      ⟨U.presheaf.germ ⊤ u (Opens.mem_top u)
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom c), by
          change (U.presheaf.germ ⊤ u (Opens.mem_top u) ≫ U.presheaf.stalkSpecializes _).hom _ = _
          rw [U.presheaf.germ_stalkSpecializes]
          rfl⟩
    isDiscreteValuationRing :=
      IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
        (RingEquiv.ofBijective (algebraMap (U.presheaf.stalk u) U.functionField).rangeRestrict
          ⟨fun _ _ h => IsFractionRing.injective (U.presheaf.stalk u) U.functionField
              (congrArg Subtype.val h),
            RingHom.rangeRestrict_surjective _⟩) }

/-- The smooth completion of a curve `U` over a field `k`, for `U` an integral scheme with
structure morphism `f` to the spectrum of `k`: the ringed space `X` of the places of its field
of rational functions `K = k(U)` over `k` together with the map `j` to `X` from the points of
`U` whose local ring is a discrete valuation ring, which sends `u` to the place `𝒪_{U,u}`.
Here `X` is the set of the discrete valuation rings `R ⊆ K` that contain `k` and have field of
fractions `K`, in the topology whose closed sets are `X` and its finite subsets, with the sheaf
of regular functions: the sections over an open set `V` are the locally constant functions on
`V` with values in `K` whose value at each `R ∈ V` lies in `R`, and the restriction maps
restrict functions.

Convention: made for every integral scheme `U` over `k`. The source takes `U` a connected regular
curve, whose points with a discrete valuation ring as local ring are its closed points, all but
the generic point of the scheme; then `K` is a function field in one variable over `k` and has
infinitely many places. When there are infinitely many places, a section over a nonempty open
set `V` is constant, so the sections over `V` are a copy of `⋂_{R ∈ V} R`, and the restriction
maps between nonempty open sets are the inclusions of these intersections; the only section
over the empty set is zero.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.92.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 18, §18.3, Definition 18.9 and
footnote 2; Stacks Project, Tag 0BY2
Original citation: Milne (2013), Lectures on Étale Cohomology, p.91.
See more: Sutherland, 18.782 Introduction to Arithmetic Geometry, Lecture 18, §18.3, Definition 18.9 and
footnote 2; Stacks Project, Tag 0BY2 -/
noncomputable def smoothCompletion :
    Σ X : AlgebraicGeometry.RingedSpace.{u},
      ({u : U // IsDiscreteValuationRing (U.presheaf.stalk u)} → X) :=
  letI := functionFieldAlgebra f
  ⟨smoothCompletion.ofField k U.functionField, fun u =>
    haveI := u.2
    Place.toPoint (Place.ofStalk f u.1)⟩

end Scheme

end AlgebraicSet
