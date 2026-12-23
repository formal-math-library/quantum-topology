import Canon.CategoryTheory.FiberedCategory.Stack
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.Sites.Canonical
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Manifolds and structured manifolds as small sites

To have a small category of manifolds we follow Grady and Pavlov and only admit manifolds whose
points are real numbers; neither the topology nor the atlas has anything to do with the usual ones
on `ℝ`. Two more sites are built on this one. The first consists of the cartesian spaces, covered
by good open covers. The second is an abstract site of structured manifolds, which is compared with
the manifolds by means of a reduction functor and an embedding functor. From a site of the second
kind we finally build the category whose objects are families of `d`-manifolds over cartesian
objects and whose arrows are fibrewise open embeddings.

## Main definitions

* `SmallSmoothManifoldCat` and `CartesianSpace`: the manifolds and the cartesian spaces.
* `StructuredManifoldSite`: sites of structured manifolds, of which the manifolds themselves are
  the example `StructuredManifoldSite.ofMan`.
* `StructuredManifoldSite.IsOpenEmbedding` and `StructuredManifoldSite.IsSubmersion`: the open
  embeddings and the submersions of such a site.
* `StructuredManifoldSite.FEmb`: the category of families of `d`-manifolds, with fibrewise open
  embeddings.

For the example we need products and open submanifolds inside the small category. Both come from
one construction, which moves a manifold along an injection into `ℝ` onto the image. They are then
used to prove that representable presheaves are sheaves.
-/

open CategoryTheory Topology Limits
open scoped Manifold ContDiff

noncomputable section

/-- The type of points of a manifold with underlying set `points`. It is a synonym for `points` as
a subtype of `ℝ`, introduced so that the subspace topology is not found by instance search.

See more: grady-pavlov-extended-field-theories-local p.21 -/
def SmallSmoothManifoldCat.Pts (points : Set ℝ) :
    Type := points

open SmallSmoothManifoldCat (Pts) in
/-- A smooth manifold whose points are real numbers. The topology is an arbitrary Hausdorff and
second countable one, and the atlas an arbitrary smooth one with model `ℝ^dim`.

See more: grady-pavlov-extended-field-theories-local p.21 -/
structure SmallSmoothManifoldCat : Type where
  /-- The real numbers that serve as points. -/
  set : Set ℝ
  /-- The dimension of the model space. -/
  dim : ℕ
  /-- A topology on the points. -/
  [topologicalSpace : TopologicalSpace (Pts set)]
  /-- Charts with values in Euclidean space. -/
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) (Pts set)]
  /-- The charts are smoothly compatible. -/
  [isManifold : IsManifold (𝓡 dim) ∞ (Pts set)]
  /-- Distinct points have disjoint neighbourhoods. -/
  [t2Space : T2Space (Pts set)]
  /-- The topology has a countable basis. -/
  [secondCountableTopology : SecondCountableTopology (Pts set)]

namespace SmallSmoothManifoldCat

attribute [instance] topologicalSpace chartedSpace isManifold
attribute [instance] t2Space secondCountableTopology

instance : CoeSort SmallSmoothManifoldCat Type where
  coe A := Pts A.set

/-- The arrows between manifolds are the smooth maps. -/
instance :
    SmallCategory SmallSmoothManifoldCat where
  Hom A B := C^∞⟮𝓡 A.dim, A; 𝓡 B.dim, B⟯
  id _ := ContMDiffMap.id
  comp u v := v.comp u

instance {A B : SmallSmoothManifoldCat} :
    FunLike (A ⟶ B) A B := ContMDiffMap.instFunLike

end SmallSmoothManifoldCat

/-- Open embeddings of manifolds: the smooth maps that are local diffeomorphisms and, on the
underlying spaces, open embeddings. -/
def Manifold.IsSmoothOpenEmbedding {A B : SmallSmoothManifoldCat}
    (u : A ⟶ B) : Prop :=
  Topology.IsOpenEmbedding u ∧
    IsLocalDiffeomorph (𝓡 A.dim) (𝓡 B.dim) ∞ u

namespace SmallSmoothManifoldCat

/-- Let `ℜ` be a reduction functor from a category to the manifolds. An arrow upstairs is an open
embedding if `ℜ` sends it to an open embedding of manifolds and it is a cartesian lift of that
image.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: stated for every functor `ℜ` to the manifolds, the topology and the embedding of a site of structured manifolds playing no role; cartesian means strongly cartesian, as in Mathlib. For the identity functor these are the open embeddings of manifolds. -/
def IsOpenEmbedding {D : Type*} [Category D]
    (ℜ : D ⥤ SmallSmoothManifoldCat) {A B : D} (u : A ⟶ B) : Prop :=
  ℜ.IsStronglyCartesian (ℜ.map u) u ∧
    Manifold.IsSmoothOpenEmbedding (ℜ.map u)

/-- The precoverage by open covers: a covering family of a manifold consists of open embeddings
whose images exhaust it. -/
def openCoverPrecoverage :
    Precoverage SmallSmoothManifoldCat where
  coverings A := {R | (∀ ⦃V⦄ (u : V ⟶ A), R u → Manifold.IsSmoothOpenEmbedding u) ∧
    ∀ p : A, ∃ (V : SmallSmoothManifoldCat) (u : V ⟶ A), R u ∧ p ∈ Set.range u}

/-- The Grothendieck topology of open covers on the category of manifolds.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def grothendieckTopology :
    GrothendieckTopology SmallSmoothManifoldCat :=
  Precoverage.toGrothendieck openCoverPrecoverage

/-- There is a diffeomorphism from the manifold `A` to `ℝ^m`.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def IsDiffeomorphicEuclidean (A : SmallSmoothManifoldCat) (m : ℕ) : Prop :=
  Nonempty <| Diffeomorph (𝓡 A.dim) (𝓡 m) A (EuclideanSpace ℝ (Fin m)) ∞

/-- Structured cartesian spaces: given a reduction functor `ℜ` to the manifolds, the objects whose
reduction is a Euclidean space up to diffeomorphism. Such objects are called cartesian.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: stated for every functor `ℜ` to the manifolds; being isomorphic to an object of `Cart` is read as being diffeomorphic to some `ℝ^n`, an equivalent condition. -/
def IsCartesian {D : Type*} [Category D]
    (ℜ : D ⥤ SmallSmoothManifoldCat) (A : D) : Prop :=
  ∃ n, IsDiffeomorphicEuclidean (ℜ.obj A) n

end SmallSmoothManifoldCat

/-- The plane injects into the line, as both have the same cardinality. -/
theorem nonempty_prod_embedding :
    Nonempty (ℝ × ℝ ↪ ℝ) :=
  have card_eq : Cardinal.mk (ℝ × ℝ) = Cardinal.mk ℝ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℝ)]
  (Cardinal.eq.1 card_eq).map fun e => e.toEmbedding

/-- A linear isomorphism `ℝ^a × ℝ^b ≃ ℝ^(a + b)`, chosen by comparing dimensions. -/
def prodModelEquiv (a b : ℕ) :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (a + b)) :=
  ContinuousLinearEquiv.ofFinrankEq
    (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin])

/-! ### Finite products of manifolds, and representable presheaves as sheaves -/

namespace SmallSmoothManifoldCat
namespace Sanity

instance : Unique (Pts {0}) :=
  Set.uniqueSingleton (0 : ℝ)

/-- The zero-dimensional manifold with `0` as its only point. -/
def point :
    SmallSmoothManifoldCat :=
  letI top : TopologicalSpace (Pts {0}) := ⊥
  haveI disc : DiscreteTopology (Pts {0}) := ⟨rfl⟩
  let h : Pts {0} ≃ₜ EuclideanSpace ℝ (Fin 0) := Homeomorph.homeomorphOfUnique _ _
  letI := h.isOpenEmbedding.singletonChartedSpace
  haveI : IsManifold (𝓡 0) ∞ (Pts {0}) := h.isOpenEmbedding.isManifold_singleton
  { set := {0}, dim := 0 }

instance : Unique point :=
  Set.uniqueSingleton (0 : ℝ)

/-- The arrow from the one-point manifold whose only value is `x`. -/
def pt {M : SmallSmoothManifoldCat} (x : M) :
    point ⟶ M :=
  ContMDiffMap.const x

/-- Composing the arrow of `p` with `u` gives the arrow of `u p`. -/
theorem pt_comp {A B : SmallSmoothManifoldCat} (p : A) (u : A ⟶ B) :
    pt p ≫ u = pt (u p) := by
  refine ContMDiffMap.ext fun _ => ?_
  exact rfl

section Transport

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type} [TopologicalSpace W] (J : ModelWithCorners ℝ V W) [J.Boundaryless]
variable {S : Type} [TopologicalSpace S] [ChartedSpace W S] [IsManifold J ∞ S]
variable [T2Space S] [SecondCountableTopology S]
variable (d : ℕ) (lin : V ≃L[ℝ] EuclideanSpace ℝ (Fin d))
variable (code : S → ℝ) (inj : Function.Injective code)

/-- Decoding: each real number in the range of `code` comes from exactly one point of `S`. -/
def ptsEquiv : Pts (Set.range code) ≃ S :=
  (Equiv.ofInjective code inj).symm

/-- The topology on the codes for which a set is open when it decodes to an open set of `S`. -/
@[reducible] def ptsTop :
    TopologicalSpace (Pts (Set.range code)) :=
  TopologicalSpace.induced (ptsEquiv code inj) inferInstance

/-- Decoding as a homeomorphism, for the topology `ptsTop` on the codes. -/
def ptsHomeo :
    letI := ptsTop code inj
    Pts (Set.range code) ≃ₜ S :=
  letI := ptsTop code inj
  (ptsEquiv code inj).toHomeomorphOfIsInducing
    (IsInducing.mk rfl)

/-- Without boundary, the model space `W` is all of `V`, and `lin` identifies it with `ℝ^d`. -/
def modelHomeo : W ≃ₜ EuclideanSpace ℝ (Fin d) :=
  J.toHomeomorph.trans lin.toHomeomorph

/-- The atlas on the codes: decode, apply a chart of `S`, then pass from `W` to `ℝ^d`. -/
@[reducible] def ptsCharted :
    @ChartedSpace (EuclideanSpace ℝ (Fin d)) _
      (Pts (Set.range code)) (ptsTop code inj) :=
  letI := ptsTop code inj
  let carry : OpenPartialHomeomorph S W →
      OpenPartialHomeomorph (Pts (Set.range code)) (EuclideanSpace ℝ (Fin d)) := fun c =>
    (ptsHomeo code inj).toOpenPartialHomeomorph ≫ₕ c ≫ₕ
      (modelHomeo J d lin).toOpenPartialHomeomorph
  { atlas := carry '' atlas W S
    chartAt p := carry (chartAt W (ptsHomeo code inj p))
    mem_chart_source p := by simp [carry]
    chart_mem_atlas p := Set.mem_image_of_mem carry (chart_mem_atlas W _) }

omit [T2Space S] [SecondCountableTopology S] in
/-- The atlas on the codes is smooth, because its transition maps are those of `S` conjugated by
the linear isomorphism `lin`. -/
theorem ptsIsManifold :
    letI := ptsTop code inj
    letI := ptsCharted J d lin code inj
    IsManifold (𝓡 d) ∞ (Pts (Set.range code)) := by
  let _ := ptsTop code inj
  let _ := ptsCharted J d lin code inj
  refine isManifold_of_contDiffOn _ _ _ fun p q hp hq => ?_
  obtain ⟨a, ha, rfl⟩ := hp
  obtain ⟨b, hb, rfl⟩ := hq
  -- the transition map of `S`, read in the vector space `V`
  have base : ContDiffOn ℝ ∞ (J ∘ (a.symm ≫ₕ b) ∘ J.symm)
      (J.symm ⁻¹' (a.symm ≫ₕ b).source) := by
    have compat := (HasGroupoid.compatible (G := contDiffGroupoid ∞ J) ha hb).1
    simpa [contDiffPregroupoid, J.range_eq_univ] using compat
  -- its conjugate by `lin`
  have inner := base.comp lin.symm.contDiff.contDiffOn (fun _ hz => hz)
  have conj := lin.contDiff.comp_contDiffOn inner
  refine (conj.mono fun z hz => ?_).congr fun z hz => ?_
  · simp [modelHomeo] at hz
    exact hz
  · simp [modelHomeo]

/-- The copy of `S` in the small category of manifolds, with the values of `code` as points. -/
def ofEmbedding :
    SmallSmoothManifoldCat :=
  letI := ptsTop code inj
  letI := ptsCharted J d lin code inj
  haveI : IsManifold (𝓡 d) ∞ (Pts (Set.range code)) :=
    ptsIsManifold J d lin code inj
  haveI := (ptsHomeo code inj).isInducing.secondCountableTopology
  haveI := (ptsHomeo code inj).isEmbedding.t2Space
  { set := Set.range code, dim := d }

/-- The copy of `S` modelled on `ℝ^d` has dimension `d`. -/
theorem ofEmbedding_dim :
    (ofEmbedding J d lin code inj).dim = d := rfl

instance ofEmbedding.instChartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin d))
    (ofEmbedding J d lin code inj) :=
  (ofEmbedding J d lin code inj).chartedSpace

instance ofEmbedding.instIsManifold :
    IsManifold (𝓡 d) ∞ (ofEmbedding J d lin code inj) :=
  (ofEmbedding J d lin code inj).isManifold

/-- The homeomorphism from the copy of `S` back to `S`. -/
def ofEmbedding.homeo :
    ofEmbedding J d lin code inj ≃ₜ S :=
  ptsHomeo code inj

/-- The preferred chart at a point of the copy, in terms of the preferred chart of `S`. -/
theorem ofEmbedding.chartAt_eq (p : ofEmbedding J d lin code inj) :
    chartAt (EuclideanSpace ℝ (Fin d)) p =
      (ofEmbedding.homeo J d lin code inj).toOpenPartialHomeomorph ≫ₕ
        chartAt W (ofEmbedding.homeo J d lin code inj p) ≫ₕ
          (modelHomeo J d lin).toOpenPartialHomeomorph :=
  rfl

/-- The copy of `S` is diffeomorphic to `S`: read in matching charts, decoding is `lin.symm` and
coding is `lin`. -/
def ofEmbedding.diffeo :
    Diffeomorph (𝓡 d) J (ofEmbedding J d lin code inj) S ∞ where
  toEquiv := (ofEmbedding.homeo J d lin code inj).toEquiv
  contMDiff_toFun p := by
    refine contMDiffAt_iff.2 ⟨?_, ?_⟩
    · exact (ofEmbedding.homeo J d lin code inj).continuous.continuousAt
    · refine lin.symm.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
        (by simp)
      filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
      simp [ofEmbedding.chartAt_eq, modelHomeo] at hz ⊢
      have back := (chartAt W (ofEmbedding.homeo J d lin code inj p)).right_inv hz
      simp [back, J.right_inv, J.range_eq_univ]
  contMDiff_invFun p := by
    refine contMDiffAt_iff.2 ⟨?_, ?_⟩
    · exact (ofEmbedding.homeo J d lin code inj).symm.continuous.continuousAt
    · refine lin.contDiff.contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
        (by simp [J.range_eq_univ])
      filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
      simp [ofEmbedding.chartAt_eq, modelHomeo] at hz ⊢
      have back := (chartAt W p).right_inv hz.2
      rw [back]
      refine J.right_inv ?_
      simp [J.range_eq_univ]

end Transport

section Products

/-- Every manifold has exactly one smooth map to the one-point manifold. -/
def isTerminalPoint :
    IsTerminal point :=
  IsTerminal.ofUniqueHom (fun A => (ContMDiffMap.const default : A ⟶ point))
    (fun _ _ => ContMDiffMap.ext
      fun _ => Subsingleton.elim _ _)

/-- The coding of `A × B` by real numbers: a pair of points is a pair of reals, and those are
coded by a fixed injection of the plane into the line. -/
def prodInj (A B : SmallSmoothManifoldCat) : A × B → ℝ :=
  nonempty_prod_embedding.some ∘
    Prod.map Subtype.val Subtype.val

/-- A pair of points can be recovered from its code. -/
theorem prodInj_injective (A B : SmallSmoothManifoldCat) : Function.Injective (prodInj A B) := by
  have inj := nonempty_prod_embedding.some.injective
  exact inj.comp (Subtype.val_injective.prodMap Subtype.val_injective)

/-- The product of `A` and `B` within the small category: the copy of `A × B` on its codes. -/
abbrev prodObj (A B : SmallSmoothManifoldCat) :
    SmallSmoothManifoldCat :=
  ofEmbedding ((𝓡 A.dim).prod (𝓡 B.dim)) (A.dim + B.dim)
    (prodModelEquiv _ _) (prodInj A B) (prodInj_injective A B)

/-- Decoding pairs is a diffeomorphism onto the usual product manifold. -/
def prodDiffeo (A B : SmallSmoothManifoldCat) :
    Diffeomorph (𝓡 (A.dim + B.dim)) ((𝓡 A.dim).prod (𝓡 B.dim))
      (prodObj A B) (A × B) ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The coded product together with its projections onto the two factors. -/
def prodFan (A B : SmallSmoothManifoldCat) :
    BinaryFan A B :=
  BinaryFan.mk (P := prodObj A B)
    ⟨Prod.fst ∘ prodDiffeo A B,
      contMDiff_fst.comp (prodDiffeo A B).contMDiff⟩
    ⟨Prod.snd ∘ prodDiffeo A B,
      contMDiff_snd.comp (prodDiffeo A B).contMDiff⟩

/-- The projections make the coded product a product in the category of manifolds. -/
def prodFanIsLimit (A B : SmallSmoothManifoldCat) :
    IsLimit (prodFan A B) := by
  refine BinaryFan.IsLimit.mk _
    (fun {T} p q => (⟨(prodDiffeo A B).symm ∘ fun z => (p z, q z),
      (prodDiffeo A B).symm.contMDiff.comp (p.contMDiff.prodMk q.contMDiff)⟩ :
        C^∞⟮𝓡 T.dim, T; 𝓡 (prodObj A B).dim, prodObj A B⟯)) ?_ ?_ ?_
  · intro T p q
    exact ContMDiffMap.ext fun z =>
      congrArg Prod.fst ((prodDiffeo A B).apply_symm_apply (p z, q z))
  · intro T p q
    exact ContMDiffMap.ext fun z =>
      congrArg Prod.snd ((prodDiffeo A B).apply_symm_apply (p z, q z))
  · intro T p q r hp hq
    subst hp
    subst hq
    exact ContMDiffMap.ext fun z => ((prodDiffeo A B).symm_apply_apply (r z)).symm

instance hasTerminal : HasTerminal SmallSmoothManifoldCat :=
  IsTerminal.hasTerminal isTerminalPoint

instance hasLimit_pair (A B : SmallSmoothManifoldCat) :
    HasLimit (pair A B) :=
  HasLimit.mk ⟨prodFan A B, prodFanIsLimit A B⟩

instance hasBinaryProducts :
    HasBinaryProducts SmallSmoothManifoldCat :=
  ⟨fun F => hasLimit_of_iso (diagramIsoPair F).symm⟩

instance hasFiniteProducts :
    HasFiniteProducts SmallSmoothManifoldCat := hasFiniteProducts_of_has_binary_and_terminal

end Products

section Subcanonical

open TopologicalSpace

variable {A B E : SmallSmoothManifoldCat}

/-- If `t` becomes smooth after a map that is a local diffeomorphism at `b`, then `t` is smooth
at the image of `b`. -/
theorem contMDiffAt_of_comp_eq {u : B ⟶ A} {b : B}
    (loc : IsLocalDiffeomorphAt (𝓡 B.dim) (𝓡 A.dim) ∞ u b)
    {t : A → E} (r : B ⟶ E) (fac : ∀ z, t (u z) = r z) :
    ContMDiffAt (𝓡 A.dim) (𝓡 E.dim) ∞ t (u b) := by
  have smooth := r.contMDiff.contMDiffAt.comp (u b) loc.localInverse_contMDiffAt
  refine smooth.congr_of_eventuallyEq ?_
  filter_upwards [loc.localInverse_open_source.mem_nhds loc.localInverse_mem_source] with y hy
  exact (congrArg t (loc.localInverse_right_inv hy)).symm.trans (fac _)

/-- Smoothness of a map can be tested after composing it with an open embedding. -/
theorem contMDiff_of_comp_eq {i : B ⟶ A}
    (emb : Manifold.IsSmoothOpenEmbedding i) (u : E ⟶ A)
    (t : E → B) (fac : ∀ z, i (t z) = u z) :
    ContMDiff (𝓡 E.dim) (𝓡 B.dim) ∞ t := by
  intro z
  have loc := emb.2 (t z)
  have start : u z ∈ loc.localInverse.source := by
    rw [← fac z]
    exact loc.localInverse_mem_source
  have near : ∀ᶠ y in 𝓝 z, u y ∈ loc.localInverse.source := by
    have nhd := loc.localInverse_open_source.mem_nhds start
    exact u.contMDiff.continuous.continuousAt.preimage_mem_nhds nhd
  have smooth := loc.localInverse_contMDiffAt.comp_of_eq
    u.contMDiff.contMDiffAt (fac z).symm
  refine smooth.congr_of_eventuallyEq ?_
  filter_upwards [near] with y hy
  exact emb.1.injective ((fac y).trans (loc.localInverse_right_inv hy).symm)

/-- An open embedding lets through every smooth map whose values lie in its image. -/
theorem exists_factor {g : B ⟶ A}
    (emb : Manifold.IsSmoothOpenEmbedding g) (u : E ⟶ A)
    (inside : ∀ z, u z ∈ Set.range g) :
    ∃ t : E ⟶ B, t ≫ g = u := by
  choose t fac using inside
  have smooth := contMDiff_of_comp_eq emb u t fac
  exact ⟨(⟨t, smooth⟩ : C^∞⟮𝓡 E.dim, E; 𝓡 B.dim, B⟯), ContMDiffMap.ext fac⟩

/-- The inclusion of a nonempty open set, as a partial diffeomorphism defined on all of it; the
point `o` witnesses that the set is nonempty. -/
def opensPartialDiffeo (O : Opens A) (o : O) :
    PartialDiffeomorph (𝓡 A.dim) (𝓡 A.dim)
      O A ∞ :=
  let incl := O.openPartialHomeomorphSubtypeCoe ⟨o⟩
  { toPartialEquiv := incl.toPartialEquiv
    open_source := incl.open_source
    open_target := incl.open_target
    contMDiffOn_toFun :=
      contMDiff_subtype_val.contMDiffOn
    contMDiffOn_invFun := fun a ha => ((ContMDiffAt.subtypeVal_comp_iff O _ a).1
      (contMDiffAt_id.congr_of_eventuallyEq (Filter.mem_of_superset (incl.open_target.mem_nhds ha)
        fun _ hz => incl.right_inv hz))).contMDiffWithinAt }

/-- Open sets are included by local diffeomorphisms. -/
theorem isLocalDiffeomorph_subtype_val
    (O : Opens A) :
    IsLocalDiffeomorph (𝓡 A.dim) (𝓡 A.dim) ∞ (Subtype.val : O → A) :=
  fun o => ⟨opensPartialDiffeo O o, by simp [opensPartialDiffeo], fun _ _ => rfl⟩

/-- The open set `O` as a manifold on real numbers: each point keeps the number it has in `A`. -/
abbrev subObj (A : SmallSmoothManifoldCat) (O : Opens A) :
    SmallSmoothManifoldCat :=
  ofEmbedding (𝓡 A.dim) A.dim
    (ContinuousLinearEquiv.refl ℝ _)
    (fun o : O => ((o : A) : A.set).1) (Subtype.val_injective.comp Subtype.val_injective)

/-- Decoding identifies the coded open submanifold with the open set itself. -/
def subDiffeo (A : SmallSmoothManifoldCat) (O : Opens A) :
    Diffeomorph (𝓡 (subObj A O).dim) (𝓡 A.dim)
      (subObj A O) O ∞ :=
  ofEmbedding.diffeo _ _ _ _ _

/-- The coded open submanifold, included in the manifold. -/
def subIncl (A : SmallSmoothManifoldCat) (O : Opens A) :
    subObj A O ⟶ A :=
  ⟨Subtype.val ∘ subDiffeo A O,
    contMDiff_subtype_val.comp (subDiffeo A O).contMDiff⟩

/-- Open submanifolds are included by open embeddings. -/
theorem subIncl_isOpenEmbedding (A : SmallSmoothManifoldCat) (O : Opens A) :
    Manifold.IsSmoothOpenEmbedding
      (subIncl A O) := by
  refine ⟨?_, fun z => ?_⟩
  · exact O.isOpenEmbedding'.comp (subDiffeo A O).toHomeomorph.isOpenEmbedding
  · have incl : IsLocalDiffeomorphAt (𝓡 A.dim) (𝓡 A.dim) ∞ Subtype.val (subDiffeo A O z) :=
      isLocalDiffeomorph_subtype_val O _
    exact IsLocalDiffeomorphAt.comp (hf := (subDiffeo A O).isLocalDiffeomorph z) (hg := incl)

/-- The inclusion of an open submanifold reaches all points of the open set. -/
theorem mem_range_subIncl (A : SmallSmoothManifoldCat) (O : Opens A)
    {x : A} (ha : x ∈ O) :
    x ∈ Set.range (subIncl A O) := by
  have decode := (subDiffeo A O).apply_symm_apply ⟨x, ha⟩
  exact ⟨(subDiffeo A O).symm ⟨x, ha⟩, congrArg Subtype.val decode⟩

/-- The identity of a manifold is an open embedding. -/
theorem isOpenEmbedding_id
    (A : SmallSmoothManifoldCat) :
    Manifold.IsSmoothOpenEmbedding (𝟙 A) := by
  refine And.intro ?_ ?_
  · exact Topology.IsOpenEmbedding.id
  · exact (Diffeomorph.refl (𝓡 A.dim) A ∞).isLocalDiffeomorph

/-- Open embeddings are closed under composition. -/
theorem isOpenEmbedding_comp {M N W : SmallSmoothManifoldCat} {i : N ⟶ M} {j : W ⟶ N}
    (hi : Manifold.IsSmoothOpenEmbedding i) (hj : Manifold.IsSmoothOpenEmbedding j) :
    Manifold.IsSmoothOpenEmbedding (j ≫ i) := by
  refine ⟨hi.1.comp hj.1, fun z => ?_⟩
  exact IsLocalDiffeomorphAt.comp (hf := hj.2 z) (hg := hi.2 (j z))

/-- The open embeddings in the sieve `R` are jointly surjective. -/
def IsLocallyOpen (R : Sieve A) : Prop :=
  ∀ a : A, ∃ (Z : SmallSmoothManifoldCat) (i : Z ⟶ A),
    R i ∧ Manifold.IsSmoothOpenEmbedding i ∧ a ∈ Set.range i

/-- In a covering sieve the open embeddings are jointly surjective. -/
theorem isLocallyOpen_of_mem {R : Sieve A}
    (cov : R ∈ SmallSmoothManifoldCat.grothendieckTopology A) :
    IsLocallyOpen R := by
  induction cov with
  | of X P hP =>
    intro x
    obtain ⟨Z, i, hi, hx⟩ := hP.2 x
    exact ⟨Z, i, Sieve.le_generate P Z i hi, hP.1 i hi, hx⟩
  | top X =>
    intro x
    exact ⟨X, 𝟙 X, trivial, isOpenEmbedding_id X, x, rfl⟩
  | pullback X P _ Y u ih =>
    intro y
    obtain ⟨Z, i, hi, emb, hy⟩ := ih (u y)
    let O : Opens Y := ⟨u ⁻¹' Set.range i, emb.1.isOpen_range.preimage u.contMDiff.continuous⟩
    obtain ⟨t, ht⟩ := exists_factor emb (subIncl Y O ≫ u) fun z => (subDiffeo Y O z).2
    have mem : P (subIncl Y O ≫ u) := by
      rw [← ht]
      exact P.downward_closed hi t
    exact ⟨_, subIncl Y O, mem, subIncl_isOpenEmbedding Y O, mem_range_subIncl Y O hy⟩
  | transitive X P Q _ _ ihP ihQ =>
    intro x
    obtain ⟨Z, i, hi, emb, z, rfl⟩ := ihP x
    obtain ⟨Z', i', hi', emb', z', rfl⟩ := ihQ hi z
    exact ⟨Z', i' ≫ i, hi', isOpenEmbedding_comp emb emb', z', rfl⟩

/-- The presheaf represented by a manifold is a sheaf for each locally open sieve. Evaluating a
compatible family at points gives the only possible glued map, and this map is smooth because the
sieve has local diffeomorphisms through all points. -/
theorem isSheafFor_yoneda (X : SmallSmoothManifoldCat)
    {A : SmallSmoothManifoldCat} {R : Sieve A} (cov : IsLocallyOpen R) :
    Presieve.IsSheafFor (yoneda.obj X) R.arrows := by
  have hpt : ∀ a : A, R (pt a) := by
    intro a
    obtain ⟨Z, i, hi, -, z, rfl⟩ := cov a
    exact pt_comp z i ▸ R.downward_closed hi (pt z)
  intro fam compat
  let glued : A → X := fun a => (show point ⟶ X from fam (pt a) (hpt a)) default
  have agree : ∀ ⦃Z⦄ (i : Z ⟶ A) (hi : R i) (z : Z),
      glued (i z) = (show Z ⟶ X from fam i hi) z := by
    intro Z i hi z
    have same := compat (pt z) (𝟙 point) hi (hpt (i z)) (by rw [pt_comp, Category.id_comp])
    exact (congrArg (fun φ : point ⟶ X => φ default) same).symm
  have smooth : ContMDiff (𝓡 A.dim) (𝓡 X.dim) ∞ glued := by
    intro a
    obtain ⟨Z, i, hi, emb, z, rfl⟩ := cov a
    exact contMDiffAt_of_comp_eq (emb.2 z) (show Z ⟶ X from fam i hi) (agree i hi)
  refine ⟨⟨glued, smooth⟩, fun Z i hi => ContMDiffMap.ext (agree i hi), fun t ht => ?_⟩
  exact ContMDiffMap.ext fun a => congrArg (fun φ : point ⟶ X => φ default) (ht (pt a) (hpt a))

instance subcanonical :
    SmallSmoothManifoldCat.grothendieckTopology.Subcanonical := by
  refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun X _ _ cov => ?_
  exact isSheafFor_yoneda X (isLocallyOpen_of_mem cov)

end Subcanonical

end SmallSmoothManifoldCat.Sanity

/-- Cartesian spaces are the open subsets of the spaces `ℝ^dim` that are diffeomorphic to the
whole of `ℝ^dim`.

See more: grady-pavlov-extended-field-theories-local p.8 -/
structure CartesianSpace where
  /-- The dimension of the ambient Euclidean space. -/
  dim : ℕ
  /-- The underlying open set. -/
  carrier :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim))
  /-- Some diffeomorphism identifies the open set with `ℝ^dim`. -/
  diffeomorphic : Nonempty
    (Diffeomorph (𝓡 dim) (𝓡 dim) carrier
      (EuclideanSpace ℝ (Fin dim)) ∞)

namespace CartesianSpace

/-- The category of cartesian spaces, with the smooth maps as morphisms. -/
instance :
    SmallCategory CartesianSpace where
  Hom X Y :=
    C^∞⟮𝓡 X.dim, X.carrier; 𝓡 Y.dim, Y.carrier⟯
  id _ := ContMDiffMap.id
  comp u v := v.comp u

instance {X Y : CartesianSpace} :
    FunLike (X ⟶ Y) X.carrier Y.carrier := ContMDiffMap.instFunLike

/-- Good open covers. Such a cover of `X` is a jointly surjective set of open embeddings into `X`
for which every finite, nonempty intersection of images is either empty or itself the image of
an open embedding of `ℝ^dim`.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def goodOpenCover :
    Precoverage CartesianSpace where
  coverings X := {P | (∀ ⦃Y⦄ (i : Y ⟶ X), P i →
      Topology.IsOpenEmbedding i ∧ IsLocalDiffeomorph (𝓡 Y.dim) (𝓡 X.dim) ∞ i) ∧
    (∀ x : X.carrier, ∃ (Y : CartesianSpace) (i : Y ⟶ X), P i ∧ x ∈ Set.range i) ∧
    ∀ (m : ℕ) (Y : Fin (m + 1) → CartesianSpace) (i : ∀ k, Y k ⟶ X), (∀ k, P (i k)) →
      (⋂ k, Set.range (i k)) = ∅ ∨ ∃ u : EuclideanSpace ℝ (Fin X.dim) → X.carrier,
        Topology.IsOpenEmbedding u ∧ IsLocalDiffeomorph (𝓡 X.dim) (𝓡 X.dim) ∞ u ∧
          Set.range u = ⋂ k, Set.range (i k)}

/-- The Grothendieck topology on cartesian spaces generated by the good open covers.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def grothendieckTopology :
    GrothendieckTopology CartesianSpace :=
  goodOpenCover.toGrothendieck

end CartesianSpace

/-- A site of structured manifolds. It consists of a small category that has finite products and
carries a subcanonical topology, and of two functors that preserve finite products: a reduction to
the manifolds and an embedding of the manifolds, where embedding and then reducing is the identity.
One asks that open embeddings into a reduced object lift to cartesian morphisms, and that a family
is covering if and only if its reduction is.

See more: grady-pavlov-extended-field-theories-local p.8

Convention: a family of morphisms is covering when the sieve that it generates is a covering sieve; cartesian means strongly cartesian, as in Mathlib. -/
structure StructuredManifoldSite : Type 1 where
  /-- The type of structured manifolds. -/
  C : Type
  /-- The category that they form. -/
  [category : SmallCategory C]
  /-- The Grothendieck topology on this category. -/
  topology : GrothendieckTopology C
  /-- The topology is subcanonical. -/
  [subcanonical :
    topology.Subcanonical]
  /-- The category has finite products. -/
  [hasFiniteProducts :
    HasFiniteProducts C]
  /-- Reduction, which sends a structured manifold to a manifold. -/
  reduction :
    C ⥤ SmallSmoothManifoldCat
  /-- Embedding, which regards a manifold as a structured manifold. -/
  embedding :
    SmallSmoothManifoldCat ⥤ C
  /-- Reduction preserves and reflects covering sieves, where the reduction of a sieve is the sieve
  generated by the reduced morphisms. -/
  mem_topology_iff : ∀ (A : C) (R : Sieve A),
    R ∈ topology A ↔
      R.functorPushforward reduction ∈ SmallSmoothManifoldCat.grothendieckTopology
        (reduction.obj A)
  /-- Reduction is compatible with finite products. -/
  [preservesFiniteProducts_reduction :
    PreservesFiniteProducts reduction]
  /-- An open embedding into the reduction of an object lifts to a cartesian morphism into that
  object. -/
  exists_isFiberedPullback : ∀ (A : C) (U : SmallSmoothManifoldCat) (i : U ⟶ reduction.obj A),
    Manifold.IsSmoothOpenEmbedding i →
      ∃ (B : C) (u : B ⟶ A), reduction.IsStronglyCartesian i u
  /-- Embedding is compatible with finite products. -/
  [preservesFiniteProducts_embedding :
    PreservesFiniteProducts embedding]
  /-- Reduction undoes the embedding. -/
  embedding_comp_reduction :
    embedding ⋙ reduction = 𝟭 SmallSmoothManifoldCat

namespace StructuredManifoldSite

attribute [instance] category subcanonical
attribute [instance] hasFiniteProducts
attribute [instance] preservesFiniteProducts_reduction preservesFiniteProducts_embedding

/-- Over the identity functor, each morphism is a strongly cartesian lift of itself. -/
theorem isStronglyCartesian_id {A B : SmallSmoothManifoldCat} (u : A ⟶ B) :
    (𝟭 SmallSmoothManifoldCat).IsStronglyCartesian u u where
  toIsHomLift := IsHomLift.map (𝟭 SmallSmoothManifoldCat) u
  universal_property' {_} v w _ := by
    refine ⟨v, ⟨IsHomLift.map (𝟭 _) v, IsHomLift.eq_of_isHomLift (𝟭 _) (v ≫ u) w⟩, ?_⟩
    rintro t ⟨ht, _⟩
    exact (IsHomLift.eq_of_isHomLift (𝟭 _) v t).symm

/-- The manifolds as a site of structured manifolds, which is the canonical example: the topology
is that of open covers, and reduction and embedding are both the identity functor.

See more: grady-pavlov-extended-field-theories-local p.8
See more: grady-pavlov-extended-field-theories-local p.8

Convention: defined here is the canonical example that the source gives after the definition, StMan = Man with both functors the identity; the notion that the example illustrates is `StructuredManifoldSite`. -/
def ofMan :
    StructuredManifoldSite where
  C := SmallSmoothManifoldCat
  topology :=
    SmallSmoothManifoldCat.grothendieckTopology
  subcanonical :=
    SmallSmoothManifoldCat.Sanity.subcanonical
  hasFiniteProducts :=
    SmallSmoothManifoldCat.Sanity.hasFiniteProducts
  reduction := 𝟭 _
  embedding := 𝟭 _
  mem_topology_iff A P := by
    rw [Sieve.functorPushforward_id]
    exact Iff.rfl
  exists_isFiberedPullback _ O i _ := ⟨O, i, isStronglyCartesian_id i⟩
  embedding_comp_reduction := rfl

/-- The property of being a structured cartesian space: the reduction of the object is cartesian.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def cartesian (S : StructuredManifoldSite) :
    ObjectProperty S.C :=
  fun X => SmallSmoothManifoldCat.IsCartesian S.reduction X

/-- The full subcategory `StCart` on the structured cartesian spaces.

See more: grady-pavlov-extended-field-theories-local p.8 -/
abbrev StCart (S : StructuredManifoldSite) :
    Type := S.cartesian.FullSubcategory

variable {S : StructuredManifoldSite}

/-- A morphism of structured manifolds is a local diffeomorphism when its reduction is one and
it is itself cartesian over that reduction. -/
def IsLocalDiffeomorph {A B : S.C}
    (u : A ⟶ B) : Prop :=
  S.reduction.IsStronglyCartesian (S.reduction.map u) u ∧
    _root_.IsLocalDiffeomorph (𝓡 (S.reduction.obj A).dim)
      (𝓡 (S.reduction.obj B).dim) ∞ (S.reduction.map u)

/-- A morphism of structured manifolds is an open embedding when its reduction is an open
embedding of manifolds and it is itself cartesian over that reduction.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def IsOpenEmbedding {A B : S.C}
    (u : A ⟶ B) : Prop :=
  SmallSmoothManifoldCat.IsOpenEmbedding
    S.reduction u

namespace Sanity

/-- Every isomorphism of structured manifolds is an open embedding. -/
theorem isOpenEmbedding_of_isIso {A B : S.C}
    (u : A ⟶ B) [IsIso u] :
    StructuredManifoldSite.IsOpenEmbedding u := by
  let e := asIso (S.reduction.map u)
  let diffeo : Diffeomorph
      (𝓡 (S.reduction.obj A).dim)
      (𝓡 (S.reduction.obj B).dim) (S.reduction.obj A)
      (S.reduction.obj B) ∞ :=
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun a => DFunLike.congr_fun e.hom_inv_id a
      right_inv := fun b => DFunLike.congr_fun e.inv_hom_id b
      contMDiff_toFun := e.hom.contMDiff
      contMDiff_invFun := e.inv.contMDiff }
  refine ⟨inferInstance, ?_, ?_⟩
  · exact diffeo.toHomeomorph.isOpenEmbedding
  · exact diffeo.isLocalDiffeomorph

/-- The open embeddings of structured manifolds are closed under composition. -/
theorem isOpenEmbedding_comp_of {A B E : S.C}
    {u : A ⟶ B} {v : B ⟶ E}
    (hu : StructuredManifoldSite.IsOpenEmbedding u)
    (hv : StructuredManifoldSite.IsOpenEmbedding v) :
    StructuredManifoldSite.IsOpenEmbedding (u ≫ v) := by
  have liftU := hu.1
  have liftV := hv.1
  refine ⟨?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp]
    exact SmallSmoothManifoldCat.Sanity.isOpenEmbedding_comp hv.2 hu.2

end Sanity

/-- Submersions whose fibres have dimension `n`. Such a morphism looks locally like a projection:
open embeddings cover its domain, and on each of them it is, up to isomorphism, the map
`ι(F) ⨯ V ⟶ V` followed by an open embedding of the structured cartesian space `V` into the
codomain, where `F` is diffeomorphic to `ℝ^n`.

See more: grady-pavlov-extended-field-theories-local p.8 -/
def IsSubmersion (n : ℕ) {X Y : S.C}
    (p : X ⟶ Y) : Prop :=
  Sieve.generate (fun O (i : O ⟶ X) => StructuredManifoldSite.IsOpenEmbedding i ∧
    ∃ (F : SmallSmoothManifoldCat) (V : S.C) (l : V ⟶ Y) (e : O ≅ S.embedding.obj F ⨯ V),
      F.IsDiffeomorphicEuclidean n ∧ S.cartesian V ∧
        StructuredManifoldSite.IsOpenEmbedding l ∧
        i ≫ p = e.hom ≫ prod.snd ≫ l) ∈ S.topology X

variable (S)

/-- The property of arrows that singles out the objects of `FEmb n`, for an arbitrary site of
structured manifolds: the arrow is a submersion with fibres of dimension `n`, and its codomain is
a structured cartesian space.

See more: grady-pavlov-extended-field-theories-local p.21-22 -/
def fembObj (n : ℕ) :
    ObjectProperty (Arrow S.C) :=
  fun a => IsSubmersion n a.hom ∧ S.cartesian a.right

/-- Commutative squares `(f, g)` from `p : M ⟶ U` to `q : N ⟶ V` for which the comparison map
`M ⟶ g*N` is an open embedding. Since `g*N` is only formed as a presheaf, the condition is
tested on its elements: given `(x, y)` with domain `K`, the fibre product of `M` and `K` over
`g*N` must exist and its projection to `K` must be an open embedding. -/
def openEmbeddingSquare :
    MorphismProperty (Arrow S.C) := fun a b σ =>
  ∀ ⦃K : S.C⦄ (x : K ⟶ a.right) (y : K ⟶ b.left),
    y ≫ b.hom = x ≫ σ.right →
    ∃ (P : S.C) (i : P ⟶ K) (l : P ⟶ a.left),
      StructuredManifoldSite.IsOpenEmbedding i ∧
      i ≫ x = l ≫ a.hom ∧ i ≫ y = l ≫ σ.left ∧
      ∀ ⦃L : S.C⦄ (r : L ⟶ K) (w : L ⟶ a.left),
        r ≫ x = w ≫ a.hom → r ≫ y = w ≫ σ.left →
        ∃ v : L ⟶ P, v ≫ i = r ∧ v ≫ l = w

/-- Identity squares are of this kind, and so are composites of such squares. -/
instance :
    S.openEmbeddingSquare.IsMultiplicative where
  id_mem a := by
    intro K x y sq
    have hx : y ≫ a.hom = x := by
      simpa only [Arrow.id_right, Category.comp_id] using sq
    refine ⟨K, 𝟙 K, y, Sanity.isOpenEmbedding_of_isIso _,
      (Category.id_comp x).trans hx.symm, ?_, ?_⟩
    · rw [Category.id_comp, Arrow.id_left, Category.comp_id]
    · intro L r w _ hl
      exact ⟨r, Category.comp_id r, by simpa using hl⟩
  comp_mem {a b c} σ τ hσ hτ := by
    intro K x y sq
    -- The base change along `τ` comes first; its result is then base changed along `σ`.
    obtain ⟨P, i, l, emb, hix, hiy, factorP⟩ := hτ (x ≫ σ.right) y (by simpa using sq)
    obtain ⟨P', i', l', emb', hix', hiy', factorP'⟩ :=
      hσ (i ≫ x) l (hix.symm.trans (Category.assoc _ _ _).symm)
    refine ⟨P', i' ≫ i, l', Sanity.isOpenEmbedding_comp_of emb' emb,
      (Category.assoc _ _ _).trans hix', ?_, ?_⟩
    · calc (i' ≫ i) ≫ y = i' ≫ l ≫ τ.left := by rw [Category.assoc, hiy]
        _ = (l' ≫ σ.left) ≫ τ.left := by rw [← Category.assoc, hiy']
        _ = l' ≫ (σ ≫ τ).left := by rw [Category.assoc, Arrow.comp_left]
    · intro L r w hr hl
      obtain ⟨v, hvi, hvl⟩ := factorP r (w ≫ σ.left)
        (by
          rw [← Category.assoc, hr, Category.assoc,
            Category.assoc, Arrow.w σ])
        (hl.trans (by rw [Arrow.comp_left, Category.assoc]))
      obtain ⟨v', hvi', hvl'⟩ :=
        factorP' v w (by rw [← Category.assoc, hvi, hr]) hvl
      refine ⟨v', ?_, hvl'⟩
      rw [← Category.assoc, hvi', hvi]

variable (d : ℕ)

/-- The same condition for morphisms between submersions: the comparison map from the source to
the base change of the target is an open embedding. -/
def pullbackOpenEmbedding :
    MorphismProperty (S.fembObj d).FullSubcategory :=
  fun _ _ u => S.openEmbeddingSquare u.hom

instance :
    (S.pullbackOpenEmbedding d).IsMultiplicative where
  id_mem a := S.openEmbeddingSquare.id_mem a.obj
  comp_mem _ _ hu hv := S.openEmbeddingSquare.comp_mem _ _ hu hv

/-- The category of families of `d`-manifolds over structured cartesian spaces, with fibrewise
open embeddings. A morphism consists of a map of total spaces over a map of bases, such that the
source embeds openly into the base change of the target.

See more: grady-pavlov-extended-field-theories-local p.22

Convention: the base change `g*N` is taken as the presheaf fibre product, so that no pullback is assumed; where the pullback exists this says that the induced morphism into it is an open embedding, and for the manifolds that the map is an open embedding on every fibre (both proved). -/
abbrev FEmb : Type :=
  WideSubcategory
    (S.pullbackOpenEmbedding d)

/-- The total space functor, an auxiliary notion: a family `p : M ⟶ U` of `d`-manifolds in a site
of structured manifolds is sent to `M`.

See more: grady-pavlov-extended-field-theories-local p.21
See more: grady-pavlov-extended-field-theories-local p.22
Convention: `FEmb d` is taken over any site of structured manifolds, as in Definition 4.1.1 there; the manifolds themselves are the instance `StructuredManifoldSite.ofMan`. -/
def FEmb.total :
    S.FEmb d ⥤ S.C :=
  wideSubcategoryInclusion _ ⋙
    ObjectProperty.ι _ ⋙ Arrow.leftFunc

/-- The covers of an object `p : M ⟶ U` of `FEmb d`: sets of morphisms into it that on total
spaces give an open cover of `M`. The maps of bases are unconstrained; they may fail to be open
embeddings, and may fail to cover `U`.

See more: grady-pavlov-geometric-cobordism-hypothesis p.14
See more: grady-pavlov-extended-field-theories-local p.22

Convention: an open cover of `M` in `S` is a family of open embeddings generating a covering sieve; Definition 4.1.1 of Grady and Pavlov's paper on locality asks the base maps to be open embeddings too, which over the manifolds generates the same topology (proved). -/
def FEmb.precoverage :
    Precoverage (S.FEmb d) where
  coverings a := {P | (∀ ⦃b⦄ (u : b ⟶ a), P u →
      StructuredManifoldSite.IsOpenEmbedding u.hom.hom.left) ∧
    Sieve.generate (P.map (FEmb.total S d)) ∈ S.topology ((FEmb.total S d).obj a)}

/-- The Grothendieck topology on `FEmb d` generated by the above covers.

See more: grady-pavlov-extended-field-theories-local p.22 -/
def FEmb.grothendieckTopology :
    GrothendieckTopology (S.FEmb d) :=
  Precoverage.toGrothendieck (FEmb.precoverage S d)

end StructuredManifoldSite

end
