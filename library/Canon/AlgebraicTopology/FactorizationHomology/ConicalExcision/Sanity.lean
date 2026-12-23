/-
Tests for homology theories of `B`-manifolds.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.AlgebraicTopology.FactorizationHomology.ConicalTensor.Sanity
import Canon.ChainFactorization.CollarAlgebra
import Canon.FactorizationHomology.IntervalAlgebra.Sanity
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Topology.Stratified.Conical.Cylinder.Sanity
import Canon.Lemmas.ChainFactorization.CollarPreimages
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.FurtherTheory.ConicalExcision.EmptyFamily
import Canon.Lemmas.FurtherTheory.ConicalExcision.ReplacedVertices
import Canon.Lemmas.FurtherTheory.ConicalFamilies.Generated
import Canon.Lemmas.FurtherTheory.LeftKanExtension.EmptyDisk
import Canon.Lemmas.FurtherTheory.LeftKanExtension.Pointwise
import Canon.Lemmas.InfinityCat.CoherentCoCartesian
import Canon.Lemmas.InfinityCat.ColimitUnique
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftKanExtensionLegs
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OverSliceClasses
import Canon.Lemmas.InfinityCat.OverSliceCone
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.FurtherNotions.DiskValue
import Canon.Lemmas.FurtherNotions.FormalSums.Excision
import Canon.Lemmas.FurtherNotions.SymMonTransformation
import Canon.Lemmas.FurtherNotions.UnderlyingSpaces.Excision
import Canon.Lemmas.Topology.Conical.ParacompactOpens
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tests for homology theories of `B`-manifolds

* Collar-gluings: a function of the line with values in the open interval is one exactly when it is
  a diffeomorphism, so the cubed coordinate is none, and a constant function exactly when the
  constant is `-1` or `1`.  Disjoint unions of two manifolds and products with the line have one.
  The collar is the product of the interval with the level set at zero, and the two pieces may
  change places.
* The functor that sends a manifold to its space, with values in spaces under disjoint union, and
  ordinary homology are homology theories for every category of basics; on disks they are algebras.
* In every target the factorization homology of a disk is the value of the algebra on it, up to
  equivalence.  With truth values, over an empty manifold truth is none.  Nonemptiness is a left
  Kan extension from disks and is continuous; having infinitely many isolated points is neither,
  the natural numbers being the union of their initial segments.
* The values of a left Kan extension from disks are the factorization homologies of its
  restriction, so in any target two that agree on disks have equivalent values; for truth values
  the restriction determines it and the condition is automatic at disks.
* The vertices of the `∞`-categories of algebras and of homology theories are the functors with
  the defining properties, the edges the natural transformations over pointed finite sets, and
  neither a constant map of disks nor truth at every member, which lies over pointed finite sets,
  is an algebra; nonemptiness restricts to its algebra and not to the false one.  A functor
  restricts to all algebras equivalent to its restriction, and not to every one that an edge from
  there reaches.
* For every category of basics and every target the maps underlying an algebra and a homology
  theory are symmetric monoidal functors over pointed finite sets, so they send the empty family
  to a vertex over the empty set.
* The restriction is one functor at most, exists for every category of basics and every target,
  and its values are what functors restrict to; so is restriction to disks on
  homology theories.  It is restriction along the inclusion of disks.
* Every collar-gluing has an algebra, the preimages with the structures restricted from the
  manifold, with the two pieces and the collar as values; no other function has one.  When the
  embedding of one piece is moved by an isotopy, the same pieces with the same images are none.
  Nonemptiness satisfies excision and so is a homology theory.
* The left Kan extensions from disks are the maps over pointed finite sets that are left Kan
  extensions at every manifold.  In every target this is automatic at disks, and it is enough to
  ask it of representatives of the manifolds up to equivalence.
* Admitting an embedding of a given disk, which may be no basic, is a left Kan extension from
  disks; a constant functor is none.  A functor to sets is given each of whose values is the
  colimit of its restriction over the disks, but not by the maps that the functor assigns to them:
  it is no left Kan extension.
* A functor naturally equivalent to a left Kan extension from disks is one.  In a contractible
  target with two objects all functors are homology theories and left Kan extensions, and any two
  are equivalent, yet their underlying functors differ: these are not defined up to equivalence
  alone.
* A diagram of embeddings is one in exactly one way.  Every functor to singular manifolds and
  embeddings with a cocone to a manifold is one of objects over it, so continuity is a condition on
  all increasing sequences of open sets that exhaust a manifold.  The second countable manifolds are
  those that basics generate by gluings along collars and sequential unions.
* Having a compact open set with a point that is not isolated is symmetric monoidal and continuous
  and does not satisfy excision: the circle has one and the two pieces of its height have none.
  Having infinitely many isolated points satisfies excision and is not continuous.
-/

noncomputable section

namespace ConicalExcisionSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open Topology.ConicalLevel InfinityCat BManifoldSanity SnglrFamSanity Topology.SnglrFam
open BManifoldTensorSanity
open FactorizationHomology (IntervalOp)
open CylinderSanity (squash contDiff_squash deriv_squash_pos)

/-! ### Manifolds with all basics allowed -/

/-- The family for all basics on a family of singular manifolds. -/
def family (F : SnglrFam) : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌ :=
  vertexOf (mem := snglrMarkedNerve.member) (f := BManifold.forgetOn allBasics ⊤)
    (isDiscreteOver_famVertex F)
    (fun v => ⟨((forget_bijective (op ⦋0⦌)).2 (snglrMarkedNerve.member.app _ v.1)).choose,
      fun _ => trivial⟩)
    fun v => ((forget_bijective (op ⦋0⦌)).2 (snglrMarkedNerve.member.app _ v.1)).choose_spec

/-- The object of the `∞`-category of manifolds for all basics on a singular manifold. -/
def manifold (X : SnglrInfty) :
    (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌ :=
  ⟨family (SnglrFam.single X), by
    show (BManifold.mfldTensor.proj allBasics ⊤).app _ (family (SnglrFam.single X)) ∈
      (Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj _
    rw [proj_eq_pt (rfl : (family (SnglrFam.single X)).base = famVertex _)]
    exact Subcomplex.mem_ofSimplex_obj _⟩

/-- It has one member, the manifold. -/
theorem familyOf_manifold (X : SnglrInfty) :
    BManifold.familyOf (manifold X).1 = SnglrFam.single X :=
  rfl

/-- A point of the manifold as a point of the object. -/
def point {X : SnglrInfty} (x : X.space.carrier) :
    BManifold.Points (manifold X) :=
  ⟨(0 : Fin 1), x⟩

theorem point_surjective {X : SnglrInfty} (p : BManifold.Points (manifold X)) :
    ∃ x, p = point x := by
  obtain ⟨i, x⟩ := p
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact ⟨x, rfl⟩

/-- A continuous function of the manifold as one on the object. -/
def onPoints {X : SnglrInfty} (f : C(X.space.carrier, ℝ)) :
    C(BManifold.Points (manifold X), ℝ) :=
  ⟨fun p => f p.2, continuous_sigma fun _ => f.continuous⟩

/-! ### Collar-gluings -/

/-- A function on a manifold is a collar-gluing of the object that the manifold is exactly when it
is one of the manifold. -/
theorem isCollarGluing_iff {X : SnglrInfty} (g : C(X.space.carrier, ℝ)) :
    BManifold.IsCollarGluing (manifold X) (onPoints g) ↔
      IsTrivialOverInterval (fun _ : Fin 1 => X.space) (CylinderSanity.onOne g) :=
  Iff.rfl

/-- The coordinate of the line, read in `(-1, 1)`, composed with a function. -/
def lineFun (u : C(ℝ, ℝ)) : C(BManifold.Points (manifold (Conical.euclidean 1)), ℝ) :=
  onPoints (CylinderSanity.lineFun u)

/-- A function of the line with values in the open interval is a collar-gluing exactly when it is a
diffeomorphism with the interval, of either orientation. -/
theorem isCollarGluing_lineFun_iff (u : C(ℝ, ℝ)) :
    BManifold.IsCollarGluing (manifold (Conical.euclidean 1)) (lineFun u) ↔
      Function.Bijective u ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧ ∀ t, deriv u t ≠ 0 :=
  CylinderSanity.isTrivialOverInterval_lineFun_iff u

/-- Example: the coordinate of the line is a collar-gluing, with the point as level set. -/
theorem isCollarGluing_line :
    BManifold.IsCollarGluing (manifold (Conical.euclidean 1)) (lineFun (ContinuousMap.id ℝ)) :=
  CylinderSanity.isTrivialOverInterval_line

/-- Example: the constant function at one is a collar-gluing of every manifold, one piece being
everything and the collar being empty. -/
theorem isCollarGluing_one (X : SnglrInfty) :
    BManifold.IsCollarGluing (manifold X) (ContinuousMap.const _ 1) :=
  (isCollarGluing_iff (ContinuousMap.const _ 1)).2
    (CylinderSanity.isTrivialOverInterval_of_empty fun _ => Or.inr rfl)

/-- Non-example: the constant function at zero, whose collar would be all of the manifold. -/
theorem not_isCollarGluing_zero :
    ¬ BManifold.IsCollarGluing (manifold (Conical.euclidean 1)) (ContinuousMap.const _ 0) :=
  fun h => ((CylinderSanity.isTrivialOverInterval_zero_iff _).1
    ((isCollarGluing_iff (X := Conical.euclidean 1) 0).1 h)).false (0 : EuclideanSpace ℝ (Fin 1))

/-- Non-example: a value outside `[-1, 1]`. -/
theorem not_isCollarGluing_two :
    ¬ BManifold.IsCollarGluing (manifold (Conical.euclidean 1)) (ContinuousMap.const _ 2) :=
  fun h => CylinderSanity.not_isTrivialOverInterval_two (0 : EuclideanSpace ℝ (Fin 1))
    ((isCollarGluing_iff (X := Conical.euclidean 1) (ContinuousMap.const _ 2)).1 h)

/-- Non-example: the cubed coordinate, which is no submersion at the origin. -/
theorem not_isCollarGluing_cube :
    ¬ BManifold.IsCollarGluing (manifold (Conical.euclidean 1))
      (lineFun ⟨fun t => t ^ 3, continuous_pow 3⟩) :=
  CylinderSanity.not_isTrivialOverInterval_cube

/-- The constant functions that are collar-gluings of the line are those at the two ends: at a value
between them the collar would be the line, over one point of the interval. -/
theorem isCollarGluing_const_iff (c : ℝ) :
    BManifold.IsCollarGluing (manifold (Conical.euclidean 1)) (ContinuousMap.const _ c) ↔
      c = -1 ∨ c = 1 := by
  refine Iff.trans (isCollarGluing_iff (X := Conical.euclidean 1) (ContinuousMap.const _ c))
    ⟨fun h => ?_, fun h => CylinderSanity.isTrivialOverInterval_of_empty fun _ => h⟩
  by_contra hc
  have hc' := not_or.1 hc
  have h₁ : c ∈ Set.Icc (-1 : ℝ) 1 := h.1 ⟨0, (0 : EuclideanSpace ℝ (Fin 1))⟩
  have h₂ : c ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne h₁.1 (Ne.symm hc'.1), lt_of_le_of_ne h₁.2 hc'.2⟩
  have h₃ := CylinderSanity.Ioo_subset_range h (x := (0 : EuclideanSpace ℝ (Fin 1))) h₂
  obtain ⟨a, ha₁, ha₂⟩ := exists_between h₂.2
  obtain ⟨_, hx⟩ := h₃ ⟨h₂.1.trans ha₁, ha₂⟩
  exact ha₁.ne hx

section AnyBasics

variable {B : CategoryOfBasics} {C : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (BManifold.mfldTensor.proj B C) : SSet.{1}) _⦋0⦌} {f : C(BManifold.Points M, ℝ)}

/-- A function with values `-1` and `1` only is a collar-gluing, with empty collar. -/
theorem isCollarGluing_of_eq_or_eq (hf : ∀ p, f p = -1 ∨ f p = 1) :
    BManifold.IsCollarGluing M f :=
  letI := BManifold.uniqueMember M
  (CylinderSanity.isTrivialOverInterval_iff_onOne _ f).2
    (CylinderSanity.isTrivialOverInterval_of_empty fun _ => hf _)

/-- The two pieces of a collar-gluing may change places. -/
theorem isCollarGluing_neg (h : BManifold.IsCollarGluing M f) : BManifold.IsCollarGluing M (-f) :=
  letI := BManifold.uniqueMember M
  (CylinderSanity.isTrivialOverInterval_iff_onOne _ (-f)).2
    (CylinderSanity.isTrivialOverInterval_neg
      ((CylinderSanity.isTrivialOverInterval_iff_onOne _ f).1 h))

/-- The collar is the product of the interval with the level set at zero. -/
theorem exists_homeomorph_of_isCollarGluing (h : BManifold.IsCollarGluing M f) :
    ∃ e : f ⁻¹' Set.Ioo (-1 : ℝ) 1 ≃ₜ Set.Ioo (-1 : ℝ) 1 × f ⁻¹' {0},
      ∀ p, ((e p).1 : ℝ) = f p.1 := by
  let := BManifold.uniqueMember M
  obtain ⟨e, he⟩ := CylinderSanity.exists_homeomorph_of_isTrivialOverInterval
    ((CylinderSanity.isTrivialOverInterval_iff_onOne _ f).1 h)
  have hs : Function.Surjective (Sigma.mk (β := fun i : Fin (BManifold.familyOf M.1).card =>
      ((BManifold.familyOf M.1).mem i).space.carrier) default) := by
    rintro ⟨i, x⟩
    obtain rfl := Unique.eq_default i
    exact ⟨x, rfl⟩
  let u := IsOpenEmbedding.sigmaMk.toHomeomorphOfSurjective hs
  let v : (f.comp (ContinuousMap.sigmaMk default)) ⁻¹' Set.Ioo (-1 : ℝ) 1 ≃ₜ
      f ⁻¹' Set.Ioo (-1 : ℝ) 1 := u.subtype fun _ => Iff.rfl
  refine ⟨(v.symm.trans e).trans ((Homeomorph.refl _).prodCongr (u.subtype fun _ => Iff.rfl)),
    fun p => ?_⟩
  obtain ⟨q, rfl⟩ := v.surjective p
  refine Eq.trans ?_ (he q)
  exact congrArg (fun x => ((e x).1 : ℝ)) (v.symm_apply_apply q)

end AnyBasics

section Union

variable (X : Bool → SnglrInfty)

/-- The disjoint union of two singular manifolds. -/
def union : SnglrInfty :=
  ConicallySmoothStratifiedSpace.disjointUnion fun b => (X b).space

/-- The function on a disjoint union that is `-1` on one part and `1` on the other. -/
def side : C((union X).space.carrier, ℝ) :=
  ContinuousMap.sigma (X := fun b => (X b).space.carrier)
    fun b => ContinuousMap.const _ (cond b 1 (-1))

/-- Example: the disjoint union of two manifolds is glued from them along the empty collar. -/
theorem isCollarGluing_union :
    BManifold.IsCollarGluing (manifold (union X)) (onPoints (side X)) := by
  refine isCollarGluing_of_eq_or_eq ?_
  rintro ⟨_, b, x⟩
  cases b
  exacts [Or.inl rfl, Or.inr rfl]

end Union

section Product

variable (X₀ : SnglrInfty) [ParacompactSpace (ℝ × X₀.space.carrier)]

/-- The product of a singular manifold with the line. -/
def lineTimes : SnglrInfty :=
  FurtherTheory.lineProduct X₀.space

/-- The coordinate of the line, cut off at `-1` and `1`. -/
def clamp : C((lineTimes X₀).space.carrier, ℝ) :=
  ⟨fun z : ℝ × X₀.space.carrier => max (-1) (min z.1 1), by fun_prop⟩

/-- Example: the product of the line with any singular manifold, which is the level set. -/
theorem isCollarGluing_clamp :
    BManifold.IsCollarGluing (manifold (lineTimes X₀)) (onPoints (clamp X₀)) :=
  (isCollarGluing_iff (clamp X₀)).2 (CylinderSanity.isTrivialOverInterval_clamp X₀.space)

end Product

/-! ### The space of a manifold -/

/-- A homology theory is symmetric monoidal, excisive and continuous, and every such functor is
one. -/
theorem exists_homologyTheory_iff {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q] (F : BManifold.mfldTensor B C ⟶ V) :
    (∃ H, BManifold.HomologyTheory.toHom (B := B) q H = F) ↔
      IsSymMonFunctor (BManifold.mfldTensor.proj B C) q F ∧
        BManifold.IsExcisive B q F ∧ BManifold.IsContinuous B q F := by
  refine ⟨fun ⟨H, hH⟩ => ?_, fun h => ?_⟩
  · subst hH
    have h := (vertex_mem_fullSubcomplex_iff _).1 H.2
    exact ⟨h.1.1, h.1, h.2⟩
  · let A : (FunTensor (BManifold.mfldTensor.proj B C) q : SSet.{1}) _⦋0⦌ :=
      ⟨homVertexEquiv _ V F, (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 h.1⟩
    refine ⟨⟨A, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, Equiv.symm_apply_apply _ _⟩
    change BManifold.IsExcisive B q ((homVertexEquiv _ V).symm (homVertexEquiv _ V F)) ∧
      BManifold.IsContinuous B q ((homVertexEquiv _ V).symm (homVertexEquiv _ V F))
    rw [Equiv.symm_apply_apply]
    exact h.2

/-- An excisive functor is symmetric monoidal: where the members of one family of `B`-manifolds
cover those of another, as for the disjoint union of any finite number, the values on the second are
the tensor products of those on the first. -/
theorem isCoCartesianEdge_of_isExcisive {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} [BManifold.IsManifoldProperty C] {V : SSet.{1}}
    {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : BManifold.mfldTensor B C ⟶ V}
    (h : BManifold.IsExcisive B q F) (e : (BManifold.mfldTensor B C) _⦋1⦌)
    (he : SnglrFam.IsExhaustive (BManifold.edgeHom e.base)) : IsCoCartesianEdge q (F.app _ e) :=
  h.1.2 _ (BManifold.isCoCartesianEdge_of_isExhaustive e he)

/-- The functor that sends a `B`-manifold to the singular simplicial set of its space, with values
in the `∞`-category of spaces under disjoint union, satisfies excision for every category of basics:
the space of a collar-gluing is the homotopy pushout of those of the two pieces along that of the
collar. -/
theorem isExcisive_space (B : CategoryOfBasics) :
    BManifold.IsExcisive B (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0})
      (FurtherNotions.UnderlyingSpaces.ofMfld B) :=
  FurtherNotions.UnderlyingSpaces.isExcisive_ofMfld B

/-- It is continuous: the space of a sequential union is the homotopy colimit of those of the
stages. -/
theorem isContinuous_space (B : CategoryOfBasics) :
    BManifold.IsContinuous B (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0})
      (FurtherNotions.UnderlyingSpaces.ofMfld B) :=
  FurtherNotions.UnderlyingSpaces.isContinuous_ofMfld B

/-- Example: the space of a manifold is a homology theory, on all manifolds and on the second
countable ones. -/
theorem exists_homologyTheory_space (B : CategoryOfBasics)
    (C : ∀ (X : Type) [TopologicalSpace X], Prop) [BManifold.IsManifoldProperty C] :
    ∃ H, BManifold.HomologyTheory.toHom (B := B)
        (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0}) H =
      FurtherNotions.UnderlyingSpaces.ofMfld B C :=
  (exists_homologyTheory_iff _).2 ⟨FurtherNotions.UnderlyingSpaces.isSymMonFunctor_ofMfld B C,
    FurtherNotions.UnderlyingSpaces.isExcisive_ofMfld B C,
    FurtherNotions.UnderlyingSpaces.isContinuous_ofMfld B C⟩

/-- Example: there is a homology theory whose value on every manifold is the singular simplicial set
of its space. -/
theorem exists_homologyTheory_singular :
    ∃ H, ∀ X : SnglrInfty,
      (BManifold.HomologyTheory.toHom (B := allBasics)
        (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0}) H).app _ (manifold X).1 =
          CoherentNerve.vertexOf (FurtherNotions.ObjectFam.single.obj
            (FurtherNotions.singularKan.obj (TopCat.of X.space.carrier))) := by
  obtain ⟨H, hH⟩ := exists_homologyTheory_space allBasics ⊤
  exact ⟨H, fun X => hH ▸
    ChainFactorization.eq_vertexOf (C := FurtherNotions.ObjectFam InfinityCat.Kan.{0}) _⟩

/-! ### Ordinary homology -/

/-- The functor that sends a `B`-manifold to the formal sums of its singular simplices, a Kan
complex whose homotopy groups are the integral homology groups of the manifold, with values in the
`∞`-category of `∞`-categories under product, satisfies excision for every category of basics. This
is excision for ordinary homology. -/
theorem isExcisive_chains (B : CategoryOfBasics) :
    BManifold.IsExcisive B CatInftyTimes.proj.{0} (FurtherNotions.FormalSums.chains B) :=
  FurtherNotions.FormalSums.isExcisive_chains B

/-- It is continuous. -/
theorem isContinuous_chains (B : CategoryOfBasics) :
    BManifold.IsContinuous B CatInftyTimes.proj.{0} (FurtherNotions.FormalSums.chains B) :=
  FurtherNotions.FormalSums.isContinuous_chains B

/-- Example: ordinary homology is a homology theory. -/
theorem exists_homologyTheory_chains (B : CategoryOfBasics) :
    ∃ H, BManifold.HomologyTheory.toHom (B := B) CatInftyTimes.proj.{0} H =
      FurtherNotions.FormalSums.chains B :=
  (exists_homologyTheory_iff _).2 ⟨FurtherNotions.FormalSums.isSymMonFunctor_chains B,
    isExcisive_chains B, isContinuous_chains B⟩

/-- Example: there is a homology theory whose value on every manifold is the free simplicial abelian
group on the singular simplices of its space. -/
theorem exists_homologyTheory_free :
    ∃ H, ∀ X : SnglrInfty, ∃ C : CatObj.{0},
      (BManifold.HomologyTheory.toHom (B := allBasics) CatInftyTimes.proj.{0} H).app _
          (manifold X).1 = CoherentNerve.vertexOf (C := CatFamily) ⟨1, fun _ => C⟩ ∧
        Nonempty (C.carrier ≅ TopCat.toSSet.obj (TopCat.of X.space.carrier) ⋙
          AddCommGrpCat.free ⋙ forget AddCommGrpCat) := by
  obtain ⟨H, hH⟩ := exists_homologyTheory_chains allBasics
  exact ⟨H, fun X => ⟨FurtherNotions.FormalSums.sums
      (FurtherNotions.singularKan.obj (TopCat.of X.space.carrier)),
    hH ▸ ChainFactorization.eq_vertexOf (C := CatFamily) _,
    ⟨Functor.isoWhiskerLeft _ FurtherNotions.formalSumsIso⟩⟩⟩

/-! ### Truth values: properties of manifolds inherited by open submanifolds -/

/-- A property of singular manifolds that holds of a target once it holds of a source, as a
functor to families of truth values. -/
def propFunctor (P : SnglrInfty → Prop) (hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y) :
    SnglrFam ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => P (X.mem i)
  map f := ⟨f.index, fun a b h => hP (f.map a b h)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

variable (P : SnglrInfty → Prop) (hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y)

theorem isConstantOnEdges_propFunctor :
    CoherentNerve.IsConstantOnEdges (propFunctor P hP) :=
  fun _ _ _ => Subtype.ext rfl

/-- The property on families of singular manifolds. -/
def propNerve : snglrTensorNerve ⟶ nerve PropFam.{1} where
  app d := TypeCat.ofHom fun S =>
    CoherentNerve.toNerveApp (isConstantOnEdges_propFunctor P hP) d.unop.len S
  naturality _ _ θ := by
    ext S
    exact CoherentNerve.toNerveApp_naturality (isConstantOnEdges_propFunctor P hP) θ.unop S

/-- The property on families of manifolds for all basics. -/
def propMap : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1} :=
  BManifold.alongMembers.toBase _ _ _ ≫ propNerve P hP

theorem propMap_proj : propMap P hP ≫ PropFam.proj = BManifold.mfldTensor.proj allBasics ⊤ :=
  rfl

theorem propMap_vertex {F : SnglrFam} {x : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌}
    (hx : x.base = famVertex F) :
    (nerveEquiv ((propMap P hP).app _ x)).any ↔ ∃ i, P (F.mem i) := by
  change (nerveEquiv (CoherentNerve.toNerveApp (isConstantOnEdges_propFunctor P hP) 0 x.base)).any
    ↔ _
  rw [hx]
  refine iff_of_eq (congrArg (fun S : (nerve PropFam.{1}) _⦋0⦌ => (nerveEquiv S).any)
    (a₂ := ComposableArrows.mk₀ ((propFunctor P hP).obj F)) ?_)
  exact (CoherentNerve.toNerveApp_ofOrderFunctor _ 0 _).trans (ComposableArrows.ext₀ rfl)

/-- The property on manifolds. -/
def propUnderlying :
    (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) ⟶
      (underlying PropFam.proj.{1} : SSet.{1}) :=
  Subcomplex.lift ((underlying _).ι ≫ propMap P hP) (by
    rintro d _ ⟨y, rfl⟩
    exact y.2)

theorem val_manifold (X : SnglrInfty) :
    PropFam.val ((propUnderlying P hP).app _ (manifold X)) ↔ P X :=
  (propMap_vertex P hP (rfl : (manifold X).1.base = famVertex _)).trans
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The property on disks. -/
def propAlgebra : (BManifold.Disk allBasics ⊤ : SSet.{1}) ⟶ nerve PropFam.{1} :=
  (BManifold.Disk allBasics ⊤).ι ≫ propMap P hP

variable {P hP}

/-- The diagram on the disks over a manifold. -/
def diagram (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌) :
    (BManifold.diskSlice M : SSet.{1}) ⟶ (underlying PropFam.proj.{1} : SSet.{1}) :=
  (BManifold.diskSlice M).ι ≫ altSliceOver.forget _ ≫ propUnderlying P hP

theorem diagram_ι (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌) :
    diagram (P := P) (hP := hP) M ≫ (underlying PropFam.proj.{1}).ι =
      (BManifold.Disk allBasics ⊤).fromPreimage _ ≫ propAlgebra P hP :=
  rfl

/-- A cocone with the legs that `F` gives starts at the diagram. -/
theorem eq_diagram {M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌}
    {c : (BManifold.diskSlice M : SSet.{1}) ⊗ Δ[1] ⟶ (underlying PropFam.proj.{1} : SSet.{1})}
    (hc : c ≫ (underlying PropFam.proj.{1}).ι = ((BManifold.diskSlice M).ι ▷ Δ[1]) ≫
      altSliceOver.cocone M ≫ (underlying (BManifold.mfldTensor.proj allBasics ⊤)).ι ≫
        propMap P hP) :
    ι₀ ≫ c = diagram (P := P) (hP := hP) M := by
  refine (cancel_mono (underlying PropFam.proj.{1}).ι).1 ?_
  rw [Category.assoc, hc, ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
  rfl

/-- For truth values factorization homology is the disjunction over the disks over the
manifold. -/
theorem isDiskColimit_iff (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
    (x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌) :
    BManifold.IsDiskColimit M PropFam.proj (propAlgebra P hP) x ↔
      (PropFam.val x ↔ ∃ s, PropFam.val ((diagram (P := P) (hP := hP) M).app _ s)) := by
  rw [← PropFam.exists_isColimitCocone_iff]
  exact exists_congr fun h => and_congr_left' ⟨fun he =>
    (cancel_mono (underlying PropFam.proj.{1}).ι).1
      (((Category.assoc _ _ _).trans he).trans (diagram_ι M).symm),
    fun he => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans (diagram_ι M))⟩

/-- What holds of a disk over a manifold holds of the manifold. -/
theorem val_of_over (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
    (s : (BManifold.diskSlice M : SSet.{1}) _⦋0⦌) :
    PropFam.val ((diagram (P := P) (hP := hP) M).app _ s) →
      PropFam.val ((propUnderlying P hP).app _ M) := by
  obtain ⟨hε, hs⟩ := altSliceOver.exists_eq_coneVertex M s.1
  have hs' := (congrArg ((altSliceOver.forget _).app (op ⦋0⦌)) hs).trans
    (altSliceOver.forget_app_coneVertex M _ hε)
  intro hd
  have hd' : PropFam.val ((propUnderlying P hP).app _ ((altSliceOver.forget _).app _ s.1)) := hd
  rw [hs', SSet.δ_naturality_apply] at hd'
  have h := PropFam.val_mono _ hd'
  rw [← SSet.δ_naturality_apply, hε] at h
  exact h

/-- An object over itself. -/
theorem exists_self (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
    (hM : M.1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) :
    ∃ s : (BManifold.diskSlice M : SSet.{1}) _⦋0⦌,
      (altSliceOver.forget _).app _ s.1 = M := by
  let S := (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1})
  have h₁ := SSet.δ_comp_σ_self_apply (S := S) (i := (0 : Fin 1)) M
  have h₂ := SSet.δ_comp_σ_succ_apply (S := S) (i := (0 : Fin 1)) M
  have hs := altSliceOver.forget_app_coneVertex M (S.σ 0 M) h₁
  exact ⟨⟨altSliceOver.coneVertex M (S.σ 0 M) h₁,
    show ((altSliceOver.forget _).app _ (altSliceOver.coneVertex M (S.σ 0 M) h₁)).1 ∈
      (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) by rw [hs.trans h₂]; exact hM⟩, hs.trans h₂⟩

/-- An object of truth values with given value. -/
theorem exists_value (p : Prop) :
    ∃ x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌, PropFam.val x ↔ p :=
  let ⟨f, hf⟩ := PropFam.isThin.{1}.2.2.2 Δ[0] (fun _ => p) (fun _ => trivial) fun _ h => h
  ⟨f.app _ (SSet.stdSimplex.objEquiv.symm (𝟙 _)), hf _⟩

/-- The factorization homology of a disk is the value on it. -/
theorem isDiskColimit_disk
    (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
    (hM : M.1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) :
    BManifold.IsDiskColimit M PropFam.proj (propAlgebra P hP)
      ((propUnderlying P hP).app _ M) := by
  rw [isDiskColimit_iff]
  refine ⟨fun h => ?_, fun ⟨s, hs⟩ => val_of_over M s hs⟩
  obtain ⟨s, hs⟩ := exists_self M hM
  exact ⟨s, (congrArg (fun w => PropFam.val ((propUnderlying P hP).app _ w)) hs).mpr h⟩

/-- In every target the factorization homology of a disk with coefficients in an algebra is the
value of the algebra on the disk, and everything equivalent to that value. -/
theorem exists_isDiskColimit_disk_iff {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q] (A : (BManifold.AlgDisk B q C).obj _⦋0⦌)
    {M : (underlying (BManifold.mfldTensor.proj B C) : SSet.{1}) _⦋0⦌}
    (hM : M.1 ∈ (BManifold.Disk B C).obj (op ⦋0⦌)) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = (BManifold.AlgDisk.toHom q A).app _ ⟨M.1, hM⟩ ∧
      ∀ y, BManifold.IsDiskColimit M q (BManifold.AlgDisk.toHom q A) y ↔
        ∃ e : Edge x y, IsInvertibleEdge e := by
  have hA : IsSymMonFunctor (BManifold.Disk.proj B C) q (BManifold.AlgDisk.toHom q A) := by
    refine (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).1 ?_
    rw [BManifold.AlgDisk.toHom, Equiv.apply_symm_apply]
    exact A.2
  obtain ⟨x, hx, h⟩ := FurtherNotions.exists_isDiskColimit_of_mem hA.1 hM
  exact ⟨x, hx, FurtherNotions.isDiskColimit_iff_of_isDiskColimit h⟩

/-- Being nonempty. -/
def Inhab (X : SnglrInfty) : Prop :=
  Nonempty X.space.carrier

theorem inhab_mono {X Y : SnglrInfty} (f : X ⟶ Y) : Inhab X → Inhab Y :=
  fun ⟨x⟩ => ⟨f.1 ((0 : Fin 0 → ℝ), x)⟩

/-- The nonemptiness of the line is its factorization homology, and falsity is not. -/
theorem isDiskColimit_line :
    (∀ x, PropFam.val x →
      BManifold.IsDiskColimit (manifold (Conical.euclidean 1)) PropFam.proj
        (propAlgebra Inhab inhab_mono) x) ∧
    ∀ x, ¬ PropFam.val x →
      ¬ BManifold.IsDiskColimit (manifold (Conical.euclidean 1)) PropFam.proj
        (propAlgebra Inhab inhab_mono) x := by
  have hd : (manifold (Conical.euclidean 1)).1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) :=
    disk_basics_line_naturals.2.1 _ rfl
  have h := (isDiskColimit_iff _ _).1 (isDiskColimit_disk (P := Inhab) (hP := inhab_mono) _ hd)
  have hv := h.1 ((val_manifold Inhab inhab_mono _).2 ⟨(0 : EuclideanSpace ℝ (Fin 1))⟩)
  exact ⟨fun x hx => (isDiskColimit_iff _ x).2 ⟨fun _ => hv, fun _ => hx⟩,
    fun x hx h' => hx (((isDiskColimit_iff _ x).1 h').2 hv)⟩

/-- Over an empty manifold truth is no factorization homology of nonemptiness, although a
cocone ends there. -/
theorem not_isDiskColimit_nothing {x : (underlying PropFam.proj.{1} : SSet.{1}) _⦋0⦌}
    (hx : PropFam.val x) :
    ¬ BManifold.IsDiskColimit (manifold nothing) PropFam.proj
      (propAlgebra Inhab inhab_mono) x := by
  intro h
  obtain ⟨s, hs⟩ := ((isDiskColimit_iff _ _).1 h).1 hx
  obtain ⟨a⟩ := (val_manifold Inhab inhab_mono _).1 (val_of_over _ s hs)
  exact isEmptyElim (α := nothing.space.carrier) a

/-- An embedding as an open embedding of spaces. -/
theorem isOpenEmbedding_hom {X Y : SnglrInfty} (f : X ⟶ Y) :
    IsOpenEmbedding fun x : X.space.carrier => f.1 ((0 : Fin 0 → ℝ), x) :=
  IsOpenEmbeddingFamily.isOpenEmbedding (E := Fin 0 → ℝ) f.2 0

theorem isOpen_singleton_map_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {e : Y → Z}
    (he : IsOpenEmbedding e) {y : Y} : IsOpen {e y} ↔ IsOpen {y} := by
  rw [he.isOpen_iff_image_isOpen, Set.image_singleton]

/-- Having infinitely many isolated points. -/
def ManyIsolated (X : SnglrInfty) : Prop :=
  {x | IsOpen ({x} : Set X.space.carrier)}.Infinite

theorem manyIsolated_mono {X Y : SnglrInfty} (f : X ⟶ Y) (h : ManyIsolated X) :
    ManyIsolated Y := by
  have he := isOpenEmbedding_hom f
  refine (h.image he.injective.injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (isOpen_singleton_map_iff he).2 hx

/-- A disk has only finitely many isolated points, one at most on each basic. -/
theorem not_manyIsolated_of_isDisk {M : BManifold allBasics}
    (hM : M ∈ BManifold.IsDisk allBasics) :
    {x | IsOpen ({x} : Set M.space.carrier)}.Finite := by
  classical
  obtain ⟨ι, hι, U, f, hU, -, hcov⟩ := hM
  refine (Set.finite_iUnion fun i => (Set.Subsingleton.finite (s := Set.range (f i).1 ∩
    {x | IsOpen ({x} : Set M.space.carrier)}) ?_)).subset fun x hx => ?_
  · rintro a ⟨⟨u, rfl⟩, ha⟩ b ⟨⟨v, rfl⟩, -⟩
    by_contra hne
    let S : Set (U i).toSpace.carrier := (f i).1 ⁻¹' {(f i).1 u}
    have hc : Continuous S.boolIndicator := (continuous_boolIndicator_iff_isClopen S).2
      ⟨isClosed_singleton.preimage (f i).2.1.2.1.continuous,
        ha.preimage (f i).2.1.2.1.continuous⟩
    have h := Conical.range_subsingleton_of_isBasic (hU i) hc (Set.mem_range_self u)
      (Set.mem_range_self v)
    rw [(Set.mem_iff_boolIndicator S u).1 rfl] at h
    exact hne ((Set.mem_iff_boolIndicator S v).2 h.symm : v ∈ S).symm
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨i, hi, hx⟩

/-- No disk over a manifold has infinitely many isolated points. -/
theorem not_val_manyIsolated
    (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
    (s : (BManifold.diskSlice M : SSet.{1}) _⦋0⦌) :
    ¬ PropFam.val ((diagram (P := ManyIsolated) (hP := manyIsolated_mono) M).app _ s) := by
  intro h
  let D := ((altSliceOver.forget _).app _ s.1).1
  obtain ⟨F, hF⟩ := exists_eq_famVertex D.base
  obtain ⟨i, hi⟩ := (propMap_vertex ManyIsolated manyIsolated_mono hF).1 h
  obtain ⟨N, hN, hs⟩ := (mem_disk_allBasics hF).1 s.2 i
  have hfin := not_manyIsolated_of_isDisk hN
  rw [hs] at hfin
  exact hi hfin

/-- Having infinitely many isolated points is no left Kan extension from disks: no disk over
the natural numbers has it. -/
theorem not_isLeftKanExtendedFromDisks_manyIsolated :
    ¬ BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj
      (propMap ManyIsolated manyIsolated_mono) := by
  rintro ⟨-, h⟩
  obtain ⟨c, x, hc, hx, hcol⟩ := h (manifold Conical.naturals)
  have hx' : x = (propUnderlying ManyIsolated manyIsolated_mono).app _
      (manifold Conical.naturals) :=
    Subtype.ext hx
  have hnat : ManyIsolated Conical.naturals :=
    (Set.infinite_univ (α := ℕ)).mono fun n _ => isOpen_discrete (α := ℕ) {n}
  obtain ⟨k, hk⟩ := ((PropFam.isColimitCocone_iff c x).1 hcol).2
    (hx' ▸ (val_manifold _ _ _).2 hnat)
  refine not_val_manyIsolated _ k ?_
  have e : ι₀ ≫ c = diagram (P := ManyIsolated) (hP := manyIsolated_mono) _ :=
    eq_diagram hc
  exact (ConcreteCategory.congr_hom (congr_app e (op ⦋0⦌)) k) ▸ hk

/-- A morphism of manifolds as an edge of the `∞`-category of manifolds. -/
theorem exists_edge {X Y : SnglrInfty} (f : X ⟶ Y) :
    ∃ e : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋1⦌,
      (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 1 e = manifold X ∧
      (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 0 e = manifold Y := by
  let b := BManifold.toFamilies allBasics
  let g : SnglrFam.single X ⟶ SnglrFam.single Y :=
    ⟨⟨some, fun _ _ _ => f⟩, fun i i' _ _ _ hne _ =>
      absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩
  obtain ⟨e, he⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 (famEdge g)
  have hmem : (BManifold.mfldTensor.proj allBasics ⊤).app _ e ∈
      (Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj (op ⦋1⦌) := by
    change snglrTensorNerve.proj.app _ (b.app _ e) ∈ _
    rw [he, proj_famEdge]
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine ⟨⟨e, hmem⟩, Subtype.ext ((mfldTensor_allBasics (op ⦋0⦌)).1 ?_),
    Subtype.ext ((mfldTensor_allBasics (op ⦋0⦌)).1 ?_)⟩
  · exact (SSet.δ_naturality_apply b 1 e).trans ((congrArg _ he).trans (δ_famEdge g).1)
  · exact (SSet.δ_naturality_apply b 0 e).trans ((congrArg _ he).trans (δ_famEdge g).2)

/-- A Euclidean space is a disk. -/
theorem euclidean_mem_disk (n : ℕ) :
    (manifold (Conical.euclidean n)).1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) :=
  disk_basics_line_naturals.1 (SnglrFam.single (Conical.euclidean n)) _ rfl fun _ =>
    let ⟨φ, hφ, _, _, h⟩ := Conical.exists_chart_euclidean n; ⟨φ, hφ, h⟩

/-- A manifold with one member is the object on that member. -/
theorem exists_eq_manifold
    (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌) :
    ∃ X : SnglrInfty, M = manifold X := by
  obtain ⟨⟨n, mem⟩, hF⟩ := exists_eq_famVertex M.1.base
  have h := (proj_eq_pt hF).symm.trans ((InfinityCat.vertex_mem_fibre_iff _ _ _).1 M.2)
  have hn : n = 1 := congrArg (fun S : ComposableArrows FinPtd.{1} 0 => (S.obj 0).card) h
  subst hn
  refine ⟨mem 0, Subtype.ext ((mfldTensor_allBasics (op ⦋0⦌)).1 (hF.trans ?_))⟩
  exact congrArg famVertex (congrArg (Sigma.mk 1) (funext fun i => by
    rw [Subsingleton.elim i 0]))

/-- Nonemptiness is the left Kan extension of its restriction to disks: in every nonempty
manifold a Euclidean space embeds. -/
theorem isLeftKanExtendedFromDisks_inhab :
    BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj
      (propMap Inhab inhab_mono) := by
  refine ⟨propMap_proj _ _, fun M => ?_⟩
  let u := underlying (BManifold.mfldTensor.proj allBasics ⊤)
  refine ⟨((BManifold.diskSlice M).ι ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      propUnderlying Inhab inhab_mono, (propUnderlying Inhab inhab_mono).app _ M, rfl, rfl, ?_⟩
  refine (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  · obtain ⟨X, rfl⟩ := exists_eq_manifold M
    obtain ⟨x⟩ := (val_manifold Inhab inhab_mono X).1 hv
    obtain ⟨n, ⟨f⟩⟩ := exists_euclidean_hom X x
    obtain ⟨e, h₁, h₀⟩ := exists_edge f
    have hs := (altSliceOver.forget_app_coneVertex (manifold X) e h₀).trans h₁
    refine ⟨⟨altSliceOver.coneVertex (manifold X) e h₀,
      show ((altSliceOver.forget _).app _ (altSliceOver.coneVertex (manifold X) e h₀)).1 ∈
        (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) by rw [hs]; exact euclidean_mem_disk n⟩, ?_⟩
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    change PropFam.val ((propUnderlying Inhab inhab_mono).app _
      ((altSliceOver.forget _).app _ (altSliceOver.coneVertex (manifold X) e h₀)))
    rw [hs]
    exact (val_manifold Inhab inhab_mono _).2 ⟨(0 : EuclideanSpace ℝ (Fin n))⟩

/-- At every manifold a left Kan extension from disks takes as value the factorization homology of
its restriction to disks. -/
theorem isDiskColimit_of_isLeftKanExtendedFromDisks {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q]
    {F : BManifold.mfldTensor B C ⟶ V}
    (hF : BManifold.IsLeftKanExtendedFromDisks B q F)
    (M : (underlying (BManifold.mfldTensor.proj B C) : SSet.{1}) _⦋0⦌) :
    ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
      x.1 = F.app _ M.1 ∧ BManifold.IsDiskColimit M q ((BManifold.Disk B C).ι ≫ F) x := by
  obtain ⟨h, x, hh, hx, hcol⟩ := hF.2 M
  refine ⟨x, hx, h, ?_, hcol⟩
  rw [hh, ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
  rfl

/-- A left Kan extension from disks is determined up to equivalence by its restriction: in any
target two that agree on disks have equivalent values at every manifold. -/
theorem exists_equivalence_of_isLeftKanExtendedFromDisks {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q]
    {F F' : BManifold.mfldTensor B C ⟶ V}
    (hF : BManifold.IsLeftKanExtendedFromDisks B q F)
    (hF' : BManifold.IsLeftKanExtendedFromDisks B q F')
    (he : (BManifold.Disk B C).ι ≫ F = (BManifold.Disk B C).ι ≫ F')
    (M : (underlying (BManifold.mfldTensor.proj B C) : SSet.{1}) _⦋0⦌) :
    ∃ (x y : (underlying q : SSet.{1}) _⦋0⦌), x.1 = F.app _ M.1 ∧ y.1 = F'.app _ M.1 ∧
      ∃ e : Edge x y, IsInvertibleEdge e := by
  obtain ⟨x, hx, h, h₀, hcol⟩ := isDiskColimit_of_isLeftKanExtendedFromDisks hF M
  obtain ⟨y, hy, h', h₀', hcol'⟩ := isDiskColimit_of_isLeftKanExtendedFromDisks hF' M
  exact ⟨x, y, hx, hy, hcol.exists_isInvertibleEdge hcol' ((cancel_mono (underlying q).ι).1
    ((Category.assoc _ _ _).trans ((h₀.trans (congrArg (_ ≫ ·) he)).trans
      (h₀'.symm.trans (Category.assoc _ _ _).symm))))⟩

/-- The left Kan extensions from disks are the maps over pointed finite sets that are, at every
manifold, left Kan extensions of their restrictions to disks. -/
theorem isLeftKanExtendedFromDisks_iff_forall_at {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop}
    {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
    (F : BManifold.mfldTensor B C ⟶ V) :
    BManifold.IsLeftKanExtendedFromDisks B q F ↔ F ≫ q = BManifold.mfldTensor.proj B C ∧
      ∀ M, IsLeftKanExtendedAt q (BManifold.mfldTensor.proj B C) (BManifold.Disk B C) F M :=
  Iff.rfl

/-- In every target the condition is automatic at the disks, as the disks over a disk contract onto
its identity (Lurie, *Higher topos theory*, Remark 4.3.2.3). -/
theorem isLeftKanExtendedFromDisks_iff_forall_notMem {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q]
    (F : BManifold.mfldTensor B C ⟶ V) :
    BManifold.IsLeftKanExtendedFromDisks B q F ↔ F ≫ q = BManifold.mfldTensor.proj B C ∧
      ∀ M, M.1 ∉ (BManifold.Disk B C).obj (op ⦋0⦌) →
        IsLeftKanExtendedAt q (BManifold.mfldTensor.proj B C) (BManifold.Disk B C) F M := by
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  refine (isLeftKanExtendedFromDisks_iff_forall_at F).trans (and_congr_right fun hF =>
    ⟨fun h M _ => h M, fun h M => ?_⟩)
  by_cases hM : M.1 ∈ (BManifold.Disk B C).obj (op ⦋0⦌)
  · exact FurtherTheory.LeftKanExtension.isLeftKanExtendedAt_of_mem
      (fun _ _ hs v => (vertex_mem_fullSubcomplex_iff _).1 (hs v)) hF hM
  · exact h M hM

/-- In every target it is enough to check the condition on representatives of the manifolds up to
equivalence (Lurie, *Higher topos theory*, Lemma 4.3.2.5). -/
theorem isLeftKanExtendedFromDisks_iff_forall_representatives {B : CategoryOfBasics}
    {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
    (F : BManifold.mfldTensor B ⊤ ⟶ V)
    {S : Set ((underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌)}
    (hS : ∀ M, ∃ N ∈ S, ∃ e : Edge N M, IsInvertibleEdge e) :
    BManifold.IsLeftKanExtendedFromDisks B q F ↔ F ≫ q = BManifold.mfldTensor.proj B ⊤ ∧
      ∀ N ∈ S, IsLeftKanExtendedAt q (BManifold.mfldTensor.proj B ⊤) (BManifold.Disk B ⊤) F N := by
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  have := (isSymmetricMonoidal_mfldTensor_disk B).1
  have : Quasicategory (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) :=
    quasicategory_fibre _ (NFin.pt 1)
  refine (isLeftKanExtendedFromDisks_iff_forall_at F).trans (and_congr_right fun hF =>
    ⟨fun h N _ => h N, fun h M => ?_⟩)
  obtain ⟨N, hN, e, he⟩ := hS M
  exact (FurtherTheory.LeftKanExtension.isLeftKanExtendedAt_iff_of_isInvertibleEdge hF he).1
    (h N hN)

/-- For truth values a property is the left Kan extension of its restriction to disks exactly when
each manifold that has it has a disk over it that has it.  At a disk the condition is automatic,
the disk being over itself. -/
theorem isLeftKanExtendedFromDisks_iff :
    BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj (propMap P hP) ↔
      ∀ M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌,
        M.1 ∉ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌) →
          PropFam.val ((propUnderlying P hP).app _ M) →
            ∃ s, PropFam.val ((diagram (P := P) (hP := hP) M).app _ s) := by
  refine ⟨fun h M _ hv => ?_, fun h => ⟨propMap_proj _ _, fun M => ?_⟩⟩
  · obtain ⟨x, hx, hcol⟩ := isDiskColimit_of_isLeftKanExtendedFromDisks h M
    obtain rfl : x = (propUnderlying P hP).app _ M := Subtype.ext hx
    exact ((isDiskColimit_iff M _).1 hcol).1 hv
  · refine ⟨((BManifold.diskSlice M).ι ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ propUnderlying P hP,
      (propUnderlying P hP).app _ M, rfl, rfl,
      (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩⟩
    · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
    · rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
      by_cases hM : M.1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)
      · obtain ⟨s, hs⟩ := exists_self M hM
        exact ⟨s, (congrArg (fun w => PropFam.val ((propUnderlying P hP).app _ w)) hs).mpr hv⟩
      · exact h M hM hv

/-- Two properties that are left Kan extensions from disks and agree on the disks agree on every
manifold. -/
theorem isLeftKanExtendedFromDisks_determined {Q : SnglrInfty → Prop}
    {hQ : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → Q X → Q Y}
    (hP' : BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj (propMap P hP))
    (hQ' : BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj (propMap Q hQ))
    (he : (BManifold.Disk allBasics ⊤).ι ≫ propMap P hP =
      (BManifold.Disk allBasics ⊤).ι ≫ propMap Q hQ)
    (X : SnglrInfty) : P X ↔ Q X := by
  obtain ⟨x, hx, hcol⟩ := isDiskColimit_of_isLeftKanExtendedFromDisks hP' (manifold X)
  obtain ⟨y, hy, hcol'⟩ := isDiskColimit_of_isLeftKanExtendedFromDisks hQ' (manifold X)
  rw [he] at hcol
  obtain rfl : x = (propUnderlying P hP).app _ (manifold X) := Subtype.ext hx
  obtain rfl : y = (propUnderlying Q hQ).app _ (manifold X) := Subtype.ext hy
  rw [← val_manifold P hP X, ← val_manifold Q hQ X]
  exact ((isDiskColimit_iff (P := Q) (hP := hQ) _ _).1 hcol).trans
    ((isDiskColimit_iff (P := Q) (hP := hQ) _ _).1 hcol').symm

/-- Admitting an embedding of a given disk is a left Kan extension from disks, the disk being over
every manifold in which it embeds.  Two points embed in no basic, so basics alone do not do. -/
theorem isLeftKanExtendedFromDisks_embeds (T : SnglrInfty)
    (hT : (manifold T).1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) :
    BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj
      (propMap (fun X => Nonempty (T ⟶ X)) fun f g => ⟨g.some ≫ f⟩) := by
  refine isLeftKanExtendedFromDisks_iff.2 fun M _ hv => ?_
  obtain ⟨X, rfl⟩ := exists_eq_manifold M
  obtain ⟨f⟩ := (val_manifold _ _ X).1 hv
  obtain ⟨e, h₁, h₀⟩ := exists_edge f
  have hs := (altSliceOver.forget_app_coneVertex (manifold X) e h₀).trans h₁
  refine ⟨⟨altSliceOver.coneVertex (manifold X) e h₀,
    (congrArg (fun x : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌ =>
      x.1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)) hs).mpr hT⟩, ?_⟩
  refine (congrArg (fun x => PropFam.val ((propUnderlying (fun X => Nonempty (T ⟶ X))
    fun f g => ⟨g.some ≫ f⟩).app _ x)) hs).mpr ?_
  exact (val_manifold _ _ T).2 ⟨𝟙 T⟩

/-- A constant functor is no left Kan extension from disks: it does not lie over pointed finite
sets. -/
theorem not_isLeftKanExtendedFromDisks_const (x : (nerve PropFam.{1}) _⦋0⦌) :
    ¬ BManifold.IsLeftKanExtendedFromDisks allBasics PropFam.proj
      (SSet.const x : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1}) := by
  rintro ⟨h, -⟩
  have key : ∀ F : SnglrFam, NFin.pt.{1} F.card = PropFam.proj.app _ x := fun F => by
    have h₁ : (BManifold.mfldTensor.proj allBasics ⊤).app _ (family F) = NFin.pt F.card :=
      proj_eq_pt (x := family F) (X := F) rfl
    rw [← h₁, ← h]
    exact congrArg (PropFam.proj.app _) (SSet.const_app_vertex x _)
  have h := (key ⟨0, Fin.elim0⟩).trans (key (SnglrFam.single nothing)).symm
  have h' : 0 = 1 := congrArg (fun S : ComposableArrows FinPtd.{1} 0 => (S.obj 0).card) h
  exact absurd h' Nat.zero_ne_one

/-! ### The maps of a left Kan extension -/

/-- The set of truth values at every manifold.  A morphism of manifolds gives the identity, unless
its target has the property `P` and its source does not: then it sends both values to falsehood. -/
def collapseFunctor (P : SnglrInfty → Prop) (hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y) :
    SnglrFam ⥤ TypeFam where
  obj X := ⟨X.card, fun _ => Prop⟩
  map {X Y} f := ⟨(f.index, fun x => (f.index x.1).map fun j =>
    ⟨j, x.2 ∧ (P (Y.mem j) → P (X.mem x.1))⟩), fun x => by
      rw [Option.map_map]
      exact Option.map_id'⟩
  map_id X := TypeFam.hom_ext rfl (funext fun x => congrArg some (Sigma.ext rfl
    (heq_of_eq (propext ⟨And.left, fun h => ⟨h, id⟩⟩))))
  map_comp {X Y Z} f g := TypeFam.hom_ext rfl (funext fun x => by
    change (Option.bind (f.index x.1) g.index).map _ = Option.bind (Option.map _ (f.index x.1)) _
    cases hj : f.index x.1 with
    | none => rfl
    | some j =>
      change (g.index j).map _ = (g.index j).map _
      cases hk : g.index j with
      | none => rfl
      | some k =>
        refine congrArg some (Sigma.ext rfl (heq_of_eq (propext ?_)))
        have hf := hP (f.map x.1 j hj)
        have hg := hP (g.map j k hk)
        change x.2 ∧ _ ↔ (x.2 ∧ _) ∧ _
        tauto)

theorem isConstantOnEdges_collapseFunctor :
    CoherentNerve.IsConstantOnEdges (collapseFunctor P hP) :=
  fun _ _ _ => rfl

variable (P hP) in
/-- These sets and maps as a map out of manifolds for all basics. -/
def collapseMap : BManifold.mfldTensor allBasics ⊤ ⟶ nerve TypeFam where
  app d := TypeCat.ofHom fun x =>
    CoherentNerve.toNerveApp (isConstantOnEdges_collapseFunctor (hP := hP)) d.unop.len x.base
  naturality _ _ θ := by
    ext x
    exact CoherentNerve.toNerveApp_naturality isConstantOnEdges_collapseFunctor θ.unop x.base

/-- The map of sets that an embedding of manifolds gives. -/
theorem collapseMap_edge {ε : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋1⦌}
    {X Y} {f : FurtherTheory.BManifold.one X ⟶ FurtherTheory.BManifold.one Y}
    (hf : f.index = some) (hε : ε.1.base = famEdge f) :
    TypeFam.underlyingIso.inv.app _ ((underlyingMap (collapseMap P hP) rfl).app _ ε) =
      ComposableArrows.mk₁ (X₀ := Prop) (X₁ := Prop) (↾fun a => a ∧ (P Y → P X)) := by
  refine TypeFam.underlyingIso_inv_app_eq _ _ ?_
  refine (congrArg (CoherentNerve.toNerveApp (isConstantOnEdges_collapseFunctor (hP := hP)) 1)
    hε).trans ((CoherentNerve.toNerveApp_ofNerve_mk₁ _ f).trans ?_)
  have h : (collapseFunctor P hP).map f =
      TypeFam.single.map (↾fun a : Prop => a ∧ (P Y → P X)) :=
    TypeFam.hom_ext hf (funext fun x => congrArg (Option.map _) (congrFun hf x.1))
  exact (congrArg (fun g : TypeFam.single.obj Prop ⟶ TypeFam.single.obj Prop =>
    ComposableArrows.mk₁ g) h).trans (nerveMap_app_mk₁ _ _).symm

/-- With identities as maps the sets are a left Kan extension from disks: the disks over a manifold
are connected, by the empty one. -/
theorem isLeftKanExtendedFromDisks_constant :
    BManifold.IsLeftKanExtendedFromDisks allBasics TypeFam.proj
      (collapseMap (fun _ => False) fun _ h => h) := by
  refine ⟨rfl, fun M => FurtherTheory.BManifold.isLeftKanExtendedAt_of_isIso mfldTensor_allBasics
    TypeFam.underlyingIso (F := collapseMap (fun _ => False) fun _ h => h) rfl (fun ε => ?_) M⟩
  obtain ⟨X, Y, f, hf, hε⟩ := FurtherTheory.BManifold.exists_eq_edge ε.2
  refine (congrArg (fun A : ComposableArrows Type 1 => IsIso A.hom)
    (collapseMap_edge hf hε)).mpr ?_
  refine (congrArg (fun g : Prop ⟶ Prop => IsIso g) (?_ : _ = 𝟙 Prop)).mpr inferInstance
  exact ConcreteCategory.hom_ext _ _ fun a => propext ⟨And.left, fun h => ⟨h, id⟩⟩

/-- The maps to manifolds with infinitely many isolated points do not change the restriction to
disks. -/
theorem collapseMap_disks :
    (BManifold.Disk allBasics ⊤).ι ≫ collapseMap ManyIsolated manyIsolated_mono =
      (BManifold.Disk allBasics ⊤).ι ≫ collapseMap (fun _ => False) fun _ h => h := by
  ext ⟨n⟩ x
  have hd : ∀ (j : Fin (n.len + 1)) k, ¬ ManyIsolated ((x.1.base.obj ⟨⟨j⟩⟩).mem k) := by
    intro j k hk
    obtain ⟨N, hN, hs⟩ := (mem_disk_allBasics (eq_ofNerve_mk₀ _)).1
      ((vertex_mem_fullSubcomplex_iff _).2 (x.2 (SimplexCategory.const ⦋0⦌ n j))) k
    have hfin := not_manyIsolated_of_isDisk hN
    rw [hs] at hfin
    exact hk hfin
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j u => heq_of_eq ?_
  refine TypeFam.hom_ext rfl (funext fun y => congrArg (fun g => Option.map g _)
    (funext fun k => Sigma.ext rfl (heq_of_eq (propext ?_))))
  exact and_congr_right fun _ => ⟨fun _ => id, fun _ h => (hd _ _ h).elim⟩

/-- If the maps to manifolds with infinitely many isolated points collapse, every value is still
the colimit over the disks of the restriction to disks. -/
theorem isDiskColimit_collapse
    (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌) :
    ∃ x : (underlying TypeFam.proj : SSet.{1}) _⦋0⦌,
      x.1 = (collapseMap ManyIsolated manyIsolated_mono).app _ M.1 ∧
        BManifold.IsDiskColimit M TypeFam.proj
          ((BManifold.Disk allBasics ⊤).ι ≫ collapseMap ManyIsolated manyIsolated_mono) x := by
  obtain ⟨x, hx, h⟩ :=
    isDiskColimit_of_isLeftKanExtendedFromDisks isLeftKanExtendedFromDisks_constant M
  exact ⟨x, hx.trans (ComposableArrows.ext₀ rfl), collapseMap_disks ▸ h⟩

/-- But this is no left Kan extension from disks: the maps that the functor assigns to the disks in
the natural numbers do not make its value there a colimit. -/
theorem not_isLeftKanExtendedFromDisks_collapse :
    ¬ BManifold.IsLeftKanExtendedFromDisks allBasics TypeFam.proj
      (collapseMap ManyIsolated manyIsolated_mono) := by
  rintro ⟨hF, h⟩
  have key := IsLeftKanExtendedAt.hom_ext_of_nerve.{0} TypeFam.underlyingIso hF
    (h (manifold Conical.naturals)) (a := Prop) (b := Prop) (f₁ := 𝟙 _) (f₂ := ↾fun _ => False)
    (TypeFam.underlyingIso_inv_app_eq _ _ ?_) ?_
  · exact (congrArg (fun g : Prop ⟶ Prop => g True) key).mp trivial
  · exact (CoherentNerve.toNerveApp_ofOrderFunctor
      (isConstantOnEdges_collapseFunctor (hP := manyIsolated_mono)) 0 _).trans
      (ComposableArrows.ext₀ rfl)
  · intro ε h₀ h₁ c g hg
    obtain ⟨X, Y, f, hf, hε⟩ := FurtherTheory.BManifold.exists_eq_edge ε.2
    have e := (collapseMap_edge hf hε).symm.trans hg
    obtain rfl : Prop = c := congrArg (fun A : ComposableArrows Type 1 => A.left) e
    obtain rfl : (↾fun a : Prop => a ∧ (ManyIsolated Y → ManyIsolated X)) = g :=
      mk₁_injective e
    let b := BManifold.toFamilies allBasics
    have hX : ¬ ManyIsolated X := fun hX => by
      obtain ⟨N, hN, hs⟩ := (mem_disk_allBasics (X := FurtherTheory.BManifold.one X)
        ((SSet.δ_naturality_apply b 1 ε.1).trans ((congrArg _ hε).trans (δ_famEdge f).1))).1 h₁
          (0 : Fin 1)
      have hfin := not_manyIsolated_of_isDisk hN
      rw [hs] at hfin
      exact hX hfin
    have hY : ManyIsolated Y := by
      have e₀ := famVertex_injective ((δ_famEdge f).2.symm.trans ((congrArg _ hε).symm.trans
        ((SSet.δ_naturality_apply b 0 ε.1).symm.trans (congrArg (fun x => x.1.base) h₀))))
      obtain rfl : Y = Conical.naturals := congrFun (eq_of_heq (Sigma.mk.inj_iff.1 e₀).2) 0
      exact (Set.infinite_univ (α := ℕ)).mono fun n _ => isOpen_discrete (α := ℕ) {n}
    exact ConcreteCategory.hom_ext _ _ fun a => propext ⟨fun h => hX (h.2 hY), False.elim⟩

/-! ### Algebras, restriction, homology theories -/

/-- The ends of an edge, as a map out of the interval. -/
theorem edge_app {X : SSet.{1}} (e : X _⦋1⦌) :
    (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = X.δ 1 e ∧
      (SSet.yonedaEquiv.symm e).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = X.δ 0 e := by
  constructor <;>
    exact congrArg (fun a : ⦋0⦌ ⟶ ⦋1⦌ => X.map a.op e) (by ext i; fin_cases i; rfl)

/-- The maps underlying the algebras are the symmetric monoidal functors on disks. -/
theorem exists_toHom_iff {B : CategoryOfBasics} {C : ∀ (X : Type) [TopologicalSpace X], Prop}
    {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]
    (A : (BManifold.Disk B C : SSet.{1}) ⟶ V) :
    (∃ a, BManifold.AlgDisk.toHom (B := B) q a = A) ↔
      IsSymMonFunctor (BManifold.Disk.proj B C) q A := by
  refine ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩
  · subst ha
    refine (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).1 ?_
    rw [BManifold.AlgDisk.toHom, Equiv.apply_symm_apply]
    exact a.2
  · exact ⟨⟨_, (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 h⟩,
      Equiv.symm_apply_apply _ _⟩

/-- Example: the spaces of disks are an algebra in spaces under disjoint union, for every category
of basics. -/
theorem exists_algDisk_space (B : CategoryOfBasics)
    (C : ∀ (X : Type) [TopologicalSpace X], Prop) [BManifold.IsManifoldProperty C] :
    ∃ A, BManifold.AlgDisk.toHom (B := B) (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0}) A =
      (BManifold.Disk B C).ι ≫ FurtherNotions.UnderlyingSpaces.ofMfld B C :=
  (exists_toHom_iff _).2 (SymmetricMonoidalSanity.isSymMonFunctor_comp
    (BManifold.isSymMonFunctor_diskι B C) (FurtherNotions.UnderlyingSpaces.isSymMonFunctor_ofMfld B C))

/-- Example: there is an algebra whose value on every disk is the singular simplicial set of its
space. -/
theorem exists_algDisk_singular :
    ∃ A, ∀ (X : SnglrInfty) (h : (manifold X).1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)),
      (BManifold.AlgDisk.toHom (B := allBasics)
          (FurtherNotions.objectFamNerve.proj InfinityCat.Kan.{0}) A).app _
        (⟨(manifold X).1, h⟩ : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌) =
          CoherentNerve.vertexOf (FurtherNotions.ObjectFam.single.obj
            (FurtherNotions.singularKan.obj (TopCat.of X.space.carrier))) := by
  obtain ⟨A, hA⟩ := exists_algDisk_space allBasics ⊤
  exact ⟨A, fun X h => hA ▸
    ChainFactorization.eq_vertexOf (C := FurtherNotions.ObjectFam InfinityCat.Kan.{0}) _⟩

/-- Example: ordinary homology of disks is an algebra, whose value on every disk is the free
simplicial abelian group on the singular simplices of its space. -/
theorem exists_algDisk_free :
    ∃ A, ∀ (X : SnglrInfty) (h : (manifold X).1 ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌)),
      ∃ K : CatObj.{0}, (BManifold.AlgDisk.toHom (B := allBasics) CatInftyTimes.proj.{0} A).app _
          (⟨(manifold X).1, h⟩ : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌) =
            CoherentNerve.vertexOf (C := CatFamily) ⟨1, fun _ => K⟩ ∧
        Nonempty (K.carrier ≅ TopCat.toSSet.obj (TopCat.of X.space.carrier) ⋙
          AddCommGrpCat.free ⋙ forget AddCommGrpCat) := by
  obtain ⟨A, hA⟩ := (exists_toHom_iff ((BManifold.Disk allBasics ⊤).ι ≫
    FurtherNotions.FormalSums.chains allBasics)).2 (SymmetricMonoidalSanity.isSymMonFunctor_comp
      (BManifold.isSymMonFunctor_diskι allBasics ⊤)
      (FurtherNotions.FormalSums.isSymMonFunctor_chains allBasics))
  exact ⟨A, fun X h => ⟨FurtherNotions.FormalSums.sums
      (FurtherNotions.singularKan.obj (TopCat.of X.space.carrier)),
    hA ▸ ChainFactorization.eq_vertexOf (C := CatFamily) _,
    ⟨Functor.isoWhiskerLeft _ FurtherNotions.formalSumsIso⟩⟩⟩

/-- The algebra of nonemptiness. -/
def inhabAlg : (BManifold.AlgDisk allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤).obj _⦋0⦌ :=
  ⟨homVertexEquiv _ (nerve PropFam.{1}) suppAlgebra,
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 isSymMonFunctor_suppAlgebra⟩

/-- The algebra with every value false. -/
def falseAlg : (BManifold.AlgDisk allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤).obj _⦋0⦌ :=
  ⟨homVertexEquiv _ (nerve PropFam.{1}) (allFalse _),
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 (isSymMonFunctor_allFalse _)⟩

/-- An algebra of nonemptiness exists and is its own map; there is one with every value false,
which is different. -/
theorem toHom_inhabAlg :
    BManifold.AlgDisk.toHom _ inhabAlg = suppAlgebra ∧
      BManifold.AlgDisk.toHom _ falseAlg = allFalse (BManifold.Disk.proj allBasics ⊤) :=
  ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩

section Restriction

variable {B : CategoryOfBasics} {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}}
  {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- A commuting square at a vertex. -/
theorem square_app {X Y Z W : SSet.{1}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ W) (d : W ⟶ Z)
    (h : a ≫ b = c ≫ d) (x : X _⦋0⦌) : b.app _ (a.app _ x) = d.app _ (c.app _ x) :=
  ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) x

/-- Maps to a simplicial subset that agree as maps to the whole are equal. -/
theorem comp_ι_injective {X Y : SSet.{1}} {S : Y.Subcomplex} {f g : X ⟶ (S : SSet.{1})}
    (h : f ≫ S.ι = g ≫ S.ι) : f = g :=
  (cancel_mono S.ι).1 h

/-- Precomposition with the inclusion of disks, read on maps. -/
theorem pre_symm (x : ((ihom (BManifold.mfldTensor B C : SSet.{1})).obj V) _⦋0⦌) :
    (homVertexEquiv _ V).symm
        (((MonoidalClosed.pre (BManifold.Disk B C).ι).app V).app _ x) =
      (BManifold.Disk B C).ι ≫ (homVertexEquiv _ V).symm x := by
  obtain ⟨G, rfl⟩ := (homVertexEquiv _ _).surjective x
  rw [Equiv.symm_apply_apply]
  exact Equiv.symm_apply_apply _ ((BManifold.Disk B C).ι ≫ G)

/-- What restricts to an algebra is symmetric monoidal, and on disks it is an algebra
equivalent to that one. -/
theorem restrictsTo_iff (F : BManifold.mfldTensor B C ⟶ V)
    (A : (BManifold.AlgDisk B q C).obj _⦋0⦌) :
    BManifold.RestrictsTo q F A ↔ IsSymMonFunctor (BManifold.mfldTensor.proj B C) q F ∧
      ∃ A', BManifold.AlgDisk.toHom q A' = (BManifold.Disk B C).ι ≫ F ∧
        ∃ e : Edge A' A, IsInvertibleEdge e := by
  refine ⟨fun ⟨G, A', hG, hA, he⟩ => ?_, fun ⟨hF, A', hA, he⟩ => ?_⟩
  · subst hG
    refine ⟨(SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).1 ?_, A', ?_, he⟩
    · rw [Equiv.apply_symm_apply]
      exact G.2
    · rw [BManifold.AlgDisk.toHom, hA, pre_symm]
  · refine ⟨⟨homVertexEquiv _ V F,
      (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 hF⟩, A',
      Equiv.symm_apply_apply _ _, (homVertexEquiv _ V).symm.injective ?_, he⟩
    rw [pre_symm, Equiv.symm_apply_apply]
    exact hA

/-- Along a restriction, `RestrictsTo` is equivalence to the value of that functor. -/
theorem restrictsTo_iff_of_isRestriction {R} (h : @BManifold.IsRestriction B C V q _ R)
    (G : (FunTensor (BManifold.mfldTensor.proj B C) q : SSet.{1}) _⦋0⦌)
    (A : (BManifold.AlgDisk B q C).obj _⦋0⦌) :
    BManifold.RestrictsTo q ((homVertexEquiv _ V).symm G.1) A ↔
      ∃ e : Edge (R.hom.app (op ⦋0⦌) G) A, IsInvertibleEdge e := by
  have hR : (R.hom.app (op ⦋0⦌) G).1 =
      ((MonoidalClosed.pre (BManifold.Disk B C).ι).app V).app _ G.1 :=
    square_app _ _ _ _ h G
  refine ⟨fun ⟨G', A', hG, hA, he⟩ => ?_, fun he => ⟨G, _, rfl, hR, he⟩⟩
  obtain rfl : G' = G := Subtype.ext ((homVertexEquiv _ V).symm.injective hG)
  obtain rfl : A' = R.hom.app (op ⦋0⦌) G' := Subtype.ext (hA.trans hR.symm)
  exact he

/-- Restriction to disks is restriction along the inclusion of disks, in the sense in which
symmetric monoidal functors restrict along any map. -/
theorem isRestriction_iff_isRestrictionAlong (R) :
    @BManifold.IsRestriction B C V q _ R ↔
      ChainFactorization.IsRestrictionAlong (BManifold.Disk.proj B C)
        (BManifold.mfldTensor.proj B C) q (BManifold.Disk B C).ι R.hom :=
  Iff.rfl

/-- The restriction is one functor at most. -/
theorem isRestriction_unique {R R'} (h : @BManifold.IsRestriction B C V q _ R)
    (h' : BManifold.IsRestriction q R') : R = R' := by
  unfold BManifold.IsRestriction at h h'
  exact ObjectProperty.hom_ext _ (comp_ι_injective (h.trans h'.symm))

omit [IsSymmetricMonoidal q] in
/-- When the inclusion of disks is a symmetric monoidal functor, precomposition with it takes
symmetric monoidal functors to algebras. -/
theorem pre_le_funTensor (hι : IsSymMonFunctor (BManifold.Disk.proj B C)
    (BManifold.mfldTensor.proj B C) (BManifold.Disk B C).ι) :
    Subcomplex.range ((FunTensor (BManifold.mfldTensor.proj B C) q).ι ≫
      (MonoidalClosed.pre (BManifold.Disk B C).ι).app V) ≤
        FunTensor (BManifold.Disk.proj B C) q := by
  rintro d _ ⟨z, rfl⟩
  refine ⟨pre_mem_fibre (BManifold.Disk B C).ι q (BManifold.mfldTensor.proj B C) z.2.1, fun v => ?_⟩
  obtain ⟨-, hz⟩ := z.2
  have hv := hz v
  rw [Set.mem_ofPred_eq] at hv
  have hn := (NatTrans.naturality_apply
      ((MonoidalClosed.pre (BManifold.Disk B C).ι).app V) v.op z.1).symm
  show IsSymMonFunctor _ q ((homVertexEquiv _ V).symm _)
  refine (congrArg (fun x => IsSymMonFunctor (BManifold.Disk.proj B C) q
    ((homVertexEquiv _ V).symm x)) hn).mpr ?_
  rw [pre_symm]
  exact ⟨(Category.assoc _ _ _).trans ((congrArg ((BManifold.Disk B C).ι ≫ ·) hv.1).trans hι.1),
    fun e he => hv.2 _ (hι.2 e he)⟩

/-- The restriction exists when the inclusion of disks is a symmetric monoidal functor. -/
theorem exists_isRestriction (hι : IsSymMonFunctor (BManifold.Disk.proj B C)
    (BManifold.mfldTensor.proj B C) (BManifold.Disk B C).ι) :
    ∃ R, @BManifold.IsRestriction B C V q _ R :=
  ⟨ObjectProperty.homMk (Subcomplex.lift _ (pre_le_funTensor hι)),
    Subcomplex.lift_ι _ (pre_le_funTensor hι)⟩

/-- The restriction to disks of symmetric monoidal functors and that of homology theories exist
for every category of basics and every target. -/
theorem exists_isRestriction_isDiskRestriction [BManifold.IsManifoldProperty C] :
    (∃ R, @BManifold.IsRestriction B C V q _ R) ∧
      ∃ res, BManifold.IsDiskRestriction (B := B) (P := C) q res := by
  obtain ⟨R, hR⟩ := exists_isRestriction (q := q) (BManifold.isSymMonFunctor_diskι B C)
  exact ⟨⟨R, hR⟩, ObjectProperty.homMk ((InfinityCat.fullSubcomplex _ _).ι ≫ R.hom), R, hR, rfl⟩

/-- Restriction to disks is one functor at most. -/
theorem isDiskRestriction_unique {R R' : BManifold.HomologyTheory B q C ⟶ BManifold.AlgDisk B q C}
    (h : BManifold.IsDiskRestriction q R) (h' : BManifold.IsDiskRestriction q R') : R = R' := by
  obtain ⟨S, hS, e⟩ := h
  obtain ⟨S', hS', e'⟩ := h'
  obtain rfl := isRestriction_unique hS hS'
  exact ObjectProperty.hom_ext _ (e.trans e'.symm)

/-- Every homology theory restricts to its image under restriction to disks. -/
theorem restrictsTo_of_isDiskRestriction
    {res : BManifold.HomologyTheory B q C ⟶ BManifold.AlgDisk B q C}
    (h : BManifold.IsDiskRestriction q res) (H : (BManifold.HomologyTheory B q C).obj _⦋0⦌) :
    BManifold.RestrictsTo q (BManifold.HomologyTheory.toHom q H) (res.hom.app _ H) := by
  obtain ⟨R, hR, e⟩ := h
  rw [BManifold.HomologyTheory.toHom, e]
  exact (restrictsTo_iff_of_isRestriction hR H.1 _).2
    ⟨Edge.id _, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩, ⟨Edge.CompStruct.idComp _⟩⟩

/-- The maps underlying an algebra and a homology theory determine them, and the map under the
restriction of a theory is the map under the theory composed with the inclusion of disks. -/
theorem toHom_properties :
    Function.Injective (fun A : (BManifold.AlgDisk B q C).obj _⦋0⦌ => BManifold.AlgDisk.toHom q A) ∧
    Function.Injective (BManifold.HomologyTheory.toHom (B := B) (P := C) q) ∧
    ∀ (res : BManifold.HomologyTheory B q C ⟶ BManifold.AlgDisk B q C),
      BManifold.IsDiskRestriction q res → ∀ H : (BManifold.HomologyTheory B q C).obj _⦋0⦌,
        BManifold.AlgDisk.toHom q (res.hom.app _ H) =
          (BManifold.Disk B C).ι ≫ BManifold.HomologyTheory.toHom q H := by
  refine ⟨fun a b h => Subtype.ext ((homVertexEquiv _ V).symm.injective h),
    fun a b h => Subtype.ext (Subtype.ext ((homVertexEquiv _ V).symm.injective h)),
    fun res h H => ?_⟩
  obtain ⟨R, hR, e⟩ := h
  rw [BManifold.AlgDisk.toHom, e]
  have h' : ((R.hom.app (op ⦋0⦌) H.1).1) =
      ((MonoidalClosed.pre (BManifold.Disk B C).ι).app V).app _ H.1.1 := square_app _ _ _ _ hR H.1
  exact (congrArg (homVertexEquiv _ V).symm h').trans (pre_symm _)

/-- The maps between two algebras, and those between two homology theories, are the natural
transformations over pointed finite sets of the underlying functors, invertible or not. -/
theorem nonempty_edge_iff :
    (∀ a b : (BManifold.AlgDisk B q C).obj _⦋0⦌, Nonempty (Edge a b) ↔
      ∃ G : (BManifold.Disk B C : SSet.{1}) ⊗ Δ[1] ⟶ V, G ≫ q = fst _ _ ≫ BManifold.Disk.proj B C ∧
        ι₀ ≫ G = BManifold.AlgDisk.toHom q a ∧ ι₁ ≫ G = BManifold.AlgDisk.toHom q b) ∧
    ∀ a b : (BManifold.HomologyTheory B q C).obj _⦋0⦌, Nonempty (Edge a b) ↔
      ∃ G : BManifold.mfldTensor B C ⊗ Δ[1] ⟶ V, G ≫ q = fst _ _ ≫ BManifold.mfldTensor.proj B C ∧
        ι₀ ≫ G = BManifold.HomologyTheory.toHom q a ∧
          ι₁ ≫ G = BManifold.HomologyTheory.toHom q b := by
  refine ⟨fun a b => FurtherNotions.nonempty_edge_funTensor_iff, fun a b =>
    Iff.trans ⟨fun ⟨e⟩ => ?_, fun ⟨e⟩ => ?_⟩ FurtherNotions.nonempty_edge_funTensor_iff⟩
  · exact ⟨Edge.mk e.edge.1 (congrArg Subtype.val e.src_eq) (congrArg Subtype.val e.tgt_eq)⟩
  · exact ⟨Edge.mk ⟨e.edge, mem_fullSubcomplex_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 a.2)
      ((vertex_mem_fullSubcomplex_iff _).1 b.2)⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

end Restriction

/-- A simplex of maps all over one map is over it constantly. -/
theorem comp_map_eq_const {K : SSet.{1}} {D : SSet.{1}} {p : D ⟶ NFin.{1}}
    (φ : K ⟶ (ihom D).obj (nerve PropFam.{1}))
    (h : ∀ d y, φ.app d y ∈
      (fibre ((ihom D).map PropFam.proj) (homVertexEquiv D NFin.{1} p)).obj d) :
    φ ≫ (ihom D).map PropFam.proj = SSet.const (homVertexEquiv D NFin.{1} p) := by
  ext d y
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (h d y)
  refine hθ.symm.trans ?_
  exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => ((ihom D).obj NFin.{1}).map ψ.op _)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))

/-- Along a transformation of maps to families of truth values, over pointed finite sets, truth
can only grow: none leads from a family with a true member to families of false ones. -/
theorem no_transformation_to_false {D : SSet.{1}} (p : D ⟶ NFin.{1})
    (φ : (Δ[1] : SSet.{1}) ⟶ (ihom D).obj (nerve PropFam.{1}))
    (hcomm : φ ≫ (ihom D).map PropFam.proj = SSet.const (homVertexEquiv D NFin.{1} p))
    (A : D ⟶ nerve PropFam.{1})
    (hA : φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = homVertexEquiv D (nerve PropFam.{1}) A)
    (hF : φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) =
      homVertexEquiv D (nerve PropFam.{1}) (allFalse p))
    (x : D _⦋0⦌) (hx : ∃ a, (nerveEquiv (A.app _ x)).mem a) : False := by
  let v (i : Fin 2) : (Δ[1] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm i
  let H : D ⊗ Δ[1] ⟶ nerve PropFam.{1} := MonoidalClosed.uncurry φ
  have hend : ∀ i, H.app (op ⦋0⦌) (x, v i) =
      ((homVertexEquiv D (nerve PropFam.{1})).symm (φ.app _ (v i))).app _ x := fun i => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    refine congrArg (fun w => H.app (op ⦋0⦌) (x, w)) ?_
    exact (Functor.map_id_apply (Δ[1] : SSet.{1}) _ (v i)).symm.trans
      (congrArg (fun a : ⦋0⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{1}).map a.op (v i))
        (Subsingleton.elim _ _))
  have h0 : H.app _ (x, v 0) = A.app _ x :=
    (hend 0).trans (congrArg (fun F : D ⟶ nerve PropFam.{1} => F.app (op ⦋0⦌) x)
      ((Equiv.symm_apply_eq _).2 hA))
  have h1 : H.app _ (x, v 1) = (allFalse p).app _ x :=
    (hend 1).trans (congrArg (fun F : D ⟶ nerve PropFam.{1} => F.app (op ⦋0⦌) x)
      ((Equiv.symm_apply_eq _).2 hF))
  let xe : D _⦋1⦌ := D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x
  let e := H.app (op ⦋1⦌) (xe, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hδ : ∀ (j : Fin 2) (i : Fin 2), SimplexCategory.δ j = SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      (nerve PropFam.{1}).δ j e = H.app _ (x, v i) := fun j i hji => by
    refine (SSet.δ_naturality_apply H j _).symm.trans (congrArg (H.app _) (Prod.ext ?_ ?_))
    · exact (Functor.map_comp_apply D _ _ x).symm.trans ((congrArg (fun a : ⦋0⦌ ⟶ ⦋0⦌ =>
        D.map a.op x) (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply D _ x))
    · refine SSet.stdSimplex.objEquiv.injective ?_
      change SimplexCategory.δ j ≫ 𝟙 _ = _
      rw [Category.comp_id, hji]
      rfl
  obtain ⟨U, W, k, hk⟩ := ComposableArrows.mk₁_surjective e
  have hU : (nerve PropFam.{1}).δ 1 e = _ :=
    (hδ 1 0 (by ext i; fin_cases i; rfl)).trans h0
  have hW : (nerve PropFam.{1}).δ 0 e = _ :=
    (hδ 0 1 (by ext i; fin_cases i; rfl)).trans h1
  rw [hk] at hU hW
  have hU' : ∃ a, U.mem a := by
    have : U = nerveEquiv (A.app _ x) :=
      congrArg (fun s : ComposableArrows PropFam.{1} 0 => s.obj 0) hU
    exact this ▸ hx
  have hW' : ∀ c, ¬ W.mem c := by
    have : ∃ n, W = falseFunctor.obj n :=
      ⟨_, congrArg (fun s : ComposableArrows PropFam.{1} 0 => s.obj 0) hW⟩
    obtain ⟨n, rfl⟩ := this
    exact fun _ h => h
  obtain ⟨a, ha⟩ := hU'
  have hcard : ∀ c, k.1 a ≠ some c := fun c h => hW' c (k.2 a c h ha)
  have hconst : ∀ F : D ⟶ NFin.{1}, MonoidalClosed.uncurry
      (SSet.const (X := (Δ[1] : SSet.{1})) (homVertexEquiv D NFin.{1} F)) =
        fst D Δ[1] ≫ F := by
    intro F
    have h : homVertexEquiv D NFin.{1} F =
        yonedaEquiv (MonoidalClosed.curry (fst D Δ[0] ≫ F)) := by
      apply Functor.functorHom_ext
      intro Y f
      rfl
    have h' : SSet.const (X := (Δ[1] : SSet.{1})) (homVertexEquiv D NFin.{1} F) =
        SSet.stdSimplex.isTerminalObj₀.from _ ≫ MonoidalClosed.curry (fst D Δ[0] ≫ F) := by
      rw [h]
      ext d y
      refine ((NatTrans.naturality_apply (MonoidalClosed.curry (fst D Δ[0] ≫ F)) _ _).symm.trans ?_)
      exact congrArg (ConcreteCategory.hom ((MonoidalClosed.curry (fst D Δ[0] ≫ F)).app d))
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
    rw [h', MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      whiskerLeft_fst_assoc]
  have hH : H ≫ PropFam.proj = fst D Δ[1] ≫ p := by
    rw [← hconst, ← hcomm, MonoidalClosed.uncurry_natural_right]
  have hp : k.1 a ≠ none := by
    have h := (ConcreteCategory.congr_hom (congr_app hH (op ⦋1⦌))
      ((xe, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) :)).trans
      (NatTrans.naturality_apply (p)
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x)
    rw [show (H ≫ PropFam.proj).app (op ⦋1⦌) (xe, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
      ComposableArrows.mk₁ (PropFam.index.map k) from
      (congrArg ((PropFam.proj : _ ⟶ NFin.{1}).app _) hk).trans (nerveMap_app_mk₁ _ _)] at h
    obtain ⟨n, hn⟩ := ComposableArrows.mk₀_surjective (p.app _ x)
    have h' : ComposableArrows.mk₁ (PropFam.index.map k) = ComposableArrows.mk₁ (𝟙 n) :=
      h.trans ((congrArg (NFin.{1}.map _) hn).trans
        (ComposableArrows.ext₁ rfl rfl (by simp; rfl)))
    obtain ⟨e₀, e₁, hk'⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h'
    intro hnone
    have h3 := congrFun (show (k.1 : Fin U.card → Option (Fin W.card)) = _ from hk') a
    rw [hnone, Category.id_comp, eqToHom_trans] at h3
    exact Option.some_ne_none _ (h3.trans (FinPtd.eqToHom_apply _ _)).symm
  exact hp (Option.eq_none_iff_forall_ne_some.2 hcard)

/-- Nonemptiness does not restrict to the algebra with every value false: truth can only
grow. -/
theorem not_restrictsTo_falseAlg :
    ¬ BManifold.RestrictsTo PropFam.proj (propMap Inhab inhab_mono) falseAlg := by
  intro h
  obtain ⟨-, A, hA, e, -⟩ := (restrictsTo_iff _ _).1 h
  let T := FunTensor (BManifold.Disk.proj allBasics ⊤) (PropFam.proj : _ ⟶ NFin.{1})
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
  let x : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
  refine no_transformation_to_false (BManifold.Disk.proj allBasics ⊤)
    (SSet.yonedaEquiv.symm e.edge ≫ T.ι) ?_ (BManifold.AlgDisk.toHom _ A) ?_ ?_ x ?_
  · exact comp_map_eq_const _ (fun d y => ((SSet.yonedaEquiv.symm e.edge).app d y).2.1)
  · exact (congrArg (T.ι.app (op ⦋0⦌)) ((edge_app e.edge).1.trans e.src_eq)).trans
      (Equiv.apply_symm_apply _ _).symm
  · exact congrArg (T.ι.app (op ⦋0⦌)) ((edge_app e.edge).2.trans e.tgt_eq)
  · rw [hA]
    exact (propMap_vertex Inhab inhab_mono hx₀).2
      ⟨(0 : Fin 1), ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩

/-- With the point as target the restriction exists, on all symmetric monoidal functors and so
on homology theories. -/
theorem exists_isRestriction_point (B : CategoryOfBasics) :
    (∃ R, BManifold.IsRestriction (B := B) (P := ⊤) (𝟙 NFin.{1}) R) ∧
      ∃ res, BManifold.IsDiskRestriction (B := B) (P := ⊤) (𝟙 NFin.{1}) res := by
  have hc : homVertexEquiv _ NFin.{1} (BManifold.Disk.proj B ⊤) ∈
      (FunTensor (BManifold.Disk.proj B ⊤) (𝟙 NFin.{1})).obj (op ⦋0⦌) :=
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
      ⟨Category.comp_id _, fun e _ => InfinityCat.isCoCartesianEdge_id _⟩
  suffices h : ∃ R, BManifold.IsRestriction (B := B) (P := ⊤) (𝟙 NFin.{1}) R by
    obtain ⟨R, hR⟩ := h
    exact ⟨⟨R, hR⟩, ObjectProperty.homMk ((InfinityCat.fullSubcomplex _ _).ι ≫ R.hom), R, hR, rfl⟩
  refine ⟨ObjectProperty.homMk (SSet.const ⟨_, hc⟩), ?_⟩
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
  refine subsingleton_fibre_map_id (BManifold.Disk.proj B ⊤) ?_ ?_
  · exact ((SSet.const ⟨_, hc⟩ :
      _ ⟶ (FunTensor (BManifold.Disk.proj B ⊤) (𝟙 NFin.{1}) : SSet.{1})).app d z).2.1
  · rw [CategoryTheory.Functor.map_id]
    exact pre_mem_fibre (BManifold.Disk B ⊤).ι (𝟙 _) _ z.2.1 |> fun h => by
      rw [CategoryTheory.Functor.map_id] at h; exact h

/-- A functor that forgets the indexing is not excisive. -/
theorem not_isExcisive_of_ne {F : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1}}
    (h : F ≫ PropFam.proj ≠ BManifold.mfldTensor.proj allBasics ⊤) :
    ¬ BManifold.IsExcisive allBasics PropFam.proj F :=
  fun hF => h hF.1.1

/-! ### Continuity -/

variable {B : CategoryOfBasics}

/-- The edge of an object over a manifold starts at that object. -/
theorem δ_one_overEdge
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌)
    (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}).δ 1 (BManifold.overEdge M s) =
      (altSliceOver.forget _).app _ s := by
  obtain ⟨⟨G, v⟩, h₀, h₁⟩ := s
  let u : (Δ[0] : SSet.{1}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h₀ (op ⦋0⦌))
    (show (SSet.stdSimplex.obj ⦋0⦌ ⊗ Δ[0] : SSet.{1}) _⦋0⦌ from (u, u)))
  refine (SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _) ?_)
  exact Prod.ext (Prod.ext (SSet.stdSimplex.objEquiv.injective (by ext i; simp))
    (SSet.stdSimplex.objEquiv.injective (by ext i; simp)))
    (SSet.stdSimplex.objEquiv.injective (by ext i; fin_cases i; rfl))

/-- An object over a manifold is a manifold with an embedding, which has the image of the object. -/
theorem exists_source_hom {X : SnglrInfty}
    (s : (altSliceOver (SSet.yonedaEquiv.symm (manifold X))) _⦋0⦌) :
    ∃ (Y : SnglrInfty) (f : Y ⟶ X), BManifold.overRange (manifold X) s =
        (Set.range fun y => point (f.1 ((0 : Fin 0 → ℝ), y))) ∧
      ∀ (P : SnglrInfty → Prop) (hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y),
        PropFam.val ((propUnderlying P hP).app _ ((altSliceOver.forget _).app _ s)) ↔ P Y := by
  obtain ⟨Y, hY⟩ := exists_eq_manifold
    ((underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 1
      (BManifold.overEdge (manifold X) s))
  have h0 : (BManifold.overEdge (manifold X) s).1.base.obj ⟨⟨0⟩⟩ = SnglrFam.single Y :=
    congrArg (fun y : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌ =>
      BManifold.familyOf y.1) hY
  have hm := PropFam.exists_map_eq_some_of_mem_fibre
    ((propUnderlying Inhab inhab_mono).app _ (BManifold.overEdge (manifold X) s)).2
    (homOfLE (Fin.zero_le (1 : Fin 2)))
  have key : ∀ (F G : SnglrFam) (g : F ⟶ G) (e : G = SnglrFam.single X),
      F = SnglrFam.single Y → (∀ i, ∃ j, g.index i = some j) → ∃ f : Y ⟶ X,
      (Set.ofPred fun p : BManifold.Points (manifold X) => ∃ (i : _)
        (hh : SnglrFam.HomSimplex.index (g ≫ eqToHom e) i = some p.1),
        p.2 ∈ Set.range fun x => (SnglrFam.HomSimplex.map (g ≫ eqToHom e) i p.1 hh).1 (0, x)) =
        Set.range fun y => point (f.1 ((0 : Fin 0 → ℝ), y)) := by
    rintro _ _ g rfl rfl hg
    obtain ⟨j, hj⟩ := hg (0 : Fin 1)
    obtain rfl := Subsingleton.elim (α := Fin 1) j 0
    refine ⟨SnglrFam.HomSimplex.map g (0 : Fin 1) (0 : Fin 1) hj, ?_⟩
    ext p
    obtain ⟨x, rfl⟩ := point_surjective p
    rw [Set.mem_ofPred_eq, eqToHom_refl, Category.comp_id]
    constructor
    · rintro ⟨i, hh, z, hz⟩
      obtain rfl := Subsingleton.elim (α := Fin 1) i 0
      exact ⟨z, congrArg point hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨(0 : Fin 1), hj, z, eq_of_heq (Sigma.mk.inj hz).2⟩
  obtain ⟨f, hf⟩ := key _ _ _ (BManifold.familyOf_target (manifold X) s) h0 hm
  refine ⟨Y, f, hf, fun P hP => ?_⟩
  rw [← δ_one_overEdge, hY]
  exact val_manifold P hP Y

/-- Nonemptiness is continuous: a point of a union lies in one of the submanifolds. -/
theorem isContinuous_inhab :
    BManifold.IsContinuous allBasics PropFam.proj (propMap Inhab inhab_mono) := by
  intro M d _ hu _
  refine ⟨(d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ propUnderlying Inhab inhab_mono,
    (propUnderlying Inhab inhab_mono).app _ M, rfl, rfl, ?_⟩
  refine (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  · obtain ⟨X, rfl⟩ := exists_eq_manifold M
    obtain ⟨x⟩ := (val_manifold Inhab inhab_mono X).1 hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hu ▸ Set.mem_univ (point x))
    refine ⟨nerveEquiv.symm (ULift.up k), ?_⟩
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    obtain ⟨Y, f, hf, hv⟩ := exists_source_hom (d.app _ (nerveEquiv.symm (ULift.up k)))
    obtain ⟨y, -⟩ := hf.le hk
    exact (hv Inhab inhab_mono).2 ⟨y⟩

/-! ### The natural numbers as the union of their initial segments -/

/-- A chart of a space with discrete points is a point. -/
theorem chart_of_discrete {X : ConicallySmoothStratifiedSpace} [DiscreteTopology X.carrier]
    {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace} (hφ : φ ∈ X.charts) :
    IsEmpty φ.link.carrier ∧ Subsingleton (EuclideanSpace ℝ (Fin φ.dim)) := by
  have he := X.str.isOpenEmbedding_map hφ
  let U : ConicallySmoothStratifiedSpace := X
  have hsub : ∀ a b : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier, a = b := by
    rintro ⟨p, c⟩ ⟨q, d⟩
    have key : ∀ (p : EuclideanSpace ℝ (Fin φ.dim)) (c : OpenCone φ.link.carrier),
        φ.map (p, c) = φ.map (0, OpenCone.apex) := by
      intro p c
      refine Eq.trans ?_ (PreconnectedSpace.constant (Y := X.carrier) inferInstance
        (f := fun p => φ.map (p, OpenCone.apex))
        (he.continuous.comp (continuous_id.prodMk continuous_const)) (x := p) (y := 0))
      rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
      · rfl
      · have h := PreconnectedSpace.constant (Y := X.carrier) inferInstance
          (f := fun r : ℝ => φ.map (p, OpenCone.mk (Real.toNNReal r) y))
          (he.continuous.comp (continuous_const.prodMk (OpenCone.continuous_mk.comp
            (continuous_real_toNNReal.prodMk continuous_const)))) (x := (t : ℝ)) (y := 0)
        simpa [OpenCone.mk_eq_apex_iff.2 rfl] using h
    exact he.injective ((key p c).trans (key q d).symm)
  refine ⟨⟨fun y => ?_⟩,
    ⟨fun p q => congrArg Prod.fst (hsub (p, OpenCone.apex) (q, OpenCone.apex))⟩⟩
  have h := congrArg Prod.snd (hsub (0, OpenCone.mk 1 y) (0, OpenCone.apex))
  exact one_ne_zero (OpenCone.mk_eq_apex_iff.1 h)

/-- An injective map of discrete spaces with one stratum as a morphism. -/
def discHom {X Y : SnglrInfty} [DiscreteTopology X.space.carrier] [DiscreteTopology Y.space.carrier]
    (hX : ∀ a b, X.space.toStratifiedSpace.strat a = X.space.toStratifiedSpace.strat b)
    (q : WithUpper Y.space.toStratifiedSpace.poset)
    (hq : ∀ b, Y.space.toStratifiedSpace.strat b = q)
    (f : X.space.carrier → Y.space.carrier) (hf : Function.Injective f) : X ⟶ Y :=
  ⟨fun z => f z.2, Supplements.isOpenEmbeddingFamily_iff.2 ⟨.of_continuous_injective_isOpenMap
      (continuous_fst.prodMk (continuous_of_discreteTopology.comp continuous_snd))
      (fun a b h => Prod.ext (Prod.ext_iff.1 h).1 (hf (Prod.ext_iff.1 h).2))
      (fun s _ => by
        have : DiscreteTopology (Fin 0 → ℝ) := inferInstance
        exact isOpen_discrete _),
    fun a b _ => iff_of_true ((hq _).trans (hq _).symm).le (hX a.2 b.2).le,
    fun φ hφ ψ hψ g _ => by
      obtain ⟨he, hs⟩ := chart_of_discrete hψ
      exact smoothOn_subsingleton _ _ _ g,
    fun k _ φ hφ ψ hψ g _ => by
      obtain ⟨he, hs⟩ := chart_of_discrete hψ
      exact smoothOn_subsingleton _ _ _ g⟩⟩

/-- The initial segments of the natural numbers, and all of them. -/
def stage : WithTop ℕ → SnglrInfty := fun a => match a with
  | ⊤ => Conical.naturals
  | (k : ℕ) => Conical.finiteSet (Fin k)

instance : ∀ a, DiscreteTopology (stage a).space.carrier := fun a => match a with
  | ⊤ => inferInstanceAs (DiscreteTopology ℕ)
  | (k : ℕ) => inferInstanceAs (DiscreteTopology (Fin k))

/-- Each of them lies in the natural numbers. -/
def toNat : ∀ a, (stage a).space.carrier → ℕ := fun a => match a with
  | ⊤ => fun n => n
  | (k : ℕ) => fun n => Fin.val (show Fin k from n)

theorem toNat_injective : ∀ a, Function.Injective (toNat a) := fun a => match a with
  | ⊤ => fun _ _ h => h
  | (k : ℕ) => fun _ _ h => Fin.ext h

/-- The stratum of a stage. -/
def stratum : ∀ a, {q : WithUpper (stage a).space.toStratifiedSpace.poset //
    ∀ b, (stage a).space.toStratifiedSpace.strat b = q} := fun a => match a with
  | ⊤ => ⟨WithUpper.toUpper PUnit.unit, fun _ => rfl⟩
  | (k : ℕ) => ⟨WithUpper.toUpper PUnit.unit, fun _ => rfl⟩

theorem exists_stageMap {a b : WithTop ℕ} (h : a ≤ b) :
    ∀ x, ∃ y, toNat b y = toNat a x := by
  cases b with
  | top => exact fun x => ⟨toNat a x, rfl⟩
  | coe l =>
    cases a with
    | top => exact absurd h (by simp)
    | coe k =>
      exact fun x => ⟨(⟨Fin.val (show Fin k from x),
        (Fin.isLt (show Fin k from x)).trans_le (WithTop.coe_le_coe.1 h)⟩ : Fin l), rfl⟩

/-- The inclusion of a stage in a later one. -/
def stageMap {a b : WithTop ℕ} (h : a ≤ b) : stage a ⟶ stage b :=
  discHom (fun x y => ((stratum a).2 x).trans ((stratum a).2 y).symm)
    (stratum b).1 (stratum b).2
    (fun x => (exists_stageMap h x).choose) fun x y hxy => toNat_injective a
      (((exists_stageMap h x).choose_spec).symm.trans
        ((congrArg (toNat b) hxy).trans (exists_stageMap h y).choose_spec))

theorem toNat_stageMap {a b : WithTop ℕ} (h : a ≤ b) (z) :
    toNat b ((stageMap h).1 z) = toNat a z.2 :=
  (exists_stageMap h z.2).choose_spec

/-- A family of one as a morphism of families. -/
def singleHom {X Y : SnglrInfty} (f : X ⟶ Y) : SnglrFam.single X ⟶ SnglrFam.single Y :=
  ⟨⟨some, fun _ _ _ => f⟩, fun i i' _ _ _ hne _ =>
    absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

/-- The stage of a pair of an end of the interval and a number. -/
def level (z : Fin 2 × ULift.{1} ℕ) : WithTop ℕ :=
  if z.1 = 0 then (z.2.down : WithTop ℕ) else ⊤

theorem level_mono {z w : Fin 2 × ULift.{1} ℕ} (f : z ⟶ w) : level z ≤ level w := by
  have h₁ : z.1 ≤ w.1 := leOfHom f.1
  have h₂ : z.2 ≤ w.2 := leOfHom f.2
  unfold level
  by_cases hw : w.1 = 0
  · rw [if_pos hw, if_pos (le_antisymm (hw ▸ h₁) (Fin.zero_le _))]
    exact WithTop.coe_le_coe.2 h₂
  · rw [if_neg hw]
    exact le_top

/-- The stages with their inclusions in the natural numbers. -/
def stages : Fin 2 × ULift.{1} ℕ ⥤ SnglrFam where
  obj z := SnglrFam.single (stage (level z))
  map f := singleHom (stageMap (level_mono f))
  map_id z := SnglrFam.HomSimplex.ext' rfl fun i j _ _ => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    exact Subtype.ext (funext fun w => toNat_injective _ (toNat_stageMap (le_refl _) w))
  map_comp f g := SnglrFam.HomSimplex.ext' rfl fun i j h₁ h₂ => by
    refine Eq.trans ?_ (SnglrFam.compMap_eq (singleHom (stageMap (level_mono f)))
      (singleHom (stageMap (level_mono g))) (i := i) (j := (0 : Fin 1)) (l := j) h₂
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))).symm
    exact Subtype.ext (funext fun w => toNat_injective _
      ((toNat_stageMap ((level_mono f).trans (level_mono g)) w).trans
        ((toNat_stageMap (level_mono g) _).trans (toNat_stageMap (level_mono f) w)).symm))

/-- The map of simplicial sets to families of singular manifolds that they give. -/
def stagesFam : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ snglrTensorNerve where
  app n := TypeCat.ofHom fun σt => (CoherentNerve.ofNerve SnglrFam).app n
    (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙ stages)
  naturality n m θ := by
    refine ConcreteCategory.hom_ext _ _ fun σt => ?_
    exact NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrFam) θ
      (((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙ stages)

theorem isIso_toBase :
    IsIso (C := SSet.{1}) (BManifold.toFamilies allBasics) := by
  have (d : SimplexCategoryᵒᵖ) : IsIso ((BManifold.toFamilies allBasics).app d) :=
    (CategoryTheory.isIso_iff_bijective _).2 (mfldTensor_allBasics d)
  exact NatIso.isIso_of_isIso_app _

/-- Families for all basics from families of singular manifolds. -/
def lift : snglrTensorNerve ⟶ BManifold.mfldTensor allBasics ⊤ :=
  @CategoryTheory.inv _ _ _ _ _ isIso_toBase

theorem lift_toBase : lift ≫ BManifold.alongMembers.toBase _ _ _ = 𝟙 _ :=
  @IsIso.inv_hom_id _ _ _ _ _ isIso_toBase

/-- The stages as a cylinder in manifolds. -/
def stagesMfld : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶
    (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) :=
  Subcomplex.lift (stagesFam ≫ lift) (by
    rintro d _ ⟨σt, rfl⟩
    change snglrTensorNerve.proj.app d ((lift ≫ BManifold.alongMembers.toBase _ _ _).app d
      (stagesFam.app d σt)) ∈ (Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj d
    rw [lift_toBase]
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    refine Eq.trans ?_ (CoherentNerve.toNerveApp_ofOrderFunctor
      SnglrFam.isConstantOnEdges_indexFunctor _ _).symm
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp; rfl)

theorem ι₁_stagesMfld : ι₁ ≫ stagesMfld = SSet.const (manifold Conical.naturals) := by
  refine (cancel_mono (underlying (BManifold.mfldTensor.proj allBasics ⊤)).ι).1 ?_
  rw [Category.assoc, const_comp]
  ext d σ
  refine (mfldTensor_allBasics d).1 ?_
  change (lift ≫ BManifold.alongMembers.toBase _ _ _).app d (stagesFam.app d (ι₁.app d σ)) = _
  rw [lift_toBase]
  refine Eq.trans ?_ (NatTrans.naturality_apply
    (BManifold.toFamilies allBasics) (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (family (SnglrFam.single Conical.naturals))).symm
  refine Eq.trans (congrArg ((CoherentNerve.ofNerve SnglrFam).app d) ?_)
    (NatTrans.naturality_apply (CoherentNerve.ofNerve SnglrFam)
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (ComposableArrows.mk₀ _))
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  change singleHom (stageMap (le_refl (⊤ : WithTop ℕ))) =
    𝟙 (SnglrFam.single (stage ⊤)) ≫ 𝟙 _ ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]
  refine SnglrFam.HomSimplex.ext' rfl fun i j _ _ => ?_
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
  exact Subtype.ext (funext fun w => toNat_injective ⊤ (toNat_stageMap (le_refl ⊤) w))

/-- A cylinder ending at a manifold as a map to the objects over it. -/
def toSlice {K W : SSet.{1}} {x : W _⦋0⦌} (G : K ⊗ Δ[1] ⟶ W) (hG : ι₁ ≫ G = SSet.const x) :
    K ⟶ altSliceOver (SSet.yonedaEquiv.symm x) :=
  altSliceOver.lift ((fst K Δ[0] ▷ Δ[1]) ≫ G) (ι₀ ≫ G) (by rw [ι₀_comp_assoc]) (by
    rw [ι₁_comp_assoc, hG, comp_const, (Equiv.symm_apply_eq _).2 (yonedaEquiv_const x).symm,
      comp_const])

/-- The tautological cocone of a cylinder as a map to the slice is that cylinder. -/
theorem toSlice_cocone {K W : SSet.{1}} {x : W _⦋0⦌} (G : K ⊗ Δ[1] ⟶ W)
    (hG : ι₁ ≫ G = SSet.const x) : (toSlice G hG ▷ Δ[1]) ≫ altSliceOver.cocone x = G := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ke => ?_)
  change G.app d ((SSet.yonedaEquiv.symm ke.1).app d
    (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)), ke.2) = G.app d ke
  exact congrArg (fun k => G.app d (k, ke.2)) (Equiv.apply_symm_apply SSet.yonedaEquiv ke.1)

/-- The sequence of initial segments over the natural numbers. -/
def segments : nerve (ULift.{1} ℕ) ⟶
    altSliceOver (SSet.yonedaEquiv.symm (manifold Conical.naturals)) :=
  toSlice stagesMfld ι₁_stagesMfld

/-- The edge of an initial segment over the natural numbers. -/
theorem overEdge_segments (k : ℕ) :
    (BManifold.overEdge (manifold Conical.naturals)
      (segments.app _ (nerveEquiv.symm (ULift.up k)))).1.base =
      famEdge (singleHom (stageMap (le_top : ((k : ℕ) : WithTop ℕ) ≤ ⊤))) := by
  change (lift ≫ BManifold.alongMembers.toBase _ _ _).app _ (stagesFam.app _ _) = _
  rw [lift_toBase]
  refine congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The image of an object over a manifold whose edge is a morphism. -/
theorem overRange_of_edge {X Y : SnglrInfty} (f : Y ⟶ X)
    (s : (altSliceOver (SSet.yonedaEquiv.symm (manifold X))) _⦋0⦌)
    (hs : (BManifold.overEdge (manifold X) s).1.base = famEdge (singleHom f)) :
    BManifold.overRange (manifold X) s = Set.range fun z => point (f.1 ((0 : Fin 0 → ℝ), z)) := by
  have key : ∀ (a : snglrTensorNerve _⦋1⦌) (h : a.obj ⟨⟨1⟩⟩ = SnglrFam.single X),
      a = famEdge (singleHom f) →
      (Set.ofPred fun p : BManifold.Points (manifold X) => ∃ (i : _) (hh : SnglrFam.HomSimplex.index
          ((CoherentNerve.underlying a).map
            (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
              eqToHom h) i = some p.1),
        p.2 ∈ Set.range fun x => (SnglrFam.HomSimplex.map
          ((CoherentNerve.underlying a).map
            (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
              eqToHom h) i p.1 hh).1 (0, x)) =
        Set.range fun z => point (f.1 ((0 : Fin 0 → ℝ), z)) := by
    rintro a h rfl
    have hmap : (CoherentNerve.underlying (famEdge (singleHom f))).map
          (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
        eqToHom h = singleHom f := by
      change _ ≫ 𝟙 _ = _
      refine (Category.comp_id _).trans ?_
      exact (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _).trans rfl
    ext p
    obtain ⟨x, rfl⟩ := point_surjective p
    rw [Set.mem_ofPred_eq, hmap]
    constructor
    · rintro ⟨i, hh, z, hz⟩
      exact ⟨z, congrArg point hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨(0 : Fin 1), rfl, z, eq_of_heq (Sigma.mk.inj hz).2⟩
  exact key _ _ hs

/-- The image of an initial segment. -/
theorem overRange_segments (k : ℕ) :
    BManifold.overRange (manifold Conical.naturals)
        (segments.app _ (nerveEquiv.symm (ULift.up k))) =
      {p | ∃ n : ℕ, n < k ∧
        p = point (X := Conical.naturals) (show Conical.naturals.carrier from n)} := by
  rw [overRange_of_edge (X := Conical.naturals) (Y := stage (k : WithTop ℕ)) _ _
    (overEdge_segments k)]
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Fin.val (show Fin k from z), Fin.isLt (show Fin k from z), congrArg point
      (toNat_stageMap le_top ((0 : Fin 0 → ℝ), z))⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨(⟨n, hn⟩ : Fin k), congrArg point
      (toNat_stageMap (a := ((k : ℕ) : WithTop ℕ)) le_top ((0 : Fin 0 → ℝ), (⟨n, hn⟩ : Fin k)))⟩

/-- The stages in the nerve of families and embeddings. -/
def stagesNerve : nerve (ULift.{1} ℕ) ⊗ Δ[1] ⟶ nerve SnglrFam where
  app _ := TypeCat.ofHom fun σt =>
    ((SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv σt.2)).toFunctor.prod' σt.1) ⋙ stages
  naturality _ _ _ := rfl

/-- The initial segments are related by inclusions. -/
theorem isByEmbeddings_segments :
    BManifold.IsByEmbeddings allBasics ((segments ▷ Δ[1]) ≫
      altSliceOver.cocone (manifold Conical.naturals) ≫
        (underlying (BManifold.mfldTensor.proj allBasics ⊤)).ι) := by
  refine ⟨stagesNerve, ?_⟩
  rw [← Category.assoc (segments ▷ Δ[1]), segments, toSlice_cocone]
  change stagesFam = (stagesFam ≫ lift) ≫ BManifold.alongMembers.toBase _ _ _
  exact ((Category.assoc _ _ _).trans ((congrArg (stagesFam ≫ ·) lift_toBase).trans
    (Category.comp_id _))).symm

/-- An isotopy between two translations of the line is no diagram of embeddings: it has a triangle
that commutes only up to isotopy. -/
theorem not_isByEmbeddings_isotopy :
    ∃ c : (Δ[2] : SSet.{1}) ⟶ BManifold.mfldTensor allBasics ⊤,
      ¬ BManifold.IsByEmbeddings allBasics c := by
  obtain ⟨f, g, hfg, S, h₀, h₁, h₂⟩ := SnglrFamSanity.exists_isotopy
  refine ⟨SSet.yonedaEquiv.symm (lift.app _ S), fun ⟨s, hs⟩ => hfg ?_⟩
  let x : ComposableArrows SnglrFam 2 :=
    s.app (op ⦋2⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hx : (CoherentNerve.ofNerve SnglrFam).app (op ⦋2⦌) x = S := by
    refine (ConcreteCategory.congr_hom (congr_app hs (op ⦋2⦌)) _).trans ?_
    exact (congrArg ((BManifold.alongMembers.toBase _ _ _).app (op ⦋2⦌))
      (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
        (ConcreteCategory.congr_hom (congr_app lift_toBase (op ⦋2⦌)) S)
  have hf : ∀ (k : Fin 3) (y : (nerve SnglrFam) _⦋1⦌),
      snglrTensorNerve.δ k S = (CoherentNerve.ofNerve SnglrFam).app _ y →
        (nerve SnglrFam).δ k x = y := fun k y h =>
    CoherentNerve.ofNerve_app_injective SnglrFam _
      ((SSet.δ_naturality_apply (CoherentNerve.ofNerve SnglrFam) k x).trans (hx ▸ h))
  obtain ⟨X, Y, Z, a, b, hxab⟩ := ComposableArrows.mk₂_surjective x
  rw [hxab] at hf
  obtain ⟨e₁, e₂, hb⟩ := (InfinityCat.mk₁_eq_mk₁_iff b (𝟙 SnglrFamSanity.line)).1
    ((ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm).trans (hf 0 _ h₀))
  obtain ⟨e₃, e₄, hab⟩ := (InfinityCat.mk₁_eq_mk₁_iff (a ≫ b) f).1
    ((show ComposableArrows.mk₁ (a ≫ b) =
        (nerve SnglrFam).δ (1 : Fin 3) (ComposableArrows.mk₂ a b) from
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
        (hf 1 _ h₁))
  obtain ⟨e₅, e₆, ha⟩ := (InfinityCat.mk₁_eq_mk₁_iff a g).1
    ((show ComposableArrows.mk₁ a = (nerve SnglrFam).δ (2 : Fin 3) (ComposableArrows.mk₂ a b) from
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm).trans
        (hf 2 _ h₂))
  subst e₁ e₂ e₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hb hab ha
  rw [← hab, ← ha, hb, Category.comp_id]

/-- Having infinitely many isolated points is not continuous: the natural numbers are the union
of their initial segments. -/
theorem not_isContinuous_manyIsolated :
    ¬ BManifold.IsContinuous allBasics PropFam.proj
      (propMap ManyIsolated manyIsolated_mono) := by
  intro h
  obtain ⟨c, x, hc, hx, hcol⟩ := h (manifold Conical.naturals) segments
    (fun a b hab => by
      simp only [overRange_segments]
      rintro p ⟨n, hn, hp⟩
      exact ⟨n, hn.trans_le hab, hp⟩)
    (Set.eq_univ_of_forall fun p => by
      obtain ⟨n, rfl⟩ := point_surjective p
      refine Set.mem_iUnion.2 ⟨(show ℕ from n) + 1, ?_⟩
      rw [overRange_segments]
      exact ⟨(show ℕ from n), Nat.lt_succ_self _, rfl⟩)
    isByEmbeddings_segments
  have hx' : x = (propUnderlying ManyIsolated manyIsolated_mono).app _
      (manifold Conical.naturals) :=
    Subtype.ext hx
  have hnat : ManyIsolated Conical.naturals :=
    (Set.infinite_univ (α := ℕ)).mono fun n _ => isOpen_discrete (α := ℕ) {n}
  obtain ⟨σ, hσ⟩ := ((PropFam.isColimitCocone_iff c x).1 hcol).2
    (hx' ▸ (val_manifold _ _ _).2 hnat)
  obtain ⟨⟨k⟩, rfl⟩ := nerveEquiv.symm.surjective σ
  have e : ι₀ ≫ c = segments ≫ altSliceOver.forget _ ≫
      propUnderlying ManyIsolated manyIsolated_mono := by
    refine (cancel_mono (underlying PropFam.proj.{1}).ι).1 ?_
    rw [Category.assoc, hc, ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    rfl
  rw [e] at hσ
  have hsrc : (((altSliceOver.forget _).app _
      (segments.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up.{1} k)))).1).base =
        famVertex (SnglrFam.single (stage (k : WithTop ℕ))) := by
    rw [← δ_one_overEdge]
    refine (SSet.δ_naturality_apply (BManifold.toFamilies allBasics) 1 _).trans ?_
    exact (congrArg _ (overEdge_segments k)).trans (δ_famEdge _).1
  obtain ⟨i, hi⟩ := (propMap_vertex ManyIsolated manyIsolated_mono hsrc).1 hσ
  exact hi (Set.toFinite (α := Fin k) _)

/-! ### The algebra of a collar-gluing -/

/-- An object of the `∞`-category of `B`-manifolds is a family with one member. -/
theorem familyOf_card {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    (BManifold.familyOf M.1).card = 1 := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 M.2
  exact (congrArg (fun z : ComposableArrows FinPtd.{1} 0 => (z.obj 0).down) hθ).symm

/-- The only member of an object of the `∞`-category of `B`-manifolds. -/
abbrev onlyMember {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    Fin (BManifold.familyOf M.1).card :=
  ⟨0, by rw [familyOf_card M]; exact Nat.one_pos⟩

/-- The singular manifold of an object of the `∞`-category of `B`-manifolds. -/
abbrev manifoldOf {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) : SnglrInfty :=
  (BManifold.familyOf M.1).mem (onlyMember M)

/-- Every point is one of the only member. -/
theorem eq_onlyMember {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    (i : Fin (BManifold.familyOf M.1).card) : i = onlyMember M :=
  Fin.ext (by
    have := i.2
    have := familyOf_card M
    show i.val = 0
    omega)

/-- The vertex of the marked families at the only member. -/
def markedVertex {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) : snglrMarkedNerve _⦋0⦌ :=
  CoherentNerve.vertexOf (⟨BManifold.familyOf M.1, onlyMember M⟩ : SnglrFamPt)

theorem forget_markedVertex {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    snglrMarkedNerve.forget.app (op ⦋0⦌) (markedVertex M) = snglrTensorNerve.map (𝟙 _) M.1.base :=
  ((ChainFactorization.eq_vertexOf (C := SnglrFam)
      (snglrMarkedNerve.forget.app (op ⦋0⦌) (markedVertex M))).trans
    (ChainFactorization.eq_vertexOf (C := SnglrFam) M.1.base).symm).trans
      (BManifold.Members.map_id_base M.1).symm

/-- The structure of a manifold on its only member. -/
def manifoldStructure {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) :
    BManifold.BStructure B (manifoldOf M) :=
  ChainFactorization.structureOfVertex (M.1.lift (𝟙 _) (markedVertex M) (forget_markedVertex M)).1
    ((M.1.over _ _ _).trans (ChainFactorization.eq_vertexOf (C := SnglrInfty) _ |>.trans
      (ChainFactorization.eq_vertexOf (C := SnglrInfty) (snglrNerve.vertex (manifoldOf M))).symm))

/-- A function on the points as a function on the only member. -/
def onManifold {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌)
    (f : C(BManifold.Points M, ℝ)) : C((manifoldOf M).space.carrier, ℝ) :=
  f.comp ⟨fun x => ⟨onlyMember M, x⟩,
    @continuous_sigmaMk (Fin (BManifold.familyOf M.1).card)
      (fun i => ((BManifold.familyOf M.1).mem i).space.carrier) _ (onlyMember M)⟩

/-- The image of an object over a manifold whose edge is a morphism to its only member. -/
theorem overRange_of_famEdge {B : CategoryOfBasics}
    (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌) {Y : SnglrInfty}
    (a : Y ⟶ manifoldOf M)
    (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌)
    (hs : (BManifold.overEdge M s).1.base = famEdge (singleHom a)) :
    BManifold.overRange M s =
      Set.range fun z => (⟨onlyMember M, a.1 ((0 : Fin 0 → ℝ), z)⟩ : BManifold.Points M) := by
  have key : ∀ (G : SnglrFam) (hc : G.card = 1) (o : Fin G.card) (a : Y ⟶ G.mem o)
      (e : snglrTensorNerve _⦋1⦌) (h : e.obj ⟨⟨1⟩⟩ = G), e = famEdge (singleHom a) →
      ∀ x : (G.mem o).space.carrier,
      ((∃ (i : _) (hh : SnglrFam.HomSimplex.index
          ((CoherentNerve.underlying e).map
            (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
              eqToHom h) i = some o),
        x ∈ Set.range fun z => (SnglrFam.HomSimplex.map
          ((CoherentNerve.underlying e).map
            (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
              eqToHom h) i o hh).1 (0, z)) ↔
        x ∈ Set.range fun z => a.1 ((0 : Fin 0 → ℝ), z)) := by
    rintro ⟨n, mem⟩ hc o a e h he
    obtain rfl : n = 1 := hc
    obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨Z, rfl⟩ : ∃ Z, mem = fun _ => Z :=
      ⟨mem 0, funext fun i => congrArg mem (Subsingleton.elim (α := Fin 1) i 0)⟩
    subst he
    have hmap : (CoherentNerve.underlying (famEdge (singleHom a))).map
          (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)) ≫
        eqToHom h = singleHom a := by
      change _ ≫ 𝟙 _ = _
      refine (Category.comp_id _).trans ?_
      exact (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _).trans rfl
    intro x
    rw [hmap]
    exact ⟨fun ⟨_, _, z, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨(0 : Fin 1), rfl, z, hz⟩⟩
  refine Set.ext fun ⟨i, x⟩ => ?_
  obtain rfl := eq_onlyMember i
  refine (key _ (familyOf_card M) (onlyMember M) a _ (BManifold.familyOf_target M s) hs x).trans ?_
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (fun w => (⟨onlyMember M, w⟩ : BManifold.Points M)) hz⟩,
    fun ⟨z, hz⟩ => ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩⟩

section Collar

open CoherentNerve SimplicialCategory

/-- Capping by identities changes no value. -/
theorem capApp_eq {X x y : SnglrInfty} {d : SimplexCategoryᵒᵖ} (ε ε' : Fin 2) (hle : ε ≤ ε')
    (g : ε' = 1 → (y ⟶ X)) (w : (sHom x y).obj d)
    (hg : ∀ h : ε' = 1, (⟨y, g h⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩)
    (hw : ε = 1 → (⟨x, y, w⟩ : Σ A B : SnglrInfty, (sHom A B).obj d) = ⟨X, X, sId X d⟩) :
    (⟨_, _, ChainFactorization.capApp ε ε' hle g w⟩ : Σ A B : SnglrInfty, (sHom A B).obj d) =
      ⟨x, y, w⟩ := by
  fin_cases ε <;> fin_cases ε'
  · rfl
  · have h := hg rfl
    obtain rfl : y = X := congrArg Sigma.fst h
    simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
    show (⟨x, y, sComp w (constSimplex (g rfl) d)⟩ : Σ A B : SnglrInfty, (sHom A B).obj d) = _
    rw [h, constSimplex_id, sComp_id]
  · exact absurd hle (by decide)
  · exact (hw rfl).symm

/-- The values of the vertex of a manifold are identities. -/
theorem vertex_value {X : SnglrInfty} {d : SimplexCategoryᵒᵖ} (k : (Δ[0] : SSet.{1}).obj d)
    (i j : ULift.{0} (Fin (d.unop.len + 1))) {d' : SimplexCategoryᵒᵖ}
    (w : (Chains i j).obj d') :
    let S := (yonedaEquiv.symm (snglrNerve.vertex X) : (Δ[0] : SSet.{1}) ⟶ snglrNerve).app d k
    (⟨S.obj ⟨i⟩, S.obj ⟨j⟩, (S.map ⟨i⟩ ⟨j⟩).app d' w⟩ : Σ A B : SnglrInfty, (sHom A B).obj d') =
      ⟨X, X, sId X d'⟩ := by
  intro S
  have hS : S = (SimplicialNerve SnglrInfty).map (stdSimplex.objEquiv k).op
      (snglrNerve.vertex X) := rfl
  rw [hS, ChainFactorization.eq_vertexOf (snglrNerve.vertex X)]
  exact vertexOf_sigma X _ _ (Chains.push (stdSimplex.objEquiv k).toOrderHom.uliftMap w)

/-- Pushing along the identities changes nothing. -/
theorem pushBasics_eq_id {X : SnglrInfty} (c : ChainFactorization.StrictCocone
      (yonedaEquiv.symm (snglrNerve.vertex X) : (Δ[0] : SSet.{1}) ⟶ snglrNerve) X)
    (hc : ∀ d x i, (⟨_, c.leg d x i⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩) :
    ChainFactorization.pushBasics c = 𝟙 _ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨⟨b, a, H⟩, h₀, h₁⟩ := z
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · exact NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  show (ChainFactorization.topCocone c h₁).nerveMap = H
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d' w => ?_
  refine capApp_eq _ _ _ _ _ (fun hj => ?_) fun hi => ?_
  · exact (ChainFactorization.sigma_eqToHom_comp _ _).trans (hc _ _ _)
  · exact (ChainFactorization.cylinder_top h₁ x i j w hi).trans (vertex_value _ i j w)

/-- Identities stay identities when carried along an equation of simplices. -/
theorem legs_transport {J : Type} [LinearOrder J] {X : SnglrInfty}
    {S S' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam} (h : S = S')
    (P : ChainFactorization.MemberLegs S' X)
    (hP : ∀ a i, (⟨_, P.1 a i⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩) (a : J)
    (i : Fin (S.obj ⟨a⟩).card) :
    (⟨_, (h ▸ P : ChainFactorization.MemberLegs S X).1 a i⟩ : Σ A : SnglrInfty, A ⟶ X) =
      ⟨X, 𝟙 X⟩ := by
  subst h
  exact hP a i

/-- The identities on the vertex of a manifold. -/
def idCocone (X : SnglrInfty) :
    ChainFactorization.StrictCocone
      (yonedaEquiv.symm (snglrNerve.vertex X) : (Δ[0] : SSet.{1}) ⟶ snglrNerve) X where
  leg _ _ _ := 𝟙 X
  leg_map _ _ _ := rfl
  comm d k a b d' w := by
    have h := vertex_value (X := X) k a b w
    simp only [Sigma.mk.injEq] at h
    obtain ⟨-, h⟩ := h
    refine (congrArg (sComp _) (constSimplex_id X d')).trans ((sComp_id _).trans ?_)
    exact (eq_of_heq (Sigma.mk.inj (eq_of_heq h)).2).trans (constSimplex_id X d').symm

/-- A family with one member is the family of that member. -/
theorem fam_eq_single (F : SnglrFam) (h : F.card = 1) :
    F = SnglrFam.single (F.mem ⟨0, h.symm ▸ Nat.one_pos⟩) := by
  obtain ⟨n, mem⟩ := F
  obtain rfl : n = 1 := h
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg mem (Subsingleton.elim (α := Fin 1) i _))

variable {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
  {f : C(BManifold.Points M, ℝ)} (hf : ∀ p, f p ∈ Set.Icc (-1 : ℝ) 1)

include hf in
theorem onManifold_mem (x : (manifoldOf M).space.carrier) :
    onManifold M f x ∈ Set.Icc (-1 : ℝ) 1 :=
  hf _

/-- The preimages with the structures restricted from the manifold. -/
def collarMfld : (IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).1 ⟶ BManifold.mfldTensor B ⊤ :=
  ChainFactorization.preimageMfld (onManifold_mem hf) (manifoldStructure M)

/-- The inclusions of the preimages in the manifold. -/
def collarCylinder :
    nerve (IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤ :=
  ChainFactorization.preimageCylinder (onManifold_mem hf) (manifoldStructure M)

/-- Restricted structures depend only on the functor and the embeddings. -/
theorem restrictStructure_congr {D : Type 1} [Category.{0} D] {G G' : D ⥤ SnglrFam} (h : G = G')
    {X : SnglrInfty} (e : ∀ (U : D) (i : Fin (G.obj U).card), (G.obj U).mem i ⟶ X) {he}
    (e' : ∀ (U : D) (i : Fin (G'.obj U).card), (G'.obj U).mem i ⟶ X) {he'}
    (hl : ∀ U, HEq (e U) (e' U)) (g : BManifold.BStructure B X)
    {C : ∀ (Y : Type) [TopologicalSpace Y], Prop} {hG hG'} :
    ChainFactorization.restrictStructure (P := C) G e he g hG =
      ChainFactorization.restrictStructure G' e' he' g hG' := by
  subst h
  obtain rfl : e = e' := funext fun U => eq_of_heq (hl U)
  rfl

/-- The cylinder of a nerve starts at the nerve. -/
theorem ι₀_nerveCylinder (D : Type 1) [Category.{0} D] :
    ι₀ ≫ ChainFactorization.nerveCylinder D =
      nerveMap (((Functor.const D).obj (0 : Fin 2)).prod' (𝟭 D)) := by
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The cylinder of a nerve ends at the nerve. -/
theorem ι₁_nerveCylinder (D : Type 1) [Category.{0} D] :
    ι₁ ≫ ChainFactorization.nerveCylinder D =
      nerveMap (((Functor.const D).obj (1 : Fin 2)).prod' (𝟭 D)) := by
  ext d σ
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

include hf in
/-- The algebra of a collar-gluing lies over pointed finite sets: a family of subsets goes to a
family with as many members. -/
theorem collarMfld_proj :
    collarMfld hf ≫ BManifold.mfldTensor.proj B ⊤ =
      (IntervalOp.{0} (Set.Icc (-1 : ℝ) 1)).2 := by
  exact ChainFactorization.restrictStructure_proj _ _ _ _ fun _ _ => trivial

include hf in
/-- The inclusions start at the values of the algebra on single subsets. -/
theorem ι₀_collarCylinder :
    ι₀ ≫ collarCylinder hf =
      nerveMap (IntervalOp.Disc.single.{0} (Set.Icc (-1 : ℝ) 1)) ≫ collarMfld hf := by
  rw [collarCylinder, ChainFactorization.preimageCylinder, ← Category.assoc, ι₀_nerveCylinder,
    ChainFactorization.restrictStructure_naturality]
  refine Eq.trans ?_ (ChainFactorization.restrictStructure_naturality _ _ _ _
    (fun _ _ => trivial) _).symm
  refine restrictStructure_congr ?_ _ _ (fun U => HEq.rfl) _
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun U V a => heq_of_eq (Category.id_comp _)

/-- The only member of a manifold has its structure. -/
theorem lift_markedVertex (v : snglrMarkedNerve _⦋0⦌) (hv : v = markedVertex M) (h) :
    (M.1.lift (𝟙 _) v h).1 =
      (⟨yonedaEquiv.symm (snglrNerve.vertex (manifoldOf M)),
        manifoldStructure M⟩ : BManifold B) := by
  subst hv
  exact (ChainFactorization.structureOfVertex_spec _ _).symm

/-- A cylinder of families over a manifold, with the restricted structures, ends at the manifold if
it ends at the identities of the manifold. -/
theorem ι₁_restrictStructure {D : Type 1} [Category.{0} D] (U₀ : D) {T : Fin 2 × D ⥤ SnglrFam}
    {e : ∀ p (i : Fin (T.obj p).card), (T.obj p).mem i ⟶ manifoldOf M} {he}
    (hT : ((Functor.const D).obj (1 : Fin 2)).prod' (𝟭 D) ⋙ T =
      (Functor.const D).obj (SnglrFam.single (manifoldOf M)))
    (hl : ∀ U, HEq (e (1, U)) (fun _ : Fin 1 => 𝟙 (manifoldOf M))) :
    ι₁ ≫ ChainFactorization.nerveCylinder D ≫ ChainFactorization.restrictStructure T e he
      (manifoldStructure M) (fun _ _ => trivial) = SSet.const M.1 := by
  let X := manifoldOf M
  let G₁ : D ⥤ SnglrFam := (Functor.const D).obj (SnglrFam.single X)
  have he : ∀ {U U' : D} (a : U ⟶ U') (i : Fin (G₁.obj U).card) (j : Fin (G₁.obj U').card)
      (h : SnglrFam.HomSimplex.index (G₁.map a) i = some j),
      (SnglrFam.HomSimplex.map (G₁.map a) i j h : X ⟶ X) ≫ (𝟙 X) = 𝟙 X := fun {U U'} a i j h =>
    ChainFactorization.IsOver.id (F := SnglrFam.single X) (fun _ => 𝟙 X) i j h
  have e₁ : ι₁ ≫ ChainFactorization.nerveCylinder D ≫ ChainFactorization.restrictStructure T e ‹_›
        (manifoldStructure M) (fun _ _ => trivial) =
      ChainFactorization.restrictStructure (P := ⊤) G₁ (fun _ _ => 𝟙 X) @he
        (manifoldStructure M) fun _ _ => trivial := by
    rw [← Category.assoc, ι₁_nerveCylinder, ChainFactorization.restrictStructure_naturality]
    exact restrictStructure_congr hT _ _ (fun U => hl U) _
  have e₂ : ChainFactorization.restrictStructure (P := ⊤) G₁ (fun _ _ => 𝟙 X) @he
        (manifoldStructure M) (fun _ _ => trivial) =
      nerveMap ((Functor.const D).obj U₀) ≫ ChainFactorization.restrictStructure G₁ (fun _ _ => 𝟙 X)
        @he (manifoldStructure M) fun _ _ => trivial := by
    refine Eq.trans ?_ (ChainFactorization.restrictStructure_naturality _ _ _ _
      (fun _ _ => trivial) _).symm
    exact restrictStructure_congr (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl)
      _ _ (fun U => HEq.rfl) _
  refine (e₁.trans e₂).trans ?_
  rw [nerveMap_const]
  refine (const_comp _ _).trans (congrArg SSet.const ?_)
  have hX : BManifold.familyOf M.1 = SnglrFam.single X :=
    fam_eq_single _ (familyOf_card M)
  have hb : M.1.base = famVertex (SnglrFam.single X) := by
    obtain ⟨F, hF⟩ := exists_eq_famVertex M.1.base
    rw [hF, ← hX]
    exact congrArg famVertex (congrArg (fun S : snglrTensorNerve _⦋0⦌ => S.obj ⟨⟨0⟩⟩) hF).symm
  refine vertex_ext (isDiscreteOver_famVertex (SnglrFam.single X)) ?_ hb fun v h₁ h₂ =>
    Subtype.ext ?_
  · exact congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  have hv : v = markedVertex M := by
    obtain ⟨i, rfl⟩ := exists_ptVertex (SnglrFam.single X) v (h₂.trans (by
      rw [hb, Functor.map_id_apply]))
    refine (ChainFactorization.eq_vertexOf (C := SnglrFamPt) _).trans
      (congrArg CoherentNerve.vertexOf ?_)
    have key : ∀ (F : SnglrFam) (h : F = SnglrFam.single X) (a : Fin F.card)
        (b : Fin (SnglrFam.single X).card), (⟨SnglrFam.single X, b⟩ : SnglrFamPt) = ⟨F, a⟩ := by
      rintro _ rfl a b
      exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)
    exact key _ hX _ i
  rw [lift_markedVertex v hv h₂]
  have hm : (yonedaEquiv.symm (snglrMarkedNerve.member.app (op ⦋0⦌) v) :
      (Δ[0] : SSet.{1}) ⟶ snglrNerve) = yonedaEquiv.symm (snglrNerve.vertex X) := by
    rw [hv]
    exact congrArg yonedaEquiv.symm ((ChainFactorization.eq_vertexOf (C := SnglrInfty) _).trans
      (ChainFactorization.eq_vertexOf (C := SnglrInfty) (snglrNerve.vertex X)).symm)
  refine BManifold.lifts_ext hm ?_
  refine (ChainFactorization.pushBasics_congr hm _ (idCocone X) (fun d x a => ?_) _).trans ?_
  · exact legs_transport (J := ULift.{0} (Fin 1))
        (S := snglrMarkedNerve.forget.app (op ⦋0⦌) v) h₁
      ((ChainFactorization.chainLegs G₁ (fun _ _ => 𝟙 X) @he (op ⦋0⦌) (nerveEquiv.symm U₀)).2.comap
        (𝟙 (op ⦋0⦌) : op ⦋0⦌ ⟶ op ⦋0⦌).unop.toOrderHom.uliftMap)
      (fun _ _ => rfl) ((stdSimplex.objEquiv x).toOrderHom.uliftMap a)
      (v.obj ⟨(stdSimplex.objEquiv x).toOrderHom.uliftMap a⟩).idx
  · rw [pushBasics_eq_id (idCocone X) fun _ _ _ => rfl, Category.id_comp]


include hf in
/-- The inclusions end at the glued manifold, with the structure that it has. -/
theorem ι₁_collarCylinder : ι₁ ≫ collarCylinder hf = SSet.const M.1 :=
  ι₁_restrictStructure (D := IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1))
    ⟨⟨∅, IntervalOp.isDiscLike_empty _⟩⟩
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Category.id_comp _))
    fun _ => HEq.rfl

include hf in
/-- The algebra and the inclusions are by embeddings. -/
theorem isByEmbeddings_collar :
    BManifold.IsByEmbeddings B (collarMfld hf) ∧
      BManifold.IsByEmbeddings B (collarCylinder hf) :=
  ⟨⟨nerveMap (ChainFactorization.preimageFamilies (onManifold_mem hf)), rfl⟩,
    ⟨ChainFactorization.nerveCylinder _ ≫
      nerveMap (transformationFunctor (ChainFactorization.preimagesTo (onManifold_mem hf))), rfl⟩⟩

/-- The value on a family of subsets is the family of their preimages. -/
theorem familyOf_collarMfld (F : IntervalOp.Fam.{0} (Set.Icc (-1 : ℝ) 1)) :
    BManifold.familyOf ((collarMfld hf).app _ (nerveEquiv.symm F)) =
      ⟨F.card, fun i => ChainFactorization.preimagePiece (onManifold_mem hf) (F.down.2 i).2⟩ :=
  rfl

include hf in
/-- The inclusions have one member. -/
theorem index_transformationFunctor :
    transformationFunctor (ChainFactorization.preimagesTo (onManifold_mem hf)) ⋙
        SnglrFam.indexFunctor =
      (Functor.const _).obj (FinPtd.of.{1} 1) := by
  refine CategoryTheory.Functor.ext (fun ⟨a, U⟩ => ?_) fun ⟨a, U⟩ ⟨b, V⟩ g => ?_
  · fin_cases a <;> rfl
  · fin_cases a <;> fin_cases b
    on_goal 3 => exact absurd (leOfHom g.1 : (1 : Fin 2) ≤ 0) (by decide)
    all_goals
      funext i
      rfl

include hf in
/-- The inclusions lie over the pointed set with one element. -/
theorem collarCylinder_proj :
    collarCylinder hf ≫ BManifold.mfldTensor.proj B ⊤ = SSet.const (NFin.pt.{1} 1) := by
  rw [collarCylinder, ChainFactorization.preimageCylinder, Category.assoc]
  refine (congrArg (ChainFactorization.nerveCylinder _ ≫ ·)
    ((ChainFactorization.restrictStructure_proj _ _ _ _ fun _ _ => trivial).trans
      ((congrArg nerveMap (index_transformationFunctor hf)).trans (nerveMap_const _)))).trans ?_
  exact (comp_const _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The inclusions in the `∞`-category of manifolds. -/
def collarOver : nerve (IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
    (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) :=
  Subcomplex.lift (collarCylinder hf) (by
    rintro d _ ⟨σt, rfl⟩
    have h := ConcreteCategory.congr_hom (congr_app (collarCylinder_proj hf) d) σt
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    exact h.symm)

include hf in
theorem ι₁_collarOver : ι₁ ≫ collarOver hf = SSet.const M :=
  (cancel_mono (underlying (BManifold.mfldTensor.proj B ⊤)).ι).1
    ((ι₁_collarCylinder hf).trans
      (const_comp M (underlying (BManifold.mfldTensor.proj B ⊤)).ι).symm)

/-- The preimages as objects over the manifold. -/
def collarSlice : nerve (IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) ⟶
    altSliceOver (SSet.yonedaEquiv.symm M) :=
  toSlice (collarOver hf) (ι₁_collarOver hf)

/-- The edge of a preimage over the manifold is its inclusion. -/
theorem overEdge_collarSlice (U : IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)) :
    (BManifold.overEdge M ((collarSlice hf).app _ (nerveEquiv.symm U))).1.base =
      famEdge (singleHom (ChainFactorization.preimageIncl (onManifold_mem hf) U.down.2)) := by
  change (CoherentNerve.ofNerve SnglrFam).app _ ((nerveMap
    (transformationFunctor (ChainFactorization.preimagesTo (onManifold_mem hf)))).app _
      ((ChainFactorization.nerveCylinder _).app _ _)) = _
  refine congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) ?_
  exact ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm

include hf in
/-- The preimages with the structures restricted from the manifold, and their inclusions, are an
algebra of a collar-gluing. -/
theorem isCollarAlgebra_collarMfld (hgl : BManifold.IsCollarGluing M f) :
    BManifold.IsCollarAlgebra M f (collarMfld hf) (collarSlice hf) := by
  refine ⟨hgl, collarMfld_proj hf, ?_, fun U => ?_, (isByEmbeddings_collar hf).1,
    fun e he => ?_, ?_⟩
  · refine Eq.trans ?_ (ι₀_collarCylinder hf)
    have h : collarSlice hf ≫ altSliceOver.forget _ = ι₀ ≫ collarOver hf := by
      rw [← toSlice_cocone (collarOver hf) (ι₁_collarOver hf), ι₀_comp_assoc,
        altSliceOver.ι₀_cocone]
      rfl
    rw [← Category.assoc, h]
    rfl
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective U
    refine (overRange_of_famEdge M _ _ (overEdge_collarSlice hf U)).trans ?_
    rw [Equiv.apply_symm_apply]
    refine Set.ext fun ⟨i, x⟩ => ⟨?_, fun h => ?_⟩
    · rintro ⟨z, hz⟩
      rw [← hz]
      exact z.2
    · obtain rfl := eq_onlyMember i
      exact ⟨⟨x, h⟩, rfl⟩
  · obtain ⟨F, G, a, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hcover := (IntervalOp.Fam.isCoCartesianEdge_mk₁_iff a).1 he
    suffices h : SnglrFam.IsExhaustive ((CoherentNerve.underlying
        ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁
          ((ChainFactorization.preimageFamilies (onManifold_mem hf)).map a)))).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))) by
      rw [← nerveMap_app_mk₁] at h
      exact h
    refine Eq.mpr (congrArg SnglrFam.IsExhaustive
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)) fun ⟨j, y⟩ => ?_
    have hy : onManifold M f y.1 ∈ G.mem j := y.2
    rw [hcover j] at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    obtain ⟨hij, hyi⟩ := Set.mem_iUnion.1 hi
    exact ⟨⟨i, ⟨y.1, hyi⟩⟩, hij, Subtype.ext rfl⟩
  · rw [← Category.assoc, collarSlice, toSlice_cocone]
    exact (isByEmbeddings_collar hf).2

omit hf in
/-- An algebra exists for every collar-gluing. -/
theorem exists_isCollarAlgebra (hgl : BManifold.IsCollarGluing M f) :
    ∃ T d, BManifold.IsCollarAlgebra M f T d :=
  ⟨_, _, isCollarAlgebra_collarMfld hgl.1 hgl⟩

end Collar

/-- Non-example: a function that is no collar-gluing, such as the constant function at two or at
zero on the line, has no algebra. -/
theorem not_isCollarAlgebra_const {T d} :
    ¬ BManifold.IsCollarAlgebra (manifold (Conical.euclidean 1)) (ContinuousMap.const _ 0) T d :=
  fun h => not_isCollarGluing_zero h.1

/-- The edge at `k` of a cylinder on `K`. -/
abbrev leg {K W : SSet.{1}} (c : K ⊗ Δ[1] ⟶ W) (k : K _⦋0⦌) : W _⦋1⦌ :=
  c.app _ ((K.σ 0 k, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) : (K ⊗ Δ[1] : SSet.{1}) _⦋1⦌)

/-- A composite with an identity is the morphism composed with it. -/
theorem nerve_δ_one_eq {C : Type 1} [Category.{0} C] {x : (nerve C) _⦋2⦌} {v : (nerve C) _⦋0⦌}
    (h : (nerve C).δ 0 x = (nerve C).σ 0 v) : (nerve C).δ 1 x = (nerve C).δ 2 x := by
  obtain ⟨A, rfl⟩ := ComposableArrows.mk₀_surjective v
  obtain ⟨P, Q, R, f, g, rfl⟩ := ComposableArrows.mk₂_surjective x
  rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  obtain ⟨e₀, e₁, hg⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h
  subst e₀ e₁
  simp only [eqToHom_refl, Category.comp_id] at hg
  subst hg
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq, Category.comp_id]

/-- In a diagram of embeddings over a manifold the embedding at the start of an arrow is the
composite of the arrow and the embedding at its end. -/
theorem leg_eq_of_isByEmbeddings {K : SSet.{1}} {c c' : K ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤}
    (h : BManifold.IsByEmbeddings B c) (h' : BManifold.IsByEmbeddings B c')
    (h₀ : ι₀ ≫ c = ι₀ ≫ c') {m : (BManifold.mfldTensor B ⊤) _⦋0⦌} (h₁ : ι₁ ≫ c = SSet.const m)
    (h₁' : ι₁ ≫ c' = SSet.const m) (ε : K _⦋1⦌) (hε : leg c (K.δ 0 ε) = leg c' (K.δ 0 ε)) :
    (leg c (K.δ 1 ε)).base = (leg c' (K.δ 1 ε)).base := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := h'
  let b := BManifold.toFamilies B
  have key : ∀ {n : SimplexCategoryᵒᵖ} {r r' : K ⊗ Δ[1] ⟶ nerve SnglrFam}
      {c c' : K ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤}
      (_ : r ≫ CoherentNerve.ofNerve SnglrFam = c ≫ b)
      (_ : r' ≫ CoherentNerve.ofNerve SnglrFam = c' ≫ b) {y y' : (K ⊗ Δ[1] : SSet.{1}).obj n},
      c.app n y = c'.app n y' → r.app n y = r'.app n y' := by
    intro n r r' c c' hr hr' y y' hy
    refine CoherentNerve.ofNerve_app_injective SnglrFam n ?_
    refine (ConcreteCategory.congr_hom (congr_app hr n) y).trans ?_
    exact (congrArg (b.app n) hy).trans (ConcreteCategory.congr_hom (congr_app hr' n) y').symm
  let I : (Δ[1] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hI : ∀ (i : Fin 3) (j : Fin 2) (z : (Δ[1] : SSet.{1}) _⦋1⦌),
      (∀ a : Fin 2, j.predAbove (i.succAbove a) = SSet.stdSimplex.objEquiv z a) →
        (Δ[1] : SSet.{1}).δ i ((Δ[1] : SSet.{1}).σ j I) = z := fun i j z h =>
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))
  let t : (K ⊗ Δ[1] : SSet.{1}) _⦋2⦌ := (K.σ 1 ε, (Δ[1] : SSet.{1}).σ 0 I)
  let u : (K ⊗ Δ[1] : SSet.{1}) _⦋2⦌ := (K.σ 0 ε, (Δ[1] : SSet.{1}).σ 1 I)
  have ht₂ : (K ⊗ Δ[1] : SSet.{1}).δ 2 t = (ι₀ : K ⟶ K ⊗ Δ[1]).app _ ε :=
    Prod.ext (SSet.δ_comp_σ_succ_apply 1 ε) (hI 2 0 _ fun i => by fin_cases i <;> rfl)
  have ht₁ : (K ⊗ Δ[1] : SSet.{1}).δ 1 t = (ε, I) :=
    Prod.ext (SSet.δ_comp_σ_self_apply 1 ε) (hI 1 0 _ fun i => by fin_cases i <;> rfl)
  have ht₀ : (K ⊗ Δ[1] : SSet.{1}).δ 0 t = (K.σ 0 (K.δ 0 ε), I) :=
    Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl ε)
      (hI 0 0 _ fun i => by fin_cases i <;> rfl)
  have hu₂ : (K ⊗ Δ[1] : SSet.{1}).δ 2 u = (K.σ 0 (K.δ 1 ε), I) :=
    Prod.ext (SSet.δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) Fin.zero_lt_one ε)
      (hI 2 1 _ fun i => by fin_cases i <;> rfl)
  have hu₁ : (K ⊗ Δ[1] : SSet.{1}).δ 1 u = (ε, I) :=
    Prod.ext (SSet.δ_comp_σ_succ_apply 0 ε) (hI 1 1 _ fun i => by fin_cases i <;> rfl)
  have hu₀ : (K ⊗ Δ[1] : SSet.{1}).δ 0 u = (ι₁ : K ⟶ K ⊗ Δ[1]).app _ ε :=
    Prod.ext (SSet.δ_comp_σ_self_apply 0 ε) (hI 0 1 _ fun i => by fin_cases i <;> rfl)
  have h01 : s.app _ t = s'.app _ t := by
    refine nerve_ext_two ?_ ?_
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ht₂]
      exact key hs hs' (ConcreteCategory.congr_hom (congr_app h₀ _) ε)
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, ht₀]
      exact key hs hs' hε
  have hend : ∀ {r : K ⊗ Δ[1] ⟶ nerve SnglrFam} {c : K ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤}
      (_ : r ≫ CoherentNerve.ofNerve SnglrFam = c ≫ b) (_ : ι₁ ≫ c = SSet.const m),
      r.app _ (K.σ 0 (K.δ 1 ε), I) = r.app _ (ε, I) := by
    intro r c hr hc
    have h := nerve_δ_one_eq (x := r.app _ u)
      (v := r.app _ ((ι₁ : K ⟶ K ⊗ Δ[1]).app _ (K.δ 1 ε))) ?_
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hu₁, hu₂] at h
      exact h.symm
    · rw [← SSet.δ_naturality_apply, hu₀, ← SSet.σ_naturality_apply]
      refine key hr hr ((ConcreteCategory.congr_hom (congr_app hc _) ε).trans ?_)
      rw [← SSet.σ_naturality_apply]
      exact (ConcreteCategory.congr_hom (congr_app hc _) (K.σ 0 (K.δ 1 ε))).symm
  have h := (hend hs h₁).trans ((ht₁ ▸ (SSet.δ_naturality_apply s 1 t).trans
    ((congrArg _ h01).trans (SSet.δ_naturality_apply s' 1 t).symm)).trans (hend hs' h₁').symm)
  exact (ConcreteCategory.congr_hom (congr_app hs _) _).symm.trans
    ((congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) h).trans
      (ConcreteCategory.congr_hom (congr_app hs' _) _))

/-- The ends of an isotopy of embeddings are faces of a triangle of manifolds whose third face is
an identity. -/
theorem exists_triangle {X Y : SnglrInfty} (E : (embeddingSpace X.space Y.space) _⦋1⦌) :
    ∃ S : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋2⦌,
      ((underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 0 S).1.base =
          famEdge (𝟙 (SnglrFam.single Y)) ∧
        ((underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 1 S).1.base =
          famEdge (singleHom (X := X) (Y := Y) ((embeddingSpace X.space Y.space).δ 1 E)) ∧
        ((underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}).δ 2 S).1.base =
          famEdge (singleHom (X := X) (Y := Y) ((embeddingSpace X.space Y.space).δ 0 E)) := by
  let b := BManifold.toFamilies allBasics
  let E' : (SimplicialCategory.sHom (SnglrFam.single X) (SnglrFam.single Y)) _⦋1⦌ :=
    ⟨⟨some, fun _ _ _ => E⟩, fun i i' _ _ _ hne _ =>
      absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩
  obtain ⟨S, h₀, h₁, h₂⟩ := (CoherentNerve.exists_two_simplex_iff
    (singleHom (X := X) (Y := Y) ((embeddingSpace X.space Y.space).δ 1 E))
    (singleHom (X := X) (Y := Y) ((embeddingSpace X.space Y.space).δ 0 E))).2
      ⟨E', (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨x, hx⟩ := (mfldTensor_allBasics (op ⦋2⦌)).2 S
  have hmem : (BManifold.mfldTensor.proj allBasics ⊤).app _ x ∈
      (Subcomplex.ofSimplex (NFin.pt.{1} 1)).obj (op ⦋2⦌) := by
    change snglrTensorNerve.proj.app _ (b.app _ x) ∈ _
    rw [show b.app _ x = S from hx]
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
    refine nerve_ext_two (Eq.trans ?_ ((congrArg _ h₂).symm.trans
      (SSet.δ_naturality_apply snglrTensorNerve.proj 2 S))) (Eq.trans ?_ ((congrArg _ h₀).symm.trans
      (SSet.δ_naturality_apply snglrTensorNerve.proj 0 S)))
    · refine Eq.trans ?_ (proj_famEdge _).symm
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
    · refine Eq.trans ?_ (proj_famEdge _).symm
      exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  refine ⟨⟨x, hmem⟩, ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply b 0 x).trans ((congrArg _ hx).trans h₀)
  · exact (SSet.δ_naturality_apply b 1 x).trans ((congrArg _ hx).trans h₁)
  · exact (SSet.δ_naturality_apply b 2 x).trans ((congrArg _ hx).trans h₂)

/-- The edge of the tautological cocone at an object over a manifold is that object. -/
theorem structureEdge_edge (M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌)
    (s : (altSliceOver (SSet.yonedaEquiv.symm M)) _⦋0⦌) :
    (altSliceOver.structureEdge M s).edge = BManifold.overEdge M s := by
  obtain ⟨h, hs⟩ := altSliceOver.exists_eq_coneVertex M s
  rw [hs, altSliceOver.structureEdge_coneVertex]
  exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

/-- The edge of an identity is degenerate. -/
theorem famEdge_id (F : SnglrFam) :
    famEdge (𝟙 F) = snglrTensorNerve.σ 0 (famVertex F) := by
  refine Eq.trans ?_ (SSet.σ_naturality_apply (CoherentNerve.ofNerve SnglrFam) (n := 0) 0 _)
  exact congrArg _ (nerve.σ₀_mk₀_eq _).symm

/-- An object over a manifold may be moved by an isotopy of its embedding. -/
theorem exists_moved {X Y : SnglrInfty} (E : (embeddingSpace Y.space X.space) _⦋1⦌)
    (s : (altSliceOver (SSet.yonedaEquiv.symm (manifold X))) _⦋0⦌)
    (hs : (BManifold.overEdge (manifold X) s).1.base =
      famEdge (singleHom (X := Y) (Y := X) ((embeddingSpace Y.space X.space).δ 1 E))) :
    ∃ e : Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm (manifold X)),
      e.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = s ∧
        e ≫ altSliceOver.forget _ = SSet.const ((altSliceOver.forget _).app _ s) ∧
          (BManifold.overEdge (manifold X)
              (e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))).1.base =
            famEdge (singleHom (X := Y) (Y := X) ((embeddingSpace Y.space X.space).δ 0 E)) := by
  let W : SSet.{1} := (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1})
  let b := BManifold.toFamilies allBasics
  obtain ⟨S, h₀, h₁, h₂⟩ := exists_triangle E
  have := (isSymmetricMonoidal_mfldTensor_disk allBasics).1
  have : Quasicategory (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) :=
    quasicategory_fibre _ (NFin.pt 1)
  have hinj : ∀ {n : SimplexCategoryᵒᵖ} {a c : W.obj n}, a.1.base = c.1.base → a = c :=
    fun h => Subtype.ext ((mfldTensor_allBasics _).1 h)
  have h₁' : W.δ 1 S = BManifold.overEdge (manifold X) s := hinj (h₁.trans hs.symm)
  have h₀' : W.δ 0 S = W.σ 0 (manifold X) := hinj (h₀.trans ((famEdge_id _).trans
    (SSet.σ_naturality_apply b (n := 0) 0 (manifold X).1).symm))
  let e : SSet.Edge ((altSliceOver.forget (SSet.yonedaEquiv.symm (manifold X))).app _ s)
      (manifold X) :=
    SSet.Edge.mk (W.δ 2 S)
      ((SSet.δ_comp_δ_apply (i := 1) (j := 1) le_rfl S).trans
        ((congrArg (W.δ 1) h₁').trans (δ_one_overEdge _ s)))
      ((SSet.δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le 1) S).trans
        ((congrArg (W.δ 1) h₀').trans (SSet.δ_comp_σ_succ_apply 0 (manifold X))))
  have hc : SSet.Edge.CompStruct e (SSet.Edge.id (manifold X))
      (altSliceOver.structureEdge (manifold X) s) :=
    SSet.Edge.CompStruct.mk S rfl h₀' (h₁'.trans (structureEdge_edge _ s).symm)
  have he := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hc⟩
  have hid : ∀ x : W _⦋0⦌, homotopyHom (SSet.Edge.id x) = 𝟙 _ :=
    fun _ => Truncated.HomotopyCategory.homMk_id _
  obtain ⟨E', hE'⟩ := altSliceOver.exists_edge_of_structureHom (manifold X) (s' := s) e
    (SSet.Edge.id _) (by
      rw [hid, Category.id_comp]
      refine he.symm.trans ?_
      exact (congrArg (_ ≫ ·) (hid _)).trans (Category.comp_id _))
  refine ⟨SSet.yonedaEquiv.symm E'.edge, (yonedaEquiv_symm_app_one _).trans E'.tgt_eq, ?_, ?_⟩
  · refine SSet.yonedaEquiv.injective (Eq.trans ?_ (hE'.trans ?_))
    · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    · exact (congrArg (fun φ : ⦋1⦌ ⟶ (⦋0⦌ : SimplexCategory) => W.map φ.op _)
        (Subsingleton.elim _ _))
  · rw [yonedaEquiv_symm_app_zero, E'.src_eq, ← structureEdge_edge,
      altSliceOver.structureEdge_coneVertex]
    exact h₂

/-- An embedding in the line may be moved by a translation. -/
theorem exists_translated {Y : SnglrInfty} (a : Y ⟶ Conical.euclidean 1) :
    ∃ E : (embeddingSpace Y.space (Conical.euclidean 1)) _⦋1⦌,
      (embeddingSpace Y.space (Conical.euclidean 1)).δ 1 E = a ∧
      ∀ z, (id (((embeddingSpace Y.space (Conical.euclidean 1)).δ 0 E).1 z) :
        EuclideanSpace ℝ (Fin 1)) =
          (id (a.1 z) : EuclideanSpace ℝ (Fin 1)) + EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  obtain ⟨e, he⟩ := exists_translations
  have key : ∀ (i : Fin 2) (z : (Fin 0 → ℝ) × Y.space.carrier),
      (id (((embeddingSpace Y.space (Conical.euclidean 1)).δ i ((embeddingSpace.comp _ _ _).app _
        ((embeddingSpace Y.space (Conical.euclidean 1)).σ 0 a, e))).1 z) :
          EuclideanSpace ℝ (Fin 1)) =
        (id (a.1 z) : EuclideanSpace ℝ (Fin 1)) +
          Topology.simplexMap (SimplexCategory.δ i).toOrderHom z.1 0 •
            EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
    fun i z => (he _ _).trans (congrArg (fun y : EuclideanSpace ℝ (Fin 1) => y + _)
      (congrArg a.1 (Prod.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _) rfl)))
  refine ⟨_, Subtype.ext (funext fun z => (key 1 z).trans ?_), fun z => (key 0 z).trans ?_⟩
  · have h : Topology.simplexMap (SimplexCategory.δ (1 : Fin 2)).toOrderHom z.1 0 = 0 := by
      simp [Topology.simplexMap, SimplexCategory.δ, Fin.succAbove]
    rw [h, zero_smul, add_zero]
    rfl
  · simp [Topology.simplexMap, barycentric, SimplexCategory.δ, Fin.succAbove]

/-- Different embeddings give different edges of families. -/
theorem singleHom_injective {X Y : SnglrInfty} {a b : X ⟶ Y}
    (h : famEdge (singleHom a) = famEdge (singleHom b)) : a = b := by
  obtain ⟨_, _, e⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1
    (CoherentNerve.ofNerve_app_injective SnglrFam _ h)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  have key : ∀ (f g : SnglrFam.single X ⟶ SnglrFam.single Y), f = g → ∀ hf hg,
      f.map (0 : Fin 1) (0 : Fin 1) hf = g.map (0 : Fin 1) (0 : Fin 1) hg := by
    rintro f _ rfl _ _
    rfl
  exact key _ _ e rfl rfl

/-- The leg of the cocone of a diagram over a manifold is its object. -/
theorem leg_cocone {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {K : SSet.{1}} (d : K ⟶ altSliceOver (SSet.yonedaEquiv.symm M)) (k : K _⦋0⦌) :
    leg ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
      (underlying (BManifold.mfldTensor.proj B ⊤)).ι) k = (BManifold.overEdge M (d.app _ k)).1 := by
  rw [← structureEdge_edge]
  refine congrArg (fun s => ((altSliceOver.cocone M).app (op ⦋1⦌)
    (s, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).1) ?_
  exact SSet.σ_naturality_apply d 0 k

/-- Non-example: when the embedding of one piece of the line in the line is moved by a
translation, the inclusions of the pieces commute only up to isotopy, and they are no algebra,
though the pieces and their images are the same. -/
theorem exists_not_isCollarAlgebra_isotopic :
    ∃ (M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌)
      (f : C(BManifold.Points M, ℝ)), ∃ T d d', BManifold.IsCollarAlgebra M f T d ∧
        d' ≫ altSliceOver.forget _ = d ≫ altSliceOver.forget _ ∧
        (∀ U, BManifold.overRange M (d'.app (op ⦋0⦌) U) = BManifold.overRange M (d.app _ U)) ∧
          ¬ BManifold.IsCollarAlgebra M f T d' := by
  let L : SnglrInfty := Conical.euclidean 1
  let D := IntervalOp.Disc.{0} (Set.Icc (-1 : ℝ) 1)
  have hgl := isCollarGluing_one L
  have := (isSymmetricMonoidal_mfldTensor_disk allBasics).1
  have : Quasicategory (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) :=
    quasicategory_fibre _ (NFin.pt 1)
  let U : D := ⟨Set.Ioc 0 1, (IntervalOp.isBasic_Icc_iff.2
    (Or.inr (Or.inr ⟨0, by norm_num, by norm_num, rfl⟩))).isDiscLike⟩
  let V : D := ⟨Set.Ioc (-1) 1, (IntervalOp.isBasic_Icc_iff.2
    (Or.inr (Or.inr ⟨-1, by norm_num, by norm_num, rfl⟩))).isDiscLike⟩
  obtain ⟨E, hE₁, hE₀⟩ :=
    exists_translated (ChainFactorization.preimageIncl (onManifold_mem hgl.1) U.down.2)
  let M := manifold L
  let d := collarSlice hgl.1
  let U' : (nerve D) _⦋0⦌ := nerveEquiv.symm U
  have hA := isCollarAlgebra_collarMfld hgl.1 hgl
  obtain ⟨γ, hγ₁, hγ, hγ₀⟩ := exists_moved (X := L) E (d.app _ U')
    ((overEdge_collarSlice hgl.1 U).trans
      (congrArg (fun a => famEdge (singleHom (Y := L) a)) hE₁.symm))
  have hU : (1 : ℝ) ∈ U.down.1 := ⟨zero_lt_one, le_rfl⟩
  let z : EuclideanSpace ℝ (Fin 1) → (ChainFactorization.preimagePiece (onManifold_mem hgl.1)
    U.down.2).space.carrier := fun x => ⟨x, hU⟩
  have hr : BManifold.overRange M (γ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) =
      BManifold.overRange M (d.app _ U') := by
    rw [hA.2.2.2.1 U', overRange_of_famEdge M _ _ hγ₀]
    refine Set.ext fun p => ⟨fun _ => hU, fun _ => ?_⟩
    obtain ⟨x, rfl⟩ := point_surjective p
    exact ⟨z ((id x : EuclideanSpace ℝ (Fin 1)) - EuclideanSpace.single 0 1),
      congrArg (point (X := L)) ((hE₀ _).trans
        (sub_add_cancel (id x : EuclideanSpace ℝ (Fin 1)) _))⟩
  have he : ∀ k, ∃ e : Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      e.app _ (SSet.stdSimplex.obj₀Equiv.symm 1) = d.app _ k ∧
        e ≫ altSliceOver.forget _ = SSet.const ((d ≫ altSliceOver.forget _).app _ k) ∧
          BManifold.overRange M (e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) =
            BManifold.overRange M (d.app _ k) ∧
          (k = U' → e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) =
            γ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) ∧
          (k ≠ U' → e.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = d.app _ k) := by
    intro k
    by_cases h : k = U'
    · subst h
      exact ⟨γ, hγ₁, hγ, hr, fun _ => rfl, fun h => absurd rfl h⟩
    · exact ⟨SSet.const (d.app _ k), InfinityCat.const_app_vertex _ _, const_comp _ _,
        congrArg _ (InfinityCat.const_app_vertex _ _), fun h' => absurd h' h,
        fun _ => InfinityCat.const_app_vertex _ _⟩
  choose e he₁ he hre heU heV using he
  obtain ⟨d', hd', hs⟩ := FurtherTheory.exists_vertices_replaced d e he₁ he
  refine ⟨M, ContinuousMap.const _ 1, collarMfld hgl.1, d, d', hA, hd',
    fun k => by rw [hs, hre], fun h => ?_⟩
  let ε : (nerve D) _⦋1⦌ :=
    ComposableArrows.mk₁ (show U ⟶ V from ⟨⟨Set.Ioc_subset_Ioc_left (by norm_num)⟩⟩)
  have hV : d'.app _ ((nerve D).δ 0 ε) = d.app _ ((nerve D).δ 0 ε) :=
    (hs _).trans (heV _ fun h => by
      have hVU : V = U := congrArg nerveEquiv h
      have h0 : (0 : ℝ) ∈ U.down.1 :=
        hVU ▸ (show (0 : ℝ) ∈ V.down.1 from ⟨by norm_num, zero_le_one⟩)
      exact lt_irrefl _ h0.1)
  have hε : (nerve D).δ 1 ε = U' := ComposableArrows.ext₀ rfl
  have hι₁ : ∀ d : nerve D ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (BManifold.mfldTensor.proj allBasics ⊤)).ι = SSet.const M.1 := fun d => by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, altSliceOver.ι₁_cocone, const_comp, comp_const]
    rfl
  have key := leg_eq_of_isByEmbeddings hA.2.2.2.2.2.2 h.2.2.2.2.2.2 (by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, ← Category.assoc ι₀, altSliceOver.ι₀_cocone,
        ← Category.assoc, ← Category.assoc, hd']) (hι₁ d) (hι₁ d') ε (by
      rw [leg_cocone, leg_cocone, hV])
  rw [leg_cocone, leg_cocone, hε, hs, heU _ rfl, hγ₀, overEdge_collarSlice hgl.1 U] at key
  have ha := singleHom_injective (Y := L) key
  have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = 0 + EuclideanSpace.single 0 1 :=
    (congrArg (fun b => b.1 ((0 : Fin 0 → ℝ), z 0)) ha).trans (hE₀ _)
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0

/-- Of an algebra the values on the intervals at the two ends are the pieces `f⁻¹[-1, 1)` and
`f⁻¹(-1, 1]`. -/
theorem isCollarAlgebra_pieces {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} (hf : BManifold.IsCollarGluing M f) {T d}
    (h : BManifold.IsCollarAlgebra M f T d) :
    let value := fun (U : Set ℝ) (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) U) =>
      BManifold.overRange M (d.app _ (nerveEquiv.symm ⟨⟨U, hU⟩⟩))
    (∀ hU, value (Set.Ico (-1) 1) hU = {p | f p < 1}) ∧
      ∀ hU, value (Set.Ioc (-1) 1) hU = {p | -1 < f p} := by
  obtain ⟨-, -, -, hr, -⟩ := h
  refine ⟨fun hU => (hr _).trans ?_, fun hU => (hr _).trans ?_⟩
  · exact Set.ext fun p => ⟨fun h => h.2, fun h => ⟨(hf.1 _).1, h⟩⟩
  · exact Set.ext fun p => ⟨fun h => h.1, fun h => ⟨h, (hf.1 _).2⟩⟩

/-- The function of an algebra has values in `[-1, 1]`, and so the manifold is the union of the two
pieces. -/
theorem isCollarAlgebra_union {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} {T d} (h : BManifold.IsCollarAlgebra M f T d) :
    (∀ p, f p ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) (Set.Ico (-1) 1))
        (hV : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) (Set.Ioc (-1) 1)),
        BManifold.overRange M (d.app _ (nerveEquiv.symm ⟨⟨_, hU⟩⟩)) ∪
          BManifold.overRange M (d.app _ (nerveEquiv.symm ⟨⟨_, hV⟩⟩)) = Set.univ := by
  obtain ⟨h₁, h₂⟩ := isCollarAlgebra_pieces h.1 h
  refine ⟨h.1.1, fun hU hV => (congrArg₂ (· ∪ ·) (h₁ hU) (h₂ hV)).trans ?_⟩
  exact Set.eq_univ_of_forall fun p =>
    (lt_or_ge (f p) 1).imp_right fun hp => (by norm_num : (-1 : ℝ) < 1).trans_le hp

/-- Its value on the open interval is the image of a cylinder. -/
theorem isCollarAlgebra_cylinder {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} (hf : BManifold.IsCollarGluing M f) {T d}
    (h : BManifold.IsCollarAlgebra M f T d)
    (hU : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) (Set.Ioo (-1 : ℝ) 1)) :
    ∃ (j : Fin (BManifold.familyOf M.1).card) (X₀ : ConicallySmoothStratifiedSpace)
      (φ : ℝ × X₀.carrier → ((BManifold.familyOf M.1).mem j).space.carrier),
      IsOpenCylinderEmbedding φ ∧ BManifold.overRange M (d.app _ (nerveEquiv.symm ⟨⟨_, hU⟩⟩)) =
        Set.range fun z => (⟨j, φ z⟩ : BManifold.Points M) := by
  obtain ⟨-, -, -, hr, -⟩ := h
  obtain ⟨-, j, X₀, φ, ψ, hφ, -, -, hr', -⟩ := id hf
  exact ⟨j, X₀, φ, hφ, (hr _).trans hr'.symm⟩

/-- Of an algebra the value on a list is the list of the values: a morphism of families of
subsets that keeps each member of its target, that member being a member of the source and the
only one sent there, goes to an exhaustive morphism, so to embeddings onto the target's
members. -/
theorem isCollarAlgebra_inert {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} {T d} (h : BManifold.IsCollarAlgebra M f T d)
    {F G : IntervalOp.Fam.{0} (Set.Icc (-1 : ℝ) 1)} (a : F ⟶ G)
    (ha : ∀ j, ∃ i, a.down.1 i = some j ∧ G.mem j = F.mem i ∧
      ∀ i', a.down.1 i' = some j → i' = i) :
    SnglrFam.IsExhaustive ((CoherentNerve.underlying
        (T.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).base).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))) := by
  refine h.2.2.2.2.2.1 _ ((IntervalOp.Fam.isCoCartesianEdge_mk₁_iff a).2 fun j => ?_)
  obtain ⟨i, hi, hG, hu⟩ := ha j
  rw [hG]
  refine Set.Subset.antisymm
    (Set.subset_iUnion₂ (s := fun i' (_ : a.down.1 i' = some j) => F.mem i') i hi) ?_
  exact Set.iUnion₂_subset fun i' hi' => by rw [hu i' hi']

/-- Of an algebra the members of the value on a list are the values on the members, not only up to
isotopy: a morphism of families with a retraction, such as the inclusion of one member in a list,
goes to embeddings onto the members that they meet. -/
theorem isCollarAlgebra_retract {B : CategoryOfBasics}
    {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} {T d} (h : BManifold.IsCollarAlgebra M f T d)
    {F G : IntervalOp.Fam.{0} (Set.Icc (-1 : ℝ) 1)} (a : F ⟶ G) (r : G ⟶ F) (har : a ≫ r = 𝟙 F) :
    let g := (CoherentNerve.underlying (T.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).base).map
      (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))
    ∀ q i, SnglrFam.HomSimplex.index g i = some q.1 → ∃ p, SendsPoint g p q := by
  obtain ⟨s, hs⟩ := h.2.2.2.2.1
  let S := functorOfNerveMap (J := IntervalOp.Fam.{0} (Set.Icc (-1 : ℝ) 1)) s
  have hS : nerveMap S = s := nerveMap_functorOfNerveMap _
  have e : S.map a ≫ S.map r = 𝟙 _ := by rw [← S.map_comp, har, S.map_id]
  have key : ∀ g : S.obj F ⟶ S.obj G, g = S.map a → ∀ (q : (S.obj G).Pt) (i : Fin (S.obj F).card),
      SnglrFam.HomSimplex.index g i = some q.1 → ∃ p, SendsPoint g p q := by
    rintro _ rfl q i hi
    obtain ⟨p, hp⟩ := exists_sendsPoint (S.map r) q (l := i)
      ((congrArg (fun o => o.bind (SnglrFam.HomSimplex.index (S.map r))) hi).symm.trans
        (congrArg (fun t => SnglrFam.HomSimplex.index t i) e))
    obtain ⟨q', h₁, h₂⟩ := (sendsPoint_comp_iff (S.map a) (S.map r) p p).1
      (e ▸ (sendsPoint_id_iff p p).2 rfl)
    exact ⟨p, h₂.left_unique hp ▸ h₁⟩
  have hb : (T.app (op ⦋1⦌) (ComposableArrows.mk₁ a)).base = famEdge (S.map a) := by
    refine (ConcreteCategory.congr_hom (congr_app hs (op ⦋1⦌))
      (ComposableArrows.mk₁ a)).symm.trans ?_
    rw [← hS]
    exact congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) (nerveMap_app_mk₁ S a)
  rw [hb]
  exact key _ (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)

/-! ### Diagrams of open submanifolds -/

section Submanifolds

variable {M : (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) _⦋0⦌}

/-- Singular manifolds among their families. -/
def singleFunctor : SnglrInfty ⥤ SnglrFam where
  obj := SnglrFam.single
  map := singleHom
  map_id _ := SnglrFam.HomSimplex.ext' rfl fun i j _ _ => by
    obtain rfl : i = j := Subsingleton.elim (α := Fin 1) _ _
    rfl
  map_comp f g := SnglrFam.HomSimplex.ext' rfl fun i j _ h => by
    exact (SnglrFam.compMap_eq (singleHom f) (singleHom g) (i := i) (j := (0 : Fin 1)) (l := j) h
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _))).symm

section Cocone

variable {D : Type 1} [Category.{0} D] {G : D ⥤ SnglrInfty}
  (t : G ⟶ (Functor.const D).obj (manifoldOf M))

/-- The embeddings in the manifold of the two ends of the cylinder of a cocone. -/
def coconeLeg (p : Fin 2 × D) : (transformationFunctor t).obj p ⟶ manifoldOf M :=
  match p with
  | (0, U) => t.app U
  | (1, _) => 𝟙 (manifoldOf M)

theorem coconeLeg_comm {p p' : Fin 2 × D} (a : p ⟶ p') :
    (transformationFunctor t).map a ≫ coconeLeg t p' = coconeLeg t p := by
  obtain ⟨ε, U⟩ := p
  obtain ⟨ε', U'⟩ := p'
  fin_cases ε <;> fin_cases ε'
  · exact (congrArg (· ≫ t.app U') (Category.id_comp (G.map a.2))).trans
      ((t.naturality a.2).trans (Category.comp_id _))
  · exact (Category.comp_id _).trans (Category.comp_id _)
  · exact absurd (leOfHom a.1 : (1 : Fin 2) ≤ 0) (by decide)
  · exact (Category.comp_id _).trans (Category.comp_id _)

/-- The cylinder of a cocone, with the structures restricted from the manifold. -/
def coconeCylinder : nerve D ⊗ Δ[1] ⟶ BManifold.mfldTensor B ⊤ :=
  ChainFactorization.nerveCylinder D ≫
    ChainFactorization.restrictStructure (transformationFunctor t ⋙ singleFunctor)
      (fun p _ => coconeLeg t p) (fun a _ _ _ => coconeLeg_comm t a) (manifoldStructure M)
      fun _ _ => trivial

theorem ι₁_coconeCylinder (U₀ : D) : ι₁ ≫ coconeCylinder t = SSet.const M.1 :=
  ι₁_restrictStructure U₀ (CategoryTheory.Functor.hext (fun _ => rfl) fun U V a => by
    refine heq_of_eq ((congrArg singleFunctor.map ?_).trans (singleFunctor.map_id (manifoldOf M)))
    exact Category.comp_id _) fun U => HEq.rfl

theorem coconeCylinder_proj :
    coconeCylinder t ≫ BManifold.mfldTensor.proj B ⊤ = SSet.const (NFin.pt.{1} 1) := by
  have h : (transformationFunctor t ⋙ singleFunctor) ⋙ SnglrFam.indexFunctor =
      (Functor.const _).obj (FinPtd.of.{1} 1) :=
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => rfl
  rw [coconeCylinder, Category.assoc]
  refine (congrArg (ChainFactorization.nerveCylinder _ ≫ ·)
    ((ChainFactorization.restrictStructure_proj _ _ _ _ fun _ _ => trivial).trans
      ((congrArg nerveMap h).trans (nerveMap_const _)))).trans ?_
  exact (comp_const _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- The cylinder in the `∞`-category of manifolds. -/
def coconeOver : nerve D ⊗ Δ[1] ⟶ (underlying (BManifold.mfldTensor.proj B ⊤) : SSet.{1}) :=
  Subcomplex.lift (coconeCylinder t) (by
    rintro d _ ⟨σt, rfl⟩
    have h := ConcreteCategory.congr_hom (congr_app (coconeCylinder_proj t) d) σt
    exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, h.symm⟩)

theorem ι₁_coconeOver (U₀ : D) : ι₁ ≫ coconeOver t = SSet.const M :=
  (cancel_mono (underlying (BManifold.mfldTensor.proj B ⊤)).ι).1
    ((ι₁_coconeCylinder t U₀).trans
      (const_comp M (underlying (BManifold.mfldTensor.proj B ⊤)).ι).symm)

/-- **A functor to singular manifolds and embeddings with a cocone to a manifold is a diagram of
objects over that manifold by embeddings**, with the images of the cocone. -/
theorem exists_diagram_of_cocone (U₀ : D) :
    ∃ d : nerve D ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      (∀ U : D, BManifold.overRange M (d.app _ (nerveEquiv.symm U)) =
        Set.range fun z =>
          (⟨onlyMember M, (t.app U).1 ((0 : Fin 0 → ℝ), z)⟩ : BManifold.Points M)) ∧
      BManifold.IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (BManifold.mfldTensor.proj B ⊤)).ι) := by
  refine ⟨toSlice (coconeOver t) (ι₁_coconeOver t U₀), fun U => ?_, ?_⟩
  · refine overRange_of_famEdge M (t.app U) _ ?_
    change (CoherentNerve.ofNerve SnglrFam).app _ ((nerveMap
      (transformationFunctor t ⋙ singleFunctor)).app _
        ((ChainFactorization.nerveCylinder _).app _ _)) = _
    refine congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) ?_
    refine ComposableArrows.ext₁ rfl rfl (Eq.trans ?_
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact congrArg singleHom (Category.comp_id (t.app U))
  · rw [← Category.assoc, toSlice_cocone]
    exact ⟨ChainFactorization.nerveCylinder _ ≫
      nerveMap (transformationFunctor t ⋙ singleFunctor), rfl⟩

end Cocone


section Opens

open TopologicalSpace (Opens)

/-- The inclusion of an open submanifold. -/
def openIncl (X : SnglrInfty) (U : Opens X.space.carrier) :
    letI := X.space.paracompactSpace_opens U
    Quiver.Hom (V := SnglrInfty) (X.space.openSubspace U.isOpen) X :=
  letI := X.space.paracompactSpace_opens U
  ⟨_, X.space.isOpenEmbeddingFamily_val U.isOpen (Fin 0 → ℝ)⟩

/-- The open submanifolds of a singular manifold, with their inclusions. -/
def openParts (X : SnglrInfty) : Opens X.space.carrier ⥤ SnglrInfty where
  obj U := letI := X.space.paracompactSpace_opens U; X.space.openSubspace U.isOpen
  map {U V} h :=
    letI := X.space.paracompactSpace_opens U
    letI := X.space.paracompactSpace_opens V
    ⟨_, X.space.isOpenEmbeddingFamily_codRestrict V.isOpen (openIncl X U).2
      fun z => leOfHom h z.2.2⟩
  map_id _ := Subtype.ext (funext fun _ => rfl)
  map_comp _ _ := Subtype.ext (funext fun _ => rfl)

/-- The inclusions in the manifold. -/
def openPartsIncl (X : SnglrInfty) : openParts X ⟶ (Functor.const _).obj X where
  app U := openIncl X U
  naturality _ _ _ := Subtype.ext (funext fun _ => rfl)

/-- The stages of a sequence, as a category with small sets of morphisms. -/
def Stage : Type 1 :=
  ULift.{1} ℕ

instance : Category.{0} Stage :=
  uliftCategory ℕ

/-- The stages of a sequence as those of the nerve of the lifted natural numbers. -/
def toStage : nerve (ULift.{1} ℕ) ⟶ nerve Stage where
  app _ := ↾fun σ => σ ⋙
    { obj := fun k => (ULift.up k.down : ULift.{1} ℕ)
      map := fun {k l} a =>
        homOfLE (X := ℕ) (show k.down ≤ l.down from leOfHom (X := ULift.{1} ℕ) a) }
  naturality _ _ _ := rfl

/-- **Every increasing sequence of open sets of a manifold is a sequence of objects over it by
embeddings**, with the structures restricted from the manifold.  So continuity of a functor is a
condition on all exhausting sequences of open sets. -/
theorem exists_sequence_of_isOpen (U : ℕ → Set (BManifold.Points M)) (hU : ∀ k, IsOpen (U k))
    (hm : Monotone U) :
    ∃ d : nerve (ULift.{1} ℕ) ⟶ altSliceOver (SSet.yonedaEquiv.symm M),
      (∀ k, BManifold.overRange M (d.app _ (nerveEquiv.symm (ULift.up k))) = U k) ∧
      BManifold.IsByEmbeddings B ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫
        (underlying (BManifold.mfldTensor.proj B ⊤)).ι) := by
  let i (x : (manifoldOf M).space.carrier) : BManifold.Points M := ⟨onlyMember M, x⟩
  have hi : Continuous i := @continuous_sigmaMk (Fin (BManifold.familyOf M.1).card)
    (fun i => ((BManifold.familyOf M.1).mem i).space.carrier) _ (onlyMember M)
  let F : Stage ⥤ Opens (manifoldOf M).space.carrier :=
    { obj := fun k => ⟨i ⁻¹' U k.down, (hU _).preimage hi⟩
      map := fun {k l} a => homOfLE fun _ h => hm (leOfHom (X := ℕ) a) h }
  let t : F ⋙ openParts (manifoldOf M) ⟶ (Functor.const Stage).obj (manifoldOf M) :=
    Functor.whiskerLeft F (openPartsIncl (manifoldOf M))
  obtain ⟨d, hd, s, hs⟩ := exists_diagram_of_cocone t (ULift.up 0 : ULift.{1} ℕ)
  refine ⟨toStage ≫ d, fun k => ?_, (toStage ▷ Δ[1]) ≫ s, ?_⟩
  · have e : toStage.app (op ⦋0⦌) (nerveEquiv.symm (ULift.up.{1} k) :
          ComposableArrows (ULift.{1} ℕ) 0) =
        (nerveEquiv.symm ((ULift.up k : ULift.{1} ℕ) : Stage) : ComposableArrows Stage 0) :=
      CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ =>
        Subsingleton.helim (congrArg₂ Quiver.Hom rfl rfl) _ _
    show BManifold.overRange M (d.app _ (toStage.app _ _)) = _
    rw [e]
    refine (hd ((ULift.up k : ULift.{1} ℕ) : Stage)).trans (Set.ext fun ⟨i, x⟩ => ⟨?_, fun h => ?_⟩)
    · rintro ⟨z, hz⟩
      exact hz ▸ z.2
    · obtain rfl := eq_onlyMember i
      exact ⟨⟨x, h⟩, rfl⟩
  · have h := congrArg (fun t => (toStage ▷ Δ[1]) ≫ t) hs
    simp only [← Category.assoc] at h ⊢
    rw [comp_whiskerRight]
    exact h

end Opens

end Submanifolds

/-! ### Excision for nonemptiness -/

/-- A property is symmetric monoidal on all manifolds if a disjoint union of finitely many has it
only if one of them does. -/
theorem isSymMonFunctor_propMap {P : SnglrInfty → Prop}
    {hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y}
    (hsplit : ∀ {ι : Type} [Finite ι] (X : ι → SnglrInfty) (Z : SnglrInfty) (g : ∀ i, X i ⟶ Z),
      Pairwise (Function.onFun Disjoint
        fun i => Set.range fun x => (g i).1 ((0 : Fin 0 → ℝ), x)) →
      ⋃ i, (Set.range fun x => (g i).1 ((0 : Fin 0 → ℝ), x)) = Set.univ → P Z → ∃ i, P (X i)) :
    IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj (propMap P hP) := by
  classical
  refine ⟨propMap_proj _ _, fun e he => ?_⟩
  let b := BManifold.toFamilies allBasics
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : SnglrFam) (f : X ⟶ Y), b.app _ e = famEdge f :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ _⟩
  have hA : (propMap P hP).app _ e = ComposableArrows.mk₁ ((propFunctor P hP).map f) :=
    (congrArg ((propNerve P hP).app _) hf).trans (CoherentNerve.toNerveApp_ofNerve_mk₁ _ f)
  rw [hA]
  refine PropFam.isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  by_contra hno
  have hex : ∀ c, ∃ W : SnglrInfty, ((∀ a, f.index a = some c → ¬ P (X.mem a)) → ¬ P W) ∧
      ∃ g : ∀ a : {a // f.index a = some c}, X.mem a.1 ⟶ W, ∀ t a a', a ≠ a' →
        Disjoint (Set.range fun x => (g a).1 (t, x)) (Set.range fun x => (g a').1 (t, x)) := by
    intro c
    have hd : ∀ (t : Fin 0 → ℝ) (a a' : {a // f.index a = some c}), a ≠ a' →
        Disjoint (Set.range fun x => (f.map a.1 c a.2).1 (t, x))
          (Set.range fun x => (f.map a'.1 c a'.2).1 (t, x)) := fun t a a' hne =>
      f.disjoint _ _ c a.2 a'.2 (fun h => hne (Subtype.ext h)) t
    by_cases h : ∀ a, f.index a = some c → ¬ P (X.mem a)
    · let e := fun a : {a // f.index a = some c} => fun x =>
        (f.map a.1 c a.2).1 ((0 : Fin 0 → ℝ), x)
      have he : ∀ a, IsOpenEmbedding (e a) := fun a => isOpenEmbedding_hom _
      have hU : IsOpen (⋃ a, Set.range (e a)) := isOpen_iUnion fun a => (he a).isOpen_range
      have : ParacompactSpace (⋃ a, Set.range (e a) : Set (Y.mem c).space.carrier) :=
        paracompactSpace_iUnion_range he fun a a' hne => hd _ a a' hne
      have hm : ∀ (a : {a // f.index a = some c}) z,
          (f.map a.1 c a.2).1 z ∈ ⋃ a, Set.range (e a) := fun a z =>
        Set.mem_iUnion.2 ⟨a, z.2, congrArg (fun t => (f.map a.1 c a.2).1 (t, z.2))
          (Subsingleton.elim _ _)⟩
      let g : ∀ a : {a // f.index a = some c}, X.mem a.1 ⟶ (Y.mem c).space.openSubspace hU :=
        fun a => ⟨fun z => ⟨(f.map a.1 c a.2).1 z, hm a z⟩,
          (Y.mem c).space.isOpenEmbeddingFamily_codRestrict hU (f.map a.1 c a.2).2 (hm a)⟩
      have hg : ∀ t a a', a ≠ a' →
          Disjoint (Set.range fun x => (g a).1 (t, x)) (Set.range fun x => (g a').1 (t, x)) := by
        refine fun t a a' hne => Set.disjoint_left.2 ?_
        rintro z ⟨x, rfl⟩ ⟨x', hx'⟩
        exact Set.disjoint_left.1 (hd t a a' hne) ⟨x, rfl⟩ ⟨x', congrArg Subtype.val hx'⟩
      refine ⟨(Y.mem c).space.openSubspace hU, fun _ hZ => ?_, g, hg⟩
      obtain ⟨a, ha⟩ := hsplit _ _ g (fun a a' hne => hg 0 a a' hne)
        (Set.eq_univ_of_forall fun ⟨z, hz⟩ => by
          obtain ⟨a, x, rfl⟩ := Set.mem_iUnion.1 hz
          exact Set.mem_iUnion.2 ⟨a, x, rfl⟩) hZ
      exact h a.1 a.2 ha
    · exact ⟨Y.mem c, fun h' => absurd h' h, fun a => f.map a.1 c a.2, hd⟩
  choose W hW k hk using hex
  let Z : SnglrFam := ⟨Y.card, W⟩
  let g : X ⟶ Z := ⟨⟨f.index, fun a c h => k c ⟨a, h⟩⟩, fun a a' c h h' hne t =>
    hk c t ⟨a, h⟩ ⟨a', h'⟩ fun e => hne (congrArg Subtype.val e)⟩
  obtain ⟨u, hu⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 (famEdge g)
  have hu₁ : (BManifold.mfldTensor allBasics ⊤).δ 1 u = (BManifold.mfldTensor allBasics ⊤).δ 1 e :=
    (mfldTensor_allBasics (op ⦋0⦌)).1 (((SSet.δ_naturality_apply b 1 u).trans
      ((congrArg _ hu).trans (δ_famEdge g).1)).trans ((SSet.δ_naturality_apply b 1 e).trans
        ((congrArg _ hf).trans (δ_famEdge f).1)).symm)
  let α : FinPtd.of.{1} X.card ⟶ FinPtd.of Y.card := f.index
  let τ : NFin.{1} _⦋2⦌ := ComposableArrows.mk₂ α (𝟙 _)
  have hpe : (BManifold.mfldTensor.proj allBasics ⊤).app _ e = ComposableArrows.mk₁ α :=
    (congrArg (snglrTensorNerve.proj.app _) hf).trans (proj_famEdge f)
  obtain ⟨σ, h₂, h₁, hσ⟩ := he.exists_two_simplex u hu₁ τ
    ((nerve.δ₂_mk₂_eq _ _).trans hpe.symm) (by
      refine (nerve.δ₁_mk₂_eq _ _).trans ?_
      refine Eq.trans ?_ ((congrArg (snglrTensorNerve.proj.app _) hu).trans (proj_famEdge g)).symm
      exact congrArg ComposableArrows.mk₁ (Category.comp_id α))
  let d := (snglrTensorNerve).δ 0 (b.app _ σ)
  have hd₁ : snglrTensorNerve.δ 1 d = famVertex Y := by
    refine ((SSet.δ_comp_δ_apply (S := snglrTensorNerve) (i := (0 : Fin 2)) (j := 1) (by decide)
      (b.app _ σ)).symm.trans (congrArg _ ?_)).trans (δ_famEdge f).2
    exact ((SSet.δ_naturality_apply b 2 σ).symm.trans
      (congrArg (fun w => b.app _ w) h₂)).trans hf
  have hd₀ : snglrTensorNerve.δ 0 d = famVertex Z := by
    refine ((SSet.δ_comp_δ_apply (S := snglrTensorNerve) (i := (0 : Fin 2)) (j := 0) le_rfl
      (b.app _ σ)).symm.trans (congrArg _ ?_)).trans (δ_famEdge g).2
    exact ((SSet.δ_naturality_apply b 1 σ).symm.trans
      (congrArg (fun w => b.app _ w) h₁)).trans hu
  obtain ⟨h, hh⟩ := exists_hom_of_edge hd₁ hd₀
  have hidx : h.index = some := by
    have h' : ComposableArrows.mk₁ (show FinPtd.of.{1} Y.card ⟶ FinPtd.of Z.card from h.index) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} Y.card)) := by
      refine (proj_famEdge h).symm.trans ((congrArg (snglrTensorNerve.proj.app _) hh.symm).trans ?_)
      refine (SSet.δ_naturality_apply snglrTensorNerve.proj 0 _).trans ?_
      exact (congrArg (NFin.{1}.δ 0) hσ).trans (nerve.δ₀_mk₂_eq _ _)
    obtain ⟨_, _, h''⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h'
    simp only [eqToHom_refl, Category.comp_id] at h''
    exact h''
  exact hW j (fun a ha hPa => hno ⟨a, ha, hPa⟩) (hP (h.map j j (congrFun hidx j)) hj)

/-- Nonemptiness is symmetric monoidal. -/
theorem isSymMonFunctor_propInhab :
    IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj
      (propMap Inhab inhab_mono) :=
  isSymMonFunctor_propMap fun X Z g _ hZ ⟨z⟩ => by
    obtain ⟨i, x, -⟩ := Set.mem_iUnion.1 (hZ.ge (Set.mem_univ z))
    exact ⟨i, ⟨x⟩⟩

/-- Nonemptiness of manifolds restricts to nonemptiness of disks. -/
theorem restrictsTo_inhab :
    BManifold.RestrictsTo PropFam.proj (propMap Inhab inhab_mono) inhabAlg :=
  (restrictsTo_iff _ _).2 ⟨isSymMonFunctor_propInhab, inhabAlg, toHom_inhabAlg.1.trans rfl,
    Edge.id _, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩, ⟨Edge.CompStruct.idComp _⟩⟩

/-- A family as a vertex. -/
abbrev vert {J : Set ℝ} (F : IntervalOp.Fam.{0} J) : (nerve (IntervalOp.Fam.{0} J)) _⦋0⦌ :=
  nerveEquiv.symm F

/-- A map to truth values over pointed finite sets is that of a property of sets as soon as its
values at the disc-like subsets are. -/
theorem eq_ofPred {J : Set ℝ} (φ : Set ℝ → Prop) (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V)
    (H : nerve (IntervalOp.Fam.{0} J) ⟶ nerve PropFam.{1})
    (hp : H ≫ PropFam.proj = IntervalOp.proj J)
    (hs : ∀ U : IntervalOp.Disc.{0} J,
      PropFam.any (nerveEquiv (H.app _ (vert ((IntervalOp.Disc.single J).obj U)))) ↔
        φ U.down.1) :
    H = IntervalOp.ofPred φ hφ := by
  let P (F : IntervalOp.Fam.{0} J) : PropFam.{1} := nerveEquiv (H.app _ (vert F))
  have hc : ∀ F, (P F).card = F.card := fun F => congrArg (fun S => (S.obj 0).down)
    (ConcreteCategory.congr_hom (congr_app hp (op ⦋0⦌)) (vert F))
  have hmono : ∀ {F G : IntervalOp.Fam.{0} J} (m : F ⟶ G) (i : Fin F.card) (j : Fin G.card),
      m.down.1 i = some j → (P F).mem (Fin.cast (hc F).symm i) →
        (P G).mem (Fin.cast (hc G).symm j) := by
    intro F G m i j hij hi
    obtain ⟨A, B, u, hu⟩ := ComposableArrows.mk₁_surjective
      (H.app (op ⦋1⦌) (ComposableArrows.mk₁ m))
    have hA : A = P F := by
      refine Eq.trans ?_ (congrArg (fun S => ComposableArrows.left S)
        (NatTrans.naturality_apply H (SimplexCategory.δ 1).op (ComposableArrows.mk₁ m))).symm
        |>.trans ?_
      · exact (congrArg ComposableArrows.left hu).symm
      · exact congrArg (fun S : (nerve (IntervalOp.Fam.{0} J)) _⦋0⦌ => nerveEquiv (H.app _ S))
          (ComposableArrows.ext₀ rfl)
    have hB : B = P G := by
      refine Eq.trans ?_ (congrArg (fun S => ComposableArrows.left S)
        (NatTrans.naturality_apply H (SimplexCategory.δ 0).op (ComposableArrows.mk₁ m))).symm
        |>.trans ?_
      · exact (congrArg ComposableArrows.right hu).symm
      · exact congrArg (fun S : (nerve (IntervalOp.Fam.{0} J)) _⦋0⦌ => nerveEquiv (H.app _ S))
          (ComposableArrows.ext₀ rfl)
    subst hA hB
    have h1 : ComposableArrows.mk₁ (PropFam.index.map u) =
        ComposableArrows.mk₁ ((IntervalOp.Fam.index J).map m) := by
      refine (nerveMap_app_mk₁ PropFam.index u).symm.trans
        (((congrArg (PropFam.proj.app _) hu.symm).trans
          (ConcreteCategory.congr_hom (congr_app hp _) (ComposableArrows.mk₁ m))).trans ?_)
      exact nerveMap_app_mk₁ (IntervalOp.Fam.index J) m
    obtain ⟨e₁, e₂, h2⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h1
    refine u.2 _ _ ?_ hi
    have h3 := congrFun h2 (Fin.cast (hc F).symm i)
    refine h3.trans ?_
    change ((eqToHom e₁ : _ ⟶ _) (Fin.cast (hc F).symm i)).bind
      (fun a => (m.down.1 a).bind (eqToHom e₂.symm : _ ⟶ _)) = _
    rw [FinPtd.eqToHom_apply]
    change (m.down.1 i).bind _ = _
    rw [hij]
    exact (FinPtd.eqToHom_apply e₂.symm j).trans rfl
  have hmem : ∀ (F : IntervalOp.Fam.{0} J) (i : Fin F.card),
      (P F).mem (Fin.cast (hc F).symm i) ↔ φ (F.mem i) := by
    intro F i
    let S := IntervalOp.Fam.single (F.down.2 i).2
    have hS := hs ⟨F.down.2 i⟩
    let into : S ⟶ F := IntervalOp.Fam.homMk (fun _ => some i)
      ⟨fun a b _ _ _ hne => absurd (Subsingleton.elim a b) hne,
        fun a j h => Option.some_injective _ h ▸ subset_rfl⟩
    let out : F ⟶ S := IntervalOp.Fam.homMk (fun a => if a = i then some (0 : Fin 1) else none)
      ⟨fun a b j ha hb hne => absurd (((Option.ite_none_right_eq_some.1 ha).1).trans
          (Option.ite_none_right_eq_some.1 hb).1.symm) hne,
        fun a j h => (Option.ite_none_right_eq_some.1 h).1 ▸ subset_rfl⟩
    refine Iff.trans ⟨fun h => ?_, fun ⟨a, ha⟩ => ?_⟩ hS
    · exact ⟨_, hmono out i (0 : Fin 1) (if_pos rfl) h⟩
    · exact hmono into (Fin.cast (hc S) a) i rfl ha
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine PropFam.composableArrows_ext ?_ fun a => ?_
  · exact ConcreteCategory.congr_hom (congr_app hp d) s
  · obtain ⟨⟨n⟩⟩ := d
    refine (congrArg (fun S => nerveEquiv S) (NatTrans.naturality_apply H
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op s)).symm.trans ?_
    refine (congrArg (fun S : (nerve (IntervalOp.Fam.{0} J)) _⦋0⦌ => nerveEquiv (H.app _ S))
      (show (nerve (IntervalOp.Fam.{0} J)).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op s =
        vert (s.obj a) from ComposableArrows.ext₀ rfl)).trans ?_
    have key : ∀ (Q : PropFam.{1}) {k : ℕ} (hk : Q.card = k) (p : Fin k → Prop),
        (∀ i, Q.mem (Fin.cast hk.symm i) ↔ p i) → Q = PropFam.of p := by
      rintro ⟨⟨m, q⟩⟩ k rfl p hpq
      exact congrArg PropFam.of (funext fun i => propext (hpq i))
    exact key _ (hc (s.obj a)) _ (hmem (s.obj a))

/-- Over the open interval a collar-gluing takes every value next to one it takes. -/
theorem exists_eq_of_isCollarGluing
    {M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} (hf : BManifold.IsCollarGluing M f)
    {p : BManifold.Points M} (hp : f p ∈ Set.Ioo (-1 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) : ∃ q, f q = r := by
  obtain ⟨-, j, X₀, c, ψ, -, -, -, hrange, hval⟩ := hf
  have hp' : p ∈ Set.range (fun z => (⟨j, c z⟩ : BManifold.Points M)) := by
    rw [hrange]; exact hp
  obtain ⟨⟨t, x⟩, -⟩ := hp' 
  exact ⟨⟨j, c (ψ.symm ⟨r, hr⟩, x)⟩, (hval _ _).trans (by rw [OrderIso.apply_symm_apply])⟩

/-- Having a point above a disc-like subset is an algebra on the interval. -/
theorem isAlgebra_above {M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} (hf : BManifold.IsCollarGluing M f) :
    IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) PropFam.proj.{1}
      (IntervalOp.ofPred (fun U : Set ℝ => (f ⁻¹' U).Nonempty)
        fun _ _ h hU => hU.mono (Set.preimage_mono h)) := by
  refine (FactorizationHomology.IntervalSanity.isAlgebra_ofPred_iff _ _).2
    ⟨IntervalOp.isSymMonFunctor_ofPred _ _ fun I ⟨p, hp⟩ => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact ⟨i, p, hi⟩
  rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ ⟨p, hp⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
  by_cases he : f p ∈ Set.Ioo (-1 : ℝ) 1
  · obtain ⟨r, hrI, hr⟩ : ∃ r ∈ I i, r ∈ Set.Ioo (-1 : ℝ) 1 := by
      rcases IntervalOp.isBasic_Icc_iff.1 (hI i).1 with
        ⟨a, ha, ha', e⟩ | ⟨a, b, ha, hab, hb, e⟩ | ⟨a, ha, ha', e⟩
      · exact ⟨(-1 + a) / 2, e ▸ ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · exact ⟨(a + b) / 2, e ▸ ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      · exact ⟨(a + 1) / 2, e ▸ ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨q, hq⟩ := exists_eq_of_isCollarGluing hf he hr
    exact ⟨q, Set.mem_iUnion.2 ⟨i, (hq.symm ▸ hrI : f q ∈ I i)⟩⟩
  · refine ⟨p, Set.mem_iUnion.2 ⟨i, (hI i).2.2.2 _ hi ?_⟩⟩
    rcases eq_or_lt_of_le (hf.1 p).1 with h | h
    · exact Or.inl (h ▸ ⟨Set.left_mem_Icc.2 (by norm_num), fun y hy => hy.1⟩)
    rcases eq_or_lt_of_le (hf.1 p).2 with h' | h'
    · exact Or.inr (h'.symm ▸ ⟨Set.right_mem_Icc.2 (by norm_num), fun y hy => hy.2⟩)
    · exact absurd ⟨h, h'⟩ he

/-- A property satisfies excision as soon as it is symmetric monoidal and for each collar-gluing
there is a property `φ` of sets of reals, an algebra on the interval, that the two halves of the
interval do not both lack when the manifold has the given property, and that an open submanifold
over `U` gives to `U`. -/
theorem isExcisive_propMap {P : SnglrInfty → Prop} {hP : ∀ {X Y : SnglrInfty}, (X ⟶ Y) → P X → P Y}
    (hs : IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj (propMap P hP))
    (h : ∀ (X : SnglrInfty)
      (f : C(BManifold.Points (manifold X), ℝ)), BManifold.IsCollarGluing (manifold X) f →
        ∃ (φ : Set ℝ → Prop) (hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V),
          IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) PropFam.proj.{1} (IntervalOp.ofPred φ hφ) ∧
          (P X → φ (Set.Ico (-1) 0) ∨ φ (Set.Ioc 0 1)) ∧
          ∀ (Y : SnglrInfty) (g : Y ⟶ X) (U : Set ℝ),
            (Set.range fun y => point (g.1 ((0 : Fin 0 → ℝ), y))) = f ⁻¹' U → (P Y ↔ φ U)) :
    BManifold.IsExcisive allBasics PropFam.proj (propMap P hP) := by
  refine ⟨hs, fun M f hf T d hTd => ?_⟩
  obtain ⟨X, rfl⟩ := exists_eq_manifold M
  obtain ⟨φ, hφ, halg, hglue, hval⟩ := h X f hf
  obtain ⟨-, hT, hd, hr, -⟩ := hTd
  have heq : T ≫ propMap P hP = IntervalOp.ofPred φ hφ := by
    refine eq_ofPred _ _ _ ((Category.assoc _ _ _).trans hT) fun U => ?_
    have hU := ConcreteCategory.congr_hom (congr_app hd (op ⦋0⦌)) (nerveEquiv.symm U)
    obtain ⟨Y, g, hg, hv⟩ := exists_source_hom (d.app _ (nerveEquiv.symm U))
    refine Iff.trans ?_ ((hv P hP).trans (hval Y g _ (hg.symm.trans (hr (nerveEquiv.symm U)))))
    exact iff_of_eq (congrArg (fun z => PropFam.any (nerveEquiv z))
      (congrArg ((propMap P hP).app _) hU.symm))
  have h0 : ι₀ ≫ ((d ▷ Δ[1]) ≫ altSliceOver.cocone (manifold X) ≫ propUnderlying P hP) ≫
      (underlying PropFam.proj.{1}).ι =
        nerveMap (IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ IntervalOp.ofPred φ hφ := by
    refine Eq.trans ?_ ((congrArg (· ≫ propMap P hP) hd).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) heq)))
    simp only [Category.assoc]
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    rfl
  have h1 : ι₁ ≫ (d ▷ Δ[1]) ≫ altSliceOver.cocone (manifold X) ≫ propUnderlying P hP =
      SSet.const ((propUnderlying P hP).app _ (manifold X)) := by
    rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  refine ⟨IntervalOp.reparam (orderIsoIooNegOneOne ℝ) ≫ IntervalOp.ofPred _ hφ, ?_⟩
  rw [heq]
  exact (FactorizationHomology.IntervalSanity.isRelativeTensorProduct_ofPred_iff h0 h1).2
    ⟨FactorizationHomology.IntervalSanity.isModulePair_reparam_comp _ halg,
      fun hv => hglue ((val_manifold P hP X).1 hv)⟩

/-- Nonemptiness satisfies excision. -/
theorem isExcisive_inhab :
    BManifold.IsExcisive allBasics PropFam.proj (propMap Inhab inhab_mono) :=
  isExcisive_propMap isSymMonFunctor_propInhab fun X f hf =>
    ⟨_, _, isAlgebra_above hf, fun ⟨x⟩ => by
      have hb := hf.1 (point x)
      rcases lt_trichotomy (f (point x)) 0 with h | h | h
      · exact Or.inl ⟨point x, hb.1, h⟩
      · obtain ⟨q, hq⟩ := exists_eq_of_isCollarGluing hf (p := point x) (r := 1 / 2)
          (by rw [h]; norm_num) (by norm_num)
        exact Or.inr ⟨q, by show f q ∈ Set.Ioc (0 : ℝ) 1; rw [hq]; norm_num⟩
      · exact Or.inr ⟨point x, h, hb.2⟩,
    fun _ _ _ hU => Set.range_nonempty_iff_nonempty.symm.trans (iff_of_eq (congrArg _ hU))⟩

/-- Nonemptiness is a homology theory. -/
theorem exists_homologyTheory_inhab :
    ∃ F, BManifold.HomologyTheory.toHom (B := allBasics) PropFam.proj F =
      propMap Inhab inhab_mono := by
  refine ⟨⟨⟨homVertexEquiv _ _ (propMap Inhab inhab_mono),
    (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 isSymMonFunctor_propInhab⟩,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩, Equiv.symm_apply_apply _ _⟩
  change BManifold.IsExcisive _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _)) ∧
    BManifold.IsContinuous _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ _))
  rw [Equiv.symm_apply_apply]
  exact ⟨isExcisive_inhab, isContinuous_inhab⟩

/-! ### A functor without excision -/

/-- Having a compact open set which is not a set of isolated points. -/
def CompactPiece (X : SnglrInfty) : Prop :=
  ∃ K : Set X.space.carrier, IsCompact K ∧ IsOpen K ∧ ∃ x ∈ K, ¬ IsOpen ({x} : Set X.space.carrier)

theorem compactPiece_mono {X Y : SnglrInfty} (f : X ⟶ Y) (h : CompactPiece X) : CompactPiece Y := by
  obtain ⟨K, hK, hKo, x, hx, hx'⟩ := h
  have he := isOpenEmbedding_hom f
  exact ⟨_, hK.image he.continuous, he.isOpenMap _ hKo, _, ⟨x, hx, rfl⟩,
    fun ho => hx' ((isOpen_singleton_map_iff he).1 ho)⟩

/-- Having a compact piece is symmetric monoidal: a compact open set in a disjoint union meets each
part in one. -/
theorem isSymMonFunctor_compactPiece :
    IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj
      (propMap CompactPiece compactPiece_mono) := by
  refine isSymMonFunctor_propMap fun X Z g hd hZ ⟨K, hK, hKo, z, hzK, hz⟩ => ?_
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 (hZ.ge (Set.mem_univ z))
  have hg := fun i => isOpenEmbedding_hom (g i)
  have hclosed : IsClosed (Set.range fun x => (g i).1 ((0 : Fin 0 → ℝ), x)) := by
    refine ⟨isOpen_iff_forall_mem_open.2 fun z hzi => ?_⟩
    obtain ⟨j, w, rfl⟩ := Set.mem_iUnion.1 (hZ.ge (Set.mem_univ z))
    have hne : j ≠ i := by rintro rfl; exact hzi ⟨w, rfl⟩
    exact ⟨_, (hd hne).subset_compl_right, (hg j).isOpen_range, ⟨w, rfl⟩⟩
  exact ⟨i, _, (hg i).isInducing.isCompact_preimage hclosed hK, hKo.preimage (hg i).continuous,
    x, hzK, fun ho => hz ((isOpen_singleton_map_iff (hg i)).2 ho)⟩

/-- The angle of a point of a half circle whose height is read in the line. -/
def angle (σ : Bool) (t : ℝ) : ℝ :=
  (if σ then 1 else -1) * (Real.pi / 2 - Real.arctan t)

/-- The coordinate of an angle. -/
def unangle (σ : Bool) (s : ℝ) : ℝ :=
  Real.tan (Real.pi / 2 - (if σ then 1 else -1) * s)

theorem unangle_angle (σ : Bool) (t : ℝ) : unangle σ (angle σ t) = t := by
  cases σ <;> simp [unangle, angle, Real.tan_arctan]

theorem angle_injective (σ : Bool) : Function.Injective (angle σ) :=
  Function.LeftInverse.injective (unangle_angle σ)

theorem angle_bounds (t : ℝ) : 0 < Real.pi / 2 - Real.arctan t ∧
    Real.pi / 2 - Real.arctan t < Real.pi :=
  ⟨by linarith [Real.arctan_lt_pi_div_two t], by linarith [Real.neg_pi_div_two_lt_arctan t]⟩

theorem contDiff_angle (σ : Bool) : ContDiff ℝ (⊤ : ℕ∞) (angle σ) :=
  contDiff_const.mul (contDiff_const.sub Real.contDiff_arctan)

/-- A half of the circle is an open embedding of the line. -/
theorem isOpenEmbedding_half (σ : Bool) : IsOpenEmbedding fun t => Circle.exp (angle σ t) := by
  have hσ : (if σ then 1 else -1 : ℝ) ≠ 0 := by cases σ <;> norm_num
  have h : IsOpenEmbedding (angle σ) :=
    ((Homeomorph.subLeft (Real.pi / 2)).trans (Homeomorph.mulLeft₀ _ hσ)).isOpenEmbedding.comp
      (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl)
  refine .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp h.continuous)
    (fun t u e => h.injective (Conical.eq_of_exp_eq e ?_))
    (isLocalHomeomorph_circleExp.isOpenMap.comp h.isOpenMap)
  have := angle_bounds t
  have := angle_bounds u
  have := Real.pi_le_four
  cases σ <;> simp only [angle] <;> norm_num <;> rw [abs_lt] <;> constructor <;> linarith

/-- The two halves of the circle without the ends of a diameter. -/
def halves (z : ℝ × (SnglrInfty.space (Conical.finiteSet Bool)).carrier) :
    (SnglrInfty.space Conical.circle).carrier :=
  Circle.exp (angle (show Bool from z.2) z.1)

/-- A half of the circle is a chart. -/
theorem half_mem_charts (σ : Bool) {d : ℕ} (hd : d = 0) {L : StratifiedSpace.{0}}
    (b : ConicallySmoothStructure L) (hL : IsEmpty L.carrier) (hb : b.1 < 1) :
    (⟨d + 1, L, b, fun z => halves (z.1 0, σ)⟩ :
      BasicChart ConicallySmoothStructure (Conical.circle).toStratifiedSpace) ∈
        Conical.circle.charts := by
  subst hd
  let τ : BasicChart ConicallySmoothStructure Conical.circle.toStratifiedSpace :=
    ⟨1, L, b, fun z => halves (z.1 0, σ)⟩
  have : IsEmpty τ.link.carrier := hL
  let vec : ℝ → EuclideanSpace ℝ (Fin 1) := CylinderSanity.vec
  let c0 : EuclideanSpace ℝ (Fin 1) → ℝ := fun v => v 0
  have hvec : Continuous vec :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => continuous_id)
  have hproj : IsOpenEmbedding (fun z : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier => c0 z.1) :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ)).isOpenEmbedding.comp
        (Homeomorph.prodUnique _ _).isOpenEmbedding
  have hang : IsOpenEmbedding (fun t => Circle.exp (angle σ t)) := isOpenEmbedding_half σ
  have hemb : IsOpenEmbedding τ.map := hang.comp hproj
  have : CompactSpace τ.link.carrier := inferInstance
  refine Conical.circle.str.mem_charts_of_local τ inferInstance hb
    ⟨hemb, ⟨⟨τ.map, hemb.continuous⟩, ⟨fun _ => WithUpper.toUpper PUnit.unit, continuous_const⟩,
      fun _ => rfl⟩, rfl, ?_⟩ fun z => ?_
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ -
    exact congrArg (fun c => (StratifiedSpace.basicStrat _ τ.link) (x.1, c))
      (Subsingleton.elim x.2 y.2)
  let c := vec (angle σ (c0 z.1))
  let β : BasicChart ConicallySmoothStructure Conical.circle.toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (Conical.arcChart c 1)
  have : IsEmpty β.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  let W : Set (EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier) :=
    {w | vec (angle σ (c0 w.1)) ∈ Metric.ball c 1}
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin 1) => vec (angle σ (c0 v)) :=
    hvec.comp ((contDiff_angle σ).continuous.comp (PiLp.continuous_apply 2 _ 0))
  have hW : IsOpen W := Metric.isOpen_ball.preimage (hcont.comp continuous_fst)
  let e : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier →
      EuclideanSpace ℝ (Fin 1) × OpenCone β.link.carrier :=
    fun w => ((OpenPartialHomeomorph.univBall c 1).symm (vec (angle σ (c0 w.1))), OpenCone.apex)
  let e' : EuclideanSpace ℝ (Fin 1) × OpenCone β.link.carrier →
      EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier :=
    fun y => (vec (unangle σ (OpenPartialHomeomorph.univBall c 1 y.1 0)), OpenCone.apex)
  have hback : ∀ y ∈ β.map ⁻¹' (τ.map '' W), ∃ w ∈ W,
      OpenPartialHomeomorph.univBall c 1 y.1 0 = angle σ (c0 w.1) := by
    rintro y ⟨w, hw, hwy⟩
    refine ⟨w, hw, Conical.eq_of_exp_eq hwy.symm ?_⟩
    have h1 := abs_lt.1 (Conical.abs_univBall_sub_lt c one_pos y.1)
    have h2 : |angle σ (c0 w.1) - c 0| < 1 := by
      have hw' : dist (vec (angle σ (c0 w.1))) c < 1 := hw
      rw [dist_eq_norm] at hw'
      exact (PiLp.norm_apply_le (vec (angle σ (c0 w.1)) - c) 0).trans_lt hw'
    have h2' := abs_lt.1 h2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  refine ⟨β,
    Set.mem_image_of_mem _ (Conical.exists_circle.choose_spec ⟨c, 1, one_pos, le_rfl, rfl⟩),
    W, e, e', hW, Metric.mem_ball_self one_pos, ?_, fun w hw => ?_, ?_, fun y hy => ?_⟩
  · refine smoothOn_of_contDiffOn _ _ hW ?_
    refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp ?_ fun v hv => hv
    have h : ContDiff ℝ (⊤ : ℕ∞) fun v : EuclideanSpace ℝ (Fin 1) => vec (angle σ (c0 v)) :=
      contDiff_piLp' 2 fun _ => (contDiff_angle σ).comp (contDiff_piLp_apply 2)
    exact h.contDiffOn
  · show Circle.exp (OpenPartialHomeomorph.univBall c 1 ((OpenPartialHomeomorph.univBall c 1).symm
      (vec (angle σ (c0 w.1)))) 0) = _
    rw [(OpenPartialHomeomorph.univBall c 1).right_inv
      (OpenPartialHomeomorph.univBall_target c one_pos ▸ hw)]
    rfl
  · have hset : IsOpen (β.map ⁻¹' (τ.map '' W)) :=
      (hemb.isOpenMap W hW).preimage (Conical.circle.str.isOpenEmbedding_map
        (Set.mem_image_of_mem _ (Conical.exists_circle.choose_spec
          ⟨c, 1, one_pos, le_rfl, rfl⟩))).continuous
    refine smoothOn_of_contDiffOn _ _ hset (fun v hv => ?_)
    obtain ⟨w, -, hw⟩ := hback _ hv
    refine (contDiffAt_piLp' 2 fun _ => ?_).contDiffWithinAt
    have hin : ContDiff ℝ (⊤ : ℕ∞) fun v : EuclideanSpace ℝ (Fin 1) =>
        Real.pi / 2 - (if σ then 1 else -1) * OpenPartialHomeomorph.univBall c 1 v 0 :=
      contDiff_const.sub (contDiff_const.mul ((contDiff_piLp_apply 2).comp
        OpenPartialHomeomorph.contDiff_univBall))
    refine ContDiffAt.comp v (Real.contDiffAt_tan.2 ?_) hin.contDiffAt
    rw [show OpenPartialHomeomorph.univBall c 1 v 0 = angle σ (c0 w.1) from hw]
    cases σ <;> simp [angle, (Real.cos_arctan_pos _).ne']
  · obtain ⟨w, -, hw⟩ := hback y hy
    show Circle.exp (angle σ (vec (unangle σ (OpenPartialHomeomorph.univBall c 1 y.1 0)) 0)) = _
    show Circle.exp (angle σ (unangle σ (OpenPartialHomeomorph.univBall c 1 y.1 0))) =
      Circle.exp (OpenPartialHomeomorph.univBall c 1 y.1 0)
    rw [hw, unangle_angle]

/-- The height on the circle, read in the interval. -/
def height : C((SnglrInfty.space Conical.circle).carrier, ℝ) :=
  ⟨fun z => 2 / Real.pi * Real.arcsin ((show Circle from z) : ℂ).re,
    continuous_const.mul (Real.continuous_arcsin.comp (Complex.continuous_re.comp
      continuous_subtype_val))⟩

/-- The height of a point given by its angle. -/
theorem height_exp (s : ℝ) :
    height (Circle.exp s) = 2 / Real.pi * Real.arcsin (Real.cos s) := by
  show 2 / Real.pi * Real.arcsin ((Circle.exp s : ℂ).re) = _
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

theorem height_mem (z : (SnglrInfty.space Conical.circle).carrier) :
    height z ∈ Set.Icc (-1 : ℝ) 1 := by
  show 2 / Real.pi * Real.arcsin _ ∈ _
  have h₁ := Real.neg_pi_div_two_le_arcsin ((show Circle from z) : ℂ).re
  have h₂ := Real.arcsin_le_pi_div_two ((show Circle from z) : ℂ).re
  have := Real.pi_pos
  rw [Set.mem_Icc, div_mul_eq_mul_div, le_div_iff₀ this, div_le_iff₀ this]
  constructor <;> linarith

/-- The height on the halves. -/
theorem height_halves (t : ℝ) (σ : Bool) : height (halves (t, σ)) = squash t := by
  show height (Circle.exp (angle σ t)) = 2 / Real.pi * Real.arctan t
  have : Real.cos (angle σ t) = Real.sin (Real.arctan t) := by
    cases σ <;> simp [angle, Real.cos_pi_div_two_sub, ← Real.cos_neg (Real.arctan t - Real.pi / 2)]
  rw [height_exp, this, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan t).le
    (Real.arctan_lt_pi_div_two t).le]

/-- The height is a collar-gluing of the circle, along two half circles. -/
theorem isCollarGluing_height :
    BManifold.IsCollarGluing (manifold Conical.circle) (onPoints height) := by
  refine ⟨fun p => height_mem p.2, (0 : Fin 1), Conical.finiteSet Bool, halves, squash,
    ⟨?_, fun η hη => ?_, fun _ _ => iff_of_true le_rfl le_rfl⟩, contDiff_squash, deriv_squash_pos,
    ?_, fun t x => ?_⟩
  · refine .of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
    · show Continuous fun z : ℝ × Bool => Circle.exp (angle z.2 z.1)
      exact continuous_prod_of_discrete_right.2 fun σ => (isOpenEmbedding_half σ).continuous
    · rintro ⟨t, σ⟩ ⟨u, τ⟩ (h : Circle.exp (angle σ t) = Circle.exp (angle τ u))
      obtain rfl : σ = τ := by
        by_contra hne
        have him := congrArg (fun z : Circle => (z : ℂ).im) h
        simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, angle] at him
        have := Real.sin_pos_of_pos_of_lt_pi (angle_bounds t).1 (angle_bounds t).2
        have := Real.sin_pos_of_pos_of_lt_pi (angle_bounds u).1 (angle_bounds u).2
        have hs : ∀ x : ℝ, Real.sin (-(Real.pi / 2 - x)) = - Real.sin (Real.pi / 2 - x) :=
          fun x => Real.sin_neg _
        cases σ <;> cases τ
        · exact hne rfl
        · norm_num at him; rw [← neg_sub, Real.sin_neg] at him; linarith
        · norm_num at him; rw [← neg_sub (Real.pi / 2) (Real.arctan u), Real.sin_neg] at him
          linarith
        · exact hne rfl
      rw [(isOpenEmbedding_half σ).injective h]
    · have e : halves '' U = ⋃ σ : Bool,
          (fun t => Circle.exp (angle σ t)) '' {t | (t, σ) ∈ U} := by
        ext z
        constructor
        · rintro ⟨⟨t, σ⟩, h, rfl⟩
          exact Set.mem_iUnion.2 ⟨σ, t, h, rfl⟩
        · intro h
          obtain ⟨σ, t, ht, rfl⟩ := Set.mem_iUnion.1 h
          exact ⟨(t, σ), ht, rfl⟩
      refine (congrArg IsOpen e).mpr ?_
      exact isOpen_iUnion fun σ => (isOpenEmbedding_half σ).isOpenMap _
        (hU.preimage (continuous_id.prodMk continuous_const))
  · have hi := (Conical.finiteSet Bool).str.isOpenEmbedding_map hη
    have hL := Conical.isEmpty_link_of_mem hη
    have hb := (Conical.finiteSet Bool).str.rank_lt_of_mem hη
    obtain ⟨d, L, b, m⟩ := η
    have hd : d = 0 := by
      by_contra h
      let i : Fin d := ⟨0, Nat.pos_of_ne_zero h⟩
      suffices Finite ℕ from not_finite ℕ
      refine Finite.of_injective (β := Bool) (fun n : ℕ =>
        (m (EuclideanSpace.single i (n : ℝ), OpenCone.apex) : Bool)) fun a c hac => ?_
      simpa [BasicChart.dim] using congrArg
        (fun z : EuclideanSpace ℝ (Fin d) × OpenCone L.carrier => z.1 i) (hi.injective hac)
    subst hd
    have : IsEmpty L.carrier := hL
    have hm : ∀ w, m w = m (0, OpenCone.apex) := fun w => congrArg m (Subsingleton.elim _ _)
    have := half_mem_charts (show Bool from m (0, OpenCone.apex)) rfl b hL hb
    have e : (fun w : EuclideanSpace ℝ (Fin 1) × OpenCone L.carrier =>
          halves (w.1 0, m (WithLp.toLp 2 fun i => w.1 i.succ, w.2))) =
        fun w => halves (w.1 0, m (0, OpenCone.apex)) :=
      funext fun w => congrArg (fun x => halves (w.1 0, x)) (hm _)
    exact e.symm ▸ this
  · refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
    · rintro ⟨⟨t, σ⟩, rfl⟩
      show height (halves (t, σ)) ∈ Set.Ioo (-1 : ℝ) 1
      exact Set.mem_of_eq_of_mem (height_halves t σ) (squash t).2
    · obtain ⟨z, rfl⟩ := point_surjective p
      obtain ⟨s, hs₁, hs₂, rfl⟩ : ∃ s, -Real.pi < s ∧ s ≤ Real.pi ∧ Circle.exp s = z :=
        ⟨_, Complex.neg_pi_lt_arg _, Complex.arg_le_pi _, Circle.exp_arg z⟩
      have hp' : height (Circle.exp s) ∈ Set.Ioo (-1 : ℝ) 1 := hp
      rw [height_exp] at hp'
      have hs₀ : s ≠ 0 := by rintro rfl; norm_num [Real.pi_ne_zero] at hp'
      have hsπ : s ≠ Real.pi := by rintro rfl; simp [Real.pi_ne_zero] at hp'
      have hs₂' := lt_of_le_of_ne hs₂ hsπ
      let σ : Bool := decide (0 < s)
      refine ⟨(unangle σ s, σ), congrArg point (congrArg Circle.exp ?_)⟩
      show angle σ (unangle σ s) = s
      rcases lt_or_gt_of_ne hs₀ with h | h
      · simp only [σ, h.not_gt, decide_false, angle, unangle]
        rw [Real.arctan_tan (by norm_num; linarith) (by norm_num; linarith)]
        norm_num
      · simp only [σ, h, decide_true, angle, unangle]
        rw [Real.arctan_tan (by norm_num; linarith) (by norm_num; linarith)]
        norm_num
  · exact height_halves t x

/-- A compact open set of the circle is empty or everything. -/
theorem eq_univ_of_isCompact_isOpen {K : Set Circle} (hK : IsCompact K) (ho : IsOpen K)
    (hne : K.Nonempty) : K = Set.univ :=
  have : PreconnectedSpace Circle := ⟨by
    rw [← Set.range_eq_univ.2 (fun z => ⟨_, Circle.exp_arg z⟩ : Function.Surjective Circle.exp)]
    exact isPreconnected_range Circle.exp.continuous⟩
  IsClopen.eq_univ ⟨hK.isClosed, ho⟩ hne

/-- The whole circle is a compact piece. -/
theorem compactPiece_circle : CompactPiece Conical.circle := by
  refine ⟨Set.univ, isCompact_univ (X := Circle), isOpen_univ, (1 : Circle), trivial,
    fun h => ?_⟩
  have h1 := eq_univ_of_isCompact_isOpen isCompact_singleton h ⟨1, rfl⟩
  have h2 : Circle.exp Real.pi ∈ ({1} : Set Circle) := by rw [h1]; trivial
  rw [Set.mem_singleton_iff] at h2
  have := congrArg (fun z : Circle => (z : ℂ).re) h2
  simp [Circle.coe_exp] at this
  linarith

/-- Having a compact piece is symmetric monoidal and does not satisfy excision: the circle has
one, and the two open halves of a collar-gluing of it have none. -/
theorem not_isExcisive_compactPiece :
    ¬ BManifold.IsExcisive allBasics PropFam.proj
      (propMap CompactPiece compactPiece_mono) := by
  rintro ⟨-, h⟩
  have hf : ∀ p, onPoints height p ∈ Set.Icc (-1 : ℝ) 1 := fun p => height_mem p.2
  have hg := onManifold_mem hf
  obtain ⟨E, hE⟩ := h _ _ isCollarGluing_height _ _
    (isCollarAlgebra_collarMfld hf isCollarGluing_height)
  let φ : Set ℝ → Prop := fun U => ∃ W, ∃ hW : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) W,
    W ⊆ U ∧ CompactPiece (ChainFactorization.preimagePiece hg hW)
  have hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V := fun U V hUV ⟨W, hW, hWU, hc⟩ =>
    ⟨W, hW, hWU.trans hUV, hc⟩
  have heq : collarMfld hf ≫ propMap CompactPiece compactPiece_mono = IntervalOp.ofPred φ hφ := by
    refine eq_ofPred _ _ _ ((Category.assoc _ _ _).trans (collarMfld_proj hf)) fun U => ?_
    refine (propMap_vertex CompactPiece compactPiece_mono (F := (IntervalOp.Disc.single _ ⋙
      ChainFactorization.preimageFamilies hg).obj U) ?_).trans
        ⟨fun ⟨_, hc⟩ => ⟨_, U.down.2, subset_rfl, hc⟩,
        fun ⟨W, hW, hWU, hc⟩ => ⟨(0 : Fin 1),
          compactPiece_mono (ChainFactorization.preimageMap hg hW U.down.2 hWU) hc⟩⟩
    change (CoherentNerve.ofNerve SnglrFam).app _
      ((nerveMap (ChainFactorization.preimageFamilies hg)).app _ _) = _
    exact congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  rw [heq] at hE
  let x := (propUnderlying CompactPiece compactPiece_mono).app _ (manifold Conical.circle)
  have h0 : ι₀ ≫ ((collarSlice hf ▷ Δ[1]) ≫ altSliceOver.cocone (manifold Conical.circle) ≫
      propUnderlying CompactPiece compactPiece_mono) ≫ (underlying PropFam.proj.{1}).ι =
        nerveMap (IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ IntervalOp.ofPred φ hφ := by
    refine Eq.trans ?_ ((congrArg (· ≫ propMap CompactPiece compactPiece_mono)
      (isCollarAlgebra_collarMfld hf isCollarGluing_height).2.2.1).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) heq)))
    simp only [Category.assoc]
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    rfl
  have h1 : ι₁ ≫ (collarSlice hf ▷ Δ[1]) ≫ altSliceOver.cocone (manifold Conical.circle) ≫
      propUnderlying CompactPiece compactPiece_mono = SSet.const x := by
    rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  have key : ∀ W (hW : IntervalOp.IsDiscLike (Set.Icc (-1 : ℝ) 1) W) (q : Circle),
      height q ∉ W → ¬ CompactPiece (ChainFactorization.preimagePiece hg hW) := by
    rintro W hW q hq ⟨K, hK, hKo, a, ha, -⟩
    have he := isOpenEmbedding_hom (ChainFactorization.preimageIncl hg hW)
    have := eq_univ_of_isCompact_isOpen (hK.image he.continuous) (he.isOpenMap _ hKo)
      ⟨_, a, ha, rfl⟩
    obtain ⟨b, -, rfl⟩ := this.symm ▸ Set.mem_univ q
    exact hq b.2
  rcases ((FactorizationHomology.IntervalSanity.isRelativeTensorProduct_ofPred_iff h0 h1).1
    hE).2 ((val_manifold _ _ _).2 compactPiece_circle) with ⟨W, hW, hWU, hc⟩ | ⟨W, hW, hWU, hc⟩
  · refine key W hW (Circle.exp 0) (fun h => ?_) hc
    have h' := (hWU h).2
    rw [height_exp] at h'
    norm_num [Real.pi_ne_zero] at h'
  · refine key W hW (Circle.exp Real.pi) (fun h => ?_) hc
    have h' := (hWU h).1
    rw [height_exp] at h'
    norm_num [Real.pi_ne_zero] at h'

/-! ### The categories of algebras and of homology theories -/

/-- The map underlying an algebra tells algebras apart: nonemptiness and falsity differ on the
point. -/
theorem exists_toHom_ne :
    ∃ a b : (BManifold.AlgDisk allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤).obj _⦋0⦌,
      BManifold.AlgDisk.toHom _ a ≠ BManifold.AlgDisk.toHom _ b := by
  refine ⟨inhabAlg, falseAlg, fun h => ?_⟩
  rw [toHom_inhabAlg.1, toHom_inhabAlg.2] at h
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
  let x : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
  have hv : (nerveEquiv (suppAlgebra.app _ x)).any :=
    (propMap_vertex Inhab inhab_mono hx₀).2 ⟨(0 : Fin 1), ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩
  rw [h] at hv
  exact hv.elim fun _ hi => hi

/-- A chain of families masked by a chain of truth values: a member holds where the chain is at
its later end. -/
def maskArrows {m : ℕ} (s : ComposableArrows PropFam.{1} m) (t : Fin (m + 1) →o Fin 2) :
    ComposableArrows PropFam.{1} m where
  obj i := PropFam.of fun a : Fin (s.obj i).card => t i = 1 ∧ (s.obj i).mem a
  map f := ⟨(s.map f).1, fun a b h ha =>
    ⟨le_antisymm (Fin.le_last _) (ha.1 ▸ t.monotone (leOfHom f) : (1 : Fin 2) ≤ t _),
      (s.map f).2 a b h ha.2⟩⟩
  map_id i := Subtype.ext (by
    have h := congrArg Subtype.val (s.map_id i)
    exact h)
  map_comp f h := Subtype.ext (by
    have e := congrArg Subtype.val (s.map_comp f h)
    exact e)

/-- The transformation from falsity to a map. -/
def growMap {D : SSet.{1}} (g : D ⟶ nerve PropFam.{1}) : D ⊗ Δ[1] ⟶ nerve PropFam.{1} where
  app d := TypeCat.ofHom fun x =>
    maskArrows (g.app d x.1) (SSet.stdSimplex.objEquiv x.2).toOrderHom
  naturality d d' θ := by
    ext x
    change maskArrows (g.app d' (D.map θ x.1))
        (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{1}).map θ x.2)).toOrderHom =
      (nerve PropFam.{1}).map θ
        (maskArrows (g.app d x.1) (SSet.stdSimplex.objEquiv x.2).toOrderHom)
    rw [NatTrans.naturality_apply g θ x.1]
    rfl

/-- An edge of algebras leads from falsity to nonemptiness, and none back. -/
theorem exists_edge_falseAlg_inhabAlg :
    Nonempty (Edge falseAlg inhabAlg) ∧ IsEmpty (Edge inhabAlg falseAlg) := by
  refine ⟨?_, ⟨fun e => ?_⟩⟩
  · let T := FunTensor (BManifold.Disk.proj allBasics ⊤) (PropFam.proj : _ ⟶ NFin.{1})
    let φ := MonoidalClosed.curry (growMap suppAlgebra)
    let w : Fin 2 → ((BManifold.Disk allBasics ⊤ : SSet.{1}) ⟶ nerve PropFam.{1}) :=
      ![allFalse (BManifold.Disk.proj allBasics ⊤), suppAlgebra]
    have hv : ∀ i : Fin 2, φ.app _ (SSet.stdSimplex.obj₀Equiv.symm i) =
        homVertexEquiv _ _ (w i) := fun i => by
      rw [← Equiv.symm_apply_eq, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
        MonoidalClosed.uncurry_curry]
      ext d x
      refine PropFam.composableArrows_ext ?_ fun j => ?_
      · fin_cases i <;> rfl
      · fin_cases i
        · exact congrArg PropFam.of (funext fun a =>
            propext ⟨fun h => zero_ne_one (α := Fin 2) h.1, False.elim⟩)
        · exact congrArg PropFam.of (funext fun a => propext ⟨And.right, fun h => ⟨rfl, h⟩⟩)
    have hq : φ ≫ (ihom _).map PropFam.proj =
        SSet.const (homVertexEquiv _ _ (BManifold.Disk.proj allBasics ⊤)) := by
      rw [← MonoidalClosed.curry_natural_right]
      ext d y
      refine Functor.functorHom_ext fun Y f => ?_
      rfl
    have hT : Subcomplex.range φ ≤ T := by
      rintro d _ ⟨y, rfl⟩
      refine ⟨range_le_fibre _ _ φ hq _ ⟨y, rfl⟩, fun v => ?_⟩
      obtain ⟨i, hi⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective
        ((Δ[1] : SSet.{1}).map v.op y)
      rw [← NatTrans.naturality_apply, ← hi, hv]
      change IsSymMonFunctor _ _ ((homVertexEquiv _ _).symm _)
      rw [Equiv.symm_apply_apply]
      fin_cases i
      exacts [isSymMonFunctor_allFalse _, isSymMonFunctor_suppAlgebra]
    let ψ : (Δ[1] : SSet.{1}) ⟶ T := Subcomplex.lift φ hT
    refine ⟨Edge.mk (SSet.yonedaEquiv ψ) ?_ ?_⟩
    · refine (edge_app _).1.symm.trans ?_
      exact (congrArg (fun f : (Δ[1] : SSet.{1}) ⟶ T =>
        f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (Equiv.symm_apply_apply _ ψ)).trans
        (Subtype.ext (hv 0))
    · refine (edge_app _).2.symm.trans ?_
      exact (congrArg (fun f : (Δ[1] : SSet.{1}) ⟶ T =>
        f.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) (Equiv.symm_apply_apply _ ψ)).trans
        (Subtype.ext (hv 1))
  · let T := FunTensor (BManifold.Disk.proj allBasics ⊤) (PropFam.proj : _ ⟶ NFin.{1})
    obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
    let x : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
      ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
    refine no_transformation_to_false (BManifold.Disk.proj allBasics ⊤)
      (SSet.yonedaEquiv.symm e.edge ≫ T.ι) ?_ suppAlgebra ?_ ?_ x ?_
    · exact comp_map_eq_const _ (fun d y => ((SSet.yonedaEquiv.symm e.edge).app d y).2.1)
    · exact congrArg (T.ι.app (op ⦋0⦌)) ((edge_app e.edge).1.trans e.src_eq)
    · exact congrArg (T.ι.app (op ⦋0⦌)) ((edge_app e.edge).2.trans e.tgt_eq)
    · exact (propMap_vertex Inhab inhab_mono hx₀).2
        ⟨(0 : Fin 1), ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩⟩

/-- An edge of algebras is not enough for a functor to restrict to its end: falsity on manifolds
restricts to falsity on disks, from which an edge leads to nonemptiness, but it does not restrict
to nonemptiness. -/
theorem exists_edge_not_restrictsTo :
    ∃ (F : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1})
      (A A' : (BManifold.AlgDisk allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤).obj _⦋0⦌),
      BManifold.AlgDisk.toHom _ A = (BManifold.Disk allBasics ⊤).ι ≫ F ∧
        BManifold.RestrictsTo PropFam.proj F A ∧ Nonempty (Edge A A') ∧
          ¬ BManifold.RestrictsTo PropFam.proj F A' := by
  refine ⟨allFalse (BManifold.mfldTensor.proj allBasics ⊤), falseAlg, inhabAlg, toHom_inhabAlg.2,
    (restrictsTo_iff _ _).2 ⟨isSymMonFunctor_allFalse _, falseAlg, toHom_inhabAlg.2,
      Edge.id _, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩, ⟨Edge.CompStruct.idComp _⟩⟩,
    exists_edge_falseAlg_inhabAlg.1, fun h => ?_⟩
  obtain ⟨-, A, hA, e, e', -⟩ := (restrictsTo_iff _ _).1 h
  obtain rfl : A = falseAlg := toHom_properties.1 (hA.trans toHom_inhabAlg.2.symm)
  exact exists_edge_falseAlg_inhabAlg.2.false e'

/-- A map of disks that is constant is no algebra: it does not lie over the pointed finite
sets, in which a point and the empty family differ. -/
theorem exists_not_toHom :
    ∃ A : (BManifold.Disk allBasics ⊤ : SSet.{1}) ⟶ nerve PropFam.{1},
      ¬ ∃ a, BManifold.AlgDisk.toHom (B := allBasics) PropFam.proj a = A := by
  obtain ⟨x₁, hx₁, -⟩ := exists_famAll (SnglrFam.single pt)
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll ⟨0, Fin.elim0⟩
  let one : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₁, (mem_disk_allBasics hx₁).2 fun _ => pt_isDisk⟩
  let none : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun i => i.elim0⟩
  refine ⟨SSet.const (suppAlgebra.app _ none), fun h => ?_⟩
  have h' := ((exists_toHom_iff _).1 h).1
  have h₁ : (BManifold.Disk.proj allBasics ⊤).app _ one =
      (BManifold.Disk.proj allBasics ⊤).app _ none := by
    rw [← h']
    rfl
  have h₂ : NFin.pt.{1} 1 = NFin.pt 0 :=
    ((proj_eq_pt hx₁).symm.trans h₁).trans (proj_eq_pt hx₀)
  exact absurd (congrArg (fun S : ComposableArrows FinPtd.{1} 0 => (S.obj 0).card) h₂)
    Nat.one_ne_zero

/-- The empty manifold, without strata: the empty disjoint union. -/
def void : SnglrInfty :=
  Conical.emptySpace

instance : IsEmpty void.space.carrier := inferInstanceAs (IsEmpty PEmpty)

/-- It embeds in every manifold at every parameter in one way. -/
theorem existsUnique_voidEmb (W : SnglrInfty) (n : SimplexCategoryᵒᵖ) :
    ∃! _f : (embeddingSpace void.space W.space).obj n, True := by
  refine ⟨⟨fun z => isEmptyElim (α := void.space.carrier) z.2, ?_⟩, trivial, fun f _ => ?_⟩
  · refine Supplements.isOpenEmbeddingFamily_iff.2 ⟨.of_continuous_injective_isOpenMap
      (continuous_iff_continuousAt.2 fun a => isEmptyElim (α := void.space.carrier) a.2)
      (fun a => isEmptyElim (α := void.space.carrier) a.2)
      (fun s _ => by
        rw [Set.eq_empty_of_isEmpty (α := (Fin n.unop.len → ℝ) × void.space.carrier) s]
        rw [Set.image_empty]
        exact isOpen_empty),
      fun z => isEmptyElim (α := void.space.carrier) z.2,
      fun φ _ _ _ _ _ => isEmptyElim (α := void.space.carrier) (φ.map (0, OpenCone.apex)),
      fun _ _ _ _ ψ _ => isEmptyElim (α := void.space.carrier) (ψ.map (0, OpenCone.apex))⟩
  · exact Subtype.ext (funext fun z => isEmptyElim (α := void.space.carrier) z.2)

/-- The void manifold is a disk. -/
theorem void_isDisk : ∃ M ∈ BManifold.IsDisk allBasics, M.space = void.space := by
  obtain ⟨M, hM⟩ := exists_allBasics_space void
  have : IsEmpty M.space.carrier := by rw [hM]; infer_instance
  exact ⟨M, ⟨PEmpty, inferInstance, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    fun i => i.elim, Set.ext fun x => isEmptyElim (α := M.space.carrier) x⟩, hM⟩

/-- The morphism from the empty family to the void manifold. -/
def fromNone : noFam ⟶ SnglrFam.single void :=
  ⟨⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩

/-- It exhibits the void manifold as the disjoint union of no manifolds. -/
theorem isStrictlyCoCartesian_fromNone :
    CoherentNerve.IsStrictlyCoCartesian SnglrFam.indexFunctor fromNone := by
  intro Z β d x _
  have hx : ∀ a b : (SimplicialCategory.sHom noFam Z).obj d, a = b := fun a b =>
    SnglrFam.HomSimplex.ext' (funext fun i => Fin.elim0 i) fun i => Fin.elim0 i
  refine ⟨⟨⟨β, fun i j _ => (existsUnique_voidEmb (Z.mem j) d).exists.choose⟩,
    fun i i' _ _ _ hne _ => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩,
    ⟨fun _ => rfl, hx _ _⟩, fun y hy => ?_⟩
  exact SnglrFam.HomSimplex.ext' (hy.1 0) fun i j e e' =>
    (existsUnique_voidEmb (Z.mem j) d).unique trivial trivial

/-- The morphisms out of the empty family form a point. -/
instance kanComplex_sHom_noFam (Z : SnglrFam) : KanComplex (SimplicialCategory.sHom noFam Z) := by
  rw [KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := by
    by_cases h : i = 0
    exacts [⟨1, h ▸ by simp⟩, ⟨0, Ne.symm h⟩]
  exact ⟨SSet.yonedaEquiv.symm ((SimplicialCategory.sHom noFam Z).map
    (SimplexCategory.σ (Fin.last n)).op (SSet.yonedaEquiv (f j hj))),
    fun j' hj' => SSet.yonedaEquiv.injective
      (SnglrFam.HomSimplex.ext' (funext fun i => Fin.elim0 i) fun i => Fin.elim0 i)⟩

/-- The functor to truth values with every member true. -/
def trueFunctor : FinPtd.{1} ⥤ PropFam.{1} where
  obj n := PropFam.of fun _ : Fin n.card => True
  map f := ⟨f, fun _ _ _ h => h⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- A map of disks over pointed finite sets need be no algebra: truth at every member takes the
coCartesian edge from the empty family to the void manifold to one that is not coCartesian. -/
theorem exists_over_not_toHom :
    ∃ A : (BManifold.Disk allBasics ⊤ : SSet.{1}) ⟶ nerve PropFam.{1},
      A ≫ PropFam.proj = BManifold.Disk.proj allBasics ⊤ ∧
        ¬ ∃ a, BManifold.AlgDisk.toHom (B := allBasics) PropFam.proj a = A := by
  refine ⟨BManifold.Disk.proj allBasics ⊤ ≫ nerveMap trueFunctor, rfl, fun h => ?_⟩
  let b := BManifold.toFamilies allBasics
  obtain ⟨u, hu⟩ := (mfldTensor_allBasics (op ⦋1⦌)).2 (famEdge fromNone)
  have hu₁ := (SSet.δ_naturality_apply b 1 u).trans ((congrArg _ hu).trans (δ_famEdge fromNone).1)
  have hu₀ := (SSet.δ_naturality_apply b 0 u).trans ((congrArg _ hu).trans (δ_famEdge fromNone).2)
  have humem : u ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋1⦌) := fun v => by
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases i
    · have hx := (vertex_mem_fullSubcomplex_iff (P := BManifold.diskFamilies allBasics ⊤) _).1
        ((mem_disk_allBasics (X := noFam) hu₁).2 fun i => i.elim0)
      exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfldTensor allBasics ⊤).map w.op u ∈
        BManifold.diskFamilies allBasics ⊤) (by ext i; fin_cases i; rfl)).mpr hx
    · have hx := (vertex_mem_fullSubcomplex_iff (P := BManifold.diskFamilies allBasics ⊤) _).1
        ((mem_disk_allBasics hu₀).2 fun _ => void_isDisk)
      exact (congrArg (fun w : ⦋0⦌ ⟶ ⦋1⦌ => (BManifold.mfldTensor allBasics ⊤).map w.op u ∈
        BManifold.diskFamilies allBasics ⊤) (by ext i; fin_cases i; rfl)).mpr hx
  have : IsIso b := (NatTrans.isIso_iff_isIso_app b).2 fun d =>
    (isIso_iff_bijective _).2 (mfldTensor_allBasics d)
  have hcc : IsCoCartesianEdge (BManifold.Disk.proj allBasics ⊤) ⟨u, humem⟩ := by
    refine isCoCartesianEdge_fullSubcomplex_ι_comp (BManifold.mfldTensor.proj allBasics ⊤) _ _ ?_
    refine (isCoCartesianEdge_iso_iff (asIso b) snglrTensorNerve.proj u).2 ?_
    rw [show (asIso b).hom.app _ u = famEdge fromNone from hu]
    exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ SnglrFam.indexFunctor
      SnglrFam.isConstantOnEdges_indexFunctor snglrTensorNerve.proj (fun _ _ => rfl) _
      isStrictlyCoCartesian_fromNone
  have hA := ((exists_toHom_iff _).1 h).2 _ hcc
  have he : (BManifold.Disk.proj allBasics ⊤ ≫ nerveMap trueFunctor).app _ ⟨u, humem⟩ =
      ComposableArrows.mk₁ (trueFunctor.map
        (show FinPtd.of.{1} 0 ⟶ FinPtd.of 1 from fromNone.index)) :=
    (congrArg ((nerveMap trueFunctor).app _)
      ((congrArg (snglrTensorNerve.proj.app _) hu).trans (proj_famEdge fromNone))).trans
      (nerveMap_app_mk₁ trueFunctor _)
  rw [he, PropFam.isCoCartesianEdge_iff] at hA
  obtain ⟨a, -⟩ := (hA (0 : Fin 1)).1 trivial
  exact a.elim0

/-- The constant functor at falsity is not the restriction: nonemptiness restricts to
nonemptiness. -/
theorem exists_not_isRestriction :
    ∃ R, ¬ BManifold.IsRestriction (B := allBasics) (P := ⊤) (PropFam.proj : _ ⟶ NFin.{1}) R := by
  refine ⟨ObjectProperty.homMk (SSet.const falseAlg), fun h => ?_⟩
  let G : (FunTensor (BManifold.mfldTensor.proj allBasics ⊤) (PropFam.proj : _ ⟶ NFin.{1}) :
      SSet.{1}) _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (propMap Inhab inhab_mono),
      (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 isSymMonFunctor_propInhab⟩
  have h' := (restrictsTo_iff_of_isRestriction h G falseAlg).2
    ⟨Edge.id _, Edge.id _, Edge.id _, ⟨Edge.CompStruct.idComp _⟩, ⟨Edge.CompStruct.idComp _⟩⟩
  rw [show (homVertexEquiv _ _).symm G.1 = propMap Inhab inhab_mono from
    Equiv.symm_apply_apply _ _] at h'
  exact not_restrictsTo_falseAlg h'

/-- The constant functor at falsity is not the restriction to disks: the theory of nonemptiness
restricts to nonemptiness. -/
theorem exists_not_isDiskRestriction :
    ∃ res : BManifold.HomologyTheory allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤ ⟶
        BManifold.AlgDisk allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤,
      ¬ BManifold.IsDiskRestriction PropFam.proj res := by
  refine ⟨ObjectProperty.homMk (SSet.const falseAlg), fun h => ?_⟩
  obtain ⟨H, hH⟩ := exists_homologyTheory_inhab
  exact not_restrictsTo_falseAlg (hH ▸ restrictsTo_of_isDiskRestriction h H)

/-- A compact piece inside the image of an embedding is one of the source. -/
theorem compactPiece_of_subset_range {A X : SnglrInfty} (f : A ⟶ X) {K : Set X.space.carrier}
    (hK : IsCompact K) (hKo : IsOpen K) {x : X.space.carrier} (hx : x ∈ K)
    (hx' : ¬ IsOpen ({x} : Set X.space.carrier))
    (hs : K ⊆ Set.range fun a => f.1 ((0 : Fin 0 → ℝ), a)) : CompactPiece A := by
  have he := isOpenEmbedding_hom f
  obtain ⟨a, rfl⟩ := hs hx
  refine ⟨_, ?_, hKo.preimage he.continuous, a, hx,
    fun ho => hx' ((isOpen_singleton_map_iff he).2 ho)⟩
  rw [he.isInducing.isCompact_iff, Set.image_preimage_eq_of_subset hs]
  exact hK

/-- Having a compact piece is continuous: a compact open set in an increasing union of open
submanifolds lies in one of them. -/
theorem isContinuous_compactPiece :
    BManifold.IsContinuous allBasics PropFam.proj (propMap CompactPiece compactPiece_mono) := by
  intro M d hm hu _
  refine ⟨(d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ propUnderlying CompactPiece compactPiece_mono,
    (propUnderlying CompactPiece compactPiece_mono).app _ M, rfl, rfl, ?_⟩
  refine (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  · obtain ⟨X, rfl⟩ := exists_eq_manifold M
    obtain ⟨K, hK, hKo, x, hx, hx'⟩ := (val_manifold CompactPiece compactPiece_mono X).1 hv
    let U : ℕ → Set X.space.carrier := fun k =>
      point ⁻¹' BManifold.overRange (manifold X) (d.app _ (nerveEquiv.symm (ULift.up k)))
    have hopen : ∀ k, IsOpen (U k) := fun k =>
      isOpen_iff_forall_mem_open.2 fun y hy => by
        obtain ⟨i, hi, hz⟩ := hy
        exact ⟨_, fun w hw => ⟨i, hi, hw⟩,
          (isOpenEmbedding_hom (SnglrFam.HomSimplex.map _ i (point y).1 hi)).isOpen_range, hz⟩
    obtain ⟨k, hk⟩ := hK.elim_directed_cover U hopen
      (fun y _ => by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 ((Set.ext_iff.1 hu (point y)).2 trivial)
        exact Set.mem_iUnion.2 ⟨k, hk⟩)
      (Monotone.directed_le fun a b h => Set.preimage_mono (hm h))
    refine ⟨nerveEquiv.symm (ULift.up k), ?_⟩
    rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    obtain ⟨Y, f, hf, hv⟩ := exists_source_hom (d.app _ (nerveEquiv.symm (ULift.up k)))
    refine (hv CompactPiece compactPiece_mono).2 (compactPiece_of_subset_range f hK hKo hx hx'
      fun y hy => ?_)
    obtain ⟨z, hz⟩ := hf.le (hk hy)
    exact ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩

/-- A homology theory is more than a continuous symmetric monoidal functor: having a compact
piece is continuous and is the map of none, as it does not satisfy excision. -/
theorem exists_continuous_symMon_not_homologyTheory :
    ∃ F : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1},
      IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj F ∧
        BManifold.IsContinuous allBasics PropFam.proj F ∧
        ¬ ∃ H, BManifold.HomologyTheory.toHom (B := allBasics) PropFam.proj H = F :=
  ⟨propMap CompactPiece compactPiece_mono, isSymMonFunctor_compactPiece,
    isContinuous_compactPiece, fun h =>
    not_isExcisive_compactPiece ((exists_homologyTheory_iff _).1 h).2.1⟩

/-- A homology theory is more than a symmetric monoidal functor: having a compact piece is the
map of none. -/
theorem exists_symMon_not_homologyTheory :
    ∃ F : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1},
      IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj F ∧
        ¬ ∃ H, BManifold.HomologyTheory.toHom (B := allBasics) PropFam.proj H = F :=
  ⟨propMap CompactPiece compactPiece_mono, isSymMonFunctor_compactPiece, fun h =>
    not_isExcisive_compactPiece ((exists_homologyTheory_iff _).1 h).2.1⟩

/-- Having infinitely many isolated points is symmetric monoidal: those of a finite disjoint union
are those of its parts. -/
theorem isSymMonFunctor_manyIsolated :
    IsSymMonFunctor (BManifold.mfldTensor.proj allBasics ⊤) PropFam.proj
      (propMap ManyIsolated manyIsolated_mono) := by
  refine isSymMonFunctor_propMap fun X Z g _ hZ h => ?_
  by_contra hne
  refine h ((Set.finite_iUnion fun i => (Set.not_infinite.1 fun hi => hne ⟨i, hi⟩).image
    fun x => (g i).1 ((0 : Fin 0 → ℝ), x)).subset fun z hz => ?_)
  obtain ⟨i, x, rfl⟩ := Set.mem_iUnion.1 (hZ.ge (Set.mem_univ z))
  exact Set.mem_iUnion.2 ⟨i, x, (isOpen_singleton_map_iff (isOpenEmbedding_hom (g i))).1 hz, rfl⟩

/-- A collar has no isolated points, so those of a manifold with a collar-gluing lie over the two
ends. -/
theorem eq_or_eq_of_isOpen_singleton
    {M : (underlying (BManifold.mfldTensor.proj allBasics ⊤) : SSet.{1}) _⦋0⦌}
    {f : C(BManifold.Points M, ℝ)} (hf : BManifold.IsCollarGluing M f) {p : BManifold.Points M}
    (hp : IsOpen ({p} : Set (BManifold.Points M))) : f p = -1 ∨ f p = 1 := by
  by_contra hne
  have hne' := not_or.1 hne
  have hp' : f p ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨lt_of_le_of_ne (hf.1 p).1 (Ne.symm hne'.1), lt_of_le_of_ne (hf.1 p).2 hne'.2⟩
  obtain ⟨-, j, X₀, c, ψ, hc, -, -, hr, -⟩ := hf
  obtain ⟨⟨t, x⟩, rfl⟩ := hr.ge hp'
  have h₁ : Continuous fun s => (⟨j, c (s, x)⟩ : BManifold.Points M) :=
    continuous_sigmaMk.comp (hc.1.continuous.comp (Continuous.prodMk_left x))
  refine not_isOpen_singleton t ((congrArg IsOpen (Set.ext fun s => ⟨fun h => ?_, fun h => ?_⟩)).mp
    (hp.preimage h₁))
  · exact congrArg Prod.fst (hc.1.injective (eq_of_heq (Sigma.mk.inj h).2))
  · exact congrArg (fun s => (⟨j, c (s, x)⟩ : BManifold.Points M)) h

theorem isOpenEmbedding_point (X : SnglrInfty) :
    IsOpenEmbedding (point (X := X)) :=
  IsOpenEmbedding.sigmaMk (σ := fun i => ((SnglrFam.single X).mem i).space.carrier)
    (i := (0 : Fin 1))

/-- Having infinitely many isolated points satisfies excision: a collar has none, so that all lie
over the two ends of the interval. -/
theorem isExcisive_manyIsolated :
    BManifold.IsExcisive allBasics PropFam.proj (propMap ManyIsolated manyIsolated_mono) := by
  refine isExcisive_propMap isSymMonFunctor_manyIsolated fun X f hf =>
    ⟨fun U => {p | f p ∈ U ∧ IsOpen {p}}.Infinite,
      fun U V hUV h => h.mono fun p hp => ⟨hUV hp.1, hp.2⟩,
      (FactorizationHomology.IntervalSanity.isAlgebra_ofPred_iff _ _).2
        ⟨IntervalOp.isSymMonFunctor_ofPred _ _ fun I hI => ?_, ?_⟩, fun h => ?_,
      fun Y g U hU => ?_⟩
  · by_contra hne
    refine hI ((Set.finite_iUnion fun i => Set.not_infinite.1 fun h => hne ⟨i, h⟩).subset ?_)
    rintro p ⟨hp, ho⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    exact Set.mem_iUnion.2 ⟨i, hi, ho⟩
  · rintro U U' ⟨k, I, I', hI, -, rfl, rfl⟩ h
    refine h.mono ?_
    rintro p ⟨hp, ho⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    refine ⟨Set.mem_iUnion.2 ⟨i, (hI i).2.2.2 _ hi ?_⟩, ho⟩
    rcases eq_or_eq_of_isOpen_singleton hf ho with h' | h' <;> rw [h']
    · exact Or.inl ⟨Set.left_mem_Icc.2 (by norm_num), fun y hy => hy.1⟩
    · exact Or.inr ⟨Set.right_mem_Icc.2 (by norm_num), fun y hy => hy.2⟩
  · have hpt := isOpenEmbedding_point X
    refine Set.infinite_union.1 ((h.image hpt.injective.injOn).mono ?_)
    rintro _ ⟨x, hx, rfl⟩
    have ho := (isOpen_singleton_map_iff hpt).2 hx
    rcases eq_or_eq_of_isOpen_singleton hf ho with h' | h'
    · exact Or.inl ⟨by rw [h']; norm_num, ho⟩
    · exact Or.inr ⟨by rw [h']; norm_num, ho⟩
  · have he := (isOpenEmbedding_point X).comp (isOpenEmbedding_hom g)
    refine (Set.infinite_image_iff he.injective.injOn).symm.trans (iff_of_eq (congrArg _ ?_))
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hU.le ⟨y, rfl⟩, (isOpen_singleton_map_iff he).2 hy⟩
    · rintro ⟨hp, ho⟩
      obtain ⟨y, rfl⟩ := hU.ge hp
      exact ⟨y, (isOpen_singleton_map_iff he).1 ho, rfl⟩

/-- A homology theory is more than an excisive functor: having infinitely many isolated points
satisfies excision and is not continuous. -/
theorem exists_excisive_not_homologyTheory :
    ∃ F : BManifold.mfldTensor allBasics ⊤ ⟶ nerve PropFam.{1},
      BManifold.IsExcisive allBasics PropFam.proj F ∧
        ¬ ∃ H, BManifold.HomologyTheory.toHom (B := allBasics) PropFam.proj H = F :=
  ⟨propMap ManyIsolated manyIsolated_mono, isExcisive_manyIsolated, fun h =>
    not_isContinuous_manyIsolated ((exists_homologyTheory_iff _).1 h).2.2⟩

/-- The property of no manifold. -/
def Never (_ : SnglrInfty) : Prop :=
  False

theorem never_mono {X Y : SnglrInfty} (_ : X ⟶ Y) (h : Never X) : Never Y :=
  h

/-- Falsity satisfies excision. -/
theorem isExcisive_never :
    BManifold.IsExcisive allBasics PropFam.proj (propMap Never never_mono) :=
  isExcisive_propMap (isSymMonFunctor_propMap fun _ _ _ _ _ h => h.elim)
    fun _ _ _ => ⟨fun _ => False, fun _ _ _ h => h,
      (FactorizationHomology.IntervalSanity.isAlgebra_ofPred_iff _ _).2
        ⟨IntervalOp.isSymMonFunctor_ofPred _ _ fun _ h => h.elim, fun _ _ _ h => h⟩,
      False.elim, fun _ _ _ _ => Iff.rfl⟩

/-- Falsity is continuous. -/
theorem isContinuous_never :
    BManifold.IsContinuous allBasics PropFam.proj (propMap Never never_mono) := by
  intro M d _ _ _
  refine ⟨(d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ propUnderlying Never never_mono,
    (propUnderlying Never never_mono).app _ M, rfl, rfl, ?_⟩
  refine (PropFam.isColimitCocone_iff _ _).2 ⟨?_, fun hv => ?_⟩
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone, const_comp, comp_const]
  · obtain ⟨X, rfl⟩ := exists_eq_manifold M
    exact ((val_manifold Never never_mono X).1 hv).elim

/-- The map underlying a homology theory tells theories apart. -/
theorem exists_homologyTheory_toHom_ne :
    ∃ H H' : (BManifold.HomologyTheory allBasics (PropFam.proj : _ ⟶ NFin.{1}) ⊤).obj _⦋0⦌,
      BManifold.HomologyTheory.toHom _ H ≠ BManifold.HomologyTheory.toHom _ H' := by
  obtain ⟨H, hH⟩ := (exists_homologyTheory_iff _).2
    ⟨isExcisive_never.1, isExcisive_never, isContinuous_never⟩
  obtain ⟨H', hH'⟩ := exists_homologyTheory_inhab
  refine ⟨H, H', fun h => ?_⟩
  rw [hH, hH'] at h
  have := (val_manifold Inhab inhab_mono pt).2 ⟨(0 : EuclideanSpace ℝ (Fin 0))⟩
  refine (val_manifold Never never_mono pt).1 ?_
  have e : propUnderlying Never never_mono = propUnderlying Inhab inhab_mono :=
    (cancel_mono (underlying PropFam.proj.{1}).ι).1 (congrArg ((underlying _).ι ≫ ·) h)
  rwa [e]

section Underlying

open FurtherTheory.BManifold (emptyFamily emptyDiskFamily)

variable {B : CategoryOfBasics} {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q]

/-- The map underlying an algebra is a symmetric monoidal functor on disks, whatever the target. -/
theorem isSymMonFunctor_algDisk_toHom (A : (BManifold.AlgDisk B q ⊤).obj _⦋0⦌) :
    IsSymMonFunctor (BManifold.Disk.proj B ⊤) q (BManifold.AlgDisk.toHom q A) := by
  refine (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).1 ?_
  rw [BManifold.AlgDisk.toHom, Equiv.apply_symm_apply]
  exact A.2

/-- The map underlying a homology theory is a symmetric monoidal functor on manifolds, whatever
the target. -/
theorem isSymMonFunctor_homologyTheory_toHom
    (H : (BManifold.HomologyTheory B q ⊤).obj _⦋0⦌) :
    IsSymMonFunctor (BManifold.mfldTensor.proj B ⊤) q (BManifold.HomologyTheory.toHom q H) :=
  ((exists_homologyTheory_iff _).1 ⟨H, rfl⟩).1

/-- Both send the empty family, the unit of disjoint union, to a vertex over the empty set. -/
theorem proj_toHom_empty (A : (BManifold.AlgDisk B q ⊤).obj _⦋0⦌)
    (H : (BManifold.HomologyTheory B q ⊤).obj _⦋0⦌) :
    q.app _ ((BManifold.AlgDisk.toHom q A).app _ (emptyDiskFamily B)) = NFin.pt.{1} 0 ∧
      q.app _ ((BManifold.HomologyTheory.toHom q H).app _ (emptyFamily B)) = NFin.pt.{1} 0 :=
  ⟨(ConcreteCategory.congr_hom
      (congr_app (isSymMonFunctor_algDisk_toHom A).1 (op ⦋0⦌)) _).trans
        (FurtherTheory.BManifold.proj_emptyDiskFamily B),
    (ConcreteCategory.congr_hom
      (congr_app (isSymMonFunctor_homologyTheory_toHom H).1 (op ⦋0⦌)) _).trans
        (FurtherTheory.BManifold.proj_emptyFamily B)⟩

/-- By default the manifolds on which a homology theory has a value are second countable. -/
theorem secondCountable_of_app_toHom (H : (BManifold.HomologyTheory B q).obj _⦋0⦌) {x v}
    (_ : (BManifold.HomologyTheory.toHom q H).app (op ⦋0⦌) x = v) (i) :
    SecondCountableTopology ((BManifold.familyOf x).mem i).space.carrier :=
  (mem_range_allFamilies_iff _).1 ⟨x, rfl⟩ ⟨⟨0⟩⟩ i

/-- The members of families of second countable manifolds are generated by basics under gluings
along collars and sequential unions; an uncountable discrete manifold is not. -/
theorem member_isGluedFromBasics :
    (∀ (M : (BManifold.mfldTensor B @SecondCountableTopology) _⦋0⦌)
      (i : Fin (BManifold.familyOf M).card),
        ((BManifold.familyOf M).mem i).space.IsGluedFromBasics Set.univ) ∧
    ∃ X : SnglrInfty, ¬ X.space.IsGluedFromBasics Set.univ := by
  refine ⟨fun M => ?_, ?_⟩
  · exact fun i => ConicallySmoothStratifiedSpace.isGluedFromBasics_univ_iff.2
      ((mem_range_allFamilies_iff _).1 ⟨M, rfl⟩ ⟨⟨0⟩⟩ i)
  · obtain ⟨X, hX⟩ := FurtherTheory.exists_singularManifold_not_secondCountable
    exact ⟨X, fun h => hX (ConicallySmoothStratifiedSpace.isGluedFromBasics_univ_iff.1 h)⟩

end Underlying

/-! ### Diagrams of embeddings -/

/-- The diagram of embeddings under a diagram that is by embeddings is unique. -/
theorem isByEmbeddings_iff_existsUnique {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop}
    {K : SSet.{1}} (c : K ⟶ BManifold.mfldTensor B C) :
    BManifold.IsByEmbeddings B c ↔ ∃! s : K ⟶ nerve SnglrFam,
      s ≫ CoherentNerve.ofNerve SnglrFam = c ≫ BManifold.alongMembers.toBase _ _ _ := by
  refine ⟨fun ⟨s, hs⟩ => ⟨s, hs, fun t ht => ?_⟩, fun h => h.exists⟩
  ext d x
  exact CoherentNerve.ofNerve_app_injective SnglrFam d
    (ConcreteCategory.congr_hom (congr_app (ht.trans hs.symm) d) x)

/-- A diagram of embeddings restricts to one. -/
theorem isByEmbeddings_comp {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {K L : SSet.{1}}
    (k : L ⟶ K) {c : K ⟶ BManifold.mfldTensor B C} (h : BManifold.IsByEmbeddings B c) :
    BManifold.IsByEmbeddings B (k ≫ c) :=
  let ⟨s, hs⟩ := h
  ⟨k ≫ s,
    (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hs).trans (Category.assoc _ _ _).symm)⟩

/-- The second countable manifolds, which are the members of families of such manifolds, are those
that basics generate by gluings along collars and sequential unions. -/
theorem exists_isByEmbeddings_point_iff (X : SnglrInfty) :
    (∃ x : (BManifold.mfldTensor allBasics @SecondCountableTopology) _⦋0⦌,
      BManifold.IsByEmbeddings allBasics (SSet.yonedaEquiv.symm x) ∧
        ∃ i, (BManifold.familyOf x).mem i = X) ↔ X.space.IsGluedFromBasics Set.univ := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, -, i, rfl⟩
    exact member_isGluedFromBasics.1 x i
  · have hX := ConicallySmoothStratifiedSpace.isGluedFromBasics_univ_iff.1 h
    obtain ⟨x, hx⟩ := (mem_range_allFamilies_iff (P := @SecondCountableTopology)
      (family (SnglrFam.single X))).2 fun _ _ => hX
    have hb : x.base = famVertex (SnglrFam.single X) := congrArg BManifold.Members.base hx
    refine ⟨x, ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (SnglrFam.single X)), ?_⟩, ?_⟩
    · apply SSet.yonedaEquiv.injective
      refine (SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
      exact (congrArg ((CoherentNerve.ofNerve SnglrFam).app _) (Equiv.apply_symm_apply _ _)).trans
        (hb.symm.trans (congrArg ((BManifold.alongMembers.toBase _ _ _).app _)
          (Equiv.apply_symm_apply SSet.yonedaEquiv x)).symm)
    · have key : ∀ F : SnglrFam, F = SnglrFam.single X → ∃ i, F.mem i = X := by
        rintro _ rfl
        exact ⟨(0 : Fin 1), rfl⟩
      exact key _ (congrArg (fun b : snglrTensorNerve _⦋0⦌ => b.obj ⟨⟨0⟩⟩) hb)

/-! ### Invariance of left Kan extensions under equivalence -/

/-- A functor naturally equivalent over pointed finite sets to a left Kan extension from disks is
one. -/
theorem isLeftKanExtendedFromDisks_of_areNaturallyEquivalentOver {B : CategoryOfBasics}
    {C : ∀ (X : Type) [TopologicalSpace X], Prop} {V : SSet.{1}} {q : V ⟶ NFin.{1}}
    [IsSymmetricMonoidal q]
    {F F' : BManifold.mfldTensor B C ⟶ V} (h : AreNaturallyEquivalentOver q F F')
    (hF : BManifold.IsLeftKanExtendedFromDisks B q F) :
    BManifold.IsLeftKanExtendedFromDisks B q F' := by
  have hFq := hF.comp_proj
  obtain ⟨H, h₀, h₁, hHq, hH⟩ := h.exists_invertibleTransformation
  have hF'q : F' ≫ q = BManifold.mfldTensor.proj B C := by
    rw [← h₁, Category.assoc, hHq, ι₁_fst_assoc, hFq]
  have : Quasicategory (underlying q : SSet.{1}) := quasicategory_fibre q (NFin.pt 1)
  let U := underlying (BManifold.mfldTensor.proj B C)
  have hU : (U.ι ▷ Δ[1] ≫ H) ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, hHq, whiskerRight_fst_assoc, hFq, fibre_ι_comp, comp_const]
  let L := Subcomplex.lift (U.ι ▷ Δ[1] ≫ H) (range_le_fibre q _ _ hU)
  have hL : L ≫ (underlying q).ι = U.ι ▷ Δ[1] ≫ H := Subcomplex.lift_ι _ _
  have hLi : IsInvertibleTransformation L := fun k => by
    have hq' : q.app _ (Edge.mk' (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const (U.ι.app _ k)) (𝟙 Δ[1]) ≫ H))).edge =
          NFin.σ 0 (NFin.pt 1) := by
      refine (app_component_eq hHq _).trans (congrArg (NFin.σ 0) ?_)
      rw [hFq]
      exact (vertex_mem_fibre_iff _ _ _).1 k.2
    obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := q) (f := Edge.mk' _)
      (isInvertibleEdge_of_edge_eq rfl (hH (U.ι.app _ k))) hq'
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e) (Subtype.ext ?_) hei
    refine he.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_comp (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ L)
        (underlying q).ι))
    rw [Category.assoc, hL, lift_whiskerRight_assoc, SSet.const_comp]
  refine ⟨hF'q, fun M => ?_⟩
  obtain ⟨c, x, hc, hx, hcol⟩ := hF.2 M
  have e₀ : (ι₀ ≫ L) ≫ (underlying q).ι = U.ι ≫ F := by
    rw [Category.assoc, hL, ι₀_comp_assoc, h₀]
  have e₁ : (ι₁ ≫ L) ≫ (underlying q).ι = U.ι ≫ F' := by
    rw [Category.assoc, hL, ι₁_comp_assoc, h₁]
  let k := (BManifold.diskSlice M).ι ▷ Δ[1] ≫ altSliceOver.cocone M
  have hk : ι₁ ≫ k = SSet.const M := by
    rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const]
  obtain rfl : c = k ≫ ι₀ ≫ L := (cancel_mono (underlying q).ι).1 (by
    rw [hc, Category.assoc, e₀]
    simp only [k, U, Category.assoc])
  obtain rfl : x = (ι₀ ≫ L).app _ M := Subtype.ext
    (hx.trans (ConcreteCategory.congr_hom (congr_app e₀ _) M).symm)
  refine ⟨k ≫ ι₁ ≫ L, (ι₁ ≫ L).app _ M, ?_,
    congrArg (fun φ : (U : SSet.{1}) ⟶ V => φ.app (op ⦋0⦌) M) e₁,
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent ⟨L, rfl, rfl, hLi⟩ hk).1 hcol⟩
  rw [Category.assoc, e₁]
  simp only [k, U, Category.assoc]

/-! ### A contractible target with two objects -/

open FurtherTheory.CodiscreteTarget in
/-- An algebra on intervals in the contractible target is any map over pointed finite sets. -/
theorem isAlgebra_contractible {J : Set ℝ} {T : (IntervalOp.{0} J).1 ⟶ target (ULift.{1} Bool)}
    (hT : T ≫ proj _ = (IntervalOp J).2) : IntervalOp.IsAlgebra J (proj _) T := by
  refine ⟨inferInstance, (isSymMonFunctor_iff _ _).2 hT,
    fun U U' h => isInvertibleEdge_of_proj _ (s := NFin.pt 1) ?_⟩
  refine (ConcreteCategory.congr_hom (congr_app hT _) _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl rfl

open FurtherTheory.CodiscreteTarget in
/-- In the contractible target every functor over pointed finite sets is a homology theory and
the left Kan extension of its restriction to disks. -/
theorem over_contractible_properties {B : CategoryOfBasics}
    {F : BManifold.mfldTensor B ⊤ ⟶ target (ULift.{1} Bool)}
    (hF : F ≫ proj _ = BManifold.mfldTensor.proj B ⊤) :
    BManifold.IsExcisive B (proj _) F ∧ BManifold.IsContinuous B (proj _) F ∧
      BManifold.IsLeftKanExtendedFromDisks B (proj _) F := by
  let U := underlying (BManifold.mfldTensor.proj B ⊤)
  let u : (U : SSet.{1}) ⟶ (underlying (proj (ULift.{1} Bool)) : SSet.{1}) :=
    Subcomplex.lift (U.ι ≫ F) (range_le_fibre _ _ _
      (by rw [Category.assoc, hF, fibre_ι_comp]))
  have colim : ∀ (M : (U : SSet.{1}) _⦋0⦌) {K : SSet.{1}}
      (d : K ⟶ altSliceOver (SSet.yonedaEquiv.symm M)),
      IsColimitCocone (d ▷ Δ[1] ≫ altSliceOver.cocone M ≫ u) (u.app _ M) := fun M K d =>
    isColimitCocone_underlying (by
      rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone,
        const_comp, comp_const])
  refine ⟨⟨(isSymMonFunctor_iff _ _).2 hF, fun M f _ T d hTd => ?_⟩,
    fun M d _ _ _ => ⟨_, u.app _ M, rfl, rfl, colim M d⟩,
    hF, fun M => ⟨_, u.app _ M, rfl, rfl, colim M _⟩⟩
  have hTq : (T ≫ F) ≫ proj _ = (IntervalOp (Set.Icc (-1 : ℝ) 1)).2 := by
    rw [Category.assoc, hF]
    exact hTd.2.1
  let E : (IntervalOp.{0} Set.univ).1 ⟶ target (ULift.{1} Bool) :=
    homOver (IntervalOp Set.univ).2 fun _ => ⟨true⟩
  let h := d ▷ Δ[1] ≫ altSliceOver.cocone M ≫ u
  let bar : NDelta.{1} 1 ⊗ Δ[1] ⟶ (underlying (proj (ULift.{1} Bool)) : SSet.{1}) :=
    SSet.const (u.app _ M)
  refine ⟨E, ⟨isAlgebra_contractible (homOver_proj _ _), isAlgebra_contractible hTq,
    orderIsoIooNegOneOne ℝ, areNaturallyEquivalentOver ?_⟩, ?_, h, u.app _ M, rfl, ?_, bar,
    u.app _ M, isColimitCocone_underlying (comp_const _ _),
    areNaturallyEquivalent_underlying _ _⟩
  · rw [homOver_proj, Category.assoc, hTq]
    rfl
  · rw [ι₀_comp_assoc, ← Category.assoc (ι₀), altSliceOver.ι₀_cocone]
    exact congrArg (· ≫ F) hTd.2.2.1
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁), altSliceOver.ι₁_cocone,
      const_comp, comp_const]

open FurtherTheory.CodiscreteTarget in
/-- The functor underlying an algebra is not defined up to equivalence alone: in the contractible
target two equivalent algebras have different ones. -/
theorem exists_toHom_ne_of_equivalent :
    ∃ a b : (BManifold.AlgDisk allBasics (proj (ULift.{1} Bool)) ⊤).obj _⦋0⦌,
      (∃ e : Edge a b, IsInvertibleEdge e) ∧
        BManifold.AlgDisk.toHom _ a ≠ BManifold.AlgDisk.toHom _ b := by
  let D := BManifold.Disk.proj allBasics ⊤
  let F (t : Bool) := homOver (A := ULift.{1} Bool) D fun _ => ⟨t⟩
  let a (t : Bool) : (BManifold.AlgDisk allBasics (proj (ULift.{1} Bool)) ⊤).obj _⦋0⦌ :=
    ⟨homVertexEquiv _ _ (F t), (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
      ((isSymMonFunctor_iff _ _).2 (homOver_proj _ _))⟩
  refine ⟨a false, a true, (exists_isInvertibleEdge_funTensor D _ _).1, fun h => ?_⟩
  have h' : F false = F true :=
    (Equiv.symm_apply_apply _ _).symm.trans (h.trans (Equiv.symm_apply_apply _ _))
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
  let x : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
  have hv := congrArg (fun G : _ ⟶ target (ULift.{1} Bool) => val (G.app _ x).2) h'
  simp only [F, val_homOver] at hv
  exact Bool.false_ne_true (congrArg ULift.down hv)

open FurtherTheory.CodiscreteTarget in
/-- A functor restricts to every algebra equivalent to its restriction, not to that one alone. -/
theorem exists_restrictsTo_ne :
    ∃ (F : BManifold.mfldTensor allBasics ⊤ ⟶ target (ULift.{1} Bool))
      (A : (BManifold.AlgDisk allBasics (proj (ULift.{1} Bool)) ⊤).obj _⦋0⦌),
      BManifold.RestrictsTo (proj _) F A ∧
        BManifold.AlgDisk.toHom _ A ≠ (BManifold.Disk allBasics ⊤).ι ≫ F := by
  let F (t : Bool) := homOver (A := ULift.{1} Bool) (BManifold.mfldTensor.proj allBasics ⊤)
    fun _ => ⟨t⟩
  let A (t : Bool) : (BManifold.AlgDisk allBasics (proj (ULift.{1} Bool)) ⊤).obj _⦋0⦌ :=
    ⟨homVertexEquiv _ _ ((BManifold.Disk allBasics ⊤).ι ≫ F t),
      (SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2 ((isSymMonFunctor_iff _ _).2
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (homOver_proj _ _))))⟩
  have hA (t : Bool) : BManifold.AlgDisk.toHom _ (A t) = (BManifold.Disk allBasics ⊤).ι ≫ F t :=
    Equiv.symm_apply_apply _ _
  refine ⟨F false, A true, (restrictsTo_iff _ _).2 ⟨(isSymMonFunctor_iff _ _).2 (homOver_proj _ _),
    A false, hA false, (exists_isInvertibleEdge_funTensor _ _ _).1⟩, fun h => ?_⟩
  rw [hA] at h
  obtain ⟨x₀, hx₀, -⟩ := exists_famAll (SnglrFam.single pt)
  let x : (BManifold.Disk allBasics ⊤ : SSet.{1}) _⦋0⦌ :=
    ⟨x₀, (mem_disk_allBasics hx₀).2 fun _ => pt_isDisk⟩
  have hv : val ((F true).app _ x₀).2 = val ((F false).app _ x₀).2 :=
    congrArg (fun G : _ ⟶ target (ULift.{1} Bool) => val (G.app _ x).2) h
  simp only [F, val_homOver] at hv
  exact Bool.false_ne_true (congrArg ULift.down hv).symm

open FurtherTheory.CodiscreteTarget in
/-- The functor underlying a homology theory is not defined up to equivalence alone: in the
contractible target two equivalent theories have different ones. -/
theorem exists_homologyTheory_toHom_ne_of_equivalent :
    ∃ a b : (BManifold.HomologyTheory allBasics (proj (ULift.{1} Bool)) ⊤).obj _⦋0⦌,
      (∃ e : Edge a b, IsInvertibleEdge e) ∧
        BManifold.HomologyTheory.toHom _ a ≠ BManifold.HomologyTheory.toHom _ b := by
  let D := BManifold.mfldTensor.proj allBasics ⊤
  let F (t : Bool) := homOver (A := ULift.{1} Bool) D fun _ => ⟨t⟩
  have hp (t : Bool) := over_contractible_properties (homOver_proj D fun _ => ULift.up t)
  obtain ⟨H, hH⟩ := (exists_homologyTheory_iff (F false)).2
    ⟨(hp false).1.1, (hp false).1, (hp false).2.1⟩
  obtain ⟨H', hH'⟩ := (exists_homologyTheory_iff (F true)).2
    ⟨(hp true).1.1, (hp true).1, (hp true).2.1⟩
  refine ⟨H, H', (exists_isInvertibleEdge_funTensor D H.1 H'.1).2 _
    ((vertex_mem_fullSubcomplex_iff _).1 H.2) ((vertex_mem_fullSubcomplex_iff _).1 H'.2),
    fun h => ?_⟩
  rw [hH, hH'] at h
  have hv := congrArg
    (fun G : _ ⟶ target (ULift.{1} Bool) => val (G.app _ (manifold pt).1).2) h
  simp only [F, val_homOver] at hv
  exact Bool.false_ne_true (congrArg ULift.down hv)

open FurtherTheory.CodiscreteTarget in
/-- A left Kan extension from disks is determined up to equivalence and not up to equality: two
with the same restriction differ on the natural numbers. -/
theorem exists_isLeftKanExtendedFromDisks_ne :
    ∃ F F' : BManifold.mfldTensor allBasics ⊤ ⟶ target (ULift.{1} Bool),
      BManifold.IsLeftKanExtendedFromDisks allBasics (proj _) F ∧
      BManifold.IsLeftKanExtendedFromDisks allBasics (proj _) F' ∧
      (BManifold.Disk allBasics ⊤).ι ≫ F = (BManifold.Disk allBasics ⊤).ι ≫ F' ∧ F ≠ F' := by
  classical
  let D := BManifold.mfldTensor.proj allBasics ⊤
  let φ : (BManifold.mfldTensor allBasics ⊤) _⦋0⦌ → ULift.{1} Bool := fun x =>
    ⟨decide (x ∈ (BManifold.Disk allBasics ⊤).obj (op ⦋0⦌))⟩
  refine ⟨homOver D fun _ => ⟨true⟩, homOver D φ,
    (over_contractible_properties (homOver_proj _ _)).2.2,
    (over_contractible_properties (homOver_proj _ _)).2.2, ?_, fun h => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (FurtherTheory.CodiscreteTarget.hom_ext fun x => ?_)
    · simp only [homOver, Category.assoc, lift_fst]
    · change val ((homOver D fun _ => ULift.up true).app _ x.1).2 =
        val ((homOver D φ).app _ x.1).2
      rw [val_homOver, val_homOver]
      exact congrArg ULift.up (decide_eq_true x.2).symm
  · have hv := congrArg
      (fun G : _ ⟶ target (ULift.{1} Bool) => val (G.app _ (manifold Conical.naturals).1).2) h
    simp only [val_homOver, φ] at hv
    exact of_decide_eq_true (congrArg ULift.down hv).symm |>
      disk_basics_line_naturals.2.2.2 _ rfl

end ConicalExcisionSanity

end
