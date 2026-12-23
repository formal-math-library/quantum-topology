import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Topology.UnitInterval


/-!
# Labelled extended surfaces and the spaces of a modular functor

An extended surface with a label on each of its boundary circles, the morphisms that keep the
labels, reversal of orientation, disjoint union and gluing, and the functor to complex vector
spaces of finite dimension on which the axioms of a modular functor are imposed.

## Main definitions

* `LabeledExtendedSurface L`, `LabeledExtendedSurface.Hom`: labelled extended surfaces.
* `ExtendedSurface.reverse`, `LabeledExtendedSurface.reverse`: the opposite orientation.
* `ExtendedSurface.IsGluingVia`, `ExtendedSurface.GluingLabelings`: gluing along boundary circles
  and the labellings that it induces.
* `PreModularFunctor L`: the spaces and the action of the morphisms.
-/

open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct

noncomputable section

/-- A label set: an involution `a ↦ â` and a trivial label that it fixes. -/
class ModularFunctor.LabelSet (L : Type) where
  /-- The dual of a label. -/
  dual : L → L
  /-- A label is the dual of its dual. -/
  dual_dual : ∀ a, dual (dual a) = a
  /-- The trivial label. -/
  one : L
  /-- The trivial label is its own dual. -/
  dual_one : dual one = one

open ModularFunctor.LabelSet ExtendedSurface

variable {L : Type} [ModularFunctor.LabelSet L]

/-- A homeomorphism of extended surfaces preserves labels if it takes each parametrized boundary
circle to one with the same label. -/
def ExtendedSurface.Homeo.PreservesLabels {Y₁ Y₂ : ExtendedSurface} (f : Homeo Y₁ Y₂)
    (l₁ : Y₁.boundaryIndex → L) (l₂ : Y₂.boundaryIndex → L) : Prop :=
  ∀ i, ∃ j, (∀ t, f.toHomeomorph (Y₁.param i t) = Y₂.param j t) ∧ l₂ j = l₁ i


section NotationPlumbing

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E]


lemma convexHull_map_linearEquiv (L : E ≃ₗ[ℝ] E) (a : Finset E) :
    convexHull ℝ (a.map L.toEquiv.toEmbedding : Set E) = L '' convexHull ℝ (a : Set E) := by
  rw [Finset.coe_map]
  exact (LinearMap.image_convexHull (L : E →ₗ[ℝ] E) _).symm


/-- The image of a simplicial complex under a linear automorphism of the ambient space: its faces
are the images of the faces, so that its polyhedron is the image of the polyhedron.

See more: standard notion (the image of a geometric simplicial complex under a linear isomorphism)
Convention: only this image, by which the reflection of the circle is seen to keep parametrisations piecewise linear; no datum or axiom of a modular functor is meant by it. -/
def mapLinearEquiv (T : SimplicialComplex ℝ E) (L : E ≃ₗ[ℝ] E) : SimplicialComplex ℝ E where
  faces := {s | ∃ t ∈ T.faces, s = t.map L.toEquiv.toEmbedding}
  isRelLowerSet_faces := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨(T.nonempty_of_mem_faces ht).map, fun u hu hne => ⟨u.map L.symm.toEquiv.toEmbedding,
      T.down_closed ht ?_ hne.map, ?_⟩⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 (hu hy)
      simpa only [LinearEquiv.toEquiv_symm, Function.Embedding.coeFn_mk,
        LinearEquiv.coe_toEquiv, LinearEquiv.coe_symm_toEquiv, LinearEquiv.symm_apply_apply]
        using hz
    · ext x
      simp only [LinearEquiv.toEquiv_symm, Finset.mem_map_equiv, LinearEquiv.coe_symm_toEquiv,
        Equiv.symm_symm, LinearEquiv.coe_toEquiv, LinearEquiv.apply_symm_apply]
  indep {s} := by
    rintro ⟨t, ht, rfl⟩
    refine ((T.indep ht).map' (L : E →ₗ[ℝ] E).toAffineMap L.injective).range.mono ?_
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
    exact ⟨⟨y, hy⟩, rfl⟩
  inter_subset_convexHull {s s'} := by
    rintro ⟨t, ht, rfl⟩ ⟨t', ht', rfl⟩
    rw [convexHull_map_linearEquiv, convexHull_map_linearEquiv]
    rintro _ ⟨⟨y, hy, rfl⟩, y', hy', hyy⟩
    obtain rfl := L.injective hyy
    have h2 : (L : E →ₗ[ℝ] E) '' convexHull ℝ ((t : Set E) ∩ t') ⊆
        convexHull ℝ (↑(t.map L.toEquiv.toEmbedding) ∩ ↑(t'.map L.toEquiv.toEmbedding)) := by
      rw [LinearMap.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨Finset.mem_map_of_mem _ hz, Finset.mem_map_of_mem _ hz'⟩
    exact h2 ⟨y', T.inter_subset_convexHull ht ht' ⟨hy, hy'⟩, rfl⟩


lemma mem_space_mapLinearEquiv (T : SimplicialComplex ℝ E) (L : E ≃ₗ[ℝ] E) (x : E) :
    x ∈ (T.mapLinearEquiv L).space ↔ L.symm x ∈ T.space := by
  simp only [mem_space_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, hx⟩
    rw [convexHull_map_linearEquiv] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨t, ht, by simpa only [LinearEquiv.symm_apply_apply] using hy⟩
  · rintro ⟨t, ht, hx⟩
    refine ⟨_, ⟨t, ht, rfl⟩, ?_⟩
    rw [convexHull_map_linearEquiv]
    exact ⟨_, hx, by simp only [LinearEquiv.apply_symm_apply]⟩

end Geometry.SimplicialComplex

/-- The linear reflection of the coordinate space of the triangle that fixes the vertex `0` and
exchanges the vertices `1` and `2`, an involution of determinant `-1`.

See more: standard textbooks
Convention: a helper of the reversal of parametrisations, `ExtendedSurface.reverse`: only the linear map, no axiom of a modular functor is meant by it. -/
def stdPLCircle.reflectLinear : (Fin (2 + 1) →₀ ℝ) ≃ₗ[ℝ] (Fin (2 + 1) →₀ ℝ) :=
  Finsupp.domLCongr (Equiv.swap 1 2)


lemma stdPLCircle.reflectLinear_apply (x : Fin (2 + 1) →₀ ℝ) :
    stdPLCircle.reflectLinear x = Finsupp.equivMapDomain (Equiv.swap 1 2) x :=
  Finsupp.domLCongr_apply _ _

lemma stdPLCircle.reflectLinear_symm :
    stdPLCircle.reflectLinear.symm = stdPLCircle.reflectLinear := by
  rw [stdPLCircle.reflectLinear, Finsupp.domLCongr_symm, Equiv.symm_swap]

lemma stdPLCircle.reflectLinear_reflectLinear (x : Fin (2 + 1) →₀ ℝ) :
    stdPLCircle.reflectLinear (stdPLCircle.reflectLinear x) = x := by
  conv_lhs => rw [← stdPLCircle.reflectLinear_symm]
  exact stdPLCircle.reflectLinear.symm_apply_apply x

lemma stdPLCircle.reflectLinear_single (j : Fin (2 + 1)) :
    stdPLCircle.reflectLinear (Finsupp.single j 1) = Finsupp.single (Equiv.swap 1 2 j) 1 := by
  rw [stdPLCircle.reflectLinear_apply, Finsupp.equivMapDomain_single]

lemma stdPLCircle.map_reflectLinear_mem_faces {s : Finset (Fin (2 + 1) →₀ ℝ)}
    (hs : s ∈ (stdSimplexBoundary 2).faces) :
    s.map stdPLCircle.reflectLinear.toEquiv.toEmbedding ∈ (stdSimplexBoundary 2).faces := by
  obtain ⟨u, ⟨hne, hu⟩, rfl⟩ := hs
  refine ⟨u.image (Equiv.swap 1 2), ⟨hne.image _, fun h => hu ?_⟩, ?_⟩
  · refine Finset.eq_univ_iff_forall.2 fun k => ?_
    obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 (h ▸ Finset.mem_univ (Equiv.swap 1 2 k))
    rwa [(Equiv.swap 1 2).injective hmk] at hm
  · show Finset.image _ (Finset.image _ u) = _
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    congr 1
    funext j
    exact (stdPLCircle.reflectLinear_single j).symm

lemma stdPLCircle.reflectLinear_mem_space {x : Fin (2 + 1) →₀ ℝ}
    (hx : x ∈ (stdSimplexBoundary 2).space) :
    stdPLCircle.reflectLinear x ∈ (stdSimplexBoundary 2).space := by
  rw [mem_space_iff] at hx ⊢
  obtain ⟨s, hs, hx⟩ := hx
  exact ⟨_, stdPLCircle.map_reflectLinear_mem_faces hs,
    by rw [convexHull_map_linearEquiv]; exact ⟨x, hx, rfl⟩⟩


/-- The orientation-reversing piecewise-linear involution of the standard circle, the boundary of
the triangle, fixing the vertex `0` and exchanging the vertices `1` and `2`.

See more: standard textbooks
Convention: the model reflection by which `ExtendedSurface.reverse` reverses parametrisations; only the circle map, no axiom of a modular functor is meant by it. -/
def stdPLCircle.reflect (x : stdPLCircle) : stdPLCircle :=
  ⟨stdPLCircle.reflectLinear x, stdPLCircle.reflectLinear_mem_space x.2⟩


@[simp] lemma stdPLCircle.reflect_reflect (x : stdPLCircle) :
    stdPLCircle.reflect (stdPLCircle.reflect x) = x :=
  Subtype.ext (stdPLCircle.reflectLinear_reflectLinear x)

lemma stdPLCircle.reflect_surjective : Function.Surjective stdPLCircle.reflect :=
  fun x => ⟨stdPLCircle.reflect x, stdPLCircle.reflect_reflect x⟩

lemma stdPLCircle.reflect_injective : Function.Injective stdPLCircle.reflect :=
  fun x y h => by
    rw [← stdPLCircle.reflect_reflect x, h, stdPLCircle.reflect_reflect y]

lemma IsForwardOnSegment.reverse_map {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) {p q x y : V} (h : IsForwardOnSegment p q x y) :
    IsForwardOnSegment (L q) (L p) (L y) (L x) := by
  obtain ⟨a, b, ha, hab, hb, rfl, rfl⟩ := h
  refine ⟨1 - b, 1 - a, by linarith, by linarith, by linarith, ?_, ?_⟩ <;>
  · rw [AffineMap.lineMap_apply_one_sub]
    simp only [AffineMap.lineMap_apply_module, map_add, map_smul]

lemma stdPLCircle.IsForward.reflect {x y : stdPLCircle} (h : x.IsForward y) :
    (stdPLCircle.reflect y).IsForward (stdPLCircle.reflect x) := by
  obtain ⟨j, hj⟩ := h
  have h' := hj.reverse_map stdPLCircle.reflectLinear.toLinearMap
  simp only [LinearEquiv.coe_coe, stdPLCircle.reflectLinear_single] at h'
  refine ⟨Equiv.swap 1 2 (j + 1), ?_⟩
  fin_cases j <;> exact h'

lemma stdPLCircle.isPLMap_comp_reflect {F : Type*} [AddCommGroup F] [Module ℝ F]
    {f : stdPLCircle → F}
    (hf : (stdSimplexBoundary 2).IsPLMap f) :
    (stdSimplexBoundary 2).IsPLMap (f ∘ stdPLCircle.reflect) := by
  obtain ⟨hK, T, hT, hTs, hTa⟩ := hf
  refine ⟨hK, T.mapLinearEquiv stdPLCircle.reflectLinear,
    (hT.image fun t => t.map stdPLCircle.reflectLinear.toEquiv.toEmbedding).subset
    (by rintro _ ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩), ?_, ?_⟩
  · ext x
    rw [mem_space_mapLinearEquiv, stdPLCircle.reflectLinear_symm, hTs]
    exact ⟨fun h => by
      simpa only [Nat.reduceAdd, stdPLCircle.reflectLinear_reflectLinear] using
        stdPLCircle.reflectLinear_mem_space h,
      stdPLCircle.reflectLinear_mem_space⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, hg⟩ := hTa t ht
    refine ⟨g.comp stdPLCircle.reflectLinear.toLinearMap.toAffineMap, fun x hx => ?_⟩
    rw [convexHull_map_linearEquiv] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : (stdPLCircle.reflect x : Fin (2 + 1) →₀ ℝ) = y := by
      show stdPLCircle.reflectLinear x = y; rw [← hyx, stdPLCircle.reflectLinear_reflectLinear]
    exact hg (stdPLCircle.reflect x) (this ▸ hy)

end NotationPlumbing


/-- A labelled extended surface over the label set `L`: an extended surface, that is, an oriented
PL surface with parametrised boundary circles and a Lagrangian subspace for the intersection
pairing on its first homology, together with a labelling, one element of `L` for each boundary
circle.

See more: standard textbooks
Convention: finiteness of the label set is asked where the functor is defined, not here. -/
structure LabeledExtendedSurface (L : Type) [ModularFunctor.LabelSet L] where
  /-- The extended surface. -/
  toExtendedSurface : ExtendedSurface
  /-- The labels of the boundary circles. -/
  label : toExtendedSurface.boundaryIndex → L

namespace LabeledExtendedSurface

/-- A morphism of labelled extended surfaces: a morphism of the extended surfaces such that some
homeomorphism in its mapping class sends each boundary circle to one with the same label.

See more: standard textbooks
Convention: any two homeomorphisms in one mapping class send each circle to the same circle, so one representative stands for all. -/
structure Hom (Y₁ Y₂ : LabeledExtendedSurface L) where
  /-- The underlying morphism of extended surfaces. -/
  toExtendedMorphism : ExtendedMorphism Y₁.toExtendedSurface Y₂.toExtendedSurface
  /-- A homeomorphism that represents the morphism preserves labels. -/
  exists_preservesLabels : ∃ f : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface,
    (Quot.mk _ f : MappingClass _ _) = toExtendedMorphism.mappingClass ∧
      f.PreservesLabels Y₁.label Y₂.label

/-- The extended surface with the opposite orientation: the parametrisations are reflected, the
intersection form changes sign and the Lagrangian subspace is the same.

See more: standard textbooks -/
def _root_.ExtendedSurface.reverse (Y : ExtendedSurface) : ExtendedSurface where
  carrier := Y.carrier
  pl := Y.pl
  orientation := Y.orientation.reverse
  boundaryIndex := Y.boundaryIndex
  param i := Y.param i ∘ stdPLCircle.reflect
  param_injective i := (Y.param_injective i).comp stdPLCircle.reflect_injective
  param_isPLMap i := stdPLCircle.isPLMap_comp_reflect (Y.param_isPLMap i)
  param_disjoint i j hij := by
    simpa only [stdPLCircle.reflect_surjective.range_comp] using Y.param_disjoint hij
  iUnion_range_param := by
    simpa only [stdPLCircle.reflect_surjective.range_comp] using Y.iUnion_range_param
  param_orientation i := by
    obtain ⟨S, hcov, hS⟩ := Y.param_orientation i
    refine ⟨S.image fun xy => (stdPLCircle.reflect xy.2, stdPLCircle.reflect xy.1), fun z => ?_, ?_⟩
    · obtain ⟨xy, hxy, hz⟩ := hcov (stdPLCircle.reflect z)
      refine ⟨_, Finset.mem_image_of_mem _ hxy, ?_⟩
      rw [segment_symm]
      have := Set.mem_image_of_mem stdPLCircle.reflectLinear.toLinearMap.toAffineMap hz
      rw [image_segment] at this
      simpa only [Nat.reduceAdd, stdPLCircle.reflect, LinearMap.coe_toAffineMap,
        LinearEquiv.coe_coe, stdPLCircle.reflectLinear_reflectLinear] using this
    · simp only [Finset.mem_image]
      rintro _ ⟨xy, hxy, rfl⟩
      obtain ⟨hfw, a, p, q, hapq, hpq, hf⟩ := hS xy hxy
      refine ⟨hfw.reflect, a, q, p, ?_, by rwa [Finset.pair_comm], ?_⟩
      · have hperm : (![a, q, p] : Fin (2 + 1) → _) = ![a, p, q] ∘ Equiv.swap 1 2 := by
          funext k; fin_cases k <;> rfl
        show -Y.orientation.toFun _ = 1
        rw [hperm, Y.orientation.toFun_comp_perm, hapq, Equiv.Perm.sign_swap (by decide)]
        rfl
      · simpa only [Function.comp_apply, stdPLCircle.reflect_reflect, LinearMap.id_coe, id_eq]
          using hf.reverse_map LinearMap.id
  form := -Y.form
  form_isAlt x := by simp only [LinearMap.neg_apply, Y.form_isAlt x, neg_zero]
  form_isPLIntersectionForm c hc d hd := by
    simp only [LinearMap.neg_apply, Y.form_isPLIntersectionForm c hc d hd,
      PLIntersection.crossing, ← Finsupp.sum_neg]
    refine Finsupp.sum_congr fun e _ => Finsupp.sum_congr fun f _ => ?_
    simp only [PLIntersection.crossSign, Geometry.SimplicialComplex.Orientation.reverse]
    split_ifs <;> simp
  lagrangian := Y.lagrangian
  maximal_isotropic := by simpa only [LinearMap.neg_apply, neg_eq_zero] using Y.maximal_isotropic

/-- The reverse of a surface, with the same gluing of its boundary circles, gives the same space. -/
def _root_.ExtendedSurface.gluedSpaceReverse (Y : ExtendedSurface)
    (τ : Equiv.Perm Y.boundaryIndex) : Y.GluedSpace τ ≃ₜ Y.reverse.GluedSpace τ :=
  have key : ∀ s t : stdPLCircle, (t : Fin (2 + 1) →₀ ℝ) =
      Finsupp.equivMapDomain (Equiv.swap 1 2) (s : Fin (2 + 1) →₀ ℝ) →
      (stdPLCircle.reflect t : Fin (2 + 1) →₀ ℝ) =
        Finsupp.equivMapDomain (Equiv.swap 1 2) (stdPLCircle.reflect s : Fin (2 + 1) →₀ ℝ) :=
    fun s t hst => by
      show stdPLCircle.reflectLinear t = _
      rw [hst, ← stdPLCircle.reflectLinear_apply, ← stdPLCircle.reflectLinear_apply]
      rfl
  have hrel : ∀ x y, Y.reverse.GluingRel τ x y ↔ Y.GluingRel τ x y := fun x y => by
    constructor
    · rintro ⟨i, hi, s, t, hst, rfl, rfl⟩
      exact ⟨i, hi, _, _, key s t hst, rfl, rfl⟩
    · rintro ⟨i, hi, s, t, hst, rfl, rfl⟩
      exact ⟨i, hi, stdPLCircle.reflect s, stdPLCircle.reflect t, key s t hst,
        congrArg (Y.param i) (stdPLCircle.reflect_reflect s).symm,
        congrArg (Y.param (τ i)) (stdPLCircle.reflect_reflect t).symm⟩
  { toFun := Quot.lift (Quot.mk _) fun x y h => Quot.sound ((hrel x y).2 h)
    invFun := Quot.lift (Quot.mk _) fun x y h => Quot.sound ((hrel x y).1 h)
    left_inv := fun q => by induction q using Quot.ind; rfl
    right_inv := fun q => by induction q using Quot.ind; rfl
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

/-- The labelled extended surface with the opposite orientation and every label replaced by its
dual, the surface `(-Y, l̂)` whose space a duality pairs with that of `(Y, l)`.

See more: standard textbooks
Convention: only this surface; the pairing, its four conditions and the scalars `S` are the data of `PreModularFunctor.DualityAxiom`. -/
def reverse (Y : LabeledExtendedSurface L) : LabeledExtendedSurface L :=
  ⟨Y.toExtendedSurface.reverse, fun i => dual (Y.label i)⟩

/-- The homeomorphism `e` exhibits the labelled extended surface `Z` as the disjoint union of
`Y₁` and `Y₂`: it carries the Lagrangian subspace of `Z` to the sum of those of the two summands
and the form to the orthogonal sum of theirs, both inclusions preserve the orientations, the
boundary circles of `Z` are those of the summands with their parametrisations, and each keeps
its label.

See more: standard notion (the disjoint union of two labelled extended surfaces)
Convention: the union is any surface identified with the two summands by `e`, not a chosen one; this is only that relation, the axiom on a functor being `PreModularFunctor.DisjointUnionAxiom`. -/
def IsDisjointUnionVia (Y₁ Y₂ Z : LabeledExtendedSurface L)
    (e : Z.toExtendedSurface.carrier ≃ₜ
      Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier) :
    Prop :=
  let Z' := Z.toExtendedSurface; let Y₁' := Y₁.toExtendedSurface; let Y₂' := Y₂.toExtendedSurface
  (Z'.lagrangian.map (realH1MapHomeomorph e) = disjointUnionLagrangian Y₁' Y₂' ∧
    (∀ x y, Z'.form (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inl, continuous_inl⟩ x))
      (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inl, continuous_inl⟩ y)) = Y₁'.form x y) ∧
    (∀ x y, Z'.form (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inr, continuous_inr⟩ x))
      (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inr, continuous_inr⟩ y)) = Y₂'.form x y) ∧
    (∀ x y, Z'.form (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inl, continuous_inl⟩ x))
      (realH1MapHomeomorph e.symm (realH1Map ⟨Sum.inr, continuous_inr⟩ y)) = 0) ∧
    IsOrientationPreserving Y₁' Z' ⟨e.symm ∘ Sum.inl, e.symm.continuous.comp continuous_inl⟩ ∧
    IsOrientationPreserving Y₂' Z' ⟨e.symm ∘ Sum.inr, e.symm.continuous.comp continuous_inr⟩ ∧
    (∀ j, (∃ i, ∀ t, e (Z'.param j t) = .inl (Y₁'.param i t)) ∨
      ∃ i, ∀ t, e (Z'.param j t) = .inr (Y₂'.param i t)) ∧
    (∀ i, ∃ j, ∀ t, e (Z'.param j t) = .inl (Y₁'.param i t)) ∧
    ∀ i, ∃ j, ∀ t, e (Z'.param j t) = .inr (Y₂'.param i t)) ∧
  (∀ j i, (∀ t, e (Z'.param j t) = .inl (Y₁'.param i t)) → Z.label j = Y₁.label i) ∧
  ∀ j i, (∀ t, e (Z'.param j t) = .inr (Y₂'.param i t)) → Z.label j = Y₂.label i

end LabeledExtendedSurface

/-- The homeomorphism `e` exhibits `Z` as the surface `Y_g` glued from `Y`: `τ` is an involution of
the boundary circles, the circles moved by it being glued in pairs by the parametrisation-reversing
identification and the fixed ones left free, `e` maps `Z` onto the quotient, the Lagrangian of `Z`
is the image of that of `Y`, the projection respects the intersection forms and the orientations,
and every boundary circle of `Z` is a free circle of `Y` with its parametrisation.

See more: standard textbooks
Convention: `Y_g` is any extended surface so identified, not a chosen one; its form is its own intersection form, which `ExtendedSurface` requires; the two glued collections `C`, `C'` are recorded by the pairs of `τ`. -/
def ExtendedSurface.IsGluingVia (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : ExtendedSurface) (e : Z.carrier ≃ₜ Y.GluedSpace τ) : Prop :=
  Function.Involutive τ ∧ Z.lagrangian.map (realH1MapHomeomorph e) = Y.gluingLagrangian τ ∧
    (∀ x y, Z.form (realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap τ) x))
      (realH1MapHomeomorph e.symm (realH1Map (Y.gluingMap τ) y)) = Y.form x y) ∧
    (∀ c, Y.IsPositiveSubchart c → Function.Injective (fun x => e.symm (Y.gluingMap τ (c x))) →
      ∃ c', Z.IsPositiveChart c' ∧ Relation.ReflTransGen IsotopicThroughEmbeddings
        (((⟨e.symm, e.symm.continuous⟩ : C(_, _)).comp (Y.gluingMap τ)).comp c) c') ∧
    ∀ j, ∃ i, τ i = i ∧ ∀ t, e (Z.param j t) = Y.gluingMap τ (Y.param i t)

/-- The labellings `(l, x, x̂)` of `Y` that come from the labelling `l` of the glued surface `Z`
and a labelling `x` of the glued circles: partners under `τ` carry dual labels, and a free circle
carries the label of the circle of `Z` that it becomes.

See more: standard textbooks
Convention: read for `e` with `ExtendedSurface.IsGluingVia`, where every circle fixed by `τ` becomes a circle of `Z`; the axiom on a functor quantifies over such `e` alone. -/
def ExtendedSurface.GluingLabelings (Y : ExtendedSurface) (τ : Equiv.Perm Y.boundaryIndex)
    (Z : LabeledExtendedSurface L) (e : Z.toExtendedSurface.carrier ≃ₜ Y.GluedSpace τ) : Type :=
  {m : Y.boundaryIndex → L // (∀ i, τ i ≠ i → m (τ i) = dual (m i)) ∧ ∀ j i, τ i = i →
    (∀ t, e (Z.toExtendedSurface.param j t) = Y.gluingMap τ (Y.param i t)) → m i = Z.label j}

/-- The extended surface `Y` is a disk: its carrier is homeomorphic to the closed unit disc of
the plane, and it has exactly one boundary circle, which goes onto the unit circle.

See more: standard notion (the extended disk: a disc with one parametrised boundary circle)
Convention: a property of a surface, which every extended disk has; the axiom on the spaces of labelled disks is `PreModularFunctor.DiskAxiom`. -/
def ExtendedSurface.IsDisk (Y : ExtendedSurface) : Prop :=
  ∃ (e : Y.carrier ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) (i : Y.boundaryIndex),
    (∀ j, j = i) ∧ range (fun t => (e (Y.param i t) : EuclideanSpace ℝ (Fin 2))) = Metric.sphere 0 1

/-- The extended surface `Y` is an annulus: its carrier is homeomorphic to a circle times an
interval, it has exactly two boundary circles, which go onto the two ends, and their
parametrisations agree along the interval after one of them is reflected.

See more: standard notion (the extended annulus: a cylinder with two parametrised boundary circles)
Convention: the two circles run in opposite directions along the cylinder, as for boundary orientations, and their marked points match; the axiom on the spaces of labelled annuli is `PreModularFunctor.AnnulusAxiom`. -/
def ExtendedSurface.IsAnnulus (Y : ExtendedSurface) : Prop :=
  ∃ (e : Y.carrier ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × unitInterval)
    (i₀ i₁ : Y.boundaryIndex), i₀ ≠ i₁ ∧ (∀ j, j = i₀ ∨ j = i₁) ∧
    range (e ∘ Y.param i₀) = univ ×ˢ {0} ∧ range (e ∘ Y.param i₁) = univ ×ˢ {1} ∧
    ∀ s t : stdPLCircle, (t : Fin (2 + 1) →₀ ℝ) =
      stdPLCircle.reflectLinear (s : Fin (2 + 1) →₀ ℝ) →
        (e (Y.param i₁ t)).1 = (e (Y.param i₀ s)).1

variable [Finite L]

/-- The functor underlying a modular functor: a complex vector space of finite dimension for each
labelled extended surface over a finite label set and, for each morphism, an isomorphism of the
spaces, respecting identities and composition.

See more: standard notion (the functor underlying a modular functor on labelled extended surfaces)
Convention: the weight of a composite is `n₂ + n₁ + σ((f₂f₁)_* L₁, f₂_* L₂, L₃)`, with `σ` the signature of `(a + b, a' + b') ↦ ω(a, b')` on `(A + B) ∩ C`, which is Wall's triple index with a plus sign; authors who subtract `σ` use the opposite weight. -/
structure PreModularFunctor (L : Type) [ModularFunctor.LabelSet L] [Finite L] where
  /-- The vector space of a labelled extended surface. -/
  space : LabeledExtendedSurface L → ModuleCat.{0} ℂ
  /-- The vector spaces are finite-dimensional. -/
  finiteDimensional : ∀ Y, FiniteDimensional ℂ (space Y)
  /-- The isomorphism of vector spaces that a morphism induces. -/
  map : ∀ {Y₁ Y₂ : LabeledExtendedSurface L}, Y₁.Hom Y₂ → space Y₁ ≃ₗ[ℂ] space Y₂
  /-- Identities induce identities. -/
  map_id : ∀ {Y : LabeledExtendedSurface L} (f : Y.Hom Y),
    f.toExtendedMorphism = ExtendedMorphism.id _ → map f = LinearEquiv.refl ℂ _
  /-- Composites induce composites. -/
  map_comp : ∀ {Y₁ Y₂ Y₃ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) (g : Y₂.Hom Y₃)
    (h : Y₁.Hom Y₃), h.toExtendedMorphism = g.toExtendedMorphism.comp f.toExtendedMorphism →
      map h = (map f).trans (map g)

attribute [instance] PreModularFunctor.finiteDimensional

namespace PreModularFunctor

variable (V : PreModularFunctor L)

/-- The isomorphism of vector spaces that a morphism `f` induces. -/
abbrev pushforward {Y₁ Y₂ : LabeledExtendedSurface L} (f : Y₁.Hom Y₂) :
    V.space Y₁ ≃ₗ[ℂ] V.space Y₂ :=
  V.map f

end PreModularFunctor
