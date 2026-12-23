/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.HQFT.FundamentalClasses
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Canon.Lemmas.HQFT.CircleModels
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Mathlib.Algebra.Ring.NegOnePow

/-!
# The sign of the degree, as a symmetry of the trivial theory over the circle

A closed oriented one-manifold over the circle has a degree.  The degree is additive under disjoint
union, it is kept by homeomorphisms over the circle, and the two ends of a cobordism over the circle
have the same degree.  So multiplication by the sign `(-1) ^ degree` is an involution of the trivial
homotopy quantum field theory over the circle, and on the circle with the identity map it is `-1`.

## Main definitions

* `ComplementaryLemmas.CircleSign.signHom`: the involution.

## Main results

* `ComplementaryLemmas.CircleSign.signHom_app_app`: its square is the identity.
* `ComplementaryLemmas.CircleSign.signHom_app_circle`: it is `-1` on the circle with the identity map.
-/

open CategoryTheory HQFT HQFT.Model Canon.Models.Annulus Bordism.HQFTBridge AlgebraicTopology
open scoped Manifold TensorProduct

noncomputable section

namespace ComplementaryLemmas.CircleSign

/-- A fundamental cycle of the circle `ℝ/ℤ`. -/
def circleCycle : singularChain oddRowCircle.M 1 :=
  ((fundamentalClasses 0).nonempty oddRowCircle).some

/-- The chosen chain represents the orientation of the circle. -/
theorem isFundamentalCycle_circleCycle :
    Manifold.IsFundamentalCycle oddRowCircle.orientation.toOrientation circleCycle :=
  ((fundamentalClasses 0).nonempty oddRowCircle).some_mem

/-- The unit circle is the circle `ℝ/ℤ`. -/
def unwind : C(Circle, oddRowCircle.M) :=
  ⟨(AddCircle.homeomorphCircle one_ne_zero).symm, (AddCircle.homeomorphCircle _).symm.continuous⟩

/-- The identification of the unit circle with `ℝ/ℤ` is the inverse of the standard one. -/
theorem unwind_windMap (θ : Circ) : unwind (windMap θ) = θ := by
  refine (AddCircle.homeomorphCircle (T := 1) one_ne_zero).symm_apply_eq.2 ?_
  exact (AddCircle.homeomorphCircle_apply one_ne_zero θ).symm

/-- The integer `k` is the degree of the characteristic map of `M`. -/
def HasDegree (M : XManifold.{0} Circle 1 1) (k : ℤ) : Prop :=
  ∃ a, Manifold.IsFundamentalCycle M.orientation.toOrientation a ∧
    ∃ w : singularChain oddRowCircle.M 2, singularChainBoundary oddRowCircle.M 2 w =
      singularChainPush 1 (unwind.comp M.charMap) a - k • circleCycle

/-- The circle is connected. -/
instance : ConnectedSpace oddRowCircle.M :=
  inferInstanceAs (ConnectedSpace Circ)

/-- The map of a closed one-manifold over the circle has a degree. -/
theorem exists_hasDegree (M : XManifold.{0} Circle 1 1) : ∃ k, HasDegree M k := by
  obtain ⟨a, ha⟩ := (fundamentalClasses 0).nonempty M.toPointedClosedManifold
  have ha' : Manifold.IsFundamentalCycle M.orientation.toOrientation a := ha
  obtain ⟨k, w, hw⟩ := isFundamentalCycle_circleCycle.exists_boundary_eq_sub_zsmul (d := 0)
    (c := singularChainPush 1 (unwind.comp M.charMap) a) (by
      rw [singularChainBoundary_singularChainPush, ha'.boundary_eq_zero, map_zero])
  exact ⟨k, a, ha', w, hw⟩

/-- The degree is unique. -/
theorem HasDegree.unique {M : XManifold.{0} Circle 1 1} {k l : ℤ} (hk : HasDegree M k)
    (hl : HasDegree M l) : k = l := by
  obtain ⟨a, ha, v, hv⟩ := hk
  obtain ⟨b, hb, w, hw⟩ := hl
  obtain ⟨c, hc⟩ := ha.exists_boundary_eq_sub hb
  by_contra hkl
  refine isFundamentalCycle_circleCycle.zsmul_ne_boundary (d := 0) (N := k - l)
    (sub_ne_zero.2 hkl) (w - v - singularChainPush 2 (unwind.comp M.charMap) c) ?_
  rw [map_sub, map_sub, hv, hw, singularChainBoundary_singularChainPush, hc, map_sub]
  module

/-- The degree of the characteristic map of a closed one-manifold over the circle. -/
def degree (M : XManifold.{0} Circle 1 1) : ℤ :=
  (exists_hasDegree M).choose

/-- The chosen integer is the degree. -/
theorem hasDegree_degree (M : XManifold.{0} Circle 1 1) : HasDegree M (degree M) :=
  (exists_hasDegree M).choose_spec

/-- The chosen degree is any integer that is the degree. -/
theorem HasDegree.degree_eq {M : XManifold.{0} Circle 1 1} {k : ℤ} (hk : HasDegree M k) :
    degree M = k :=
  (hasDegree_degree M).unique hk

/-- Homeomorphic manifolds over the circle have the same degree. -/
theorem degree_eq_of_xHomeomorph {M N : XManifold.{0} Circle 1 1} (f : M.XHomeomorph N) :
    degree N = degree M := by
  obtain ⟨a, ha, w, hw⟩ := hasDegree_degree M
  have hp : M.orientation.toOrientation.Preserves N.orientation.toOrientation f.toDiffeomorph :=
    (ManifoldOrientation.isPreserving_iff_preservesAt _ _).1 f.isPreserving
  refine HasDegree.degree_eq ⟨_, ha.push_diffeomorph f.toDiffeomorph hp, w, hw.trans ?_⟩
  rw [← singularChainPush_comp]
  congr 3
  exact ContinuousMap.ext fun m => congrArg unwind (f.charMap_comp m).symm

/-- The degree is additive under disjoint union. -/
theorem degree_disjointUnion {M N L : XManifold.{0} Circle 1 1} (D : M.DisjointUnion N L) :
    degree L = degree M + degree N := by
  obtain ⟨a, ha, v, hv⟩ := hasDegree_degree M
  obtain ⟨b, hb, w, hw⟩ := hasDegree_degree N
  let i : C(M.M, L.M) := ⟨D.i, D.isLocalDiffeomorph_i.contMDiff.continuous⟩
  let j : C(N.M, L.M) := ⟨D.j, D.isLocalDiffeomorph_j.contMDiff.continuous⟩
  have hD : IsOrientedDisjointUnion M.orientation N.orientation L.orientation i j :=
    ⟨D.isLocalDiffeomorph_i.isLocalHomeomorph.isOpenEmbedding_of_injective D.injective_i,
      D.isLocalDiffeomorph_j.isLocalHomeomorph.isOpenEmbedding_of_injective D.injective_j,
      D.isPreserving_i, D.isPreserving_j, D.isCompl_range⟩
  refine HasDegree.degree_eq ⟨_, (fundamentalClasses 0).cycles_disjointUnion _ _ _ i j hD a ha b hb,
    v + w, ?_⟩
  have hi : singularChainPush 1 (unwind.comp L.charMap) (singularChainPush 1 i a) =
      singularChainPush 1 (unwind.comp M.charMap) a := by
    rw [← singularChainPush_comp]
    congr 2
    exact ContinuousMap.ext fun m => congrArg unwind (D.charMap_i m)
  have hj : singularChainPush 1 (unwind.comp L.charMap) (singularChainPush 1 j b) =
      singularChainPush 1 (unwind.comp N.charMap) b := by
    rw [← singularChainPush_comp]
    congr 2
    exact ContinuousMap.ext fun m => congrArg unwind (D.charMap_j m)
  change _ = singularChainPush 1 (unwind.comp L.charMap)
    (singularChainPush 1 i a + singularChainPush 1 j b) - _
  rw [map_add, map_add, hv, hw, hi, hj]
  module

/-- An empty manifold has degree zero. -/
theorem degree_of_isEmpty (M : XManifold.{0} Circle 1 1) (hM : IsEmpty M.M) : degree M = 0 := by
  obtain ⟨a, ha⟩ := (fundamentalClasses 0).nonempty M.toPointedClosedManifold
  have : IsEmpty ((TopCat.toSSet.obj (TopCat.of M.M)).obj (Opposite.op (SimplexCategory.mk 1))) :=
    ⟨fun σ => hM.elim (TopCat.toSSetObjEquiv (TopCat.of M.M) _ σ (stdSimplex.vertex 0))⟩
  have h0 : a = 0 := Subsingleton.elim (α := _ →₀ ℤ) _ _
  exact HasDegree.degree_eq ⟨a, ha, 0, by simp [h0]⟩

/-- The two ends of a cobordism over the circle have the same degree. -/
theorem degree_xBase₁ (W : XCobordism.{0} Circle 1 1) : degree W.xBase₁ = degree W.xBase₀ := by
  obtain ⟨a, ha, v, hv⟩ := hasDegree_degree W.xBase₀
  obtain ⟨b, hb⟩ := (fundamentalClasses 0).nonempty W.base₁
  obtain ⟨B, -, hB⟩ := (fundamentalClasses 0).exists_chains W.toCobordism a ha b hb
  refine HasDegree.degree_eq ⟨b, hb, v + singularChainPush 2 (unwind.comp W.charMap) B, ?_⟩
  rw [singularBoundary_apply] at hB
  have hB' : singularChainPush 1 (unwind.comp W.charMap) (singularChainBoundary W.W 2 B) =
      -singularChainPush 1 (unwind.comp W.xBase₀.charMap) a +
        singularChainPush 1 (unwind.comp W.xBase₁.charMap) b := by
    rw [hB, map_add, map_neg]
    congr 1
    · exact congrArg Neg.neg (singularChainPush_comp 1 (unwind.comp W.charMap) _ a).symm
    · exact (singularChainPush_comp 1 (unwind.comp W.charMap) _ b).symm
  rw [map_add, hv, singularChainBoundary_singularChainPush, hB']
  abel

/-- The identity of the circle has degree one. -/
theorem degree_circle : degree (circleX windMap windMap_zero) = 1 := by
  refine HasDegree.degree_eq ⟨circleCycle, isFundamentalCycle_circleCycle, 0, ?_⟩
  have h : unwind.comp (circleX windMap windMap_zero).charMap = ContinuousMap.id _ :=
    ContinuousMap.ext unwind_windMap
  have h' : singularChainPush 1 (ContinuousMap.id oddRowCircle.M) circleCycle = circleCycle :=
    Finsupp.mapDomain_id
  rw [h, map_zero, one_smul]
  exact (sub_eq_zero.2 h').symm

variable (K : Type*) [CommRing K]

/-- The sign `(-1) ^ degree` of a closed one-manifold over the circle. -/
def degreeSign (M : XManifold.{0} Circle 1 1) : K :=
  ((degree M).negOnePow : ℤ)

/-- The square of the sign is one. -/
theorem degreeSign_mul_self (M : XManifold.{0} Circle 1 1) :
    degreeSign K M * degreeSign K M = 1 := by
  rw [degreeSign, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- **The sign of the degree is an involution of the trivial theory over the circle.** -/
def signHom : HQFT.Hom (DefectTQFT.trivialHQFT.{0} Circle 1 1 K)
    (DefectTQFT.trivialHQFT.{0} Circle 1 1 K) where
  app M := degreeSign K M • (LinearMap.id : K →ₗ[K] K)
  app_act f := by
    rw [degreeSign, degree_eq_of_xHomeomorph f]
    rfl
  app_tensor {M N L} D := by
    refine LinearMap.ext_ring ?_
    change (1 : K) ⊗ₜ[K] (degreeSign K L * 1) =
      (degreeSign K M * 1) ⊗ₜ[K] (degreeSign K N * 1)
    have h : degreeSign K L = degreeSign K M * degreeSign K N := by
      rw [degreeSign, degree_disjointUnion D, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
      rfl
    rw [mul_one, mul_one, mul_one, h, ← smul_eq_mul, ← TensorProduct.smul_tmul, smul_eq_mul,
      mul_one]
  app_unit M h := by
    refine LinearMap.ext_ring ?_
    change degreeSign K M * 1 = 1
    rw [degreeSign, degree_of_isEmpty M h]
    simp
  app_τ W := by
    rw [degreeSign, degree_xBase₁]
    rfl

/-- The involution multiplies by the sign of the degree. -/
theorem signHom_app_apply (M : XManifold.{0} Circle 1 1) (v : K) :
    (signHom K).app M v = degreeSign K M * v := rfl

/-- The square of the involution is the identity. -/
theorem signHom_app_app (M : XManifold.{0} Circle 1 1) (v : K) :
    (signHom K).app M ((signHom K).app M v) = v := by
  rw [signHom_app_apply, signHom_app_apply, ← mul_assoc, degreeSign_mul_self, one_mul]

/-- The involution is `-1` on the circle with the identity map. -/
theorem signHom_app_circle (v : K) :
    (signHom K).app (circleX windMap windMap_zero) v = -v := by
  have h : degreeSign K (circleX windMap windMap_zero) = -1 := by
    rw [degreeSign, degree_circle]
    simp
  rw [signHom_app_apply, h]
  exact neg_one_mul v

end ComplementaryLemmas.CircleSign

end
