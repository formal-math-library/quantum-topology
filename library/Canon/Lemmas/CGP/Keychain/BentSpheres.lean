/-
The bent cylinders over a decorated sphere as decorated cobordisms.
-/
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.CGP.Keychain.BentDiagram
import Canon.Lemmas.CGP.Keychain.Halves
import Canon.Lemmas.CGP.SphereFlip
import Canon.Lemmas.CGP.UnitBall.CoBall
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.QuantumGroup.UnrolledProjective

/-!
# The bent cylinders over a decorated sphere

For an odd level and `k ≠ 0` the two halves of `S² × S¹` carry the vertical ribbons over the three
marked points of `Ŝ_k`, the zero class and the weight `0`: a decorated cobordism from the empty
surface to the disjoint union of the mirror of `Ŝ_k` and `Ŝ_k`, and one back to the empty surface.

## Main definitions and results

* `CGP.Keychain.inCobordism`, `CGP.Keychain.outCobordism`: the two decorated cobordisms.
* `CGP.Keychain.mem_support_inCobordism`, `CGP.Keychain.mem_support_outCobordism`: their graphs
  are the segments over the marked points.
* `CGP.Keychain.figure_inCobordism`, `CGP.Keychain.figure_outCobordism`: their figures.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

namespace CGP

namespace Keychain

variable {r : ℕ} [NeZero r]

/-! ### The reflection -/

/-- The reflection is an involution. -/
theorem mirror_mirror (x : ((ClosedOrientedManifold.sphere 2)).carrier) : mirror (mirror x) = x :=
  Subtype.ext (Submodule.reflection_reflection _ x.1)

/-- The differential of the reflection, in space. -/
theorem spaceVector_mirror (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    spaceVector (mirror x) (mfderiv (𝓡 2) (𝓡 2) mirror x v) =
      axisReflection 0 (spaceVector x v) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    (axisReflection 0).toContinuousLinearEquiv.toContinuousLinearMap with hA
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → _) x :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2) (m := 1))
      x).mdifferentiableAt one_ne_zero
  have hcoe' : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 → _) (mirror x) :=
    ((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (2 + 1))) (n := 2) (m := 1))
      _).mdifferentiableAt one_ne_zero
  have h1 := mfderiv_comp_apply (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))) x hcoe'
    (mirror.mdifferentiable (by simp) x) v
  have h2 := mfderiv_comp_apply x (g := A) A.differentiableAt.mdifferentiableAt hcoe v
  rw [mfderiv_eq_fderiv, A.fderiv] at h2
  exact h1.symm.trans h2

/-- The reflection keeps the framing vectors of the marked points of the great circle. -/
theorem mfderiv_mirror_sphereMark {x y : ((ClosedOrientedManifold.sphere 2)).carrier} (hx : x.1 1 =
    0) (hy : y.1 1 = 0)
    (h : mirror x = y) :
    (mfderiv (𝓡 2) (𝓡 2) mirror x (sphereTangent x (EuclideanSpace.single 1 1)
      (inner_single_one hx)) : EuclideanSpace ℝ (Fin 2)) =
      sphereTangent y (EuclideanSpace.single 1 1) (inner_single_one hy) := by
  subst h
  refine spaceVector_injective (mirror x) ?_
  refine (spaceVector_mirror x _).trans ?_
  refine ((congrArg (axisReflection 0) (spaceVector_sphereTangent x _ _)).trans ?_).trans
    (spaceVector_sphereTangent (mirror x) _ _).symm
  exact axisReflection_single_of_ne (by decide) 1

/-! ### The marked points -/

/-- The marked point `p` of the mirror is the reflected marked point `q`, with the other sign. -/
def IsMirrorMark (p q : MarkedPoint r (ClosedOrientedManifold.sphere 2)) : Prop :=
  mirror q.pt = p.pt ∧ q.colour = p.colour ∧ p.positive = !q.positive ∧
    (mfderiv (𝓡 2) (𝓡 2) mirror q.pt q.vec : EuclideanSpace ℝ (Fin 2)) = p.vec

/-- The three places of the marked points of the mirror. -/
theorem point_three :
    DecoratedSurface.IsStandardSphere.point 3 0 = leftPole ∧
      DecoratedSurface.IsStandardSphere.point 3 1 = topPole ∧
      DecoratedSurface.IsStandardSphere.point 3 2 = rightPole := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Subtype.ext ?_ <;>
    change DecoratedSurface.IsStandardSphere.planeVector _ _ = _ <;>
    rw [DecoratedSurface.IsStandardSphere.planeVector_eq] <;>
    ext j <;> fin_cases j <;>
    norm_num [stereoVector, DecoratedSurface.IsStandardSphere.scale, leftPole, topPole, rightPole]

/-- The three marked points of the mirror are the reflections of the points coloured by `V_0`, `σ^k`
and `V_0` on the great circle, those of `Ŝ_k` for `k ≠ 0`. -/
theorem isMirrorMark_mark (hr : Odd r) (k : ℤ) :
    ∀ j, IsMirrorMark (DecoratedSurface.IsStandardSphere.mark (mirrorTerms r k) (fun _ => 0)
      (fun j => by
        fin_cases j
        exacts [hasDegree_typicalModule_zero hr, hasDegree_sigmaModule_zero k,
          hasDegree_typicalModule_zero hr]) j)
      (![sphereRightMark r, sphereTopMark r k, sphereLeftMark r] j) := by
  obtain ⟨h0, h1, h2⟩ := point_three
  intro j
  fin_cases j
  · exact ⟨sphereIsometry_axisReflection_zero_rightPole.trans h0.symm, rfl, rfl,
      mfderiv_mirror_sphereMark rightPole_one
        (DecoratedSurface.IsStandardSphere.point_apply_one _ _)
        (sphereIsometry_axisReflection_zero_rightPole.trans h0.symm)⟩
  · exact ⟨sphereIsometry_axisReflection_zero_topPole.trans h1.symm, rfl, rfl,
      mfderiv_mirror_sphereMark topPole_one
        (DecoratedSurface.IsStandardSphere.point_apply_one _ _)
        (sphereIsometry_axisReflection_zero_topPole.trans h1.symm)⟩
  · exact ⟨sphereIsometry_axisReflection_zero_leftPole.trans h2.symm, rfl, rfl,
      mfderiv_mirror_sphereMark leftPole_one
        (DecoratedSurface.IsStandardSphere.point_apply_one _ _)
        (sphereIsometry_axisReflection_zero_leftPole.trans h2.symm)⟩

/-- For `k ≠ 0` every marked point of the mirror is the reflection of one of `Ŝ_k`. -/
theorem exists_mem_marks_sphere (hr : Odd r) {k : ℤ} (hk : k ≠ 0)
    {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hp : p ∈ (mirrorSphere hr k).marks) :
    ∃ q ∈ (sphere r k).marks, IsMirrorMark p q := by
  obtain ⟨j, rfl⟩ := hp
  refine ⟨_, ?_, isMirrorMark_mark hr k j⟩
  fin_cases j
  exacts [sphereRightMark_mem_marks_sphere k, sphereTopMark_mem_marks_sphere hk,
    sphereLeftMark_mem_marks_sphere k]

/-- For `k = 0` this fails: the marked point coloured by `σ^0` is the reflection of none of `Ŝ_0`. -/
theorem exists_mem_marks_mirrorSphere_zero (hr : Odd r) :
    ∃ p ∈ (mirrorSphere hr 0).marks, ∀ q ∈ (sphere r 0).marks, ¬IsMirrorMark p q := by
  refine ⟨_, mem_range_self (1 : Fin 3), fun q hq h => ?_⟩
  have h1 : mirror q.pt = topPole := h.1.trans point_three.2.1
  rcases eq_of_mem_marks_sphere hq with rfl | rfl | ⟨h0, -⟩
  · exact topPole_ne_rightPole (h1.symm.trans sphereIsometry_axisReflection_zero_leftPole)
  · exact topPole_ne_leftPole (h1.symm.trans sphereIsometry_axisReflection_zero_rightPole)
  · exact h0 rfl

/-- Every marked point of `Ŝ_k` has its reflection in the mirror. -/
theorem exists_mem_marks_mirror (hr : Odd r) {k : ℤ}
    {q : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hq : q ∈ (sphere r k).marks) :
    ∃ p ∈ (mirrorSphere hr k).marks, IsMirrorMark p q := by
  have key : ∀ j : Fin (mirrorTerms r k).length, ∃ p ∈ (mirrorSphere hr k).marks,
      IsMirrorMark p (![sphereRightMark r, sphereTopMark r k, sphereLeftMark r] j) :=
    fun j => ⟨_, mem_range_self j, isMirrorMark_mark hr k j⟩
  rcases eq_of_mem_marks_sphere hq with rfl | rfl | ⟨-, rfl⟩
  exacts [key (2 : Fin 3), key (0 : Fin 3), key (1 : Fin 3)]

/-- For odd `r` all marked points of `Ŝ_k` have degree zero. -/
theorem degree_eq_zero_of_mem_marks (hr : Odd r) {k : ℤ} {q : MarkedPoint r
    (ClosedOrientedManifold.sphere 2)}
    (hq : q ∈ (sphere r k).marks) : q.degree = 0 := by
  rcases eq_of_mem_marks_sphere hq with rfl | rfl | ⟨-, rfl⟩
  exacts [UnitBall.sphereRightMark_degree_eq_zero hr, UnitBall.sphereRightMark_degree_eq_zero hr,
    sphereTopMark_degree r k]

/-- For odd `r` the common boundary of the bent cylinders has the zero class. -/
theorem surface_cohomologyClass_eq_zero (hr : Odd r) (k : ℤ) :
    (surface hr k).cohomologyClass = 0 := by
  refine DecoratedSurface.sum_cohomologyClass_eq_zero ?_ ?_
  · show DecoratedSurface.IsStandardSphere.sphereClass (mirrorTerms r k) (fun _ => 0) _ = 0
    simp only [DecoratedSurface.IsStandardSphere.sphereClass, anchoredClass, neg_zero, ite_self,
      pairClass_zero, dite_eq_ite, Finset.sum_const_zero]
  · show polarClass _ _ _ _ (subsingleton_preimage_range_const bottomPole)
        (sphereRightMark r).degree = 0
    rw [UnitBall.sphereRightMark_degree_eq_zero hr]
    exact windingClass_zero _ _ _ _

/-! ### The graphs -/

instance nonempty_sphere_surface (k : ℤ) : Nonempty (sphere r k).surface.carrier :=
  ⟨bottomPole⟩

/-- A system of discs around the marked points of `Ŝ_k`. -/
def discs (r : ℕ) [NeZero r] (k : ℤ) :
    MarkDiscs (sphere r k) (exists_markDiscs (sphere r k)).choose :=
  (exists_markDiscs (sphere r k)).choose_spec.some

/-- The outgoing collar of the first half. -/
theorem inHalf_outCollar (u : ℝ) (hu : 0 ≤ u) (y : ((ClosedOrientedManifold.sphere 2)).carrier) :
    inHalf.outCollar (Manifold.halfLineMk u, Sum.inl (mirror y)) =
        cylinderPoint (ClosedOrientedManifold.sphere 2) (collarProfile u) y ∧
      inHalf.outCollar (Manifold.halfLineMk u, Sum.inr y) =
        cylinderPoint (ClosedOrientedManifold.sphere 2) (1 - collarProfile u) y := by
  refine ⟨?_, cylinder_outCollar_eq (ClosedOrientedManifold.sphere 2) hu y⟩
  show (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).inCollar (Manifold.halfLineMk u, mirror
      (mirror y)) = _
  rw [mirror_mirror]
  exact cylinder_inCollar_eq (ClosedOrientedManifold.sphere 2) hu y

/-- The incoming collar of the second half. -/
theorem outHalf_inCollar (u : ℝ) (hu : 0 ≤ u) (y : ((ClosedOrientedManifold.sphere 2)).carrier) :
    outHalf.inCollar (Manifold.halfLineMk u, Sum.inl (mirror y)) =
        cylinderPoint (ClosedOrientedManifold.sphere 2) (1 - collarProfile u) y ∧
      outHalf.inCollar (Manifold.halfLineMk u, Sum.inr y) =
        cylinderPoint (ClosedOrientedManifold.sphere 2) (collarProfile u) y := by
  refine ⟨?_, cylinder_inCollar_eq (ClosedOrientedManifold.sphere 2) hu y⟩
  show (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).outCollar (Manifold.halfLineMk u,
      mirror (mirror y)) = _
  rw [mirror_mirror]
  exact cylinder_outCollar_eq (ClosedOrientedManifold.sphere 2) hu y

/-- The drawing of a bent ribbon is a product with a collar at its end in the mirror. -/
theorem isProductEnd_mirror {k : ℤ} {n : ℕ} (D : MarkDiscs (sphere r k) n)
    (c : EuclideanHalfSpace 1 × (((ClosedOrientedManifold.sphere 2)).sum
        (ClosedOrientedManifold.sphere 2)).carrier → (BordismB.cylinder
        (ClosedOrientedManifold.sphere 2)).carrier)
    (top : Bool) (i : Fin n) {p : MarkedPoint r (ClosedOrientedManifold.sphere 2)} (hp :
        IsMirrorMark p (D.mark i))
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ y : ((ClosedOrientedManifold.sphere 2)).carrier, c (Manifold.halfLineMk
        u, Sum.inl (mirror y)) =
      cylinderPoint (ClosedOrientedManifold.sphere 2) (MarkDiscs.endHeight (!top) u) y) :
    IsProductEnd c (BentTube.nhd n top) (D.bentChart top) top (D.bentEnd top (i, !top))
      (p.inl (S' := (ClosedOrientedManifold.sphere 2))) := by
  obtain ⟨hpt, hcol, hpos, hvec⟩ := hp
  refine D.isProductEnd_bent c top (i, !top) (Sum.inl ∘ mirror)
    (ContMDiff.inl.comp mirror.contMDiff) _ hcol ?_ (congrArg Sum.inl hpt) ?_ hc
  · show _ = p.positive
    rw [hpos]
    simp only [RibbonGraphB.upward, strands]
    cases top <;> cases (D.mark i).positive <;> rfl
  · exact (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2)
      (M := ((ClosedOrientedManifold.sphere 2)).carrier) (M' := ((ClosedOrientedManifold.sphere
          2)).carrier) mirror (D.mark i).pt) (D.mark i).vec).trans hvec

/-- The drawing of a bent ribbon is a product with a collar at its end in the sphere. -/
theorem isProductEnd_sphere {k : ℤ} {n : ℕ} (D : MarkDiscs (sphere r k) n)
    (c : EuclideanHalfSpace 1 × (((ClosedOrientedManifold.sphere 2)).sum
        (ClosedOrientedManifold.sphere 2)).carrier → (BordismB.cylinder
        (ClosedOrientedManifold.sphere 2)).carrier)
    (top : Bool) (i : Fin n)
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ y : ((ClosedOrientedManifold.sphere 2)).carrier, c (Manifold.halfLineMk
        u, Sum.inr y) =
      cylinderPoint (ClosedOrientedManifold.sphere 2) (MarkDiscs.endHeight top u) y) :
    IsProductEnd c (BentTube.nhd n top) (D.bentChart top) top (D.bentEnd top (i, top))
      ((D.mark i).inr (S := (ClosedOrientedManifold.sphere 2))) := by
  refine D.isProductEnd_bent c top (i, top) (Sum.inr ∘ id) (ContMDiff.inr.comp contMDiff_id) _
    rfl ?_ rfl ?_ hc
  · show _ = (D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases top <;> cases (D.mark i).positive <;> rfl
  · refine (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2)
      (M := ((ClosedOrientedManifold.sphere 2)).carrier) (M' := ((ClosedOrientedManifold.sphere
          2)).carrier) id (D.mark i).pt) (D.mark i).vec).trans ?_
    exact DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := (D.mark i).pt)) (D.mark i).vec

variable (hr : Odd r) {k : ℤ} (hk : k ≠ 0)

include hk

/-- The graph of the first half: the bent ribbons with their ends on the top face. -/
def inGraph : CobordismGraph (S := DecoratedSurface.empty r) (S' := surface hr k) inHalf where
  bottom := (discs r k).bentBoundary true false
  top := (discs r k).bentBoundary true true
  diagram := (discs r k).bentDiagram true
  nhd := BentTube.nhd _ true
  chart _ := (discs r k).bentChart true
  isOpen_nhd := BentTube.isOpen_nhd _ true
  support_subset_nhd := (discs r k).support_bentDiagram_subset true
  contMDiffOn_chart _ := (discs r k).contMDiffOn_bentChart true
  injOn_chart _ := (discs r k).injOn_bentChart true
  preservesAt_chart _ _ hp := (discs r k).preservesAt_bentChart true hp
  bottom_end a ha := Bool.noConfusion ha.1
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    cases e
    · obtain ⟨p, hp, hpq⟩ := exists_mem_marks_mirror hr ((discs r k).mark_mem i)
      exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, MarkDiscs.bentNhd_nonempty _ true i,
        isProductEnd_mirror _ _ true i hpq fun u hu y => (inHalf_outCollar u hu y).1⟩
    · exact ⟨_, Or.inr ⟨_, (discs r k).mark_mem i, rfl⟩, MarkDiscs.bentNhd_nonempty _ true i,
        isProductEnd_sphere _ _ true i fun u hu y => (inHalf_outCollar u hu y).2⟩
  marks_top := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, hpq⟩ := exists_mem_marks_sphere hr hk hp
      obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
      exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, MarkDiscs.bentNhd_nonempty _ true i,
        isProductEnd_mirror _ _ true i hpq fun u hu y => (inHalf_outCollar u hu y).1⟩
    · obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
      exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, MarkDiscs.bentNhd_nonempty _ true i,
        isProductEnd_sphere _ _ true i fun u hu y => (inHalf_outCollar u hu y).2⟩

/-- The graph of the second half: the bent ribbons with their ends on the bottom face. -/
def outGraph : CobordismGraph (S := surface hr k) (S' := DecoratedSurface.empty r) outHalf where
  bottom := (discs r k).bentBoundary false false
  top := (discs r k).bentBoundary false true
  diagram := (discs r k).bentDiagram false
  nhd := BentTube.nhd _ false
  chart _ := (discs r k).bentChart false
  isOpen_nhd := BentTube.isOpen_nhd _ false
  support_subset_nhd := (discs r k).support_bentDiagram_subset false
  contMDiffOn_chart _ := (discs r k).contMDiffOn_bentChart false
  injOn_chart _ := (discs r k).injOn_bentChart false
  preservesAt_chart _ _ hp := (discs r k).preservesAt_bentChart false hp
  top_end a ha := Bool.noConfusion ha.1
  marks_top p hp := (Set.notMem_empty p hp).elim
  bottom_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    cases e
    · exact ⟨_, Or.inr ⟨_, (discs r k).mark_mem i, rfl⟩, MarkDiscs.bentNhd_nonempty _ false i,
        isProductEnd_sphere _ _ false i fun u hu y => (outHalf_inCollar u hu y).2⟩
    · obtain ⟨p, hp, hpq⟩ := exists_mem_marks_mirror hr ((discs r k).mark_mem i)
      exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, MarkDiscs.bentNhd_nonempty _ false i,
        isProductEnd_mirror _ _ false i hpq fun u hu y => (outHalf_inCollar u hu y).1⟩
  marks_bottom := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩)
    · obtain ⟨q, hq, hpq⟩ := exists_mem_marks_sphere hr hk hp
      obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
      exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, MarkDiscs.bentNhd_nonempty _ false i,
        isProductEnd_mirror _ _ false i hpq fun u hu y => (outHalf_inCollar u hu y).1⟩
    · obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
      exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, MarkDiscs.bentNhd_nonempty _ false i,
        isProductEnd_sphere _ _ false i fun u hu y => (outHalf_inCollar u hu y).2⟩

/-- The points of the graph of the first half: the segments over the marked points of `Ŝ_k`. -/
theorem mem_support_inGraph (z : (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier) :
    z ∈ (inGraph hr hk).support ↔
      cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt '' (sphere r k).marks := by
  constructor
  · rintro ((hz | hz) | hz)
    · obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨i, s, hs, rfl⟩ := (discs r k).mem_support_bentDiagram_inter_openCube.1 hp
      refine ⟨_, (discs r k).mark_mem i, ?_⟩
      exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) ((discs r
          k).bentChart_bentArc true i hs)).trans
        (cylinderProj_cylinderPoint _ _ _)).symm
    · obtain ⟨x, ⟨p, hp, -⟩, -⟩ := hz
      exact (Set.notMem_empty p hp).elim
    · obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hz
      · obtain ⟨q, hq, hpq, -⟩ := exists_mem_marks_sphere hr hk hp
        refine ⟨q, hq, ?_⟩
        show q.pt = cylinderProj (ClosedOrientedManifold.sphere 2) (inHalf.outCollar
            (Manifold.halfLineMk 0, Sum.inl p.pt))
        rw [← hpq]
        exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (inHalf_outCollar 0 le_rfl
            q.pt).1).trans
          (cylinderProj_cylinderPoint _ _ _)).symm
      · refine ⟨q, hq, ?_⟩
        show q.pt = cylinderProj (ClosedOrientedManifold.sphere 2) (inHalf.outCollar
            (Manifold.halfLineMk 0, Sum.inr q.pt))
        exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (inHalf_outCollar 0 le_rfl
            q.pt).2).trans
          (cylinderProj_cylinderPoint _ _ _)).symm
  · rintro ⟨q, hq, hqz⟩
    obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint (ClosedOrientedManifold.sphere 2) z
    rw [← hqz] at hz
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · obtain ⟨p, hp, hpq, -⟩ := exists_mem_marks_mirror hr hq
      refine Or.inr ⟨Sum.inl p.pt, ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, rfl⟩, ?_⟩
      show inHalf.outCollar (Manifold.halfLineMk 0, Sum.inl p.pt) = z
      rw [← hpq, (inHalf_outCollar 0 le_rfl q.pt).1, collarProfile_zero, hz, h0]
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · refine Or.inr ⟨Sum.inr q.pt, ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, rfl⟩, ?_⟩
        show inHalf.outCollar (Manifold.halfLineMk 0, Sum.inr q.pt) = z
        rw [(inHalf_outCollar 0 le_rfl q.pt).2, collarProfile_zero, hz, h1, sub_zero]
      · obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨MarkDiscs.bentNhd_nonempty _ true i,
          _, (discs r k).mem_support_bentDiagram_inter_openCube.2 ⟨i, t, ⟨h0, h1⟩, rfl⟩, ?_⟩))
        exact ((discs r k).bentChart_bentArc true i ⟨h0, h1⟩).trans hz.symm

/-- The points of the graph of the second half: the segments over the marked points of `Ŝ_k`. -/
theorem mem_support_outGraph (z : (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier) :
    z ∈ (outGraph hr hk).support ↔
      cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt '' (sphere r k).marks := by
  constructor
  · rintro ((hz | hz) | hz)
    · obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨i, s, hs, rfl⟩ := (discs r k).mem_support_bentDiagram_inter_openCube.1 hp
      refine ⟨_, (discs r k).mark_mem i, ?_⟩
      exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) ((discs r
          k).bentChart_bentArc false i hs)).trans
        (cylinderProj_cylinderPoint _ _ _)).symm
    · obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hz
      · obtain ⟨q, hq, hpq, -⟩ := exists_mem_marks_sphere hr hk hp
        refine ⟨q, hq, ?_⟩
        show q.pt = cylinderProj (ClosedOrientedManifold.sphere 2) (outHalf.inCollar
            (Manifold.halfLineMk 0, Sum.inl p.pt))
        rw [← hpq]
        exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (outHalf_inCollar 0 le_rfl
            q.pt).1).trans
          (cylinderProj_cylinderPoint _ _ _)).symm
      · refine ⟨q, hq, ?_⟩
        show q.pt = cylinderProj (ClosedOrientedManifold.sphere 2) (outHalf.inCollar
            (Manifold.halfLineMk 0, Sum.inr q.pt))
        exact ((congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (outHalf_inCollar 0 le_rfl
            q.pt).2).trans
          (cylinderProj_cylinderPoint _ _ _)).symm
    · obtain ⟨x, ⟨p, hp, -⟩, -⟩ := hz
      exact (Set.notMem_empty p hp).elim
  · rintro ⟨q, hq, hqz⟩
    obtain ⟨t, ht, hz⟩ := exists_eq_cylinderPoint (ClosedOrientedManifold.sphere 2) z
    rw [← hqz] at hz
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · refine Or.inl (Or.inr ⟨Sum.inr q.pt, ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, rfl⟩, ?_⟩)
      show outHalf.inCollar (Manifold.halfLineMk 0, Sum.inr q.pt) = z
      rw [(outHalf_inCollar 0 le_rfl q.pt).2, collarProfile_zero, hz, h0]
    · rcases eq_or_lt_of_le ht.2 with h1 | h1
      · obtain ⟨p, hp, hpq, -⟩ := exists_mem_marks_mirror hr hq
        refine Or.inl (Or.inr ⟨Sum.inl p.pt, ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, rfl⟩, ?_⟩)
        show outHalf.inCollar (Manifold.halfLineMk 0, Sum.inl p.pt) = z
        rw [← hpq, (outHalf_inCollar 0 le_rfl q.pt).1, collarProfile_zero, hz, h1, sub_zero]
      · obtain ⟨i, rfl⟩ := (discs r k).exists_mark q hq
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨MarkDiscs.bentNhd_nonempty _ false i,
          _, (discs r k).mem_support_bentDiagram_inter_openCube.2 ⟨i, t, ⟨h0, h1⟩, rfl⟩, ?_⟩))
        exact ((discs r k).bentChart_bentArc false i ⟨h0, h1⟩).trans hz.symm

omit hk in
include hr in
/-- In a complement of the segments over the marked points, every bent ribbon has a meridian
loop, and the zero class fits its colour. -/
theorem exists_meridian_zero (top : Bool) (G : Set (BordismB.cylinder (ClosedOrientedManifold.sphere
    2)).carrier)
    (hG : ∀ z, z ∈ G → cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt '' (sphere
        r k).marks)
    (T : Set ↥Gᶜ) (ρ : Fin (exists_markDiscs (sphere r k)).choose) :
    ∃ (_ : (BentTube.nhd (exists_markDiscs (sphere r k)).choose top).Nonempty)
      (p u v : ℝ × ℝ × ℝ) (y : ↥Gᶜ) (γ : Path y y),
      ((discs r k).bentDiagram top).IsMeridianDisc ρ p u v ∧
      (∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ 1 →
        p + a • u + b • v ∈ BentTube.nhd (exists_markDiscs (sphere r k)).choose top) ∧
      (∀ t : unitInterval, (γ t : (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier) =
          (discs r k).bentChart top
        (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v)) ∧
      WeightModuleB.hasDegree r
        (-relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) T γ 0)
        (((discs r k).bentDiagram top).colouring.ribbon ρ) := by
  obtain ⟨p, u, v, h1, h2, h3⟩ := (discs r k).exists_bentMeridian top ρ
  have hmem : ∀ t : ℝ, (discs r k).bentChart top
      (p + Real.cos (2 * Real.pi * t) • u + Real.sin (2 * Real.pi * t) • v) ∈ Gᶜ :=
    fun t h => h3 _ _ (Real.cos_sq_add_sin_sq _) (hG _ h)
  let γ : C(unitInterval, ↥Gᶜ) :=
    ⟨fun t => ⟨_, hmem t⟩, Continuous.subtype_mk
      (((discs r k).contMDiffOn_bentChart top).continuousOn.comp_continuous (by fun_prop)
        fun t => h2 _ _ (Real.cos_sq_add_sin_sq _).le) _⟩
  refine ⟨MarkDiscs.bentNhd_nonempty _ top ρ, p, u, v, ⟨_, hmem 0⟩,
    ⟨γ, rfl, Subtype.ext (by show (discs r k).bentChart top _ = (discs r k).bentChart top _; simp)⟩,
    h1, h2, fun t => rfl, ?_⟩
  rw [map_zero, neg_zero]
  have hd := ((discs r k).mark ρ).hasDegree
  rwa [degree_eq_zero_of_mem_marks hr ((discs r k).mark_mem ρ)] at hd

omit hr hk in
/-- The cylinder over the sphere is connected. -/
theorem connectedSpace_cylinder_sphere : ConnectedSpace (BordismB.cylinder
    (ClosedOrientedManifold.sphere 2)).carrier :=
  (cylinderDiffeomorph (ClosedOrientedManifold.sphere
      2)).toHomeomorph.symm.surjective.connectedSpace
    (cylinderDiffeomorph (ClosedOrientedManifold.sphere 2)).toHomeomorph.symm.continuous

/-- For odd `r` and `k ≠ 0`, the cylinder over `Ŝ_k` bent to the outgoing side, with the zero
class and the weight `0`. -/
def inCobordism : DecoratedCobordism (DecoratedSurface.empty r) (surface hr k) where
  toBordismB := inHalf
  graph := inGraph hr hk
  cohomologyClass := 0
  restrict_in :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  restrict_out := by
    have h : ∀ x : ↥(MarkedPoint.pt '' (surface hr k).marks)ᶜ,
        inHalf.outEnd x.1 ∉ (inGraph hr hk).support := by
      rintro ⟨x, hx⟩ hmem
      obtain ⟨q, hq, hqx⟩ := (mem_support_inGraph hr hk _).1 hmem
      apply hx
      rcases x with x | x
      · obtain ⟨p, hp, hpq, -⟩ := exists_mem_marks_mirror hr hq
        refine ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, congrArg Sum.inl ?_⟩
        have e := (congrArg (fun y => inHalf.outCollar (Manifold.halfLineMk 0, Sum.inl y))
          (mirror_mirror x).symm).trans (inHalf_outCollar 0 le_rfl (mirror x)).1
        have hqx' : q.pt = mirror x := (hqx.trans (congrArg (cylinderProj
            (ClosedOrientedManifold.sphere 2)) e)).trans
          (cylinderProj_cylinderPoint _ _ _)
        exact (hpq.symm.trans (congrArg mirror hqx')).trans (mirror_mirror x)
      · exact ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, congrArg Sum.inr
          ((hqx.trans (congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (inHalf_outCollar 0
              le_rfl x).2)).trans
            (cylinderProj_cylinderPoint _ _ _))⟩
    exact ⟨⟨fun x => ⟨inHalf.outEnd x.1, h x⟩,
        (inHalf.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun x hx => Or.inr ⟨x.1, hx, rfl⟩, fun _ => rfl,
      (map_zero _).trans (surface_cohomologyClass_eq_zero hr k).symm⟩
  compatible ρ := exists_meridian_zero hr true _
    (fun z hz => (mem_support_inGraph hr hk z).1 hz) _ ρ
  weight := 0
  admissible x _ := by
    obtain ⟨i, hi⟩ := (discs r k).exists_mark _ (sphereLeftMark_mem_marks_sphere k)
    refine Or.inr ⟨MarkDiscs.bentNhd_nonempty _ true i, i, 1 / 2, by norm_num, ?_, ?_⟩
    · have := connectedSpace_cylinder_sphere
      exact (PreconnectedSpace.connectedComponent_eq_univ
        (X := (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier) x).symm ▸ mem_univ _
    · show CategoryTheory.Projective ((discs r k).mark i).colour
      rw [hi]
      exact WeightModuleB.projective_typicalModule (Or.inr ⟨0, by simp⟩)

/-- For odd `r` and `k ≠ 0`, the cylinder over `Ŝ_k` bent to the incoming side, with the zero
class and the weight `0`. -/
def outCobordism : DecoratedCobordism (surface hr k) (DecoratedSurface.empty r) where
  toBordismB := outHalf
  graph := outGraph hr hk
  cohomologyClass := 0
  restrict_out :=
    ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩, fun x _ => isEmptyElim x.1,
      fun x => isEmptyElim x.1, (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  restrict_in := by
    have h : ∀ x : ↥(MarkedPoint.pt '' (surface hr k).marks)ᶜ,
        outHalf.inEnd x.1 ∉ (outGraph hr hk).support := by
      rintro ⟨x, hx⟩ hmem
      obtain ⟨q, hq, hqx⟩ := (mem_support_outGraph hr hk _).1 hmem
      apply hx
      rcases x with x | x
      · obtain ⟨p, hp, hpq, -⟩ := exists_mem_marks_mirror hr hq
        refine ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, congrArg Sum.inl ?_⟩
        have e := (congrArg (fun y => outHalf.inCollar (Manifold.halfLineMk 0, Sum.inl y))
          (mirror_mirror x).symm).trans (outHalf_inCollar 0 le_rfl (mirror x)).1
        have hqx' : q.pt = mirror x := (hqx.trans (congrArg (cylinderProj
            (ClosedOrientedManifold.sphere 2)) e)).trans
          (cylinderProj_cylinderPoint _ _ _)
        exact (hpq.symm.trans (congrArg mirror hqx')).trans (mirror_mirror x)
      · exact ⟨q.inr, Or.inr ⟨q, hq, rfl⟩, congrArg Sum.inr
          ((hqx.trans (congrArg (cylinderProj (ClosedOrientedManifold.sphere 2)) (outHalf_inCollar 0
              le_rfl x).2)).trans
            (cylinderProj_cylinderPoint _ _ _))⟩
    exact ⟨⟨fun x => ⟨outHalf.inEnd x.1, h x⟩,
        (outHalf.inEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩,
      fun x hx => Or.inl ⟨x.1, hx, rfl⟩, fun _ => rfl,
      (map_zero _).trans (surface_cohomologyClass_eq_zero hr k).symm⟩
  compatible ρ := exists_meridian_zero hr false _
    (fun z hz => (mem_support_outGraph hr hk z).1 hz) _ ρ
  weight := 0
  admissible x hx := by
    have := connectedSpace_cylinder_sphere
    refine absurd hx (not_disjoint_iff.2 ⟨outHalf.inEnd (Sum.inr bottomPole), ?_, mem_range_self _⟩)
    exact (PreconnectedSpace.connectedComponent_eq_univ
      (X := (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier) x).symm ▸ mem_univ _

/-- The points of the graph of the first bent cylinder. -/
theorem mem_support_inCobordism (z : (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier)
    :
    z ∈ (inCobordism hr hk).graph.support ↔
      cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt '' (sphere r k).marks :=
  mem_support_inGraph hr hk z

/-- The points of the graph of the second bent cylinder. -/
theorem mem_support_outCobordism (z : (BordismB.cylinder (ClosedOrientedManifold.sphere 2)).carrier)
    :
    z ∈ (outCobordism hr hk).graph.support ↔
      cylinderProj (ClosedOrientedManifold.sphere 2) z ∈ MarkedPoint.pt '' (sphere r k).marks :=
  mem_support_outGraph hr hk z

/-- The figure of the first bent cylinder is that of the vertical ribbons over `Ŝ_k`. -/
theorem figure_inCobordism :
    (inCobordism hr hk).graph.figure =
      (({z | ∃ p ∈ (sphere r k).marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt,
          (a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint (ClosedOrientedManifold.sphere 2) s
                p.pt) t 1,
          b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
              (-p.vec) +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint (ClosedOrientedManifold.sphere
                2) s p.pt) t 1,
          p.colour⟩}, ∅) : ManifoldFigure r (BordismB.cylinder (ClosedOrientedManifold.sphere
              2)).carrier) := by
  obtain ⟨i, -⟩ := (discs r k).exists_mark _ (sphereLeftMark_mem_marks_sphere k)
  exact (iSup_pos (f := fun h => ManifoldFigure.ofChart ((inGraph hr hk).chart h)
    ({z ∈ ((discs r k).bentDiagram true).figure.1 | z.1 ∈ openCube},
      ((discs r k).bentDiagram true).figure.2)) (MarkDiscs.bentNhd_nonempty _ true i)).trans
    ((discs r k).ofChart_bentFigure true)

/-- The figure of the second bent cylinder is that of the vertical ribbons over `Ŝ_k`. -/
theorem figure_outCobordism :
    (outCobordism hr hk).graph.figure =
      (({z | ∃ p ∈ (sphere r k).marks, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨cylinderPoint (ClosedOrientedManifold.sphere 2) t p.pt,
          (a * if p.positive then 1 else -1) •
            mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint (ClosedOrientedManifold.sphere 2) s
                p.pt) t 1,
          b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint (ClosedOrientedManifold.sphere 2) t) p.pt
              (-p.vec) +
            c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint (ClosedOrientedManifold.sphere
                2) s p.pt) t 1,
          p.colour⟩}, ∅) : ManifoldFigure r (BordismB.cylinder (ClosedOrientedManifold.sphere
              2)).carrier) := by
  obtain ⟨i, -⟩ := (discs r k).exists_mark _ (sphereLeftMark_mem_marks_sphere k)
  exact (iSup_pos (f := fun h => ManifoldFigure.ofChart ((outGraph hr hk).chart h)
    ({z ∈ ((discs r k).bentDiagram false).figure.1 | z.1 ∈ openCube},
      ((discs r k).bentDiagram false).figure.2)) (MarkDiscs.bentNhd_nonempty _ false i)).trans
    ((discs r k).ofChart_bentFigure false)

end Keychain

end CGP
