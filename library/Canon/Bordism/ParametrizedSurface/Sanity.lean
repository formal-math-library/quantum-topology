/-
Tests for extended surfaces with parametrised boundary and their morphisms.
-/
import Canon.Bordism.ParametrizedSurface
import Canon.Bordism.ExtendedMorphism.Sanity
import Canon.Lemmas.Bordism.StereographicMotion
import Canon.Lemmas.Bordism.TorusPlug
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Canon.Lemmas.FurtherTheory.Bordism.SphereDiscTrick
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.PlanarSign
import Canon.Lemmas.LinearAlgebra.WallTripleIndexCocycle
import Canon.LinearAlgebra.WallTripleIndex.Sanity
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.Manifold.HomeomorphLocalCycle

/-!
# Tests for extended surfaces with parametrised boundary

* Examples: the sphere with `n` holes; a torus with a hole and any line of classes; a closed
  extended surface as one without circles.  The boundary circles lie on the surface and are
  disjoint.  On
  the sphere with holes the point at infinity lies in the open body, the centres of the caps are
  outside the body, the circles are in the body and not in the open body.
* Non-examples: two discs of one surface with a common point are one disc; a disc read backwards
  is not a disc, as it reverses orientation.
* Morphisms: they carry the surface onto the surface; the half twist is a morphism exchanging two
  holes; the point reflection exchanging them is none, as it does not respect the
  parametrisations; a Dehn twist about one of two holes is not isotopic to the identity; with one
  hole there is one isotopy class, by the Alexander trick; integers and bijections distinguish
  morphisms.
* Composition: bijections compose; surfaces and morphisms form a category in which every morphism
  is invertible; on three
  lines of the torus the correction is `1`, as for the extended morphisms of closed surfaces,
  and in general it is Wall's triple index.
-/

namespace BordismB.ParametrizedSurfaceSanity

open scoped Manifold Topology unitInterval
open AlgebraicTopology Metric Set ParametrizedSurface

section Holes

open StereoSphere

/-- The affine map of a standard disc preserves orientation. -/
theorem isOrientationPreservingAt_half (c x : ℂ) :
    IsOrientationPreservingAt (fun w : ℂ => c + w / 2) x := by
  refine isOrientationPreservingAt_of_homotopy (by fun_prop) one_pos
    (fun t y => (((1 - t) / 2 + t : ℝ) : ℂ) * (y - x)) (by fun_prop)
    (fun y _ => by push_cast; ring) (fun y _ => by push_cast; ring) fun t ht y hy => ?_
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 ?_) (sub_ne_zero.2 hy.2)
  linarith [ht.1, ht.2]

theorem two_mul_add_half_ne {j k : ℕ} (h : j ≠ k) {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (2 * j + w / 2 : ℂ) ≠ 2 * k + v / 2 := by
  intro e
  have e' : ((4 * ((j : ℤ) - k) : ℤ) : ℂ) = v - w := by push_cast; linear_combination 2 * e
  have h4 : (4 : ℝ) ≤ ‖((4 * ((j : ℤ) - k) : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |(j : ℤ) - k| := Int.one_le_abs (by omega)
    have h2 : (4 : ℤ) ≤ |4 * ((j : ℤ) - k)| := by rw [abs_mul]; norm_num; linarith
    exact_mod_cast h2
  rw [e'] at h4
  linarith [norm_sub_le v w]

/-- The sphere with `n` holes of radius `1/2` about `0, 2, …`. -/
noncomputable abbrev holes (n : ℕ) : ParametrizedSurface where
  toExtendedSurface := extended
  index := Fin n
  disc k w := model ((2 * (k : ℕ) + w / 2 : ℂ) : OnePoint ℂ)
  continuousOn_disc k :=
    (model.continuous.comp (OnePoint.continuous_coe.comp (by fun_prop))).continuousOn
  injOn_disc k := fun w _ v _ h => by
    have e := OnePoint.coe_injective (model.injective h)
    linear_combination 2 * e
  disjoint_disc j k hjk := disjoint_left.2 fun x ⟨w, hw, hx⟩ ⟨v, hv, hx'⟩ =>
    two_mul_add_half_ne (fun e => hjk (Fin.ext e)) (by simpa using hw) (by simpa using hv)
      (OnePoint.coe_injective (model.injective (hx.trans hx'.symm)))
  preserves_disc k z _ := by
    obtain ⟨A, hA, hd⟩ := preservesOrientationAt_model (2 * (k : ℕ) + z / 2)
    exact ⟨A, hA, IsOrientationPreservingAt.comp (g := fun w : ℂ => 2 * (k : ℕ) + w / 2) hd
      (isOrientationPreservingAt_half _ z)⟩

/-- The point at infinity is inside the sphere with holes. -/
theorem infty_mem_openBody (n : ℕ) : model OnePoint.infty ∈ (holes n).openBody := by
  intro h
  obtain ⟨k, w, -, h⟩ := mem_iUnion.1 h
  exact OnePoint.coe_ne_infty _ (model.injective h)

/-- The centres of the caps are not on the surface. -/
theorem centre_not_mem_body {n : ℕ} (k : Fin n) :
    model ((2 * (k : ℕ) : ℂ) : OnePoint ℂ) ∉ (holes n).body := fun h =>
  h (mem_iUnion.2 ⟨k, 0, mem_ball_self one_pos, congrArg (fun z : ℂ => model (z : OnePoint ℂ)) (by ring)⟩)

/-- The circles are on the surface and not in its interior. -/
theorem circle_mem {n : ℕ} (k : (holes n).index) {w : ℂ} (hw : ‖w‖ = 1) :
    (holes n).disc k w ∈ (holes n).body ∧ (holes n).disc k w ∉ (holes n).openBody := by
  refine ⟨fun h => ?_, fun h => h (mem_iUnion.2 ⟨k, w, by simp [hw.le], rfl⟩)⟩
  obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
  rw [mem_ball_zero_iff] at hv
  have e' := OnePoint.coe_injective (model.injective e)
  by_cases hjk : j = k
  · subst hjk
    rw [show v = w by linear_combination 2 * e', hw] at hv
    exact lt_irrefl _ hv
  · exact two_mul_add_half_ne (fun h => hjk (Fin.ext h)) hv.le hw.le e'

/-- With no circle the surface is the whole closed surface. -/
theorem body_holes_zero : (holes 0).body = univ ∧ (holes 0).openBody = univ :=
  ⟨eq_univ_of_forall fun _ h => Fin.elim0 (mem_iUnion.1 h).choose,
    eq_univ_of_forall fun _ h => Fin.elim0 (mem_iUnion.1 h).choose⟩

/-- The sphere has the zero intersection form and the zero Lagrangian subspace. -/
theorem form_holes (n : ℕ) : (holes n).form = 0 ∧ (holes n).lagrangian = ⊥ := by
  have : Subsingleton (singularCohomologyB ℝ (ClosedOrientedManifold.sphere 2).carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  exact ⟨LinearMap.ext fun a => by
    rw [show a = 0 from Subsingleton.elim (α := singularCohomologyB ℝ
      (ClosedOrientedManifold.sphere 2).carrier ℝ 1) a 0]
    simp, rfl⟩

end Holes

section General

variable (S : ParametrizedSurface)

/-- Two discs with a common point are one disc, at one parameter. -/
theorem disc_eq_iff {i j : S.index} {w v : ℂ} (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    S.disc i w = S.disc j v ↔ i = j ∧ w = v := by
  refine ⟨fun h => ?_, fun ⟨hi, hw⟩ => hi ▸ hw ▸ rfl⟩
  by_cases hij : i = j
  · subst hij
    exact ⟨rfl, S.injOn_disc i (by simpa using hw) (by simpa using hv) h⟩
  · exact absurd h fun e => disjoint_left.1 (S.disjoint_disc hij)
      (mem_image_of_mem _ (by simpa using hw)) ⟨v, by simpa using hv, e.symm⟩

/-- A disc read backwards reverses orientation. -/
theorem not_preservesOrientationAt_disc_conj (i : S.index) :
    ¬ Surface.PreservesOrientationAt S.surface.orientation
      (S.disc i ∘ starRingEnd ℂ) 0 := by
  obtain ⟨A, hA, hd⟩ := S.preserves_disc i 0 (mem_ball_self one_pos)
  suffices key : ∀ p, p = S.disc i 0 → ∀ A' : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) p,
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) p)
          ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A'.finrank_eq))
          (_root_.Orientation.map (Fin 2) A' Complex.orientation) =
            S.surface.orientation.toFun p →
        IsOrientationPreservingAt
          (fun w => A'.symm (extChartAt (𝓡 2) p (S.disc i (starRingEnd ℂ w)))) 0 → False from
    fun ⟨A', hA', hd'⟩ => key _ (by simp) A' hA' hd'
  rintro _ rfl A' hA' hd'
  have hor : _root_.Orientation.map (Fin 2) A Complex.orientation =
      _root_.Orientation.map (Fin 2) A' Complex.orientation :=
    (_root_.Orientation.reindex ℝ _ _).injective (hA.trans hA'.symm)
  let A₁ : ℂ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A'
  let L : ℂ ≃ₗ[ℝ] ℂ := A.trans A'.symm
  have hdet : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ) := by
    refine (_root_.Orientation.map_eq_iff_det_pos Complex.orientation L
      (by simp [Complex.finrank_real_complex])).1 ?_
    have e : _root_.Orientation.map (Fin 2) L Complex.orientation =
        _root_.Orientation.map (Fin 2) A'.symm
          (_root_.Orientation.map (Fin 2) A Complex.orientation) := by
      induction Complex.orientation using Module.Ray.ind with | h v hv => rfl
    rw [e, hor]
    exact (_root_.Orientation.map (Fin 2) A').symm_apply_apply _
  set k : ℂ → ℂ := fun w => A'.symm (extChartAt (𝓡 2) (S.disc i 0) (S.disc i w)) with hk
  have hk1 : IsOrientationPreservingAt k 0 := by
    refine (((L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).isOrientationPreservingAt_of_det_pos
      hdet _).comp hd).congr (Filter.Eventually.of_forall fun w => ?_)
    exact congrArg A'.symm (A.apply_symm_apply _)
  have hcball : ContinuousOn (S.disc i) (ball 0 1) :=
    (S.continuousOn_disc i).mono ball_subset_closedBall
  have hU : IsOpen (ball (0 : ℂ) 1 ∩ S.disc i ⁻¹' (extChartAt (𝓡 2) (S.disc i 0)).source) :=
    hcball.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source _)
  have hki : InjOn k (ball (0 : ℂ) 1 ∩ S.disc i ⁻¹' (extChartAt (𝓡 2) (S.disc i 0)).source) :=
    fun w hw v hv h => S.injOn_disc i (ball_subset_closedBall hw.1) (ball_subset_closedBall hv.1)
      ((extChartAt (𝓡 2) (S.disc i 0)).injOn hw.2 hv.2 (A'.symm.injective h))
  have hkc : ContinuousOn k (ball (0 : ℂ) 1 ∩ S.disc i ⁻¹'
      (extChartAt (𝓡 2) (S.disc i 0)).source) :=
    (LinearMap.toContinuousLinearMap (A₁.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ)
      ).continuous.comp_continuousOn ((continuousOn_extChartAt _).comp
        (hcball.mono inter_subset_left) fun w hw => hw.2)
  have hconj : IsOrientationPreservingAt (fun w : ℂ => starRingEnd ℂ w) 0 :=
    IsOrientationPreservingAt.of_comp_left (g := k) hd' (by simpa using hk1) hU hkc hki
      (by simp) Complex.continuous_conj.continuousAt
  exact Complex.not_isOrientationPreservingAt_conj (isOrientationPreservingAt_id (0 : ℂ)) hconj

/-- A disc approached along a radius tends to the point of the circle. -/
theorem tendsto_disc_radius (i : S.index) {w : ℂ} (hw : ‖w‖ = 1) :
    Filter.Tendsto (fun r : ℝ => S.disc i (r * w)) (𝓝[Icc 0 1] 1) (𝓝 (S.disc i w)) := by
  have h : ContinuousWithinAt (fun r : ℝ => (r : ℂ) * w) (Icc 0 1) 1 := by fun_prop
  have hm : MapsTo (fun r : ℝ => (r : ℂ) * w) (Icc 0 1) (closedBall 0 1) := fun r hr => by
    simp [hw, abs_of_nonneg hr.1, hr.2]
  have h' := ContinuousWithinAt.comp (g := S.disc i) (x := (1 : ℝ))
    (S.continuousOn_disc i _ (hm (right_mem_Icc.2 zero_le_one))) h hm
  simpa [ContinuousWithinAt, Function.comp_def] using h'

/-- The surface contains all its boundary circles, which are pairwise disjoint. -/
theorem circles_mem_body_and_disjoint :
    (∀ i w, ‖w‖ = 1 → S.disc i w ∈ S.body) ∧
      Pairwise (fun i j => Disjoint (S.disc i '' Metric.sphere 0 1) (S.disc j '' Metric.sphere 0 1)) := by
  refine ⟨fun i w hw h => ?_, fun i j hij =>
    (S.disjoint_disc hij).mono (image_mono sphere_subset_closedBall) (image_mono sphere_subset_closedBall)⟩
  obtain ⟨j, v, hv, e⟩ := mem_iUnion.1 h
  rw [mem_ball_zero_iff] at hv
  obtain ⟨-, rfl⟩ := (disc_eq_iff S hv.le hw.le).1 e
  exact hv.ne hw

/-- The surface off its boundary circles is open in the closed surface: discs of small size can
accumulate only if there are infinitely many. -/
theorem isOpen_openBody : IsOpen S.openBody := by
  have := S.finite_index
  refine (isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_).isOpen_compl
  exact (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (S.continuousOn_disc i)

/-- Example: a torus with a line of classes and a hole; its hole is off both sides of the square. -/
theorem holed_torus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hv : v ≠ 0) :
    (TorusPlug.holed v hv).lagrangian = Submodule.span ℝ {v} ∧
      Nat.card (TorusPlug.holed v hv).index = 1 ∧
      TorusPlug.point 0 ∈ (TorusPlug.holed v hv).openBody := by
  refine ⟨rfl, Nat.card_unique, fun h => ?_⟩
  obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h
  refine TorusPlug.point_real_notMem 0 ⟨w, closedBall_subset_closedBall (by norm_num) hw, ?_⟩
  exact Eq.trans e (congrArg TorusPlug.point Complex.ofReal_zero.symm)

/-- A closed extended surface is one without circles. -/
noncomputable def ofClosed (Y : ExtendedSurface) : ParametrizedSurface where
  toExtendedSurface := Y
  index := Empty
  disc := Empty.elim
  continuousOn_disc i := i.elim
  injOn_disc i := i.elim
  disjoint_disc i := i.elim
  preserves_disc i := i.elim

/-- The form of a closed surface is its intersection form. -/
theorem form_ofClosed (Y : ExtendedSurface) : (ofClosed Y).form = Y.intersectionForm :=
  (ofClosed Y).form_eq Y.isIntersectionForm_intersectionForm

/-- The form vanishes on the Lagrangian subspace. -/
theorem form_apply_eq_zero : ∀ a ∈ S.lagrangian, ∀ b ∈ S.lagrangian, S.form a b = 0 := by
  obtain ⟨β, hβ, hL⟩ := S.isLagrangian
  rw [S.form_eq hβ]
  exact hL.1

end General

section Morphisms

open StereoSphere
open Surface.Planar (turn turn_of_le turn_of_ge profile)

/-- The correction of a composite is Wall's triple index of the three subspaces. -/
theorem comp_weight_eq_wallTripleIndex {S T U : ParametrizedSurface} (g : Morphism T U)
    (f : Morphism S T) (hA : ∀ a ∈ g.push (f.push S.lagrangian),
      ∀ b ∈ g.push (f.push S.lagrangian), U.form a b = 0)
    (hB : ∀ a ∈ g.push T.lagrangian, ∀ b ∈ g.push T.lagrangian, U.form a b = 0) :
    (g.comp f).weight = g.weight + f.weight +
      U.form.wallTripleIndex hA hB (form_apply_eq_zero U) := by
  have hC := form_apply_eq_zero U
  have : FiniteDimensional ℝ (singularCohomologyB ℝ U.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) U.surface.carrier
  have e : U.form.maslovIndexB (g.push (f.push S.lagrangian)) (g.push T.lagrangian)
      U.lagrangian = -U.form.wallTripleIndex hA hB hC := by
    rw [LinearMap.BilinForm.maslovIndexB_eq_wallTripleIndex hB hA hC,
      ← LinearMap.BilinForm.wallTripleIndex_rotate hB hA hC,
      LinearMap.BilinForm.wallTripleIndex_swap hA hB hC]
  simp [Morphism.comp, e]

/-- A morphism carries the surface onto the surface: caps go onto caps. -/
theorem image_body_of_isRepresentedBy {S T : ParametrizedSurface} (f : Morphism S T)
    (h : S.surface.carrier ≃ₜ T.surface.carrier) (hf : f.IsRepresentedBy h) :
    h '' S.body = T.body := by
  obtain ⟨⟨-, hd⟩, -⟩ := hf
  rw [body, body, ← Homeomorph.coe_toEquiv, Equiv.image_compl, image_iUnion]
  refine congrArg compl ((f.perm.surjective.iUnion_comp _).symm.trans
    (iUnion_congr fun i => ?_)).symm
  rw [image_image]
  exact (image_congr fun z hz => hd i z (ball_subset_closedBall hz)).symm

/-- A morphism preserves the intersection form.  So the exchange of the two factors of a torus,
which changes its sign, is none. -/
theorem form_map_map {S T : ParametrizedSurface} (f : Morphism S T)
    {h : S.surface.carrier ≃ₜ T.surface.carrier} (hf : f.IsRepresentedBy h)
    (a b : singularCohomologyB ℝ T.surface.carrier ℝ 1) :
    S.form (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) a)
      (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) b) =
        T.form a b := by
  obtain ⟨⟨ho, -⟩, -⟩ := hf
  obtain ⟨z, hz, e⟩ := S.isLagrangian.choose_spec.1
  have key : T.surface.IsCupPairing (p := 1) (q := 1) ℝ
      (S.form.compl₁₂ (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)))
        (singularCohomologyB.map ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)))) := by
    refine ⟨singularChainPush 2 (h : C(S.surface.carrier, T.surface.carrier)) z,
      hz.push_homeomorphPreserves h ho finrank_euclideanSpace_fin fun _ =>
        iff_of_true BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint,
      fun φ ψ => ?_⟩
    refine (e (singularCocycleMap ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) φ)
      (singularCocycleMap ℝ ℝ 1 (h : C(S.surface.carrier, T.surface.carrier)) ψ)).trans ?_
    rw [linearCombination_singularChainPush, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainMap_cochainCup]
    rfl
  rw [T.form_eq key]
  rfl

/-- The identity class with an integer. -/
noncomputable def central (S : ParametrizedSurface) (n : ℤ) : Morphism S S :=
  { Morphism.id S with weight := n }

/-- Integers distinguish morphisms. -/
theorem central_injective (S : ParametrizedSurface) : Function.Injective (central S) :=
  fun _ _ h => congrArg Morphism.weight h

/-- The half twist respects the parametrisations and exchanges the two holes. -/
theorem isDiscHomeo_halfTwist :
    IsDiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.swap (0 : Fin 2) 1) halfTwistMap := by
  refine ⟨preserves_halfTwistMap, fun i z hz => ?_⟩
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  change halfTwistMap (model _) = _
  rw [halfTwistMap_model]
  fin_cases i
  · rw [Surface.Planar.halfTwist_left (by simp; linarith)]
    change _ = model ((2 * ((_root_.Equiv.swap (0 : Fin 2) 1 0 : Fin 2) : ℕ) + z / 2 : ℂ) : OnePoint ℂ)
    simp
    ring
  · rw [Surface.Planar.halfTwist_right (by
      norm_num
      rw [show (2 : ℂ) + z / 2 - 1 - 1 = z / 2 by ring]
      simp
      linarith)]
    change _ = model ((2 * ((_root_.Equiv.swap (0 : Fin 2) 1 1 : Fin 2) : ℕ) + z / 2 : ℂ) : OnePoint ℂ)
    simp
    ring

/-- The half twist as a morphism. -/
noncomputable def braid : Morphism (holes 2) (holes 2) where
  perm := _root_.Equiv.swap (0 : Fin 2) 1
  isotopyClass := Quot.mk _ ⟨halfTwistMap, isDiscHomeo_halfTwist⟩
  weight := 0

/-- It is represented by the half twist, exchanges the holes and is not the identity. -/
theorem braid_spec : braid.IsRepresentedBy halfTwistMap ∧ braid.perm (0 : Fin 2) = (1 : Fin 2) ∧
    braid ≠ Morphism.id (holes 2) := by
  refine ⟨⟨isDiscHomeo_halfTwist, rfl⟩, rfl, fun h => ?_⟩
  have h' := congrArg (fun f : Morphism (holes 2) (holes 2) => f.perm (0 : Fin 2)) h
  exact absurd h' (show (1 : Fin 2) ≠ 0 by decide)

/-- A map of the sphere which exchanges the holes by reflecting in `1` does not respect the
parametrisations. -/
theorem not_isDiscHomeo_reflection
    (h : (holes 2).surface.carrier ≃ₜ (holes 2).surface.carrier)
    (hh : ∀ z : ℂ, h (model (z : OnePoint ℂ)) = model ((2 - z : ℂ) : OnePoint ℂ)) :
    ¬ IsDiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.swap (0 : Fin 2) 1) h := fun hd => by
  have e := hd.2 (0 : Fin 2) 1 (by simp)
  change h (model _) = model _ at e
  rw [hh] at e
  have e' := OnePoint.coe_injective (model.injective e)
  norm_num at e'

/-- The turn of the annulus between the radii `1/2` and `3/5` about the second hole by the angle
`c`. -/
noncomputable def collarTurn (c : ℝ) :
    (holes 2).surface.carrier ≃ₜ (holes 2).surface.carrier :=
  turnMap 2 c (1 / 2) (3 / 5)

/-- The full turn respects the parametrisations. -/
theorem isDiscHomeo_collarTurn {c : ℝ} (hc : Complex.exp (c * Complex.I) = 1) :
    IsDiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2)) (collarTurn c) := by
  refine ⟨preserves_turnMap _ _ _ _ (by norm_num), fun i z hz => ?_⟩
  have hz' : ‖z‖ ≤ 1 := by simpa using hz
  change turnMap 2 c (1 / 2) (3 / 5) (model _) = model _
  rw [turnMap, sphereMap_model]
  congr 2
  change turn _ _ _ _ _ = _
  fin_cases i
  · refine turn_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (2 : ℂ) (z / 2)
    rw [norm_sub_rev] at h
    norm_num at h ⊢
    linarith
  · rw [turn_of_le (by norm_num) (by norm_num; linarith), hc]
    simp

/-- The point `1/2 + t` between the two holes. -/
noncomputable def between (t : ℝ) : ℂ :=
  ((1 / 2 + t : ℝ) : ℂ)

/-- The sphere without the centres of the two holes. -/
abbrev OffCentres : Type :=
  {x : OnePoint ℂ // x ≠ ((0 : ℂ) : OnePoint ℂ) ∧ x ≠ ((2 : ℂ) : OnePoint ℂ)}

/-- The ratio `z / (z - 2)`, one at infinity. -/
noncomputable def ratioFun (x : OnePoint ℂ) : ℂ :=
  x.elim 1 fun z => z / (z - 2)

theorem ratioFun_coe (z : ℂ) : ratioFun (z : OnePoint ℂ) = z / (z - 2) :=
  rfl

theorem continuous_ratio : Continuous fun x : OffCentres => ratioFun x.1 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, hx⟩
  refine ContinuousAt.comp (g := ratioFun) ?_ continuous_subtype_val.continuousAt
  induction x using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', Filter.coclosedCompact_eq_cocompact]
    change Filter.Tendsto (fun z : ℂ => z / (z - 2)) _ (𝓝 1)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlin : Filter.Tendsto (fun z : ℂ => ‖z - 2‖) (Filter.cocompact ℂ) Filter.atTop :=
      Filter.tendsto_atTop_mono (fun z => by simpa using norm_sub_norm_le z 2)
        (Filter.tendsto_atTop_add_const_right _ (-2) (tendsto_norm_cocompact_atTop (E := ℂ)))
    refine (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlin)).congr' ?_
    filter_upwards [hlin.eventually_gt_atTop 0] with z hz
    rw [div_sub_one (norm_pos_iff.1 hz), norm_div]
    simp
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    have hz : z - 2 ≠ 0 := sub_ne_zero.2 fun e => hx.2 (congrArg _ e)
    exact continuousAt_id.div (continuousAt_id.sub continuousAt_const) hz

theorem ratioFun_ne_zero (x : OffCentres) : ratioFun x.1 ≠ 0 := by
  obtain ⟨x, hx⟩ := x
  induction x using OnePoint.rec with
  | infty => exact one_ne_zero
  | coe z =>
    refine div_ne_zero (fun e => hx.1 ?_) (sub_ne_zero.2 fun e => hx.2 ?_) <;>
      exact congrArg _ e

/-- The ratio as a map to the punctured plane. -/
noncomputable def ratio : C(OffCentres, {z : ℂ // z ≠ 0}) :=
  ⟨fun x => ⟨ratioFun x.1, ratioFun_ne_zero x⟩, continuous_ratio.subtype_mk _⟩

/-- Homeomorphisms respecting both discs keep the segment off the centres. -/
theorem offCentres (f : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))) (t : I) :
    model.symm (f.1 (model (between t : OnePoint ℂ))) ≠ ((0 : ℂ) : OnePoint ℂ) ∧
      model.symm (f.1 (model (between t : OnePoint ℂ))) ≠ ((2 : ℂ) : OnePoint ℂ) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> replace h := (model.symm_apply_eq).1 h
  · have e := f.2.2 (0 : Fin 2) 0 (by simp)
    change f.1 (model ((2 * ((0 : Fin 2) : ℕ) + 0 / 2 : ℂ) : OnePoint ℂ)) = model _ at e
    rw [show (2 * ((0 : Fin 2) : ℕ) + 0 / 2 : ℂ) = 0 by simp] at e
    have e2 := OnePoint.coe_injective (model.injective (f.1.injective (h.trans (e.trans (congrArg (fun z : ℂ => model (z : OnePoint ℂ)) (by simp))).symm)))
    have := congrArg Complex.re e2
    simp [between] at this
    linarith [t.2.1]
  · have e := f.2.2 (1 : Fin 2) 0 (by simp)
    change f.1 (model ((2 * ((1 : Fin 2) : ℕ) + 0 / 2 : ℂ) : OnePoint ℂ)) = model _ at e
    rw [show (2 * ((1 : Fin 2) : ℕ) + 0 / 2 : ℂ) = 2 by simp] at e
    have e2 := OnePoint.coe_injective (model.injective (f.1.injective (h.trans (e.trans (congrArg (fun z : ℂ => model (z : OnePoint ℂ)) (by simp))).symm)))
    have := congrArg Complex.re e2
    simp [between] at this
    linarith [t.2.2]

/-- The image of the segment between the holes, in the punctured plane. -/
noncomputable def probe (f : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))) :
    C(I, {z : ℂ // z ≠ 0}) :=
  ratio.comp ⟨fun t => ⟨_, offCentres f t⟩, by
    refine Continuous.subtype_mk ?_ _
    exact model.symm.continuous.comp (f.1.continuous.comp (model.continuous.comp
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add continuous_subtype_val)))))⟩

/-- The exponential onto the punctured plane. -/
noncomputable def expMap (z : ℂ) : {z : ℂ // z ≠ 0} :=
  ⟨Complex.exp z, z.exp_ne_zero⟩

/-- The logarithm at the start of the segment. -/
noncomputable def startLog : ℂ :=
  (-Real.log 3 : ℝ) + Real.pi * Complex.I

theorem probe_zero (f : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))) :
    probe f 0 = expMap startLog := by
  apply Subtype.ext
  have e := f.2.2 (0 : Fin 2) 1 (by simp)
  change ratioFun (model.symm (f.1 (model (between ((0 : I) : ℝ) : OnePoint ℂ)))) = _
  change f.1 (model ((2 * ((0 : Fin 2) : ℕ) + 1 / 2 : ℂ) : OnePoint ℂ)) = model _ at e
  simp [between] at e ⊢
  rw [e, Homeomorph.symm_apply_apply, ratioFun_coe, expMap]
  simp [startLog, Complex.exp_add]
  rw [Complex.exp_neg, Complex.exp_log (by norm_num)]
  norm_num

/-- The end of the lifted segment. -/
noncomputable def winding (f : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))) : ℂ :=
  Complex.isCoveringMap_exp.liftPath (probe f) startLog (probe_zero f) 1

/-- It depends only on the isotopy class. -/
theorem winding_eq_of_isotopic
    {f g : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))} (h : Isotopic f g) :
    winding f = winding g := by
  obtain ⟨H, h0, h1, ht⟩ := h
  choose k hk using ht
  refine Complex.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel ?_ _ _ _
  have hend : ∀ (f' : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2)))
      (g' : DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))),
      ∀ t ∈ ({0, 1} : Set I), probe f' t = probe g' t := by
    intro f' g' t htm
    refine congrArg ratio (Subtype.ext (congrArg model.symm ?_))
    rcases htm with rfl | rfl
    · have e : model (between ((0 : I) : ℝ) : OnePoint ℂ) = (holes 2).disc (0 : Fin 2) 1 := by
        simp [between]
      rw [e, f'.2.2 _ 1 (by simp), g'.2.2 _ 1 (by simp)]
    · have e : model (between ((1 : I) : ℝ) : OnePoint ℂ) = (holes 2).disc (1 : Fin 2) (-1) := by
        simp [between]
        norm_num
      rw [e, f'.2.2 _ (-1) (by simp), g'.2.2 _ (-1) (by simp)]
  refine ⟨⟨⟨⟨fun p => ratio ⟨model.symm (H (p.1, model (between p.2 : OnePoint ℂ))),
    (hk p.1 _).symm ▸ offCentres (k p.1) p.2⟩, ?_⟩, fun s => ?_, fun s => ?_⟩, ?_⟩⟩
  · refine ratio.continuous.comp (Continuous.subtype_mk ?_ _)
    exact model.symm.continuous.comp (H.continuous.comp (continuous_fst.prodMk
      (model.continuous.comp (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_subtype_val.comp continuous_snd)))))))
  · exact congrArg ratio (Subtype.ext (congrArg model.symm (h0 _)))
  · exact congrArg ratio (Subtype.ext (congrArg model.symm (h1 _)))
  · intro s t htm
    refine Eq.trans ?_ (hend (k s) f t htm)
    exact congrArg ratio (Subtype.ext (congrArg model.symm (hk s _)))

/-- The winding of a collar turn. -/
theorem winding_collarTurn {c : ℝ} (hc : Complex.exp (c * Complex.I) = 1) :
    winding ⟨collarTurn c, isDiscHomeo_collarTurn hc⟩ =
      Complex.log (3 / 2) - (Real.log (1 / 2) : ℝ) + Real.pi * Complex.I - c * Complex.I := by
  let θ : ℝ → ℝ := fun s => c * profile (1 / 2) (3 / 5) s
  have hθ : Continuous θ := (Surface.Planar.continuous_profile _ _).const_mul c
  let num : ℝ → ℂ := fun s => 2 - s * Complex.exp (θ s * Complex.I)
  let ℓ : I → ℂ := fun t =>
    Complex.log (num (3 / 2 - t)) - (Real.log (3 / 2 - t) : ℝ) + Real.pi * Complex.I
      - θ (3 / 2 - t) * Complex.I
  have hs : ∀ t : I, (1 / 2 : ℝ) ≤ 3 / 2 - t ∧ (3 / 2 - t : ℝ) ≤ 3 / 2 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hnum : ∀ t : I, num (3 / 2 - t) ∈ Complex.slitPlane := fun t => Or.inl (by
    have h := Complex.abs_re_le_norm ((3 / 2 - t : ℝ) * Complex.exp (θ (3 / 2 - t) * Complex.I))
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(hs t).1])] at h
    simp only [num, Complex.sub_re, Complex.re_ofNat]
    linarith [(abs_le.1 h).2, (hs t).2])
  have hcs : Continuous fun t : I => (3 / 2 - t : ℝ) := continuous_const.sub continuous_subtype_val
  have hℓc : Continuous ℓ := by
    have hn : Continuous fun t : I => num (3 / 2 - t) := by
      have := hθ.comp hcs
      simp only [num]
      fun_prop
    refine ((((hn.continuousOn (s := univ)).clog fun t _ => hnum t).sub ?_).add
      continuousOn_const).sub ?_ |>.comp_continuous continuous_id mem_univ
    · exact (Complex.continuous_ofReal.comp (hcs.log fun t => by linarith [(hs t).1])).continuousOn
    · exact ((Complex.continuous_ofReal.comp (hθ.comp hcs)).mul_const _).continuousOn
  have hℓ : expMap ∘ ℓ = probe ⟨collarTurn c, isDiscHomeo_collarTurn hc⟩ := by
    funext t
    apply Subtype.ext
    change Complex.exp (ℓ t) = ratioFun (model.symm (collarTurn c (model (between t : OnePoint ℂ))))
    erw [collarTurn, turnMap, sphereMap_model, Homeomorph.symm_apply_apply, ratioFun_coe]
    change _ = turn 2 c _ _ (between t) / (turn 2 c _ _ (between t) - 2)
    have hn : ‖between t - 2‖ = 3 / 2 - t := by
      rw [between, show ((1 / 2 + (t : ℝ) : ℝ) : ℂ) - 2 = ((-(3 / 2 - t) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith [(hs t).1])]
    have hne : num (3 / 2 - t) ≠ 0 := Complex.slitPlane_ne_zero (hnum t)
    simp only [ℓ, Complex.exp_sub, Complex.exp_add, Complex.exp_log hne, Complex.exp_pi_mul_I,
      turn, hn, ← Complex.ofReal_exp, Real.exp_log (by linarith [(hs t).1] : (0 : ℝ) < 3 / 2 - t)]
    have hE := Complex.exp_ne_zero (θ (3 / 2 - t) * Complex.I)
    have hS : ((3 / 2 - t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith [(hs t).1])
    have hb : between t - 2 = -((3 / 2 - t : ℝ) : ℂ) := by rw [between]; push_cast; ring
    simp only [hb, num, θ] at hE ⊢
    rw [add_sub_cancel_left, neg_mul, div_neg, div_mul_eq_div_div]
    ring
  have h0 : ℓ 0 = startLog := by
    have hp : profile (1 / 2) (3 / 5) (3 / 2) = 0 :=
      Surface.Planar.profile_eq_zero (by norm_num) (by norm_num)
    simp only [ℓ, num, θ, startLog, Icc.coe_zero, sub_zero, hp, mul_zero, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, mul_one]
    rw [show (2 : ℂ) - ((3 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_sub,
      Real.log_div (x := 3) (by norm_num) (by norm_num), one_div, Real.log_inv]
    push_cast
    ring
  have h := congrFun ((Complex.isCoveringMap_exp.eq_liftPath_iff (e := startLog)
    (γ_0 := probe_zero ⟨collarTurn c, isDiscHomeo_collarTurn hc⟩)).2
    ⟨hℓc, hℓ, h0⟩) 1
  rw [winding, ← h]
  simp only [ℓ, num, θ, Icc.coe_one]
  have hp : profile (1 / 2) (3 / 5) (3 / 2 - 1) = 1 :=
    Surface.Planar.profile_eq_one (by norm_num) (by norm_num)
  rw [hp, mul_one, hc]
  norm_num

/-- A full turn. -/
theorem exp_two_pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- **The Dehn twist about a hole is not isotopic to the identity**, as isotopies fix the
boundary: the two classes differ. -/
theorem collarTurn_class_ne :
    (Quot.mk (@Isotopic (holes 2) (holes 2) (_root_.Equiv.refl (Fin 2)))
        (⟨collarTurn (2 * Real.pi), isDiscHomeo_collarTurn exp_two_pi⟩ :
          DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2)))) ≠
      (Morphism.id (holes 2)).isotopyClass := by
  intro h
  have h' := congrArg (Quot.lift winding fun _ _ => winding_eq_of_isotopic) h
  change winding _ = winding ⟨Homeomorph.refl _, isDiscHomeo_refl⟩ at h'
  have e : (⟨Homeomorph.refl _, isDiscHomeo_refl⟩ :
      DiscHomeo (S := holes 2) (T := holes 2) (_root_.Equiv.refl (Fin 2))) =
      ⟨collarTurn 0, isDiscHomeo_collarTurn (by simp)⟩ := by
    refine Subtype.ext (Homeomorph.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := model.surjective x
    induction y using OnePoint.rec with
    | infty => exact (sphereMap_infty _).symm
    | coe z =>
      refine Eq.symm ((sphereMap_model _ z).trans ?_)
      simp [Surface.Planar.turnHomeo, turn]
      rfl
  rw [e, winding_collarTurn exp_two_pi, winding_collarTurn (by simp)] at h'
  have h'' := congrArg Complex.im h'
  simp at h''

/-- **The Alexander trick**: on the sphere with one hole there is one isotopy class, so a morphism
is determined by its integer. -/
theorem eq_of_weight_eq {f g : Morphism (holes 1) (holes 1)} (h : f.weight = g.weight) :
    f = g := by
  suffices key : ∀ f : Morphism (holes 1) (holes 1), central (holes 1) f.weight = f by
    rw [← key f, ← key g, h]
  rintro ⟨p, c, n⟩
  obtain rfl : p = _root_.Equiv.refl (Fin 1) := Subsingleton.elim _ _
  induction c using Quot.ind with | mk k =>
  refine congrArg (fun c => (⟨_, c, n⟩ : Morphism (holes 1) (holes 1))) (Quot.sound ?_)
  have hdisc : ∀ z : ℂ, (holes 1).disc (0 : Fin 1) z = model ((z / 2 : ℂ) : OnePoint ℂ) :=
    fun z => congrArg (fun w : ℂ => model (w : OnePoint ℂ)) (by simp)
  obtain ⟨H, h0, h1, ht⟩ := FurtherTheory.SphereDisc.exists_path_of_eq_on_disc k.1 fun z hz => by
    have e := k.2.2 (0 : Fin 1) (2 * z) (by simp; linarith)
    rwa [_root_.Equiv.refl_apply, hdisc, mul_div_cancel_left₀ z two_ne_zero] at e
  refine ⟨H, h0, h1, fun t => ?_⟩
  obtain ⟨m, hm, hp, hd⟩ := ht t
  refine ⟨⟨m, hp, fun i z hz => ?_⟩, hm⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  have hz' : ‖z / 2‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    linarith [mem_closedBall_zero_iff.1 hz]
  rw [_root_.Equiv.refl_apply, hdisc]
  exact hd _ hz'

/-- The bijection of a composite is the composite of the bijections. -/
theorem comp_perm {S T U : ParametrizedSurface} (g : Morphism T U) (f : Morphism S T)
    (i : S.index) : (g.comp f).perm i = g.perm (f.perm i) :=
  rfl

/-- A composite is represented by the composite of the homeomorphisms. -/
theorem comp_isRepresentedBy {S T U : ParametrizedSurface} {g : Morphism T U} {f : Morphism S T}
    {k : T.surface.carrier ≃ₜ U.surface.carrier} {h : S.surface.carrier ≃ₜ T.surface.carrier}
    (hg : g.IsRepresentedBy k) (hf : f.IsRepresentedBy h) :
    (g.comp f).IsRepresentedBy (h.trans k) := by
  obtain ⟨hk, ek⟩ := hg
  obtain ⟨hh, eh⟩ := hf
  refine ⟨hh.trans hk, ?_⟩
  change _ = Morphism.compClass g f
  rw [Morphism.compClass, ← ek, ← eh]
  rfl

/-- The composition is associative. -/
theorem comp_assoc {S T U V : ParametrizedSurface} (h : Morphism U V) (g : Morphism T U)
    (f : Morphism S T) : (h.comp g).comp f = h.comp (g.comp f) :=
  FurtherTheory.ParametrizedMorphism.comp_assoc h g f

/-- The class of the identity with the integer `0` is a unit on both sides, and every morphism
has an inverse. -/
theorem exists_comp_eq_id {S T : ParametrizedSurface} (f : Morphism S T) :
    (Morphism.id T).comp f = f ∧ f.comp (Morphism.id S) = f ∧
      ∃ g : Morphism T S, g.comp f = Morphism.id S ∧ f.comp g = Morphism.id T :=
  ⟨FurtherTheory.ParametrizedMorphism.id_comp f, FurtherTheory.ParametrizedMorphism.comp_id f, _,
    FurtherTheory.ParametrizedMorphism.inverse_comp f,
    FurtherTheory.ParametrizedMorphism.comp_inverse f⟩

/-- On spheres with holes the integers add. -/
theorem comp_weight_holes {n m k : ℕ} (g : Morphism (holes m) (holes k))
    (f : Morphism (holes n) (holes m)) : (g.comp f).weight = g.weight + f.weight := by
  have : Subsingleton (singularCohomologyB ℝ (holes k).surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  rw [comp_weight_eq_wallTripleIndex g f (fun a _ b _ => by simp [Subsingleton.elim a 0])
      (fun a _ b _ => by simp [Subsingleton.elim a 0])]
  simp only [Subsingleton.elim (g.push (f.push (holes n).lagrangian)) (holes k).lagrangian,
    LinearMap.BilinForm.wallTripleIndex_left, add_zero]

/-- Twice the half twist keeps the circles. -/
theorem braid_comp_braid : (braid.comp braid).perm (0 : Fin 2) = (0 : Fin 2) ∧
    (braid.comp braid).weight = 0 :=
  ⟨rfl, comp_weight_holes braid braid⟩

end Morphisms

section Torus

open Manifold.FlatTorus LinearMap.BilinForm

/-- The identity between two closed extended surfaces on one surface. -/
noncomputable def flatIdentity (u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    Morphism (ofClosed (extendedTorus u hu)) (ofClosed (extendedTorus v hv)) where
  perm := _root_.Equiv.refl Empty
  isotopyClass := Quot.mk _ ⟨Homeomorph.refl _,
    Manifold.Orientation.homeomorphPreserves_id _, fun i => i.elim⟩
  weight := 0

/-- The identity pushes every subspace to itself. -/
theorem flatIdentity_push (u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (L : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)) :
    (flatIdentity u v hu hv).push L = L := by
  change L.comap (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.id (Manifold.FlatTorus 2))) = L
  rw [singularCohomologyB.map_id, Submodule.comap_id]

/-- **A composite with the correction `1`**: through the lines of the first winding class, of the
second and of their sum; it agrees with the composite of the extended morphisms. -/
theorem comp_weight_torus :
    ((flatIdentity (windingClassTwo ℝ) (windingClassOne ℝ + windingClassTwo ℝ)
        (windingClassTwo_ne_zero ℝ) windingClassOne_add_windingClassTwo_ne_zero).comp
      (flatIdentity (windingClassOne ℝ) (windingClassTwo ℝ)
        (windingClassOne_ne_zero ℝ) (windingClassTwo_ne_zero ℝ))).weight = 1 := by
  have hform : (ofClosed (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
      windingClassOne_add_windingClassTwo_ne_zero)).form = periodForm ℝ :=
    (form_ofClosed _).trans (extendedTorus_intersectionForm _ _).1
  have hiso : ∀ v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1,
      ∀ a ∈ Submodule.span ℝ {v}, ∀ b ∈ Submodule.span ℝ {v}, periodForm ℝ a b = 0 :=
    fun v => apply_eq_zero_of_mem_span_singleton (periodForm_self ℝ) v
  have : FiniteDimensional ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) (Manifold.FlatTorus 2)
  have hσ := wallTripleIndex_span_singleton (x := windingClassTwo ℝ)
    (y := windingClassOne ℝ) (z := -(windingClassOne ℝ + windingClassTwo ℝ)) (by abel)
    (hiso _) (hiso _) (hiso _)
  rw [periodForm_windingClassTwo_windingClassOne,
    ← maslovIndexB_eq_wallTripleIndex (hiso _) (hiso _) (hiso _), ← Set.neg_singleton,
    Submodule.span_neg] at hσ
  simp only [Morphism.comp, hform]
  erw [flatIdentity_push, flatIdentity_push, flatIdentity_push]
  change (0 : ℤ) + 0 - (periodForm ℝ).maslovIndexB (Submodule.span ℝ {windingClassOne ℝ})
    (Submodule.span ℝ {windingClassTwo ℝ})
    (Submodule.span ℝ {windingClassOne ℝ + windingClassTwo ℝ}) = 1
  rw [hσ]
  simp

/-- The intersection form of the torus is not zero: `1` on the two winding classes. -/
theorem form_torus (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (hv : v ≠ 0) :
    (ofClosed (extendedTorus v hv)).form (windingClassOne ℝ) (windingClassTwo ℝ) = 1 := by
  rw [form_ofClosed]
  exact (extendedTorus_intersectionForm v hv).2

end Torus

end BordismB.ParametrizedSurfaceSanity
