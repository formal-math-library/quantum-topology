/-
The normal sphere bundle of the zero section of a trivial bundle.
-/
import Canon.Geometry.Manifold.NormalSphereBundle
import Canon.Lemmas.ComplementaryLemmas.RealBlowUp.NormalRay
import Canon.Lemmas.Manifold.NormalBundleSlice
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# The normal sphere bundle of the zero section

For a manifold `Y`, the zero section embeds `Y` in `Y × ℝᵏ⁺¹`, and its normal sphere bundle is `Y`
times the unit sphere of `ℝᵏ⁺¹`.  So it is homeomorphic to the part `r = 0` of the polar coordinates
`(y, r, u)` around `Y × 0`, which is their part over the zero section.

## Main results

* `ComplementaryLemmas.RealBlowUp.isSmoothEmbedding_zeroSection`: the zero section is an embedding.
* `ComplementaryLemmas.RealBlowUp.sphereBundleHomeomorph`: its normal sphere bundle.
* `ComplementaryLemmas.RealBlowUp.sphereEquiv`: the part of polar coordinates over it.
* `ComplementaryLemmas.RealBlowUp.boundary_eq_preimage`: the boundary of a blow-up.
-/

open Set Metric Module Manifold Topology
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.RealBlowUp

/-- If the points over a subset of `X` are boundary points of `B`, and the map `B → X` is a local
diffeomorphism at all other points, then they are, with the points over the boundary of `X`, the
boundary of `B`. -/
theorem boundary_eq_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {B : Type*}
    [TopologicalSpace B] [ChartedSpace H' B] [IsManifold I' ∞ B] {π : B → X} {Z : Set X}
    (h : π ⁻¹' Z ⊆ I'.boundary B) (h' : ∀ b, π b ∉ Z → IsLocalDiffeomorphAt I' I ∞ π b) :
    I'.boundary B = π ⁻¹' (Z ∪ I.boundary X) := by
  ext b
  by_cases hb : π b ∈ Z
  · exact ⟨fun _ => Or.inl hb, fun _ => h hb⟩
  · exact ((h' b hb).isBoundaryPoint_iff (by simp)).trans ⟨Or.inr, fun hz => hz.resolve_left hb⟩

/-- The points of radius zero of the polar coordinates around `Y × 0` are `Y` times a sphere. -/
def radiusZeroHomeomorph {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    {S : Set (Y × EuclideanHalfSpace 1 × 𝕊 k)} (hS : ∀ b, b ∈ S ↔ halfLineCoord b.2.1 = 0) :
    S ≃ₜ Y × 𝕊 k where
  toFun b := (b.1.1, b.1.2.2)
  invFun p := ⟨(p.1, halfLineMk 0, p.2), (hS _).2 (halfLineCoord_mk_of_nonneg le_rfl)⟩
  left_inv b := Subtype.ext (Prod.ext rfl (Prod.ext (halfLine_ext
    ((halfLineCoord_mk_of_nonneg le_rfl).trans ((hS _).1 b.2).symm)) rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  (K : ModelWithCorners ℝ F G) {Y : Type*} [TopologicalSpace Y] [ChartedSpace G Y] {k : ℕ}

/-- The unit vector in the direction of a nonzero vector has the same normal ray. -/
theorem sameRay_normalEquiv {y : Y} {w : 𝔼 (k + 1)} (hw : w ≠ 0) :
    SameRay ℝ (normalEquiv K y w)
      (normalEquiv K y (Schoenflies.sphereRetraction k w : 𝔼 (k + 1))) := by
  rw [Schoenflies.coe_sphereRetraction hw, map_smul]
  exact SameRay.sameRay_pos_smul_right _ (inv_pos.2 (norm_pos_iff.2 hw))

variable [IsManifold K ∞ Y]

/-- The zero section is an embedding. -/
theorem isSmoothEmbedding_zeroSection :
    IsSmoothEmbedding K (normalModel K k) ∞ (zeroSection (Y := Y) k) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := 𝔼 k) fun y => ?_, isEmbedding_prodMkLeft 0⟩
  exact IsImmersionAtOfComplement.mk_of_continuousAt (continuous_id.prodMk
      continuous_const).continuousAt (ContinuousLinearEquiv.refl ℝ (F × 𝔼 k))
    (chartAt G y) (chartAt (ModelProd G (𝔼 k)) (y, (0 : 𝔼 k))) (mem_chart_source _ _)
    (mem_chart_source _ _) (IsManifold.chart_mem_maximalAtlas _)
    (IsManifold.chart_mem_maximalAtlas _) fun _ hx =>
      Prod.ext ((extChartAt K y).right_inv hx) rfl

/-- The total space of the normal bundle of the zero section is `Y × ℝᵏ`. -/
def normalHomeomorph : quotientNormalBundle.Space (normalModel K k) (zeroSection (Y := Y) k)
    (quotientNormalBundle K (normalModel K k) (zeroSection k)).1 ≃ₜ Y × 𝔼 k :=
  NormalBundleSlice.spaceHomeomorph K Y 𝓘(ℝ, 𝔼 k) 0

/-- A normal vector of the zero section is the class of its coordinate. -/
theorem normalEquiv_normalHomeomorph (v : quotientNormalBundle.Space (normalModel K k)
    (zeroSection (Y := Y) k) (quotientNormalBundle K (normalModel K k) (zeroSection k)).1) :
    normalEquiv K v.1 (normalHomeomorph K v).2 = v.2 := by
  obtain ⟨y, q⟩ := v
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact (Submodule.Quotient.eq _).2 ((mem_zeroTangent_iff K (y := y)
    (v := (0, (show F × 𝔼 k from w).2) - (show F × 𝔼 k from w))).2 (sub_self _))

/-- The coordinate of a nonzero normal vector of the zero section is nonzero. -/
theorem normalHomeomorph_ne_zero
    (v : NonzeroNormalVector (normalModel K k) K (zeroSection (Y := Y) k)) :
    (normalHomeomorph K v.1).2 ≠ 0 := fun h =>
  v.2 ((normalEquiv_normalHomeomorph K v.1).symm.trans
    ((congrArg (normalEquiv K v.1.1) h).trans (map_zero _)))

/-- The unit vector in the direction of a normal ray of the zero section. -/
def unitVector (s : NormalSphereBundle (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1))) :
    𝕊 k :=
  (Equiv.ofBijective _ (bijective_rayOfNeZero (normalEquiv K s.1))).symm s.2

/-- The unit vector in the direction of a nonzero normal vector of the zero section. -/
theorem unitVector_ofVector
    (v : NonzeroNormalVector (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1))) :
    unitVector K (NormalSphereBundle.ofVector _ _ _ v) =
      Schoenflies.sphereRetraction k (normalHomeomorph K v.1).2 :=
  (Equiv.ofBijective _ (bijective_rayOfNeZero (normalEquiv K v.1.1))).symm_apply_eq.2
    ((ray_eq_iff _ _).2 ((congrArg (fun w => SameRay ℝ w _)
      (normalEquiv_normalHomeomorph K v.1)).mp
        (sameRay_normalEquiv K (normalHomeomorph_ne_zero K v))))

/-- The unit vector in the direction of a normal ray depends continuously on the ray. -/
theorem continuous_unitVector : Continuous (unitVector (Y := Y) (k := k) K) := by
  refine continuous_coinduced_dom.2 (continuous_iff_continuousAt.2 fun v => ?_)
  let f := fun w : NonzeroNormalVector (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1)) =>
    (normalHomeomorph K w.1).2
  have hf : Continuous f :=
    continuous_snd.comp ((normalHomeomorph K).continuous.comp continuous_subtype_val)
  have h := (contMDiffAt_sphereRetraction (normalHomeomorph_ne_zero K v)).continuousAt
  exact (h.comp (f := f) hf.continuousAt).congr (.of_forall fun w => (unitVector_ofVector K w).symm)

/-- The normal sphere bundle of the zero section of `Y × ℝᵏ⁺¹` is `Y` times the unit sphere. -/
def sphereBundleHomeomorph : Y × 𝕊 k ≃ₜ
    NormalSphereBundle (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1)) where
  toFun p := ⟨p.1, normalRay K p.1 p.2⟩
  invFun s := (s.1, unitVector K s)
  left_inv p := Prod.ext rfl (Equiv.ofBijective_symm_apply_apply _ _ _)
  right_inv s := Sigma.ext rfl (heq_of_eq
    ((Equiv.ofBijective _ (bijective_rayOfNeZero (normalEquiv K s.1))).apply_symm_apply s.2))
  continuous_toFun := by
    refine (continuous_coinduced_rng (f := NormalSphereBundle.ofVector (normalModel K (k + 1)) K
      (zeroSection (Y := Y) (k + 1)))).comp (Continuous.subtype_mk (f := fun p : Y × 𝕊 k =>
        (normalHomeomorph K).symm (p.1, p.2.1)) ?_ fun p =>
          (normalEquiv K p.1).map_ne_zero_iff.2 (ne_zero_of_mem_unit_sphere p.2))
    exact (Homeomorph.continuous_symm _).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  continuous_invFun := by
    refine Continuous.prodMk ?_ (continuous_unitVector K)
    exact continuous_coinduced_dom.2 ((quotientNormalBundle K (normalModel K (k + 1))
      (zeroSection (k + 1))).2.continuous.comp continuous_subtype_val)

/-- The points over the zero section, as the normal sphere bundle of the zero section. -/
def sphereEquiv : polar ⁻¹' range (zeroSection (Y := Y) (k + 1)) ≃ₜ
    NormalSphereBundle (normalModel K (k + 1)) K (zeroSection (Y := Y) (k + 1)) :=
  (radiusZeroHomeomorph fun _ => polar_mem_range_iff).trans (sphereBundleHomeomorph K)

end ComplementaryLemmas.RealBlowUp
