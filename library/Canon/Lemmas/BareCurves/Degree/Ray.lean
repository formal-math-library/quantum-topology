/-
The crossings of a ray by a surface in three-space less a point.
-/
import Canon.Lemmas.BareCurves.Degree.Directions
import Canon.Lemmas.BareCurves.Degree.SphereZeros
import Canon.Lemmas.Manifold.SignedZeros.Difference

/-!
# The crossings of a ray

A surface in three-space less the origin crosses a ray as often as its class says.

## Main definition

* `BareCurves.axisPlane`: the projection to the plane normal to an axis.  It is for lemmas only.

## Main result

* `BareCurves.exists_ray_hom`
-/

open AlgebraicTopology JHolomorphic KnotContact Manifold Set SignedZeros SkeinCount Topology
  TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

section Scaling

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {κ : X → OpenPartialHomeomorph X E}

/-- At a zero a positive factor does not matter. -/
theorem jacobianSign_smul_ne_zero [FiniteDimensional ℝ E] (hκ : IsOrientedAtlas κ) {μ : X → ℝ}
    {u : X → E} {x : X} (hμ : SmoothAt κ μ x) (hu : SmoothAt κ u x) (hμ0 : μ x ≠ 0) (hu0 : u x = 0)
    (h : jacobianSign κ u x ≠ 0) : jacobianSign κ (fun x => μ x • u x) x ≠ 0 := by
  rw [jacobianSign_ne_zero_iff] at h ⊢
  have h1 := ((hμ.differentiableAt (by simp)).hasFDerivAt.smul
    (hu.differentiableAt (by simp)).hasFDerivAt).fderiv
  have h2 : (κ x).symm (κ x x) = x := (κ x).left_inv (hκ.mem_source x)
  have h3 : fderiv ℝ ((fun x => μ x • u x) ∘ (κ x).symm) (κ x x) =
      μ x • fderiv ℝ (u ∘ (κ x).symm) (κ x x) := by
    refine h1.trans ?_
    ext v
    simp [h2, hu0]
  rw [h3, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hμ0) h

end Scaling

/-- The sphere less zero. -/
private abbrev L₀ : Set (OnePoint ℂ) := {((0 : ℂ) : OnePoint ℂ)}ᶜ

/-- The projection to the plane normal to the axis. -/
def axisPlane : Space →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

/-- The coordinates of the plane. -/
theorem axisPlane_apply (y : Space) : axisPlane y = !₂[y 0, y 1] := by
  ext i
  fin_cases i <;> rfl

variable {Q : Opens Space} (hQ : ∀ y ∈ Q, y ≠ 0) {L : Set Q} {c : Space}
  (hL : ∀ y ∈ L, ∀ s : ℝ, y.1 ≠ s • c) {R : unitInterval → Space →L[ℝ] Space}
  (hR : Continuous R) (hR0 : R 0 = .id ℝ Space) (hRd : ∀ t, 0 < (R t).det)
  (hRc : R 1 c = EuclideanSpace.single 2 1)
include hQ hL hR hR0 hRd hRc

/-- **The crossings of the ray** of `c` are a homomorphism of the classes, with the value one on the
sphere.  The linear maps `R t` move the ray to an axis. -/
theorem exists_ray_hom :
    ∃ a : relativeHomology ℤ (univ : Set Q) L (subset_univ _) 2 →+ ℤ,
      (∀ P : OnePoint ℂ → Q, Continuous P → (∀ z, (P z).1 = turnedVector z) →
        a ((relativeHomology.map ℤ (ContinuousMap.id Q) (subset_univ ∅) (subset_univ _)
          (mapsTo_univ _ _) (mapsTo_empty _ _) 2).hom (sphereClass P)) = 1) ∧
      ∀ (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [BorderedRiemannSurface S] [CompactSpace S] (κ) (w : S → Q) (A),
        IsInsideAtlas (BorderedRiemannSurface.orientation S) κ →
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ (fun p => (w p).1) → HasClass _ w A →
        (∀ x : (𝓡∂ 2).interior S, axisPlane (R 1 (w x).1) = 0 →
          jacobianSign κ (fun x : (𝓡∂ 2).interior S => axisPlane (R 1 (w x).1)) x ≠ 0) →
          HasZeroNumber κ {x | 0 < R 1 (w x).1 2} (fun x => axisPlane (R 1 (w x).1)) (a A) := by
  obtain ⟨d, hd⟩ := exists_disc_hom
  have hinj : ∀ t, Function.Injective (R t) := fun t =>
    ((R t).toContinuousLinearEquivOfDetNeZero (hRd t).ne').injective
  obtain ⟨φ, hφ⟩ := exists_spherePoint (g := fun y : Q => R 1 y.1) (by fun_prop)
    fun y => (map_ne_zero_iff _ (hinj 1)).2 (hQ _ y.2)
  have hφL : MapsTo φ L L₀ := fun y hy h0 => by
    have h1 := hφ y
    rw [mem_singleton_iff.1 h0, turnedVector_zero, ← hRc, ← map_smul] at h1
    exact hL y hy _ (hinj 1 h1).symm
  refine ⟨d.comp (relativeHomology.map ℤ φ (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    hφL 2).hom.toAddMonoidHom, fun P hP hPz => ?_, fun S _ _ _ _ κ w A hκ hw hA hreg => ?_⟩
  · have h1 := (relativeHomology.map_comp_eq_map ℤ (ContinuousMap.comp_id φ) (subset_univ ∅)
      (subset_univ L) (subset_univ L₀) (mapsTo_univ _ _)
      (mapsTo_empty _ _) (mapsTo_univ _ _) hφL (mapsTo_univ _ _) (mapsTo_empty _ _) 2).trans
        (relativeHomology.map_comp_eq_map ℤ (ContinuousMap.id_comp φ) (subset_univ ∅)
          (subset_univ ∅) (subset_univ L₀) (mapsTo_univ _ _) (mapsTo_empty _ _) (mapsTo_univ _ _)
            (mapsTo_empty _ _) (mapsTo_univ _ _) (mapsTo_empty _ _) 2).symm
    have h2 := congrArg (fun f => f.hom (sphereClass P)) h1
    refine (congrArg d h2).trans ?_
    have h3 (x : unitInterval × OnePoint ℂ) : R x.1 (turnedVector x.2) ≠ 0 :=
      (map_ne_zero_iff _ (hinj x.1)).2 (norm_ne_zero_iff.1 (by simp [norm_turnedVector]))
    obtain ⟨G, hG⟩ := exists_spherePoint (g := fun x : unitInterval × OnePoint ℂ =>
      R x.1 (turnedVector x.2)) (by have := continuous_turnedVector; fun_prop) h3
    have h4 : (fun z => G (1, z)) = φ ∘ P := funext fun z => turnedVector_injective <|
      smul_right_injective _ (norm_ne_zero_iff.2 (h3 (1, z))) ((hG (1, z)).trans (by
        have := hφ (P z)
        simp only [hPz] at this
        exact this.symm))
    have h5 : (fun z => G (0, z)) = id := funext fun z => turnedVector_injective (by
      simpa [hR0, norm_turnedVector] using hG (0, z))
    have h6 := sphereClass_eq_of_homotopy (H := fun t z => G (t, z)) G.continuous
    rw [h4, h5, ← map_sphereClass φ hP] at h6
    refine (congrArg d ((congrArg _ h6.symm).trans (map_sphereClass_eq_discClass (L := L₀)
      continuous_id (fun z hz h0 => ?_) fun h0 => ?_))).trans hd
    · rw [OnePoint.coe_injective (mem_singleton_iff.1 h0), norm_zero] at hz
      exact hz.not_gt one_pos
    · exact OnePoint.infty_ne_coe _ (mem_singleton_iff.1 h0)
  · have hA' := hA.map φ hφL
    obtain ⟨-, hwL, -⟩ := hasClass_iff.1 hA
    let y (p : S) : Space := R 1 (w p).1
    let N (p : S) : ℝ := ‖y p‖ + y p 2
    let μ (p : S) : ℝ := -(N p)⁻¹
    have hy : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Space) ∞ y := (R 1).contMDiff.comp hw
    have hy0 (p : S) : y p ≠ 0 := (map_ne_zero_iff _ (hinj 1)).2 (hQ _ (w p).2)
    have hN (p : S) (hp : 0 < y p 2) : N p ≠ 0 := by positivity
    have hφy (p : S) (hp : 0 < y p 2) : φ (w p) =
        ((⟨(μ p • axisPlane (y p)) 0, (μ p • axisPlane (y p)) 1⟩ : ℂ) : OnePoint ℂ) := by
      refine turnedVector_injective (smul_right_injective _ (norm_ne_zero_iff.2 (hy0 p))
        ((hφ (w p)).trans ((norm_smul_turnedVector (hN p hp)).symm.trans ?_)))
      refine congrArg (fun z : ℂ => ‖y p‖ • turnedVector z) (Complex.ext ?_ ?_) <;>
        simp [axisPlane_apply, μ, N, div_eq_inv_mul]
    have hy2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun p => y p 2 :=
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contMDiff.comp hy
    have hμ (p : S) (hp : 0 < y p 2) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ μ p := by
      have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => ‖y p‖) p :=
        (contDiffAt_norm ℝ (hy0 p)).contMDiffAt.comp p hy.contMDiffAt
      exact ((h1.add hy2.contMDiffAt).inv₀ (hN p hp)).neg
    have hay : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun p => axisPlane (y p) :=
      axisPlane.contMDiff.comp hy
    have hV : IsOpen {p | 0 < y p 2} := isOpen_lt continuous_const hy2.continuous
    have hμ0 (x : S) (hx : 0 < y x 2) : μ x ≠ 0 := neg_ne_zero.2 (inv_ne_zero (hN x hx))
    have h1 := hasZeroNumber_of_hasClass hd hκ hA' (z := fun p => μ p • axisPlane (y p))
      (V := {x | 0 < y x 2}) (hV.preimage continuous_subtype_val)
      (fun x hx => Filter.mem_of_superset (hV.mem_nhds hx) hφy) (fun p hp => ?_)
      (fun x hx => (hμ x hx).smul hay.contMDiffAt) fun x hx h0 => ?_
    · have h2 := hκ.isOrientedAtlas.hasZeroNumber_clm_apply h1 (s := 1)
        (B := fun x => (μ x)⁻¹ • .id ℝ (EuclideanSpace ℝ (Fin 2)))
        (fun x hx => hκ.smoothAt (((hμ x hx).inv₀ (hμ0 x hx)).smul contMDiffAt_const))
        (fun x hx => sign_pos ?_) (by simp)
      · rw [SignType.coe_one, one_mul] at h2
        exact h2.congr fun x hx => inv_smul_smul₀ (hμ0 x hx) _
      · rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
          finrank_euclideanSpace_fin, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
        exact sq_pos_of_ne_zero (inv_ne_zero (hμ0 x hx))
    · have h2 : ‖y p‖ • EuclideanSpace.single 2 1 = y p := by
        rw [← turnedVector_zero, ← mem_singleton_iff.1 hp]
        exact hφ (w p)
      have h3 : ‖y p‖ = y p 2 := by simpa using congrArg (fun v : Space => v 2) h2
      refine ⟨⟨p, ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 fun h4 => hφL (hwL h4) hp⟩,
        ?_, rfl⟩
      exact (norm_pos_iff.2 (hy0 p)).trans_eq h3
    · refine jacobianSign_smul_ne_zero hκ.isOrientedAtlas (hκ.smoothAt (hμ x hx))
        (hκ.smoothAt hay.contMDiffAt) (hμ0 x hx) ?_ (hreg x ?_)
      all_goals exact (smul_eq_zero.1 h0).resolve_left (hμ0 x hx)

end BareCurves
