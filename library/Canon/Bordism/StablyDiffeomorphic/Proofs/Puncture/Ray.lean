/-
Rays and shells of round models.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.RoundBalls
import Canon.Lemmas.Manifold.HalfLineProd
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Line

/-!
# Rays and shells of round models

The part of a round model off the origin is `Y` times the positive half line, by the radius.  So
a manifold mapped to `Y` times the unit interval maps to the shell of radii `1/4` and `1`.

## Main definitions

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.ray M (r, z)`: the point of radius `r` on the
  ray of `z`.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.shell M a (u, q)`: the point of radius `1/4 +
  3u/4` on the
  ray of `a q`.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

/-- The inclusion of the unit interval in the line preserves orientation, at both ends too. -/
theorem preservesAt_val_icc (z : Icc (0 : ℝ) 1) :
    (Manifold.Orientation.icc 0 1).PreservesAt Manifold.lineOrientation
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  set π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hdet : (Module.Basis.singleton (Fin 1) ℝ).det (fun i =>
      π ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
    simp [π, Module.Basis.det_apply, Matrix.det_unique, Module.Basis.toMatrix_apply]
  have hπ : (Manifold.Orientation.euclidean 1).PreservesAt Manifold.lineOrientation π
      (EuclideanSpace.single 0 (z : ℝ)) := by
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn'
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Module.Basis.singleton (Fin 1) ℝ)
      (Module.Basis.orientation_reindex _ _).symm rfl ?_
    rw [π.hasMFDerivAt.mfderiv]
    exact hdet.symm ▸ one_pos
  have hd : MDifferentiableAt (𝓡∂ 1) (𝓡 1)
      (fun s : Icc (0 : ℝ) 1 => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) z := by
    have e : (fun s : Icc (0 : ℝ) 1 => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) =
        ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) ∘
          (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
      funext s
      ext i
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [e]
    exact (ContinuousLinearMap.contMDiff _).contMDiffAt.comp z
      (contMDiff_subtypeVal_Icc (n := 1) z) |>.mdifferentiableAt one_ne_zero
  have h := Manifold.Orientation.PreservesAt.comp
    (f := fun s : Icc (0 : ℝ) 1 => EuclideanSpace.single (0 : Fin 1) (s : ℝ)) (g := π) hπ
    (Manifold.Orientation.preserves_icc_euclidean 0 1 z) π.mdifferentiableAt hd
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [π])

namespace RoundModel

variable {n : ℕ} {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  (M : RoundModel n Y o)

/-- The point of radius `p.1` on the ray of `p.2`. -/
def ray (p : ℝ × Y.carrier) : X :=
  M.boundary (fun v => p.1 • v) p.2

/-- The radius of a point of a ray. -/
theorem norm_proj_ray (p : ℝ × Y.carrier) : ‖M.proj (M.ray p)‖ = |p.1| := by
  rw [ray, boundary, M.proj_lift, norm_smul, M.norm_proj_collar_zero, mul_one, Real.norm_eq_abs]

/-- A ray through a dilated collar. -/
theorem ray_eq_band {r₀ r : ℝ} (hr₀ : 0 < r₀) (h1 : 1 / 2 < r / r₀) (h2 : r / r₀ < 3 / 2)
    (z : Y.carrier) :
    M.ray (r, z) = M.lift (fun v => r₀ • v) (M.collar (r / r₀ - 1, z)) := by
  rw [← M.collar_scale z h1 h2, ← M.lift_comp]
  refine congrFun (congrArg M.lift (funext fun v => ?_)) _
  show r • v = r₀ • (r / r₀) • v
  rw [smul_smul, mul_div_cancel₀ r hr₀.ne']

/-- Near a point of positive radius the rays are a band. -/
theorem eventually_ray_eq {p : ℝ × Y.carrier} (hp : 0 < p.1) :
    ∀ᶠ q in 𝓝 p, M.ray q = M.lift (fun v => p.1 • v) (M.collar (q.1 / p.1 - 1, q.2)) := by
  have hc : ContinuousAt (fun q : ℝ × Y.carrier => q.1 / p.1) p :=
    (continuous_fst.div_const _).continuousAt
  have h : ∀ᶠ q in 𝓝 p, q.1 / p.1 ∈ Ioo (1 / 2 : ℝ) (3 / 2) :=
    hc.eventually (isOpen_Ioo.mem_nhds (by
      show p.1 / p.1 ∈ _
      rw [div_self hp.ne']
      norm_num))
  filter_upwards [h] with q hq
  exact M.ray_eq_band hp hq.1 hq.2 q.2

/-- The dilations are positive embeddings. -/
theorem isEmb_smul {r : ℝ} (hr : 0 < r) :
    IsEmb (Manifold.Orientation.euclidean n)
      (fun v : EuclideanSpace ℝ (Fin n) => r • v) := by
  have h : (fun v : EuclideanSpace ℝ (Fin n) => r • v) = hom 0 r := funext fun v => by
    simp [hom]
  exact h ▸ isEmb_hom 0 hr

/-- The rays are a local diffeomorphism at positive radius, preserving orientation. -/
theorem ray_spec {p : ℝ × Y.carrier} (hp : 0 < p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ M.ray p ∧
      (Manifold.lineOrientation.prod Y.orientation).PreservesAt o M.ray p := by
  have hτ : ContDiff ℝ ∞ fun r : ℝ => r / p.1 - 1 := by fun_prop
  have hd : HasDerivAt (fun r : ℝ => r / p.1 - 1) (1 / p.1) p.1 :=
    ((hasDerivAt_id p.1).div_const p.1).sub_const 1
  have habs : |p.1 / p.1 - 1| < 1 / 2 := by
    rw [div_self hp.ne']
    norm_num
  exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (M.isLocalDiffeomorphAt_band (isEmb_smul hp).1 hτ hd (one_div_pos.2 hp).ne' habs)
      ((M.eventually_ray_eq hp).mono fun _ h => h.symm),
    (M.preservesAt_band_pos (isEmb_smul hp) hd (one_div_pos.2 hp) habs).congr_of_eventuallyEq
      ((M.eventually_ray_eq hp).mono fun _ h => h.symm)⟩

/-- The rays are injective at positive radii. -/
theorem injOn_ray : InjOn M.ray {p | 0 < p.1} := by
  rintro ⟨r, z⟩ (hr : 0 < r) ⟨r', z'⟩ (hr' : 0 < r') e
  have hn := congrArg (fun x => ‖M.proj x‖) e
  simp only [M.norm_proj_ray, abs_of_pos hr, abs_of_pos hr'] at hn
  subst hn
  have h := M.isRadialCollar.injOn (x₁ := (0, z)) (by norm_num) (x₂ := (0, z')) (by norm_num)
    (M.injOn_lift ((smul_right_injective _ hr.ne').injOn (s := univ)) (mem_univ _) (mem_univ _) e)
  exact Prod.ext rfl (Prod.ext_iff.1 h).2

/-- A point off the origin is on the ray of some point, at its radius. -/
theorem exists_ray_eq {x : X} (hx : M.proj x ≠ 0) :
    ∃ z, M.ray (‖M.proj x‖, z) = x := by
  have hr : ‖M.proj x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : x ∈ range (M.boundary fun v => ‖M.proj x‖ • v) := by
    rw [M.range_boundary (smul_right_injective _ hr)]
    refine ⟨‖M.proj x‖⁻¹ • M.proj x, ?_, smul_inv_smul₀ hr _⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr]
  exact h

/-- The radii of the shell. -/
def radius (u : ℝ) : ℝ := 1 / 4 + 3 / 4 * u

/-- The radii of the shell are positive. -/
theorem radius_pos (u : Icc (0 : ℝ) 1) : 0 < radius u := by
  have := u.2.1
  rw [radius]
  linarith

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {A : Type} [TopologicalSpace A] [ChartedSpace H' A]
  {a : A → Y.carrier}

/-- The shell over a map to `Y`. -/
def shell (a : A → Y.carrier) (p : Icc (0 : ℝ) 1 × A) : X :=
  M.ray (radius p.1, a p.2)

omit [TopologicalSpace A] in
/-- The radius of a point of the shell. -/
theorem norm_proj_shell (a : A → Y.carrier) (p : Icc (0 : ℝ) 1 × A) :
    ‖M.proj (M.shell a p)‖ = radius p.1 := by
  rw [shell, M.norm_proj_ray, abs_of_pos (radius_pos p.1)]

omit [ChartedSpace H' A] in
/-- The shell over a continuous map is continuous. -/
theorem continuous_shell [NeZero n] (ha : Continuous a) : Continuous (M.shell a) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  refine ((M.ray_spec (p := (radius p.1, a p.2)) (radius_pos p.1)).1.contMDiffAt.continuousAt.comp
    (f := fun q : Icc (0 : ℝ) 1 × A => (radius q.1, a q.2)) ?_)
  exact ((continuous_const.add (continuous_const.mul
    (continuous_subtype_val.comp continuous_fst))).prodMk (ha.comp continuous_snd)).continuousAt

omit [TopologicalSpace A] [ChartedSpace H' A] in
/-- The shell over an injective map is injective. -/
theorem injective_shell (ha : Injective a) : Injective (M.shell a) := by
  rintro ⟨u, q⟩ ⟨u', q'⟩ e
  have h := M.injOn_ray (radius_pos u) (radius_pos u') e
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine Prod.ext (Subtype.ext ?_) (ha h2)
  simp only [radius] at h1
  linarith

/-- The shell over a smooth map is smooth. -/
theorem contMDiff_shell [NeZero n] (ha : ContMDiff J (𝓡 3) ∞ a) :
    ContMDiff ((𝓡∂ 1).prod J) I ∞ (M.shell a) := fun p => by
  refine (M.ray_spec (p := (radius p.1, a p.2)) (radius_pos p.1)).1.contMDiffAt.comp p
    (f := fun q : Icc (0 : ℝ) 1 × A => (radius q.1, a q.2)) ?_
  refine ContMDiffAt.prodMk ?_ ((ha _).comp p contMDiffAt_snd)
  have h : ContDiff ℝ ∞ radius := by
    unfold radius
    fun_prop
  exact h.contMDiff.contMDiffAt.comp p
    (contMDiff_subtypeVal_Icc.contMDiffAt.comp p contMDiffAt_fst)

omit [ChartedSpace H' A] [TopologicalSpace A] in
/-- The shell over a surjective map is the part over the closed shell. -/
theorem range_shell (ha : Surjective a) :
    range (M.shell a) = M.proj ⁻¹' {v | 1 / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 1} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨⟨u, q⟩, rfl⟩
    show 1 / 4 ≤ ‖M.proj _‖ ∧ ‖M.proj _‖ ≤ 1
    rw [M.norm_proj_shell, radius]
    constructor <;> linarith [u.2.1, u.2.2]
  · obtain ⟨h1, h2⟩ := (hx : 1 / 4 ≤ ‖M.proj x‖ ∧ ‖M.proj x‖ ≤ 1)
    obtain ⟨z, hz⟩ := M.exists_ray_eq (x := x) (norm_pos_iff.1 (by linarith))
    obtain ⟨q, rfl⟩ := ha z
    refine ⟨(⟨(‖M.proj x‖ - 1 / 4) * (4 / 3), by constructor <;> linarith⟩, q), ?_⟩
    show M.ray (radius _, a q) = x
    rw [radius, show 1 / 4 + 3 / 4 * ((‖M.proj x‖ - 1 / 4) * (4 / 3)) = ‖M.proj x‖ by ring]
    exact hz

/-- Inside the interval the shell is a local diffeomorphism where the map is. -/
theorem isLocalDiffeomorphAt_shell [NeZero n] {p : Icc (0 : ℝ) 1 × A}
    (h0 : 0 < (p.1 : ℝ)) (h1 : (p.1 : ℝ) < 1)
    (ha : IsLocalDiffeomorphAt J (𝓡 3) ∞ a p.2) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod J) I ∞ (M.shell a) p := by
  have hφ : ContDiff ℝ ∞ radius := by
    unfold radius
    fun_prop
  have hψ : ContDiff ℝ ∞ fun r : ℝ => (r - 1 / 4) * (4 / 3) := by fun_prop
  have hi := (Manifold.isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := J)
    (N := A) Manifold.isRealCoord_real (U := Ioo 0 1) (V := Ioo (1 / 4) 1) isOpen_Ioo isOpen_Ioo
    (φ := radius) (ψ := fun r => (r - 1 / 4) * (4 / 3)) hφ.contDiffOn hψ.contDiffOn
    (fun t ht _ => ⟨by simp only [radius, mem_Ioo] at *; constructor <;> linarith, mem_univ _⟩)
    (fun r hr _ => by
      simp only [mem_Ioo, mem_Icc] at *
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    (fun t _ _ => by simp only [radius]; ring) (fun r _ _ => by simp only [radius]; ring)
    (p := p) ⟨h0, h1⟩
  exact IsLocalDiffeomorphAt.comp _ _
    (IsLocalDiffeomorphAt.comp _ _ hi (IsLocalDiffeomorphAt.prodMap
      (f := (id : ℝ → ℝ)) (g := a) ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _) ha))
    (M.ray_spec (radius_pos p.1)).1

/-- The shell preserves orientation where the map does. -/
theorem preservesAt_shell [NeZero n] [FiniteDimensional ℝ E'] [IsManifold J 1 A]
    {oA : Manifold.Orientation J A} {p : Icc (0 : ℝ) 1 × A}
    (hd : MDifferentiableAt J (𝓡 3) a p.2) (ha : oA.PreservesAt Y.orientation a p.2) :
    ((Manifold.Orientation.icc 0 1).prod oA).PreservesAt o (M.shell a) p := by
  have hr : HasDerivAt radius (3 / 4) (p.1 : ℝ) :=
    (((hasDerivAt_id (p.1 : ℝ)).const_mul (3 / 4)).const_add (1 / 4)).congr_deriv (mul_one _)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.1 :=
    contMDiff_subtypeVal_Icc.contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  refine Manifold.Orientation.PreservesAt.comp (g := M.ray)
    (f := Prod.map (radius ∘ Subtype.val) a) (M.ray_spec (radius_pos p.1)).2
    (Manifold.Orientation.PreservesAt.prodMap
      (Manifold.Orientation.PreservesAt.comp (g := radius)
        (Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos hr (by norm_num) _)
        (preservesAt_val_icc p.1) hr.differentiableAt.mdifferentiableAt hval)
      ha (hr.differentiableAt.mdifferentiableAt.comp _ hval) hd)
    ((M.ray_spec (p := (radius p.1, a p.2)) (radius_pos p.1)).1.mdifferentiableAt (by simp))
    ((hr.differentiableAt.mdifferentiableAt.comp _ hval).prodMap hd)

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
