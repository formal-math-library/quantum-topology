/-
The solid torus in Euclidean space as a filling of the torus.
-/
import Canon.QT.Witnesses.Geometry.Manifold.ChernSimons.Gravity
import Canon.Lemmas.Manifold.InducedMetric

/-!
# The flat solid torus

The open solid torus bounded by a torus of revolution in `ℝ³`, as a filling of the torus.

* `ComplementaryLemmas.SolidTorusFilling.solidMap`: the immersion of the solid torus in `ℝ³`.
* `ComplementaryLemmas.SolidTorusFilling.exists_inducesMetric`: the flat metric of the solid torus induces
  the metric of the torus of revolution on the boundary.
-/

open QT.Witnesses.Geometry.Manifold.ChernSimons.Gravity hiding normalize
open QT.Witnesses.Geometry.Manifold.ChernSimons
open Set Complex
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace ComplementaryLemmas.SolidTorusFilling

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

attribute [local instance] finrank_real_complex_fact'

/-- The map `(u, ζ) ↦ ((2 + Re ζ) u, Im ζ)` from `ℂ × ℂ` to `ℝ³ = ℂ × ℝ`. -/
def revolve (p : ℂ × ℂ) : E3 :=
  !₂[(2 + p.2.re) * p.1.re, (2 + p.2.re) * p.1.im, p.2.im]

theorem contDiff_revolve : ContDiff ℝ ∞ revolve := by
  rw [contDiff_euclidean]
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.1.re := reCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.1.im := imCLM.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.2.re := reCLM.contDiff.comp contDiff_snd
  have h4 : ContDiff ℝ ∞ fun p : ℂ × ℂ ↦ p.2.im := imCLM.contDiff.comp contDiff_snd
  intro i
  fin_cases i
  · exact (contDiff_const.add h3).mul h1
  · exact (contDiff_const.add h3).mul h2
  · exact h4

/-- A map with a differentiable left inverse near the image of a point is an immersion there. -/
theorem injective_mfderiv_of_leftInverse {E F H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    {f : M → N} {g : N → M} {x : M} (hf : MDifferentiableAt I J f x)
    (hg : MDifferentiableAt J I g (f x)) (h : g ∘ f =ᶠ[𝓝 x] id) :
    Function.Injective (mfderiv I J f x) := by
  have hd := mfderiv_comp x hg hf
  rw [h.mfderiv_eq, mfderiv_id] at hd
  refine Function.LeftInverse.injective (g := mfderiv J I g (f x)) fun v ↦ ?_
  exact (congrArg (fun L ↦ L v) hd).symm

/-- The complex number `P₀ + i P₁`. -/
def horizontal (P : E3) : ℂ := ⟨P 0, P 1⟩

/-- The complex number `|P₀ + i P₁| - 2 + i P₂`. -/
def meridian (P : E3) : ℂ := ⟨‖horizontal P‖ - 2, P 2⟩

theorem norm_horizontal_revolve {u ζ : ℂ} (hu : ‖u‖ = 1) (hζ : -2 < ζ.re) :
    ‖horizontal (revolve (u, ζ))‖ = 2 + ζ.re := by
  have : horizontal (revolve (u, ζ)) = ((2 + ζ.re : ℝ) : ℂ) * u := by
    apply Complex.ext <;> simp [horizontal, revolve]
  rw [this, norm_mul, hu, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem meridian_revolve {u ζ : ℂ} (hu : ‖u‖ = 1) (hζ : -2 < ζ.re) :
    meridian (revolve (u, ζ)) = ζ := by
  rw [meridian, norm_horizontal_revolve hu hζ]
  apply Complex.ext <;> simp [revolve]

/-- The inclusion of the torus `S¹ × S¹` in `ℂ × ℂ`. -/
def torusInclusion (x : Torus) : ℂ × ℂ := ((toBase equiv2 x).1, (toBase equiv2 x).2)

theorem contMDiff_torusInclusion : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ × ℂ) ∞ torusInclusion := by
  have hb : ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ (toBase equiv2 : Torus → Circle × Circle) :=
    contMDiff_toBase equiv2
  have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : Torus ↦ ((toBase equiv2 x).1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp hb)
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x : Torus ↦ ((toBase equiv2 x).2 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_snd.comp hb)
  exact h1.prodMk_space h2

/-- The torus of revolution in `ℝ³`, with the radii `2` and `1`. -/
def torusMap (x : Torus) : E3 := revolve (torusInclusion x)

theorem contMDiff_torusMap : ContMDiff (𝓡 2) (𝓡 3) ∞ torusMap :=
  contDiff_revolve.contMDiff.comp contMDiff_torusInclusion

/-- The diffeomorphism `z ↦ z / √(1 + |z|²)` of the plane to the open unit disc. -/
def shrink (z : ℂ) : ℂ := (√(1 + ‖z‖ ^ 2))⁻¹ • z

/-- The inverse `ζ ↦ ζ / √(1 - |ζ|²)` of `shrink`. -/
def stretch (z : ℂ) : ℂ := (√(1 - ‖z‖ ^ 2))⁻¹ • z

theorem norm_shrink_sq (z : ℂ) : ‖shrink z‖ ^ 2 = ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
  rw [shrink, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem norm_shrink_lt_one (z : ℂ) : ‖shrink z‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg _), norm_shrink_sq, div_lt_one (by positivity)]
  linarith

theorem stretch_shrink (z : ℂ) : stretch (shrink z) = z := by
  have h : 1 - ‖shrink z‖ ^ 2 = (1 + ‖z‖ ^ 2)⁻¹ := by
    rw [norm_shrink_sq]
    field_simp
    ring
  rw [stretch, h, Real.sqrt_inv, inv_inv, shrink, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by positivity)), one_smul]

theorem contDiff_shrink : ContDiff ℝ ∞ shrink := by
  refine ContDiff.smul (ContDiff.inv ?_ fun z ↦ Real.sqrt_ne_zero'.2 (by positivity)) contDiff_id
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z ↦ by positivity

theorem contDiffAt_stretch {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ stretch z := by
  have h : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h.ne').inv
    (Real.sqrt_ne_zero'.2 h) |>.smul contDiffAt_id

/-- The open solid torus in `ℝ³` bounded by the torus of revolution. -/
def solidMap (q : SolidTorus) : E3 :=
  revolve ((toBase equiv3 q).1, shrink (toBase equiv3 q).2)

theorem contMDiff_solidMap : ContMDiff (𝓡 3) (𝓡 3) ∞ solidMap := by
  have hb : ContMDiff (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (toBase equiv3 : SolidTorus → Circle × ℂ) :=
    contMDiff_toBase equiv3
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x : SolidTorus ↦ ((toBase equiv3 x).1 : ℂ) :=
    contMDiff_coe_sphere.comp (contMDiff_fst.comp hb)
  exact contDiff_revolve.contMDiff.comp
    (h1.prodMk_space (contDiff_shrink.contMDiff.comp (contMDiff_snd.comp hb)))

theorem normalize_of_eq {w : ℂ} {u : Circle} {c : ℝ} (hc : 0 < c) (h : w = (c : ℂ) * u) :
    Gravity.normalize w = u := by
  have h0 : w ≠ 0 := by
    rw [h]
    exact mul_ne_zero (ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero u)
  refine Circle.ext ((coe_normalize h0).trans ?_)
  rw [h, norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hc,
    real_smul, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hc.ne', ofReal_one, one_mul]

theorem horizontal_revolve (p : ℂ × ℂ) :
    horizontal (revolve p) = ((2 + p.2.re : ℝ) : ℂ) * p.1 := by
  apply Complex.ext <;> simp [horizontal, revolve]

theorem contDiff_horizontal : ContDiff ℝ ∞ horizontal := by
  have h : horizontal = fun P : E3 ↦ ((P 0 : ℝ) : ℂ) + (P 1 : ℝ) * I := by
    funext P
    apply Complex.ext <;> simp [horizontal]
  rw [h]
  have hp (i : Fin 3) : ContDiff ℝ ∞ fun P : E3 ↦ ((P i : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (hp 0).add ((hp 1).mul contDiff_const)

theorem contDiffAt_meridian {P : E3} (hP : horizontal P ≠ 0) : ContDiffAt ℝ ∞ meridian P := by
  have h : meridian = fun P : E3 ↦ ((‖horizontal P‖ - 2 : ℝ) : ℂ) + (P 2 : ℝ) * I := by
    funext P
    apply Complex.ext <;> simp [meridian]
  rw [h]
  have h1 : ContDiffAt ℝ ∞ (fun P : E3 ↦ ‖horizontal P‖) P :=
    contDiff_horizontal.contDiffAt.norm ℝ hP
  exact (ofRealCLM.contDiff.contDiffAt.comp P (h1.sub contDiffAt_const)).add
    ((ofRealCLM.contDiff.contDiffAt.comp P
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt).mul contDiffAt_const)

/-- The torus of revolution is immersed in `ℝ³`. -/
theorem injective_mfderiv_torusMap (x : Torus) :
    Function.Injective (mfderiv (𝓡 2) (𝓡 3) torusMap x) := by
  have hre (y : Torus) : 0 < 2 + (torusInclusion y).2.re := by
    have := (abs_re_le_norm (torusInclusion y).2).trans_eq (Circle.norm_coe _)
    linarith [(abs_le.1 this).1]
  have hh (y : Torus) : horizontal (torusMap y) ≠ 0 := by
    rw [torusMap, horizontal_revolve]
    exact mul_ne_zero (ofReal_ne_zero.2 (hre y).ne') (Circle.coe_ne_zero _)
  have hm (y : Torus) : meridian (torusMap y) = (torusInclusion y).2 :=
    meridian_revolve (Circle.norm_coe _) (neg_lt_iff_pos_add'.2 (hre y))
  let g : E3 → Torus := fun P ↦ ofBase equiv2 (Gravity.normalize (horizontal P), Gravity.normalize (meridian P))
  have hg : ContMDiffAt (𝓡 3) (𝓡 2) ∞ g (torusMap x) := by
    have h0 : meridian (torusMap x) ≠ 0 := hm x ▸ Circle.coe_ne_zero _
    exact (contMDiff_ofBase equiv2).contMDiffAt.comp _
      (((contMDiffAt_normalize (hh x)).comp _ contDiff_horizontal.contMDiff.contMDiffAt).prodMk
        ((contMDiffAt_normalize h0).comp _ (contDiffAt_meridian (hh x)).contMDiffAt))
  refine injective_mfderiv_of_leftInverse (g := g)
    ((contMDiff_torusMap x).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : Gravity.normalize (horizontal (torusMap y)) = (toBase equiv2 y).1 :=
    normalize_of_eq (hre y) (horizontal_revolve _)
  have h2 : Gravity.normalize (meridian (torusMap y)) = (toBase equiv2 y).2 :=
    normalize_of_eq one_pos ((hm y).trans (by rw [ofReal_one, one_mul]; rfl))
  show ofBase equiv2 (_, _) = y
  rw [h1, h2]
  rfl

/-- The open solid torus is immersed in `ℝ³`. -/
theorem injective_mfderiv_solidMap (q : SolidTorus) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) solidMap q) := by
  have hre (y : SolidTorus) : 0 < 2 + (shrink (toBase equiv3 y).2).re := by
    have := (abs_re_le_norm (shrink (toBase equiv3 y).2)).trans (norm_shrink_lt_one _).le
    linarith [(abs_le.1 this).1]
  have hh (y : SolidTorus) : horizontal (solidMap y) ≠ 0 := by
    rw [solidMap, horizontal_revolve]
    exact mul_ne_zero (ofReal_ne_zero.2 (hre y).ne') (Circle.coe_ne_zero _)
  have hm (y : SolidTorus) : meridian (solidMap y) = shrink (toBase equiv3 y).2 :=
    meridian_revolve (Circle.norm_coe _) (neg_lt_iff_pos_add'.2 (hre y))
  let g : E3 → SolidTorus := fun P ↦
    ofBase equiv3 (Gravity.normalize (horizontal P), stretch (meridian P))
  have hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (solidMap q) := by
    have h0 : ‖meridian (solidMap q)‖ < 1 := hm q ▸ norm_shrink_lt_one _
    exact (contMDiff_ofBase equiv3).contMDiffAt.comp _
      (((contMDiffAt_normalize (hh q)).comp _ contDiff_horizontal.contMDiff.contMDiffAt).prodMk
        ((contDiffAt_stretch h0).contMDiffAt.comp _ (contDiffAt_meridian (hh q)).contMDiffAt))
  refine injective_mfderiv_of_leftInverse (g := g)
    ((contMDiff_solidMap q).mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have h1 : Gravity.normalize (horizontal (solidMap y)) = (toBase equiv3 y).1 :=
    normalize_of_eq (hre y) (horizontal_revolve _)
  show ofBase equiv3 (_, _) = y
  rw [h1, hm, stretch_shrink]
  rfl

/-- On the slice `ε` of the collar the solid torus is the torus of revolution with the smaller
radius `1 / √(1 + ε²)`. -/
theorem solidMap_collar (x : Torus) {ε : ℝ} (hε : 0 < ε) :
    solidMap (collar (x, ε)) =
      revolve ((torusInclusion x).1, (√(1 + ε ^ 2))⁻¹ • (torusInclusion x).2) := by
  have h : shrink ((ε⁻¹ : ℝ) • (torusInclusion x).2) =
      (√(1 + ε ^ 2))⁻¹ • (torusInclusion x).2 := by
    have hn : ‖(torusInclusion x).2‖ = 1 := Circle.norm_coe _
    rw [shrink, smul_smul, norm_smul, hn, mul_one, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs,
      ← mul_inv]
    congr 2
    rw [← Real.sqrt_sq hε.le, ← Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le]
    congr 1
    field_simp
    ring
  exact congrArg (fun z ↦ revolve ((torusInclusion x).1, z)) h

section Slices

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] (F : ChernSimons.Filling S N)

/-- The derivative of a map of a filling along a slice of the collar. -/
theorem mfderiv_collar_apply {f : N → E3} {x : S} {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hf : MDifferentiableAt (𝓡 3) (𝓡 3) f (F.collar (x, ε))) (u : EuclideanSpace ℝ (Fin 2)) :
    mfderiv (𝓡 3) (𝓡 3) f (F.collar (x, ε)) (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε)
      ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) =
      mfderiv (𝓡 2) (𝓡 3) (fun y ↦ f (F.collar (y, ε))) x u := by
  have hc : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.collar (x, ε) :=
    (F.contMDiffOn.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hε⟩)).mdifferentiableAt
      (by simp)
  have hl : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun y : S ↦ (y, ε)) x :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h1 := mfderiv_comp (I' := (𝓡 2).prod 𝓘(ℝ, ℝ)) x (hf.comp (x, ε) hc) hl
  have h2 := mfderiv_comp (x, ε) hf hc
  rw [h2, mfderiv_prod_left] at h1
  exact (congrArg (fun L ↦ L u) h1).symm

end Slices

/-- The slices of the solid torus tend to the torus of revolution with their derivatives. -/
theorem tendsto_mfderiv_slice (x : Torus) (u : EuclideanSpace ℝ (Fin 2)) :
    Filter.Tendsto (fun ε ↦ (mfderiv (𝓡 3) (𝓡 3) solidMap (collar (x, ε))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) collar (x, ε)
        ((u, 0) : EuclideanSpace ℝ (Fin 2) × ℝ)) : E3)) (𝓝[>] 0)
      (𝓝 (mfderiv (𝓡 2) (𝓡 3) torusMap x u)) := by
  let σ (r : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap (r • ContinuousLinearMap.id ℝ ℂ)
  let r (ε : ℝ) : ℝ := (√(1 + ε ^ 2))⁻¹
  let v : ℂ × ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ) torusInclusion x u
  have hr : Continuous r := (Real.continuous_sqrt.comp (by fun_prop)).inv₀ fun ε ↦
    Real.sqrt_ne_zero'.2 (by positivity)
  have hinc := (contMDiff_torusInclusion x).mdifferentiableAt (by simp)
  have hslice (s : ℝ) : mfderiv (𝓡 2) (𝓡 3) (fun y ↦ revolve (σ s (torusInclusion y))) x u =
      fderiv ℝ revolve (σ s (torusInclusion x)) (σ s v) := by
    have h1 : DifferentiableAt ℝ (fun p ↦ revolve (σ s p)) (torusInclusion x) :=
      (contDiff_revolve.differentiable (by simp) _).comp _ (σ s).differentiableAt
    have h2 := mfderiv_comp x h1.mdifferentiableAt hinc
    have h3 : fderiv ℝ (fun p ↦ revolve (σ s p)) (torusInclusion x) =
        (fderiv ℝ revolve (σ s (torusInclusion x))).comp (σ s) := by
      have := fderiv_comp (torusInclusion x) (contDiff_revolve.differentiable (by simp) _)
        (σ s).differentiableAt
      rwa [(σ s).fderiv] at this
    rw [mfderiv_eq_fderiv, h3] at h2
    exact congrArg (fun L ↦ L u) h2
  have hσ (p : ℂ × ℂ) : Continuous fun ε ↦ σ (r ε) p :=
    continuous_const.prodMk (hr.smul continuous_const)
  have hlim := (((contDiff_revolve.continuous_fderiv_apply (by simp)).comp
    ((hσ (torusInclusion x)).prodMk (hσ v))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h0 : r 0 = 1 := by simp [r]
  have hone : (fun y ↦ revolve (σ 1 (torusInclusion y))) = torusMap :=
    funext fun y ↦ congrArg revolve (Prod.ext rfl (one_smul ℝ _))
  have hval : fderiv ℝ revolve (σ (r 0) (torusInclusion x)) (σ (r 0) v) =
      mfderiv (𝓡 2) (𝓡 3) torusMap x u := by
    rw [h0, ← hslice]
    exact congrArg (fun f : Torus → E3 ↦ mfderiv (𝓡 2) (𝓡 3) f x u) hone
  refine (hlim.mono_right (congrArg 𝓝 hval).le).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  refine ((mfderiv_collar_apply unknotFill hε
    ((contMDiff_solidMap _).mdifferentiableAt (by simp)) u).trans ?_).symm
  refine Eq.trans ?_ (hslice (r ε))
  exact congrArg (fun f : Torus → E3 ↦ mfderiv (𝓡 2) (𝓡 3) f x u)
    (funext fun y ↦ solidMap_collar y hε.1)

/-- The derivative of a map from a 3-manifold to `ℝ³`, as an endomorphism of `ℝ³`: the derivative in
the preferred chart at `q`. -/
def endDeriv {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] (F : N → E3) (q : N) :
    E3 →L[ℝ] E3 :=
  mfderiv (𝓡 3) (𝓡 3) F q

/-- The flat metric of `ℝ³` on the solid torus induces the metric of the torus of revolution on its
boundary. -/
theorem exists_inducesMetric :
    ∃ (h : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
        (TangentSpace (𝓡 2) : Torus → Type _))
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ E3
        (TangentSpace (𝓡 3) : SolidTorus → Type _)),
      (∀ q v w, g.inner q v w = ⟪endDeriv solidMap q v, endDeriv solidMap q w⟫) ∧
      EuclideanGravity.InducesMetric unknotFill h g := by
  obtain ⟨h, hh⟩ := Manifold.exists_inducedMetric (β := innerSL ℝ)
    (fun v w ↦ real_inner_comm w v) (fun v hv ↦ real_inner_self_pos.2 hv) contMDiff_torusMap
    injective_mfderiv_torusMap
  obtain ⟨g, hg⟩ := Manifold.exists_inducedMetric (β := innerSL ℝ)
    (fun v w ↦ real_inner_comm w v) (fun v hv ↦ real_inner_self_pos.2 hv) contMDiff_solidMap
    injective_mfderiv_solidMap
  refine ⟨h, g, hg, fun x u v ↦ ?_⟩
  refine Filter.Tendsto.congr (fun ε ↦ (hg _ _ _).symm)
    (Filter.Tendsto.mono_right ?_ (congrArg 𝓝 (hh x u v).symm).le)
  exact Filter.Tendsto.inner (𝕜 := ℝ) (E := E3) (tendsto_mfderiv_slice x u)
    (tendsto_mfderiv_slice x v)

end ComplementaryLemmas.SolidTorusFilling
