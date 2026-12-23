/-
A torus in the 4-ball with two framings that no isotopy joins.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.Kirby.ProjectivePlane
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# Framings of a torus

The torus of the pairs of complex numbers of absolute value `1/2` lies in a sphere of `ℝ⁴ = ℂ²`.  It
is given by two real equations, and a field along it is nowhere tangent where it changes them.

Curves of the torus that are pushed inwards contract in the complement of the torus.  So the changes
of the equations along the inward framing do not wind round zero on any curve, and this remains true
after an isotopy and a homotopy of framings.  Along a framing that turns once they do wind round.

## Main results

* `Lasagna.FramedTorus.exists_diagram`: fields that change the equations are framings.
* `Lasagna.FramedTorus.exists_not_isIsotopicRel`: the two framings are not isotopic.
-/

open scoped Manifold ContDiff
open Metric Set Module

noncomputable section

namespace Lasagna.FramedTorus

/-- The torus of the pairs of complex numbers of absolute value `1/2`. -/
def torus : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | x 0 ^ 2 + x 1 ^ 2 = 1 / 4 ∧ x 2 ^ 2 + x 3 ^ 2 = 1 / 4}

/-- The two equations of the torus, as the parts of a complex number. -/
def equation (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨x 0 ^ 2 + x 1 ^ 2 - 1 / 4, x 2 ^ 2 + x 3 ^ 2 - 1 / 4⟩

/-- The derivative of the equations at `x` in the direction `h`. -/
def slope (x h : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨2 * (x 0 * h 0 + x 1 * h 1), 2 * (x 2 * h 2 + x 3 * h 3)⟩

theorem equation_eq_zero_iff {x : EuclideanSpace ℝ (Fin 4)} : equation x = 0 ↔ x ∈ torus := by
  simp [equation, torus, Complex.ext_iff, sub_eq_zero]

theorem norm_sq_of_mem {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ torus) : ‖x‖ ^ 2 = 1 / 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  linear_combination hx.1 + hx.2

theorem contDiff_equation : ContDiff ℝ ∞ equation := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((((h 0).pow 2).add ((h 1).pow 2)).sub contDiff_const).prodMk
      ((((h 2).pow 2).add ((h 3).pow 2)).sub contDiff_const))

theorem fderiv_equation (x h : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ equation x h = slope x h := by
  have hp : ∀ i : Fin 4, HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => x i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) x := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have := Complex.equivRealProdCLM.symm.hasFDerivAt.comp x
    (((((hp 0).pow 2).add ((hp 1).pow 2)).sub_const (1 / 4)).prodMk
      ((((hp 2).pow 2).add ((hp 3).pow 2)).sub_const (1 / 4)))
  rw [show fderiv ℝ equation x = _ from this.fderiv]
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg Complex.equivRealProdCLM.symm (show _ =
    ((2 * (x 0 * h 0 + x 1 * h 1), 2 * (x 2 * h 2 + x 3 * h 3)) : ℝ × ℝ) from
      Prod.ext (by simp; ring) (by simp; ring))

theorem continuous_slope : Continuous fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
    slope p.1 p.2 := by
  have h : ∀ i : Fin 4, Continuous fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have h1 := fun i => (h i).comp (continuous_fst (Y := EuclideanSpace ℝ (Fin 4)))
  have h2 := fun i => (h i).comp (continuous_snd (X := EuclideanSpace ℝ (Fin 4)))
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul (((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1)))).prodMk
      (continuous_const.mul (((h1 2).mul (h2 2)).add ((h1 3).mul (h2 3)))))

/-- The parametrisation of the torus by two circles. -/
def point (q : Circle × Circle) : EuclideanSpace ℝ (Fin 4) :=
  (1 / 2 : ℝ) • Kirby.toR4 (q.1, q.2)

theorem range_point : range point = torus := by
  have hc : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 → ∃ a : Circle, (a : ℂ) = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 ((sq_eq_sq₀ (norm_nonneg _) one_pos.le).1
      (by rw [Complex.sq_norm, Complex.normSq_apply]; linear_combination hz))⟩, rfl⟩
  ext x
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    have ha := a.normSq_coe
    have hb := b.normSq_coe
    rw [Complex.normSq_apply] at ha hb
    constructor <;> simp [point, Kirby.toR4_apply] <;> linarith
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := hc ⟨2 * x 0, 2 * x 1⟩ (by linear_combination 4 * h1)
    obtain ⟨b, hb⟩ := hc ⟨2 * x 2, 2 * x 3⟩ (by linear_combination 4 * h2)
    refine ⟨(a, b), ?_⟩
    ext i
    fin_cases i <;> simp [point, Kirby.toR4_apply, ha, hb]

theorem injective_point : Function.Injective point := fun q q' h => by
  have h1 := Kirby.toR4.injective (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))

theorem contMDiff_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun a : Circle => (a : ℂ) :=
  have := finrank_real_complex_fact'
  contMDiff_coe_sphere (E := ℂ)

theorem contMDiff_point : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 4) ∞ point :=
  ((contDiff_const_smul _).comp Kirby.toR4.contDiff).contMDiff.comp
    ((contMDiff_coe.comp contMDiff_fst).prodMk_space (contMDiff_coe.comp contMDiff_snd))

theorem injective_mfderiv_point (q : Circle × Circle) :
    Function.Injective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 4) point q) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have key (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ) :
      mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) (A ∘ point) q w = 0 := by
    rw [mfderiv_comp q A.differentiableAt.mdifferentiableAt
      (contMDiff_point.mdifferentiableAt (by simp))]
    exact (congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) A (point q)) hw).trans (map_zero _)
  let C := (2 : ℝ) • Kirby.toR4.symm.toContinuousLinearMap
  have h1 : (.fst ℝ ℂ ℂ ∘L C) ∘ point = (fun a : Circle => (a : ℂ)) ∘ Prod.fst := by
    funext q
    simp [C, point]
  have h2 : (.snd ℝ ℂ ℂ ∘L C) ∘ point = (fun a : Circle => (a : ℂ)) ∘ Prod.snd := by
    funext q
    simp [C, point]
  have k1 := key (.fst ℝ ℂ ℂ ∘L C)
  have k2 := key (.snd ℝ ℂ ℂ ∘L C)
  rw [h1, mfderiv_comp q (contMDiff_coe.mdifferentiableAt (by simp)) mdifferentiableAt_fst,
    mfderiv_fst] at k1
  rw [h2, mfderiv_comp q (contMDiff_coe.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
    mfderiv_snd] at k2
  exact Prod.ext (HigherBord.injective_mfderiv_circle_coe q.1 (k1.trans (map_zero _).symm))
    (HigherBord.injective_mfderiv_circle_coe q.2 (k2.trans (map_zero _).symm))

/-- The torus charted over the half-plane, as a subset of the 4-space. -/
def embed (s : Manifold.TorusOverHalfSpace) : EuclideanSpace ℝ (Fin 4) :=
  point (Manifold.TorusOverHalfSpace.ofProd.symm s)

theorem range_embed : range embed = torus :=
  (Manifold.TorusOverHalfSpace.ofProd.symm.surjective.range_comp point).trans range_point

theorem contMDiff_embed : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ embed :=
  contMDiff_point.comp Manifold.TorusOverHalfSpace.ofProd.symm.contMDiff

theorem injective_mfderiv_embed (s : Manifold.TorusOverHalfSpace) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) embed s) := by
  have h := mfderiv_comp s (contMDiff_point.mdifferentiableAt (by simp))
    (Manifold.TorusOverHalfSpace.ofProd.symm.contMDiff.mdifferentiableAt (by simp) (x := s))
  rw [show embed = point ∘ Manifold.TorusOverHalfSpace.ofProd.symm from rfl, h]
  exact (injective_mfderiv_point _).comp
    (Manifold.TorusOverHalfSpace.ofProd.symm.mfderivToContinuousLinearEquiv (by simp) s).injective

theorem slope_mfderiv_embed (s : Manifold.TorusOverHalfSpace) (w : TangentSpace (𝓡∂ 2) s) :
    slope (embed s) (mfderiv (𝓡∂ 2) (𝓡 4) embed s w) = 0 := by
  have h0 : equation ∘ embed = fun _ => 0 :=
    funext fun s => equation_eq_zero_iff.2 (range_embed.subset ⟨s, rfl⟩)
  have h1 := mfderiv_comp s
    (contDiff_equation.contMDiff.mdifferentiableAt (by simp) (x := embed s))
    (contMDiff_embed.mdifferentiableAt (by simp))
  rw [h0, mfderiv_const, mfderiv_eq_fderiv] at h1
  exact (fderiv_equation _ _).symm.trans (DFunLike.congr_fun h1 w).symm

/-- The positively oriented bases of the tangent planes of the torus. -/
def frames : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  {p | ∃ (s : Manifold.TorusOverHalfSpace) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
      (Manifold.TorusOverHalfSpace.orientation.toFun s) ∧
    p = (⟨embed s, mfderiv (𝓡∂ 2) (𝓡 4) embed s (b 0)⟩,
      ⟨embed s, mfderiv (𝓡∂ 2) (𝓡 4) embed s (b 1)⟩)}

/-- A smooth field that is nowhere tangent to the torus is a framing. -/
theorem exists_diagram {v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hv : ContDiff ℝ ∞ v) (h : ∀ x ∈ torus, slope x (v x) ≠ 0) :
    ∃ D : Diagram (Fin.elim0 : Fin 0 → SphereLink) SphereLink.empty,
      D.surface.carrier = torus ∧ D.surface.frames = frames ∧
      D.surface.normal = (fun x => ⟨x, v x⟩) '' torus := by
  have hs : Disjoint torus (range Ball.standard.sphereMap) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p, rfl⟩
    have h1 := norm_sq_of_mem hx
    rw [show Ball.standard.sphereMap p = (p : EuclideanSpace ℝ (Fin 4)) from rfl,
      norm_eq_of_mem_sphere] at h1
    norm_num at h1
  refine ⟨⟨Fin.elim0, ⟨torus, ∅, frames, (fun x => ⟨x, v x⟩) '' torus,
    Manifold.TorusOverHalfSpace, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Manifold.TorusOverHalfSpace.orientation, embed, fun s => ⟨embed s, v (embed s)⟩,
    contMDiff_embed, injective_point.comp Manifold.TorusOverHalfSpace.ofProd.symm.injective,
    injective_mfderiv_embed, ?_, fun _ => rfl, fun s w hw => ?_, range_embed.symm, ?_, rfl, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun x hx => ?_,
    ⟨?_, fun _ hv => hv.elim, ?_⟩, ?_⟩, rfl, rfl, rfl⟩
  · intro s
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨contMDiff_embed s, ((hv.contMDiff.comp contMDiff_embed) s).congr_of_eventuallyEq
      (.of_forall fun x => by simp)⟩
  · have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hw).2
    exact h _ (range_embed.subset ⟨s, rfl⟩) ((congrArg (slope (embed s)) h2).trans
      (slope_mfderiv_embed s w))
  · simp [Manifold.TorusOverHalfSpace.boundary_eq_empty]
  · rw [← range_embed, ← range_comp]
    rfl
  · have h1 := norm_sq_of_mem hx
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg x]
  · simp [hs.inter_eq]
  · simp [OrientedFramedLink.empty]
  · simp

/-- A plane of vectors in which the equations of the torus do not change contains them all. -/
theorem mem_span_of_slope_eq_zero {x h : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ torus)
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (hA : Function.Injective A)
    (hs : ∀ w, slope x (A w) = 0) (b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h0 : slope x h = 0) :
    h ∈ Submodule.span ℝ ({A (b 0), A (b 1)} : Set (EuclideanSpace ℝ (Fin 4))) := by
  let B := (fderiv ℝ equation x).toLinearMap
  have hB : ∀ v, B v = slope x v := fderiv_equation x
  have hr : B.range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨!₂[2 * c.re * x 0, 2 * c.re * x 1, 2 * c.im * x 2,
      2 * c.im * x 3], (hB _).trans (Complex.ext ?_ ?_)⟩
    · simp [slope]
      linear_combination 4 * c.re * hx.1
    · simp [slope]
      linear_combination 4 * c.im * hx.2
  have hk : A.toLinearMap.range = B.ker := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact (hB _).trans (hs w)
    · have h1 := B.finrank_range_add_finrank_ker
      rw [hr, finrank_top, Complex.finrank_real_complex, finrank_euclideanSpace_fin] at h1
      rw [LinearMap.finrank_range_of_inj hA, finrank_euclideanSpace_fin]
      omega
  obtain ⟨w, rfl⟩ : h ∈ A.toLinearMap.range := hk ▸ ((hB h).trans h0 : B h = 0)
  rw [← b.sum_repr w, Fin.sum_univ_two]
  exact Submodule.mem_span_pair.2 ⟨b.repr w 0, b.repr w 1, by simp⟩

/-- At each point of the torus some positive basis spans the vectors in which the equations of the
torus do not change. -/
theorem exists_mem_frames {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ torus) :
    ∃ p ∈ frames, p.1.proj = x ∧ ∀ h : EuclideanSpace ℝ (Fin 4), slope x h = 0 →
      h ∈ Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4))) := by
  obtain ⟨s, rfl⟩ := range_embed.symm.subset hx
  have hr := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  let o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) := _root_.Orientation.reindex ℝ _
    (finCongr hr) (Manifold.TorusOverHalfSpace.orientation.toFun s)
  exact ⟨_, ⟨s, o.someBasis hr.symm, o.someBasis_orientation hr.symm, rfl⟩, rfl, fun h h0 =>
    mem_span_of_slope_eq_zero hx _ (injective_mfderiv_embed s) (slope_mfderiv_embed s) _ h0⟩

/-- A framing that turns once along the first circle of the torus. -/
def turning (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[4 * x 0 * x 0, 4 * x 0 * x 1, 4 * x 1 * x 2, 4 * x 1 * x 3]

theorem contDiff_turning : ContDiff ℝ ∞ turning := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 4) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp only [turning]
  · exact (contDiff_const.mul (h 0)).mul (h 0)
  · exact (contDiff_const.mul (h 0)).mul (h 1)
  · exact (contDiff_const.mul (h 1)).mul (h 2)
  · exact (contDiff_const.mul (h 1)).mul (h 3)

theorem slope_turning {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ torus) :
    slope x (turning x) = ⟨2 * x 0, 2 * x 1⟩ := by
  apply Complex.ext <;> simp [slope, turning]
  · linear_combination 4 * x 0 * hx.1
  · linear_combination 4 * x 1 * hx.2

theorem slope_neg {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ torus) :
    slope x (-x) = ⟨-(1 / 2), -(1 / 2)⟩ := by
  apply Complex.ext <;> simp [slope]
  · linear_combination -2 * hx.1
  · linear_combination -2 * hx.2

/-- Pushed inwards, the curves of the torus contract in the complement: the equations do not wind
round their images under a diffeomorphism that carries the torus to itself. -/
theorem nullhomotopic_of_inward {f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}
    (hf : ContDiff ℝ ∞ f) (hft : ∀ x, f x ∈ torus ↔ x ∈ torus) {S : Type*} [TopologicalSpace S]
    {c : S → EuclideanSpace ℝ (Fin 4)} (hc : Continuous c) (hct : ∀ a, c a ∈ torus)
    (L : C(S, ({0}ᶜ : Set ℂ)))
    (hL : ∀ a, (L a : ℂ) = slope (f (c a)) (fderiv ℝ f (c a) (-c a))) : L.Nullhomotopic := by
  let ψ := equation ∘ f
  have hψ : ContDiff ℝ ∞ ψ := contDiff_equation.comp hf
  have hψ0 : ∀ x, ψ x = 0 ↔ x ∈ torus := fun x => equation_eq_zero_iff.trans (hft x)
  let g : ℝ × S → ℝ → ℂ := fun p σ => fderiv ℝ ψ ((1 - σ * p.1) • c p.2) (-c p.2)
  let Φ : ℝ × S → ℂ := fun p => ∫ σ in (0 : ℝ)..1, g p σ
  have hg : Continuous fun p : (ℝ × S) × ℝ => g p.1 p.2 :=
    ((hψ.continuous_fderiv (by simp)).comp ((continuous_const.sub
      (continuous_snd.mul continuous_fst.fst)).smul (hc.comp continuous_fst.snd))).clm_apply
        (hc.comp continuous_fst.snd).neg
  have hΦ : Continuous Φ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  have key : ∀ s a, ψ ((1 - s) • c a) = s • Φ (s, a) := fun s a => by
    have hd : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => ψ ((1 - σ * s) • c a)) (s • g (s, a) σ) σ := by
      intro σ
      have h1 : HasDerivAt (fun σ : ℝ => (1 - σ * s) • c a) (s • -c a) σ := by
        simpa using (((hasDerivAt_id σ).mul_const s).const_sub 1).smul_const (c a)
      have h2 := (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt σ h1
      rwa [map_smul] at h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun σ _ => hd σ) ?_
    · rw [intervalIntegral.integral_smul] at h3
      simpa [(hψ0 _).2 (hct a)] using h3.symm
    · exact ((hg.comp (Continuous.prodMk_right (s, a))).const_smul s).intervalIntegrable 0 1
  have h0 : ∀ a, Φ (0, a) = L a := fun a => by
    have h1 := fderiv_comp (c a) (contDiff_equation.differentiable (by simp) (f (c a)))
      (hf.differentiable (by simp) (c a))
    simp only [Φ, g, mul_zero, sub_zero, one_smul, intervalIntegral.integral_const, hL]
    rw [h1, ContinuousLinearMap.comp_apply, fderiv_equation]
  have h1 : ∀ a, Φ (1, a) = ψ 0 := fun a => by simpa using (key 1 a).symm
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a, Φ (s, a) ≠ 0 := by
    intro s hs a h
    obtain rfl | hs0 := hs.1.eq_or_lt
    · exact (L a).2 ((h0 a).symm.trans h)
    · have h2 := norm_sq_of_mem ((hψ0 _).1 ((key s a).trans (by rw [h, smul_zero])))
      rw [norm_smul, mul_pow, norm_sq_of_mem (hct a), Real.norm_eq_abs, sq_abs] at h2
      nlinarith [hs.2]
  have h2 : ψ 0 ∈ ({0}ᶜ : Set ℂ) := fun h => by
    have := norm_sq_of_mem ((hψ0 0).1 h)
    norm_num at this
  exact ⟨⟨ψ 0, h2⟩, ⟨
    { toFun := fun p => ⟨Φ (p.1, p.2), hne _ p.1.2 _⟩
      continuous_toFun := (hΦ.comp (by fun_prop)).subtype_mk _
      map_zero_left := fun a => Subtype.ext (h0 a)
      map_one_left := fun a => Subtype.ext (h1 a) }⟩⟩

/-- **The framing matters.**  The torus with the framing that points inwards is not isotopic to the
same torus with a framing that turns once along a circle. -/
theorem exists_not_isIsotopicRel :
    ∃ (T : SphereLink) (D D' : Diagram (Fin.elim0 : Fin 0 → SphereLink) T), T.carrier = ∅ ∧
      D'.surface.carrier = D.surface.carrier ∧ D'.surface.frames = D.surface.frames ∧
        ¬ D.IsIsotopicRel D' := by
  obtain ⟨D, hD, hf, hn⟩ := exists_diagram (v := fun x => -x) contDiff_neg fun x hx => by
    simp [slope_neg hx, Complex.ext_iff]
  obtain ⟨D', hD', hf', hn'⟩ := exists_diagram contDiff_turning fun x hx h => by
    rw [slope_turning hx] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have := hx.1
    norm_num [h1, h2] at this
  refine ⟨_, D, D', OrientedFramedLink.carrier_empty, hD'.trans hD.symm, hf'.trans hf.symm, ?_⟩
  rintro ⟨-, F, H, -, -, -, hc, -, hH, htan, -, h0, h1⟩
  rw [hD, hD'] at hc
  rw [hn, hD'] at h0
  rw [hn', hD'] at h1
  rw [hD'] at hH
  rw [hf'] at htan
  have hF : ContDiff ℝ ∞ (F 1) := contMDiff_iff_contDiff.1 (F 1).contMDiff
  have hFt : ∀ x, F 1 x ∈ torus ↔ x ∈ torus := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, e⟩ := hc.symm.subset h
      exact (F 1).injective e ▸ hy, fun h => hc.subset (mem_image_of_mem _ h)⟩
  -- a circle of the torus and its values
  let e : sphere (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 4) := fun a =>
    !₂[(a : ℂ).re / 2, (a : ℂ).im / 2, 1 / 2, 0]
  have he : Continuous e := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have het : ∀ a, e a ∈ torus := fun a => by
    have h := congrArg (· ^ 2) (norm_eq_of_mem_sphere a)
    simp only [Complex.sq_norm, Complex.normSq_apply] at h
    constructor <;> simp [e]
    · linear_combination h / 4
    · norm_num
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ torus, slope x (H t x) ≠ 0 := fun t ht x hx h => by
    obtain ⟨p, hp, rfl, hs⟩ := exists_mem_frames hx
    exact htan t ht p hp (hs _ h)
  have hH1 : ∀ x ∈ torus, H 1 x = turning x := fun x hx => by
    obtain ⟨y, -, hy⟩ := h1.subset (mem_image_of_mem _ hx)
    obtain rfl : y = x := congrArg Bundle.TotalSpace.proj hy
    exact eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hy).2
  have hH0 : ∀ x ∈ torus, H 0 (F 1 x) = fderiv ℝ (F 1) x (-x) := fun x hx => by
    obtain ⟨y, -, hy⟩ := h0.subset (mem_image_of_mem _ (mem_image_of_mem _ hx))
    obtain rfl : y = F 1 x := congrArg Bundle.TotalSpace.proj hy
    refine (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hy).2).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  let K : C(unitInterval × sphere (0 : ℂ) 1, ({0}ᶜ : Set ℂ)) :=
    ⟨fun p => ⟨slope (e p.2) (H p.1 (e p.2)), hne _ p.1.2 _ (het _)⟩,
      (continuous_slope.comp ((he.comp continuous_snd).prodMk (hH.comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk (he.comp continuous_snd))
        fun p => ⟨p.1.2, het _⟩))).subtype_mk _⟩
  have hK := nullhomotopic_of_inward hF hFt ((F 1).symm.continuous.comp he)
    (fun a => (hFt _).1 (by simpa using het a)) (K.comp ⟨fun a => (0, a), by fun_prop⟩) fun a => by
      have h := hH0 ((F 1).symm (e a)) ((hFt _).1 (by simpa using het a))
      rw [Diffeomorph.apply_symm_apply] at h
      simp [K, h]
  obtain ⟨y, hy⟩ := hK
  refine Brouwer.not_nullhomotopic_sphereToComplZero (E := ℂ) ⟨y, .trans (.symm ⟨
    { toContinuousMap := K
      map_zero_left := fun a => rfl
      map_one_left := fun a => Subtype.ext ?_ }⟩) hy⟩
  refine (congrArg (slope (e a)) (hH1 _ (het a))).trans ((slope_turning (het a)).trans ?_)
  apply Complex.ext <;> simp [e, Brouwer.sphereToComplZero] <;> ring

end Lasagna.FramedTorus

end
