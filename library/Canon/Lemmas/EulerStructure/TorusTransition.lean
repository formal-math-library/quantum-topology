/-
Two parametrisations of a torus give homotopic coordinate fields.
-/
import Canon.Lemmas.EulerStructure.Transverse
import Canon.Lemmas.Manifold.TangentSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The coordinate fields of two parametrisations of a torus

A parametrisation of a torus in a manifold `M` is a `C¹` map `c : ℝ × ℝ → M` with injective
differential with `c p = c q` exactly when `q - p ∈ ℤ × ℤ`.  It carries the coordinate field
`dc (1, 0)`, whose flow lines are the circles `x ↦ c (x, y)`.

* `SmoothEulerStructure.exists_homotopy_torus_coordinateFields`: if two parametrisations have
  the same image, their coordinate fields are homotopic through fields without zeros tangent to
  the image.

The change of parameters lifts to an injective `C¹` map `F` of the plane with
`F (p + k) - F p` constant.  The secants `(F (p + h e) - F p) / h` join `∂F/∂x`, at `h = 0`, to
the constant `F e - F 0`, at `h = 1`, without vanishing; and the nonzero constants are connected.
-/

open scoped Manifold Topology
open Set Filter

noncomputable section

namespace SmoothEulerStructure

/-- The projection of the plane onto the torus `ℝ / ℤ × ℝ / ℤ`. -/
def torusProj : ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
  Prod.map (fun x : ℝ => (x : AddCircle (1 : ℝ))) fun x : ℝ => (x : AddCircle (1 : ℝ))

/-- Two points of the plane have the same projection exactly when they differ by a vector with
integer coordinates. -/
theorem torusProj_eq_iff (p q : ℝ × ℝ) :
    torusProj p = torusProj q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)) := by
  have h : ∀ x y : ℝ, (x : AddCircle (1 : ℝ)) = y ↔ ∃ n : ℤ, y = x + n := by
    intro x y
    rw [eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    constructor <;> rintro ⟨n, hn⟩ <;> refine ⟨n, ?_⟩
    · simp only [zsmul_eq_mul, mul_one] at hn
      linarith
    · simp only [zsmul_eq_mul, mul_one]
      linarith
  constructor
  · intro he
    obtain ⟨n, hn⟩ := (h p.1 q.1).1 (congrArg Prod.fst he)
    obtain ⟨m, hm⟩ := (h p.2 q.2).1 (congrArg Prod.snd he)
    exact ⟨(n, m), Prod.ext hn hm⟩
  · rintro ⟨⟨n, m⟩, rfl⟩
    exact Prod.ext ((h _ _).2 ⟨n, rfl⟩) ((h _ _).2 ⟨m, rfl⟩)

/-- The projection of the plane onto the torus is an open quotient map. -/
theorem isOpenQuotientMap_torusProj : IsOpenQuotientMap torusProj :=
  QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk

section Lift

variable {X : Type*} [TopologicalSpace X] {c c' : ℝ × ℝ → X}

/-- A continuous map of the plane whose fibres are the cosets of `ℤ × ℤ` gives a homeomorphism
of the torus with its image, when the target is Hausdorff. -/
theorem exists_homeomorph_range [T2Space X] (hc : Continuous c)
    (heq : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ))) :
    ∃ h : (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ≃ₜ range c,
      ∀ p, (h (torusProj p) : X) = c p := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let f : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) → range c := fun t =>
    ⟨c (Function.surjInv isOpenQuotientMap_torusProj.surjective t), mem_range_self _⟩
  have hf : ∀ p, (f (torusProj p) : X) = c p := fun p =>
    (heq _ _).2 ((torusProj_eq_iff _ _).1
      (Function.surjInv_eq isOpenQuotientMap_torusProj.surjective (torusProj p)))
  have hcont : Continuous f := by
    rw [← isOpenQuotientMap_torusProj.continuous_comp_iff, continuous_induced_rng]
    exact hc.congr fun p => (hf p).symm
  have hbij : Function.Bijective f := by
    refine ⟨fun s t h => ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := isOpenQuotientMap_torusProj.surjective s
      obtain ⟨q, rfl⟩ := isOpenQuotientMap_torusProj.surjective t
      have h' := congrArg Subtype.val h
      rw [hf, hf, heq, ← torusProj_eq_iff] at h'
      exact h'
    · rintro ⟨_, p, rfl⟩
      exact ⟨torusProj p, Subtype.ext (hf p)⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hf⟩

/-- A continuous map of the plane into the image of a torus parametrisation lifts through it,
with any admissible value at one point. -/
theorem exists_lift_torus [T2Space X] (hc' : Continuous c')
    (heq' : ∀ p q, c' p = c' q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (hc : Continuous c) (hsub : ∀ p, c p ∈ range c') (q₀ : ℝ × ℝ) (hq₀ : c' q₀ = c 0) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, Continuous F ∧ F 0 = q₀ ∧ ∀ p, c' (F p) = c p := by
  obtain ⟨h, hh⟩ := exists_homeomorph_range hc' heq'
  let g : ℝ × ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := fun p => h.symm ⟨c p, hsub p⟩
  have hg : Continuous g := h.symm.continuous.comp (hc.subtype_mk _)
  have hg0 : torusProj q₀ = g 0 := by
    apply h.injective
    rw [h.apply_symm_apply]
    exact Subtype.ext ((hh q₀).trans hq₀)
  obtain ⟨F₁, ⟨h10, h11⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 :
      ℝ)).existsUnique_continuousMap_lifts
    ⟨fun p => (g p).1, continuous_fst.comp hg⟩ 0 q₀.1 (congrArg Prod.fst hg0)
  obtain ⟨F₂, ⟨h20, h21⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 :
      ℝ)).existsUnique_continuousMap_lifts
    ⟨fun p => (g p).2, continuous_snd.comp hg⟩ 0 q₀.2 (congrArg Prod.snd hg0)
  refine ⟨fun p => (F₁ p, F₂ p), F₁.continuous.prodMk F₂.continuous, Prod.ext h10 h20,
    fun p => ?_⟩
  have he : torusProj (F₁ p, F₂ p) = g p := Prod.ext (congrFun h11 p) (congrFun h21 p)
  rw [← hh, he, h.apply_symm_apply]

omit [TopologicalSpace X] in
/-- Two lifts of the same map through a torus parametrisation which agree at one point are
equal. -/
theorem lift_torus_unique
    (heq' : ∀ p q, c' p = c' q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {F G : Y → ℝ × ℝ} (hF : Continuous F)
    (hG : Continuous G) (he : ∀ y, c' (F y) = c' (G y)) {y₀ : Y} (h₀ : F y₀ = G y₀) : F = G := by
  have key : ∀ y, torusProj (F y) = torusProj (G y) := fun y => by
    rw [torusProj_eq_iff, ← heq']
    exact he y
  have h1 := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (continuous_fst.comp hF)
    (continuous_fst.comp hG) (funext fun y => congrArg Prod.fst (key y)) y₀
    (congrArg Prod.fst h₀)
  have h2 := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq (continuous_snd.comp hF)
    (continuous_snd.comp hG) (funext fun y => congrArg Prod.snd (key y)) y₀
    (congrArg Prod.snd h₀)
  exact funext fun y => Prod.ext (congrFun h1 y) (congrFun h2 y)

omit [TopologicalSpace X] in
/-- A lift of one torus parametrisation through another with the same image moves by a constant
with integer coordinates under each integral translation. -/
theorem lift_torus_add_int
    (heq : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (heq' : ∀ p q, c' p = c' q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F) (hcF : ∀ p, c' (F p) = c p) (k : ℤ × ℤ) :
    ∃ j : ℤ × ℤ, ∀ p, F (p + ((k.1 : ℝ), (k.2 : ℝ))) = F p + ((j.1 : ℝ), (j.2 : ℝ)) := by
  have h0 : c' (F 0) = c' (F ((k.1 : ℝ), (k.2 : ℝ))) := by
    rw [hcF, hcF]
    exact (heq _ _).2 ⟨k, (zero_add _).symm⟩
  obtain ⟨j, hj⟩ := (heq' _ _).1 h0
  refine ⟨j, congrFun (lift_torus_unique heq' (hF.comp (continuous_add_const _))
    (hF.add continuous_const) (fun p => ?_) (y₀ := 0) ?_)⟩
  · show c' (F (p + ((k.1 : ℝ), (k.2 : ℝ)))) = c' (F p + ((j.1 : ℝ), (j.2 : ℝ)))
    rw [hcF, ← (heq p _).2 ⟨k, rfl⟩, ← hcF]
    exact (heq' _ _).2 ⟨j, rfl⟩
  · show F (0 + ((k.1 : ℝ), (k.2 : ℝ))) = F 0 + ((j.1 : ℝ), (j.2 : ℝ))
    rw [zero_add, hj]

/-- A lift of one torus parametrisation through another with the same image is injective. -/
theorem lift_torus_injective [T2Space X] (hc : Continuous c)
    (heq : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (hc' : Continuous c') (hr : range c = range c') {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F)
    (hcF : ∀ p, c' (F p) = c p) : Function.Injective F := by
  obtain ⟨p₀, hp₀⟩ : c' 0 ∈ range c := hr ▸ mem_range_self 0
  obtain ⟨G, hG, -, hcG⟩ :=
    exists_lift_torus hc heq hc' (fun p => hr ▸ mem_range_self p) p₀ hp₀
  have h0 : c 0 = c (G (F 0)) := by rw [hcG, hcF]
  obtain ⟨j, hj⟩ := (heq _ _).1 h0
  have key := lift_torus_unique heq (hG.comp hF)
    (continuous_id.add (continuous_const (y := ((j.1 : ℝ), (j.2 : ℝ))))) (y₀ := 0)
    (fun p => by
      show c (G (F p)) = c (p + ((j.1 : ℝ), (j.2 : ℝ)))
      rw [hcG, hcF]
      exact (heq _ _).2 ⟨j, rfl⟩) hj
  intro p q h
  have hp := congrFun key p
  have hq := congrFun key q
  simp only [Function.comp_apply] at hp hq
  rw [h, hq] at hp
  exact (add_right_cancel hp).symm

end Lift

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {c c' : ℝ × ℝ → M}

omit [IsManifold I 1 M] in
/-- The differential of a periodic map is periodic. -/
theorem mfderiv_add_eq_of_periodic {a : ℝ × ℝ} (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c)
    (ha : ∀ p, c (p + a) = c p) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I c (p + a) : ℝ × ℝ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p := by
  have h1 : (fun q => c (q + a)) = c := funext ha
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => q + a) p =
      ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id p).add_const a |>.fderiv
  have h3 := mfderiv_comp (f := fun q => q + a) (g := c) p
    ((hc.contMDiffAt).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))
  rw [h2, Function.comp_def, h1] at h3
  exact (ContinuousLinearMap.ext fun v => congrArg (fun L => L v) h3).symm

/-- A continuous lift of a `C¹` map through a `C¹` immersion of the plane is `C¹`: near each
point it is the inverse of a left inverse of the immersion, read in a chart, after the map. -/
theorem contDiff_lift [FiniteDimensional ℝ E] (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c)
    (hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c')
    (hinj' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c' p))
    {F : ℝ × ℝ → ℝ × ℝ} (hF : Continuous F) (hcF : ∀ p, c' (F p) = c p) :
    ContDiff ℝ 1 F := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  set q₀ := F s₀
  let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I c' q₀
  have hD : HasFDerivAt (fun q => extChartAt I (c' q₀) (c' q)) D q₀ :=
    hasFDerivAt_extChartAt_comp ((hc' q₀).mdifferentiableAt one_ne_zero)
  obtain ⟨L, hL⟩ := (D : ℝ × ℝ →ₗ[ℝ] E).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hinj' q₀))
  let L' : E →L[ℝ] ℝ × ℝ := L.toContinuousLinearMap
  have hg : ContDiffAt ℝ 1 (fun q => L' (extChartAt I (c' q₀) (c' q))) q₀ := by
    refine L'.contDiff.contDiffAt.comp q₀ ?_
    simpa [Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using
      (contMDiffAt_iff.1 (hc' q₀)).2
  have hg' : HasFDerivAt (fun q => L' (extChartAt I (c' q₀) (c' q)))
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : ℝ × ℝ →L[ℝ] ℝ × ℝ) q₀ :=
    (L'.hasFDerivAt.comp q₀ hD).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  have hk : ContDiffAt ℝ 1 (fun s => L' (extChartAt I (c' q₀) (c s))) s₀ := by
    refine L'.contDiff.contDiffAt.comp s₀ ?_
    have h1 := (contMDiffAt_iff_of_mem_source (x := s₀) (y := c' q₀) (x' := s₀)
      (by simp) (by simp [q₀, hcF])).1 (hc s₀)
    simpa [Function.comp_def, chartAt_self_eq, contDiffWithinAt_univ] using h1.2
  have hval : L' (extChartAt I (c' q₀) (c s₀)) = L' (extChartAt I (c' q₀) (c' q₀)) := by
    rw [← hcF s₀]
  have hinv := hg.to_localInverse hg' one_ne_zero
  rw [← hval] at hinv
  refine (hinv.comp s₀ hk).congr_of_eventuallyEq ?_
  have hev := (hg.hasStrictFDerivAt' hg' one_ne_zero).eventually_left_inverse
  filter_upwards [hF.continuousAt.eventually hev] with s hs
  show F s = hg.localInverse hg' one_ne_zero (L' (extChartAt I (c' q₀) (c s)))
  rw [← hcF s]
  exact hs.symm

/-- **Coordinate fields of parametrisations of one torus are homotopic.**  If two `C¹`
parametrisations of a torus in a Hausdorff manifold have the same image, there is a family
`V t`, `t ∈ ℝ`, of vector fields on the image, continuous in both arguments, without zeros and
tangent to the image, equal to the coordinate field of the one parametrisation at `t = 0` and to
that of the other at `t = 1`. -/
theorem exists_homotopy_torus_coordinateFields [T2Space M] [FiniteDimensional ℝ E]
    (hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c)
    (hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p))
    (heq : ∀ p q, c p = c q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (hc' : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 c')
    (hinj' : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I c' p))
    (heq' : ∀ p q, c' p = c' q ↔ ∃ k : ℤ × ℤ, q = p + ((k.1 : ℝ), (k.2 : ℝ)))
    (hr : range c = range c') :
    ∃ V : ℝ → ∀ x : M, TangentSpace I x,
      ContinuousOn (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) (univ ×ˢ range c) ∧
      (∀ t q, ∃ a : ℝ × ℝ, a ≠ 0 ∧ V t (c' q) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c' q a) ∧
      (∀ p, V 0 (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c p (1, 0)) ∧
      ∀ q, V 1 (c' q) = mfderiv 𝓘(ℝ, ℝ × ℝ) I c' q (1, 0) := by
  classical
  obtain ⟨q₀, hq₀⟩ : c 0 ∈ range c' := hr ▸ mem_range_self 0
  obtain ⟨F, hF, -, hcF⟩ :=
    exists_lift_torus hc'.continuous heq' hc.continuous (fun p => hr ▸ mem_range_self p) q₀ hq₀
  have hFinj := lift_torus_injective hc.continuous heq hc'.continuous hr hF hcF
  have hF1 := contDiff_lift hc hc' hinj' hF hcF
  have hDF : Continuous (fderiv ℝ F) := hF1.continuous_fderiv one_ne_zero
  have hFd : Differentiable ℝ F := hF1.differentiable one_ne_zero
  let D' : ℝ × ℝ → ℝ × ℝ →L[ℝ] E := fun q => mfderiv 𝓘(ℝ, ℝ × ℝ) I c' q
  have hchain : ∀ p, (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p : ℝ × ℝ →L[ℝ] E) =
      (D' (F p)).comp (fderiv ℝ F p) := fun p => by
    have h1 : c' ∘ F = c := funext hcF
    have h2 := mfderiv_comp (f := F) (g := c') p ((hc' (F p)).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_iff_differentiableAt.2 (hFd p))
    rw [h1, mfderiv_eq_fderiv] at h2
    exact h2
  let e : ℝ × ℝ := (1, 0)
  -- the secants of `F` along the first coordinate
  let A : ℝ → ℝ × ℝ → ℝ × ℝ := fun h p => ∫ l in (0 : ℝ)..1, fderiv ℝ F (p + (l * h) • e) e
  have hA : Continuous fun z : ℝ × ℝ × ℝ => A z.1 z.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × ℝ × ℝ) (l : ℝ) => fderiv ℝ F (z.2 + (l * z.1) • e) e)
      ((hDF.comp (by fun_prop)).clm_apply continuous_const) 0 1
  have hA0 : ∀ p, A 0 p = fderiv ℝ F p e := fun p => by simp [A]
  have hAh : ∀ h p, h • A h p = F (p + h • e) - F p := by
    intro h p
    have hd : ∀ l : ℝ, HasDerivAt (fun l : ℝ => F (p + (l * h) • e))
        (h • fderiv ℝ F (p + (l * h) • e) e) l := by
      intro l
      have h1 : HasDerivAt (fun l : ℝ => p + (l * h) • e) (h • e) l := by
        simpa using (HasDerivAt.smul_const ((hasDerivAt_id l).mul_const h) e).const_add p
      have h2 := (hFd _).hasFDerivAt.comp_hasDerivAt l h1
      rw [map_smul] at h2
      exact h2
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (fun l _ => hd l)
      (((hDF.comp (by fun_prop)).clm_apply continuous_const).const_smul h |>.intervalIntegrable
        0 1)
    rw [intervalIntegral.integral_smul] at h2
    simpa [A] using h2
  have hAne : ∀ h p, A h p ≠ 0 := by
    intro h p h0
    rcases eq_or_ne h 0 with rfl | hh
    · rw [hA0] at h0
      have h2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p : ℝ × ℝ →L[ℝ] E) e = 0 :=
        (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L e) (hchain p)).trans
          ((congrArg (D' (F p)) h0).trans (map_zero _))
      have h3 : e = 0 := hinj p (h2.trans (map_zero _).symm)
      simp [e] at h3
    · have h2 := hAh h p
      rw [h0, smul_zero, eq_comm, sub_eq_zero] at h2
      have h3 : p + h • e = p := hFinj h2
      simp [e, hh] at h3
  have hA1 : ∀ p, A 1 p = A 1 0 := by
    intro p
    obtain ⟨j, hj⟩ := lift_torus_add_int heq heq' hF hcF (1, 0)
    have h1 : ∀ p, A 1 p = ((j.1 : ℝ), (j.2 : ℝ)) := fun p => by
      have h2 := hAh 1 p
      have h3 : F (p + e) = F p + ((j.1 : ℝ), (j.2 : ℝ)) := by simpa [e] using hj p
      rw [one_smul, one_smul, h3, add_sub_cancel_left] at h2
      exact h2
    rw [h1, h1]
  -- a path of nonzero vectors from the last secant to the first basis vector
  have hrank : 1 < Module.rank ℝ (ℝ × ℝ) := by
    rw [← Module.finrank_eq_rank]
    norm_num
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).joinedIn
    (A 1 0) (hAne 1 0) e (by simp [e])
  let B : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p =>
    if t ≤ 1 / 2 then A (2 * t) p else γ.extend (2 * t - 1)
  have hB : Continuous fun z : ℝ × ℝ × ℝ => B z.1 z.2 := by
    refine Continuous.if_le (f' := fun z : ℝ × ℝ × ℝ => A (2 * z.1) z.2)
      (g' := fun z => γ.extend (2 * z.1 - 1)) (f := fun z => z.1) (g := fun _ => 1 / 2)
      (hA.comp (f := fun z : ℝ × ℝ × ℝ => (2 * z.1, z.2)) (by fun_prop))
      (γ.continuous_extend.comp (f := fun z : ℝ × ℝ × ℝ => 2 * z.1 - 1) (by fun_prop))
      continuous_fst
      continuous_const ?_
    intro z hz
    rw [hz, show (2 * (1 / 2) - 1 : ℝ) = 0 by norm_num, show (2 * (1 / 2) : ℝ) = 1 by norm_num,
      Path.extend_zero, hA1]
  have hBne : ∀ t p, B t p ≠ 0 := fun t p => by
    by_cases ht : t ≤ 1 / 2
    · show (if t ≤ 1 / 2 then A (2 * t) p else γ.extend (2 * t - 1)) ≠ 0
      rw [if_pos ht]
      exact hAne (2 * t) p
    · show (if t ≤ 1 / 2 then A (2 * t) p else γ.extend (2 * t - 1)) ≠ 0
      rw [if_neg ht]
      exact hγ (projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1))
  -- the field in the second parametrisation, as a function of the first parameter
  let V₀ : ℝ → ℝ × ℝ → E := fun t p => D' (F p) (B t p)
  have hper : ∀ t p q, c p = c q → V₀ t p = V₀ t q := by
    intro t p q hpq
    obtain ⟨k, rfl⟩ := (heq p q).1 hpq
    obtain ⟨j, hj⟩ := lift_torus_add_int heq heq' hF hcF k
    have hFper : ∀ x, fderiv ℝ F (x + ((k.1 : ℝ), (k.2 : ℝ))) = fderiv ℝ F x := fun x => by
      rw [← fderiv_comp_add_right, funext hj]
      exact fderiv_add_const _
    have hBper : B t (p + ((k.1 : ℝ), (k.2 : ℝ))) = B t p := by
      simp only [B, A]
      congr 1
      refine intervalIntegral.integral_congr fun l _ => ?_
      show fderiv ℝ F (p + ((k.1 : ℝ), (k.2 : ℝ)) + (l * (2 * t)) • e) e = _
      rw [add_right_comm, hFper]
    show D' (F p) (B t p) = D' (F (p + ((k.1 : ℝ), (k.2 : ℝ)))) (B t (p + _))
    rw [hj, hBper]
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (B t p))
      (mfderiv_add_eq_of_periodic hc' (fun x => ((heq' x _).2 ⟨j, rfl⟩).symm) (F p))).symm
  let V : ℝ → ∀ x : M, TangentSpace I x := fun t x =>
    if hx : x ∈ range c then V₀ t (Classical.choose hx) else (0 : E)
  have hV : ∀ t p, V t (c p) = V₀ t p := fun t p => by
    refine (dif_pos (mem_range_self p : c p ∈ range c)).trans ?_
    exact hper t _ _ (Classical.choose_spec (mem_range_self p : c p ∈ range c))
  refine ⟨V, ?_, fun t q => ?_, fun p => ?_, fun q => ?_⟩
  · obtain ⟨h, hh⟩ := exists_homeomorph_range hc.continuous heq
    let j : ℝ × ℝ → range c := fun p => ⟨c p, mem_range_self p⟩
    have hj : IsOpenQuotientMap j := by
      have h1 : j = h ∘ torusProj := funext fun p => Subtype.ext (hh p).symm
      rw [h1]
      exact h.isOpenQuotientMap.comp isOpenQuotientMap_torusProj
    have hcont : Continuous fun z : ℝ × range c =>
        (⟨(z.2 : M), V z.1 z.2⟩ : TangentBundle I M) := by
      rw [← (IsOpenQuotientMap.id.prodMap hj).continuous_comp_iff]
      have hsrc : Continuous fun z : ℝ × ℝ × ℝ =>
          (⟨F z.2, B z.1 z.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
        continuousOn_univ.1 (Manifold.continuousOn_tangent_modelSpace_iff.2
          ⟨(hF.comp continuous_snd).continuousOn, hB.continuousOn⟩)
      refine ((hc'.continuous_tangentMap le_rfl).comp hsrc).congr fun z => ?_
      show (⟨c' (F z.2), D' (F z.2) (B z.1 z.2)⟩ : TangentBundle I M) =
        ⟨c z.2, V z.1 (c z.2)⟩
      rw [hV, hcF]
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hcont.comp (f := fun z : ↥((univ : Set ℝ) ×ˢ range c) =>
      ((z.1.1, ⟨z.1.2, z.2.2⟩) : ℝ × range c)) (by fun_prop))
  · obtain ⟨p, hp⟩ : c' q ∈ range c := hr ▸ mem_range_self q
    obtain ⟨k, hk⟩ := (heq' (F p) q).1 ((hcF p).trans hp)
    refine ⟨B t p, hBne t p, ?_⟩
    show (V t (c' q) : E) = D' q (B t p)
    rw [← hp, hV, hk]
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (B t p))
      (mfderiv_add_eq_of_periodic hc' (fun x => ((heq' x _).2 ⟨k, rfl⟩).symm) (F p))).symm
  · show (V 0 (c p) : E) = (mfderiv 𝓘(ℝ, ℝ × ℝ) I c p : ℝ × ℝ →L[ℝ] E) e
    rw [hV, hchain]
    show D' (F p) (B 0 p) = D' (F p) (fderiv ℝ F p e)
    simp [B, hA0]
  · obtain ⟨p, hp⟩ : c' q ∈ range c := hr ▸ mem_range_self q
    obtain ⟨k, hk⟩ := (heq' (F p) q).1 ((hcF p).trans hp)
    show (V 1 (c' q) : E) = D' q e
    rw [← hp, hV, hk]
    have h1 : B 1 p = e := by norm_num [B]
    show D' (F p) (B 1 p) = D' (F p + _) e
    rw [h1]
    exact (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L e)
      (mfderiv_add_eq_of_periodic hc' (fun x => ((heq' x _).2 ⟨k, rfl⟩).symm) (F p))).symm

end Manifold

end SmoothEulerStructure
