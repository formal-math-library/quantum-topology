/-
Motions of a contact manifold in all directions of the contact planes.
-/
import Canon.Lemmas.EmbeddedContact.Intersection.Symm
import Canon.Lemmas.EmbeddedContact.Reparametrisation.Sign
import Canon.Lemmas.EmbeddedContact.ZeroCount.Generic

/-!
# Motions with a complex parameter

Two vector fields `ψ` and `X` that frame the contact planes over closed orbits are the velocities of
a family of maps with a complex parameter.  All its maps for small parameters other than zero move
the orbits off themselves.

## Main definitions

* `EmbeddedContact.IsPlaneMotion F ψ X`: the family `F` has these velocities.

## Main results

* `EmbeddedContact.exists_isPlaneMotion`: such families exist.
* `EmbeddedContact.IsPlaneMotion.exists_forall_ne`: they separate closed orbits.
* `EmbeddedContact.IsPlaneMotion.sign_curvatureAt`: the sign of a surface that is moved by a
  function with a zero.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {ψ X : (x : M) → TangentSpace (𝓡 3) x} {u v : Parametrisation M}

/-- A family of maps `F (ζ, ·)` of `M`, for complex numbers `ζ`, that starts at the identity with
the velocities `Re ζ ψ + Im ζ X`. -/
structure IsPlaneMotion (F : ℂ × M → M) (ψ X : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) ∞ F
  map_zero (x : M) : F (0, x) = x
  velocity (x : M) : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) F (0, x)
    ((Complex.reCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x) +
      Complex.imCLM.smulRight (show EuclideanSpace ℝ (Fin 3) from X x)).coprod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))))

/-- Two smooth vector fields on a closed manifold have such a family. -/
theorem exists_isPlaneMotion [T2Space M] [CompactSpace M]
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) :
    ∃ F, IsPlaneMotion F ψ X := by
  obtain ⟨P, hP, hP0, -, hP1⟩ := exists_flow hψ
  obtain ⟨Q, hQ, hQ0, -, hQ1⟩ := exists_flow hX
  let F : ℂ × M → M := fun q => Q q.1.im (P q.1.re q.2)
  have hF : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) ∞ F :=
    hQ.comp ((Complex.imCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk
      (hP.comp ((Complex.reCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)))
  have hF0 : ∀ x, F (0, x) = x := fun x => by simp [F, hP0, hQ0]
  refine ⟨F, hF, hF0, fun x => ?_⟩
  have hd : MDifferentiableAt (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) F (0, x) := hF.mdifferentiable (by simp) _
  let A : ℂ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) F (0, x)
  have hA : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) F (0, x) A := hd.hasMFDerivAt
  have h2 : ∀ w : EuclideanSpace ℝ (Fin 3), A (0, w) = w := fun w => by
    have h := hA.comp x ((hasMFDerivAt_const (0 : ℂ) x).prodMk (hasMFDerivAt_id x))
    have e : (F ∘ fun y : M => ((0 : ℂ), y)) = id := funext hF0
    exact DFunLike.congr_fun (hasMFDerivAt_unique (e ▸ h) (hasMFDerivAt_id x)) w
  have h1 : ∀ ζ : ℂ, A (ζ, 0) = ζ.re • (show EuclideanSpace ℝ (Fin 3) from ψ x) +
      ζ.im • (show EuclideanSpace ℝ (Fin 3) from X x) := fun ζ => by
    have hm := ((isMotion_push hP hP0 hP1).scale (c := fun _ => ζ.re) contDiff_const).comp
      ((isMotion_push hQ hQ0 hQ1).scale (c := fun _ => ζ.im) contDiff_const)
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod (𝓡 3)) (fun ε : ℝ => (ε • ζ, x)) 0
        (((ContinuousLinearMap.id ℝ ℝ).smulRight ζ).prod 0) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const ζ).hasMFDerivAt.prodMk (hasMFDerivAt_const x (0 : ℝ))
    have hA' : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 3)) (𝓡 3) F ((0 : ℝ) • ζ, x) A := by
      rw [zero_smul]
      exact hA
    have hv := hasMFDerivAt_unique ((hA'.comp (0 : ℝ) hc).congr_of_eventuallyEq
      (.of_forall fun ε => by simp [F, mul_comm])) (hm.velocity 0 x)
    have h := DFunLike.congr_fun hv (1 : ℝ)
    refine Eq.trans ?_ (h.trans (one_smul ℝ _))
    change A (ζ, 0) = A ((1 : ℝ) • ζ, 0)
    rw [one_smul]
  refine hA.congr_mfderiv (ContinuousLinearMap.ext fun q => ?_)
  obtain ⟨q, rfl⟩ : ∃ q' : ℂ × EuclideanSpace ℝ (Fin 3), q' = q := ⟨q, rfl⟩
  have h3 : A q = A (q.1, 0) + A (0, q.2) := by
    rw [← map_add]
    simp
  exact h3.trans (by rw [h1, h2]; rfl)

variable {F : ℂ × M → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Along a smooth complex function such a family gives motions. -/
theorem IsPlaneMotion.isMotion (hF : IsPlaneMotion F ψ X) {Θ : ℝ × M → ℂ}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ Θ) :
    IsMotion (fun p => F (p.1 • Θ p.2, p.2.2)) fun s x =>
      (Θ (s, x)).re • ψ x + (Θ (s, x)).im • X x where
  contMDiff := hF.contMDiff.comp ((contMDiff_fst.smul (hΘ.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))
  map_zero s x := by simp only [zero_smul, hF.map_zero]
  velocity s x := by
    have hc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod (𝓡 3)) (fun ε : ℝ => (ε • Θ (s, x), x)) 0
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (Θ (s, x))).prod 0) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (Θ (s, x))).hasMFDerivAt.prodMk
        (hasMFDerivAt_const x (0 : ℝ))
    have hv := hF.velocity x
    rw [← zero_smul ℝ (Θ (s, x))] at hv
    refine (hv.comp (0 : ℝ) hc).congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
    obtain ⟨r, rfl⟩ : ∃ r' : ℝ, r' = r := ⟨r, rfl⟩
    have h : ∀ v w : EuclideanSpace ℝ (Fin 3), (r • Θ (s, x)).re • v + (r • Θ (s, x)).im • w + 0 =
        r • ((Θ (s, x)).re • v + (Θ (s, x)).im • w) := fun v w => by
      rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
      module
    exact h _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- A family of motions with velocities `ψ` and `X` gives pushes along `ψ`. -/
theorem IsPlaneMotion.push {F : ℂ × M → M} (hF : IsPlaneMotion F ψ X) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun r : ℝ × M => F (r.1, r.2)) ∧
      ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t : ℝ => F (t, x)) 0
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (show EuclideanSpace ℝ (Fin 3) from ψ x)) := by
  refine ⟨hF.contMDiff.comp ((Complex.ofRealCLM.contDiff.contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd), fun x => ?_⟩
  have h := (hF.isMotion (Θ := fun _ => 1) contMDiff_const).velocity 0 x
  have h1 : ∀ a b : EuclideanSpace ℝ (Fin 3), (1 : ℂ).re • a + (1 : ℂ).im • b = a := fun a b => by
    rw [Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero]
  refine (h.congr_mfderiv (congrArg (ContinuousLinearMap.id ℝ ℝ).smulRight
    (h1 _ _))).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [Complex.real_smul, mul_one]

/-- **Separation**: over the orbits at the ends of two surfaces, which the fields frame, such a
family moves the orbits of the second surface off those of the first for all small `ζ ≠ 0`. -/
theorem IsPlaneMotion.exists_forall_ne [T2Space M] [CompactSpace M] [T2Space u.Domain]
    [T2Space v.Domain] (hα : Manifold3.IsContactForm o α) (hF : IsPlaneMotion F ψ X)
    (hue : ∀ p ∈ u.punctures, ∃ σ C m, u.IsEnd α p σ C m)
    (hve : ∀ p ∈ v.punctures, ∃ σ C m, v.IsEnd α p σ C m)
    (hψ : ∀ p ∈ v.punctures, ∀ σ C m, v.IsEnd α p σ C m → ∀ x ∈ C,
      GaugeAnalysis.formAt α x (ψ x) = 0 ∧ GaugeAnalysis.formAt α x (X x) = 0 ∧
        0 < GaugeAnalysis.curvatureAt α x (ψ x) (X x)) :
    ∃ δ > 0, ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < δ → ∀ p ∈ u.punctures, ∀ r ∈ v.punctures, ∀ σ C m σ' C' m',
      u.IsEnd α p σ C m → v.IsEnd α r σ' C' m' → ∀ x ∈ C, ∀ y ∈ C', F (ζ, y) ≠ x := by
  have hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × M => Complex.exp ((2 * Real.pi * q.1 : ℝ) * Complex.I) :=
    ContMDiff.comp (I' := 𝓘(ℝ, ℝ))
      (g := fun t : ℝ => Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I))
      (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul contDiff_id)).mul contDiff_const)).contMDiff contMDiff_fst
  have h := eventually_forall_isEnd_ne hα hue hve (hF.isMotion hΘ) isMotion_id
    fun p hp σ C m h s hs x hx => by
      obtain ⟨h1, h2, h3⟩ := hψ p hp σ C m h x hx
      have key : ∀ V : EuclideanSpace ℝ (Fin 3), V = frameSection (D := M) ψ X
          (fun _ => Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) x →
          GaugeAnalysis.formAt α x V = 0 ∧ V ≠ 0 := fun V hV => by
        subst hV
        exact ⟨formAt_frameSection (f := fun y : M => y) h1 h2, fun h0 => Complex.exp_ne_zero _
          ((frameSection_eq_zero_iff (f := fun y : M => y) hα h3).1 h0)⟩
      obtain ⟨h4, h5⟩ := key _ rfl
      have h6 : ∀ V : EuclideanSpace ℝ (Fin 3), V - 0 = V := sub_zero
      exact ⟨(GaugeAnalysis.covector_apply _ _).symm.trans ((congrArg _ (h6 _)).trans h4),
        fun h0 => h5 ((h6 _).symm.trans h0)⟩
  obtain ⟨δ, hδ, hδ1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  refine ⟨δ, hδ, fun ζ hζ hζδ p hp r hr σ C m σ' C' m' hu hv x hx y hy => ?_⟩
  have h1 := hδ1 ⟨norm_pos_iff.2 hζ, hζδ⟩ p hp r hr σ C m σ' C' m' hu hv
  have h2 : ∃ s ∈ Icc (0 : ℝ) 1, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
      Complex.exp (ζ.arg * Complex.I) := by
    rcases le_or_gt 0 ζ.arg with h | h
    · refine ⟨ζ.arg / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_le_one (by positivity)]
        linarith [ζ.arg_le_pi, Real.pi_pos]
      · rw [mul_div_cancel₀ _ (by positivity)]
    · refine ⟨ζ.arg / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
      · have := ζ.neg_pi_lt_arg
        have h3 : -1 ≤ ζ.arg / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [Real.pi_pos]
        linarith
      · have : ζ.arg / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
        linarith
      · rw [mul_add, mul_div_cancel₀ _ (by positivity), mul_one]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨s, hs, he⟩ := h2
  have h3 := h1 s hs x hx y hy
  simp only [he, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I] at h3
  exact h3.symm

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {f g : D → ℝ × M}
  {G : D → ℂ} {w : D}

/-- Where a complex function `G` vanishes, the surface moved by it has in the contact plane the sign
of its zero, if the surface itself runs along the Reeb direction. -/
theorem IsPlaneMotion.sign_curvatureAt (hF : IsPlaneMotion F ψ X)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f w) {G' : ℂ →L[ℝ] ℂ}
    (hG : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G w G') (h0 : G w = 0) {ε : ℝ} (hε : ε ≠ 0)
    (hg : ∀ᶠ z in 𝓝 w, g z = ((f z).1, F (ε • G z, (f z).2)))
    {R : EuclideanSpace ℝ (Fin 3)} (hR : ∀ v, GaugeAnalysis.curvatureAt α (f w).2 R v = 0)
    (hfR : ∀ h, ∃ t : ℝ, (pairDeriv f w h).2 = t • R)
    (hpos : 0 < GaugeAnalysis.curvatureAt α (f w).2 (ψ (f w).2) (X (f w).2)) :
    SignType.sign (GaugeAnalysis.curvatureAt α (f w).2 (pairDeriv g w 1).2
      (pairDeriv g w Complex.I).2) = SignType.sign G'.det := by
  let a : EuclideanSpace ℝ (Fin 3) := ψ (f w).2
  let b : EuclideanSpace ℝ (Fin 3) := X (f w).2
  have key : ∀ h : ℂ, (pairDeriv g w h).2 =
      (ε * (G' h).re) • a + (ε * (G' h).im) • b + (pairDeriv f w h).2 := fun h => by
    have h1 := hF.velocity (f w).2
    have h2 : (ε • G w, (f w).2) = (0, (f w).2) := by rw [h0, smul_zero]
    rw [← h2] at h1
    have h3 := (h1.comp w ((hG.const_smul ε).prodMk hf.snd.hasMFDerivAt)).congr_of_eventuallyEq
      (f₁ := fun z => (g z).2) (hg.mono fun z hz => congrArg Prod.snd hz)
    refine (congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T h) h3.mfderiv).trans ?_
    have h4 : ∀ c : EuclideanSpace ℝ (Fin 3), (ε • G' h).re • a + (ε • G' h).im • b + c =
        (ε * (G' h).re) • a + (ε * (G' h).im) • b + c := fun c => by
      rw [Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    exact h4 _
  obtain ⟨s, hs⟩ := hfR 1
  obtain ⟨t, ht⟩ := hfR Complex.I
  have hR' : ∀ v, GaugeAnalysis.curvatureAt α (f w).2 v R = 0 := fun v => by
    rw [curvatureAt_swap, hR, neg_zero]
  have h1 : GaugeAnalysis.curvatureAt α (f w).2 (pairDeriv g w 1).2 (pairDeriv g w Complex.I).2 =
      ε ^ 2 * GaugeAnalysis.curvatureAt α (f w).2 a b * G'.det := by
    rw [key, key, hs, ht, show G'.det = LinearMap.det (G' : ℂ →ₗ[ℝ] ℂ) from rfl, det_eq]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hR, hR', curvatureAt_self,
      curvatureAt_swap _ b a, ContinuousLinearMap.coe_coe]
    ring
  rw [h1, sign_mul, sign_pos (mul_pos (pow_pos (abs_pos.2 hε) 2 |>.trans_eq (sq_abs ε)) hpos),
    one_mul]

end EmbeddedContact
