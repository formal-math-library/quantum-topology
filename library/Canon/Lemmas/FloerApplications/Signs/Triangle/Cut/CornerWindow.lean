/-
The glued family on the window of the disc at the middle vertex.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.Cut.CornerChart
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Corner
import Canon.Lemmas.FloerApplications.Signs.Triangle.TriangleRepEnds

/-!
# The window of the disc

On the levels of the disc glued at the middle vertex the family along the triangle is the one
along the disc at the coordinates of the turned strip.  This change of coordinates is holomorphic
and no translation, so the potential of a section there is the one of the disc rewritten in the
coordinates of the triangle less the derivative of the leading coefficient in the direction of the
defect of the section, times the imaginary part of the derivative of the coordinates.

## Main results

* `FarFloer.Signs.deep_facts`: the points deep at the middle vertex.
* `FarFloer.Signs.chartPotential_comp_holomorphic`: the potential after a holomorphic change.
* `FarFloer.Signs.triangleRep_glue_window`: the representative on the window.
-/

open scoped Manifold ContDiff Topology Pointwise
open Set Filter Metric FloerAnalysis
open Complex (equivRealProdCLM)
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (frameStructure cornerPoint cornerCoordinate cornerDerivative
  scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)

noncomputable section

namespace FarFloer.Signs

/-- Deep at the middle vertex, in either coordinate, the point has both coordinates, with times
at distance at most one. -/
theorem deep_facts {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip)
    (h : (cornerCoord p).2 < -1 ∨ (cornerCoordinate p).2 < -2) :
    (cornerCoord p).2 < -1 ∧ cornerCoordinate p ∈ strip ∧ (cornerCoordinate p).2 < 0 ∧
      cornerPoint (cornerCoordinate p) = p ∧ p.1 < 1 / 2 ∧
      (cornerCoordinate p).2 ≤ (cornerCoord p).2 ∧
      (cornerCoord p).2 ≤ (cornerCoordinate p).2 + 1 ∧
      cornerCoordinate p = cornerCoord p + cornerShift p := by
  have hlt : (cornerCoord p).2 < -1 := by
    rcases h with h | h
    · exact h
    · have hs := fst_lt_half_of_snd_cornerCoordinate_neg hp (by linarith)
      have hle := (cornerCoord_cornerPoint_le (cornerCoordinate_mem hp hs).1 (by linarith)).2
      rw [cornerPoint_cornerCoordinate hp hs] at hle
      linarith
  have hs : p.1 < 1 / 2 := (cornerZone_subset le_rfl ⟨hp, hlt⟩).1
  have he := cornerCoordinate_eq_add_cornerShift hp hlt
  obtain ⟨-, h0, h1, -⟩ := cornerShift_small (norm_halfPlanePoint_sub_one_lt hlt)
  refine ⟨hlt, (cornerCoordinate_mem hp hs).1, (cornerCoordinate_mem hp hs).2,
    cornerPoint_cornerCoordinate hp hs, hs, ?_, ?_, he⟩ <;>
    rw [he, Prod.snd_add] <;> linarith

/-- A function read at the coordinates of the turned strip, moved, is differentiable, and its
derivative is turned by the inverse of the derivative of those coordinates. -/
theorem fderivWithin_comp_stripPointAtCorner {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ f : ℝ × ℝ → F} {T : ℝ} {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip)
    (hdeep : (cornerCoord p).2 < -1)
    (he : φ =ᶠ[𝓝[strip] p] f ∘ stripPointAtCorner T)
    (hf : DifferentiableWithinAt ℝ f strip (stripPointAtCorner T p)) :
    DifferentiableWithinAt ℝ φ strip p ∧
      fderivWithin ℝ φ strip p (1, 0) =
        (cornerDerivative (cornerCoordinate p))⁻¹.re •
            fderivWithin ℝ f strip (stripPointAtCorner T p) (1, 0) +
          (cornerDerivative (cornerCoordinate p))⁻¹.im •
            fderivWithin ℝ f strip (stripPointAtCorner T p) (0, 1) ∧
      fderivWithin ℝ φ strip p (0, 1) =
        -((cornerDerivative (cornerCoordinate p))⁻¹.im) •
            fderivWithin ℝ f strip (stripPointAtCorner T p) (1, 0) +
          (cornerDerivative (cornerCoordinate p))⁻¹.re •
            fderivWithin ℝ f strip (stripPointAtCorner T p) (0, 1) := by
  obtain ⟨-, hq, hq0, hpq, hs, -⟩ := deep_facts hp (.inl hdeep)
  set q := cornerCoordinate p
  set c := cornerDerivative q
  set Z : Set (ℝ × ℝ) := FloerAnalysis.triangleStrip ∩ {a | a.1 < 1 / 2}
  have hZ : Z ∈ 𝓝[strip] p :=
    inter_mem (inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2))
      (mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds hs))
  have hmove : ∀ a : ℝ × ℝ, stripPointAtCorner T a = cornerCoordinate a + (0, 2 * T) := fun a => by
    ext <;> simp [stripPointAtCorner]
  have hSd : DifferentiableWithinAt ℝ (stripPointAtCorner T) Z p := by
    rw [funext hmove]
    exact ((contDiffOn_cornerCoordinate p ⟨hp, hs⟩).differentiableWithinAt (by simp)).add_const _
  have hφ : DifferentiableWithinAt ℝ φ strip p :=
    ((hf.comp p hSd fun a ha => ⟨by
      rw [hmove]
      simpa using (cornerCoordinate_mem ha.1 ha.2).1.1, mem_univ _⟩).mono_of_mem_nhdsWithin
        hZ).congr_of_eventuallyEq he (he.self_of_nhdsWithin hp.1)
  have hcont : Tendsto cornerPoint (𝓝[strip] q) (𝓝[strip] p) := by
    rw [← hpq]
    refine tendsto_nhdsWithin_iff.2 ⟨((contDiffOn_cornerPoint.continuousOn q hq0).continuousAt
      ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)).continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)]
      with a ha ha0 using (cornerPoint_mem ha ha0).1.1
  have hev : φ ∘ cornerPoint =ᶠ[𝓝[strip] q] fun a => f (a + (0, 2 * T)) := by
    filter_upwards [hcont.eventually he, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_snd continuous_const).mem_nhds hq0)]
      with a ha has ha0
    rw [Function.comp_apply, ha, Function.comp_apply, hmove,
      ContactIndependence.cornerCoordinate_cornerPoint ha0 has.1]
  have hD : ∀ u, fderivWithin ℝ (φ ∘ cornerPoint) strip q u =
      fderivWithin ℝ f strip (stripPointAtCorner T p) u := fun u => by
    rw [hev.fderivWithin_eq (hev.self_of_nhdsWithin hq), hmove, fderivWithin_comp_add_right,
      Orientation.vadd_strip]
  have hφ' : DifferentiableWithinAt ℝ φ strip (cornerPoint q) := hpq.symm ▸ hφ
  have h10 := (hD (1, 0)).symm.trans (fderivWithin_comp_cornerPoint hq hq0 hφ' (1, 0))
  have h01 := (hD (0, 1)).symm.trans (fderivWithin_comp_cornerPoint hq hq0 hφ' (0, 1))
  simp only [mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add, hpq] at h10 h01
  have hn : Complex.normSq c ≠ 0 := fun h0 =>
    cornerDerivative_ne_zero hq0 (Complex.normSq_eq_zero.1 h0)
  refine ⟨hφ, ?_, ?_⟩ <;> rw [Complex.inv_re, Complex.inv_im, h10, h01] <;>
    · match_scalars <;> field_simp <;> simp [Complex.normSq_apply] <;> ring

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}

/-- **The potential after a holomorphic change.**  If near the value at `p` a family is another
at `p'` with its base derivative turned by `k`, and the time derivative of a section is so turned,
the potential is the turned one less the defect of the section in the derivative of the leading
coefficient. -/
theorem chartPotential_comp_holomorphic {ρ : ℝ} {p p' : ℝ × ℝ} {k : ℂ}
    {P : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
    {f f' : ℝ × ℝ → Fin d → ℂ} (hf : ‖f p'‖ < ρ) (hf' : f' p = f p')
    (hft : fderivWithin ℝ f' strip p (0, 1) =
      -k.im • fderivWithin ℝ f strip p' (1, 0) + k.re • fderivWithin ℝ f strip p' (0, 1))
    (hinv : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (GLUB.fibreDeriv Φ (p', w)).IsInvertible)
    (hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, Φ' (p, w) = Φ (p', w) ∧
      GLUB.fibreDeriv Φ' (p, w) = GLUB.fibreDeriv Φ (p', w))
    (hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      GLUB.baseDeriv Φ' (p, w) (1, 0) =
          k.re • GLUB.baseDeriv Φ (p', w) (1, 0) + k.im • GLUB.baseDeriv Φ (p', w) (0, 1) ∧
        GLUB.baseDeriv Φ' (p, w) (0, 1) =
          -k.im • GLUB.baseDeriv Φ (p', w) (1, 0) + k.re • GLUB.baseDeriv Φ (p', w) (0, 1))
    (hsq : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u, GLUB.chartA Φ (fun _ => P) (p', w)
      (GLUB.chartA Φ (fun _ => P) (p', w) u) = -u)
    (hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p', w)) (f p'))
    (hB : ∀ u : ℝ × ℝ, DifferentiableAt ℝ
      (fun w => (GLUB.fibreDeriv Φ (p', w)).inverse (GLUB.baseDeriv Φ (p', w) u)) (f p'))
    (h : Fin d → ℂ) :
    Transverse.chartPotential Φ' (fun _ => P) f' p h =
      Punctured.cornerFactor (GLUB.chartA Φ (fun _ => P) (p', f p')) k
          (Transverse.chartPotential Φ (fun _ => P) f p' h) -
        k.im • fderiv ℝ (fun w => GLUB.chartA Φ (fun _ => P) (p', w)) (f p') h
          (fderivWithin ℝ f strip p' (1, 0) +
            GLUB.chartA Φ (fun _ => P) (p', f p') (fderivWithin ℝ f strip p' (0, 1)) +
            GLUB.chartB Φ (fun _ => P) (p', f p')) := by
  have hmem : ball (0 : Fin d → ℂ) ρ ∈ 𝓝 (f p') := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hf)
  set A := fun w => GLUB.chartA Φ (fun _ => P) (p', w) with hAdef
  set β := fun (u : ℝ × ℝ) w => (GLUB.fibreDeriv Φ (p', w)).inverse (GLUB.baseDeriv Φ (p', w) u)
    with hβ
  have eA : (fun w => GLUB.chartA Φ' (fun _ => P) (p, w)) =ᶠ[𝓝 (f p')] A := by
    filter_upwards [hmem] with w hw
    simp only [A, GLUB.chartA, (hval w hw).2, (hval w hw).1]
    rfl
  have eB : (fun w => GLUB.chartB Φ' (fun _ => P) (p, w)) =ᶠ[𝓝 (f p')] fun w =>
      (k.re • β (1, 0) w + k.im • β (0, 1) w) +
        A w (-k.im • β (1, 0) w + k.re • β (0, 1) w) := by
    filter_upwards [hmem] with w hw
    simp only [GLUB.chartB, (hbase w hw).1, (hbase w hw).2, (hval w hw).2, A, β, GLUB.chartA,
      ContinuousLinearMap.comp_apply, map_add, map_smul, (hinv w hw).self_apply_inverse,
      (hval w hw).1]
    rfl
  have eB₂ : (fun w => GLUB.chartB Φ (fun _ => P) (p', w)) =ᶠ[𝓝 (f p')] fun w =>
      β (1, 0) w + A w (β (0, 1) w) := by
    filter_upwards [hmem] with w hw
    simp only [GLUB.chartB, A, β, GLUB.chartA, ContinuousLinearMap.comp_apply, map_add,
      (hinv w hw).self_apply_inverse]
  have ds := (hB (1, 0)).hasFDerivAt
  have dt := (hB (0, 1)).hasFDerivAt
  have hd' := ((ds.fun_const_smul k.re).fun_add (dt.fun_const_smul k.im)).fun_add
    (hA.hasFDerivAt.clm_apply ((ds.fun_const_smul (-k.im)).fun_add (dt.fun_const_smul k.re)))
  have hd := ds.fun_add (hA.hasFDerivAt.clm_apply dt)
  -- the leading coefficient anticommutes with its derivative
  have hanti : ∀ u, fderiv ℝ A (f p') h (A (f p') u) = -A (f p') (fderiv ℝ A (f p') h u) := by
    intro u
    have he : (fun w => A w (A w u)) =ᶠ[𝓝 (f p')] fun _ => -u := by
      filter_upwards [hmem] with w hw using hsq w hw u
    have hu := hA.hasFDerivAt.clm_apply
      (hA.hasFDerivAt.clm_apply (hasFDerivAt_const u (f p')))
    have := DFunLike.congr_fun (hu.fderiv.symm.trans
      (he.fderiv_eq.trans (fderiv_const_apply (-u)))) h
    simp at this
    exact eq_neg_of_add_eq_zero_right this
  have eB₂0 : GLUB.chartB Φ (fun _ => P) (p', f p') =
      β (1, 0) (f p') + A (f p') (β (0, 1) (f p')) := eB₂.self_of_nhds
  simp only [Transverse.chartPotential, hf']
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [eA.fderiv_eq, eB.fderiv_eq, hd'.fderiv, eB₂.fderiv_eq, hd.fderiv, hft,
    eB₂0]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, Punctured.cornerFactor_apply, map_add, map_smul,
    hanti, hsq _ (mem_ball_zero_iff.2 hf), A, β]
  module

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y' y v : X}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)} {O : Set (ℝ × ℝ)}
  {g : ℝ × ℝ → ℝ × ℝ} {ρ R N T : ℝ} {p : ℝ × ℝ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {Jbc : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {f₂ ξ : ℝ × ℝ → Fin d → ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- On the window the deep point is the moved point of the turned strip. -/
theorem deepPoint_eq_stripPointAtCorner
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hN : 0 ≤ N) (hlo : -(2 * T + N + 3) ≤ (cornerCoord p).2)
    (hhi : (cornerCoord p).2 ≤ -(N + 2)) : deepPoint N T g p = stripPointAtCorner T p := by
  have he := cornerCoordinate_eq_add_cornerShift hp (by linarith)
  rw [deepPoint, stripPointAtCorner, h.eq_coordinate hp, deepWeight_eq_one hhi hlo, he]
  simp

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a point of the window the deep point is the moved point of the turned strip. -/
theorem eventually_deepPoint_eq
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hN : 0 ≤ N) (hlo : -(2 * T + N + 3) < (cornerCoord p).2)
    (hhi : (cornerCoord p).2 < -(N + 2)) :
    ∀ᶠ a in 𝓝[strip] p, deepPoint N T g a = stripPointAtCorner T a := by
  have hT : FloerAnalysis.triangleStrip ∈ 𝓝[strip] p :=
    inter_mem_nhdsWithin _ (isOpen_compl_singleton.mem_nhds hp.2)
  have hc := (contDiffOn_cornerCoord.continuousOn.snd p hp).mono_of_mem_nhdsWithin hT
  filter_upwards [hT, hc.preimage_mem_nhdsWithin (Ioo_mem_nhds hlo hhi)] with a ha hI
  exact deepPoint_eq_stripPointAtCorner h ha hN hI.1.le hI.2.le

/-- **The representative on the window**: it is that of the disc at the moved point of the turned
strip, the potential up to the defect. -/
theorem triangleRep_glue_window
    (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) Jbc) (hRN : R < N) (hT : N + 2 + R ≤ 2 * T)
    (hp : p ∈ FloerAnalysis.triangleStrip) (hlo : -(2 * T + N + 3) < (cornerCoord p).2)
    (hhi : (cornerCoord p).2 < -(N + 2))
    (hK : K (stripPoint p) = Jbc (cornerCoordinate p).1)
    (hξ : ξ =ᶠ[𝓝[strip] p] f₂ ∘ stripPointAtCorner T)
    (hf : DifferentiableWithinAt ℝ f₂ strip (stripPointAtCorner T p))
    (hsmall : ‖f₂ (stripPointAtCorner T p)‖ < ρ) :
    (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).map p =
        (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂).map (stripPointAtCorner T p) ∧
      (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).frame p =
        (Continuation.memberRep Φ₂ (fun _ => Jbc) f₂).frame (stripPointAtCorner T p) ∧
      ∀ w, (triangleRep (glueCornerChart N T g Φ₁ Φ₂) K ξ).potential p w =
        scaleBy (starRingEnd ℂ (cornerDerivative (cornerCoordinate p)))⁻¹
            (GLUB.chartA Φ₂ Jbc (stripPointAtCorner T p, f₂ (stripPointAtCorner T p)))
            ((Continuation.memberRep Φ₂ (fun _ => Jbc) f₂).potential (stripPointAtCorner T p) w) -
          (cornerDerivative (cornerCoordinate p))⁻¹.im •
            fderiv ℝ (fun a => GLUB.chartA Φ₂ Jbc (stripPointAtCorner T p, a))
              (f₂ (stripPointAtCorner T p)) w
              (fderivWithin ℝ f₂ strip (stripPointAtCorner T p) (1, 0) +
                GLUB.chartA Φ₂ Jbc (stripPointAtCorner T p, f₂ (stripPointAtCorner T p))
                  (fderivWithin ℝ f₂ strip (stripPointAtCorner T p) (0, 1)) +
                GLUB.chartB Φ₂ Jbc (stripPointAtCorner T p, f₂ (stripPointAtCorner T p))) := by
  have hR := h.fst.time_nonneg
  obtain ⟨hlt, hq, -⟩ := deep_facts hp (.inl (by linarith))
  set q' := stripPointAtCorner T p
  have hq' : q' ∈ strip := ⟨hq.1, mem_univ _⟩
  have hO := h.subset_extension hp
  have hg : (g p).2 < -R := by rw [h.eq_coordinate hp]; linarith
  have hd := deepPoint_eq_stripPointAtCorner h hp (by linarith) hlo.le hhi.le
  have hmem : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, (q', w) ∈ V₂ := fun w hw =>
    h.snd.subset_source ⟨hq', hw⟩
  obtain ⟨vd, -⟩ := h.glue_spec (N := N) (T := T) hRN hT h.agree
  have hval : ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      glueCornerChart N T g Φ₁ Φ₂ (p, w) = Φ₂ (q', w) ∧
        GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) (p, w) = GLUB.fibreDeriv Φ₂ (q', w) :=
    fun w hw => by
      have hm : (deepPoint N T g (p, w).1, (p, w).2) ∈ V₂ := by rw [hd]; exact hmem w hw
      exact ⟨(vd (p, w) hO hg hm).trans (by rw [hd]),
        (h.fibreDeriv_glue_deep hRN hT (q := (p, w)) hO hg hm).trans (by rw [hd])⟩
  -- the derivative of the deep point
  have hQ := ((h.contDiffAt_deepPoint (N := N) (T := T) hO hg).differentiableAt
    (by simp)).hasFDerivAt
  obtain ⟨-, hQ1, hQ2⟩ := fderivWithin_comp_stripPointAtCorner (f := id) hp hlt
    (show deepPoint N T g =ᶠ[𝓝[strip] p] id ∘ stripPointAtCorner T from
      eventually_deepPoint_eq h hp (by linarith) hlo hhi) differentiableWithinAt_id
  rw [(hQ.hasFDerivWithinAt).fderivWithin (TR.uniqueDiffOn_strip p hp.1)] at hQ1 hQ2
  rw [fderivWithin_id (TR.uniqueDiffOn_strip _ hq')] at hQ1 hQ2
  have hbase : ∀ w ∈ ball (0 : Fin d → ℂ) ρ, ∀ u : ℝ × ℝ,
      GLUB.baseDeriv (glueCornerChart N T g Φ₁ Φ₂) (p, w) u =
        GLUB.baseDeriv Φ₂ (q', w) (fderiv ℝ (deepPoint N T g) p u) := fun w hw u => by
    obtain ⟨-, he, -⟩ := h.glue_eventuallyEq (N := N) (T := T) h.fst.isOpen_source
      h.snd.isOpen_source hRN hT h.agree
    have hm : (deepPoint N T g (p, w).1, (p, w).2) ∈ V₂ := by rw [hd]; exact hmem w hw
    have hG : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (deepPoint N T g a.1, a.2))
        (((fderiv ℝ (deepPoint N T g) p).comp (ContinuousLinearMap.fst ℝ _ _)).prod
          (ContinuousLinearMap.snd ℝ _ _)) (p, w) :=
      (HasFDerivAt.comp (g := deepPoint N T g) (f := Prod.fst) (p, w) hQ hasFDerivAt_fst).prodMk
        hasFDerivAt_snd
    have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
      (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) (p, w)
      (g := Φ₂) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (deepPoint N T g a.1, a.2))
      ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt
        (by simp)) hG.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hG.fderiv] at hc
    rw [show q' = deepPoint N T g p from hd.symm]
    simp only [GLUB.baseDeriv, GLUB.flatDeriv]
    rw [(he (p, w) hO hg hm).mfderiv_eq]
    refine (ContinuousLinearMap.ext_iff.1 hc (u, (0 : Fin d → ℂ))).trans ?_
    rfl
  have hξp : ξ p = f₂ q' := hξ.self_of_nhdsWithin hp.1
  obtain ⟨-, -, hξt⟩ := fderivWithin_comp_stripPointAtCorner hp hlt hξ hf
  have hJs : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ : ℝ => Jbc q'.1 :=
    ⟨fun _ _ a w => hJ.1 q'.1 hq'.1 a w, hJ.2.comp ((contMDiff_const (c := q'.1)).prodMk
      contMDiff_snd).contMDiffOn fun a _ => ⟨hq'.1, mem_univ _⟩⟩
  have hA : DifferentiableAt ℝ (fun w => GLUB.chartA Φ₂ (fun _ => Jbc q'.1) (q', w)) (f₂ q') := by
    have h' := (GLUB.contDiffOn_chartA_and_chartB h.snd.isOpen_source h.snd.contMDiffOn
      h.snd.isInvertible hJs).1
    refine ((h'.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w (hw : w ∈ ball (0 : Fin d → ℂ) ρ) => ⟨hmem w hw, hq'.1⟩).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hsmall))).differentiableAt (by simp)
  refine ⟨?_, ?_, fun w => ?_⟩
  · rw [map_triangleRep, hξp, Continuation.map_memberRep]
    exact (hval _ (mem_ball_zero_iff.2 hsmall)).1
  · rw [frame_triangleRep, hξp, Continuation.frame_memberRep]
    exact (hval _ (mem_ball_zero_iff.2 hsmall)).2
  · rw [potential_triangleRep, hK, ← map_inv₀, scaleBy_conj]
    exact chartPotential_comp_holomorphic (P := Jbc q'.1) hsmall hξp hξt
      (fun a ha => h.snd.isInvertible _ (hmem a ha)) hval
      (fun a ha => ⟨by rw [hbase a ha, hQ1, map_add, map_smul, map_smul]; rfl,
        by rw [hbase a ha, hQ2, map_add, map_smul, map_smul]; rfl⟩)
      (fun a ha => GLUB.chartA_chartA (fun t ht => hJs.1 t ht) hq'.1
        (h.snd.isInvertible _ (hmem a ha))) hA
      (fun u => differentiableAt_fibreBase h.snd.isOpen_source h.snd.contMDiffOn
        h.snd.isInvertible (hmem _ (mem_ball_zero_iff.2 hsmall)) u) w

end FarFloer.Signs

end
