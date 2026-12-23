/-
A germ along a link with a bump crossing, straight near the double point.
-/
import Canon.Bridge.Proofs.Skein.CrossingField
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Lemmas.Skein.StripSurgery

/-!
# A germ adapted to a bump crossing

A link with the other part of the library's crossing, in an oriented manifold, has a germ of bands whose
widths are transversal to velocity and framing and which, near the two points over the origin of
the chart, is swept out exactly by the straight horizontal normals of the two lines.

## Main results

* `Skein.OtherBridge.exists_crossing_germ`: the germ.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Canon.ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
  {L : Canon.FramedLink I M} {K : Set (TangentBundle I M)}

/-- The normals have unit length. -/
theorem norm_sideVec {σ : Fin 2 → ℝ} {w : Fin 2} (hσ : σ w = 1 ∨ σ w = -1) :
    ‖sideVec σ w‖ = 1 := by
  fin_cases w <;> rcases hσ with h | h <;> simp_all [sideVec]

/-- Near the middles of both lines no point is near both. -/
theorem norm_sub_lt_unique {w w' : Fin 2} {q : EuclideanSpace ℝ (Fin 3)}
    (h : ‖q - crossingLine w 0‖ < 1 / 64) (h' : ‖q - crossingLine w' 0‖ < 1 / 64) : w' = w :=
  eq_of_norm_crossingLine_sub_lt (x := 0) (calc
    ‖crossingLine w' 0 - crossingLine w 0‖ =
        ‖(q - crossingLine w 0) - (q - crossingLine w' 0)‖ := by congr 1; abel
    _ ≤ ‖q - crossingLine w 0‖ + ‖q - crossingLine w' 0‖ := norm_sub_le _ _
    _ < 1 / 32 := by linarith)

/-- **The germ of a crossing.** -/
theorem exists_crossing_germ [SecondCountableTopology M]
    (hφ : Canon.Skein.IsPositiveEmbedding o φ) (hL : IsInterior L)
    (h : Canon.Skein.AgreesWith φ K Canon.Skein.crossingModel L) :
    ∃ (b : Fin L.numComponents → ℝ × ℝ → M) (ι : Fin 2 → Fin L.numComponents)
      (T : Fin 2 → ℝ → ℝ) (σ : Fin 2 → ℝ) (ρ δ : ℝ),
      IsBandGerm I b ∧ (∀ i t, b i (t, 0) = L.curve i t) ∧
      (∀ i t, LinearIndependent ℝ
        ![coreVel (I := I) b i t, framingVec L i t, coreWidth (I := I) b i t]) ∧
      0 < ρ ∧ ρ ≤ 1 / 64 ∧ 0 < δ ∧
      (∀ w, ContDiff ℝ ∞ (T w) ∧ (σ w = 1 ∨ σ w = -1) ∧
        (∀ x ∈ Icc (-ρ) ρ, L.curve (ι w) (T w x) = φ (crossingLine w x) ∧
          0 < σ w * deriv (T w) x ∧ |T w x - T w 0| < 1 / 8) ∧
        ∀ j t q, ‖q - crossingLine w 0‖ < ρ → L.curve j t = φ q →
          ∃ (x : ℝ) (m : ℤ), x ∈ Icc (-ρ) ρ ∧ q = crossingLine w x ∧ j = ι w ∧ t = T w x + m) ∧
      ∀ w i t q a, ‖q - crossingLine w 0‖ ≤ ρ / 2 → L.curve i t = φ q → |a| ≤ δ →
        b i (t, a) = φ (q + a • sideVec σ w) := by
  obtain ⟨hE, -⟩ := hφ.2.2
  have : Nonempty M := ⟨φ 0⟩
  obtain ⟨bL, hbL⟩ := exists_isGermOf hL
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, hjinj, hjimm, hπ, hπj⟩ :=
    exists_embedding_retraction (isCompact_cores hbL.1) (fun y hy => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact hbL.1.2.2.2.2 i s)
  have hγU : ∀ i t, L.curve i t ∈ U := fun i t => hKU (mem_iUnion.2 ⟨i, t, hbL.core i t⟩)
  obtain ⟨ι, T, σ, ρ, hρ, hρ64, hT⟩ := exists_crossing_parameters hφ h hU (fun y hy => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hy
    exact hγU i t)
  obtain ⟨w₀, hw₀, hw₀p, hw₀o⟩ := exists_positive_field hE o L
  have hbij := hφ.bijective_mfderiv
  -- the bumps and the straight pieces, on the manifold
  let η : ∀ w, ContDiffBump (crossingLine w 0) := fun w =>
    ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let Dφ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] E := fun q =>
    Canon.differential (𝓡 3) I φ q
  let χ : Fin 2 → M → ℝ := fun w y => extend φ (fun q => η w q) 0 y
  let F : Fin 2 → M × ℝ → Fin N → E × ℝ := fun w y => extend φ
    (fun q => η w q • (j (φ (q + y.2 • sideVec σ w)) - j (φ q))) 0 y.1
  let P : Fin 2 → M → E := fun w y => extend φ (fun q => η w q • Dφ q (sideVec σ w)) 0 y
  have hC : ∀ w, IsCompact (Metric.closedBall (crossingLine w 0) ρ) := fun w =>
    isCompact_closedBall _ _
  have hη0 : ∀ w q, q ∉ Metric.closedBall (crossingLine w 0) ρ → η w q = 0 := fun w q hq =>
    (η w).zero_of_le_dist (le_of_lt (by simpa using hq))
  have hjφ : ContDiff ℝ ∞ fun q => j (φ q) := (hj.comp hφ.2.1).contDiff
  have hFs : ∀ w, ContMDiff (I.prod 𝓘(ℝ)) 𝓘(ℝ, Fin N → E × ℝ) ∞ (F w) := fun w => by
    refine contMDiff_extend_zero_of_embedding (P := ℝ) hφ.2.1 hφ.1 hbij
      (f := fun p => η w p.1 • (j (φ (p.1 + p.2 • sideVec σ w)) - j (φ p.1))) ?_ (hC w) ?_
    · exact ((η w).contDiff.comp contDiff_fst).smul ((hjφ.comp
        (contDiff_fst.add (contDiff_snd.smul contDiff_const))).sub (hjφ.comp contDiff_fst))
    · intro q a hq
      simp [hη0 w q hq]
  have hχs : ∀ w, ContMDiff I 𝓘(ℝ) ∞ (χ w) := fun w =>
    (contMDiff_extend_zero_of_embedding (P := ℝ) hφ.2.1 hφ.1 hbij
      (f := fun p => η w p.1) ((η w).contDiff.comp contDiff_fst) (hC w)
      (fun q _ hq => hη0 w q hq)).comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
  -- where they live
  have hsupp : ∀ w y, χ w y ≠ 0 → ∃ q, ‖q - crossingLine w 0‖ < ρ ∧ y = φ q := by
    intro w y hy
    by_cases hr : y ∈ range φ
    · obtain ⟨q, rfl⟩ := hr
      refine ⟨q, ?_, rfl⟩
      by_contra hle
      exact hy (by simp only [χ, hφ.1.injective.extend_apply]
                   exact (η w).zero_of_le_dist (by simpa [dist_eq_norm] using hle))
    · exact absurd (extend_apply' _ _ _ hr) hy
  have hfar : ∀ {w w' : Fin 2} {q}, ‖q - crossingLine w 0‖ < ρ → w' ≠ w → χ w' (φ q) = 0 := by
    intro w w' q hq hne
    by_contra h0
    obtain ⟨q', hq', he⟩ := hsupp w' _ h0
    obtain rfl := hφ.1.injective he
    exact hne (norm_sub_lt_unique (hq.trans_le hρ64) (hq'.trans_le hρ64))
  have hF0 : ∀ w y, F w (y, 0) = 0 := fun w y => by
    by_cases hr : y ∈ range φ
    · obtain ⟨q, rfl⟩ := hr
      simp [F, hφ.1.injective.extend_apply]
    · exact extend_apply' _ _ _ hr
  -- the family in the space and its germ
  let J : M → E →L[ℝ] (Fin N → E × ℝ) := fun y => mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j y
  let c : Fin L.numComponents → ℝ → Fin N → E × ℝ := fun i t => j (L.curve i t)
  let g : Fin L.numComponents → ℝ → Fin N → E × ℝ := fun i t => J (L.curve i t) (w₀ i t)
  have hc : ∀ i, ContDiff ℝ ∞ (c i) := fun i => (hj.comp (L.contMDiff_curve i)).contDiff
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ) 𝓘(ℝ, Fin N → E × ℝ)).comp
      ((hj.contMDiff_tangentMap (by simp)).comp (hw₀ i))).contDiff
  let G : Fin L.numComponents → ℝ × ℝ → Fin N → E × ℝ := fun i p =>
    c i p.1 + p.2 • ((1 - χ 0 (L.curve i p.1) - χ 1 (L.curve i p.1)) • g i p.1) +
      F 0 (L.curve i p.1, p.2) + F 1 (L.curve i p.1, p.2)
  have hGs : ∀ i, ContDiff ℝ ∞ (G i) := by
    intro i
    have hγ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => L.curve i p.1 :=
      (L.contMDiff_curve i).comp (f := fun p : ℝ × ℝ => p.1) contDiff_fst.contMDiff
    have hFc : ∀ w, ContDiff ℝ ∞ fun p : ℝ × ℝ => F w (L.curve i p.1, p.2) := fun w =>
      ((hFs w).comp (hγ.prodMk contDiff_snd.contMDiff)).contDiff
    have hχc : ∀ w, ContDiff ℝ ∞ fun p : ℝ × ℝ => χ w (L.curve i p.1) := fun w =>
      ((hχs w).comp hγ).contDiff
    exact (((((hc i).comp contDiff_fst).add (contDiff_snd.smul (((contDiff_const.sub (hχc 0)).sub
      (hχc 1)).smul ((hg i).comp contDiff_fst)))).add (hFc 0)).add (hFc 1))
  have hper : ∀ i s a, G i (s + 1, a) = G i (s, a) := by
    intro i s a
    simp only [G, c, g, L.periodic_curve i s, hw₀p i s]
  have hG0 : ∀ i t, G i (t, 0) = c i t := fun i t => by simp [G, hF0]
  obtain ⟨δ₁, hδ₁, hGW⟩ := exists_pos_forall_mem (fun i (p : ℝ × ℝ × ℝ) => G i p.2)
    (fun i => (hGs i).continuous.comp continuous_snd) (fun i _ _ s a => hper i s a) hW
    (fun i _ _ s => by rw [hG0]; exact hjW ⟨_, hγU i s, rfl⟩)
  let δ₀ : ℝ := δ₁ / 2
  have hδ₀ : 0 < δ₀ := half_pos hδ₁
  let b : Fin L.numComponents → ℝ × ℝ → M := fun i p =>
    π (G i (p.1, δ₀ * StripSurgery.clamp (p.2 / δ₀)))
  have hclamp : ∀ a, |δ₀ * StripSurgery.clamp (a / δ₀)| ≤ δ₁ := fun a => by
    have hc := StripSurgery.abs_clamp_le (a / δ₀)
    rw [abs_mul, abs_of_pos hδ₀]
    simp only [δ₀] at *
    nlinarith
  have hsmall : ∀ {a : ℝ}, |a| ≤ δ₀ → δ₀ * StripSurgery.clamp (a / δ₀) = a := fun {a} ha => by
    rw [StripSurgery.clamp_of_abs_le]
    · field_simp
    · rw [abs_div, abs_of_pos hδ₀, div_le_iff₀ hδ₀]
      linarith
  have hbs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => G i (p.1, δ₀ * StripSurgery.clamp (p.2 / δ₀)) := by
      have := StripSurgery.contDiff_clamp
      exact (hGs i).comp (by fun_prop)
    exact hπ.comp_contMDiff h1.contMDiff fun p =>
      hGW i 0 (left_mem_Icc.2 zero_le_one) p.1 _ (hclamp p.2)
  have hb0 : ∀ i t, b i (t, 0) = L.curve i t := fun i t => by
    simp only [b, zero_div, StripSurgery.clamp, zero_mul, mul_zero, hG0]
    exact hπj _ (hγU i t)
  -- velocity and width
  let Wd : Fin L.numComponents → ℝ → E := fun i t =>
    (1 - χ 0 (L.curve i t) - χ 1 (L.curve i t)) • w₀ i t + P 0 (L.curve i t) + P 1 (L.curve i t)
  have hFd : ∀ w y, HasDerivAt (fun a => F w (y, a)) (J y (P w y)) 0 := by
    intro w y
    by_cases hr : y ∈ range φ
    · obtain ⟨q, rfl⟩ := hr
      have hline : HasDerivAt (fun a : ℝ => q + a • sideVec σ w) (sideVec σ w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (sideVec σ w)).const_add q
      have hd : HasDerivAt (fun a : ℝ => j (φ (q + a • sideVec σ w)))
          (J (φ q) (Dφ q (sideVec σ w))) 0 := by
        have hq : HasFDerivAt (fun p => j (φ p)) ((J (φ q)).comp (Dφ q)) q :=
          ((hj.mdifferentiableAt (x := φ q) (by simp)).hasMFDerivAt.comp q
            (hφ.2.1.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
        exact hq.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
      have h2 := (hd.sub_const (j (φ q))).const_smul (η w q)
      simp only [F, P, hφ.1.injective.extend_apply, map_smul]
      exact h2
    · simp only [F, P, extend_apply' _ _ _ hr, Pi.zero_apply, map_zero]
      exact hasDerivAt_const _ _
  have hder : ∀ i t, coreVel (I := I) b i t = (Canon.curveVelocity I (L.curve i) t : E) ∧
      coreWidth (I := I) b i t = Wd i t := by
    intro i t
    refine ⟨?_, ?_⟩
    · rw [coreVel_eq_curveVelocity i (hbs i) t, show (fun r => b i (r, 0)) = L.curve i from
        funext (hb0 i)]
    · have hG2 : HasDerivAt (fun a => G i (t, a)) (J (L.curve i t) (Wd i t)) 0 := by
        have h1 := (((hasDerivAt_id (0 : ℝ)).smul_const
          ((1 - χ 0 (L.curve i t) - χ 1 (L.curve i t)) • g i t)).const_add (c i t)).add
            (hFd 0 (L.curve i t)) |>.add (hFd 1 (L.curve i t))
        simp only [Wd, map_add, map_smul]
        refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun a => rfl)
        simp [g]
      have hG3 : HasDerivAt (fun a => G i (t, δ₀ * StripSurgery.clamp (a / δ₀)))
          (J (L.curve i t) (Wd i t)) 0 := by
        refine hG2.congr_of_eventuallyEq ?_
        filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ₀] with a ha
        rw [hsmall (by simpa using ha)]
      let Lw : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
      have hm := ((hbs i).mdifferentiableAt (x := ((t, 0) : ℝ × ℝ)) (by simp)).hasMFDerivAt.comp
        (f := fun a : ℝ => ((t, a) : ℝ × ℝ)) (0 : ℝ)
        (hasFDerivAt_prodMk_right t 0).hasMFDerivAt
      have hp : HasMFDerivAt 𝓘(ℝ) I (fun a => π (G i (t, δ₀ * StripSurgery.clamp (a / δ₀)))) 0
          ((mfderiv 𝓘(ℝ, Fin N → E × ℝ) I π (c i t)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (J (L.curve i t) (Wd i t)))) := by
        have hπd : MDifferentiableAt 𝓘(ℝ, Fin N → E × ℝ) I π (c i t) :=
          (hπ.contMDiffAt (hW.mem_nhds (hjW ⟨_, hγU i t, rfl⟩))).mdifferentiableAt (by simp)
        have e : G i (t, δ₀ * StripSurgery.clamp ((0 : ℝ) / δ₀)) = c i t := by
          rw [hsmall (by simpa using hδ₀.le), hG0]
        rw [← e] at hπd ⊢
        exact hπd.hasMFDerivAt.comp (f := fun a => G i (t, δ₀ * StripSurgery.clamp (a / δ₀)))
          (0 : ℝ) hG3.hasFDerivAt.hasMFDerivAt
      have := DFunLike.congr_fun (hm.mfderiv.symm.trans hp.mfderiv) (1 : ℝ)
      refine this.trans ?_
      show mfderiv 𝓘(ℝ, Fin N → E × ℝ) I π (j (L.curve i t))
        ((1 : ℝ) • J (L.curve i t) (Wd i t)) = _
      rw [one_smul]
      exact mfderiv_leftInverse_apply hj hU hW hπ hjW hπj (hγU i t) _
  -- positivity
  have hpos : ∀ i t, Canon.IsPositiveFrame (o.orient (L.curve i t)) (Canon.frameTriple hE
      (Canon.curveVelocity I (L.curve i) t : E) (framingVec L i t) (Wd i t)) := by
    intro i t
    by_cases hz : ∃ w, χ w (L.curve i t) ≠ 0
    · obtain ⟨w, hw⟩ := hz
      obtain ⟨q, hq, hqy⟩ := hsupp w _ hw
      obtain ⟨-, hσ, -, hrun, huniq⟩ := hT w
      obtain ⟨x, m, hx, rfl, rfl, rfl⟩ := huniq i t q hq hqy
      have hxlt : |x| < ρ := lt_of_le_of_lt
        (by simpa using PiLp.norm_apply_le (crossingLine w x - crossingLine w 0) (lineAxis w)) hq
      obtain ⟨-, hd, -⟩ := hrun x hx
      -- velocity
      have hTd : HasDerivAt (fun y => T w y + (m : ℝ)) (deriv (T w) x) x :=
        ((hT w).1.differentiable (by simp) x).hasDerivAt.add_const _
      have hv1 := ((L.contMDiff_curve (ι w)).mdifferentiableAt (x := T w x + (m : ℝ))
        (by simp)).hasMFDerivAt.comp (f := fun y => T w y + (m : ℝ)) x hTd.hasFDerivAt.hasMFDerivAt
      have hv2 : HasMFDerivAt 𝓘(ℝ) I (fun y => φ (crossingLine w y)) x
          ((mfderiv (𝓡 3) I φ (crossingLine w x)).comp
            ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv (crossingLine w) x))) :=
        (hφ.2.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
          ((contDiff_crossingLine w).differentiable (by simp) x).hasDerivAt.hasFDerivAt.hasMFDerivAt
      have hev : (fun y => φ (crossingLine w y)) =ᶠ[𝓝 x]
          (L.curve (ι w) ∘ fun y => T w y + (m : ℝ)) := by
        filter_upwards [(continuous_abs.continuousAt (x := x)).eventually_lt continuousAt_const hxlt]
          with y hy
        have hp := (L.periodic_curve (ι w)).int_mul m (T w y)
        rw [mul_one] at hp
        exact ((hrun y (abs_le.1 hy.le)).1.symm.trans hp.symm)
      have hvel := DFunLike.congr_fun
        (hv1.mfderiv.symm.trans ((hv2.congr_of_eventuallyEq hev.symm).mfderiv)) (1 : ℝ)
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := Dφ (crossingLine w x)
      have hvel' : deriv (T w) x • (Canon.curveVelocity I (L.curve (ι w)) (T w x + m) : E) =
          D (deriv (crossingLine w) x) := by
        let A : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I (L.curve (ι w)) (T w x + m)
        have : A ((1 : ℝ) • deriv (T w) x) = D ((1 : ℝ) • deriv (crossingLine w) x) := hvel
        rw [one_smul, one_smul, ← mul_one (deriv (T w) x), ← smul_eq_mul, map_smul] at this
        exact this
      have hd0 : deriv (T w) x ≠ 0 := fun h0 => by simp [h0] at hd
      have hvel'' : (Canon.curveVelocity I (L.curve (ι w)) (T w x + m) : E) =
          D ((deriv (T w) x)⁻¹ • deriv (crossingLine w) x) := by
        rw [map_smul, ← hvel']
        exact (inv_smul_smul₀ hd0 _).symm
      -- framing
      have hv : framingVec L (ι w) (T w x + m) = D Canon.Skein.vertical := by
        have hmem : L.band (ι w) (T w x + m) ∈ L.support := mem_iUnion.2 ⟨_, _, rfl⟩
        rw [h.2] at hmem
        have hb := mem_modelBox_of_norm_sub_lt (hq.trans_le (hρ64.trans (by norm_num)))
        rcases hmem with hK | ⟨p, hp, hpe⟩
        · exact (h.1.notMem_of_mem_left ⟨_, hK, rfl⟩ ⟨_, hb, hqy.symm⟩).elim
        · have hpq : p = crossingLine w x := hφ.1.injective
            ((congrArg Bundle.TotalSpace.proj hpe).trans hqy)
          subst hpq
          show (L.band (ι w) (T w x + m)).2 = _
          rw [← hpe]
          rfl
      have hc : 0 < (deriv (T w) x)⁻¹ * σ w := by
        rw [inv_mul_eq_div]
        rcases hσ with hs | hs <;> rw [hs] at hd ⊢
        · exact div_pos one_pos (by linarith)
        · exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
      have hn := isPositiveFrame_sideVec hE hφ σ w x hc
      set y := L.curve (ι w) (T w x + m) with hy
      have hcv := Canon.convex_setOf_isPositiveFrame hE (o.orient y)
        (Canon.curveVelocity I (L.curve (ι w)) (T w x + m) : E)
        (framingVec L (ι w) (T w x + m))
      have hn' : D (sideVec σ w) ∈ {z | Canon.IsPositiveFrame (o.orient y) (Canon.frameTriple hE
          (Canon.curveVelocity I (L.curve (ι w)) (T w x + m) : E)
          (framingVec L (ι w) (T w x + m)) z)} := by
        show Canon.IsPositiveFrame _ _
        rw [hvel'', hv, hqy]
        exact hn
      have hχ : χ w y = η w (crossingLine w x) := by simp [χ, hqy, hφ.1.injective.extend_apply]
      have hP : P w y = η w (crossingLine w x) • D (sideVec σ w) := by
        simp only [P, hqy, hφ.1.injective.extend_apply]
        rfl
      have hother : ∀ w', w' ≠ w → χ w' y = 0 ∧ P w' y = 0 := fun w' hw' => by
        have h0 : χ w' y = 0 := hqy ▸ hfar hq hw'
        simp only [χ, hqy, hφ.1.injective.extend_apply] at h0
        simp [χ, P, hqy, hφ.1.injective.extend_apply, h0]
      have key := hcv (hw₀o (ι w) (T w x + m)) hn'
        (a := 1 - η w (crossingLine w x)) (b := η w (crossingLine w x))
        (sub_nonneg.2 (η w).le_one) (η w).nonneg (sub_add_cancel _ _)
      fin_cases w <;> simp only [Wd, ← hy] <;> simp only [Fin.zero_eta, Fin.mk_one] at *
      · simpa [(hother 1 (by decide)).1, (hother 1 (by decide)).2, hχ, hP] using key
      · simpa [(hother 0 (by decide)).1, (hother 0 (by decide)).2, hχ, hP] using key
    · push Not at hz
      have hP0 : ∀ w, P w (L.curve i t) = 0 := fun w => by
        by_cases hr : L.curve i t ∈ range φ
        · obtain ⟨q, hq⟩ := hr
          have := hz w
          simp only [χ, ← hq, hφ.1.injective.extend_apply] at this
          simp [P, ← hq, hφ.1.injective.extend_apply, this]
        · exact extend_apply' _ _ _ hr
      simpa [Wd, hz 0, hz 1, hP0] using hw₀o i t
  have hli : ∀ i t, LinearIndependent ℝ
      ![coreVel (I := I) b i t, framingVec L i t, coreWidth (I := I) b i t] := fun i t => by
    rw [(hder i t).1, (hder i t).2]
    exact linearIndependent_of_isPositiveFrame hE (hpos i t)
  refine ⟨b, ι, T, σ, ρ, min δ₀ (ρ / 3), isBandGerm_of_linearIndependent hbs (fun i s a => ?_)
      (fun i t => ?_) (fun i k s t hst => ?_) (fun i s => ?_), hb0, hli, hρ, hρ64,
    lt_min hδ₀ (by positivity), fun w => ⟨(hT w).1, (hT w).2.1, (hT w).2.2.2.1, (hT w).2.2.2.2⟩,
    fun w i t q a hq hiq ha => ?_⟩
  · simp only [b, hper]
  · have hl := (hli i t).comp ![0, 2] (by decide)
    convert hl using 1
    funext k
    fin_cases k <;> rfl
  · rw [hb0, hb0] at hst
    exact L.isFramedLinkBand.injective i k s t hst
  · rw [hb0]
    exact hL _ (L.proj_band_mem_image i s)
  · have hn := norm_sideVec (hT w).2.1
    have hq' : ‖q - crossingLine w 0‖ < ρ := lt_of_le_of_lt hq (by linarith)
    have hqa : ‖q + a • sideVec σ w - crossingLine w 0‖ < ρ := by
      calc ‖q + a • sideVec σ w - crossingLine w 0‖
          = ‖(q - crossingLine w 0) + a • sideVec σ w‖ := by congr 1; abel
        _ ≤ ‖q - crossingLine w 0‖ + ‖a • sideVec σ w‖ := norm_add_le _ _
        _ < ρ := by
          rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
          linarith [ha.trans (min_le_right _ _)]
    have h1 : η w q = 1 := (η w).one_of_mem_closedBall (mem_closedBall_iff_norm.2 hq)
    have h0 : ∀ w', w' ≠ w → χ w' (φ q) = 0 ∧ F w' (φ q, a) = 0 := fun w' hw' => by
      have h0 := hfar hq' hw'
      simp only [χ, hφ.1.injective.extend_apply] at h0
      simp [χ, F, hφ.1.injective.extend_apply, h0]
    have hG : G i (t, a) = j (φ (q + a • sideVec σ w)) := by
      have hw1 : χ w (φ q) = 1 ∧ F w (φ q, a) = j (φ (q + a • sideVec σ w)) - j (φ q) := by
        simp [χ, F, hφ.1.injective.extend_apply, h1]
      simp only [G, c, hiq]
      fin_cases w
      · simp_all
      · simp_all
    show π (G i (t, δ₀ * StripSurgery.clamp (a / δ₀))) = _
    rw [hsmall (ha.trans (min_le_left _ _)), hG]
    exact hπj _ ((hT w).2.2.1 _ hqa)

end Skein.OtherBridge
