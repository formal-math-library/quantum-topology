/-
A framing field along bands with a flat crossing, vertical in the middle of its chart.
-/
import Canon.Bridge.Proofs.Skein.ChartIsotopy
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Bridge.Proofs.Skein.CrossingField
import Canon.Bridge.Proofs.Skein.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Frame
import Canon.Skein.Module

/-!
# A vertical field along bands with a flat crossing

Bands which cross flatly in a coordinate ball get a field of vectors along their cores, across
velocity and width everywhere, which inside the ball is twice the vertical vector.  Outside the
ball it is a positive or negative normal, the sign being constant on every band.

## Main results

* `Skein.OtherBridge.exists_core_of_mem_ball`: the cores in the ball are the middles of the two
  strips.
* `Skein.OtherBridge.exists_crossing_framing`: the field.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

open Canon.Skein (IsPositiveEmbedding vertical triple)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A cut-off of space: one on the cube of half-side `13/5`, zero off that of half-side `29/10`. -/
def ballCut (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.smoothTransition ((841 / 100 - q 0 ^ 2) * (100 / 165)) *
    Real.smoothTransition ((841 / 100 - q 1 ^ 2) * (100 / 165)) *
    Real.smoothTransition ((841 / 100 - q 2 ^ 2) * (100 / 165))

/-- The cut-off is smooth. -/
theorem contDiff_ballCut : ContDiff ℝ ∞ ballCut := by
  have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  unfold ballCut
  fun_prop

/-- The cut-off takes values in the unit interval. -/
theorem ballCut_mem (q : EuclideanSpace ℝ (Fin 3)) : ballCut q ∈ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg
  have h1 := Real.smoothTransition.le_one
  exact ⟨mul_nonneg (mul_nonneg (h0 _) (h0 _)) (h0 _),
    mul_le_one₀ (mul_le_one₀ (h1 _) (h0 _) (h1 _)) (h0 _) (h1 _)⟩

/-- The cut-off is one in the middle. -/
theorem ballCut_eq_one {q : EuclideanSpace ℝ (Fin 3)} (h : ∀ k, |q k| ≤ 13 / 5) :
    ballCut q = 1 := by
  have key : ∀ k, Real.smoothTransition ((841 / 100 - q k ^ 2) * (100 / 165)) = 1 := fun k =>
    Real.smoothTransition.one_of_one_le (by
      nlinarith [sq_le_sq' (abs_le.1 (h k)).1 (abs_le.1 (h k)).2])
  simp [ballCut, key]

/-- The cut-off vanishes outside the cube of half-side `29/10`. -/
theorem abs_le_of_ballCut_ne_zero {q : EuclideanSpace ℝ (Fin 3)} (h : ballCut q ≠ 0) (k : Fin 3) :
    |q k| ≤ 29 / 10 := by
  by_contra hk
  push Not at hk
  have h0 : Real.smoothTransition ((841 / 100 - q k ^ 2) * (100 / 165)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      nlinarith [sq_abs (q k), abs_nonneg (q k)])
  apply h
  fin_cases k <;> simp_all [ballCut]

/-- The cores in the ball are the middles of the two strips of the crossing. -/
theorem exists_core_of_mem_ball {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hinj : InjOn φ standardBall)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * r) = φ (overStrip (x, r)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * r) = φ (underStrip (y, r)))
    (hcross : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {i : Fin n} {s : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall)
    (h : b i (s, 0) = φ q) :
    (i = i₁ ∧ ∃ x ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₁ + c₁ * x + k ∧ q = overStrip (x, 0)) ∨
      (i = i₂ ∧ ∃ y ∈ Icc (-3 : ℝ) 3, ∃ k : ℤ, s = t₂ + c₂ * y + k ∧ q = underStrip (y, 0)) := by
  have hmem : φ q ∈ bandSet b ∩ φ '' standardBall :=
    ⟨⟨i, s, 0, by simp, h⟩, q, hq, rfl⟩
  rw [hcross] at hmem
  obtain ⟨p, ⟨hp, hpb⟩, hpq⟩ := hmem
  obtain rfl := hinj hpb hq hpq
  have habs : ∀ {e r : ℝ}, |e| = 1 → |r| ≤ 1 → |e * r| ≤ 1 := fun he hr => by
    rw [abs_mul, he, one_mul]; exact hr
  rcases hp with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · have hx : p 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hpb 0)
    have hr : (4 * p 1) ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at h1; constructor <;> linarith [h1.1, h1.2]
    have hp' : overStrip (p 0, 4 * p 1) = p := by
      ext k; fin_cases k <;> simp [overStrip, h2]
    obtain ⟨rfl, ht, k, hk⟩ := hb.2.2.2.1 i₁ i (t₁ + c₁ * p 0) (e₁ * (4 * p 1)) s 0
      (habs he₁ (abs_le.2 hr)) (by simp) (by rw [hover _ hx _ hr, hp', h])
    have hp1 : 4 * p 1 = 0 :=
      (mul_eq_zero.1 ht).resolve_left (fun he => by rw [he, abs_zero] at he₁; norm_num at he₁)
    exact .inl ⟨rfl, p 0, hx, k, hk, by rw [← hp1]; exact hp'.symm⟩
  · have hy : p 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 (hpb 1)
    have hr : (4 * p 0) ∈ Icc (-1 : ℝ) 1 := by
      rw [abs_le] at h0; constructor <;> linarith [h0.1, h0.2]
    have hp' : underStrip (p 1, 4 * p 0) = p := by
      ext k; fin_cases k <;> simp [underStrip, h2]
    obtain ⟨rfl, ht, k, hk⟩ := hb.2.2.2.1 i₂ i (t₂ + c₂ * p 1) (e₂ * (4 * p 0)) s 0
      (habs he₂ (abs_le.2 hr)) (by simp) (by rw [hunder _ hy _ hr, hp', h])
    have hp0 : 4 * p 0 = 0 :=
      (mul_eq_zero.1 ht).resolve_left (fun he => by rw [he, abs_zero] at he₂; norm_num at he₂)
    exact .inr ⟨rfl, p 1, hy, k, hk, by rw [← hp0]; exact hp'.symm⟩

/-- The differential of a map which near a point is a map of space read through a chart. -/
theorem mfderiv_of_eventuallyEq_space {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) I ∞ φ) {g : ℝ × ℝ → M} {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {p : ℝ × ℝ} (hg : g =ᶠ[𝓝 p] φ ∘ f) (hf : DifferentiableAt ℝ f p) (v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I g p v : E) =
      Canon.differential (𝓡 3) I φ (f p) (fderiv ℝ f p v) := by
  have hd := ((hφ.mdifferentiableAt (x := f p) (by simp)).hasMFDerivAt.comp p
    hf.hasFDerivAt.hasMFDerivAt).mfderiv
  exact (DFunLike.congr_fun hg.mfderiv_eq v).trans (DFunLike.congr_fun hd v)

/-- A coordinate of a derivative is the derivative of the coordinate. -/
theorem fderiv_coord {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) {k : Fin 3} {G : ℝ × ℝ →L[ℝ] ℝ}
    (h : HasFDerivAt (fun q => f q k) G p) (v : ℝ × ℝ) : fderiv ℝ f p v k = G v :=
  DFunLike.congr_fun
    (((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp p hf.hasFDerivAt).unique h) v

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {o : Canon.ManifoldOrientation I M}

/-- Frames of positive determinant go to positive frames. -/
theorem isPositiveFrame_differential (hE : finrank ℝ E = 3)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    (q a b c : EuclideanSpace ℝ (Fin 3))
    (h : 0 < a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0)) :
    Canon.IsPositiveFrame (o.orient (φ q)) (triple hE (Canon.differential (𝓡 3) I φ q a)
      (Canon.differential (𝓡 3) I φ q b) (Canon.differential (𝓡 3) I φ q c)) := by
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  refine ((hφ.isOrientationPreserving q).isPositiveFrame_frameTriple
    (h := h3) (h' := hE) a b c).2 ?_
  show Canon.IsPositiveFrame (Canon.euclideanOrientation 3) _
  rw [Canon.euclideanOrientation, Canon.Basis.isPositiveFrame_orientation,
    Module.Basis.det_reindex]
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply,
    Canon.frameTriple]
  linarith

omit [FiniteDimensional ℝ E] in
/-- A smooth combination of smooth fields along a curve is smooth. -/
theorem contMDiffAt_smul_add_smul {γ : ℝ → M} {f g : ℝ → E} {s : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t => (⟨γ t, f t⟩ : TangentBundle I M)) s)
    (hg : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t => (⟨γ t, g t⟩ : TangentBundle I M)) s)
    {a b : ℝ → ℝ} (ha : ContDiffAt ℝ ∞ a s) (hb : ContDiffAt ℝ ∞ b s) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun t => (⟨γ t, a t • f t + b t • g t⟩ : TangentBundle I M)) s := by
  set x := γ s
  rw [Bundle.contMDiffAt_totalSpace] at hf hg ⊢
  refine ⟨hf.1, ?_⟩
  set e := trivializationAt E (TangentSpace I : M → Type _) x
  have hγ : ContinuousAt γ s := hf.1.continuousAt
  have hbase : ∀ᶠ t in 𝓝 s, γ t ∈ e.baseSet :=
    hγ.eventually (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x))
  refine ((ha.contMDiffAt.smul hf.2).add (hb.contMDiffAt.smul hg.2)).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with t ht
  show (e ⟨γ t, a t • f t + b t • g t⟩).2 = a t • (e ⟨γ t, f t⟩).2 + b t • (e ⟨γ t, g t⟩).2
  have hl := e.linear ℝ ht
  exact (hl.map_add _ _).trans (congrArg₂ (· + ·) (hl.map_smul _ _) (hl.map_smul _ _))

variable [T2Space M]

/-- **The field of a flat crossing.** -/
theorem exists_crossing_framing (hE : finrank ℝ E = 3) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1)
    (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * r) = φ (overStrip (x, r)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * r) = φ (underStrip (y, r)))
    (hcross : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hside : i₁ = i₂ → c₁ * e₁ * (c₂ * e₂) < 0) :
    ∃ V : M → E,
      (∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 13 / 5) →
        V (φ q) = Canon.differential (𝓡 3) I φ q ((2 : ℝ) • vertical)) ∧
      (∀ i, ContMDiff 𝓘(ℝ) I.tangent ∞
        fun s => (⟨b i (s, 0), V (b i (s, 0))⟩ : TangentBundle I M)) ∧
      ∀ i s, LinearIndependent ℝ
        ![coreVel (I := I) b i s, V (b i (s, 0)), coreWidth (I := I) b i s] := by
  classical
  have hsign : ∀ {x : ℝ}, x ≠ 0 → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < e * x := fun {x} hx => by
    rcases hx.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have he₁0 : e₁ ≠ 0 := fun h => by rw [h, abs_zero] at he₁; norm_num at he₁
  have he₂0 : e₂ ≠ 0 := fun h => by rw [h, abs_zero] at he₂; norm_num at he₂
  obtain ⟨σ₁, hσ₁, hσ₁p⟩ := hsign (mul_ne_zero hc₁ he₁0)
  obtain ⟨σ₂, hσ₂, hσ₂p⟩ := hsign (neg_ne_zero.2 (mul_ne_zero hc₂ he₂0))
  let ε : Fin n → ℝ := fun i => if i = i₁ then σ₁ else if i = i₂ then σ₂ else 1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    simp only [ε]; split_ifs <;> simp [hσ₁, hσ₂]
  have hε₁ : 0 < ε i₁ * (c₁ * e₁) := by simpa [ε] using hσ₁p
  have hε₂ : ε i₂ * (c₂ * e₂) < 0 := by
    by_cases h : i₂ = i₁
    · have := hside h.symm
      simp only [ε, h, if_true]
      rcases hσ₁ with rfl | rfl <;> nlinarith
    · simp only [ε, h, if_false, if_true]
      nlinarith
  -- the normals
  obtain ⟨hband, -⟩ := exists_isGermOf_of_isBandGerm hb.isBandGerm
  choose q hq hqper hqproj hqpos using fun i => Canon.Skein.exists_positive_normal hE o
    (hband.smooth i) (hband.periodic i) (hband.independent i)
  let Qi : Fin n → ℝ → E := fun i t => (q i t).2
  let core : Fin n × ℝ → M := fun p => b p.1 (p.2, 0)
  have hfac : FactorsThrough (fun p : Fin n × ℝ => ε p.1 • Qi p.1 p.2) core := by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    obtain ⟨rfl, -, k, rfl⟩ := hb.2.2.2.1 i j s 0 t 0 (by simp) (by simp) h
    have := (hqper i).int_mul k s
    rw [mul_one] at this
    simp only [Qi]
    rw [this]
  let χ : M → ℝ := extend φ ballCut 0
  let P : M → E := fun x => Canon.differential (𝓡 3) I φ (invFun φ x) ((2 : ℝ) • vertical)
  let Q : M → E := extend core (fun p => ε p.1 • Qi p.1 p.2) 0
  let V : M → E := fun x => χ x • P x + (1 - χ x) • Q x
  have hψ : ∀ p, invFun φ (φ p) = p := leftInverse_invFun hφ.1.injective
  have hχφ : ∀ p, χ (φ p) = ballCut p := fun p => hφ.1.injective.extend_apply _ _ p
  have hQ : ∀ i s, Q (b i (s, 0)) = ε i • Qi i s := fun i s => hfac.extend_apply 0 (i, s)
  have hC : IsCompact {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 29 / 10} := by
    have h : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| ≤ 29 / 10} =
        (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-(29 / 10)) (29 / 10)) := by
      ext p
      simp [abs_le, Pi.le_def, forall_and]
    rw [h]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hχs : ContMDiff I 𝓘(ℝ) ∞ χ :=
    (contMDiff_extend_zero_of_embedding (P := ℝ) hφ.2.1 hφ.1 hφ.bijective_mfderiv
      (f := fun p => ballCut p.1) (contDiff_ballCut.comp contDiff_fst) hC
      (fun p _ hp => by_contra fun h0 => hp fun k => abs_le_of_ballCut_ne_zero h0 k)).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
  refine ⟨V, fun p hp => ?_, fun i s => ?_, fun i s => ?_⟩
  · simp only [V, P, hχφ, hψ, ballCut_eq_one hp]
    simp
  · let γ : ℝ → M := fun t => b i (t, 0)
    have hγ : ContMDiff 𝓘(ℝ) I ∞ γ :=
      (hb.1 i).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (ContDiff.contMDiff (by fun_prop))
    have hN : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t => (⟨γ t, Qi i t⟩ : TangentBundle I M)) s :=
      (hq i s).congr_of_eventuallyEq (Eventually.of_forall fun t =>
        Bundle.TotalSpace.ext (hqproj i t).symm (heq_of_eq rfl))
    have hQN : ∀ t, Q (γ t) = ε i • Qi i t := hQ i
    have hχγ : ContDiffAt ℝ ∞ (fun t => χ (γ t)) s := (hχs.comp hγ).contDiff.contDiffAt
    by_cases hr : γ s ∈ range φ
    · have hP : ContMDiffAt 𝓘(ℝ) I.tangent ∞
          (fun t => (⟨γ t, P (γ t)⟩ : TangentBundle I M)) s := by
        obtain ⟨p, hp⟩ := hr
        have hinv : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ (fun t => invFun φ (γ t)) s :=
          ((hp ▸ Canon.contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv p) :
            ContMDiffAt I (𝓡 3) ∞ (invFun φ) (γ s))).comp s (hγ s)
        have hpt : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞ (fun t =>
            (⟨invFun φ (γ t), (2 : ℝ) • vertical⟩ :
              TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) s := by
          rw [Bundle.contMDiffAt_totalSpace]
          exact ⟨hinv, by simpa using contMDiffAt_const⟩
        refine (((hφ.2.1.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffAt).comp s
          hpt).congr_of_eventuallyEq ?_
        filter_upwards [hγ.continuous.continuousAt.eventually
          (hφ.1.isOpen_range.mem_nhds ⟨p, hp⟩)] with t ht
        exact Bundle.TotalSpace.ext (invFun_eq ht).symm (heq_of_eq rfl)
      refine (contMDiffAt_smul_add_smul hP hN hχγ
        (b := fun t => (1 - χ (γ t)) * ε i)
        ((contDiffAt_const.sub hχγ).mul contDiffAt_const)).congr_of_eventuallyEq ?_
      refine Eventually.of_forall fun t => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show V (γ t) = _
      simp only [V, hQN, smul_smul]
    · have hfar : ∀ᶠ t in 𝓝 s, χ (γ t) = 0 := by
        filter_upwards [hγ.continuous.continuousAt.eventually
          ((hC.image hφ.2.1.continuous).isClosed.isOpen_compl.mem_nhds
            (fun h => hr (image_subset_range _ _ h)))] with t ht
        by_contra h0
        by_cases ht' : γ t ∈ range φ
        · obtain ⟨p, hp⟩ := ht'
          rw [← hp, hχφ] at h0
          exact ht ⟨p, fun k => abs_le_of_ballCut_ne_zero h0 k, hp⟩
        · exact h0 (extend_apply' _ _ _ ht')
      refine (contMDiffAt_smul_add_smul hN hN (a := fun _ => ε i) (b := fun _ => 0)
        contDiffAt_const contDiffAt_const).congr_of_eventuallyEq ?_
      filter_upwards [hfar] with t ht
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show V (γ t) = ε i • Qi i t + (0 : ℝ) • Qi i t
      simp only [V, hQN, ht]
      module
  · set x := b i (s, 0)
    let vel : E := coreVel (I := I) b i s
    let wid : E := coreWidth (I := I) b i s
    have hQpos : Canon.IsPositiveFrame (o.orient x) (triple hE vel wid (Qi i s)) := by
      simp only [vel, coreVel_eq_curveVelocity i (hb.1 i) s]
      exact hqpos i s
    have hPpos : χ x ≠ 0 → Canon.IsPositiveFrame (o.orient x) (triple hE vel wid (ε i • P x)) := by
      intro h0
      obtain ⟨p, hp⟩ : x ∈ range φ := by_contra fun hn => h0 (extend_apply' _ _ _ hn)
      rw [← hp, hχφ] at h0
      have hball : p ∈ standardBall := fun k =>
        (abs_le_of_ballCut_ne_zero h0 k).trans (by norm_num)
      -- near the point the band is a strip of the crossing
      have key : ∀ (S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (t₀ c₀ e₀ : ℝ) (y : ℝ) (k : ℤ),
          c₀ ≠ 0 → |e₀| = 1 → |y| < 3 → ContDiff ℝ ∞ S → s = t₀ + c₀ * y + k → p = S (y, 0) →
          (∀ u ∈ Icc (-3 : ℝ) 3, ∀ r ∈ Icc (-1 : ℝ) 1,
            b i (t₀ + c₀ * u, e₀ * r) = φ (S (u, r))) →
          ∀ v : ℝ × ℝ, ∃ w : EuclideanSpace ℝ (Fin 3),
            (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) v : E) = Canon.differential (𝓡 3) I φ p w ∧
            ∀ (l : Fin 3) (α β : ℝ), (∀ z, S z l = α * z.1 + β * z.2) →
              w l = α * (c₀⁻¹ * v.1) + β * (e₀ * v.2) := by
        intro S t₀ c₀ e₀ y k hc he hy hS hs hpS hb' v
        let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z =>
          S (c₀⁻¹ * (z.1 - k - t₀), e₀ * z.2)
        have harg : c₀⁻¹ * (s - k - t₀) = y := by rw [hs]; field_simp; ring
        have hfs : f (s, 0) = p := by simp [f, harg, hpS]
        have hf : DifferentiableAt ℝ f (s, 0) :=
          ((hS.differentiable (by simp)).comp (by fun_prop : Differentiable ℝ fun z : ℝ × ℝ =>
            ((c₀⁻¹ * (z.1 - k - t₀), e₀ * z.2) : ℝ × ℝ))).differentiableAt
        have hev : b i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] φ ∘ f := by
          have h1 : ∀ᶠ z in 𝓝 ((s, 0) : ℝ × ℝ), |c₀⁻¹ * (z.1 - k - t₀)| < 3 :=
            (isOpen_lt (by fun_prop) continuous_const).mem_nhds
              (show |c₀⁻¹ * (s - k - t₀)| < 3 by rw [harg]; exact hy)
          have h2 : ∀ᶠ z in 𝓝 ((s, 0) : ℝ × ℝ), |e₀ * z.2| < 1 :=
            (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
          filter_upwards [h1, h2] with z hz1 hz2
          have := hb' _ (abs_le.1 hz1.le) _ (abs_le.1 hz2.le)
          simp only [comp_apply, f, ← this]
          have hee : e₀ * (e₀ * z.2) = z.2 := by
            rcases (abs_eq (zero_le_one' ℝ)).1 he with h | h <;> rw [h] <;> ring
          rw [hee, show t₀ + c₀ * (c₀⁻¹ * (z.1 - k - t₀)) = z.1 - k by field_simp; ring]
          have hper : Periodic (fun u => b i (u, z.2)) 1 := fun u => hb.2.1 i u z.2
          exact ((hper.sub_int_mul_eq k).symm.trans (by simp))
        refine ⟨fderiv ℝ f (s, 0) v, by rw [mfderiv_of_eventuallyEq_space hφ.2.1 hev hf, hfs],
          fun l α β hl => ?_⟩
        refine fderiv_coord hf (k := l) (G := (α * c₀⁻¹) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (β * e₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) ?_ v |>.trans (by simp; ring)
        have : (fun z : ℝ × ℝ => f z l) =
            fun z => (α * c₀⁻¹) * z.1 + (β * e₀) * z.2 + (-(α * c₀⁻¹) * (k + t₀)) := by
          funext z; simp only [f, hl]; ring
        rw [this]
        exact ((hasFDerivAt_fst.const_mul _).add (hasFDerivAt_snd.const_mul _)).add_const _
      rw [show P x = Canon.differential (𝓡 3) I φ p ((2 : ℝ) • vertical) by
        simp only [P, ← hp, hψ], ← map_smul, ← hp]
      rcases exists_core_of_mem_ball hb hφ.1.injective.injOn he₁ he₂ hover hunder hcross hball
        hp.symm with ⟨rfl, y, -, k, hs, hpy⟩ | ⟨rfl, y, -, k, hs, hpy⟩
      · have hy : |y| < 3 := lt_of_le_of_lt (by
          simpa [hpy, overStrip] using abs_le_of_ballCut_ne_zero h0 0) (by norm_num)
        have hS : ContDiff ℝ ∞ overStrip := by
          refine contDiff_euclidean.2 fun l => ?_
          have := contDiff_hill
          fin_cases l <;> simp [overStrip] <;> fun_prop
        have hk := key overStrip t₁ c₁ e₁ y k hc₁ he₁ hy hS hs hpy hover
        obtain ⟨a, ha, ha'⟩ := hk (1, 0)
        obtain ⟨w, hw, hw'⟩ := hk (0, 1)
        simp only [vel, wid, coreVel, coreWidth, ha, hw]
        apply isPositiveFrame_differential hE hφ
        rw [ha' 0 1 0 (by simp [overStrip]), ha' 1 0 (1 / 4) (by simp [overStrip]; intros; ring),
          hw' 0 1 0 (by simp [overStrip]), hw' 1 0 (1 / 4) (by simp [overStrip]; intros; ring)]
        simp [vertical]
        have : 0 < ε i * (c₁⁻¹ * e₁) := by
          rw [show ε i * (c₁⁻¹ * e₁) = ε i * (c₁ * e₁) / c₁ ^ 2 by field_simp]
          exact div_pos hε₁ (by positivity)
        nlinarith
      · have hy : |y| < 3 := lt_of_le_of_lt (by
          simpa [hpy, underStrip] using abs_le_of_ballCut_ne_zero h0 1) (by norm_num)
        have hS : ContDiff ℝ ∞ underStrip := by
          refine contDiff_euclidean.2 fun l => ?_
          have := contDiff_hill
          fin_cases l <;> simp [underStrip] <;> fun_prop
        have hk := key underStrip t₂ c₂ e₂ y k hc₂ he₂ hy hS hs hpy hunder
        obtain ⟨a, ha, ha'⟩ := hk (1, 0)
        obtain ⟨w, hw, hw'⟩ := hk (0, 1)
        simp only [vel, wid, coreVel, coreWidth, ha, hw]
        apply isPositiveFrame_differential hE hφ
        rw [ha' 1 1 0 (by simp [underStrip]), ha' 0 0 (1 / 4) (by simp [underStrip]; intros; ring),
          hw' 1 1 0 (by simp [underStrip]), hw' 0 0 (1 / 4) (by simp [underStrip]; intros; ring)]
        simp [vertical]
        have : ε i * (c₂⁻¹ * e₂) < 0 := by
          rw [show ε i * (c₂⁻¹ * e₂) = ε i * (c₂ * e₂) / c₂ ^ 2 by field_simp]
          exact div_neg_of_neg_of_pos hε₂ (by positivity)
        nlinarith
    have hχ01 : χ x ∈ Icc (0 : ℝ) 1 := by
      by_cases hr : x ∈ range φ
      · obtain ⟨p, hp⟩ := hr
        rw [← hp, hχφ]
        exact ballCut_mem p
      · simp [χ, extend_apply' _ _ _ hr]
    have hpos := Canon.Skein.isPositiveFrame_triple_convex hE (o := o.orient x)
      (a := vel) (b := wid) (c := ε i • P x) (c' := Qi i s) hχ01.1 (sub_nonneg.2 hχ01.2)
      (add_sub_cancel _ _) hPpos fun _ => hQpos
    have hli := linearIndependent_of_isPositiveFrame hE hpos
    have hεε : ε i * ε i = 1 := by rcases hε i with h | h <;> rw [h] <;> norm_num
    have hV : V x = ε i • (χ x • (ε i • P x) + (1 - χ x) • Qi i s) := by
      simp only [V, x, hQ, smul_add, smul_smul]
      congr 1
      · congr 1; linear_combination (-χ (b i (s, 0))) * hεε
      · congr 1; ring
    have h1 := linearIndependent_swap_smul hli (one_ne_zero (α := ℝ))
    rw [one_smul] at h1
    have h2 := linearIndependent_swap_smul h1
      (c := ε i) (fun h => by rw [h, mul_zero] at hεε; norm_num at hεε)
    rw [← hV] at h2
    have h3 := linearIndependent_swap_smul h2 (one_ne_zero (α := ℝ))
    rw [one_smul] at h3
    exact h3

end Skein.OtherBridge
