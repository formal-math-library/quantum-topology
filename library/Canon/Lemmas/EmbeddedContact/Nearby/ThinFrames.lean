/-
The flat structure near closed orbits is a thin change of the structure of a contact form.
-/
import Canon.Lemmas.EmbeddedContact.Flat.FrameCoordinates
import Canon.Lemmas.EmbeddedContact.Flat.TamedFrame
import Canon.Lemmas.EmbeddedContact.Flat.TubeBounds
import Canon.Lemmas.EmbeddedContact.Nearby.ChartBounds
import Canon.Lemmas.EmbeddedContact.Nearby.ThinChange

/-!
# The flat structure is a thin change

Let an orthonormal frame differ from that of a contact form only in thin tubes about closed orbits,
with bounded derivatives.  Then the two contact forms and their derivatives differ little.  If the
frame is flat near the orbits, then the linearised flow is that of the flat tubes.

## Main results

* `EmbeddedContact.tubeStructure_leftMul_linearTube`: the almost complex structure in a flat tube.
* `EmbeddedContact.abs_extDeriv_sub_le`: the derivatives of the forms in a tube.
* `EmbeddedContact.exists_forall_isThinChange`: the flat structure is a thin change.
-/

open Complex Filter Function Manifold3 Set Topology
open EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix RealInnerProductSpace

noncomputable section

namespace EmbeddedContact

/-- In a frame `E` near the standard one the area form of the planes orthogonal to `v` is near that
of the plane, if `v` is near the first vector. -/
private theorem abs_dotProduct_cross_sub_le {E : Fin 3 → ℝ × ℂ} {v : Fin 3 → ℝ} {ε : ℝ}
    (hε : 6 * ε ≤ 1) (hE : ∀ k, ‖E k - stdFrame k‖ ≤ ε) (hv : ‖v - ![1, 0, 0]‖ ≤ ε)
    (c c' : Fin 3 → ℝ) :
    |v ⬝ᵥ (c ⨯₃ c') - ⟪I * (frameSum E c).2, (frameSum E c').2⟫| ≤
      432 * ε * (‖frameSum E c‖ * ‖frameSum E c'‖) := by
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hv
  -- the components of a vector in the frame
  have key (c : Fin 3 → ℝ) : ∃ m, (∀ k, |c k| ≤ m) ∧ m ≤ 6 * ‖frameSum E c‖ ∧
      |(frameSum E c).2.re - c 1| ≤ ε * m ∧ |(frameSum E c).2.im - c 2| ≤ ε * m := by
    have h1 : ‖frameSum E c - frameSum stdFrame c‖ ≤ ε * (|c 0| + |c 1| + |c 2|) := by
      have h1 (k : Fin 3) : ‖c k • (E k - stdFrame k)‖ ≤ ε * |c k| := by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hE k) (abs_nonneg _)
      rw [frameSum_apply, frameSum_apply, ← Finset.sum_sub_distrib]
      simp only [← smul_sub, Fin.sum_univ_three]
      exact norm_add₃_le.trans ((add_le_add (add_le_add (h1 0) (h1 1)) (h1 2)).trans_eq (by ring))
    set w := frameSum E c
    set m := |c 0| + |c 1| + |c 2|
    have h2 := (norm_snd_le _).trans h1
    rw [frameSum_stdFrame] at h1 h2
    have h3 : |w.1 - c 0| ≤ ε * m := (norm_fst_le _).trans h1
    have h4 : |w.2.re - c 1| ≤ ε * m := by simpa using (abs_re_le_norm _).trans h2
    have h5 : |w.2.im - c 2| ≤ ε * m := by simpa using (abs_im_le_norm _).trans h2
    have h6 (a b x : ℝ) (hx : |x - a| ≤ ε * m) (hb : |x| ≤ b) : |a| ≤ b + ε * m := by
      have h6 := abs_sub_abs_le_abs_sub a x
      rw [abs_sub_comm] at h6
      linarith
    have h7 := h6 _ _ _ h3 (norm_fst_le w)
    have h8 := h6 _ _ _ h4 ((abs_re_le_norm _).trans (norm_snd_le w))
    have h9 := h6 _ _ _ h5 ((abs_im_le_norm _).trans (norm_snd_le w))
    have h10 : 6 * ε * m ≤ 1 * m := mul_le_mul_of_nonneg_right hε (by positivity)
    refine ⟨m, Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, by linarith, h4, h5⟩
    · linarith [abs_nonneg (c 1), abs_nonneg (c 2)]
    · change |c 1| ≤ m
      linarith [abs_nonneg (c 0), abs_nonneg (c 2)]
    · change |c 2| ≤ m
      linarith [abs_nonneg (c 0), abs_nonneg (c 1)]
  obtain ⟨m, hm, hmw, h1, h2⟩ := key c
  obtain ⟨m', hm', hmw', h1', h2'⟩ := key c'
  set w := frameSum E c
  set w' := frameSum E c'
  have hv' (k : Fin 3) : |v k - (![1, 0, 0] : Fin 3 → ℝ) k| ≤ ε :=
    (norm_le_pi_norm (v - ![1, 0, 0]) k).trans hv
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hm0' : 0 ≤ m' := (abs_nonneg _).trans (hm' 0)
  have h3 (t : ℝ) (i j : Fin 3) (ht : |t| ≤ ε) :
      |t * (c i * c' j - c j * c' i)| ≤ 2 * (ε * (m * m')) := by
    have h3 (i j : Fin 3) : |c i * c' j| ≤ m * m' := by
      rw [abs_mul]
      exact mul_le_mul (hm i) (hm' j) (abs_nonneg _) hm0
    rw [abs_mul]
    exact (mul_le_mul ht ((abs_sub _ _).trans (add_le_add (h3 i j) (h3 j i))) (abs_nonneg _)
      hε0).trans_eq (by ring)
  have h4 {a b a' b' : ℝ} (hb : |b| ≤ m) (hb' : |b'| ≤ m') (ha : |a - b| ≤ ε * m)
      (ha' : |a' - b'| ≤ ε * m') : |b * b' - a * a'| ≤ 3 * (ε * (m * m')) := by
    have h4 : b * b' - a * a' = -((a - b) * a' + b * (a' - b')) := by ring
    have h5 : |a'| ≤ 2 * m' := by
      have h5 := abs_add_le (a' - b') b'
      rw [sub_add_cancel] at h5
      nlinarith
    rw [h4, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul ha h5 (abs_nonneg _) (by positivity))
      (mul_le_mul hb ha' (abs_nonneg _) hm0)).trans_eq (by ring)
  have h5 : v ⬝ᵥ (c ⨯₃ c') - ⟪I * w.2, w'.2⟫ = (v 0 - 1) * (c 1 * c' 2 - c 2 * c' 1) +
      (v 1 - 0) * (c 2 * c' 0 - c 0 * c' 2) + (v 2 - 0) * (c 0 * c' 1 - c 1 * c' 0) +
        (c 1 * c' 2 - w.2.re * w'.2.im) - (c 2 * c' 1 - w.2.im * w'.2.re) := by
    simp [cross_apply, dotProduct, Fin.sum_univ_three, Complex.inner]
    ring
  have h6 := abs_le.1 (h3 (v 0 - 1) 1 2 (hv' 0))
  have h7 := abs_le.1 (h3 (v 1 - 0) 2 0 (hv' 1))
  have h8 := abs_le.1 (h3 (v 2 - 0) 0 1 (hv' 2))
  have h9 := abs_le.1 (h4 (hm 1) (hm' 2) h1 h2')
  have h10 := abs_le.1 (h4 (hm 2) (hm' 1) h2 h1')
  have h11 : ε * (m * m') ≤ ε * (6 * ‖w‖ * (6 * ‖w'‖)) := by gcongr
  rw [h5, abs_le]
  constructor
  · linarith [h6.1, h7.1, h8.1, h9.1, h10.2]
  · linarith [h6.2, h7.2, h8.2, h9.2, h10.1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}

/-- **The almost complex structure in a flat tube.** -/
theorem tubeStructure_leftMul_linearTube (S : LinearTube e) {p : ℝ × ℂ} (hp : ‖p.2‖ < S.radius)
    (hD : Injective (modelDeriv S p)) (hv : v (S p) = ![1, 0, 0]) :
    tubeStructure (leftMul he v) S p (0, 1, 0) =
      (-1, 0, S.rotation p.1 * p.2 - I * S.shear p.1 * star p.2) := by
  set w := flow (S.rotation p.1) (S.shear p.1) p.2 with hw
  have hE : ∀ k, e k (S p) = modelDeriv S p ((![(1, w), (0, 1), (0, I)] : Fin 3 → ℝ × ℂ) k) :=
    Fin.forall_fin_succ.2 ⟨(S.mfderiv_line p hp).symm, Fin.forall_fin_two.2
      ⟨(S.mfderiv_one p hp).symm, (S.mfderiv_I p hp).symm⟩⟩
  have h1 (a b c : ℝ) : frameSum ![(1, w), (0, 1), (0, I)] ![a, b, c] = (a, a * w + b + c * I) := by
    simp [frameSum_apply, Fin.sum_univ_three]
  have h2 : ((1 : ℝ), (0 : ℂ)) = frameSum ![(1, w), (0, 1), (0, I)] ![1, -w.re, -w.im] := by
    rw [h1]
    refine Prod.ext rfl ?_
    push_cast
    linear_combination re_add_im w
  rw [tubeStructure_eq_frameMul hD hE, h2, frameMul_apply (isInvertible_frameSum he hE), hv]
  have h3 : (0 : ℝ) • (![1, 0, 0] : Fin 3 → ℝ) + ![1, 0, 0] ⨯₃ ![1, -w.re, -w.im] =
      ![0, w.im, -w.re] := by
    simp [cross_apply]
  rw [h3, h1]
  refine Prod.ext (by simp) (Prod.ext rfl ?_)
  have h4 : (0 : ℝ) * w + w.im + (-w.re : ℝ) * I = -I * w := by
    nth_rw 4 [← re_add_im w]
    push_cast
    linear_combination w.im * I_mul_I
  refine h4.trans ?_
  rw [hw, flow, starRingEnd_apply]
  linear_combination -S.rotation p.1 * p.2 * I_mul_I

/-- The derivatives of two contact forms in a tube about a closed orbit of the first one, in which
the frame of the second one is nearly standard. -/
theorem abs_extDeriv_sub_le (hα : IsContactForm o α) {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}
    (hΨ : IsContactTube α T ρ Ψ H) (h : IsReebFrame o he α' v) {p : ℝ × ℂ} (hp : ‖p.2‖ < ρ)
    {E : Fin 3 → ℝ × ℂ} (hE : ∀ k, e k (Ψ p) = modelDeriv Ψ p (E k)) {ε : ℝ} (hε : 6 * ε ≤ 1)
    (hE' : ∀ k, ‖E k - stdFrame k‖ ≤ ε) (hv : ‖v (Ψ p) - ![1, 0, 0]‖ ≤ ε) (w w' : ℝ × ℂ) :
    |Manifold.extDeriv (𝓡 3) α' (Ψ p) ![modelDeriv Ψ p w, modelDeriv Ψ p w'] -
        Manifold.extDeriv (𝓡 3) α (Ψ p) ![modelDeriv Ψ p w, modelDeriv Ψ p w']| ≤
      (432 * ε + 2 * ‖fderiv ℝ H p‖) * (‖w‖ * ‖w'‖) := by
  have h1 (c : Fin 3 → ℝ) : modelDeriv Ψ p (frameSum E c) = ∑ k, c k • e k (Ψ p) := by
    rw [frameSum_apply, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (congrArg _ (hE k).symm)
  obtain ⟨c, rfl⟩ := (isInvertible_frameSum he hE).surjective w
  obtain ⟨c', rfl⟩ := (isInvertible_frameSum he hE).surjective w'
  have h2 : Manifold.extDeriv (𝓡 3) α (Ψ p) ![modelDeriv Ψ p (frameSum E c),
      modelDeriv Ψ p (frameSum E c')] = fderiv ℝ H p (frameSum E c') * (frameSum E c).1 -
        fderiv ℝ H p (frameSum E c) * (frameSum E c').1 +
          ⟪I * (frameSum E c).2, (frameSum E c').2⟫ :=
    hΨ.extDeriv_apply hp (hα.1.differentiableWithinAt _) _ _
  have h3 (w w' : ℝ × ℂ) : |fderiv ℝ H p w * w'.1| ≤ ‖fderiv ℝ H p‖ * (‖w‖ * ‖w'‖) := by
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul ((fderiv ℝ H p).le_opNorm w) (norm_fst_le w') (abs_nonneg _) (by positivity)
  have h4 := abs_le.1 (abs_dotProduct_cross_sub_le hε hE' hv c c')
  have h5 := abs_le.1 (h3 (frameSum E c) (frameSum E c'))
  have h6 := abs_le.1 (h3 (frameSum E c') (frameSum E c))
  rw [mul_comm ‖frameSum E c'‖] at h6
  have h7 : Manifold.extDeriv (𝓡 3) α' (Ψ p) ![modelDeriv Ψ p (frameSum E c),
      modelDeriv Ψ p (frameSum E c')] = v (Ψ p) ⬝ᵥ (c ⨯₃ c') := by
    rw [h1, h1]
    exact h.extDeriv_apply (Ψ p) c c'
  rw [h7, h2, abs_le]
  constructor
  · linarith [h4.1, h5.1, h6.2]
  · linarith [h4.2, h5.2, h6.1]

variable {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {L : ℝ}

/-- **The flat structure** is a thin change of the official one. -/
theorem exists_forall_isThinChange (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J)
    (hT : ∀ i, 0 < T i) (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i)) (r C C₁ : ℝ) :
    ∃ C' ≥ C, ∃ δ₀ > 0, ∀ δ ∈ Ioc 0 δ₀, ∀ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
        (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ)
        (S : ι → LinearTube e'), IsReebFrame o he' α' v' → IsFlatBelow v' L S →
        (∀ i, (S i).toFun = Ψ i ∧ (S i).period = T i ∧
          ∀ t z, B i (1, t) z = (S i).rotation t * z - I * (S i).shear t * star z) →
        IsTubeChange Ψ C C δ (leftMul he v) (leftMul he' v') →
        IsFrameChange Ψ C₁ δ e e' α α' v v' →
        (∀ i, ∃ G', HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r C G' ∧
          ∀ p, ‖G' p - G i p‖ ≤ δ) →
        (∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T')) →
          IsThinChange o α J L T Ψ B G r C' δ α' (leftMul he' v') := by
  have hα := h.isContactForm
  choose r₀ hr₀ hi using fun i => exists_forall_isInvertible_tubeDeriv hα (hΨ i) (hT i)
  have hD (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ r₀ i) : Injective (modelDeriv (Ψ i) p) := fun a b hab =>
    congrArg Prod.snd ((hi i p hp).injective (a₁ := (0, a)) (a₂ := (0, b)) (by
      rw [tubeDeriv_apply, tubeDeriv_apply]
      exact Prod.ext rfl hab))
  choose K hK hKb using fun i => exists_norm_iteratedFDeriv_le (hT i) (hΨ i).contDiff
    (hΨ i).periodic (iteratedFDeriv_eq_zero_of_lt_two (hΨ i).apply_zero (hΨ i).fderiv_zero) 1
  obtain ⟨K₀, hK₀⟩ := (finite_range K).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hK₀
  have h1 : 0 < 6 * |C₁| + 1 := by positivity
  obtain ⟨δ₀, ⟨hδ₀r, hδ₁, hδ₂⟩, hδ₀ : 0 < δ₀⟩ := ((((eventually_all.2 fun i =>
    eventually_le_nhds (hr₀ i).1).and ((eventually_le_nhds one_pos).and (eventually_le_nhds
      (inv_pos.2 h1)))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
        (f := 𝓝[>] (0 : ℝ))
  have hC : C ≤ |C| + 432 * |C₁| + 2 * |K₀| := by
    linarith [le_abs_self C, abs_nonneg C₁, abs_nonneg K₀]
  refine ⟨_, hC, δ₀, hδ₀, fun δ hδ e' he' α' v' S h' hv' hS hX' hF hG hL => ?_⟩
  have hδr (i : ι) : δ ≤ r₀ i := hδ.2.trans (hδ₀r i)
  have hδ1 : δ ≤ 1 := hδ.2.trans hδ₁
  have hε : 6 * (|C₁| * δ) ≤ 1 := by
    have h2 := mul_le_mul_of_nonneg_left (hδ.2.trans hδ₂) h1.le
    rw [mul_inv_cancel₀ h1.ne'] at h2
    linarith [hδ.1]
  rw [hX] at hX'
  refine { eq_of_notMem := hX'.eq_of_notMem
           eq_zero := hX'.eq_zero
           norm_fderiv_le := fun i p hp => (hX'.norm_fderiv_le i p hp).trans hC
           norm_sub_le := fun i p w hp => (hX'.norm_sub_le i p w hp).trans (by gcongr)
           isContactForm := h'.isContactForm
           isTamedStructure := SeibergWitten.LargeField.isTamedStructure_leftMul h'
           isReebOrbit_iff := hL
           form_eq := fun x hx => (hF.eq_of_notMem x hx).1
           abs_sub_le := fun i p w w' hp => ?_
           exists_eq := fun i => ⟨1, fun t w => ?_⟩
           exists_hasNormalDiscs := fun i =>
            let ⟨G', h2, h3⟩ := hG i
            ⟨G', { h2 with norm_le := fun p hp => (h2.norm_le p hp).trans hC }, h3⟩ }
  · intro D
    have hp0 := norm_nonneg p.2
    refine ⟨(hF.abs_sub_le i p hp w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)), ?_⟩
    · refine (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by positivity)).trans
        (mul_le_mul (by linarith [abs_nonneg C, abs_nonneg K₀, abs_nonneg C₁]) ?_ (by positivity)
          ((abs_nonneg C).trans (by linarith [abs_nonneg K₀, abs_nonneg C₁])))
      rw [sq]
      exact (mul_le_of_le_one_left hp0 (hp.le.trans hδ1)).trans hp.le
    · obtain ⟨E, R, -, -, hE0, hE, hEb, hvb, -⟩ := hF.exists_eq i
      have hS0 (t : ℝ) : v' (Ψ i (t, 0)) = ![1, 0, 0] := by
        rw [← (hS i).1]
        exact hv'.field_eq i (t, 0) (by simpa using (S i).radius_pos)
      have h2 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℂ → V}
          (hf : HasTubeBounds C₁ δ R f) : ‖f p - f (p.1, 0)‖ ≤ |C₁| * δ :=
        (hf.norm_sub_le hp).trans (mul_le_mul (le_abs_self C₁) hp.le hp0 (abs_nonneg C₁))
      have h3 := h2 hvb
      rw [hS0] at h3
      have h4 : ‖fderiv ℝ (H i) p‖ ≤ |K₀| * δ := by
        have h4 := hKb i p.1 p.2 (hp.le.trans hδ1)
        rw [norm_iteratedFDeriv_one, Nat.add_one_sub_one, pow_one] at h4
        exact h4.trans (mul_le_mul ((hK₀ i).trans (le_abs_self K₀)) hp.le hp0 (abs_nonneg K₀))
      have h5 : ∀ k, E k (p.1, 0) = stdFrame k :=
        Fin.forall_fin_succ.2 ⟨(hE0 p.1).1, Fin.forall_fin_two.2 (hE0 p.1).2⟩
      refine (abs_extDeriv_sub_le hα (hΨ i) h' (hp.trans_le ((hδr i).trans (hr₀ i).2.le))
        (fun k => hE k p hp) hε (fun k => h5 k ▸ h2 (hEb k)) h3 w w').trans
          (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith [mul_nonneg (abs_nonneg C) hδ.1.le]
  · have hi0 := hi i (t, 0) (by simpa using (hr₀ i).1.le)
    have h2 := ((contDiffAt_tubeStructure (isInvariantStructure_leftMul h').contDiffOn
      (hΨ i).contMDiffOn ((hΨ i).norm_axis_lt t) hi0).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasDerivAt (fun s : ℝ => (t, s • w)) (0, w) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) t).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const w)
    have h4 : HasDerivAt (fun s : ℝ => s • B i (1, t) w) (B i (1, t) w) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (B i (1, t) w)
    have h5 : (fun s : ℝ => (tubeStructure (leftMul he' v') (Ψ i) (t, s • w) (0, 1, 0)).2.2) =ᶠ[𝓝 0]
        fun s => s • B i (1, t) w := by
      have h5 : ContinuousAt (fun s : ℝ => ‖s • w‖) 0 := by fun_prop
      filter_upwards [h5.eventually_lt continuousAt_const (show ‖(0 : ℝ) • w‖ <
        min (S i).radius (r₀ i) by simpa using ⟨(S i).radius_pos, (hr₀ i).1⟩)] with s hs
      obtain ⟨hs, hs'⟩ := lt_min_iff.1 hs
      have h6 := hD i (t, s • w) hs'.le
      rw [← (hS i).1] at h6 ⊢
      rw [tubeStructure_leftMul_linearTube (S i) hs h6 (hv'.field_eq i _ hs), ← map_smul,
        (hS i).2.2]
    have h6 := ((h2.comp_hasDerivAt_of_eq 0 h3 (by simp)).clm_apply (hasDerivAt_const (0 : ℝ)
      ((0 : ℝ), (1 : ℝ), (0 : ℂ)))).snd.snd
    rw [map_zero, add_zero] at h6
    exact HasDerivAt.unique h6 (h4.congr_of_eventuallyEq h5)

end EmbeddedContact
