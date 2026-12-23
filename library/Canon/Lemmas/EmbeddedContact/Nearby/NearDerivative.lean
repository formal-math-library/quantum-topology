/-
Derivatives of the terms of nearby equations on a punctured surface.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.SmallEnds
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding

/-!
# Derivatives of nearby equations

On a punctured surface with a vector field `Y` without zeros let the equations
`df(Y) + i df(i Y) = R' n (z, f, df)` converge to one with the term `R` off small sets.  Near a
small solution `f` of the limit the derivatives of `R' n` are near that of `R` at `f`, off small
sets and near the punctures.

## Main results

* `EmbeddedContact.IsNearTerm.of_fderiv`: the mean value inequality.
* `EmbeddedContact.exists_forall_tendsto_fieldJet`: small solutions tend to zero at the punctures.
* `EmbeddedContact.IsThinLimit.exists_forall_isNearTerm`: the derivatives near the solution.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ}

/-- **Mean value inequality**: if the derivative of a function is near `B z` at the points of a
convex set, so are the differences of its values. -/
theorem IsNearTerm.of_fderiv {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    {N : v.Domain → Set v.Domain} {Q Z : Set v.Domain} {K μ η : ℝ} {z : v.Domain}
    {G : ℂ × ℂ × ℂ → ℂ} {s : Set (ℂ × ℂ × ℂ)} (hs : Convex ℝ s)
    (hG : ∀ q ∈ s, DifferentiableAt ℝ G q)
    (h : ∀ q ∈ s, ∀ q', IsNearTerm v σ l B S N Q Z K μ η z (fderiv ℝ G q q') q')
    {q q' : ℂ × ℂ × ℂ} (hq : q ∈ s) (hq' : q' ∈ s) :
    IsNearTerm v σ l B S N Q Z K μ η z (G q - G q') (q - q') := by
  set d := q - q' with hdef
  have hcs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : q' + t • d ∈ s := hs.add_smul_sub_mem hq' hq ht
  have h1 : q' + d = q := add_sub_cancel ..
  have hd {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => G (q' + t • d)) (fderiv ℝ G (q' + t • d) d) t := by
    have k1 : HasDerivAt (fun t : ℝ => q' + t • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add q'
    exact (hG _ (hcs ht)).hasFDerivAt.comp_hasDerivAt t k1
  clear_value d
  refine ⟨fun hz => ?_, fun p hp hz => ?_⟩
  · have k := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => G (q' + t • d) - t • B z d)
      (fun t ht => ((hd ht).sub ((hasDerivAt_id t).smul_const (B z d))).hasDerivWithinAt)
      (C := μ * ‖d‖ + Z.indicator (fun _ => K) z * ‖d.1‖) fun t ht => by
        simpa using (h _ (hcs (Ico_subset_Icc_self ht)) d).1 hz
    simpa [h1, sub_right_comm] using k
  · set w := endTurn v p (σ p) (l p) z
    set a := S p (endCoordinate v p (σ p) z).im d.1
    have k := norm_image_sub_le_of_norm_deriv_le_segment_01'
      (f := fun t => w * G (q' + t • d) + t • a)
      (fun t ht => (((hd ht).const_mul w).add ((hasDerivAt_id t).smul_const a)).hasDerivWithinAt)
      (C := η * ‖d‖) fun t ht => by
        simpa using (h _ (hcs (Ico_subset_Icc_self ht)) d).2 p hp hz
    rw [one_smul, one_smul, zero_smul, zero_smul, add_zero, add_zero, h1, add_sub_right_comm,
      ← mul_sub] at k
    exact k

/-- The derivative of the term in the vectors is smooth. -/
theorem IsTameTerm.contMDiffOn_fderiv [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {K ε r : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (h : IsTameTerm v Y K ε r R) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ × ℂ × ℂ)) 𝓘(ℝ, ℂ × ℂ × ℂ →L[ℝ] ℂ) ∞
      (fun x : v.Domain × ℂ × ℂ × ℂ => fderiv ℝ (R x.1) x.2) (v.interior ×ˢ ball 0 r) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  have : IsManifold 𝓘(ℝ, ℂ) 1 v.Domain := .of_le (n := ∞) (mod_cast le_top)
  intro x hx
  have ho : IsOpen (v.interior ×ˢ ball (0 : ℂ × ℂ × ℂ) r) := isOpen_punctured.prod isOpen_ball
  have h1 := ContMDiffAt.mfderiv (n := ∞) (m := ∞) (x₀ := x)
    (fun (x : v.Domain × ℂ × ℂ × ℂ) q => R x.1 q) Prod.snd
    ((h.contMDiffOn.contMDiffAt (ho.mem_nhds hx)).comp (x, x.2)
      (f := fun y : (v.Domain × ℂ × ℂ × ℂ) × ℂ × ℂ × ℂ => (y.1.1, y.2))
      ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)) contMDiffAt_snd le_rfl
  have h2 := inTangentCoordinates_model_space (I := 𝓘(ℝ, ℂ × ℂ × ℂ)) (I' := 𝓘(ℝ, ℂ)) Prod.snd
    (fun x => R x.1 x.2) (fun x : v.Domain × ℂ × ℂ × ℂ => fderiv ℝ (R x.1) x.2) x
  simp only [mfderiv_eq_fderiv] at h1
  exact (h2 ▸ h1).contMDiffWithinAt

/-- The derivative of a term near a continuous family of vectors, over a compact set. -/
theorem IsTameTerm.eventually_norm_fderiv_sub_lt [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    {K ε r : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (h : IsTameTerm v Y K ε r R)
    {q₀ : v.Domain → ℂ × ℂ × ℂ} (hq : ContinuousOn q₀ v.interior)
    (hr : ∀ z ∈ v.interior, ‖q₀ z‖ < r) {Q : Set v.Domain} (hQ : IsCompact Q)
    (hQv : Q ⊆ v.interior) {μ : ℝ} (hμ : 0 < μ) : ∀ᶠ u in 𝓝 (0 : ℂ × ℂ × ℂ), ∀ z ∈ Q,
      ‖fderiv ℝ (R z) (q₀ z + u) - fderiv ℝ (R z) (q₀ z)‖ < μ := by
  refine hQ.eventually_forall_of_forall_eventually fun z hz => ?_
  have hz' := hQv hz
  have k0 : ContinuousAt (fun x : (ℂ × ℂ × ℂ) × v.Domain => q₀ x.2) (0, z) :=
    ContinuousAt.comp' (hq.continuousAt (isOpen_punctured.mem_nhds hz')) continuousAt_snd
  have k1 : ContinuousAt (fun x : v.Domain × ℂ × ℂ × ℂ => fderiv ℝ (R x.1) x.2) (z, q₀ z) :=
    (h.contMDiffOn_fderiv.contMDiffAt ((isOpen_punctured.prod isOpen_ball).mem_nhds
      ⟨hz', mem_ball_zero_iff.2 (hr z hz')⟩)).continuousAt
  have k2 {g : (ℂ × ℂ × ℂ) × v.Domain → ℂ × ℂ × ℂ} (hg : ContinuousAt g (0, z))
      (h0 : g (0, z) = q₀ z) :
      ContinuousAt (fun x : (ℂ × ℂ × ℂ) × v.Domain => fderiv ℝ (R x.2) (g x)) (0, z) :=
    k1.comp_of_eq (continuousAt_snd.prodMk hg) (Prod.ext rfl h0)
  refine ((k2 (k0.add continuousAt_fst) (add_zero _)).sub (k2 k0 rfl)).norm.eventually_lt_const ?_
  simpa using hμ

/-- The values and derivatives of a smooth function are smooth. -/
theorem contMDiffOn_fieldJet [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) {f : v.Domain → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ × ℂ) ∞ (fieldJet Y f) v.interior := by
  intro z hz
  obtain ⟨Ψ, b, Ω, hΨ, ζ, hζ, rfl⟩ := exists_isCoordinate hY hz
  have h1 := contDiffOn_discJet hΨ.isOpen (hΨ.contDiffOn_comp hf)
  have h2 : ContDiffOn ℝ ∞ (fun ζ => (conj (b ζ))⁻¹) Ω :=
    (conjCLE.contDiff.comp_contDiffOn hΨ.contDiffOn).inv fun w hw =>
      (map_ne_zero conj).2 (hΨ.ne_zero hw)
  have h3 : ContDiffOn ℝ ∞ (fun ζ => turnJet (conj (b ζ))⁻¹ (discJet (f ∘ Ψ) ζ)) Ω :=
    h1.fst.prodMk ((((reCLM.contDiff.comp_contDiffOn h2).smul h1.snd.fst).add
      ((imCLM.contDiff.comp_contDiffOn h2).smul h1.snd.snd)).prodMk
      (((reCLM.contDiff.comp_contDiffOn h2).smul h1.snd.snd).sub
      ((imCLM.contDiff.comp_contDiffOn h2).smul h1.snd.fst)))
  have h4 : ContDiffAt ℝ ∞ (fieldJet Y f ∘ Ψ) ζ := by
    refine (h3.contDiffAt (hΨ.isOpen.mem_nhds hζ)).congr_of_eventuallyEq ?_
    filter_upwards [hΨ.isOpen.mem_nhds hζ] with w hw
    exact fieldJet_comp hΨ hw ((hf.contMDiffAt (isOpen_punctured.mem_nhds
      (hΨ.mem_interior hw))).mdifferentiableAt (by simp))
  exact ((hΨ.contMDiffAt hζ h4.fst).prodMk_space
    ((hΨ.contMDiffAt (f := fun z => (fieldJet Y f z).2.1) hζ h4.snd.fst).prodMk_space
    (hΨ.contMDiffAt (f := fun z => (fieldJet Y f z).2.2) hζ h4.snd.snd))).contMDiffWithinAt

/-- **Small solutions tend to zero at the punctures** if the equation is nearly linear there. -/
theorem exists_forall_tendsto_fieldJet [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y) {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s)) : ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
    ∀ {K r r₁ : ℝ} {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ}, 0 < r → r < r₁ →
      IsTameTerm v Y K ε r₁ R → (∀ p ∈ v.punctures, ∀ κ > 0, ∃ N ∈ 𝓝[≠] p,
        IsNearlyLinear v σ l (S p) p N r₁ η ε κ R) → IsTermSolution v Y R f →
      (∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r) →
      ∀ p ∈ v.punctures, Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0) := by
  obtain ⟨η, ε, hη, hε, H⟩ := exists_forall_norm_fieldJet_le_of_isNearlyLinear hY hS
  refine ⟨η, ε, hη, hε, fun {K r r₁ R f} hr hr₁ hR hN hf hfr p hp => ?_⟩
  refine NormedAddGroup.tendsto_nhds_zero.2 fun κ hκ => ?_
  obtain ⟨κ', hκ', H⟩ := H K r r₁ hr hr₁ (κ / 2) (half_pos hκ)
  obtain ⟨N, hN, h⟩ := hN p hp κ' hκ'
  obtain ⟨N', hN', H⟩ := H p hp N hN
  filter_upwards [hN'] with z hz
  exact (H R hR h f hf hfr z hz).trans_lt (half_lt_self hκ)

/-- Linear maps that are near each other in the last two variables. -/
private theorem norm_apply_sub_le {A A' B : ℂ × ℂ × ℂ →L[ℝ] ℂ} {K δ μ : ℝ} (hA' : ‖A'‖ ≤ K)
    (hB : ‖B‖ ≤ K) (h1 : ‖A - B‖ ≤ μ) (h2 : ∀ P, ‖A' (0, P) - A (0, P)‖ ≤ δ * ‖P‖)
    (q : ℂ × ℂ × ℂ) : ‖A' q - B q‖ ≤ (μ + δ) * ‖q‖ + 2 * K * ‖q.1‖ := by
  have hq (L : ℂ × ℂ × ℂ →L[ℝ] ℂ) : L q = L (q.1, 0) + L (0, q.2) := by
    rw [← map_add]
    simp
  have h3 (L : ℂ × ℂ × ℂ →L[ℝ] ℂ) (hL : ‖L‖ ≤ K) : ‖L (q.1, 0)‖ ≤ K * ‖q.1‖ := by
    refine (L.le_of_opNorm_le hL _).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have h4 : ‖A (0, q.2) - B (0, q.2)‖ ≤ μ * ‖q.2‖ := by
    refine ((A - B).le_of_opNorm_le h1 (0, q.2)).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
  have h5 : A' q - B q = A' (q.1, 0) - B (q.1, 0) + (A' (0, q.2) - A (0, q.2)) +
      (A (0, q.2) - B (0, q.2)) := by
    rw [hq A', hq B]
    ring
  have h6 : 0 ≤ μ := (norm_nonneg _).trans h1
  have h7 : 0 ≤ δ := by simpa using (norm_nonneg _).trans (h2 (1, 0))
  have h8 := mul_le_mul_of_nonneg_left (norm_snd_le q) (add_nonneg h6 h7)
  rw [h5]
  refine norm_add₃_le.trans ?_
  linarith [norm_sub_le (A' (q.1, 0)) (B (q.1, 0)), h3 A' hA', h3 B hB, h2 q.2]

/-- **The derivatives of the terms near the given function** are near that of the limit at the
function, off small sets and near the punctures. -/
theorem IsThinLimit.exists_forall_isNearTerm [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    {hY : IsSurfaceField v σ l Y} {S : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {K ε r r₁ η η' : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} {R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ} {f : v.Domain → ℂ}
    (h : IsThinLimit hY S K ε r₁ η R R' f) (hη : η < η') (hη' : 0 < η')
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) (hr : r < r₁)
    (hfr : ∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r)
    (hf0 : ∀ p ∈ v.punctures, Tendsto (fieldJet Y f) (𝓝[≠] p) (𝓝 0)) :
    ∃ N : v.Domain → Set v.Domain, (∀ p ∈ v.punctures, N p ∈ 𝓝[≠] p) ∧
      ∀ Q ⊆ v.interior, IsCompact Q → ∀ μ > 0, ∃ κ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ Z : Set v.Domain,
        (surfaceMetric hY).volume {z : surface v | ↑z ∈ Z} ≤ ENNReal.ofReal μ ∧
        ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, ‖q - fieldJet Y f z‖ < κ → ‖q‖ < r₁ ∧
          ∀ R'' ∈ ({R z, R' n z} : Set (ℂ × ℂ × ℂ → ℂ)), ∀ q', IsNearTerm v σ l
            (fun z => fderiv ℝ (R z) (fieldJet Y f z)) S N Q Z (2 * K) μ η' z
              (fderiv ℝ R'' q q') q' := by
  -- the ends
  have hε : 0 < min (η' - η) η' := lt_min (sub_pos.2 hη) hη'
  choose! κ hκ n₁ h1 using fun p hp => h.exists_end_bound p _ hp hε
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℝ, (∀ p ∈ v.punctures, a < κ p / 2) ∧ 0 < a :=
    (((Finset.eventually_all v.punctures).2 fun p hp =>
      nhdsWithin_le_nhds (eventually_lt_nhds (half_pos (hκ p hp)))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  obtain ⟨n₂, hn₂⟩ := ((Finset.eventually_all v.punctures).2 fun p hp =>
    eventually_ge_atTop (n₁ p)).exists
  have hηq (q : ℂ × ℂ × ℂ) : η * ‖q.1‖ + min (η' - η) η' * ‖q‖ ≤ η' * ‖q‖ := by
    obtain h0 | h0 := le_total 0 η
    · have k1 := mul_le_mul_of_nonneg_left (norm_fst_le q) h0
      have k2 := mul_le_mul_of_nonneg_right (min_le_left (η' - η) η') (norm_nonneg q)
      linarith
    · have k1 := mul_nonpos_of_nonpos_of_nonneg h0 (norm_nonneg q.1)
      have k2 := mul_le_mul_of_nonneg_right (min_le_right (η' - η) η') (norm_nonneg q)
      linarith
  refine ⟨fun p => {z | ‖fieldJet Y f z‖ ≤ κ p / 2 ∧ ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ p →
    ∀ R'' ∈ insert (R z) ((fun n => R' n z) '' Ici (n₁ p)), ∀ q' : ℂ × ℂ × ℂ,
      ‖endTurn v p (σ p) (l p) z * fderiv ℝ R'' q q' +
        S p (endCoordinate v p (σ p) z).im q'.1‖ ≤ η' * ‖q'‖},
    fun p hp => ?_, fun Q hQ hQc μ hμ => ?_⟩
  · filter_upwards [h1 p hp, NormedAddGroup.tendsto_nhds_zero.1 (hf0 p hp) _ (half_pos (hκ p hp))]
      with z k1 k2
    exact ⟨k2.le, fun q hq R'' hR'' q' => (k1 q hq R'' hR'' q').trans (hηq q')⟩
  -- the compact part
  obtain ⟨b, hb, hbQ⟩ := Metric.eventually_nhds_iff.1 (h.isTameTerm.eventually_norm_fderiv_sub_lt
    (contMDiffOn_fieldJet hY hf).continuousOn (fun z hz => (hfr z hz).trans_lt hr) hQc hQ
    (half_pos hμ))
  obtain ⟨c, hc, n₃, h3⟩ := h.exists_volume_le Q μ hQc hQ hμ
  obtain ⟨δ, g, hδ, -, -, h4⟩ := h.exists_bound
  obtain ⟨n₄, hn₄⟩ := eventually_atTop.1 (hδ.eventually_le_const (half_pos hμ))
  have hr' := sub_pos.2 hr
  refine ⟨min (min a (r₁ - r)) (min b c), by positivity, max n₂ (max n₃ n₄), fun n hn => ?_⟩
  obtain ⟨hn₂', hn₃', hn₄'⟩ : n₂ ≤ n ∧ n₃ ≤ n ∧ n₄ ≤ n := by simpa using hn
  refine ⟨{z | z ∈ Q ∧ ∃ q : ℂ × ℂ × ℂ, ‖q - fieldJet Y f z‖ < c ∧ ¬R' n z =ᶠ[𝓝 q] R z},
    h3 n hn₃', fun z hz q hq => ?_⟩
  obtain ⟨⟨hqa, hqr⟩, hqb, hqc⟩ := (lt_min_iff.1 hq).imp lt_min_iff.1 lt_min_iff.1
  have hqr₁ : ‖q‖ < r₁ := by linarith [norm_le_norm_add_norm_sub' q (fieldJet Y f z), hfr z hz]
  refine ⟨hqr₁, fun R'' hR'' q' => ⟨fun hzQ => ?_, fun p hp hzp => ?_⟩⟩
  · have k1 := (hbQ (by rwa [dist_zero_right]) z hzQ).le
    rw [add_sub_cancel] at k1
    have k2 : ‖fderiv ℝ (R z) q q' - fderiv ℝ (R z) (fieldJet Y f z) q'‖ ≤ μ * ‖q'‖ :=
      ((fderiv ℝ (R z) q - _).le_of_opNorm_le k1 q').trans
        (mul_le_mul_of_nonneg_right (half_le_self hμ.le) (norm_nonneg q'))
    have k3 := h.isTameTerm.norm_fderiv_le z _ hz ((hfr z hz).trans_lt hr)
    have k4 : 0 ≤ 2 * K := mul_nonneg two_pos.le ((norm_nonneg _).trans k3)
    have k5 (s : Set v.Domain) : 0 ≤ s.indicator (fun _ => 2 * K) z * ‖q'.1‖ :=
      mul_nonneg (indicator_nonneg (fun _ _ => k4) z) (norm_nonneg _)
    obtain rfl | rfl := hR''
    · exact k2.trans (le_add_of_nonneg_right (k5 _))
    · by_cases hZ : R' n z =ᶠ[𝓝 q] R z
      · rw [hZ.fderiv_eq]
        exact k2.trans (le_add_of_nonneg_right (k5 _))
      · rw [indicator_of_mem (show z ∈ {z | z ∈ Q ∧ _} from ⟨hzQ, q, hqc, hZ⟩)]
        refine (norm_apply_sub_le ((h.isTameTerm_of_nat n).norm_fderiv_le z q hz hqr₁) k3 k1
          (((h4 z hz).2 n q hqr₁).2) q').trans ?_
        have k6 := mul_le_mul_of_nonneg_right (hn₄ n hn₄') (norm_nonneg q')
        linarith
  · refine hzp.2 q ?_ R'' ?_ q'
    · linarith [norm_le_norm_add_norm_sub' q (fieldJet Y f z), hzp.1, ha p hp]
    · exact insert_subset_insert (singleton_subset_iff.2
        (mem_image_of_mem (fun n => R' n z) ((hn₂ p hp).trans hn₂'))) hR''

end EmbeddedContact
