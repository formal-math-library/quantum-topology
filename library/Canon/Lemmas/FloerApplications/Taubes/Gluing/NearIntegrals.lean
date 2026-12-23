/-
Borders on a punctured surface that are given by integrals are close to borders on its pieces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearPieces
import Canon.Lemmas.FloerApplications.Taubes.Surface.EndFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.Attach
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndIntegrals
import Canon.Lemmas.FloerApplications.Taubes.Systems.IntegralForms

/-!
# Integrals near the pieces of a punctured surface

Unknowns and equations for functions on a punctured surface are given by test functions on the
surface, and by test functions on the cylinder that are carried far out into an end.  They are close
to those on the pieces into which the surface is cut at the necks.

## Main results

* `FarFloer.Taubes.isNearVector_carry`: functions carried into an end.
* `FarFloer.Taubes.AreNecks.areNear_weighted_onBase`: borders on the surface.
* `FarFloer.Taubes.AreNecks.areNear_weighted_onPiece`: borders in an end.
-/

universe u

open Complex EmbeddedContact Filter Manifold MeasureTheory Set Topology
open FurtherProofs.InstantonKnot (WeakSpaces)
open SingularInstanton (Border)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain]

section Carry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth functions that live far out in an end are smooth on the surface. -/
theorem exists_contMDiffOn_indicator (p : v.Domain) (s : ℤˣ) : ∃ R : ℝ, ∀ G : ℂ → E,
    ContDiff ℝ ∞ G → (∀ ζ, G (ζ + I) = G ζ) → (∀ ζ : ℂ, s * ζ.re ≤ R → G ζ = 0) →
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
        ((chartAt ℂ p).source.indicator fun z => G (endCoordinate v p s z)) {p}ᶜ := by
  obtain ⟨K, hK, hKc, hKp⟩ := exists_mem_nhds_isClosed_subset
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  obtain ⟨R, hR⟩ := exists_forall_mem_source s (nhdsWithin_le_nhds hK)
  refine ⟨R, fun G hG hGp hG0 z hz => ContMDiffAt.contMDiffWithinAt ?_⟩
  by_cases hzp : z ∈ (chartAt ℂ p).source
  · refine (contMDiffAt_comp_endCoordinate hG hGp s hzp hz).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds hzp] with y hy using indicator_of_mem hy _
  · refine (contMDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds fun h => hzp (hKp h)] with y hy
    exact indicator_apply_eq_zero.2 fun h => hG0 _ (le_of_not_gt fun h' => hy (hR y h h'))

variable {p : v.Domain} {s : ℤˣ} {ι : Type*} {l' : Filter ι} {x : ι → ℝ} {F : CylinderField}

/-- **Functions carried into an end.** -/
theorem isNearVector_carry (hp : p ∈ v.punctures) (m : ℤ) (hx : Tendsto (fun i => s * x i) l' atTop)
    (hF : IsPeriodicField F) {D : ℝ} (hD : ∀ a b, D < |a| → F a b = 0) :
    IsNearVector v p s m l' x (fun i => (chartAt ℂ p).source.indicator fun z =>
      conj (endTurn v p s m z) *
        F ((endCoordinate v p s z).re - x i) (endCoordinate v p s z).im) F := by
  obtain ⟨R, hR⟩ := exists_contMDiffOn_indicator (E := ℂ) p s
  obtain ⟨R', hR'⟩ := exists_forall_mem_source s (eventually_mem_interior p)
  have h1 {i : ι} {ζ : ℂ} (h : F (ζ.re - x i) ζ.im ≠ 0) :
      |ζ.re - x i| ≤ D ∧ s * x i - D ≤ s * ζ.re := by
    have h1 : |ζ.re - x i| ≤ D := le_of_not_gt fun h' => h (hD _ _ h')
    exact ⟨h1, by linarith [(abs_le.1 (abs_units_mul_sub (s := s) h1)).1]⟩
  refine ⟨?_, ⟨D, ?_⟩, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [hx.eventually_gt_atTop (R + D)] with i hi
    refine (hR (fun ζ => conj (exp (2 * Real.pi * m * ζ.im * I)) * F (ζ.re - x i) ζ.im)
      ?_ (fun ζ => ?_) fun ζ hζ => ?_).mono fun z hz e => hz (e ▸ hp)
    · exact (conjCLE.contDiff.comp ((contDiff_const.mul (ofRealCLM.contDiff.comp
        imCLM.contDiff)).mul contDiff_const).cexp).mul
          (hF.smooth.comp ((reCLM.contDiff.sub contDiff_const).prodMk imCLM.contDiff))
    · have h2 : exp (2 * Real.pi * m * (ζ + I).im * I) = exp (2 * Real.pi * m * ζ.im * I) :=
        exp_eq_exp_iff_exists_int.2 ⟨m, by
          rw [add_im, I_im]
          push_cast
          ring⟩
      rw [h2, add_re, I_re, add_zero, add_im, I_im, hF.periodic]
    · by_contra h
      linarith [(h1 (right_ne_zero_of_mul h)).2]
  · filter_upwards [hx.eventually_gt_atTop (R' + D)] with i hi z hz
    have h2 := mem_of_indicator_ne_zero hz
    rw [indicator_of_mem h2] at hz
    obtain ⟨h3, h4⟩ := h1 (right_ne_zero_of_mul hz)
    exact ⟨hR' z h2 (by linarith), h2, h3⟩
  · have h2 : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source :=
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
    filter_upwards [h2.prod_inr l'] with y hy
    rw [indicator_of_mem hy, ← mul_assoc, mul_conj, normSq_eq_norm_sq, norm_endTurn, one_pow,
      ofReal_one, one_mul, sub_self]

end Carry

/-- The unknowns on the cylinder are smooth functions of compact support. -/
theorem ValueBorder.IsTest.isPeriodicField_weightedCylinder {b : ValueBorder (ℝ × ℝ)}
    (hb : b.IsTest) (r : ℝ) (j : Fin b.m) : IsPeriodicField ((b.weightedCylinder r).ψ j) ∧
      ∃ D : ℝ, ∀ s t, D < |s| → (b.weightedCylinder r).ψ j s t = 0 := by
  obtain ⟨h1, h2, D, h3⟩ := hb _ (.inl ⟨j, rfl⟩)
  refine ⟨⟨?_, fun s t => congrArg (_ * ·) (h2 s t)⟩, D, fun s t h => ?_⟩
  · exact (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst).neg.exp).mul h1
  · exact (congrArg (_ * ·) (h3 s t h.le)).trans (mul_zero _)

namespace AreNecks

variable {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ} {r δ : ℝ} {G : v.Domain → ℝ}
  (hX : IsSurfaceField v σ l X) {n : ℕ} {e : Fin n → v.Domain} {K : Fin n → Set v.Domain}
  {H : Fin n → v.Domain → ℝ} {R : ℝ} (hN : AreNecks σ l X e K H R) {ι : Type*} {l' : Filter ι}
  {τ : ι → Fin n → ℝ} (hτ : ∀ i k, 3 * R < τ i k) (hl : ∀ k, Tendsto (fun i => τ i k) l' atTop)
  (hG : IsHeight v σ (fun _ => -r) G) (hr : 0 < r) (hrδ : r < δ)

include hl

/-- **Borders on the surface.** -/
theorem areNear_weighted_onBase {b : ValueBorder v.Domain}
    (hb : ∀ f ∈ range b.unknown ∪ range b.equation, f ∈ surfaceTests v) :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ))
      (fun _ => b.weighted hX G) (onBase CylinderField n (b.weighted hX G)) := by
  refine hN.areNear_onBase_of hX hτ hl hG hr hrδ (fun j => mem_decayingSpace_of_mem_surfaceTests
    (exp_smul_mem_surfaceTests hG (hb _ (.inl ⟨j, rfl⟩)))) fun k => ?_
  have hk := hb _ (.inr ⟨k, rfl⟩)
  obtain ⟨D, hD⟩ := hN.exists_height_le hk
  refine ⟨testIntegral hX ⟨_, hk⟩, D, fun f => rfl, fun w w' h =>
    integral_congr_ae (.of_forall fun z => ?_)⟩
  rcases hD z with h' | ⟨h', h''⟩
  · have h1 : b.equation k z = 0 := h'.self_of_nhds
    simp only [h1, inner_zero_left]
  · simp only [h z h' h'']

/-- **Borders in an end.** -/
theorem areNear_weighted_onPiece (k : Fin n) {b : ValueBorder (ℝ × ℝ)} (hb : b.IsTest) :
    AreNear l' (fun i => (hN.cuts hX (hτ i)).pieces) (weightedSpaces hX hG hr hrδ)
      (pieceSpaces n (weightedSpaces hX hG hr hrδ) (weightedFields hr hrδ))
      (fun i => (b.carry σ l (e k) (τ i k)).weighted hX G)
      (onPiece (v.Domain → ℂ) k (b.weightedCylinder r)) := by
  classical
  have hx : Tendsto (fun i => (σ (e k) : ℤ) * ((σ (e k) : ℤ) * τ i k)) l' atTop := by
    refine (hl k).congr fun i => ?_
    rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul]
  obtain ⟨R', hR'⟩ := exists_forall_mem_source (σ (e k)) ((hG.eventually_eq _ (hN.mem k)).and
    (((hN.tendsto k).eventually_gt_atTop R).and (eventually_mem_interior (e k))))
  let q (i : ι) (z : v.Domain) : ℝ × ℝ :=
    ((endCoordinate v (e k) (σ (e k)) z).re - (σ (e k) : ℤ) * τ i k,
      (endCoordinate v (e k) (σ (e k)) z).im)
  let w (i : ι) (j : Fin b.n) : surfaceTests v :=
    if h : (b.carry σ l (e k) (τ i k)).equation j ∈ surfaceTests v then ⟨_, h⟩ else 0
  have hw : ∀ᶠ i in l', ∀ j, (w i j).1 =
      (chartAt ℂ (e k)).source.indicator fun z => b.equation j (q i z) := by
    refine eventually_all.2 fun j => ?_
    obtain ⟨h1, h2, D, h3⟩ := hb _ (.inr ⟨j, rfl⟩)
    filter_upwards [(isNearVector_carry (hN.mem k) 0 hx (F := fun s t => b.equation j (s, t))
      ⟨h1, h2⟩ fun s t h => h3 s t h.le).eventually_mem hx] with i hi
    simp only [endTurn, Int.cast_zero, mul_zero, zero_mul, exp_zero, map_one, one_mul] at hi
    exact congrArg Subtype.val (dif_pos hi)
  refine hN.areNear_onPiece_of hX hτ hl hG hr hrδ (k := k)
    (ψ := fun i => ((b.carry σ l (e k) (τ i k)).weighted hX G).ψ)
    (Q := fun i f j => ∫ z : surface v, ⟪(w i j).1 z, Real.exp (-G z) * f z⟫
      ∂(surfaceMetric hX).volume)
    (c := fun i => Real.exp (r * ((σ (e k) : ℤ) * τ i k))) ?_ (fun i => Real.exp_pos _)
    (fun j => ?_) (hb.isPeriodicField_weightedCylinder r) (fun i j =>
      ((testIntegral hX (w i j)).toLinearMap ∘ₗ (weightedSpaces hX hG hr hrδ).value).isLinear)
    fun (j : Fin b.n) u x f y hu hy hxy => ?_
  · filter_upwards [hw] with i hi
    refine congrArg (fun q => (⟨b.m, b.n, ((b.carry σ l (e k) (τ i k)).weighted hX G).ψ, q, 0⟩ :
      Border (v.Domain → ℂ) (v.Domain → ℂ))) (funext₂ fun f j => ?_)
    rw [hi j]
    rfl
  · obtain ⟨h1, D, h2⟩ := hb.isPeriodicField_weightedCylinder r j
    obtain ⟨-, -, D', h3⟩ := hb _ (.inl ⟨j, rfl⟩)
    refine (isNearVector_carry (hN.mem k) (l (e k)) hx h1 h2).congr ?_
    filter_upwards [(hl k).eventually_gt_atTop (R' + D')] with i hi
    refine funext fun z => ?_
    change _ = Real.exp (r * ((σ (e k) : ℤ) * τ i k)) • (Real.exp (G z) *
      (chartAt ℂ (e k)).source.indicator (fun z =>
        conj (endTurn v (e k) (σ (e k)) (l (e k)) z) * b.unknown j (q i z)) z : ℂ)
    by_cases hz : z ∈ (chartAt ℂ (e k)).source
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      change _ * (Real.exp (-(r * (q i z).1)) * b.unknown j (q i z) : ℂ) = _
      by_cases h5 : |(q i z).1| ≤ D'
      · have h6 := (abs_le.1 (abs_units_mul_sub (s := σ (e k)) h5)).1
        rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at h6
        have h7 : Real.exp (-(r * (q i z).1)) =
            Real.exp (r * ((σ (e k) : ℤ) * τ i k)) * Real.exp (G z) := by
          rw [(hR' z hz (by linarith)).1, ← Real.exp_add]
          congr 1
          simp only [q]
          ring
        rw [h7, real_smul, ofReal_mul]
        ring
      · rw [h3 _ _ (not_le.1 h5).le, mul_zero, mul_zero, mul_zero, smul_zero]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, mul_zero, smul_zero]
  · obtain ⟨-, h1, D, h2⟩ := hb _ (.inr ⟨j, rfl⟩)
    have h3 : ∀ᶠ i in l', ‖testIntegral hX (w i j)‖ ≤
        ∫ q, onCylinder (fun q => ‖b.equation j q‖) q ∂circleMetric.cylinder.volume := by
      filter_upwards [hw, (hl k).eventually (eventually_integral_end hX (hN.mem k)
        (F := fun q => ‖b.equation j q‖) (D := D) (fun s t => congrArg norm (h1 s t))
          fun s t h => (congrArg norm (h2 s t h.le)).trans norm_zero)] with i h3 h4
      refine (norm_testIntegral_le hX (w i j)).trans_eq (Eq.trans
        (integral_congr_ae (.of_forall fun z => ?_)) h4)
      rw [h3]
      exact norm_indicator_eq_indicator_norm _ _
    have h4 : ∀ᶠ i in l', testIntegral hX (w i j) ((testSpace hX).incl
        ((hN.cuts hX (hτ i)).pieces.glue y)) = (b.weightedCylinder r).Q f j := by
      filter_upwards [hw, (hl k).eventually_gt_atTop (R' + D), (hl k).eventually_ge_atTop (3 * D),
        (hl k).eventually (eventually_integral_end hX (hN.mem k) (D := D)
          (F := fun q => ⟪b.equation j q, (Real.exp (r * q.1) * f.1 q.1 q.2 : ℂ)⟫)
            (fun s t => by simp only [h1 s t, f.2.1.periodic s t])
              fun s t h => by simp only [h2 s t h.le, inner_zero_left])] with i h4 h5 h6 h7
      refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h7
      rw [h4]
      by_cases hz : (z : v.Domain) ∈ (chartAt ℂ (e k)).source
      · refine Eq.trans ?_ (indicator_of_mem hz _).symm
        refine (congrArg (inner ℝ · _) (indicator_of_mem hz _)).trans ?_
        by_cases h8 : |(q i z).1| ≤ D
        · have h9 := (abs_le.1 (abs_units_mul_sub (s := σ (e k)) h8)).1
          rw [← mul_assoc, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, one_mul] at h9
          obtain ⟨-, h10, h11⟩ := hR' z hz (by linarith)
          have h12 := (hN.far k h11 h10).2.1
          rw [tubeCoordinate_fst (e k) (σ (e k))] at h12
          exact congrArg (inner ℝ _) ((hN.glue_above hX (hτ i) h11 (k := k) (by linarith) y).trans
            (congrArg (fun w : cylinderSpace.values => w.1 (q i z)) hy))
        · have h9 : b.equation j (q i z) = 0 := h2 _ _ (not_le.1 h8).le
          exact (congrArg (inner ℝ · _) h9).trans ((inner_zero_left _).trans
            ((congrArg (inner ℝ · _) h9).trans (inner_zero_left _)).symm)
      · exact (congrArg (inner ℝ · _) (indicator_of_notMem hz _)).trans
          ((inner_zero_left _).trans (indicator_of_notMem hz _).symm)
    have h5 : Tendsto (fun i => testIntegral hX (w i j) ((testSpace hX).incl
        (x i - (hN.cuts hX (hτ i)).pieces.glue y))) l' (𝓝 0) := by
      have h5 := (((testSpace hX).incl.continuous.tendsto 0).comp hxy).norm.const_mul
        (∫ q, onCylinder (fun q => ‖b.equation j q‖) q ∂circleMetric.cylinder.volume)
      rw [map_zero, norm_zero, mul_zero] at h5
      exact squeeze_zero_norm' (h3.mono fun i hi =>
        (testIntegral hX (w i j)).le_of_opNorm_le hi _) h5
    have h6 := h5.add_const ((b.weightedCylinder r).Q f j)
    rw [zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [hu, h4] with i h7 h8
    rw [div_self (Real.exp_pos _).ne', one_mul, ← h8, map_sub, map_sub, sub_add_cancel]
    exact congrArg (testIntegral hX (w i j)) h7

end AreNecks

end FarFloer.Taubes
