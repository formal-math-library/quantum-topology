/-
Small solutions of nearly linear equations near the punctures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.FullTerm
import Canon.Lemmas.EmbeddedContact.Nearby.Halving
import Canon.Lemmas.FloerApplications.Taubes.Surface.MassiveLocal

/-!
# Small solutions near the punctures

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  If they are nearly linear at the punctures, with
nondegenerate loops, the small solutions are as small as we like in smaller neighbourhoods of the
punctures, together with their derivatives.

## Main results

* `EmbeddedContact.exists_forall_norm_fieldJet_le_of_isNearlyLinear`: solutions are small near the
  punctures.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Filter Metric Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} {p : v.Domain}

/-- Nearly linear ends with larger errors. -/
theorem IsNearlyLinear.mono {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {N : Set v.Domain} {r η η' ε ε' κ κ' : ℝ}
    {R : v.Domain → ℂ × ℂ × ℂ → ℂ} (h : IsNearlyLinear v σ l S p N r η ε κ R) (hη : η ≤ η')
    (hε : ε ≤ ε') (hκ : κ ≤ κ') : IsNearlyLinear v σ l S p N r η' ε' κ' R := fun a ha => by
  obtain ⟨s, hs, h⟩ := h a ha
  refine ⟨s, hs, fun z hz q hq hqa => (h z hz q hq hqa).trans ?_⟩
  have := ha.1.le
  gcongr

/-- Small solutions decay in an end where the equation is nearly linear. -/
private theorem exists_forall_norm_fieldJet_le [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hY : IsSurfaceField v σ l Y) (hp : p ∈ v.punctures) {B : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hB : Continuous fun x : ℝ × ℝ => B x.1 x.2)
    (hB' : ∀ s ∈ Icc (0 : ℝ) 1, IsSymmetricLoop (B s) ∧ IsNondegeneratePotential (B s)) :
    ∃ ε > 0, ∀ K r r₁ : ℝ, 0 < r → r < r₁ → ∀ κ > 0, ∃ κ' > 0, ∀ N ∈ 𝓝[≠] p, ∃ N' ∈ 𝓝[≠] p,
      ∀ R : v.Domain → ℂ × ℂ × ℂ → ℂ, IsTameTerm v Y K ε r₁ R →
        IsNearlyLinear v σ l B p N r₁ ε ε κ' R → ∀ f, IsTermSolution v Y R f →
          (∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r) → ∀ z ∈ N', ‖fieldJet Y f z‖ ≤ κ := by
  obtain ⟨L, η, ε₁, C, hL, hη, hε₁, h1⟩ := exists_halving hB hB'
  obtain ⟨ε₂, hε₂, h2⟩ := exists_forall_norm_discJet_comp_sub_le Y
  refine ⟨min η (min (ε₁ / 2) ε₂), by positivity, fun K r r₁ hr hr₁ κ hκ => ?_⟩
  obtain ⟨C₁, hC₁, h2⟩ := h2 K (1 + 2 * Real.pi * |l p|) r r₁ 1 hr₁ one_pos
  obtain ⟨μ, hμ, h3⟩ := exists_forall_norm_discJet_le C₁ (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 < κ / 3)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, r * (1 / 2) ^ j ≤ μ / 2 := by
    have k1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul r
    rw [mul_zero] at k1
    exact (k1.eventually_le_const (half_pos hμ)).exists
  obtain ⟨κ', hκ', hκμ, hκr⟩ : ∃ κ' > 0, 2 * |C| * κ' ≤ μ / 2 ∧ 2 * |C| * κ' ≤ r₁ - r := by
    have k1 : 0 < min (μ / 2) (r₁ - r) := lt_min (half_pos hμ) (sub_pos.2 hr₁)
    refine ⟨min (μ / 2) (r₁ - r) / (2 * |C| + 1), by positivity, ?_⟩
    rw [← le_min_iff, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C]
  refine ⟨κ', hκ', fun N hN => ?_⟩
  obtain ⟨R₀, hR₀⟩ := exists_endMap (σ p) (P := (· ∈ N)) hN
  obtain ⟨R₁, hΨ, -⟩ := exists_isCoordinate_end hY hp (P := fun _ => True) (by simp)
  obtain ⟨R₂, hR₂, hR₂'⟩ : ∃ R₂, R₀ ≤ R₂ ∧ R₁ ≤ R₂ := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hN' : ∀ᶠ z in 𝓝[≠] p, z ∈ (chartAt ℂ p).source ∧ z ≠ p ∧
      R₂ + j * L + 1 < σ p * (endCoordinate v p (σ p) z).re := by
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
      self_mem_nhdsWithin, (tendsto_re_endCoordinate p (σ p)).eventually_gt_atTop _] with z k1 k2 k3
    exact ⟨k1, k2, k3⟩
  refine ⟨_, hN', fun R hR hRN f hf hfr z ⟨hz, hzp, hzR⟩ => ?_⟩
  set Ψ := endMap v p (σ p)
  set b : ℂ → ℂ := fun ζ => exp (2 * Real.pi * l p * ζ.im * I)
  have hs : |((σ p : ℤ) : ℝ)| = 1 := by
    rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.1 (σ p).isUnit, Int.cast_one]
  have hσ (x : ℝ) : -|x| ≤ σ p * x := by
    have := neg_abs_le (σ p * x : ℝ)
    rwa [abs_mul, hs, one_mul] at this
  have hd (z : v.Domain) (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (hf.contMDiffOn.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hb (ζ : ℂ) : ‖b ζ‖ = 1 := norm_turn (l p) _
  -- the jet in the coordinate
  have hJ (ζ : ℂ) (hζ : R₁ < σ p * ζ.re) :
      fieldJet Y f (Ψ ζ) = turnJet (conj (b ζ))⁻¹ (discJet (f ∘ Ψ) ζ) :=
    fieldJet_comp hΨ hζ (hd _ (hΨ.mem_interior hζ))
  have hR'' (i : ℕ) {w : ℂ} (hw : R₂ + i * L < σ p * w.re) : R₂ < σ p * w.re :=
    (le_add_of_nonneg_right (by positivity)).trans_lt hw
  have hR' (i : ℕ) {w : ℂ} (hw : R₂ + i * L < σ p * w.re) : R₁ < σ p * w.re :=
    hR₂'.trans_lt (hR'' i hw)
  -- the values halve on each piece of the end
  have hv (i : ℕ) : ∀ ζ : ℂ, R₂ + i * L < σ p * ζ.re →
      ‖f (Ψ ζ)‖ ≤ r * (1 / 2) ^ i + 2 * |C| * κ' := by
    have hC : 0 ≤ 2 * |C| * κ' := by positivity
    induction i with
    | zero =>
      intro ζ hζ
      rw [Nat.cast_zero, zero_mul, add_zero] at hζ
      have k1 : R₁ < σ p * ζ.re := hR₂'.trans_lt hζ
      have k2 := (norm_fst_le _).trans (hfr _ (hΨ.mem_interior k1))
      rw [pow_zero, mul_one]
      exact k2.trans (by linarith)
    | succ i ih =>
      intro ζ hζ
      set a := r * (1 / 2) ^ i + 2 * |C| * κ'
      have ha : a ≤ r₁ := by
        have : r * (1 / 2) ^ i ≤ r :=
          mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      obtain ⟨s, hs', k2⟩ := hRN a ⟨by positivity, ha⟩
      have hw (w : ℂ) (hw : |w.re| < L) : R₂ + i * L < σ p * (w + ζ.re).re := by
        have k3 := hσ w.re
        rw [add_re, ofReal_re, mul_add]
        push_cast at hζ
        linarith
      have k3 := h1 s hs' (fun w => f (Ψ (w + ζ.re))) a κ' hκ'.le ?_ (fun w => ?_) (fun w hwL => ?_)
        (ζ.im * I) (by simp)
      · have k4 : ζ.im * I + ζ.re = ζ := by rw [add_comm, re_add_im]
        rw [k4] at k3
        refine k3.trans ?_
        have k5 := mul_le_mul_of_nonneg_right (le_abs_self C) hκ'.le
        rw [pow_succ]
        simp only [a]
        linarith
      · exact (hΨ.contDiffOn_comp hf.contMDiffOn).comp (f := fun w : ℂ => w + ζ.re)
          (by fun_prop) fun w hwL => hR' i (hw w hwL)
      · exact congrArg f ((congrArg Ψ (add_right_comm _ _ _)).trans (endMap_add_I v p (σ p) _))
      · have k4 := hR' i (hw w hwL)
        obtain ⟨k5, -, k6⟩ := hR₀ (w + ζ.re) (hR₂.trans_lt (hR'' i (hw w hwL)))
        have k7 := ih _ (hw w hwL)
        refine ⟨k7, ?_⟩
        obtain ⟨n, hn⟩ := exists_endCoordinate_endMap k5
        have k8 : B s (endCoordinate v p (σ p) (Ψ (w + ζ.re))).im = B s w.im := by
          rw [hn, ← mul_one (n : ℂ)]
          simpa using (hB' s hs').1.periodic.sub_int_mul_eq (x := w.im) n
        have k9 := k2 _ k6 _ ((hfr _ (hΨ.mem_interior k4)).trans_lt hr₁) k7
        have k10 := hΨ.operator_eq (T := 0) k4 (hd _ (hΨ.mem_interior k4))
        rw [hf.operator_eq _ (hΨ.mem_interior k4)] at k10
        have k11 := fderiv_comp_add_right (𝕜 := ℝ) (f := f ∘ Ψ) (x := w) (ζ.re : ℂ)
        have k12 : ‖(fieldJet Y f (Ψ (w + ζ.re))).2‖ ≤ 2 * ‖fderiv ℝ (f ∘ Ψ) (w + ζ.re)‖ := by
          rw [hJ _ k4]
          refine (norm_turnJet_snd_le _ _).trans ?_
          rw [norm_inv, RCLike.norm_conj, hb, inv_one, mul_one]
          exact mul_le_mul_of_nonneg_left (norm_discJet_snd_le _ _) two_pos.le
        rw [k8, endTurn_endMap (l p) k5] at k9
        change ‖fderiv ℝ (fun w => (f ∘ Ψ) (w + ζ.re)) w 1 +
          I * fderiv ℝ (fun w => (f ∘ Ψ) (w + ζ.re)) w I + B s w.im (f (Ψ (w + ζ.re)))‖ ≤
            η * a + ε₁ * ‖fderiv ℝ (fun w => (f ∘ Ψ) (w + ζ.re)) w‖ + κ'
        rw [k11, k10, Pi.zero_apply, zero_apply, sub_zero]
        refine k9.trans ?_
        have ha0 : 0 ≤ a := by positivity
        have k13 : min η (min (ε₁ / 2) ε₂) * a ≤ η * a :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) ha0
        have k14 : min η (min (ε₁ / 2) ε₂) * ‖(fieldJet Y f (Ψ (w + ζ.re))).2‖ ≤
            ε₁ / 2 * (2 * ‖fderiv ℝ (f ∘ Ψ) (w + ζ.re)‖) :=
          mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) k12 (norm_nonneg _)
            (by positivity)
        linarith
  -- the derivatives
  set ζ₀ := endCoordinate v p (σ p) z
  have hz₀ : Ψ ζ₀ = z := endMap_endCoordinate (σ p) hz hzp
  have hball (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) 1) : R₂ + j * L < σ p * (ζ₀ + ζ).re := by
    have k1 := hσ ζ.re
    have k2 := (abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
    rw [add_re, mul_add]
    linarith
  have hΨ' : IsCoordinate v Y (Ψ ∘ fun ζ => ζ₀ + ζ) (fun ζ => b (ζ₀ + ζ)) (ball 0 1) :=
    (hΨ.comp isOpen_ball (E := fun ζ => ζ₀ + ζ) (by fun_prop) (fun ζ _ => by simp)
      fun ζ hζ => hR' j (hball ζ hζ)).congr fun ζ _ => by simp
  have hb' (ζ : ℂ) (_ : ζ ∈ ball (0 : ℂ) 1) : ‖b (ζ₀ + ζ)‖ ≤ 1 + 2 * Real.pi * |l p| ∧
      ‖(b (ζ₀ + ζ))⁻¹‖ ≤ 1 + 2 * Real.pi * |l p| ∧
        ‖fderiv ℝ (fun ζ => b (ζ₀ + ζ)) ζ‖ ≤ 1 + 2 * Real.pi * |l p| := by
    have k1 : 0 ≤ 2 * Real.pi * ((|l p| : ℤ) : ℝ) := by positivity
    rw [norm_inv, hb, inv_one]
    refine ⟨by linarith, by linarith, (norm_fderiv_le_of_lip' ℝ k1 (.of_forall fun w =>
      (norm_turn_sub_le (l p) _ _).trans ?_)).trans (by linarith)⟩
    rw [← sub_im, add_sub_add_left_eq_sub]
    exact mul_le_mul_of_nonneg_left (abs_im_le_norm _) k1
  have hm : ball (0 : ℂ) (1 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have k1 := h3 (F := f ∘ Ψ ∘ fun ζ => ζ₀ + ζ) (fun ζ hζ => ?_)
    (fun ζ hζ => by
      have := h2 hΨ' hb' (hR.mono ((min_le_right _ _).trans (min_le_right _ _))) hf hfr ζ hζ 0
        (mem_ball_self (by norm_num))
      rwa [sub_zero] at this)
    (fun ζ hζ => (hv j _ (hball ζ (hm hζ))).trans (by linarith))
  · have k2 := hJ ζ₀ (by simpa using hR' j (hball 0 (mem_ball_self one_pos)))
    have k3 : discJet (f ∘ Ψ) ζ₀ = discJet (f ∘ Ψ ∘ fun ζ => ζ₀ + ζ) 0 := by
      have := fderiv_comp_add_left (𝕜 := ℝ) (f := f ∘ Ψ) (x := 0) ζ₀
      rw [add_zero] at this
      rw [discJet, discJet, ← this]
      simp [Function.comp_def]
    rw [hz₀, k3] at k2
    rw [k2]
    refine (norm_turnJet_le _ _).trans ?_
    rw [norm_inv, RCLike.norm_conj, hb, inv_one]
    linarith
  · exact ((hΨ'.contDiffOn_comp hf.contMDiffOn).contDiffAt (isOpen_ball.mem_nhds
      (hm hζ))).differentiableAt (by simp)

/-- **Small solutions decay near the punctures** if the equation is nearly linear there. -/
theorem exists_forall_norm_fieldJet_le_of_isNearlyLinear [T1Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hY : IsSurfaceField v σ l Y) {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hS : ∀ p ∈ v.punctures, Continuous (fun x : ℝ × ℝ => S p x.1 x.2) ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      IsSymmetricLoop (S p s) ∧ IsNondegeneratePotential (S p s)) : ∃ η ε : ℝ, 0 < η ∧ 0 < ε ∧
    ∀ K r r₁ : ℝ, 0 < r → r < r₁ → ∀ κ > 0, ∃ κ' > 0, ∀ p ∈ v.punctures, ∀ N ∈ 𝓝[≠] p,
      ∃ N' ∈ 𝓝[≠] p, ∀ R : v.Domain → ℂ × ℂ × ℂ → ℂ, IsTameTerm v Y K ε r₁ R →
        IsNearlyLinear v σ l (S p) p N r₁ η ε κ' R → ∀ f, IsTermSolution v Y R f →
          (∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r) → ∀ z ∈ N', ‖fieldJet Y f z‖ ≤ κ := by
  have key {g : v.Domain → ℝ} (hg : ∀ p ∈ v.punctures, 0 < g p) :
      ∃ c > 0, ∀ p ∈ v.punctures, c ≤ g p := by
    obtain ⟨c, h1, h2⟩ := (((Finset.eventually_all v.punctures).2 fun p hp =>
      nhdsWithin_le_nhds (eventually_le_nhds (hg p hp))).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨c, h2, h1⟩
  choose! ε hε h using fun p hp => exists_forall_norm_fieldJet_le hY hp (hS p hp).1 (hS p hp).2
  obtain ⟨ε₀, hε₀, h0⟩ := key hε
  refine ⟨ε₀, ε₀, hε₀, hε₀, fun K r r₁ hr hr₁ κ hκ => ?_⟩
  choose! κ' hκ' h using fun p hp => h p hp K r r₁ hr hr₁ κ hκ
  obtain ⟨κ₀, hκ₀, h1⟩ := key hκ'
  refine ⟨κ₀, hκ₀, fun p hp N hN => ?_⟩
  obtain ⟨N', hN', h⟩ := h p hp N hN
  exact ⟨N', hN', fun R hR hRN => h R (hR.mono (h0 p hp))
    (hRN.mono (h0 p hp) (h0 p hp) (h1 p hp))⟩

end EmbeddedContact
