/-
Bounds for the derivatives of a function after a change of the second variable of a product.
-/
import Canon.Lemmas.Calculus.SecondFactor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Changes of the second variable

Let `f` be a smooth function of the time and of a point of an open set.  After a smooth change of
the point and a smooth linear change of the values its derivatives are bounded by those of `f`, over
compact sets of points and for all times.

## Main results

* `IsCompact.exists_norm_iteratedFDeriv_change_le`: the bounds.
-/

open scoped ContDiff
open Set

variable {E E' F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The time has bounded derivatives. -/
theorem norm_iteratedFDeriv_fst_le_one {j : ℕ} (hj : 1 ≤ j) (p : ℝ × E) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × E => q.1) p‖ ≤ 1 := by
  show ‖iteratedFDeriv ℝ j (id ∘ ContinuousLinearMap.fst ℝ ℝ E) p‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (contDiff_id (n := j)) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ E)).trans ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ', deriv_id',
    iteratedDeriv_const]
  split_ifs <;> simp

/-- **Changes of the second variable and of the values** keep bounds for the derivatives. -/
theorem IsCompact.exists_norm_iteratedFDeriv_change_le {U K : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {V : Set E'} (hV : IsOpen V) {ψ : E → E'}
    (hψ : ContDiffOn ℝ ∞ ψ U) (hUV : MapsTo ψ U V) {Φ : E → F →L[ℝ] G} (hΦ : ContDiffOn ℝ ∞ Φ U)
    (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ f : ℝ × E' → F, ContDiffOn ℝ ∞ f (univ ×ˢ V) →
      ∀ p ∈ (univ : Set ℝ) ×ˢ K, ‖iteratedFDeriv ℝ k (fun q : ℝ × E => Φ q.2 (f (q.1, ψ q.2))) p‖ ≤
        c * ∑ m ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ m f (p.1, ψ p.2)‖ := by
  have hi (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  have hU' : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hV' : IsOpen ((univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV
  choose a ha using hK.exists_norm_iteratedFDeriv_comp_snd_le (G := ℝ) hU hKU hΦ
  choose b hb using hK.exists_norm_iteratedFDeriv_comp_snd_le (G := ℝ) hU hKU hψ
  have hψ' : ContDiffOn ℝ ∞ (fun q : ℝ × E => ψ q.2) (univ ×ˢ U) :=
    hψ.comp contDiffOn_snd fun q hq => hq.2
  have hΨ : ContDiffOn ℝ ∞ (fun q : ℝ × E => (q.1, ψ q.2)) (univ ×ˢ U) := contDiffOn_fst.prodMk hψ'
  set D : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), |b j|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hD' {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {p : ℝ × E} (hp : p ∈ (univ : Set ℝ) ×ˢ K) :
      ‖iteratedFDerivWithin ℝ j (fun q : ℝ × E => (q.1, ψ q.2)) (univ ×ˢ U) p‖ ≤ D ^ j := by
    have hp' : p ∈ (univ : Set ℝ) ×ˢ U := prod_mono_right hKU hp
    rw [iteratedFDerivWithin_of_isOpen _ hU' hp', iteratedFDeriv_prodMk (n := ∞) contDiffAt_fst
      (hψ'.contDiffAt (hU'.mem_nhds hp')) (hi j), ContinuousMultilinearMap.opNorm_prod]
    refine (max_le ((norm_iteratedFDeriv_fst_le_one hj p).trans hD) ?_).trans
      (le_self_pow₀ hD (Nat.one_le_iff_ne_zero.1 hj))
    refine (hb j p hp).trans ((le_abs_self _).trans (le_add_of_nonneg_of_le zero_le_one ?_))
    exact Finset.single_le_sum (f := fun j => |b j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hjk))
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |a j| * ((k - j).factorial * D ^ (k - j)),
    Finset.sum_nonneg fun _ _ => by positivity, fun f hf p hp => ?_⟩
  have hp' : p ∈ (univ : Set ℝ) ×ˢ U := prod_mono_right hKU hp
  have hm : MapsTo (fun q : ℝ × E => (q.1, ψ q.2)) (univ ×ˢ U) (univ ×ˢ V) :=
    fun q hq => ⟨mem_univ _, hUV hq.2⟩
  set R := ∑ m ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ m f (p.1, ψ p.2)‖
  have h1 := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (N := ∞) (n := k)
    (f := fun q : ℝ × E => Φ q.2) (g := f ∘ fun q : ℝ × E => (q.1, ψ q.2)) (s := univ ×ˢ U)
    (hΦ.comp contDiffOn_snd fun q hq => hq.2) (hf.comp hΨ hm) hU'.uniqueDiffOn hp' (hi k)
  rw [iteratedFDerivWithin_of_isOpen _ hU' hp'] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h2 : ‖iteratedFDerivWithin ℝ (k - j) (f ∘ fun q : ℝ × E => (q.1, ψ q.2)) (univ ×ˢ U) p‖ ≤
      (k - j).factorial * R * D ^ (k - j) := by
    refine norm_iteratedFDerivWithin_comp_le hf hΨ (hi _) hV'.uniqueDiffOn hU'.uniqueDiffOn hm hp'
      (fun m hm' => ?_) fun m hm' hmk => hD' hm' (hmk.trans (Nat.sub_le _ _)) hp
    rw [iteratedFDerivWithin_of_isOpen _ hV' (hm hp')]
    exact Finset.single_le_sum (f := fun m => ‖iteratedFDeriv ℝ m f (p.1, ψ p.2)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le
        (hm'.trans (Nat.sub_le _ _))))
  have h3 : ‖iteratedFDerivWithin ℝ j (fun q : ℝ × E => Φ q.2) (univ ×ˢ U) p‖ ≤ |a j| := by
    rw [iteratedFDerivWithin_of_isOpen _ hU' hp']
    exact (ha j p hp).trans (le_abs_self _)
  calc (k.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (fun q : ℝ × E => Φ q.2) (univ ×ˢ U) p‖ *
        ‖iteratedFDerivWithin ℝ (k - j) (f ∘ fun q : ℝ × E => (q.1, ψ q.2)) (univ ×ˢ U) p‖
      ≤ (k.choose j : ℝ) * |a j| * ((k - j).factorial * R * D ^ (k - j)) := by gcongr
    _ = _ := by ring
