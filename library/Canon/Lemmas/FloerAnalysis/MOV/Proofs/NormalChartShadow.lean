/-
Normal charts squeezed about their shadow, and the homotopy from the shadow to the arc.
-/
import Canon.Bridge.Proofs.Kirby.BandFrame
import Canon.Lemmas.FloerAnalysis.BP.AvoidingHomotopy
import Canon.Lemmas.FloerAnalysis.MOV.NormalChart
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Normal charts about their shadow

Squeezing space by increasing changes of the three coordinates into a small box about the segment
`[-1, 1]` gives from a normal chart one over the same parametrisation of the surface with range in
any open set about the shadow.  In a normal chart the straight homotopy from the shadow to the
arc, bent out of the plane of the profile, meets the arc only at its ends before the last time.

## Main results

* `FloerAnalysis.MOV.IsNormalChart.exists_squashed`: the squeezed chart.
* `FloerAnalysis.MOV.IsNormalChart.isAvoidingHomotopic`: the homotopy.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Space is squeezed into any open set about the segment `[-1, 1]` of the first axis by a map
which keeps the sign of the height and is the identity near the segment. -/
private theorem exists_boxSquash {V : Set E3} (hV : IsOpen V)
    (hseg : ∀ x ∈ Icc (-1 : ℝ) 1, !₂[x, 0, 0] ∈ V) :
    ∃ (Q : E3 → E3) (ε : ℝ), 0 < ε ∧ ContDiff ℝ ∞ Q ∧
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Q ∧ Injective Q ∧ range Q ⊆ V ∧
      (∀ q, |q 0| < 1 + ε → |q 1| < ε → |q 2| < ε → Q q = q) ∧ ∀ q, Q q 2 ≤ 0 ↔ q 2 ≤ 0 := by
  have hK : IsCompact ((fun x : ℝ => (!₂[x, 0, 0] : E3)) '' Icc (-1) 1) :=
    isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  obtain ⟨δ, hδ, hδV⟩ := hK.exists_thickening_subset_open hV (image_subset_iff.2 hseg)
  have hε : 0 < δ / 8 := by positivity
  obtain ⟨f, hf, hf', hfid, hfb, -⟩ :=
    Kirby.exists_clampMap (show 0 ≤ 1 + δ / 8 by linarith) hε
  obtain ⟨h, hh, hh', hhid, hhb, -⟩ := Kirby.exists_clampMap hε.le hε
  set Q : E3 → E3 := fun q => !₂[f (q 0), h (q 1), h (q 2)]
  have hQ : ContDiff ℝ ∞ Q := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [Q]
    exacts [hf.comp (contDiff_piLp_apply 2), hh.comp (contDiff_piLp_apply 2),
      hh.comp (contDiff_piLp_apply 2)]
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hhm : StrictMono h := strictMono_of_deriv_pos hh'
  refine ⟨Q, δ / 8, hε, hQ, fun v => ?_, fun v w e => ?_, ?_, fun q h0 h1 h2 => ?_, fun q => ?_⟩
  · refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hQ.contMDiff.contMDiffAt) ?_
    rw [mfderiv_eq_fderiv]
    have hd : ∀ (i : Fin 3) {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ →
        (fun p => Q p i) = (fun p : E3 => φ (p i)) →
        ∀ w, fderiv ℝ Q v w i = deriv φ (v i) * w i := fun i φ hφ e w => by
      have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v
        (hQ.differentiable (by simp) v).hasFDerivAt
      have h2 := ((hφ.differentiable (by simp) (v i)).hasDerivAt).comp_hasFDerivAt v
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      have := h1.unique (h2.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq e))
      simpa using DFunLike.congr_fun this w
    have hi : Injective (fderiv ℝ Q v) := (injective_iff_map_eq_zero _).2 fun w hw => by
      have h0 := hd 0 hf (by ext p; simp [Q]) w
      have h1 := hd 1 hh (by ext p; simp [Q]) w
      have h2 := hd 2 hh (by ext p; simp [Q]) w
      rw [hw] at h0 h1 h2
      ext i
      fin_cases i
      · simpa [(hf' (v 0)).ne'] using h0.symm
      · simpa [(hh' (v 1)).ne'] using h1.symm
      · simpa [(hh' (v 2)).ne'] using h2.symm
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Q v).toLinearMap)).1 hi⟩
  · ext i
    fin_cases i
    · exact hfm.injective (by simpa [Q] using congrArg (· 0) e)
    · exact hhm.injective (by simpa [Q] using congrArg (· 1) e)
    · exact hhm.injective (by simpa [Q] using congrArg (· 2) e)
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a₀, b₀⟩ := abs_lt.1 (hfb (v 0))
    refine hδV (Metric.mem_thickening_iff.2 ⟨!₂[max (-1) (min 1 (f (v 0))), 0, 0],
      mem_image_of_mem _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩)
    have hx : |f (v 0) - max (-1) (min 1 (f (v 0)))| ≤ 2 * (δ / 8) := by
      rcases max_cases (-1 : ℝ) (min 1 (f (v 0))) with ⟨e, i⟩ | ⟨e, i⟩ <;>
        rcases min_cases (1 : ℝ) (f (v 0)) with ⟨e', i'⟩ | ⟨e', i'⟩ <;>
        rw [abs_le] <;> constructor <;> linarith
    rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hδ, Fin.sum_univ_three]
    simp only [Q, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero]
    obtain ⟨a₁, b₁⟩ := abs_lt.1 (hhb (v 1))
    obtain ⟨a₂, b₂⟩ := abs_lt.1 (hhb (v 2))
    nlinarith [sq_le_sq.2 (hx.trans (le_abs_self _)),
      show h (v 1) ^ 2 ≤ (2 * (δ / 8)) ^ 2 from sq_le_sq' (by linarith) (by linarith),
      show h (v 2) ^ 2 ≤ (2 * (δ / 8)) ^ 2 from sq_le_sq' (by linarith) (by linarith)]
  · ext i
    fin_cases i
    · simp [Q, hfid _ h0.le]
    · simp [Q, hhid _ h1.le]
    · simp [Q, hhid _ h2.le]
  · show h (q 2) ≤ 0 ↔ _
    conv_lhs => rw [← hhid 0 (by rw [abs_zero]; exact hε.le), hhm.le_iff_le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M]
  {S : Type*} {u : S × ℝ → M} {A : Set M} {σ : EuclideanSpace ℝ (Fin 2) → S} {η : ℝ} {a : Set M}
  {ψ : E3 → M}

namespace IsNormalChart

/-- The chart on the shadow is the parametrisation of the surface. -/
theorem apply_shadow (h : IsNormalChart u A σ η a ψ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ψ !₂[x, 0, 0] = u (σ !₂[x, 0], 0) := by
  have h1 : |x| ≤ 1 := abs_le.2 hx
  rw [h.eq_box _ (by simp; linarith [h.eta_pos]) (by simpa using h.eta_pos)
    (by simpa using h.eta_pos)]
  simp [horizontal]

/-- A chart is injective. -/
theorem injective (h : IsNormalChart u A σ η a ψ) : Injective ψ :=
  let ⟨_, hg, _⟩ := h.exists_leftInverse
  LeftInverse.injective hg

/-- **A squeezed chart.**  There is a normal chart over the same parametrisation with range in a
given open set about the shadow and in the range of the given chart. -/
theorem exists_squashed (h : IsNormalChart u A σ η a ψ) {V : Set M} (hV : IsOpen V)
    (hσV : ∀ x ∈ Icc (-1 : ℝ) 1, u (σ !₂[x, 0], 0) ∈ V) :
    ∃ (η' : ℝ) (ψ' : E3 → M), IsNormalChart u A σ η' (ψ' '' arcProfile) ψ' ∧
      range ψ' ⊆ V ∩ range ψ := by
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  obtain ⟨Q, ε, hε, hQ, hQl, hQi, hQV, hQid, hQ2⟩ := exists_boxSquash
    (hV.preimage h.contMDiff.continuous) fun x hx => by
      show ψ _ ∈ V
      rw [h.apply_shadow hx]
      exact hσV x hx
  refine ⟨min ε η, ψ ∘ Q,
    { eta_pos := lt_min hε h.eta_pos
      contMDiff := h.contMDiff.comp hQ.contMDiff
      isOpen_range := ?_
      exists_leftInverse := ?_
      mem_iff := fun q => (h.mem_iff _).trans (hQ2 q)
      eq_box := fun q h0 h1 h2 => ?_
      image_eq := rfl }, ?_⟩
  · rw [range_comp]
    have : ψ '' range Q = range ψ ∩ g ⁻¹' range Q := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨mem_range_self q, by rwa [mem_preimage, hg]⟩
      · rintro ⟨⟨q, rfl⟩, hq⟩
        exact ⟨q, by rwa [mem_preimage, hg] at hq, rfl⟩
    rw [this]
    exact ContinuousOn.isOpen_inter_preimage
      (fun x hx => (hgs x hx).continuousAt.continuousWithinAt) h.isOpen_range hQl.isOpen_range
  · refine ⟨invFun Q ∘ g, fun q => ?_, ?_⟩
    · show invFun Q (g (ψ (Q q))) = q
      rw [hg, leftInverse_invFun hQi]
    · rintro _ ⟨q, rfl⟩
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun Q) (Q q) := by
        refine ((hQl q).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [(hQl q).localInverse_eventuallyEq_right] with y hy
        exact (congrArg (invFun Q) hy).symm.trans (leftInverse_invFun hQi _)
      show ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun Q ∘ g) (ψ (Q q))
      exact ContMDiffAt.comp _ (by rw [hg]; exact h1) (hgs _ (mem_range_self _))
  · show ψ (Q q) = _
    rw [hQid q (lt_of_lt_of_le h0 (by linarith [min_le_left ε η]))
      (lt_of_lt_of_le h1 (min_le_left _ _)) (lt_of_lt_of_le h2 (min_le_left _ _))]
    exact h.eq_box q (lt_of_lt_of_le h0 (by linarith [min_le_right ε η]))
      (lt_of_lt_of_le h1 (min_le_right _ _)) (lt_of_lt_of_le h2 (min_le_right _ _))
  · rintro _ ⟨q, rfl⟩
    exact ⟨hQV (mem_range_self q), mem_range_self _⟩

/-- **The homotopy from the shadow to the arc.**  It stays in the side and in the range of the
chart, and at interior parameters it meets the arc at the last time only. -/
theorem isAvoidingHomotopic (h : IsNormalChart u A σ η a ψ) {β : ℝ → M}
    (hβ : ContinuousOn β (Icc 0 1)) (hβa : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ a)
    (h0 : β 0 = u (σ !₂[-1, 0], 0)) (h1 : β 1 = u (σ !₂[1, 0], 0)) :
    BP.IsAvoidingHomotopic (A ∩ range ψ) a (fun s => u (σ !₂[2 * s - 1, 0], 0)) β := by
  obtain ⟨g, hg, hgs⟩ := h.exists_leftInverse
  have hgc : ContinuousOn g (range ψ) := fun x hx =>
    (hgs x hx).continuousAt.continuousWithinAt
  have haψ : a ⊆ range ψ := h.image_eq ▸ image_subset_range _ _
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, g (β s) ∈ arcProfile ∧ ψ (g (β s)) = β s := fun s hs => by
    obtain ⟨q, hq, hqs⟩ := h.image_eq.ge (hβa s hs)
    rw [← hqs, hg]
    exact ⟨hq, rfl⟩
  set c : ℝ → E3 := fun s => !₂[2 * s - 1, 0, 0] with hc
  have hcc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  set H : ℝ × ℝ → E3 := fun p => (1 - p.2) • c p.1 + p.2 • g (β p.1) +
    (p.2 * (1 - p.2) * (p.1 * (1 - p.1))) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hH
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) :=
    (((continuous_const.sub continuous_snd).continuousOn.smul
      (hcc.comp continuous_fst).continuousOn).add
      (continuous_snd.continuousOn.smul ((hgc.comp hβ fun s hs => haψ (hβa s hs)).comp
        continuous_fst.continuousOn fun p hp => hp.1))).add
      ((by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.2 * (1 - p.2) * (p.1 * (1 - p.1))) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          ).continuousOn
  have hsh : ∀ s ∈ Icc (0 : ℝ) 1, ψ (c s) = u (σ !₂[2 * s - 1, 0], 0) := fun s hs =>
    h.apply_shadow ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hend : ∀ s ∈ ({0, 1} : Set ℝ), g (β s) = c s := fun s hs => by
    rcases hs with rfl | rfl
    · rw [h0, show u (σ !₂[-1, 0], 0) = ψ (c 0) by rw [hsh 0 (by simp)]; norm_num, hg]
    · rw [h1, show u (σ !₂[1, 0], 0) = ψ (c 1) by rw [hsh 1 (by simp)]; norm_num, hg]
  refine ⟨ψ ∘ H, h.contMDiff.continuous.comp_continuousOn hHc, fun s hs => ⟨?_, ?_⟩,
    fun t ht => ⟨?_, ?_⟩, fun p hp => ⟨(h.mem_iff _).2 ?_, mem_range_self _⟩,
    fun s hs t ht hm => ?_⟩
  · simpa [H] using hsh s hs
  · simpa [H] using (hq s hs).2
  · show ψ (H (0, t)) = u (σ !₂[2 * 0 - 1, 0], 0)
    rw [← hsh 0 (by simp)]
    simp [H, hend 0 (by simp), ← add_smul]
  · show ψ (H (1, t)) = u (σ !₂[2 * 1 - 1, 0], 0)
    rw [← hsh 1 (by simp)]
    simp [H, hend 1 (by simp), ← add_smul]
  · have hz := (bounds_of_mem_arcProfile (hq _ hp.1).1).2.2.2
    simp only [H, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val,
      PiLp.single_apply]
    simp only [show (2 : Fin 3) ≠ 1 by decide, if_false, mul_zero, add_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hp.2.1 hz
  · obtain ⟨q, hqa, hqe⟩ := h.image_eq.ge hm
    obtain rfl := h.injective hqe
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨hH0, hH1, -, -⟩ := bounds_of_mem_arcProfile hqa
    have hy := (bounds_of_mem_arcProfile (hq s hs').1).2.1
    simp only [H, c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero, PiLp.single_apply, if_true, mul_one, mul_zero, zero_add, hy] at hH1
    rcases ht.1.lt_or_eq with ht' | rfl
    · have : 0 < t * (1 - t) * (s * (1 - s)) := by
        have := hs.1; have := hs.2; have := ht.2
        positivity
      linarith
    · simp only [H, sub_zero, one_smul, zero_smul, add_zero, zero_mul] at hqa
      rcases hqa with ⟨-, ⟨hx, -⟩ | ⟨hz, -⟩⟩
      · simp [c] at hx
        rcases abs_eq (zero_le_one' ℝ) |>.1 hx with hx | hx
        · linarith [hs.2]
        · linarith [hs.1]
      · simp [c] at hz
        linarith

end IsNormalChart

end FloerAnalysis.MOV

end
