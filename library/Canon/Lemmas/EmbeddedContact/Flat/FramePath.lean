/-
A path of metrics between contact forms that differ in narrow tubes.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.EmbeddedContact.Flat.AdjustedPath
import Canon.Lemmas.EmbeddedContact.Flat.PathBounds
import Canon.Lemmas.EmbeddedContact.Flat.TubeFrameBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebCurl

/-!
# A path of metrics

A contact form can be changed in narrow tubes about closed orbits, together with an orthonormal
frame.  The old and the new frame are joined by a path of orthonormal frames of contact forms.
Their bounds do not depend on the width of the tubes, and the path is as short as we like.

## Main results

* `EmbeddedContact.Flat.exists_forall_eventually_exists_path`: the path.
-/

open Complex Filter MeasureTheory Set Topology
open SeibergWitten SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → ℝ} {Ψ : ι → ℝ × ℂ → M}

/-- **A path of metrics** from a contact form to one that differs only in narrow tubes. -/
theorem exists_forall_eventually_exists_path [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] (h : IsReebFrame o he α v) {ρ : ι → ℝ} {H : ι → ℝ × ℂ → ℝ} (hT : ∀ i, 0 < T i)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (he0 : ∀ i t, e 0 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
      e 1 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
      e 2 (Ψ i (t, 0)) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn0 : ∀ x, n x ≠ 0) (C : ℝ) :
    ∃ K, ∀ c > 0, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
      (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ),
      IsReebFrame o he' α' v' → IsFrameChange Ψ C δ e e' α α' v v' →
      ∃ (E : ℝ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
        (hE : ∀ s, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (E s) univ)
        (A : ℝ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (V : ℝ → M → Fin 3 → ℝ),
        (E 0 = e ∧ A 0 = α ∧ V 0 = v) ∧ (E 1 = e' ∧ A 1 = α' ∧ V 1 = v') ∧
        (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          fun p : ℝ × M => Manifold.frameMatrix he (E p.1) p.2 i j) ∧
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun p : ℝ × M => V p.1 p.2) ∧
        ∀ s, IsReebFrame o (hE s) (A s) (V s) ∧
          LargeField.HasFrameBounds (hE s) (fun x => ∑ k, n x k • E s k x) (V s) K ∧
          (∀ x, A s x = α x + Real.smoothTransition s • (α' x - α x)) ∧
          ∀ x i, (∀ j, |deriv (fun s => Manifold.frameMatrix he (E s) x i j) s| ≤ c) ∧
            |deriv (fun s => A s x fun _ => e i x) s| ≤ c := by
  have := Fintype.ofFinite ι
  choose r K hr0 hrρ hK using fun i => exists_adjustedPath_bounds h (hT i) (hΨ i) (he0 i) C
  obtain ⟨C', hC2, hCC, hCK⟩ : ∃ C' : ℝ, 2 ≤ C' ∧ C ≤ C' ∧ ∀ i, K i ≤ C' := by
    refine ⟨max 2 (max C (∑ i, |K i|)), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      fun i => (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |K i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans
          ((le_max_right _ _).trans (le_max_right _ _)))⟩
  obtain ⟨K', hK'⟩ :=
    exists_hasFrameBounds_of_tubes he h.contMDiff hT hΨ hd hrρ hn hn0 C'
  refine ⟨K', fun c hc => ?_⟩
  filter_upwards [eventually_all.2 fun i => hK i (c / 2) (half_pos hc), self_mem_nhdsWithin]
    with δ hδ hδ0 e' he' α' v' h' hc'
  choose R hRC hR hRb using fun i => (hδ i).2 e' he' α' v' h' hc'
  let w (x : M) := frameState he e' α' x - frameState he e α x
  have hwN (x : M) (hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}) : w x = 0 := by
    obtain ⟨h1, h2, h3⟩ := hc'.eq_of_notMem x hx
    have h4 : Manifold.frameMatrix he e' x = Manifold.frameMatrix he e x := by
      ext i j
      exact congrArg (he.coeff j x) (h3 i)
    have h5 : formField e' α' x = formField e α x := funext fun k => by
      rw [formField, formField, h1, h3]
    exact sub_eq_zero.2 (by rw [h'.frameState_eq he, h.frameState_eq he, h2, h4, h5])
  have hall (x : M) (χ : ℝ) (hχ : χ ∈ Icc (0 : ℝ) 1) : IsNearFrame (frameState he e α x + χ • w x) ∧
      ‖w x‖ ≤ c / 2 ∧ ‖fderiv ℝ adjust (frameState he e α x + χ • w x) (w x)‖ ≤ c / 2 := by
    by_cases hx : ∀ i, x ∉ Ψ i '' {p | ‖p.2‖ < δ}
    · rw [hwN x hx, smul_zero, add_zero, map_zero]
      exact ⟨isNearFrame_frameState h x, norm_zero.trans_le (half_pos hc).le,
        norm_zero.trans_le (half_pos hc).le⟩
    · obtain ⟨i, hi⟩ := not_forall.1 hx
      obtain ⟨p, hp, rfl⟩ := not_not.1 hi
      exact (hRb i χ hχ).1 p hp
  obtain ⟨E, hE, V, hE0, hE1, hER, hVE, hsm⟩ :=
    exists_adjustedPath h h' fun x χ hχ => (hall x χ hχ).1
  have hχ (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσ (s : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) s).hasDerivAt
  have hσ2 (s : ℝ) : |deriv Real.smoothTransition s| ≤ 2 :=
    abs_le.2 ⟨by linarith [Real.deriv_smoothTransition_nonneg s],
      Real.deriv_smoothTransition_le_two s⟩
  refine ⟨E, hE, fun s x => α x + Real.smoothTransition s • (α' x - α x), V,
    ⟨hE0.1, by simp, hE0.2⟩, ⟨hE1.1, by simp, hE1.2⟩, fun i j => ?_, ?_, fun s =>
    ⟨hER s, ?_, fun x => rfl, fun x i => ⟨fun j => ?_, ?_⟩⟩⟩
  · have h1 : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) => q.2 i j := by fun_prop
    exact (h1.comp_contMDiff hsm).congr fun p => congrArg (fun q => q.2 i j) (hVE p.1 p.2)
  · exact (contDiff_fst.comp_contMDiff hsm).congr fun p => congrArg Prod.fst (hVE p.1 p.2)
  · refine hK' δ hδ0 (fun i => (hδ i).1) (E s) (hE s) (V s) R (fun i => (hRC i).trans hCC) hR
      ⟨(hER s).contMDiff, (hER s).dotProduct_self, (hER s).codifferential_eq_zero⟩
      (fun x => adjust (frameState he e α x + Real.smoothTransition s • w x))
      (fun x => (hVE s x).symm) (fun x => ?_) (fun x hx => ?_) fun i p hp k => ?_
    · have h1 := (hall x _ (hχ s)).1
      exact ⟨h1.half_le_det.trans_eq (congrArg Matrix.det (congrArg Prod.snd (hVE s x)).symm),
        h1.norm_le.trans hC2⟩
    · have h1 := hVE s x
      have h2 : frameState he e' α' x - frameState he e α x = 0 := hwN x hx
      rw [h2, smul_zero, add_zero, h.adjust_frameState he, Prod.mk_inj] at h1
      refine ⟨h1.1, fun k => ?_⟩
      rw [← Manifold.sum_frameMatrix_smul he (E s), ← Manifold.sum_frameMatrix_smul he e, h1.2]
    · have h1 : ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun x : M => (s, x) :=
        contMDiff_const.prodMk contMDiff_id
      obtain ⟨h2, h3⟩ := (hRb i _ (hχ s)).2 _ (hsm.comp h1) (fun x => rfl) p hp k
      refine ⟨h2.trans (hCK i), fun l => (h3 l).trans ?_⟩
      have h4 : 0 ≤ ∑ s ∈ R i with ‖p.2‖ ≤ 2 * s, s⁻¹ :=
        Finset.sum_nonneg fun s hs => (inv_pos.2 (hR i s (Finset.mem_filter.1 hs).1)).le
      gcongr
      exact hCK i
  · have h1 : (fun s => Manifold.frameMatrix he (E s) x i j) = fun s =>
        (adjust (frameState he e α x + Real.smoothTransition s • w x)).2 i j :=
      funext fun s => congrArg (fun q => q.2 i j) (hVE s x)
    obtain ⟨h2, -, h3⟩ := hall x _ (hχ s)
    have h4 := ((contDiffAt_adjust h2.areaField_ne_zero h2.dotProduct_ne_zero).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (((hσ s).smul_const (w x)).const_add _)
    have h5 : HasDerivAt (fun s => (adjust (frameState he e α x +
        Real.smoothTransition s • w x)).2 i j) _ s :=
      (((ContinuousLinearMap.proj (R := ℝ) j).comp ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ => Fin 3 → ℝ) i).comp (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ)
          (Fin 3 → Fin 3 → ℝ)))).hasFDerivAt).comp_hasDerivAt s h4
    rw [h1, h5.deriv, map_smul, map_smul, smul_eq_mul, abs_mul]
    refine (mul_le_mul (hσ2 s) ?_ (abs_nonneg _) zero_le_two).trans_eq
      (mul_div_cancel₀ c two_ne_zero)
    have h6 (q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) : |q.2 i j| ≤ ‖q‖ :=
      (norm_le_pi_norm (q.2 i) j).trans ((norm_le_pi_norm q.2 i).trans (norm_snd_le q))
    exact (h6 _).trans h3
  · have h1 : HasDerivAt (fun s => (α x + Real.smoothTransition s • (α' x - α x)) fun _ => e i x)
        (deriv Real.smoothTransition s * (w x).2.1 i) s :=
      ((hσ s).mul_const ((w x).2.1 i)).const_add (α x fun _ => e i x)
    rw [h1.deriv, abs_mul]
    refine (mul_le_mul (hσ2 s) ?_ (abs_nonneg _) zero_le_two).trans_eq
      (mul_div_cancel₀ c two_ne_zero)
    exact ((norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (norm_snd_le _))).trans
      (hall x _ (hχ s)).2.1

end EmbeddedContact.Flat
