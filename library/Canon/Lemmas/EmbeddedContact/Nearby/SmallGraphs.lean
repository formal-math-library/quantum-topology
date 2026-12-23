/-
Graphs of small functions over a holomorphic curve are near the curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Small graphs

A holomorphic curve moved along a small normal field is near the curve, with its first derivatives.

## Main results

* `EmbeddedContact.exists_forall_isNear_moved`: small normal fields.
-/

universe u

open Complex FarFloer.Taubes Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- **Graphs of small functions** are near the curve. -/
theorem exists_forall_isNear_moved (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : M → F}
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
    (hι' : ∀ x, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x)) {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0,
      ∀ g : u.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior →
        (∀ z ∈ u.interior, jetSize Y g z ≤ ρ) →
          IsNear ι u (moved E u (frameSection α J u f g ())).map fun _ => δ := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨r₂, K, hr₂, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hu hι
  obtain ⟨r₃, K', hr₃, hK'⟩ := exists_forall_norm_constantMove_sub_le hα hn hJ hE hu hι
  obtain ⟨-, hT2, -, -, hus, -⟩ := hu.isCurve
  have hY := hu.isSurfaceField.ne_zero
  set r := min r₁ (min r₂ r₃)
  have hr : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  set ρ := min (r / 2) (δ / (1 + |K'| + |K| * |K|))
  have hρ : 0 < ρ := by positivity
  have hρδ : (1 + |K'| + |K| * |K|) * ρ ≤ δ := by
    rw [← le_div_iff₀' (by positivity)]
    exact min_le_right _ _
  refine ⟨ρ, hρ, fun g hg hgρ => ?_⟩
  have hg' (z) (hz : z ∈ u.interior) := hg.contMDiffAt (isOpen_punctured.mem_nhds hz)
  have h2 (z) (hz : z ∈ u.interior) : ‖g z‖ ≤ ρ := by
    refine le_trans ?_ (hgρ z hz)
    rw [jetSize, add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h3 (z) (hz : z ∈ u.interior) : ‖g z‖ < r :=
    (h2 z hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  have h4 (z) (hz : z ∈ u.interior) := h1 z hz (g z) ((h3 z hz).trans_le (min_le_left _ _))
  set w := moved E u (frameSection α J u f g ())
  have hw (z) (hz : z ∈ u.interior) : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ w.map z :=
    ContMDiffAt.comp (g := fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1)
      (f := fun z => (z, g z)) z (h4 z hz).1 (contMDiffAt_id.prodMk (hg' z hz))
  refine ⟨fun z hz => (hw z hz).contMDiffWithinAt, fun z hz => ?_, fun z a hz => ?_⟩
  · refine (hK' z hz (g z) ((h3 z hz).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))).trans ?_
    calc K' * ‖g z‖ ≤ |K'| * ρ :=
          mul_le_mul (le_abs_self _) (h2 z hz) (norm_nonneg _) (abs_nonneg _)
      _ ≤ (1 + |K'| + |K| * |K|) * ρ := by gcongr; nlinarith [abs_nonneg K]
      _ ≤ δ := hρδ
  · obtain ⟨c, rfl⟩ : ∃ c, a = Y z * c := ⟨a / Y z, (mul_div_cancel₀ a (hY z hz)).symm⟩
    set dg : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
    have h5 := hasMFDerivAt_image hι ((hw z hz).mdifferentiableAt (by simp))
    have h6 := hasMFDerivAt_image hι
      ((hus.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp))
    have h7 : ((ContinuousLinearMap.id ℝ ℝ).prodMap (show Space →L[ℝ] F from
        mfderiv (𝓡 3) 𝓘(ℝ, F) ι (w.map z).2)).comp (curveDeriv w z) (Y z * c) =
          imageDeriv ι α J E u f Y z (g z) (c, dg (Y z * c)) :=
      congrArg ((ContinuousLinearMap.id ℝ ℝ).prodMap (show Space →L[ℝ] F from
        mfderiv (𝓡 3) 𝓘(ℝ, F) ι (w.map z).2)) (curveDeriv_moved (Y := Y)
          ((h4 z hz).1.mdifferentiableAt (by simp)) ((hg' z hz).mdifferentiableAt (by simp)) c)
    have h8 := imageDeriv_zero (ι := ι) (α := α) (J := J) (v := u) (e := f) (Y := Y) hE z c
    have h9 : ‖dg (Y z * c)‖ ≤ (‖dg (Y z)‖ + ‖dg (I * Y z)‖) * ‖c‖ := by
      have h10 : Y z * c = c.re • Y z + c.im • (I * Y z) := by
        conv_lhs => rw [← re_add_im c]
        simp only [real_smul]
        ring
      rw [h10, map_add, map_smul, map_smul, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, mul_comm, Real.norm_eq_abs]
        gcongr
        exact abs_re_le_norm c
      · rw [norm_smul, mul_comm, Real.norm_eq_abs]
        gcongr
        exact abs_im_le_norm c
    have h10 := hK z hz (g z) ((h3 z hz).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h11 := (hK z hz 0 (by simpa using hr₂)).2.2 hι' (c, 0)
    have h12 : (show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
        (fun z => ((w.map z).1 - (u.map z).1, ι (w.map z).2 - ι (u.map z).2)) z) (Y z * c) =
          (imageDeriv ι α J E u f Y z (g z) - imageDeriv ι α J E u f Y z 0) (c, 0) +
            imageDeriv ι α J E u f Y z (g z) (0, dg (Y z * c)) := by
      refine (DFunLike.congr_fun (h5.sub h6).mfderiv (Y z * c)).trans ?_
      refine (congrArg₂ (· - ·) h7 h8.symm).trans ?_
      rw [sub_apply, sub_add_eq_add_sub, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      rfl
    have h13 : (show ℂ →L[ℝ] ℝ × F from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F)
        (fun z => ((u.map z).1, ι (u.map z).2)) z) (Y z * c) =
          imageDeriv ι α J E u f Y z 0 (c, 0) :=
      (DFunLike.congr_fun h6.mfderiv (Y z * c)).trans h8.symm
    refine (congrArg norm h12).trans_le (le_trans ?_ (congrArg (fun x => δ * ‖x‖) h13).ge)
    have h14 : ‖c‖ ≤ |K| * ‖imageDeriv ι α J E u f Y z 0 (c, 0)‖ := by
      refine (by simp : ‖c‖ ≤ ‖(c, (0 : ℂ))‖).trans (h11.trans ?_)
      gcongr
      exact le_abs_self K
    calc _ ≤ |K| * ‖g z‖ * ‖c‖ + |K| * ((‖dg (Y z)‖ + ‖dg (I * Y z)‖) * ‖c‖) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [show ‖(c, (0 : ℂ))‖ = ‖c‖ by simp]
            gcongr
            exact h10.2.1.trans (by gcongr; exact le_abs_self K)
          · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [show ‖((0 : ℂ), dg (Y z * c))‖ = ‖dg (Y z * c)‖ by simp]
            gcongr
            exact h10.1.trans (le_abs_self K)
      _ = |K| * jetSize Y g z * ‖c‖ := by
          rw [jetSize]
          ring
      _ ≤ |K| * ρ * (|K| * ‖imageDeriv ι α J E u f Y z 0 (c, 0)‖) := by
          gcongr
          exact hgρ z hz
      _ = |K| * |K| * ρ * ‖imageDeriv ι α J E u f Y z 0 (c, 0)‖ := by ring
      _ ≤ δ * ‖imageDeriv ι α J E u f Y z 0 (c, 0)‖ := by
          gcongr
          refine le_trans ?_ hρδ
          gcongr
          exact le_add_of_nonneg_left (add_nonneg zero_le_one (abs_nonneg K'))

end EmbeddedContact
