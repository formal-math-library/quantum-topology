import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Defs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Finiteness.Prod

noncomputable section
open Set Topology Manifold ClosedOrientedManifold
open scoped Manifold ContDiff
universe u
local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "ℍ" n:max => ModelProd (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace 1)
namespace BordismConstruction
variable (n : ℕ)

namespace LocalInverse

lemma boot {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E} {s : Set F} {t : Set E}
    (hf : ContDiffOn ℝ ∞ f t) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hgc : ContinuousOn g s) (hmaps : MapsTo g s t)
    (hinv : ∀ z ∈ s, (fderivWithin ℝ f t (g z)).IsInvertible)
    (hg : ∀ z ∈ s, HasFDerivWithinAt g
      (ContinuousLinearMap.inverse (fderivWithin ℝ f t (g z))) s z) :
    ContDiffOn ℝ ∞ g s := by
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero => simpa using hgc
  | succ m ih =>
    have h1 : ContDiffOn ℝ (m : ℕ∞) (fun z => ContinuousLinearMap.inverse
        (fderivWithin ℝ f t (g z))) s := by
      intro z hz
      have hA : ContDiffAt ℝ (m : ℕ∞) ContinuousLinearMap.inverse (fderivWithin ℝ f t (g z)) :=
        (hinv z hz).contDiffAt_map_inverse
      have hB : ContDiffWithinAt ℝ (m : ℕ∞) (fun z => fderivWithin ℝ f t (g z)) s z :=
        ((hf.fderivWithin ht (by exact_mod_cast le_top)) (g z) (hmaps hz)).comp z (ih z hz) hmaps
      exact hA.comp_contDiffWithinAt z hB
    have h2 := (contDiffOn_succ_iff_fderivWithin (n := (m : ℕ∞)) hs).2
      ⟨fun z hz => (hg z hz).differentiableWithinAt, by simp,
        h1.congr fun z hz => (hg z hz).fderivWithin (hs z hz)⟩
    exact_mod_cast h2

abbrev Ev (n : ℕ) := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin 1)

/-- the closed half-space `0 ≤ κ` -/
def Hs (n : ℕ) : Set (Ev n) := {z | 0 ≤ z.2 0}

/-- the nearest-point projection onto the half-space -/
def pr {n : ℕ} (z : Ev n) : Ev n := (z.1, max (z.2 0) 0 • EuclideanSpace.single 0 1)

variable {n}

lemma continuous_pr : Continuous (pr (n := n)) := by
  unfold pr; fun_prop

lemma pr_of_mem {z : Ev n} (hz : z ∈ Hs n) : pr z = z := by
  refine Prod.ext rfl ?_
  ext i; fin_cases i; simp [pr, max_eq_left (show 0 ≤ z.2 0 from hz)]

lemma pr_mem (z : Ev n) : pr z ∈ Hs n := by simp [pr, Hs]

lemma pr_lip (a b : Ev n) : ‖pr a - pr b‖ ≤ ‖a - b‖ := by
  simp only [pr, Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  refine max_le_max le_rfl ?_
  rw [← sub_smul, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have := PiLp.norm_apply_le (a.2 - b.2) 0
  simpa [Real.norm_eq_abs] using this

lemma convex_Hs : Convex ℝ (Hs n) := by
  intro x hx y hy a b ha hb hab
  simp only [Hs, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd] at *
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  positivity

lemma isOpen_pos : IsOpen {z : Ev n | 0 < z.2 0} := isOpen_lt continuous_const (by fun_prop)

lemma uniqueDiffOn_Hs {D : Set (Ev n)} (hD : IsOpen D) : UniqueDiffOn ℝ (D ∩ Hs n) := by
  rw [inter_comm]
  refine (uniqueDiffOn_convex convex_Hs ?_).inter hD
  refine ⟨(0, EuclideanSpace.single 0 1), mem_interior.2 ⟨{z : Ev n | 0 < z.2 0},
    fun z (hz : 0 < z.2 0) => hz.le, isOpen_pos, by simp⟩⟩

lemma strict {f : Ev n → Ev n} {D : Set (Ev n)} {p : Ev n} (hD : IsOpen D) (hpD : p ∈ D)
    (hpH : p ∈ Hs n) (hf : ContDiffOn ℝ ∞ f (D ∩ Hs n)) :
    HasStrictFDerivAt (fun z => f (pr z) + fderivWithin ℝ f (D ∩ Hs n) p (z - pr z))
      (fderivWithin ℝ f (D ∩ Hs n) p) p := by
  set t := D ∩ Hs n
  set L := fderivWithin ℝ f t p
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_Hs hD
  have hcont : ContinuousWithinAt (fderivWithin ℝ f t) t p :=
    (hf.continuousOn_fderivWithin ht (by simp)) p ⟨hpD, hpH⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousWithinAt_iff.1 hcont ε hε
  obtain ⟨δ', hδ', hδD⟩ := Metric.isOpen_iff.1 hD p hpD
  set r := min δ δ'
  have hr : 0 < r := lt_min hδ hδ'
  set s := Metric.ball p r ∩ Hs n
  have hst : s ⊆ t := fun z hz =>
    ⟨hδD (Metric.ball_subset_ball (min_le_right _ _) hz.1), hz.2⟩
  have hder : ∀ z ∈ s, HasFDerivWithinAt f (fderivWithin ℝ f t z) s z := fun z hz =>
    ((hf.differentiableOn (by simp) z (hst hz)).hasFDerivWithinAt).mono hst
  have hbound : ∀ z ∈ s, ‖fderivWithin ℝ f t z - L‖ ≤ ε := fun z hz => by
    have := hδε (hst hz) (Metric.ball_subset_ball (min_le_left _ _) hz.1)
    rw [dist_eq_norm] at this; exact this.le
  have hs : Convex ℝ s := (convex_ball p r).inter convex_Hs
  have hprs : ∀ z ∈ Metric.ball p r, pr z ∈ s := fun z hz => by
    refine ⟨?_, pr_mem z⟩
    rw [Metric.mem_ball, dist_eq_norm] at *
    have := pr_lip z p
    rw [pr_of_mem hpH] at this
    exact this.trans_lt hz
  have hev : ∀ᶠ q in 𝓝 (p, p), q ∈ Metric.ball p r ×ˢ Metric.ball p r :=
    prod_mem_nhds (Metric.ball_mem_nhds p hr) (Metric.ball_mem_nhds p hr)
  filter_upwards [hev] with q hq
  have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hbound (hprs _ hq.2)
    (hprs _ hq.1)
  have e : f (pr q.1) + L (q.1 - pr q.1) - (f (pr q.2) + L (q.2 - pr q.2)) - L (q.1 - q.2) =
      f (pr q.1) - f (pr q.2) - L (pr q.1 - pr q.2) := by
    simp only [map_sub]; abel
  rw [e]
  exact key.trans (mul_le_mul_of_nonneg_left (pr_lip _ _) hε.le)

/-- the last coordinate, as a continuous linear functional -/
def κ (n : ℕ) : Ev n →L[ℝ] ℝ :=
  (EuclideanSpace.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)

@[simp] lemma κ_apply (z : Ev n) : κ n z = z.2 0 := rfl

lemma nonneg_dir {f : Ev n → Ev n} {D : Set (Ev n)} {p : Ev n} (hD : IsOpen D) (hpD : p ∈ D)
    (hp0 : p.2 0 = 0) (hf : ContDiffOn ℝ ∞ f (D ∩ Hs n)) (hmaps : MapsTo f (D ∩ Hs n) (Hs n))
    (hbd : ∀ z ∈ D ∩ Hs n, z.2 0 = 0 → (f z).2 0 = 0) {y : Ev n} (hy : 0 ≤ y.2 0) :
    0 ≤ (fderivWithin ℝ f (D ∩ Hs n) p y).2 0 := by
  set t := D ∩ Hs n
  have hpt : p ∈ t := ⟨hpD, le_of_eq hp0.symm⟩
  have hfd : HasFDerivWithinAt f (fderivWithin ℝ f t p) t p :=
    (hf.differentiableOn (by simp) p hpt).hasFDerivWithinAt
  have hmin : IsLocalMinOn (fun z => κ n (f z)) t p :=
    Filter.eventually_of_mem self_mem_nhdsWithin fun z hz => by
      simp only [κ_apply, hbd p hpt hp0]; exact hmaps hz
  have hder := (κ n).hasFDerivAt.comp_hasFDerivWithinAt p hfd
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD p hpD
  set ε := r / (‖y‖ + 1)
  have hε : 0 < ε := div_pos hr (by positivity)
  have hseg : segment ℝ p (p + ε • y) ⊆ t := by
    refine ((convex_ball p r).inter convex_Hs).segment_subset ⟨Metric.mem_ball_self hr, hpt.2⟩
      ⟨?_, ?_⟩ |>.trans fun z hz => ⟨hrD hz.1, hz.2⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      have h1 : ‖y‖ < ‖y‖ + 1 := by linarith
      calc ε * ‖y‖ < ε * (‖y‖ + 1) := by gcongr
        _ = r := div_mul_cancel₀ _ (by positivity)
    · show 0 ≤ (p + ε • y).2 0
      simp [hp0]; positivity
  have := hmin.hasFDerivWithinAt_nonneg hder (mem_posTangentConeAt_of_segment_subset hseg)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_smul, κ_apply] at this
  simp only [smul_eq_mul] at this
  exact (mul_nonneg_iff_of_pos_left hε).1 this

lemma sign {f : Ev n → Ev n} {D : Set (Ev n)} {p : Ev n} (hD : IsOpen D) (hpD : p ∈ D)
    (hp0 : p.2 0 = 0) (hf : ContDiffOn ℝ ∞ f (D ∩ Hs n)) (hmaps : MapsTo f (D ∩ Hs n) (Hs n))
    (hbd : ∀ z ∈ D ∩ Hs n, z.2 0 = 0 → (f z).2 0 = 0)
    (hsurj : Function.Surjective (fderivWithin ℝ f (D ∩ Hs n) p)) :
    (∀ w, (fderivWithin ℝ f (D ∩ Hs n) p (w, 0)).2 0 = 0) ∧
      0 < (fderivWithin ℝ f (D ∩ Hs n) p (0, EuclideanSpace.single 0 1)).2 0 := by
  set L := fderivWithin ℝ f (D ∩ Hs n) p
  have h0 : ∀ w, (L (w, 0)).2 0 = 0 := fun w => by
    have a := nonneg_dir hD hpD hp0 hf hmaps hbd (y := (w, 0)) (by simp)
    have b := nonneg_dir hD hpD hp0 hf hmaps hbd (y := (-w, 0)) (by simp)
    have : ((-w, 0) : Ev n) = -(w, 0) := by simp
    rw [this, map_neg] at b
    simp only [Prod.snd_neg, PiLp.neg_apply] at b
    linarith
  refine ⟨h0, lt_of_le_of_ne (nonneg_dir hD hpD hp0 hf hmaps hbd (by simp)) fun hc => ?_⟩
  obtain ⟨v, hv⟩ := hsurj (0, EuclideanSpace.single 0 1)
  have hdec : v = (v.1, 0) +
      v.2 0 • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
    refine Prod.ext (by simp) ?_
    ext i; fin_cases i; simp
  have := congrArg (fun z : Ev n => z.2 0) hv
  rw [hdec, map_add, map_smul] at this
  simp only [Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0,
    ← hc] at this
  simp at this

lemma model {f : Ev n → Ev n} {D : Set (Ev n)} {p : Ev n} (hD : IsOpen D) (hpD : p ∈ D)
    (hpH : p ∈ Hs n) (hf : ContDiffOn ℝ ∞ f (D ∩ Hs n)) (hmaps : MapsTo f (D ∩ Hs n) (Hs n))
    (hbd : ∀ z ∈ D ∩ Hs n, z.2 0 = 0 → (f z).2 0 = 0)
    (hinj : Function.Injective (fderivWithin ℝ f (D ∩ Hs n) p)) :
    ∃ A B : Set (Ev n), ∃ g : Ev n → Ev n, IsOpen A ∧ IsOpen B ∧ p ∈ A ∧ A ⊆ D ∧ f p ∈ B ∧
      MapsTo f (A ∩ Hs n) (B ∩ Hs n) ∧ MapsTo g (B ∩ Hs n) (A ∩ Hs n) ∧
      (∀ z ∈ A ∩ Hs n, g (f z) = z) ∧ (∀ w ∈ B ∩ Hs n, f (g w) = w) ∧
      ContDiffOn ℝ ∞ g (B ∩ Hs n) := by
  set t := D ∩ Hs n
  set L := fderivWithin ℝ f t p
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective (f := (L : Ev n →ₗ[ℝ] Ev n))).1 hinj
  set Le : Ev n ≃L[ℝ] Ev n :=
    (LinearEquiv.ofBijective (L : Ev n →ₗ[ℝ] Ev n) ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hLe : (Le : Ev n →L[ℝ] Ev n) = L := ContinuousLinearMap.ext fun v => rfl
  set F : Ev n → Ev n := fun z => f (pr z) + L (z - pr z)
  have hF : HasStrictFDerivAt F (Le : Ev n →L[ℝ] Ev n) p := hLe ▸ strict hD hpD hpH hf
  set ψ := hF.toOpenPartialHomeomorph F
  have hψ : ∀ z, ψ z = F z := fun z => by
    rw [show (ψ : Ev n → Ev n) = F from hF.toOpenPartialHomeomorph_coe]
  have hFf : ∀ z ∈ Hs n, F z = f z := fun z hz => by simp [F, pr_of_mem hz]
  obtain ⟨O, hO, hpO, hOc⟩ : ∃ O, IsOpen O ∧ p ∈ O ∧ ∀ z ∈ O, z ∉ Hs n → F z ∉ Hs n := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ p.2 0 from hpH) with h | h
    · obtain ⟨h0, hc⟩ := sign hD hpD h.symm hf hmaps hbd hsurj
      refine ⟨pr ⁻¹' D, hD.preimage continuous_pr, by simpa [pr_of_mem hpH] using hpD, ?_⟩
      intro z hz hzH
      have hneg : z.2 0 < 0 := lt_of_not_ge hzH
      have hpr0 : (pr z).2 0 = 0 := by simp [pr, max_eq_right hneg.le]
      have hdec : z - pr z =
          z.2 0 • ((0 : EuclideanSpace ℝ (Fin n)), EuclideanSpace.single 0 1) := by
        refine Prod.ext (by simp [pr]) ?_
        ext i; fin_cases i; simp [pr, max_eq_right hneg.le]
      have : (F z).2 0 = z.2 0 * (L (0, EuclideanSpace.single 0 1)).2 0 := by
        simp only [F, hdec, map_smul, Prod.snd_add, PiLp.add_apply, Prod.smul_snd,
          PiLp.smul_apply, smul_eq_mul, hbd (pr z) ⟨hz, pr_mem z⟩ hpr0, zero_add]
      intro hFz
      have h2 : (0 : ℝ) ≤ (F z).2 0 := hFz
      rw [this] at h2
      exact absurd h2 (not_le.2 (mul_neg_of_neg_of_pos hneg hc))
    · exact ⟨{z | 0 < z.2 0}, isOpen_pos, h, fun z (hz : 0 < z.2 0) hzH =>
      absurd (show z ∈ Hs n from le_of_lt hz) hzH⟩
  have hpt : p ∈ t := ⟨hpD, hpH⟩
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_Hs hD
  obtain ⟨W, hWo, hpW, hW⟩ : ∃ W, IsOpen W ∧ p ∈ W ∧
      ∀ z ∈ W ∩ t, (fderivWithin ℝ f t z).IsInvertible := by
    have hcont : ContinuousWithinAt (fderivWithin ℝ f t) t p :=
      (hf.continuousOn_fderivWithin ht (by simp)) p hpt
    have := hcont.preimage_mem_nhdsWithin
      ((ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := Ev n) (F := Ev n)).mem_nhds ⟨Le, hLe⟩)
    obtain ⟨W, hWo, hpW, hWs⟩ := mem_nhdsWithin.1 this
    exact ⟨W, hWo, hpW, fun z hz => hWs hz⟩
  set A := ψ.source ∩ O ∩ D ∩ W
  have hA : IsOpen A := ((ψ.open_source.inter hO).inter hD).inter hWo
  set B := ψ.target ∩ ψ.symm ⁻¹' A
  have hB : IsOpen B := ψ.isOpen_inter_preimage_symm hA
  have hAD : A ⊆ D := fun z hz => hz.1.2
  have hpA : p ∈ A := ⟨⟨⟨hF.mem_toOpenPartialHomeomorph_source, hpO⟩, hpD⟩, hpW⟩
  have hgH : MapsTo ψ.symm (B ∩ Hs n) (A ∩ Hs n) := fun w hw => by
    refine ⟨hw.1.2, by_contra fun h => hOc _ hw.1.2.1.1.2 h ?_⟩
    rw [← hψ, ψ.right_inv hw.1.1]; exact hw.2
  have hfg : ∀ w ∈ B ∩ Hs n, f (ψ.symm w) = w := fun w hw => by
    rw [← hFf _ (hgH hw).2, ← hψ, ψ.right_inv hw.1.1]
  refine ⟨A, B, ψ.symm, hA, hB, hpA, hAD, ?_, ?_, hgH, ?_, hfg, ?_⟩
  · rw [← hFf p hpH, ← hψ]
    exact ⟨ψ.map_source hpA.1.1.1, by rw [mem_preimage, ψ.left_inv hpA.1.1.1]; exact hpA⟩
  · intro z hz
    rw [← hFf z hz.2, ← hψ]
    exact ⟨⟨ψ.map_source hz.1.1.1.1, by rw [mem_preimage, ψ.left_inv hz.1.1.1.1]; exact hz.1⟩,
      by rw [hψ, hFf z hz.2]; exact hmaps ⟨hAD hz.1, hz.2⟩⟩
  · intro z hz
    rw [← hFf z hz.2, ← hψ, ψ.left_inv hz.1.1.1.1]
  · have hmt : MapsTo ψ.symm (B ∩ Hs n) t := fun w hw => ⟨hAD (hgH hw).1, (hgH hw).2⟩
    refine boot hf ht (uniqueDiffOn_Hs hB) (ψ.continuousOn_symm.mono fun w hw => hw.1.1) hmt
      (fun w hw => hW _ ⟨(hgH hw).1.2, hmt hw⟩) fun w hw => ?_
    obtain ⟨M, hM⟩ := hW _ ⟨(hgH hw).1.2, hmt hw⟩
    rw [← hM, ContinuousLinearMap.inverse_equiv]
    refine HasFDerivWithinAt.of_local_left_inverse (t := t) ?_ ?_ hw
      (Filter.eventually_of_mem self_mem_nhdsWithin hfg)
    · exact tendsto_nhdsWithin_iff.2 ⟨(ψ.continuousAt_symm hw.1.1).tendsto.mono_left
        nhdsWithin_le_nhds, Filter.eventually_of_mem self_mem_nhdsWithin hmt⟩
    · rw [hM]; exact (hf.differentiableOn (by simp) _ (hmt hw)).hasFDerivWithinAt

end LocalInverse

open LocalInverse in
/-- Inverse function theorem for maps between manifolds modelled on `ℍ n` that preserve the
boundary. -/
theorem localDiffeo : LocalDiffeo n := by
  intro M N _ _ _ _ _ _ j U x hU hxU hj hinj hbd
  set φ := extChartAt (𝓑 n) x
  set φ' := extChartAt (𝓑 n) (j x)
  have hR : range (𝓑 n) = Hs n := by
    rw [ModelWithCorners.range_prod, range_modelWithCornersEuclideanHalfSpace]
    ext z; simp [Hs]
  have hint : interior (range (𝓑 n)) = {z : Ev n | 0 < z.2 0} := by
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace]
    ext z; simp
  have hH : ∀ {X : Type _} [TopologicalSpace X] [ChartedSpace (ℍ n) X] (a z : X),
      extChartAt (𝓑 n) a z ∈ Hs n := fun a z => by
    rw [← hR, extChartAt_coe]; exact mem_range_self _
  have hB : ∀ {X : Type _} [TopologicalSpace X] [ChartedSpace (ℍ n) X] [IsManifold (𝓑 n) ∞ X]
      (a z : X), z ∈ (chartAt (ℍ n) a).source →
      (z ∈ (𝓑 n).boundary X ↔ (extChartAt (𝓑 n) a z).2 0 = 0) := by
    intro X _ _ _ a z hz
    have h1 := (𝓑 n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas (ℍ n) a) hz
    have h2 : (chartAt (ℍ n) a).extend (𝓑 n) z ∈
        interior ((chartAt (ℍ n) a).extend (𝓑 n)).target ↔
        0 < (extChartAt (𝓑 n) a z).2 0 := by
      constructor
      · intro h
        have := (chartAt (ℍ n) a).interior_extend_target_subset_interior_range h
        rw [hint] at this; exact this
      · intro h
        exact (chartAt (ℍ n) a).mem_interior_extend_target ((chartAt (ℍ n) a).map_source hz)
          (by rw [hint]; exact h)
    show (𝓑 n).IsBoundaryPoint z ↔ _
    rw [(𝓑 n).isBoundaryPoint_iff_not_isInteriorPoint, h1, h2, not_lt]
    have h3 : 0 ≤ (extChartAt (𝓑 n) a z).2 0 := hH a z
    exact ⟨fun h => le_antisymm h h3, fun h => h.le⟩
  have hjc : ContinuousOn j U := hj.continuousOn
  set G := U ∩ j ⁻¹' (chartAt (ℍ n) (j x)).source
  have hG : IsOpen G := hjc.isOpen_inter_preimage hU (chartAt (ℍ n) (j x)).open_source
  set D : Set (Ev n) :=
    (𝓑 n).symm ⁻¹' ((chartAt (ℍ n) x).target ∩ (chartAt (ℍ n) x).symm ⁻¹' G)
  have hD : IsOpen D :=
    ((chartAt (ℍ n) x).isOpen_inter_preimage_symm hG).preimage (𝓑 n).continuous_symm
  have hgood : ∀ w ∈ D ∩ Hs n, w ∈ φ.target ∧ φ.symm w ∈ U ∧ j (φ.symm w) ∈ φ'.source := by
    intro w ⟨hw1, hw2⟩
    rw [← hR] at hw2
    refine ⟨?_, ?_, ?_⟩
    · rw [extChartAt_target]; exact ⟨hw1.1, hw2⟩
    · rw [extChartAt_coe_symm]; exact hw1.2.1
    · rw [extChartAt_coe_symm, extChartAt_source]; exact hw1.2.2
  set f := writtenInExtChartAt (𝓑 n) (𝓑 n) x j
  have hf : ContDiffOn ℝ ∞ f (D ∩ Hs n) :=
    ((contMDiffOn_iff.1 hj).2 x (j x)).mono fun w hw => hgood w hw
  have hmaps : MapsTo f (D ∩ Hs n) (Hs n) := fun w _ => hH (j x) _
  have hbdf : ∀ w ∈ D ∩ Hs n, w.2 0 = 0 → (f w).2 0 = 0 := by
    intro w hw h0
    obtain ⟨a, b, c⟩ := hgood w hw
    have hz : φ.symm w ∈ (chartAt (ℍ n) x).source := by
      rw [← extChartAt_source (I := 𝓑 n)]; exact φ.map_target a
    have h1 : φ.symm w ∈ (𝓑 n).boundary M := (hB x _ hz).2 (by rw [φ.right_inv a]; exact h0)
    exact (hB (j x) _ (by rwa [← extChartAt_source (I := 𝓑 n)])).1 ((hbd _ b).1 h1)
  have hpD : φ x ∈ D := by
    simp only [D, mem_preimage, φ]
    rw [extChartAt_coe, Function.comp_apply, (𝓑 n).left_inv]
    exact ⟨(chartAt (ℍ n) x).map_source (mem_chart_source _ x), by
      rw [mem_preimage, (chartAt (ℍ n) x).left_inv (mem_chart_source _ x)]
      exact ⟨hxU, mem_chart_source _ _⟩⟩
  have hpH : φ x ∈ Hs n := hH x x
  have hmd : MDifferentiableAt (𝓑 n) (𝓑 n) j x :=
    (hj.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)
  have hinjf : Function.Injective (fderivWithin ℝ f (D ∩ Hs n) (φ x)) := by
    have e : fderivWithin ℝ f (D ∩ Hs n) (φ x) = fderivWithin ℝ f (range (𝓑 n)) (φ x) := by
      rw [hR, inter_comm, fderivWithin_inter (hD.mem_nhds hpD)]
    rw [e]; rw [hmd.mfderiv] at hinj; exact hinj
  obtain ⟨A, B, g, hA, hB', hpA, hAD, -, hfAB, hgBA, hgf, hfg, hg⟩ :=
    model hD hpD hpH hf hmaps hbdf hinjf
  have hS : IsOpen (φ.source ∩ φ ⁻¹' A) :=
    (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hA
  have hT : IsOpen (φ'.source ∩ φ' ⁻¹' B) :=
    (continuousOn_extChartAt (j x)).isOpen_inter_preimage (isOpen_extChartAt_source (j x)) hB'
  have hfe : ∀ m ∈ φ.source, f (φ m) = φ' (j m) := fun m hm => by
    show φ' (j (φ.symm (φ m))) = _; rw [φ.left_inv hm]
  have hSU : ∀ m ∈ φ.source ∩ φ ⁻¹' A, m ∈ U ∧ j m ∈ φ'.source := fun m hm => by
    have h := hgood (φ m) ⟨hAD hm.2, hH x _⟩
    rw [φ.left_inv hm.1] at h
    exact h.2
  let Φ : PartialDiffeomorph (𝓑 n) (𝓑 n) M N ∞ :=
    { toFun := j
      invFun := fun t => φ.symm (g (φ' t))
      source := φ.source ∩ φ ⁻¹' A
      target := φ'.source ∩ φ' ⁻¹' B
      map_source' := fun m hm => ⟨(hSU m hm).2, by
        show φ' (j m) ∈ B
        rw [← hfe m hm.1]; exact (hfAB ⟨hm.2, hH x _⟩).1⟩
      map_target' := fun t ht => by
        have hw := hgBA ⟨ht.2, hH (j x) _⟩
        have h := hgood _ ⟨hAD hw.1, hw.2⟩
        exact ⟨φ.map_target h.1, by rw [mem_preimage, φ.right_inv h.1]; exact hw.1⟩
      left_inv' := fun m hm => by
        show φ.symm (g (φ' (j m))) = m
        rw [← hfe m hm.1, hgf _ ⟨hm.2, hH x _⟩, φ.left_inv hm.1]
      right_inv' := fun t ht => by
        have hw := hgBA ⟨ht.2, hH (j x) _⟩
        have h := hgood _ ⟨hAD hw.1, hw.2⟩
        have e : φ' (j (φ.symm (g (φ' t)))) = φ' t := hfg _ ⟨ht.2, hH (j x) _⟩
        exact φ'.injOn h.2.2 ht.1 e
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := hj.mono fun m hm => (hSU m hm).1
      contMDiffOn_invFun := by
        have h1 : ContMDiffOn (𝓑 n) 𝓘(ℝ, Ev n) ∞ φ' (φ'.source ∩ φ' ⁻¹' B) :=
          (contMDiffOn_extChartAt (x := j x)).mono fun t ht => by
            rw [← extChartAt_source (I := 𝓑 n)]; exact ht.1
        have h2 : ContMDiffOn 𝓘(ℝ, Ev n) 𝓘(ℝ, Ev n) ∞ g (B ∩ Hs n) := hg.contMDiffOn
        have h3 : ContMDiffOn 𝓘(ℝ, Ev n) (𝓑 n) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm x
        refine h3.comp (h2.comp h1 fun t ht => ⟨ht.2, hH (j x) _⟩) fun t ht => (hgood _ ?_).1
        exact ⟨hAD (hgBA ⟨ht.2, hH (j x) _⟩).1, (hgBA ⟨ht.2, hH (j x) _⟩).2⟩ }
  exact ⟨Φ, ⟨mem_extChartAt_source x, hpA⟩, fun _ _ => rfl⟩

end BordismConstruction
