/-
General position for circles on a surface by a small translation in bands.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.Transversal
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# General position by translation in bands

In band coordinates about disjoint circles almost every height gives translates which are
transverse to finitely many given curves.  A translation to such a
height is a smooth isotopy through disjoint circles, and it extends to an isotopy of the surface
by homeomorphisms which fix everything outside the bands.

## Main results

* `FloerAnalysis.MOV.exists_height_transverse`: a height of transverse translates.
* `FloerAnalysis.MOV.exists_transverse_translate`: translates in general position, off a closed
  set, with the isotopy of circles and of the surface.
-/

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.MOV

/-- The shear of the strip by `s` at the core, which fixes the points with `1 / 2 ≤ |y|`. -/
def stripShear (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 + s * max 0 (1 - 2 * |p.2|))

/-- The shear is continuous. -/
theorem continuous_stripShear : Continuous fun q : ℝ × (ℝ × ℝ) => stripShear q.1 q.2 := by
  unfold stripShear
  fun_prop

/-- Far from the core the shear does nothing. -/
theorem stripShear_of_half_le {s : ℝ} {p : ℝ × ℝ} (hp : 1 / 2 ≤ |p.2|) : stripShear s p = p := by
  rw [stripShear, max_eq_left (by linarith)]
  simp

/-- Small shears increase strictly across the strip. -/
theorem strictMono_stripShear {s : ℝ} (hs : |s| < 1 / 4) (θ : ℝ) :
    StrictMono fun y => (stripShear s (θ, y)).2 := by
  intro y y' hy
  simp only [stripShear]
  have hm : |max 0 (1 - 2 * |y'|) - max 0 (1 - 2 * |y|)| ≤ 2 * (y' - y) := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    calc |1 - 2 * |y'| - (1 - 2 * |y|)| = 2 * |(|y| - |y'|)| := by
          rw [show 1 - 2 * |y'| - (1 - 2 * |y|) = 2 * (|y| - |y'|) by ring, abs_mul, abs_two]
      _ ≤ 2 * |y - y'| := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y y') (by norm_num)
      _ = 2 * (y' - y) := by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hy)]
  have h1 : |s * (max 0 (1 - 2 * |y'|) - max 0 (1 - 2 * |y|))| ≤ 1 / 4 * (2 * (y' - y)) := by
    rw [abs_mul]
    exact mul_le_mul hs.le hm (abs_nonneg _) (by norm_num)
  nlinarith [(abs_le.1 h1).1, sub_pos.2 hy]

/-- Small shears keep the strip. -/
theorem abs_stripShear_lt {s : ℝ} (hs : |s| < 1 / 4) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    |(stripShear s p).2| < 1 := by
  have h := strictMono_stripShear hs p.1
  obtain ⟨hl, hu⟩ := abs_lt.1 hp
  have h1 := h hl
  have h2 := h hu
  have e : ∀ y : ℝ, 1 / 2 ≤ |y| → (stripShear s (p.1, y)).2 = y := fun y hy => by
    rw [stripShear_of_half_le hy]
  simp only [e 1 (by norm_num), e (-1) (by norm_num)] at h1 h2
  exact abs_lt.2 ⟨h1, h2⟩

/-- Small shears cover the strip. -/
theorem exists_stripShear_eq {s : ℝ} {q : ℝ × ℝ} (hq : |q.2| < 1) :
    ∃ p : ℝ × ℝ, |p.2| < 1 ∧ stripShear s p = q := by
  have hc : Continuous fun y : ℝ => (stripShear s (q.1, y)).2 :=
    continuous_snd.comp (continuous_stripShear.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have e : ∀ y : ℝ, 1 / 2 ≤ |y| → (stripShear s (q.1, y)).2 = y := fun y hy => by
    rw [stripShear_of_half_le hy]
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hc.continuousOn
    (show q.2 ∈ Ioo ((stripShear s (q.1, (-1 : ℝ))).2) ((stripShear s (q.1, (1 : ℝ))).2) by
      rw [e 1 (by norm_num), e (-1) (by norm_num)]
      exact abs_lt.1 hq)
  exact ⟨(q.1, y), abs_lt.2 hy, Prod.ext rfl he⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : Type*}
  {d : ℕ} {G : Fin d → ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- **Heights of transverse translates.**  In band coordinates some height below a quarter gives
circles transverse to finitely many given curves. -/
theorem exists_height_transverse [Finite ι] (hG : ∀ k, Isotopy.IsBand (G k))
    {b : ι → Circle → S} (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ σ : ℝ, |σ| < 1 / 4 ∧ ∀ k j θ t, G k (θ, σ) = b j (Circle.exp t) →
      signedArea (curveVelocity (fun u => G k (u, σ)) θ)
        (curveVelocity (fun u => b j (Circle.exp u)) t) ≠ 0 := by
  have hae := eventually_all.2 fun k => eventually_all.2 fun j =>
    (hG k).ae_transverse_graph_add (g := fun _ => (0 : ℝ)) contDiff_const (fun _ => rfl)
      ((hb j).comp contMDiff_circleExp)
  obtain ⟨σ, hσ, hσt⟩ : ({σ : ℝ | |σ| < 1 / 4} ∩ {c : ℝ | ∀ k j, ∀ t θ, |(0 : ℝ) + c| < 1 →
      (b j ∘ Circle.exp) t = G k (θ, 0 + c) →
        signedArea (curveVelocity (b j ∘ Circle.exp) t)
          (curveVelocity (fun u => G k (u, 0 + c)) θ) ≠ 0}).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    erw [measure_inter_conull (ae_iff.1 hae)]
    rw [
      show {σ : ℝ | |σ| < 1 / 4} = Ioo (-(1 / 4)) (1 / 4) from Set.ext fun x => abs_lt (a := x),
      Real.volume_Ioo]
    norm_num
  rw [mem_ofPred_eq] at hσ
  refine ⟨σ, hσ, fun k j θ t heq h0 => hσt k j t θ ?_ ?_ ?_⟩
  · rw [zero_add]
    exact hσ.trans (by norm_num)
  · rw [zero_add]
    exact heq.symm
  · simp only [zero_add]
    rw [signedArea] at h0 ⊢
    show (curveVelocity (fun u => b j (Circle.exp u)) t).re * _ -
      (curveVelocity (fun u => b j (Circle.exp u)) t).im * _ = 0
    linarith

/-- **Band shears.**  A shear of small height inside disjoint bands is an isotopy of the
surface by homeomorphisms, the identity off the bands, which takes the cores to their
translates. -/
theorem exists_bandShear
    (hG : ∀ k, Isotopy.IsBand (G k))
    (hsame : ∀ k l (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G k p = G l q → k = l)
    {σ : ℝ} (hσ : |σ| < 1 / 4) :
    ∃ e : unitInterval → S ≃ₜ S, Continuous (fun p : unitInterval × S => e p.1 p.2) ∧
      (∀ x, e 0 x = x) ∧ (∀ t x, (∀ k p, |p.2| < 1 → G k p ≠ x) → e t x = x) ∧
      ∀ k, e 1 '' range (fun θ => G k (θ, 0)) = range fun θ => G k (θ, σ) := by
  classical
  have hst : ∀ t : unitInterval, |(t : ℝ) * σ| < 1 / 4 := fun t => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg σ) t.2.2) hσ
  let E : unitInterval → S → S := fun t x =>
    if hx : ∃ kp : Fin d × (ℝ × ℝ), |kp.2.2| < 1 ∧ G kp.1 kp.2 = x then
      G hx.choose.1 (stripShear (t * σ) hx.choose.2) else x
  have hEout : ∀ t x, (∀ k p, |p.2| < 1 → G k p ≠ x) → E t x = x := fun t x hx =>
    dif_neg fun ⟨kp, hkp, he⟩ => hx kp.1 kp.2 hkp he
  have hEin : ∀ t k p, |p.2| < 1 → E t (G k p) = G k (stripShear (t * σ) p) := by
    intro t k p hp
    have hx : ∃ kp : Fin d × (ℝ × ℝ), |kp.2.2| < 1 ∧ G kp.1 kp.2 = G k p := ⟨(k, p), hp, rfl⟩
    obtain ⟨h1, h2⟩ := hx.choose_spec
    have hk := hsame _ _ _ _ h1 hp h2
    show dite _ _ _ = _
    rw [dif_pos hx, hk]
    rw [hk] at h2
    obtain ⟨hy, m, hm⟩ := (hG k).injective _ _ h1 hp h2
    simp only [stripShear, hy]
    rw [show hx.choose.2.1 = p.1 + m * (2 * Real.pi) by linarith, (hG k).periodic_int]
  -- the shear is the identity outside a compact set
  set C : Set S := ⋃ k, G k '' (Icc 0 (2 * Real.pi) ×ˢ Icc (-(1 / 2)) (1 / 2))
  have hCk : IsCompact C := isCompact_iUnion fun k =>
    (isCompact_Icc.prod isCompact_Icc).image (hG k).contMDiff.continuous
  have hEC : ∀ t x, x ∉ C → E t x = x := by
    intro t x hxC
    by_cases hx : ∃ k p, |p.2| < 1 ∧ G k p = x
    · obtain ⟨k, p, hp, rfl⟩ := hx
      rw [hEin t k p hp, stripShear_of_half_le]
      by_contra hh
      have hper : Periodic (fun u => G k (u, p.2)) (2 * Real.pi) := fun u => (hG k).periodic u p.2
      obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos p.1
      exact hxC (mem_iUnion.2 ⟨k, (u, p.2),
        ⟨Ico_subset_Icc_self hu, abs_le.1 (le_of_not_ge hh)⟩, he.symm⟩)
    · exact hEout t x fun k p hp he => hx ⟨k, p, hp, he⟩
  have hcont : Continuous fun p : unitInterval × S => E p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_
    by_cases hx : ∃ k p, |p.2| < 1 ∧ G k p = x₀
    · obtain ⟨k, p, hp, rfl⟩ := hx
      obtain ⟨Φ, hpΦ, hΦ⟩ := (hG k).isLocalDiffeomorphAt p hp
      have hO : IsOpen (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 1}) :=
        Φ.open_source.inter (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
      have hN : Φ '' (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 1}) ∈ 𝓝 (G k p) := by
        rw [hΦ hpΦ]
        exact Φ.toOpenPartialHomeomorph.image_mem_nhds hpΦ (hO.mem_nhds ⟨hpΦ, hp⟩)
      have hcs : ContinuousAt (Φ.symm : S → ℝ × ℝ) (G k p) := by
        refine (Φ.toOpenPartialHomeomorph.continuousAt_symm ?_)
        rw [hΦ hpΦ]
        exact Φ.map_source hpΦ
      have hc : ContinuousAt
          (fun q : unitInterval × S => G k (stripShear (q.1 * σ) (Φ.symm q.2))) (t₀, G k p) :=
        (hG k).contMDiff.continuous.continuousAt.comp (continuous_stripShear.continuousAt.comp
          (((continuous_subtype_val.comp continuous_fst).mul continuous_const).continuousAt.prodMk
            (ContinuousAt.comp (g := (Φ.symm : S → ℝ × ℝ)) (f := Prod.snd) (x := (t₀, G k p)) hcs continuousAt_snd)))
      refine hc.congr ?_
      filter_upwards [prod_mem_nhds univ_mem hN] with ⟨t, x⟩ hq
      obtain ⟨q, ⟨hqΦ, hq1⟩, rfl⟩ := hq.2
      show G k (stripShear (t * σ) (Φ.symm (Φ q))) = E t (Φ q)
      rw [← hΦ hqΦ, hEin t k q hq1, hΦ hqΦ]
      congr 2
      exact Φ.left_inv hqΦ
    · have hx₀ : x₀ ∉ C := fun h => by
        obtain ⟨k, p, hp, he⟩ := mem_iUnion.1 h
        exact hx ⟨k, p, (abs_le.2 (hp.2 : p.2 ∈ Icc _ _)).trans_lt (by norm_num), he⟩
      refine continuousAt_snd.congr ?_
      filter_upwards [prod_mem_nhds univ_mem (hCk.isClosed.isOpen_compl.mem_nhds hx₀)]
        with ⟨t, x⟩ hq
      exact (hEC t x hq.2).symm
  have hbij : ∀ t, Bijective (E t) := by
    refine fun t => ⟨fun x y hxy => ?_, fun y => ?_⟩
    · by_cases hx : ∃ k p, |p.2| < 1 ∧ G k p = x
      · obtain ⟨k, p, hp, rfl⟩ := hx
        rw [hEin t k p hp] at hxy
        by_cases hy : ∃ l q, |q.2| < 1 ∧ G l q = y
        · obtain ⟨l, q, hq, rfl⟩ := hy
          rw [hEin t l q hq] at hxy
          obtain rfl := hsame _ _ _ _ (abs_stripShear_lt (hst t) hp)
            (abs_stripShear_lt (hst t) hq) hxy
          obtain ⟨h2, m, hm⟩ := (hG k).injective _ _ (abs_stripShear_lt (hst t) hp)
            (abs_stripShear_lt (hst t) hq) hxy
          have h2' : p.2 = q.2 := (strictMono_stripShear (hst t) p.1).injective
            (by simpa [stripShear] using h2)
          have hm' : p.1 = q.1 + m * (2 * Real.pi) := by
            simp only [stripShear] at hm
            linarith
          rw [show p = (q.1 + m * (2 * Real.pi), q.2) from Prod.ext hm' h2', (hG k).periodic_int]
        · rw [hEout t y fun l q hq he => hy ⟨l, q, hq, he⟩] at hxy
          exact absurd ⟨k, _, abs_stripShear_lt (hst t) hp, hxy⟩ hy
      · rw [hEout t x fun k p hp he => hx ⟨k, p, hp, he⟩] at hxy
        by_cases hy : ∃ l q, |q.2| < 1 ∧ G l q = y
        · obtain ⟨l, q, hq, rfl⟩ := hy
          rw [hEin t l q hq] at hxy
          exact absurd ⟨l, _, abs_stripShear_lt (hst t) hq, hxy.symm⟩ hx
        · rwa [hEout t y fun l q hq he => hy ⟨l, q, hq, he⟩] at hxy
    · by_cases hy : ∃ k q, |q.2| < 1 ∧ G k q = y
      · obtain ⟨k, q, hq, rfl⟩ := hy
        obtain ⟨p, hp, he⟩ := exists_stripShear_eq (s := (t : ℝ) * σ) hq
        exact ⟨G k p, (hEin t k p hp).trans (congrArg (G k) he)⟩
      · exact ⟨y, hEout t y fun k q hq he => hy ⟨k, q, hq, he⟩⟩
  have hclosed : ∀ t, IsClosedMap (E t) := fun t A hA => by
    have hc : Continuous (E t) := hcont.comp (continuous_const.prodMk continuous_id)
    have hfix : EqOn (E t) id (closure Cᶜ) := (show EqOn (E t) id Cᶜ from hEC t).closure hc
      continuous_id
    rw [show A = A ∩ C ∪ A ∩ closure Cᶜ by
      rw [← inter_union_distrib_left, eq_comm, inter_eq_left]
      exact fun x _ => or_iff_not_imp_left.2 fun h => subset_closure h, image_union]
    refine ((hCk.inter_left hA).image hc).isClosed.union ?_
    rw [(hfix.mono inter_subset_right).image_eq_self]
    exact hA.inter isClosed_closure
  let e : unitInterval → S ≃ₜ S := fun t =>
    (Equiv.ofBijective (E t) (hbij t)).toHomeomorphOfContinuousClosed
      (hcont.comp (continuous_const.prodMk continuous_id)) (hclosed t)
  refine ⟨e, hcont, fun x => ?_, hEout, fun k => ?_⟩
  · show E 0 x = x
    by_cases hx : ∃ k p, |p.2| < 1 ∧ G k p = x
    · obtain ⟨k, p, hp, rfl⟩ := hx
      rw [hEin 0 k p hp]
      simp [stripShear]
    · exact hEout 0 x fun k p hp he => hx ⟨k, p, hp, he⟩
  · rw [← range_comp]
    refine congrArg range (funext fun θ => ?_)
    show E 1 (G k (θ, 0)) = G k (θ, σ)
    rw [hEin 1 k (θ, 0) (by simp)]
    simp [stripShear]

/-- **Translates in general position.**  Disjoint smoothly embedded circles on a σ-compact
Riemann surface, off a closed set `K`, are moved by a smooth isotopy through disjoint circles off `K` to
circles transverse to finitely many given curves, and the move extends to an isotopy of the
surface by homeomorphisms that fix `K`. -/
theorem exists_transverse_translate [SigmaCompactSpace S] [Finite ι] {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {K : Set S} (hK : IsClosed K) (hcK : ∀ k, Disjoint (range (c k)) K)
    {b : ι → Circle → S} (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) :
    ∃ (c' : Fin d → Circle → S) (e : unitInterval → S ≃ₜ S),
      (∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c' k)) ∧
      (Pairwise fun i j => Disjoint (range (c' i)) (range (c' j))) ∧
      (∀ k, Disjoint (range (c' k)) K) ∧ IsSmoothCircleIsotopy K c c' ∧
      (∀ k j s t, c' k s = b j t →
        (conj (HeegaardFloer.velocity (c' k) s) * HeegaardFloer.velocity (b j) t).im ≠ 0) ∧
      Continuous (fun p : unitInterval × S => e p.1 p.2) ∧ (∀ x, e 0 x = x) ∧
      (∀ t, ∀ x ∈ K, e t x = x) ∧ ∀ k, e 1 '' range (c k) = range (c' k) := by
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hdis
  set γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ) with hγ
  have hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ k) := fun k =>
    (hc k).contMDiff.comp contMDiff_circleExp
  have hper : ∀ k, Periodic (γ k) (2 * Real.pi) := fun k θ => by
    simp only [hγ, Circle.periodic_exp θ]
  have hne : ∀ k s, curveVelocity (γ k) s ≠ 0 := fun k s => by
    rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
    exact hfam.velocity_ne_zero k _
  have hinj : ∀ k s t, γ k s = γ k t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun k s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hfam.injective k h)
    exact ⟨m, by linarith⟩
  have hrange : ∀ k, range (γ k) = range (c k) := fun k =>
    Circle.exp_surjective.range_comp (c k)
  obtain ⟨G, hG, hG0, hGK, hGsame⟩ := Isotopy.exists_isBand hs hper hne hinj
    (fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hrange, hrange]; exact hdis hij)
    hK (fun k => by rw [hrange]; exact hcK k)
  obtain ⟨σ, hσ, hσt⟩ := exists_height_transverse hG hb
  obtain ⟨e, he, he0, heK, he1⟩ := exists_bandShear hG hGsame hσ
  -- the translate at the height `a`
  set δ : Fin d → ℝ → ℝ → S := fun k a θ => G k (θ, a) with hδ
  have hδper : ∀ k a, Periodic (δ k a) (2 * Real.pi) := fun k a θ => (hG k).periodic θ a
  have hδspec := fun k (a : ℝ) (ha : |a| < 1) => graphCurve_spec (hG k).contMDiff
    (hG k).periodic (hG k).isLocalDiffeomorphAt (hG k).injective (contDiff_const (c := a))
    (fun _ => rfl) fun _ => ha
  have hemb : ∀ k a, |a| < 1 →
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent (δ k a)) := by
    intro k a ha
    obtain ⟨h1, h2, h3, h4⟩ := hδspec k a ha
    exact Manifold.isSmoothEmbedding_circleDescent (by simp) h1 h2
      (fun θ h0 => h3 θ (by rw [curveVelocity]; exact h0 ▸ rfl)) h4
  have hrd : ∀ k a, range (Manifold.circleDescent (δ k a)) = range (δ k a) := fun k a =>
    Manifold.range_circleDescent (hδper k a)
  have hoff : ∀ k a, |a| < 1 → Disjoint (range (Manifold.circleDescent (δ k a))) K := by
    intro k a ha
    rw [hrd, disjoint_left]
    rintro _ ⟨θ, rfl⟩ hxK
    exact hGK k (θ, a) ha hxK
  have hd : ∀ a, |a| < 1 → Pairwise fun i j => Disjoint
      (range (Manifold.circleDescent (δ i a))) (range (Manifold.circleDescent (δ j a))) := by
    intro a ha i j hij
    rw [hrd, hrd, disjoint_left]
    rintro _ ⟨θ, rfl⟩ ⟨θ', hθ'⟩
    exact hij (hGsame _ _ _ _ ha ha hθ'.symm)
  have hσ1 : |σ| < 1 := hσ.trans (by norm_num)
  have hT : ∀ t : ℝ, |σ * Real.smoothTransition t| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg σ)
      (Real.smoothTransition.le_one t)) hσ1
  refine ⟨fun k => Manifold.circleDescent (δ k σ), e, fun k => hemb k σ hσ1, hd σ hσ1,
    fun k => hoff k σ hσ1, ?_, ?_, he, he0, fun t x hx => heK t x fun k p hp hxe =>
      hGK k p hp (hxe ▸ hx), fun k => ?_⟩
  · refine ⟨fun k q => Manifold.circleDescent (δ k (σ * Real.smoothTransition q.1)) q.2,
      fun k q₀ => ?_, ?_, ?_, fun t _ => ⟨fun k => ⟨hemb k _ (hT t), hoff k _ (hT t)⟩,
        hd _ (hT t)⟩⟩
    · have heq : (fun q : ℝ × Circle =>
          Manifold.circleDescent (δ k (σ * Real.smoothTransition q.1)) q.2) =
          fun q => G k (Manifold.circleSection q₀.2 q.2, σ * Real.smoothTransition q.1) := by
        funext q
        rw [Manifold.circleDescent_eq_comp_circleSection (hδper k _) q₀.2]
        rfl
      show ContMDiffAt _ _ _ (fun q : ℝ × Circle =>
        Manifold.circleDescent (δ k (σ * Real.smoothTransition q.1)) q.2) q₀
      rw [heq]
      exact ((hG k).contMDiff _).comp q₀ (((Manifold.contMDiffAt_circleSection q₀.2).comp q₀
        contMDiffAt_snd).prodMk_space
          (((contDiff_const.mul Real.smoothTransition.contDiff).contMDiff).comp
            contMDiff_fst q₀))
    · simp only [Real.smoothTransition.zero_of_nonpos le_rfl, mul_zero]
      refine congrArg range (funext fun k => ?_)
      show range (Manifold.circleDescent (δ k 0)) = range (c k)
      rw [hrd, ← hrange]
      exact congrArg range (funext fun θ => hG0 k θ)
    · simp only [Real.smoothTransition.one_of_one_le le_rfl, mul_one]
      rfl
  · intro k j s t hst
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
    have h1 := hσt k j θ τ (by
      rw [← hst]; exact (Manifold.circleDescent_exp (hδper k σ) θ).symm)
    have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ =>
        Manifold.circleDescent (δ k σ) (Circle.exp u) :=
      (((hemb k σ hσ1).contMDiff.comp contMDiff_circleExp)).of_le (by simp)
    have hbm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun u : ℝ => b j (Circle.exp u) :=
      ((hb j).comp contMDiff_circleExp).of_le (by simp)
    have e0 : (fun u : ℝ => Manifold.circleDescent (δ k σ) (Circle.exp u)) =
        fun u => G k (u, σ) := funext fun u => Manifold.circleDescent_exp (hδper k σ) u
    rw [← RegionIndex.curveVelocity_comp_exp hsm θ, ← RegionIndex.curveVelocity_comp_exp hbm τ, e0]
    simpa [signedArea, Complex.mul_im, sub_eq_add_neg, add_comm] using h1
  · rw [show range (c k) = range fun θ => G k (θ, 0) from
      (hrange k).symm.trans (congrArg range (funext fun θ => (hG0 k θ).symm)), he1 k, hrd]

end FloerAnalysis.MOV

end
