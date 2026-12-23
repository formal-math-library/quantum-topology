/-
Classes of Whitney disks between the same two tuples differ by periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.ISO.LocalLift
import Canon.Lemmas.FloerAnalysis.TRI.PencilDiscWinding

/-!
# Periodic domains from classes

Let a Whitney disk run from a tuple to itself.  Near a crossing `p` its multiplicity is, up to a
constant, the winding of a ratio of two forms of the pencil at `p` along the boundary.  The ratio
depends only on the tuple, so it takes one value at `± i`, and its winding is the sum of those of
the two closed arcs.  The part of the arc in the first torus changes only across the curves of
the first family, the other part only across those of the second.  So the alternating sum round
the crossing vanishes: the domain is periodic.  By juxtaposition with an inverse class, two
classes with the same ends differ by a periodic domain.

## Main results

* `FloerAnalysis.IsDomain.isPeriodicDomain`: the domain of a class from a tuple to itself.
* `FloerAnalysis.IsDomain.isPeriodicDomain_sub`: the difference of two domains with the same ends.
* `FloerAnalysis.IsDomain.isPeriodicDomain_sub_const`: the same corrected by a constant.
-/

open Set Metric Filter Topology Complex
open HeegaardFloer HeegaardFloer.WhitneyPath HeegaardFloer.DivisorLift HeegaardFloer.ModelDisk Manifold3
open scoped Manifold

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The ratio of the forms of `κ` and `κ₀` of the pencil at the values of `G`, kept on the half
of the circle where `0 ≤ e Re z` and continued by its value at `i`. -/
def arcRatio (e : ℝ) (G : ℂ → Fin (d + 1) → ℂ) (κ κ₀ : ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ e * z.re then pencilEval κ (G z) / pencilEval κ₀ (G z)
  else pencilEval κ (G I) / pencilEval κ₀ (G I)

/-- The points of the circle on the imaginary axis. -/
theorem eq_I_or_eq_neg_I {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re = 0) : z = I ∨ z = -I := by
  have h : z.im * z.im = 1 := by
    have h' := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hre, hz] at h'
    linarith
  rcases mul_self_eq_one_iff.1 h with h | h
  · exact Or.inl (Complex.ext (by simp [hre]) (by simp [h]))
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h]))

/-- The ratio of an arc has no zero and is continuous in the parameter and the point of the
circle, as long as the forms do not vanish on the arc and the ratio takes one value at `± i`. -/
theorem continuousOn_arcRatio {e : ℝ} (he : e ≠ 0) {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1)) {κ₀ : ℂ} {T : Set ℝ} {K : ℝ → ℂ}
    (hK : ContinuousOn K T)
    (hsymm : ∀ κ, pencilEval κ (G (-I)) / pencilEval κ₀ (G (-I)) =
      pencilEval κ (G I) / pencilEval κ₀ (G I))
    (hne : ∀ t ∈ T, ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ e * z.re → pencilEval (K t) (G z) ≠ 0)
    (hne₀ : ∀ z : ℂ, ‖z‖ = 1 → pencilEval κ₀ (G z) ≠ 0) :
    ContinuousOn (fun a : ℝ × ℂ => arcRatio e G (K a.1) κ₀ a.2) (T ×ˢ sphere 0 1) ∧
      ∀ t ∈ T, ∀ z : ℂ, ‖z‖ = 1 → arcRatio e G (K t) κ₀ z ≠ 0 := by
  have hI : ‖I‖ = 1 := Complex.norm_I
  have hev : ContinuousOn (fun a : ℝ × ℂ => pencilEval (K a.1) (G a.2)) (T ×ˢ sphere 0 1) := by
    have hc : Continuous fun b : ℂ × (Fin (d + 1) → ℂ) => pencilEval b.1 b.2 := by
      unfold pencilEval
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ ?_
      · exact (Polynomial.continuous _).comp (continuous_neg.comp continuous_fst)
      · exact (continuous_apply i).comp continuous_snd
    have h₁ : ContinuousOn (fun a : ℝ × ℂ => K a.1) (T ×ˢ sphere (0 : ℂ) 1) :=
      hK.comp continuousOn_fst fun a ha => ha.1
    have h₂ : ContinuousOn (fun a : ℝ × ℂ => G a.2) (T ×ˢ sphere (0 : ℂ) 1) :=
      hG.comp continuousOn_snd fun a ha => sphere_subset_closedBall ha.2
    exact (hc.comp_continuousOn (h₁.prodMk h₂)).congr fun a _ => by rw [Function.comp_apply]
  have hevI : ContinuousOn (fun a : ℝ × ℂ => pencilEval (K a.1) (G I)) (T ×ˢ sphere 0 1) := by
    have hc : Continuous fun κ : ℂ => pencilEval κ (G I) := by
      unfold pencilEval
      refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
      exact (Polynomial.continuous _).comp continuous_neg
    have h₁ : ContinuousOn (fun a : ℝ × ℂ => K a.1) (T ×ˢ sphere (0 : ℂ) 1) :=
      hK.comp continuousOn_fst fun a ha => ha.1
    exact hc.comp_continuousOn h₁
  have hden : ContinuousOn (fun a : ℝ × ℂ => pencilEval κ₀ (G a.2)) (T ×ˢ sphere 0 1) :=
    (continuous_pencilEval κ₀).comp_continuousOn
      (hG.comp continuousOn_snd fun a ha => sphere_subset_closedBall ha.2)
  refine ⟨?_, fun t ht z hz => ?_⟩
  · unfold arcRatio
    have hmain := hev.div hden fun a ha => hne₀ _ (mem_sphere_zero_iff_norm.1 ha.2)
    refine ContinuousOn.if ?_ (hmain.mono inter_subset_left)
      ((hevI.div_const (pencilEval κ₀ (G I))).mono inter_subset_left)
    rintro ⟨t, z⟩ ⟨⟨ht, hz⟩, hfr⟩
    have h0 : e * z.re = 0 := by
      have := frontier_le_subset_eq (f := fun _ : ℝ × ℂ => (0 : ℝ))
        (g := fun a : ℝ × ℂ => e * a.2.re) continuous_const (by fun_prop) hfr
      exact this.symm
    rcases eq_I_or_eq_neg_I (mem_sphere_zero_iff_norm.1 hz)
        ((mul_eq_zero.1 h0).resolve_left he) with h | h
    · show pencilEval (K t) (G z) / pencilEval κ₀ (G z) = _
      rw [show z = I from h]
    · show pencilEval (K t) (G z) / pencilEval κ₀ (G z) = _
      rw [show z = -I from h]
      exact hsymm (K t)
  · unfold arcRatio
    split_ifs with h
    · exact div_ne_zero (hne t ht z hz h) (hne₀ z hz)
    · exact div_ne_zero (hne t ht I hI (by simp)) (hne₀ I hI)

/-- The ratio of an arc winds equally for two parameters joined by a path of parameters. -/
theorem hasWinding_arcRatio_congr {e : ℝ} (he : e ≠ 0) {G : ℂ → Fin (d + 1) → ℂ}
    (hG : ContinuousOn G (closedBall 0 1)) {κ₀ : ℂ} {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 1))
    (hsymm : ∀ κ, pencilEval κ (G (-I)) / pencilEval κ₀ (G (-I)) =
      pencilEval κ (G I) / pencilEval κ₀ (G I))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ e * z.re → pencilEval (K t) (G z) ≠ 0)
    (hne₀ : ∀ z : ℂ, ‖z‖ = 1 → pencilEval κ₀ (G z) ≠ 0) {n : ℤ}
    (h : HasWinding (arcRatio e G (K 0) κ₀) n) : HasWinding (arcRatio e G (K 1) κ₀) n := by
  obtain ⟨hc, hnz⟩ := continuousOn_arcRatio he hG hK hsymm hne hne₀
  exact MultiplicityUnique.hasWinding_of_homotopy (F := fun t z => arcRatio e G (K t) κ₀ z)
    hc hnz h

/-- The windings of the two arcs add up to the winding of the whole ratio. -/
theorem winding_arcRatio_add {G : ℂ → Fin (d + 1) → ℂ} {κ κ₀ : ℂ}
    (hsymm : pencilEval κ (G (-I)) / pencilEval κ₀ (G (-I)) =
      pencilEval κ (G I) / pencilEval κ₀ (G I))
    (hne : pencilEval κ (G I) ≠ 0) {n n₀ l m : ℤ}
    (hn : HasWinding (fun z => pencilEval κ (G z)) n)
    (hn₀ : HasWinding (fun z => pencilEval κ₀ (G z)) n₀)
    (hl : HasWinding (arcRatio 1 G κ κ₀) l) (hm : HasWinding (arcRatio (-1) G κ κ₀) m) :
    n = n₀ + (l + m) := by
  have hI : ‖I‖ = 1 := Complex.norm_I
  have hc : pencilEval κ (G I) / pencilEval κ₀ (G I) ≠ 0 := div_ne_zero hne (hn₀.ne_zero hI)
  have hmul := (hn₀.mul (hl.mul hm)).congr (h := fun z => pencilEval κ (G z) *
      (pencilEval κ (G I) / pencilEval κ₀ (G I))) fun z hz => by
    have h0 := hn₀.ne_zero hz
    rcases lt_trichotomy z.re 0 with h | h | h
    · simp only [arcRatio, if_neg (show ¬ (0 : ℝ) ≤ 1 * z.re by linarith),
        if_pos (show (0 : ℝ) ≤ -1 * z.re by linarith)]
      field_simp
    · simp only [arcRatio, h, mul_zero, le_refl, if_true]
      rcases eq_I_or_eq_neg_I hz h with rfl | rfl
      · field_simp
      · rw [← hsymm]
        field_simp
    · simp only [arcRatio, if_pos (show (0 : ℝ) ≤ 1 * z.re by linarith),
        if_neg (show ¬ (0 : ℝ) ≤ -1 * z.re by linarith)]
      field_simp
  simpa using (hn.mul (hasWinding_const hc)).unique hmul

variable {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}

/-- Near every point the parameter of the pencil is a continuous coordinate. -/
theorem exists_pencilParameter (p : S) :
    ∃ U ∈ 𝓝 p, ∃ K : S → ℂ, ContinuousOn K U ∧ ∀ s ∈ U, pencilPoint p (K s) = s := by
  have hc : ContinuousAt (pointPair p) p :=
    (continuousOn_pointPair p).continuousAt
      ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  have hne : ∀ᶠ s in 𝓝 p, (pointPair p s).2 ≠ 0 :=
    (continuous_snd.continuousAt.comp hc).eventually_ne
      (by simpa [pointPair_self] using
        Complex.ofReal_ne_zero.2 (radius_pos p).ne')
  refine ⟨{s | (pointPair p s).2 ≠ 0} ∩ (chartAt ℂ p).source,
    inter_mem hne ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)),
    fun s => (pointPair p s).1 / (pointPair p s).2, ?_, fun s hs => ?_⟩
  · exact (continuous_fst.comp_continuousOn
      ((continuousOn_pointPair p).mono inter_subset_right)).div
      (continuous_snd.comp_continuousOn ((continuousOn_pointPair p).mono inter_subset_right))
      fun s hs => hs.1
  · refine ((pencilForm_eq_zero_iff p _).1 ?_).symm
    rw [pencilForm, div_mul_cancel₀ _ hs.1, sub_self]

variable [RiemannSurface S] [Nonempty S]

/-- A class from a tuple to itself has alternating sum zero at every crossing chart. -/
theorem IsDomain.quarter_sum_eq_zero (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {φ : WhitneyClass (torus a) (torus b) x x} {f : S → ℤ} (hf : IsDomain a b φ f) {p : S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ}
    (hc : IsCrossingChart univ (curveUnion a) (curveUnion b) p c) {q : ZMod 4 → S}
    (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    ∑ j : ZMod 4, (-1) ^ j.val * f (q j) = 0 := by
  classical
  have hqm := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := fun P P' : Fin d → S => SymmetricProductSpace.mk_eq_mk_iff P P'
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  obtain ⟨G, hG, hGl⟩ := exists_lift p hqm hfib (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz r hr => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (by simp) hz hr)
    (MultiplicityUnique.continuousOn_diskExtension u)
  have hball : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  -- the forms do not vanish on the arc of a family off the point
  have hoff : ∀ (e : ℝ) (C : Fin d → Set S), (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
        0 ≤ e * (z : ℂ).re → u z ∈ torus C) →
      ∀ κ : ℂ, pencilPoint p κ ∉ curveUnion C → ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ e * z.re →
        pencilEval κ (G z) ≠ 0 := by
    intro e C hC κ hκ z hz he
    obtain ⟨P, hP, hPq⟩ := hC ⟨z, hball hz⟩ hz he
    obtain ⟨α, hα, hGα⟩ := hGl z (hball hz) P (by rw [diskExtension, dif_pos (hball hz), hPq])
    rw [hGα, pencilEval_smul_coordVec]
    exact mul_ne_zero hα (Finset.prod_ne_zero_iff.2 fun k _ h0 =>
      hκ (mem_iUnion.2 ⟨k, (pencilForm_eq_zero_iff p κ).1 h0 ▸ hP k⟩))
  have hA : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (1 : ℝ) * (z : ℂ).re →
      u z ∈ torus a := fun z hz he => hu.2.2.1 z hz (by simpa using he)
  have hB : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (-1 : ℝ) * (z : ℂ).re →
      u z ∈ torus b := fun z hz he => hu.2.2.2 z hz (by simpa using he)
  have hoff' : ∀ κ : ℂ, pencilPoint p κ ∈ offCurves a b → ∀ z : ℂ, ‖z‖ = 1 →
      pencilEval κ (G z) ≠ 0 := fun κ hκ z hz => by
    rcases le_total 0 z.re with h | h
    · exact hoff 1 a hA κ (fun h' => hκ (Or.inl h')) z hz (by simpa using h)
    · exact hoff (-1) b hB κ (fun h' => hκ (Or.inr h')) z hz (by linarith)
  have hwind : ∀ κ : ℂ, pencilPoint p κ ∈ offCurves a b →
      HasWinding (fun z => pencilEval κ (G z)) (f (pencilPoint p κ)) := fun κ hκ => by
    refine hasWinding_pencilEval_of_hasDiscWinding hG hGl (fun z hz P hP k e => ?_) ?_
    · obtain ⟨α, -, hGα⟩ := hGl z (sphere_subset_closedBall hz) P hP
      refine hoff' κ hκ z (mem_sphere_zero_iff_norm.1 hz) ?_
      rw [hGα, pencilEval_smul_coordVec, Finset.prod_eq_zero (Finset.mem_univ k)
        ((pencilForm_eq_zero_iff p κ).2 e), mul_zero]
    · obtain ⟨hκa, hκb⟩ := notMem_of_mem_offCurves hκ
      exact (CLS.hasClassMultiplicity_iff_hasWindingAt hκa hκb hu).1 ((hf _ hκ _).2 rfl)
  -- the ratio takes one value at `± i`
  have hsymm : ∀ κ κ' : ℂ, pencilEval κ (G (-I)) / pencilEval κ' (G (-I)) =
      pencilEval κ (G I) / pencilEval κ' (G I) := by
    intro κ κ'
    obtain ⟨P, hP⟩ := hqm.surjective x
    have h₁ : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := hball Complex.norm_I
    have h₂ : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := hball (by simp)
    obtain ⟨α, hα, e₁⟩ := hGl I h₁ P (by rw [diskExtension, dif_pos h₁, hP, hu.2.1 _ rfl])
    obtain ⟨β, hβ, e₂⟩ := hGl (-I) h₂ P (by rw [diskExtension, dif_pos h₂, hP, hu.1 _ rfl])
    simp only [e₁, e₂, pencilEval_smul_coordVec]
    rw [mul_div_mul_left _ _ hβ, mul_div_mul_left _ _ hα]
  -- small points of the quarters
  obtain ⟨U, hU, K, hKc, hKs⟩ := exists_pencilParameter p
  obtain ⟨r, hr, hr1, hmap⟩ := Isotopy.exists_ball_subset hc hU
  choose z hz hzr using fun j : ZMod 4 => Isotopy.exists_sector_point j hr
  have hzoff : ∀ j, Isotopy.chartPoint c (z j) ∈ offCurves a b := fun j =>
    Isotopy.chartPoint_sector_notMem hc (hz j)
  have hfq : ∀ j, f (q j) = f (pencilPoint p (K (Isotopy.chartPoint c (z j)))) := by
    intro j
    obtain ⟨w, hw, hwq⟩ := hq j
    rw [hKs _ (hmap (hzr j))]
    refine hf.eq_of_mem_connectedComponentIn ha hb (hzoff j) ?_
    have hpre : IsPreconnected (Isotopy.chartPoint c '' HeegaardFloer.sector j) :=
      (convex_sector j).isPreconnected.image _
        ((Isotopy.continuousOn_chartPoint hc).mono (sector_subset_ball j))
    refine hpre.subset_connectedComponentIn ⟨z j, hz j, rfl⟩ ?_ ⟨w, hw, hwq⟩
    rintro _ ⟨v, hv, rfl⟩
    exact Isotopy.chartPoint_sector_notMem hc hv
  set κ : ZMod 4 → ℂ := fun j => K (Isotopy.chartPoint c (z j)) with hκ
  have hκoff : ∀ j, pencilPoint p (κ j) ∈ offCurves a b := fun j => by
    simpa only [hκ, hKs _ (hmap (hzr j))] using hzoff j
  have hne₀ := hoff' (κ 0) (hκoff 0)
  -- the windings of the arcs
  have hex : ∀ e : ℝ, e ≠ 0 → ∀ j, ∃ l, HasWinding (arcRatio e G (κ j) (κ 0)) l := fun e he j => by
    obtain ⟨hcj, hnz⟩ := continuousOn_arcRatio he hG (T := univ) (K := fun _ => κ j)
      continuousOn_const (fun κ' => hsymm κ' (κ 0))
      (fun _ _ w hw _ => hoff' _ (hκoff j) w hw) hne₀
    exact exists_hasWinding (hcj.comp (f := fun w : ℂ => ((0 : ℝ), w)) (by fun_prop)
      fun w hw => ⟨mem_univ _, hw⟩) fun w hw => hnz 0 (mem_univ _) w hw
  choose l hl using hex 1 one_ne_zero
  choose m hm using hex (-1) (by norm_num)
  have hval : ∀ j, f (pencilPoint p (κ j)) = f (pencilPoint p (κ 0)) + (l j + m j) := fun j =>
    winding_arcRatio_add (hsymm _ _) (hoff' _ (hκoff j) I Complex.norm_I) (hwind _ (hκoff j))
      (hwind _ (hκoff 0)) (hl j) (hm j)
  -- a segment off one family carries the winding of its arc
  have hseg : ∀ (e : ℝ) (C : Fin d → Set S), e ≠ 0 → (∀ w : closedBall (0 : ℂ) 1,
        ‖(w : ℂ)‖ = 1 → 0 ≤ e * (w : ℂ).re → u w ∈ torus C) →
      ∀ i j, (∀ t ∈ Icc (0 : ℝ) 1,
        Isotopy.chartPoint c ((1 - (t : ℂ)) * z i + t * z j) ∉ curveUnion C) →
      ∀ {s : ℤ}, HasWinding (arcRatio e G (κ i) (κ 0)) s →
        HasWinding (arcRatio e G (κ j) (κ 0)) s := by
    intro e C he hC i j hoffC s hs
    have hin : ∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * z i + t * z j ∈ ball (0 : ℂ) r := fun t ht => by
      simpa [Complex.real_smul] using (convex_ball (0 : ℂ) r) (hzr i) (hzr j)
        (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have := hasWinding_arcRatio_congr he hG (κ₀ := κ 0)
      (K := fun t => K (Isotopy.chartPoint c ((1 - (t : ℂ)) * z i + t * z j)))
      (hKc.comp ((Isotopy.continuousOn_chartPoint hc).comp (by fun_prop)
        fun t ht => ball_subset_ball hr1 (hin t ht)) fun t ht => hmap (hin t ht))
      (fun κ' => hsymm κ' (κ 0))
      (fun t ht => hoff e C hC _ (by rw [hKs _ (hmap (hin t ht))]; exact hoffC t ht)) hne₀
      (n := s) (by simpa [hκ] using hs)
    simpa [hκ] using this
  have hseg1 : ∀ (σ : ℝ) i j, 0 < σ * (z i).im → 0 < σ * (z j).im → l i = l j := by
    intro σ i j hi hj
    refine (hseg 1 a one_ne_zero hA i j (fun t ht h => ?_) (hl i)).unique (hl j)
    have hin := ball_subset_ball hr1 ((convex_ball (0 : ℂ) r) (hzr i) (hzr j)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))
    have hin' : (1 - (t : ℂ)) * z i + t * z j ∈ ball (0 : ℂ) 1 := by
      simpa [Complex.real_smul] using hin
    have him := (hc.2.2 _ hin').1.1 h
    have hpos := (convex_Ioi (0 : ℝ)) hi hj (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mem_Ioi] at hpos
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, add_zero] at him
    have h0 : (1 - t) * (σ * (z i).im) + t * (σ * (z j).im) = 0 := by linear_combination σ * him
    linarith
  have hseg2 : ∀ (σ : ℝ) i j, 0 < σ * (z i).re → 0 < σ * (z j).re → m i = m j := by
    intro σ i j hi hj
    refine (hseg (-1) b (by norm_num) hB i j (fun t ht h => ?_) (hm i)).unique (hm j)
    have hin := ball_subset_ball hr1 ((convex_ball (0 : ℂ) r) (hzr i) (hzr j)
      (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))
    have hin' : (1 - (t : ℂ)) * z i + t * z j ∈ ball (0 : ℂ) 1 := by
      simpa [Complex.real_smul] using hin
    have hre := (hc.2.2 _ hin').2.1 h
    have hpos := (convex_Ioi (0 : ℝ)) hi hj (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mem_Ioi] at hpos
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul] at hre
    have h0 : (1 - t) * (σ * (z i).re) + t * (σ * (z j).re) = 0 := by linear_combination σ * hre
    linarith
  have s0 := (mem_sector_zero_iff _).1 (hz 0)
  have s1 := (mem_sector_one_iff _).1 (hz 1)
  have s2 := (mem_sector_two_iff _).1 (hz 2)
  have s3 := (mem_sector_three_iff _).1 (hz 3)
  have e01 := hseg1 1 0 1 (by linarith [s0.2.2]) (by linarith [s1.2.2])
  have e23 := hseg1 (-1) 2 3 (by linarith [s2.2.2]) (by linarith [s3.2.2])
  have e03 := hseg2 1 0 3 (by linarith [s0.2.1]) (by linarith [s3.2.1])
  have e12 := hseg2 (-1) 1 2 (by linarith [s1.2.1]) (by linarith [s2.2.1])
  rw [sum_neg_one_pow_mul_quarter fun j => f (q j), hfq 0, hfq 1, hfq 2, hfq 3]
  change f (pencilPoint p (κ 0)) - f (pencilPoint p (κ 1)) + f (pencilPoint p (κ 2)) -
    f (pencilPoint p (κ 3)) = 0
  have h1 := hval 1
  have h2 := hval 2
  have h3 := hval 3
  have h0 := hval 0
  omega

/-- The domain of a class from a tuple to itself is periodic for every set of points at which it
vanishes. -/
theorem IsDomain.isPeriodicDomain (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {φ : WhitneyClass (torus a) (torus b) x x} {f : S → ℤ} (hf : IsDomain a b φ f) {B : Set S}
    (hB : ∀ p ∈ B, f p = 0) :
    IsPeriodicDomain univ (curveUnion a) (curveUnion b) B f := by
  refine ⟨fun p hp q hq => ?_, hB, fun p _ c hc q hq => hf.quarter_sum_eq_zero ha hb hc hq⟩
  rw [← compl_eq_univ_sdiff] at hp hq
  exact hf.eq_of_mem_connectedComponentIn ha hb hp hq

/-- The domain of a class from a tuple to itself less a constant is periodic for every set of
points at which it takes that constant. -/
theorem IsDomain.isPeriodicDomain_sub_const (ha : ∀ k, IsClosed (a k))
    (hb : ∀ k, IsClosed (b k)) {φ : WhitneyClass (torus a) (torus b) x x} {f : S → ℤ}
    (hf : IsDomain a b φ f) {B : Set S} {n : ℤ} (hB : ∀ p ∈ B, f p = n) :
    IsPeriodicDomain univ (curveUnion a) (curveUnion b) B fun p => f p - n := by
  have h := hf.isPeriodicDomain ha hb (B := ∅) (by simp)
  refine ⟨fun p hp q hq => ?_, fun p hp => ?_, fun p hp c hc q hq => ?_⟩
  · show f q - n = f p - n
    rw [h.1 p hp q hq]
  · show f p - n = 0
    rw [hB p hp, sub_self]
  · have h' := h.2.2 p hp c hc q hq
    simp only [sum_neg_one_pow_mul_quarter fun j => f (q j)] at h'
    rw [sum_neg_one_pow_mul_quarter fun j => f (q j) - n]
    linarith

/-- **Two classes with the same ends differ by a periodic domain**, which vanishes where the two
domains agree. -/
theorem IsDomain.isPeriodicDomain_sub (ha : ∀ k, IsClosed (a k)) (hb : ∀ k, IsClosed (b k))
    {φ φ' : WhitneyClass (torus a) (torus b) x y} {f f' : S → ℤ} (hf : IsDomain a b φ f)
    (hf' : IsDomain a b φ' f') {B : Set S} (hB : ∀ p ∈ B, f p = f' p) :
    IsPeriodicDomain univ (curveUnion a) (curveUnion b) B (f' - f) := by
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep φ
  have hx : x ∈ torus a ∩ torus b := by
    have h : (-I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
    rw [← hu.1 ⟨-I, h⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  have hy : y ∈ torus a ∩ torus b := by
    have h : (I : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (by simp)
    rw [← hu.2.1 ⟨I, h⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  set ψ := (classEquiv hy hx).symm (classEquiv hx hy φ).symm with hψ
  have hψd : IsDomain a b ψ (-f) := fun p hp n => by
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
    obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb ψ
    have e := hasClassMultiplicity_symm SymmetricProductSpace.isQuotientMap_mk
      SymmetricProductSpace.mk_eq_mk_iff hpa hpb hx hy (Equiv.apply_symm_apply _ _)
      ((hf p hp _).2 rfl) hm
    exact ⟨fun hn => (DiagramClasses.hasClassMultiplicity_unique hpa hpb hn hm).trans e,
      fun hn => by rw [hn, Pi.neg_apply, ← e]; exact hm⟩
  rw [show f' - f = f' + -f from sub_eq_add_neg f' f]
  exact (isDomain_juxtapose hx hy hx hf' hψd).isPeriodicDomain ha hb fun p hp => by
    simp [hB p hp]

end FloerAnalysis
