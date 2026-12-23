/-
Bands about the curves of a chain, plumbed at the crossings.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FibredBands
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.GermBand
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# Plumbed bands along a chain of curves

Let each curve of a finite chain on an oriented surface cross the next transversely in one point,
curves further apart being disjoint, with the possible exception of the first and the last. The
curves are the middle lines of positive bands of one width which near each crossing differ by a
quarter turn of the plane, the same at all crossings, and which meet nowhere else.

## Main results

* `Canon.exists_chainPlumbing`: the plumbed bands.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

open Skein.Torus

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- A linear map of the plane of positive determinant is positive. -/
private lemma preservesOrientationAt_linear {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : 0 < LinearMap.det L.toLinearMap) (q : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation L q := by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L q).toLinearMap
    planeOrientation planeOrientation
  rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, L.fderiv]
  exact h

/-- A linear map of the plane of negative determinant is negative. -/
private lemma preservesOrientationAt_neg_linear {L : ℝ × ℝ →L[ℝ] ℝ × ℝ}
    (h : LinearMap.det L.toLinearMap < 0) (q : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation) L q := by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) L q).toLinearMap
    planeOrientation (-planeOrientation)
  rw [differential, mfderiv_eq_fderiv, L.fderiv]
  refine (preservesOrientation_or_neg ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 h.ne.isUnit)) _ _).resolve_left fun h' => ?_
  exact absurd ((preservesOrientation_self_iff_det_pos _ _).1 h') (not_lt.2 h.le)

variable [IsManifold (𝓡 2) ∞ F]

/-- A band is positive once its middle line is, perhaps, run backwards; the fibre over zero
stays. -/
private lemma exists_positive_band (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F} {w : ℝ}
    {γ : SimpleClosedCurve (𝓡 2) F} (he : IsBandOn (EuclideanSpace ℝ (Fin 2)) e w)
    (hcore : ∀ x, e (x, 0) = γ x) :
    ∃ (e' : ℝ × ℝ → F) (γ' : SimpleClosedCurve (𝓡 2) F),
      IsBandOn (EuclideanSpace ℝ (Fin 2)) e' w ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e' q) ∧
      (∀ x, e' (x, 0) = γ' x) ∧ γ'.range = γ.range ∧ γ' 0 = γ 0 ∧ ∀ s, e' (0, s) = e (0, s) := by
  have hconv : Convex ℝ (strip w) := by
    intro a ha b hb α β hα hβ hab
    change |(α • a + β • b).2| < w
    have ha' : a.2 ∈ Ioo (-w) w := abs_lt.1 ha
    have hb' : b.2 ∈ Ioo (-w) w := abs_lt.1 hb
    simpa using abs_lt.2 (convex_Ioo (-w) w ha' hb' hα hβ hab)
  have hall : ∀ o' : ManifoldOrientation (𝓡 2) F,
      PreservesOrientationAt planeManifoldOrientation o' e 0 →
      ∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o' e q := fun o' h q hq =>
    PreservesOrientationAt.of_isPreconnected hconv.isPreconnected
      (fun y hy => (he.contMDiffAt y hy).of_le (by simp)) he.bijective_mfderiv
      (mk_zero_mem_strip he.pos 0) h hq
  rcases preservesOrientationAt_or_neg (o := planeManifoldOrientation) (o' := o)
      (he.bijective_mfderiv (0 : ℝ × ℝ) (mk_zero_mem_strip he.pos 0)) with hp | hn
  · exact ⟨e, γ, he, hall o hp, hcore, rfl, rfl, fun s => rfl⟩
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLq : ∀ q : ℝ × ℝ, L q = (-q.1, q.2) := fun q => rfl
  have hmem : ∀ q ∈ strip w, L q ∈ strip w := fun q hq => hq
  have hdet : LinearMap.det L.toLinearMap < 0 := by
    rw [det_of_apply_fst (a := -1) (by simp [hL])]
    simp [hL]
  have hu : SimpleClosedCurve.IsParameterChange fun x : ℝ => -x :=
    ⟨contDiff_id.neg, fun t => by simp, ⟨-1, .inr rfl, fun t => by push_cast; ring⟩⟩
  refine ⟨e ∘ L, γ.reparam _ hu,
    ⟨he.pos, fun q hq => (he.contMDiffAt _ (hmem q hq)).comp q L.contDiff.contMDiff.contMDiffAt,
      fun x s => ?_, fun p hp q hq h => ?_, fun q hq => ?_⟩,
    fun q hq => ?_, fun x => hcore (-x), γ.range_reparam hu, congrArg γ neg_zero,
    fun s => by simp [hLq]⟩
  · change e (-(x + 1), s) = e (-x, s)
    rw [← he.periodic (-(x + 1)) s, show -(x + 1) + 1 = -x by ring]
  · obtain ⟨h₂, m, h₁⟩ := he.injective_mod _ (hmem p hp) _ (hmem q hq) h
    rw [hLq, hLq] at h₁
    exact ⟨h₂, -m, by push_cast; linarith⟩
  · rw [mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) q ((he.contMDiffAt _ (hmem q hq)).mdifferentiableAt
      (by simp)) L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    refine (he.bijective_mfderiv _ (hmem q hq)).comp ?_
    exact Function.Involutive.bijective (f := fun v : ℝ × ℝ => L v) fun v => by simp [hLq]
  · exact PreservesOrientationAt.comp (o' := -planeManifoldOrientation)
      (preservesOrientationAt_neg_left_iff.2 (hall (-o) hn _ (hmem q hq)))
      (preservesOrientationAt_neg_linear hdet q)
      ((he.contMDiffAt _ (hmem q hq)).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt

variable [T2Space F]

/-- One step of the chain: the next curve, started at the crossing, is the middle line of a
positive band whose fibre over zero runs backwards along the curve before it. -/
private lemma exists_step (o : ManifoldOrientation (𝓡 2) F) {γ c : SimpleClosedCurve (𝓡 2) F}
    (ht : γ.IsTransverse c) (h1 : (γ.range ∩ c.range).ncard = 1) :
    ∃ (γ' : SimpleClosedCurve (𝓡 2) F) (e : ℝ × ℝ → F) (w t : ℝ),
      γ'.range = c.range ∧ 0 ≤ t ∧ t < 1 ∧ γ' 0 = γ t ∧
      IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
      (∀ x, e (x, 0) = γ' x) ∧ ∀ s, |s| < w → e (0, s) = γ (t - s) := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h1
  obtain ⟨⟨s₀, hs₀⟩, r₀, hr₀⟩ : p ∈ γ.range ∩ c.range := hp ▸ mem_singleton p
  obtain ⟨t, ht01, hst⟩ := γ.periodic.exists_mem_Ico₀ one_pos s₀
  have hgt : γ t = p := hst.symm.trans hs₀
  have hu : SimpleClosedCurve.IsParameterChange fun s : ℝ => t - s :=
    ⟨contDiff_const.sub contDiff_id, fun s => by simp,
      ⟨-1, .inr rfl, fun s => by push_cast; ring⟩⟩
  obtain ⟨b, hb, hrb, -⟩ := c.exists_shift r₀
  set a := γ.reparam _ hu with ha
  have hra : a.range = γ.range := γ.range_reparam hu
  have has : ∀ s, a s = γ (t - s) := fun s => rfl
  have h0 : a 0 = b 0 := by rw [has, hb, sub_zero, zero_add, hgt, hr₀]
  have hab : ∀ s u, a s = b u → ∃ m : ℤ, s = m := fun s u h => by
    have hmem : a s ∈ γ.range ∩ c.range := ⟨hra ▸ ⟨s, rfl⟩, hrb ▸ ⟨u, h.symm⟩⟩
    rw [hp, mem_singleton_iff, has] at hmem
    obtain ⟨m, hm⟩ := γ.injective_mod (t - s) t (hmem.trans hgt.symm)
    exact ⟨m, by linarith⟩
  obtain ⟨e, w, -, hfb, hcore, -⟩ := exists_isFibredBand o h0 (ht.of_range_eq hra hrb) hab
    isOpen_univ (subset_univ _)
  obtain ⟨e', γ', hband, hpos, hcore', hr, hγ0, hfib⟩ := exists_positive_band o hfb.band hcore
  exact ⟨γ', e', w, t, hr.trans hrb, ht01.1, ht01.2, by rw [hγ0, hb, zero_add, hr₀, hgt], hband,
    hpos, hcore', fun s hs => by rw [hfib, hfb.fibre s hs, has]⟩

/-- **Plumbing a chain.** For curves each of which crosses the next transversely in one point,
those further apart being disjoint except perhaps the first and the last, there are positive
bands of one width about them with the following properties. The band of each curve is near
parameter zero the band of the curve before near some `t`, turned by a quarter, and these squares
are all that neighbouring bands share; other bands are disjoint, except perhaps the first and
the last. -/
theorem exists_chainPlumbing (o : ManifoldOrientation (𝓡 2) F) {n : ℕ} (hn : n ≠ 2)
    (c : ℕ → SimpleClosedCurve (𝓡 2) F) (ht : ∀ i < n, (c i).IsTransverse (c (i + 1)))
    (h1 : ∀ i < n, ((c i).range ∩ (c (i + 1)).range).ncard = 1)
    (hd : ∀ i j, i + 1 < j → j ≤ n → (i, j) ≠ (0, n) → Disjoint (c i).range (c j).range) :
    ∃ (b : ℕ → ℝ × ℝ → F) (t : ℕ → ℝ) (ε : ℝ), 0 < ε ∧ ε < 1 / 16 ∧
      (∀ i ≤ n, IsBandOn (EuclideanSpace ℝ (Fin 2)) (b i) ε ∧
        (∀ q ∈ strip ε, PreservesOrientationAt planeManifoldOrientation o (b i) q) ∧
        range (fun x => b i (x, 0)) = (c i).range) ∧
      (∀ i < n, 4 * ε < t i ∧ t i < 1 - 4 * ε ∧
        ∀ h s : ℝ, |h| < ε → |s| < ε → b (i + 1) (h, s) = b i (t i - s, h)) ∧
      (∀ i < n, ∀ p ∈ strip ε, ∀ q ∈ strip ε, b i p = b (i + 1) q →
        ∃ m m' : ℤ, |q.1 - m'| < ε ∧ p = (t i - q.2 + m, q.1 - m')) ∧
      (∀ i j, i + 1 < j → j ≤ n → (i, j) ≠ (0, n) →
        Disjoint (b i '' strip ε) (b j '' strip ε)) := by
  -- the first curve, started off its crossing
  obtain ⟨γ₀, hr₀, hγ₀⟩ : ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = (c 0).range ∧
      (0 < n → γ 0 ∉ (c 1).range) := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨c 0, rfl, fun h => absurd h (lt_irrefl 0)⟩
    obtain ⟨p, hp⟩ := ncard_eq_one.1 (h1 0 hpos)
    obtain ⟨⟨s₀, hs₀⟩, -⟩ : p ∈ (c 0).range ∩ (c 1).range := hp ▸ mem_singleton p
    obtain ⟨γ, hγ, hr, -⟩ := (c 0).exists_shift (s₀ + 1 / 2)
    refine ⟨γ, hr, fun _ h => ?_⟩
    have hmem : γ 0 ∈ (c 0).range ∩ (c 1).range := ⟨hr ▸ ⟨0, rfl⟩, h⟩
    rw [hp, mem_singleton_iff, hγ, zero_add] at hmem
    obtain ⟨m, hm⟩ := (c 0).injective_mod s₀ (s₀ + 1 / 2) (hs₀.trans hmem.symm)
    obtain rfl : m = 0 := int_eq_zero_of_abs_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    push_cast at hm
    linarith
  obtain ⟨e₀, he₀, hc₀⟩ := exists_annularBand o γ₀
  obtain ⟨β, G₀, hβ, hβpos, hβcore, hrG₀, hG₀0, -⟩ :=
    exists_positive_band o (he₀.isBandOn one_pos) hc₀
  -- the curves and the bands, one after the other
  have hstep : ∀ (i : ℕ) (γ : SimpleClosedCurve (𝓡 2) F),
      ∃ (γ' : SimpleClosedCurve (𝓡 2) F) (e : ℝ × ℝ → F) (w t : ℝ),
        i < n → γ.range = (c i).range →
        γ'.range = (c (i + 1)).range ∧ 0 ≤ t ∧ t < 1 ∧ γ' 0 = γ t ∧
        IsBandOn (EuclideanSpace ℝ (Fin 2)) e w ∧
        (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o e q) ∧
        (∀ x, e (x, 0) = γ' x) ∧ ∀ s, |s| < w → e (0, s) = γ (t - s) := by
    intro i γ
    by_cases h : i < n ∧ γ.range = (c i).range
    · obtain ⟨γ', e, w, t, h'⟩ := exists_step o ((ht i h.1).of_range_eq h.2 rfl)
        (by rw [h.2]; exact h1 i h.1)
      exact ⟨γ', e, w, t, fun _ _ => h'⟩
    · exact ⟨γ, β, 1, 0, fun hi hr => absurd ⟨hi, hr⟩ h⟩
  choose next E W T hnext using hstep
  let G : ℕ → SimpleClosedCurve (𝓡 2) F := fun i => i.rec G₀ next
  let B : ℕ → ℝ × ℝ → F := fun i => i.rec β fun j _ => E j (G j)
  let V : ℕ → ℝ := fun i => i.rec 1 fun j _ => W j (G j)
  set t : ℕ → ℝ := fun i => T i (G i)
  have hG : ∀ i ≤ n, (G i).range = (c i).range := fun i hi => by
    induction i with
    | zero => exact hrG₀.trans hr₀
    | succ j ih => exact (hnext j (G j) hi (ih (Nat.le_of_succ_le hi))).1
  have hP := fun i (hi : i < n) => hnext i (G i) hi (hG i hi.le)
  have hB : ∀ i ≤ n, IsBandOn (EuclideanSpace ℝ (Fin 2)) (B i) (V i) ∧
      (∀ q ∈ strip (V i), PreservesOrientationAt planeManifoldOrientation o (B i) q) ∧
      ∀ x, B i (x, 0) = G i x := fun i hi => by
    cases i with
    | zero => exact ⟨hβ, hβpos, hβcore⟩
    | succ j => exact ⟨(hP j hi).2.2.2.2.1, (hP j hi).2.2.2.2.2.1, (hP j hi).2.2.2.2.2.2.1⟩
  -- no band starts at its later crossing
  have hG0 : ∀ i < n, G i 0 ∉ (c (i + 1)).range := fun i hi => by
    cases i with
    | zero => exact fun h => hγ₀ hi (hG₀0 ▸ h)
    | succ j =>
      obtain ⟨-, -, -, h0, -⟩ := hP j (Nat.lt_of_succ_lt hi)
      intro h
      refine disjoint_left.1 (hd j (j + 2) (by omega) hi ?_) ?_ h
      · simp only [ne_eq, Prod.mk.injEq, not_and]
        omega
      · rw [← hG j (by omega), show G (j + 1) 0 = G j (t j) from h0]
        exact ⟨_, rfl⟩
  have ht01 : ∀ i < n, 0 < t i ∧ t i < 1 := fun i hi => by
    obtain ⟨hr, h0, h1', hz, -⟩ := hP i hi
    refine ⟨lt_of_le_of_ne h0 fun h => hG0 i hi ?_, h1'⟩
    change (0 : ℝ) = T i (G i) at h
    rw [← h] at hz
    rw [← hr, ← hz]
    exact ⟨_, rfl⟩
  -- every band but the last gets the turned germ of the next
  have hins : ∀ i, ∃ (b : ℝ × ℝ → F) (w : ℝ), i ≤ n →
      IsBandOn (EuclideanSpace ℝ (Fin 2)) b w ∧
      (∀ q ∈ strip w, PreservesOrientationAt planeManifoldOrientation o b q) ∧
      (∀ x, b (x, 0) = G i x) ∧ (∀ᶠ q in 𝓝 0, b q = B i q) ∧
      (i < n → ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b (t i + q.1, q.2) = B (i + 1) (q.2, -q.1)) := by
    intro i
    by_cases hi : i < n
    swap
    · exact ⟨B i, V i, fun h => ⟨(hB i h).1, (hB i h).2.1, (hB i h).2.2, .of_forall fun _ => rfl,
        fun h' => absurd h' hi⟩⟩
    obtain ⟨hb, hpos, hcore⟩ := hB i hi.le
    obtain ⟨hb', hpos', -⟩ := hB (i + 1) hi
    have hfib : ∀ s, |s| < V (i + 1) → B (i + 1) (0, s) = G i (t i - s) :=
      (hP i hi).2.2.2.2.2.2.2
    set R : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-ContinuousLinearMap.fst ℝ ℝ ℝ) with hR
    have hR0 : R 0 ∈ strip (V (i + 1)) := by
      rw [map_zero]
      exact mk_zero_mem_strip hb'.pos 0
    have hdet : 0 < LinearMap.det R.toLinearMap := by
      rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
      simp [hR, LinearMap.toMatrix_apply]
    obtain ⟨ρ, hρ, hρ₀, hρ₁⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ ≤ t i ∧ 2 * ρ ≤ 1 - t i := by
      refine ⟨min (t i) (1 - t i) / 2, ?_, ?_, ?_⟩
      · exact half_pos (lt_min (ht01 i hi).1 (by linarith [(ht01 i hi).2]))
      · linarith [min_le_left (t i) (1 - t i)]
      · linarith [min_le_right (t i) (1 - t i)]
    have hnear : ∀ᶠ u : ℝ in 𝓝 0, |-u| < V (i + 1) :=
      (continuous_neg.abs.tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds hb'.pos)
    obtain ⟨b, w, h₁, h₂, h₃, h₄, h₅⟩ := hb.exists_insert_germ hpos (g := B (i + 1) ∘ R)
      (x₀ := t i)
      ((R.continuous.continuousAt.eventually ((isOpen_strip _).mem_nhds hR0)).mono
        fun q hq => (hb'.contMDiffAt _ hq).comp q R.contDiff.contMDiff.contMDiffAt)
      ((hpos' _ hR0).comp (preservesOrientationAt_linear hdet 0)
        ((hb'.contMDiffAt _ hR0).mdifferentiableAt (by simp))
        R.differentiableAt.mdifferentiableAt)
      (hnear.mono fun u hu => by
        rw [comp_apply, show R (u, 0) = (0, -u) from rfl, hfib _ hu, hcore, sub_neg_eq_add])
      hρ
    refine ⟨b, w, fun _ => ⟨h₁, h₃, fun x => (h₂ x).trans (hcore x), ?_, fun _ => h₄⟩⟩
    filter_upwards [(continuous_fst.abs.tendsto' (0 : ℝ × ℝ) 0 (by simp)).eventually
      (gt_mem_nhds hρ)] with q hq
    refine h₅ q.1 q.2 ?_
    obtain ⟨hq₁, hq₂⟩ := abs_lt.1 (show |q.1| < ρ from hq)
    set m : ℤ := round (q.1 - t i) with hm
    rcases le_or_gt 0 m with h | h
    · have : (0 : ℝ) ≤ m := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast Int.add_one_le_iff.2 h
      rw [abs_of_nonneg (by linarith)]
      linarith
  choose b w hb using hins
  have hrange : ∀ i ≤ n, range (fun x => b i (x, 0)) = (c i).range := fun i hi =>
    (congrArg range (funext (hb i hi).2.2.1)).trans (hG i hi)
  have hcross : ∀ i < n, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), b (i + 1) q = b i (t i - q.2, q.1) :=
    fun i hi => by
      have hτ : Tendsto (fun q : ℝ × ℝ => ((-q.2, q.1) : ℝ × ℝ)) (𝓝 0) (𝓝 0) :=
        (continuous_snd.neg.prodMk continuous_fst).tendsto' _ _ (by simp)
      filter_upwards [(hb (i + 1) hi).2.2.2.1, hτ.eventually ((hb i hi.le).2.2.2.2 hi)]
        with q hq₁ hq₂
      rw [hq₁, sub_eq_add_neg (t i)]
      simpa using hq₂.symm
  -- small enough widths
  have hlt : ∀ {r : ℝ}, 0 < r → ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < r :=
    fun hr => Ioo_mem_nhdsGT hr
  have hsub : ∀ {e : ℝ × ℝ → F} {ε r : ℝ}, ε < r → e '' strip ε ⊆ e '' strip r :=
    fun h => image_mono fun q hq => lt_trans (show |q.2| < _ from hq) h
  have hwidth : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ Iic n, ε < w i :=
    (finite_Iic n).eventually_all.2 fun i hi => (hlt (hb i hi).1.pos).mono fun _ h => h.2
  have hpair : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i ∈ Iio n, 4 * ε < t i ∧ t i < 1 - 4 * ε ∧
      (∀ h s : ℝ, |h| < ε → |s| < ε → b (i + 1) (h, s) = b i (t i - s, h)) ∧
      ∀ p ∈ strip ε, ∀ q ∈ strip ε, b i p = b (i + 1) q →
        ∃ m m' : ℤ, |q.1 - m'| < ε ∧ p = (t i - q.2 + m, q.1 - m') := by
    refine (finite_Iio n).eventually_all.2 fun i hi => ?_
    have hi : i < n := hi
    obtain ⟨hb₁, -, hc₁, -⟩ := hb i hi.le
    obtain ⟨hb₂, -, hc₂, -⟩ := hb (i + 1) hi
    obtain ⟨δ, hδ, hδc⟩ := Metric.eventually_nhds_iff.1 (hcross i hi)
    obtain ⟨r, hr, hrδ, hr₁, hr₂⟩ : ∃ r, 0 < r ∧ r ≤ δ ∧ r ≤ w i ∧ r ≤ w (i + 1) :=
      ⟨min δ (min (w i) (w (i + 1))), lt_min hδ (lt_min hb₁.pos hb₂.pos), min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hsq : ∀ h s : ℝ, |h| < r → |s| < r → b (i + 1) (h, s) = b i (t i - s, h) :=
      fun h s hh hs => hδc (y := (h, s)) (by
        simp only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
        exact max_lt (hh.trans_le hrδ) (hs.trans_le hrδ))
    set S : Set (ℝ × ℝ) := {q | |q.1| < r ∧ |q.2| < r}
    have hS : IsOpen S := (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
    set Z := b (i + 1) '' S
    have hZ : IsOpen Z := hb₂.isOpen_image hS fun q hq =>
      show |q.2| < w (i + 1) from hq.2.trans_le hr₂
    -- away from the square the middle lines are apart
    have hd' : Disjoint ((c i).range \ Z) (c (i + 1)).range := disjoint_left.2 fun x hx hx' => by
      obtain ⟨p, hp⟩ := ncard_eq_one.1 (h1 i hi)
      obtain ⟨hr', -, -, h0, -⟩ := hP i hi
      have hxp : x = p := hp.subset ⟨hx.1, hx'⟩
      have hzp : G (i + 1) 0 = p := hp.subset ⟨hG i hi.le ▸ ⟨_, h0.symm⟩, hr' ▸ ⟨0, rfl⟩⟩
      exact hx.2 ⟨(0, 0), ⟨by simpa using hr, by simpa using hr⟩, by rw [hc₂, hzp, hxp]⟩
    obtain ⟨U, U', hU, hU', hiU, hiU', hUU'⟩ := SeparatedNhds.of_isCompact_isCompact
      (IsCompact.diff (c i).isCompact_range hZ) (c (i + 1)).isCompact_range hd'
    obtain ⟨r₁, hr₁0, -, hsub₁⟩ := hb₁.exists_image_subset (hU.union hZ) fun x => by
      have hx : b i (x, 0) ∈ (c i).range := hrange i hi.le ▸ ⟨x, rfl⟩
      exact or_iff_not_imp_right.2 fun hz => hiU ⟨hx, hz⟩
    obtain ⟨r₂, hr₂0, -, hsub₂⟩ := hb₂.exists_image_subset hU' fun x =>
      hiU' (hrange (i + 1) hi ▸ ⟨x, rfl⟩)
    filter_upwards [hlt hr₁0, hlt hr₂0, hlt hr, hlt (ht01 i hi).1 |>.and (hlt
      (show (0 : ℝ) < (t i) / 4 by linarith [(ht01 i hi).1])), hlt
      (show (0 : ℝ) < (1 - t i) / 4 by linarith [(ht01 i hi).2])] with ε h₁ h₂ h₃ h₄ h₅
    refine ⟨by linarith [h₄.2.2], by linarith [h₅.2],
      fun h s hh hs => hsq h s (hh.trans h₃.2) (hs.trans h₃.2), fun p hp q hq hpq => ?_⟩
    obtain hU₁ | ⟨q₀, ⟨hq₀₁, hq₀₂⟩, hq₀⟩ := hsub₁ (hsub h₁.2 ⟨p, hp, rfl⟩)
    · exact absurd (hpq ▸ hsub₂ (hsub h₂.2 ⟨q, hq, rfl⟩)) (disjoint_left.1 hUU' hU₁)
    obtain ⟨h₂', m', h₁'⟩ := hb₂.injective_mod q₀ (show |q₀.2| < _ from hq₀₂.trans_le hr₂) q
      (show |q.2| < _ from (lt_trans hq h₃.2).trans_le hr₂) (hq₀.trans hpq)
    have hp₀ : b i p = b i (t i - q₀.2, q₀.1) := hq₀.symm.trans (hsq q₀.1 q₀.2 hq₀₁ hq₀₂)
    obtain ⟨hp₂, m, hp₁⟩ := hb₁.injective_mod p (show |p.2| < _ from
      (lt_trans hp h₃.2).trans_le hr₁) _ (show |q₀.1| < _ from hq₀₁.trans_le hr₁) hp₀
    simp only at hp₁ hp₂
    refine ⟨-m, m', ?_, Prod.ext (by push_cast; linarith) (by rw [hp₂]; linarith)⟩
    rw [show q.1 - (m' : ℝ) = p.2 by rw [hp₂]; linarith]
    exact hp
  have hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ Iic n, ∀ i ∈ Iio j, i + 1 < j → (i, j) ≠ (0, n) →
      Disjoint (b i '' strip ε) (b j '' strip ε) := by
    refine (finite_Iic n).eventually_all.2 fun j hj =>
      (finite_Iio j).eventually_all.2 fun i hi => ?_
    by_cases h : i + 1 < j ∧ (i, j) ≠ (0, n)
    swap
    · exact .of_forall fun ε h₁ h₂ => absurd ⟨h₁, h₂⟩ h
    have hin : i ≤ n := le_trans (le_of_lt hi) hj
    obtain ⟨U, U', hU, hU', hiU, hiU', hUU'⟩ := SeparatedNhds.of_isCompact_isCompact
      (c i).isCompact_range (c j).isCompact_range (hd i j h.1 hj h.2)
    obtain ⟨r₁, hr₁, -, hsub₁⟩ := (hb i hin).1.exists_image_subset hU fun x =>
      hiU (hrange i hin ▸ ⟨x, rfl⟩)
    obtain ⟨r₂, hr₂, -, hsub₂⟩ := (hb j hj).1.exists_image_subset hU' fun x =>
      hiU' (hrange j hj ▸ ⟨x, rfl⟩)
    filter_upwards [hlt hr₁, hlt hr₂] with ε h₁ h₂ _ _
    exact hUU'.mono ((hsub h₁.2).trans hsub₁) ((hsub h₂.2).trans hsub₂)
  obtain ⟨ε, hε, hε', hεf, hεp⟩ :=
    ((hlt (show (0 : ℝ) < 1 / 16 by norm_num)).and (hwidth.and (hfar.and hpair))).exists
  refine ⟨b, t, ε, hε.1, hε.2, fun i hi => ?_, fun i hi => ?_, fun i hi => (hεp i hi).2.2.2,
    fun i j hij hj hne => hεf j hj i (show i < j by omega) hij hne⟩
  · obtain ⟨hband, hpos, -⟩ := hb i hi
    exact ⟨hband.mono hε.1 (hε' i hi).le, fun q hq =>
      hpos q (lt_trans (show |q.2| < ε from hq) (hε' i hi)), hrange i hi⟩
  · exact ⟨(hεp i hi).1, (hεp i hi).2.1, (hεp i hi).2.2.1⟩

end Canon
