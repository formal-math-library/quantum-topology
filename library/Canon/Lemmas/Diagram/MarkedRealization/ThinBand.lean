/-
Thin bands around closed curves: annuli and Möbius bands from germs along the cores.
-/
import Canon.Skein.TwistedBand
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.CoverFrame

/-!
# Thin annuli and Möbius bands from germs

Let `G i : ℝ × ℝ → M` be smooth maps into a Hausdorff manifold whose restrictions to the axis
`ℝ × {0}` are pairwise disjoint embedded closed curves of period `2π` in the interior of `M`, and
suppose that going once around each curve either gives the same point `G i (s, w)` or the point
`G i (s, -w)`.  Let `p` be a smooth map of `M` to a second manifold such that `p ∘ G i` has
injective differential along the axis.  Then for a small `ε > 0` the thinner maps
`(s, u) ↦ G i (s, ε u)` form a family of pairwise disjoint embedded annuli and Möbius bands
(`Skein.IsTwistedBandFamily`), and `p` composed with them has injective differential on the whole
strip `|u| ≤ 1` (`Skein.exists_isTwistedBandFamily_thinBand`).

The proof is the usual compactness argument: injectivity of a differential is an open condition
and gives local injectivity.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The points where the differential of a smooth map from a finite-dimensional normed space
into a manifold is injective form an open set. -/
theorem isOpen_setOf_injective_mfderiv [FiniteDimensional ℝ P] {f : P → M}
    (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) :
    IsOpen {x | Function.Injective (mfderiv 𝓘(ℝ, P) I f x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  set y : M := f x₀ with hy
  set W : Set P := f ⁻¹' (extChartAt I y).source with hWdef
  have hW : IsOpen W := isOpen_preimage_extChartAt_source hf.continuous y
  have hx₀W : x₀ ∈ W := mem_extChartAt_source (I := I) y
  have hg : ContDiffOn ℝ ∞ (extChartAt I y ∘ f) W := contDiffOn_extChartAt_comp hf y
  have hcont : ContinuousOn (fderiv ℝ (extChartAt I y ∘ f)) W :=
    hg.continuousOn_fderiv_of_isOpen hW (by simp)
  have hopen : IsOpen (W ∩ fderiv ℝ (extChartAt I y ∘ f) ⁻¹'
      {L : P →L[ℝ] E | Function.Injective L}) :=
    hcont.isOpen_inter_preimage hW ContinuousLinearMap.isOpen_injective
  have hmem : x₀ ∈ W ∩ fderiv ℝ (extChartAt I y ∘ f) ⁻¹'
      {L : P →L[ℝ] E | Function.Injective L} :=
    ⟨hx₀W, (injective_mfderiv_iff_fderiv_extChartAt_comp hf y hx₀W).1 hx₀⟩
  filter_upwards [hopen.mem_nhds hmem] with x hx
  exact (injective_mfderiv_iff_fderiv_extChartAt_comp hf y hx.1).2 hx.2

omit [IsManifold I ∞ M] in
/-- The differential of a map which is unchanged by the translation by `v` is injective at
`x + v` as soon as it is at `x`. -/
theorem injective_mfderiv_add_of_periodic {f : P → M} (hf : ContMDiff 𝓘(ℝ, P) I ∞ f) {v : P}
    (hper : ∀ x, f (x + v) = f x) {x : P}
    (h : Function.Injective (mfderiv 𝓘(ℝ, P) I f x)) :
    Function.Injective (mfderiv 𝓘(ℝ, P) I f (x + v)) := by
  set T : P → P := fun q => q + v with hT
  have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ P) x := (hasFDerivAt_id x).add_const _
  have hTm : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, P) T x := hTd.differentiableAt.mdifferentiableAt
  have hfd : MDifferentiableAt 𝓘(ℝ, P) I f (T x) := hf.mdifferentiableAt (by simp)
  have e : f ∘ T = f := funext fun q => hper q
  have hcomp := mfderiv_comp x hfd hTm
  rw [e, mfderiv_eq_fderiv, hTd.fderiv] at hcomp
  rw [hcomp] at h
  intro a b hab
  exact h hab

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- If the differential of a composition is injective at a point, so is the differential of the
first map. -/
theorem injective_mfderiv_of_comp {f : P → M} {p : M → N} {x : P}
    (hf : MDifferentiableAt 𝓘(ℝ, P) I f x) (hp : MDifferentiableAt I J p (f x))
    (h : Function.Injective (mfderiv 𝓘(ℝ, P) J (fun q => p (f q)) x)) :
    Function.Injective (mfderiv 𝓘(ℝ, P) I f x) := by
  have hcomp : mfderiv 𝓘(ℝ, P) J (fun q => p (f q)) x =
      (mfderiv I J p (f x)).comp (mfderiv 𝓘(ℝ, P) I f x) := mfderiv_comp x hp hf
  rw [hcomp] at h
  intro a b hab
  exact h (by simp only [ContinuousLinearMap.comp_apply, hab])

/-- Going a whole number `m ∈ {-1, 0, 1}` of times around a band which is an annulus or a Möbius
band: the point of parameters `(s, a)` is the point of parameters `(s + m T, w)` with
`|w| = |a|`. -/
theorem exists_apply_add_int_mul_eq {X : Type*} {g : ℝ × ℝ → X} {T : ℝ}
    (hper : (∀ s w, g (s + T, w) = g (s, w)) ∨ ∀ s w, g (s + T, w) = g (s, -w)) {m : ℤ}
    (hm : m = 0 ∨ m = 1 ∨ m = -1) (s a : ℝ) :
    ∃ w, |w| = |a| ∧ g (s + m * T, w) = g (s, a) := by
  rcases hm with rfl | rfl | rfl
  · exact ⟨a, rfl, by simp⟩
  · rcases hper with h | h
    · exact ⟨a, rfl, by simpa using h s a⟩
    · exact ⟨-a, abs_neg a, by simpa using h s (-a)⟩
  · have e : s + ((-1 : ℤ) : ℝ) * T = s - T := by
      push_cast
      ring
    rw [e]
    rcases hper with h | h
    · refine ⟨a, rfl, ?_⟩
      have := h (s - T) a
      rw [sub_add_cancel] at this
      exact this.symm
    · refine ⟨-a, abs_neg a, ?_⟩
      have := h (s - T) a
      rw [sub_add_cancel] at this
      exact this.symm

variable [T2Space M]

/-- **Thin bands around closed curves.**  Let the maps `G i : ℝ × ℝ → M` be smooth, let going
once around, that is adding `2π` to the first variable, give the same point or the point with
the opposite second coordinate, let the curves `s ↦ G i (s, 0)` be pairwise disjoint embedded
closed curves in the interior of `M`, and let `p ∘ G i` have injective differential along the
axis, for a smooth map `p`.  Then for some `ε > 0` the thinner maps `(s, u) ↦ G i (s, ε u)` form
a family of pairwise disjoint embedded annuli and Möbius bands, and `p` composed with each of
them has injective differential on the strip `|u| ≤ 1`. -/
theorem exists_isTwistedBandFamily_thinBand {n : ℕ} {G : Fin n → ℝ × ℝ → M} {p : M → N}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G i))
    (hper : ∀ i, (∀ s w, G i (s + 2 * Real.pi, w) = G i (s, w)) ∨
      ∀ s w, G i (s + 2 * Real.pi, w) = G i (s, -w))
    (hcore : ∀ i j s s', G i (s, 0) = G j (s', 0) →
      i = j ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi))
    (hint : ∀ i s, I.IsInteriorPoint (G i (s, 0)))
    (hp : ContMDiff I J ∞ p)
    (himm : ∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (G i x)) (s, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ IsTwistedBandFamily I (thinBand ε G) ∧
      ∀ i s, ∀ u ∈ Icc (-1 : ℝ) 1,
        Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (thinBand ε G i x)) (s, u)) := by
  set T : ℝ := 2 * Real.pi with hTdef
  have hT : 0 < T := Real.two_pi_pos
  have h2T : 0 < 2 * T := by positivity
  have hpG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ (fun x => p (G i x)) := fun i => hp.comp (hG i)
  -- twice around is the identity
  have hper2 : ∀ i, ∀ x : ℝ × ℝ, G i (x + (2 * T, 0)) = G i x := by
    intro i x
    have hx : x + ((2 * T, 0) : ℝ × ℝ) = (x.1 + T + T, x.2) := by
      ext
      · simp; ring
      · simp
    rw [hx]
    rcases hper i with h | h
    · rw [h, h]
    · rw [h, h, neg_neg]
  have hper2k : ∀ i (k : ℤ), ∀ x : ℝ × ℝ, G i (x + k • ((2 * T, 0) : ℝ × ℝ)) = G i x :=
    fun i k => (show Function.Periodic (G i) ((2 * T, 0) : ℝ × ℝ) from hper2 i).zsmul k
  -- immersion and interior points near the cores, with a uniform width
  have key1 : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ s a : ℝ, |a| ≤ ε →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (G i x)) (s, a)) ∧
        I.IsInteriorPoint (G i (s, a)) := by
    intro i
    set Q : Set (ℝ × ℝ) := {x | Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (G i x)) x)} ∩ G i ⁻¹' I.interior M with hQ
    have hQo : IsOpen Q :=
      (isOpen_setOf_injective_mfderiv (hpG i)).inter
        ((I.isOpen_interior (M := M) (n := ∞) (by simp)).preimage (hG i).continuous)
    set K₀ : Set (ℝ × ℝ) := Icc 0 (2 * T) ×ˢ {0} with hK₀
    have hK₀c : IsCompact K₀ := isCompact_Icc.prod isCompact_singleton
    have hsub : K₀ ⊆ Q := by
      rintro ⟨s, a⟩ ⟨-, ha⟩
      have ha0 : a = 0 := ha
      subst ha0
      exact ⟨himm i s, hint i s⟩
    obtain ⟨δ, hδ, hδsub⟩ := hK₀c.exists_thickening_subset_open hQo hsub
    refine ⟨δ / 2, by positivity, fun s a ha => ?_⟩
    set s₀ := toIcoMod h2T 0 s with hs₀
    set k := toIcoDiv h2T 0 s with hk
    have hs₀mem : s₀ ∈ Icc (0 : ℝ) (2 * T) := by
      have := toIcoMod_mem_Ico h2T 0 s
      rw [zero_add] at this
      exact ⟨this.1, this.2.le⟩
    have hs : ((s, a) : ℝ × ℝ) = (s₀, a) + k • ((2 * T, 0) : ℝ × ℝ) := by
      have := toIcoMod_add_toIcoDiv_zsmul h2T 0 s
      ext
      · simp only [Prod.fst_add, Prod.smul_fst]
        exact this.symm
      · simp
    have hx : ((s₀, a) : ℝ × ℝ) ∈ Metric.thickening δ K₀ := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(s₀, 0), ⟨hs₀mem, rfl⟩, ?_⟩
      have hd : dist ((s₀, a) : ℝ × ℝ) (s₀, 0) = |a| := by
        simp [Prod.dist_eq]
      rw [hd]
      linarith
    obtain ⟨hx1, hx2⟩ := hδsub hx
    rw [hs]
    refine ⟨injective_mfderiv_add_of_periodic (hpG i) (fun x => ?_) hx1, ?_⟩
    · show p (G i (x + k • ((2 * T, 0) : ℝ × ℝ))) = p (G i x)
      rw [hper2k i k x]
    · rw [hper2k i k]
      exact hx2
  -- the differentials of the germs are injective along the axis
  have hGinj : ∀ i s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (s, 0)) := fun i s =>
    injective_mfderiv_of_comp ((hG i).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) (himm i s)
  -- injectivity near the cores, with a uniform width
  have key2 : ∀ i j : Fin n, ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T,
      z.1 ∈ Ico 0 T → z.2 ∈ Ico 0 T → ∀ a a' : ℝ, |a| ≤ ε → |a'| ≤ ε →
        G i (z.1, a) = G j (z.2, a') → i = j ∧ z.1 = z.2 ∧ a = a' := by
    intro i j
    have hK : IsCompact (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
    refine hK.induction_on (p := fun S => ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ S,
      z.1 ∈ Ico 0 T → z.2 ∈ Ico 0 T → ∀ a a' : ℝ, |a| ≤ ε → |a'| ≤ ε →
        G i (z.1, a) = G j (z.2, a') → i = j ∧ z.1 = z.2 ∧ a = a')
      ⟨1, one_pos, fun z hz => absurd hz (notMem_empty z)⟩ ?_ ?_ ?_
    · rintro S S' hSS' ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun z hz => h z (hSS' hz)⟩
    · rintro S S' ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', lt_min hε hε', fun z hz h1 h2 a a' ha ha' heq => ?_⟩
      rcases hz with hz | hz
      · exact h z hz h1 h2 a a' (ha.trans (min_le_left _ _)) (ha'.trans (min_le_left _ _)) heq
      · exact h' z hz h1 h2 a a' (ha.trans (min_le_right _ _)) (ha'.trans (min_le_right _ _))
          heq
    · rintro ⟨s₁, s₂⟩ ⟨hs₁, hs₂⟩
      by_cases heq : G i (s₁, 0) = G j (s₂, 0)
      swap
      · -- different points of the cores: the bands are disjoint nearby
        obtain ⟨V₁, V₂, hV₁, hV₂, h1, h2, hdisj⟩ := t2_separation heq
        have hn1 : G i ⁻¹' V₁ ∈ 𝓝 ((s₁, 0) : ℝ × ℝ) :=
          (hG i).continuous.continuousAt.preimage_mem_nhds (hV₁.mem_nhds h1)
        have hn2 : G j ⁻¹' V₂ ∈ 𝓝 ((s₂, 0) : ℝ × ℝ) :=
          (hG j).continuous.continuousAt.preimage_mem_nhds (hV₂.mem_nhds h2)
        obtain ⟨A₁, hA₁, B₁, hB₁, hAB₁⟩ := mem_nhds_prod_iff.1 hn1
        obtain ⟨A₂, hA₂, B₂, hB₂, hAB₂⟩ := mem_nhds_prod_iff.1 hn2
        obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 (inter_mem hB₁ hB₂)
        refine ⟨A₁ ×ˢ A₂, mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hA₁ hA₂), r / 2,
          by positivity, fun z hz _ _ a a' ha ha' heq' => ?_⟩
        exfalso
        have haB : a ∈ B₁ ∩ B₂ := hrB (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
          linarith)
        have haB' : a' ∈ B₁ ∩ B₂ := hrB (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
          linarith)
        have m1 : G i (z.1, a) ∈ V₁ := hAB₁ (mk_mem_prod hz.1 haB.1)
        have m2 : G j (z.2, a') ∈ V₂ := hAB₂ (mk_mem_prod hz.2 haB'.2)
        rw [heq'] at m1
        exact (Set.disjoint_left.1 hdisj m1) m2
      · -- the same point of one core: the band is injective nearby
        obtain ⟨hij, m, hm⟩ := hcore i j s₁ s₂ heq
        subst hij
        have hm3 : m = 0 ∨ m = 1 ∨ m = -1 := by
          have h1 : |(m : ℝ) * T| ≤ T := by
            rw [← hm, abs_le]
            constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
          have h2 : |(m : ℝ)| ≤ 1 := by
            rw [abs_mul, abs_of_pos hT] at h1
            exact le_of_mul_le_mul_right (by linarith) hT
          have h3 : |m| ≤ 1 := by exact_mod_cast h2
          rcases abs_le.1 h3 with ⟨h4, h5⟩
          omega
        obtain ⟨U₀, hU₀, hinj⟩ := exists_nhds_injOn_of_injective_mfderiv (hG i) (hGinj i s₁)
        obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hU₀
        obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
        have hA' : (fun s : ℝ => s + m * T) ⁻¹' A ∈ 𝓝 s₂ := by
          refine (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds ?_
          have : s₂ + m * T = s₁ := by linarith
          simpa [this] using hA
        refine ⟨A ×ˢ ((fun s : ℝ => s + m * T) ⁻¹' A),
          mem_nhdsWithin_of_mem_nhds (prod_mem_nhds hA hA'), r / 2, by positivity,
          fun z hz hz1 hz2 a a' ha ha' heq' => ?_⟩
        have haB : ∀ w : ℝ, |w| ≤ r / 2 → w ∈ B := fun w hw => hrB (by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
          linarith)
        obtain ⟨w, hw, hGw⟩ := exists_apply_add_int_mul_eq (hper i) hm3 z.2 a'
        have hpair : ((z.1, a) : ℝ × ℝ) = (z.2 + m * T, w) :=
          hinj (hAB (mk_mem_prod hz.1 (haB a ha)))
            (hAB (mk_mem_prod hz.2 (haB w (hw.le.trans ha')))) (heq'.trans hGw.symm)
        have h1 : z.1 = z.2 + m * T := congrArg Prod.fst hpair
        have hm0 : m = 0 := by
          have h2 : |(m : ℝ) * T| < T := by
            rw [abs_lt]
            constructor <;> linarith [hz1.1, hz1.2, hz2.1, hz2.2]
          have h3 : |(m : ℝ)| < 1 := by
            rw [abs_mul, abs_of_pos hT] at h2
            exact lt_of_mul_lt_mul_right (by linarith) hT.le
          have h4 : |m| < 1 := by exact_mod_cast h3
          exact Int.abs_lt_one_iff.1 h4
        subst hm0
        have hz2A : z.2 ∈ A := by
          have := hz.2
          simpa using this
        have hpair' : ((z.1, a) : ℝ × ℝ) = (z.2, a') :=
          hinj (hAB (mk_mem_prod hz.1 (haB a ha))) (hAB (mk_mem_prod hz2A (haB a' ha'))) heq'
        exact ⟨rfl, congrArg Prod.fst hpair', congrArg Prod.snd hpair'⟩
  choose ε₁ hε₁ hI using key1
  choose ε₂ hε₂ hII using key2
  obtain ⟨δ₁, hδ₁, hδ₁i⟩ := NormalBand.exists_pos_forall_le ε₁ hε₁
  obtain ⟨δ₂, hδ₂, hδ₂i⟩ := NormalBand.exists_pos_forall_le (fun q : Fin n × Fin n => ε₂ q.1 q.2)
    (fun q => hε₂ q.1 q.2)
  set ε : ℝ := min δ₁ δ₂ with hε
  have hε0 : 0 < ε := lt_min hδ₁ hδ₂
  have habs : ∀ u ∈ Icc (-1 : ℝ) 1, |0 + ε * u| ≤ ε := fun u hu => by
    rw [zero_add, abs_mul, abs_of_pos hε0]
    exact mul_le_of_le_one_right hε0.le (abs_le.2 hu)
  have hpimm : ∀ i s, ∀ u ∈ Icc (-1 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (thinBand ε G i x)) (s, u)) := by
    intro i s u hu
    refine injective_mfderiv_comp_widthAffine (f := fun x => p (G i x)) (hpG i) 0 hε0.ne' (s, u) ?_
    rw [widthAffine_apply]
    exact (hI i s _ ((habs u hu).trans ((min_le_left _ _).trans (hδ₁i i)))).1
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (thinBand ε G i) := fun i =>
    (hG i).comp (contDiff_widthAffine 0 ε).contMDiff
  refine ⟨ε, hε0, ⟨hsm, fun i => ?_, fun i s u hu => ?_, ?_, fun i s u hu => ?_⟩, hpimm⟩
  · rcases hper i with h | h
    · exact Or.inl fun s u => by rw [thinBand_apply, thinBand_apply, h]
    · exact Or.inr fun s u => by rw [thinBand_apply, thinBand_apply, h, mul_neg]
  · exact injective_mfderiv_of_comp ((hsm i).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (by simp)) (hpimm i s u hu)
  · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ heq
    simp only at hs hu hs' hu' heq
    rw [thinBand_apply, thinBand_apply] at heq
    have hle : ∀ v ∈ Icc (-1 : ℝ) 1, |ε * v| ≤ ε₂ i j := fun v hv => by
      have := habs v hv
      rw [zero_add] at this
      exact this.trans ((min_le_right _ _).trans (hδ₂i (i, j)))
    obtain ⟨hij, hss, huu⟩ := hII i j (s, s') ⟨⟨hs.1, hs.2.le⟩, ⟨hs'.1, hs'.2.le⟩⟩ hs hs'
      (ε * u) (ε * u') (hle u hu) (hle u' hu') heq
    subst hij
    simp only at hss
    subst hss
    rw [mul_left_cancel₀ hε0.ne' huu]
  · rw [thinBand_apply]
    have := habs u hu
    rw [zero_add] at this
    exact (hI i s _ (this.trans ((min_le_left _ _).trans (hδ₁i i)))).2

end Skein
