import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Collar.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.EmbeddedEdge
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Region
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Curves that cobound a topological annulus are ambient isotopic

A closed annulus between two disjoint smooth curves of a surface extends, by halves of bands
about the curves, to an embedded open annulus: an embedded open annulus has open image, so the
band on either side of a boundary circle cannot lie in the closed annulus.  A shift along the
open annulus, damped at infinity, carries one curve onto the other.

## Main results

* `Canon.SimpleDiagram.ambientIsotopic_of_coboundAnnulus`
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- The open annulus has plane charts. -/
theorem hasPlaneCharts_circleProdReal : HasPlaneCharts (Circle × ℝ) := fun x =>
  have : Nonempty (Circle × ℝ) := ⟨x⟩
  ⟨((isOpen_compl_singleton (x := (0 : ℂ))).isOpenEmbedding_subtypeVal.comp
    circleProdRealHomeomorph.isOpenEmbedding).toOpenPartialHomeomorph, mem_univ x⟩

/-- A continuous injective map of the open annulus into a space with plane charts is open. -/
theorem isOpenEmbedding_of_injective_annulus {Y : Type*} [TopologicalSpace Y]
    (hY : HasPlaneCharts Y) {j : Circle × ℝ → Y} (hj : Continuous j) (hi : Injective j) :
    IsOpenEmbedding j :=
  .of_continuous_injective_isOpenMap hj hi fun _ hU =>
    isOpen_image_of_planeCharts hasPlaneCharts_circleProdReal hY hU hj.continuousOn hi.injOn

namespace IsAnnularBand

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- One side of a band about a boundary circle of an embedded closed annulus, the band missing
the other circle, misses the annulus. -/
theorem exists_side_disjoint_annulus {b : Circle × ℝ → F} (hb : IsOpenEmbedding b)
    {f : Circle × I → F} (hf : IsEmbedding f) (h0 : f '' {p | p.2 = 0} = b '' {q | q.2 = 0})
    (h1 : Disjoint (Set.range b) (f '' {p | p.2 = 1})) :
    ∃ c : Bool, ∀ q : Circle × ℝ, q.2 ≠ 0 → (0 < q.2 ↔ c = true) → b q ∉ Set.range f := by
  classical
  -- a side that meets the annulus lies in it
  have hlevel : ∀ (p : Circle × I) (q : Circle × ℝ), q.2 ≠ 0 → f p = b q →
      p.2 ≠ 0 ∧ p.2 ≠ 1 := fun p q hq he => by
    refine ⟨fun h => ?_, fun h => disjoint_left.1 h1 ⟨q, rfl⟩ (he ▸ mem_image_of_mem f h)⟩
    obtain ⟨q', hq', he'⟩ := h0.le (mem_image_of_mem f (show p ∈ {p | p.2 = 0} from h))
    exact hq (hb.injective (he'.trans he) ▸ hq')
  have hY : HasPlaneCharts F := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      ⟨mem_chart_source _ x, trivial⟩⟩
  let P : Set F := f '' {p | p.2 ≠ 0 ∧ p.2 ≠ 1}
  -- the interior of the annulus is open
  let fint : Circle × ℝ → F := fun z => f (z.1, ⟨Real.sigmoid z.2,
    Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩)
  have hfint : Continuous fint := hf.continuous.comp (by fun_prop)
  have hinti : Injective fint := fun a c h => by
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hf.injective h)
    exact Prod.ext h2 (Real.sigmoid_strictMono.injective (congrArg Subtype.val h3))
  have hrange : Set.range fint = P := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨fun h => (Real.sigmoid_pos z.2).ne' (congrArg Subtype.val h),
        fun h => (Real.sigmoid_lt_one z.2).ne (congrArg Subtype.val h)⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨ht0, ht1⟩, rfl⟩
      obtain ⟨s, hs⟩ : ∃ s, Real.sigmoid s = (t : ℝ) := by
        have : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm),
            lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)⟩
        rwa [← Real.range_sigmoid] at this
      exact ⟨(u, s), congrArg f (Prod.ext rfl (Subtype.ext hs))⟩
  have hP : IsOpen P := hrange ▸ (isOpenEmbedding_of_injective_annulus hY hfint hinti).isOpen_range
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  by_contra hno
  simp only [not_exists, not_forall, not_not] at hno
  -- both sides lie in the annulus
  have hin : ∀ q : Circle × ℝ, b q ∈ Set.range f := by
    have hside : ∀ (c : Bool) (q : Circle × ℝ), q.2 ≠ 0 → (0 < q.2 ↔ c = true) →
        b q ∈ Set.range f := by
      intro c q hq hqc
      set S : Set (Circle × ℝ) := univ ×ˢ (bif c then Ioi 0 else Iio 0)
      have hmem : ∀ {z : Circle × ℝ}, z.2 ≠ 0 → (0 < z.2 ↔ c = true) → z ∈ S := fun {z} hz hzc => by
        refine ⟨trivial, ?_⟩
        cases c
        · exact lt_of_le_of_ne (not_lt.1 fun h => by simpa using hzc.1 h) hz
        · exact hzc.2 rfl
      have hS : IsPreconnected S := isPreconnected_univ.prod
        (by cases c <;> [exact isPreconnected_Iio; exact isPreconnected_Ioi])
      have hS0 : ∀ z ∈ S, z.2 ≠ 0 := fun z hz => by
        cases c
        · exact (show z.2 < 0 from hz.2).ne
        · exact (show 0 < z.2 from hz.2).ne'
      obtain ⟨z, hz, hzc, hzf⟩ := hno c
      by_contra hqf
      obtain ⟨y, ⟨w, hw, rfl⟩, hyP, hyc⟩ := (hS.image b hb.continuous.continuousOn) P
        (Set.range f)ᶜ hP (isCompact_range hf.continuous).isClosed.isOpen_compl (fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          by_cases h : b w ∈ Set.range f
          · obtain ⟨p, hp⟩ := h
            exact .inl ⟨p, hlevel p w (hS0 w hw) hp, hp⟩
          · exact .inr h)
        (by
          obtain ⟨p, hp⟩ := hzf
          exact ⟨_, mem_image_of_mem b (hmem hz hzc), p, hlevel p z hz hp, hp⟩)
        ⟨_, mem_image_of_mem b (hmem hq hqc), hqf⟩
      exact hyc (image_subset_range _ _ hyP)
    intro q
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact hside false q h.ne (by simp [h.not_gt])
    · obtain ⟨p, -, hp⟩ := h0.ge ⟨q, h, rfl⟩
      exact ⟨p, hp⟩
    · exact hside true q h.ne' (by simp [h])
  -- then the annulus contains an open set about a point of its edge
  choose p hp using hin
  let j : Circle × ℝ → Circle × ℝ := fun q => ((p q).1, ((p q).2 : ℝ))
  have hpc : Continuous p := hf.continuous_iff.2 (by
    simpa only [comp_def, hp] using hb.continuous)
  have hji : Injective j := fun a c h => by
    obtain ⟨ha, hc⟩ := Prod.ext_iff.1 h
    refine hb.injective ?_
    rw [← hp a, ← hp c, show p a = p c from Prod.ext ha (Subtype.ext hc)]
  have hopen := (isOpenEmbedding_of_injective_annulus hasPlaneCharts_circleProdReal
    (j := j) (by fun_prop) hji).isOpen_range
  obtain ⟨q, hq, he⟩ := h0.le (mem_image_of_mem f (show ((1 : Circle), (0 : I)) ∈ {p | p.2 = 0}
    from rfl))
  have hpq : p q = (1, 0) := hf.injective ((hp q).trans he)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (hopen.preimage ((continuous_const (y := (1 : Circle))).prodMk continuous_id)) 0
    ⟨q, by simp [j, hpq]⟩
  obtain ⟨w, hw⟩ := hball (show -(ε / 2) ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε)]; linarith)
  have : ((p w).2 : ℝ) = -(ε / 2) := congrArg Prod.snd hw
  linarith [(p w).2.2.1]

end IsAnnularBand

namespace SimpleDiagram

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [CompactSpace F] [T2Space F] [IsManifold (𝓡 2) ∞ F]

omit [CompactSpace F] in
/-- **Two curves of a simple diagram that cobound an annulus are ambient isotopic.** -/
theorem ambientIsotopic_of_coboundAnnulus (P : SimpleDiagram (𝓡 2) F)
    (o : ManifoldOrientation (𝓡 2) F) {i j : Fin P.numComponents} (hij : i ≠ j)
    (h : (P.component i).CoboundAnnulus (P.component j)) :
    Knot.AmbientIsotopic (P.component i).range (P.component j).range := by
  obtain ⟨e, he, hed⟩ := P.exists_bands o
  choose β hβ hβe using fun k => (he k).1.exists_isOpenEmbedding_circle
  have hβr : ∀ k, Set.range (β k) ⊆ Set.range (e k) := fun k => by
    rintro _ ⟨⟨u, s⟩, rfl⟩
    exact ⟨(Complex.arg (u : ℂ) / (2 * Real.pi), s), by
      rw [← hβe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
  have hcore : ∀ k, β k '' {q | q.2 = 0} = (P.component k).range := fun k => by
    ext y
    constructor
    · rintro ⟨⟨u, s⟩, rfl : s = 0, rfl⟩
      exact ⟨Complex.arg (u : ℂ) / (2 * Real.pi), by
        rw [← (he k).2, ← hβe, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(_, 0), rfl, (hβe k t 0).trans ((he k).2 t)⟩
  obtain ⟨f, hf, hf0, hf1⟩ := h
  have hcompl : ∀ {k l}, k ≠ l → Disjoint (Set.range (β k))
      (P.component l).range := fun {k l} hkl =>
    disjoint_left.2 fun y hy ⟨t, ht⟩ =>
      disjoint_left.1 (hed hkl) (hβr k hy) ⟨(t, 0), ((he l).2 t).trans ht⟩
  obtain ⟨c₀, hc₀⟩ := IsAnnularBand.exists_side_disjoint_annulus (hβ i) hf
    (hf0.trans (hcore i).symm) (hf1 ▸ hcompl hij)
  let fr : Circle × I → F := fun p => f (p.1, unitInterval.symm p.2)
  have hfr : IsEmbedding fr := hf.comp ((Homeomorph.refl Circle).prodCongr
    ⟨⟨unitInterval.symm, unitInterval.symm, unitInterval.symm_symm, unitInterval.symm_symm⟩,
      unitInterval.continuous_symm, unitInterval.continuous_symm⟩).isEmbedding
  have hfre : ∀ s : I, fr '' {p | p.2 = s} = f '' {p | p.2 = unitInterval.symm s} := fun s => by
    ext y
    constructor
    · rintro ⟨p, rfl : p.2 = s, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨u, t⟩, rfl : t = _, rfl⟩
      exact ⟨(u, s), rfl, by simp [fr]⟩
  obtain ⟨c₁, hc₁⟩ := IsAnnularBand.exists_side_disjoint_annulus (hβ j) hfr
    (by rw [hfre, unitInterval.symm_zero, hf1, hcore])
    (by rw [hfre, unitInterval.symm_one, hf0]; exact hcompl hij.symm)
  -- the parameters of the two boundary circles read in the bands
  have hparam : ∀ (k : Fin P.numComponents) (s : I), f '' {p | p.2 = s} = (P.component k).range →
      ∃ θ : C(Circle, Circle), Injective θ ∧ ∀ z, β k (θ z, 0) = f (z, s) := by
    intro k s hs
    have hmem : ∀ z, ∃ u, β k (u, (0 : ℝ)) = f (z, s) := fun z => by
      obtain ⟨⟨u, t⟩, rfl : t = 0, hu⟩ :=
        ((hcore k).trans hs.symm).ge (mem_image_of_mem f (show (z, s) ∈ {p | p.2 = s} from rfl))
      exact ⟨u, hu⟩
    choose θ hθ using hmem
    refine ⟨⟨θ, ((hβ k).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).continuous_iff.2 ?_⟩,
      fun a c hac => ?_, hθ⟩
    · simpa only [comp_def, hθ] using hf.continuous.comp (Continuous.prodMk_left s)
    · exact congrArg Prod.fst (hf.injective ((hθ a).symm.trans
        ((congrArg (fun u => β k (u, (0 : ℝ))) hac).trans (hθ c))))
  obtain ⟨θ₀, hθ₀i, hθ₀⟩ := hparam i 0 hf0
  obtain ⟨θ₁, hθ₁i, hθ₁⟩ := hparam j 1 hf1
  -- the open annulus
  let s₀ : ℝ := bif c₀ then -1 else 1
  let s₁ : ℝ := bif c₁ then 1 else -1
  let J : Circle × ℝ → F := fun q =>
    if q.2 ≤ 0 then β i (θ₀ q.1, s₀ * q.2) else
      if q.2 ≤ 1 then f (q.1, projIcc 0 1 zero_le_one q.2) else β j (θ₁ q.1, s₁ * (q.2 - 1))
  have hJc : Continuous J := by
    refine Continuous.if_le ((hβ i).continuous.comp (by fun_prop))
      (Continuous.if_le (hf.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc.comp continuous_snd))) ((hβ j).continuous.comp (by fun_prop))
        continuous_snd continuous_const fun q hq => ?_)
      continuous_snd continuous_const fun q hq => ?_
    · simp only [hq, sub_self, mul_zero, projIcc_right, hθ₁]
      rfl
    · simp only [hq, mul_zero, hθ₀, zero_le_one, if_true, projIcc_left]
      rfl
  have hout₀ : ∀ q : Circle × ℝ, q.2 < 0 → β i (θ₀ q.1, s₀ * q.2) ∉ Set.range f := fun q hq => by
    refine hc₀ _ (mul_ne_zero (by cases c₀ <;> simp [s₀]) hq.ne) ?_
    cases c₀ <;> simp [s₀] <;> linarith
  have hout₁ : ∀ q : Circle × ℝ, 1 < q.2 → β j (θ₁ q.1, s₁ * (q.2 - 1)) ∉ Set.range f := by
    intro q hq
    have h := hc₁ (θ₁ q.1, s₁ * (q.2 - 1))
      (mul_ne_zero (by cases c₁ <;> simp [s₁]) (by linarith : q.2 - 1 ≠ 0))
      (by cases c₁ <;> simp [s₁] <;> linarith)
    exact fun ⟨p, hp⟩ => h ⟨(p.1, unitInterval.symm p.2), by simpa [fr] using hp⟩
  have hbands : ∀ a c, β i a ≠ β j c := fun a c h =>
    disjoint_left.1 (hed hij) (hβr i ⟨a, rfl⟩) (hβr j ⟨c, h.symm⟩)
  have hJi : Injective J := by
    intro a c h
    have hcase : ∀ q : Circle × ℝ, (q.2 < 0 ∧ J q = β i (θ₀ q.1, s₀ * q.2)) ∨
        (q.2 ∈ Icc (0 : ℝ) 1 ∧ J q = f (q.1, projIcc 0 1 zero_le_one q.2)) ∨
        (1 < q.2 ∧ J q = β j (θ₁ q.1, s₁ * (q.2 - 1))) := by
      intro q
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact .inl ⟨h, if_pos h.le⟩
      · refine .inr (.inl ⟨⟨h.ge, h.trans_le zero_le_one⟩, ?_⟩)
        simp [J, h, hθ₀]
      · rcases le_or_gt q.2 1 with h1 | h1
        · exact .inr (.inl ⟨⟨h.le, h1⟩, by simp [J, h.not_ge, h1]⟩)
        · exact .inr (.inr ⟨h1, by simp [J, h.not_ge, h1.not_ge]⟩)
    rcases hcase a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ea⟩ <;>
      rcases hcase c with ⟨hc, ec⟩ | ⟨hc, ec⟩ | ⟨hc, ec⟩ <;> rw [ea, ec] at h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hβ i).injective h)
      exact Prod.ext (hθ₀i h1) (mul_left_cancel₀ (by cases c₀ <;> simp [s₀]) h2)
    · exact absurd ⟨_, h.symm⟩ (hout₀ a ha)
    · exact absurd h (hbands _ _)
    · exact absurd ⟨_, h⟩ (hout₀ c hc)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.injective h)
      refine Prod.ext h1 ?_
      simpa [projIcc_of_mem zero_le_one ha, projIcc_of_mem zero_le_one hc] using h2
    · exact absurd ⟨_, h⟩ (hout₁ c hc)
    · exact absurd h.symm (hbands _ _)
    · exact absurd ⟨_, h.symm⟩ (hout₁ a ha)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hβ j).injective h)
      exact Prod.ext (hθ₁i h1)
        (sub_left_inj.1 (mul_left_cancel₀ (by cases c₁ <;> simp [s₁]) h2))
  have hY : HasPlaneCharts F := fun x =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      ⟨mem_chart_source _ x, trivial⟩⟩
  -- the damped shift
  let m : ℝ → ℝ := fun s => max 0 (1 - |s| / 3)
  let S : I × (Circle × ℝ) → I × (Circle × ℝ) := fun p =>
    (p.1, p.2.1, p.2.2 + (p.1 : ℝ) * m p.2.2)
  have hm : ∀ a c : ℝ, |m a - m c| ≤ |a - c| / 3 := fun a c => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le
        (by simp only [sub_self, abs_zero]; positivity) ?_)
    rw [show (1 - |a| / 3) - (1 - |c| / 3) = (|c| - |a|) / 3 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm a c]
    exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub c a) (by norm_num)
  have hSb : Bijective S := by
    have hmono : ∀ t : I, StrictMono fun s : ℝ => s + (t : ℝ) * m s := fun t a c hac => by
      have h1 := abs_le.1 (hm a c)
      have h2 := t.2.1
      have h3 := t.2.2
      rw [abs_of_neg (sub_neg.2 hac)] at h1
      show a + (t : ℝ) * m a < c + (t : ℝ) * m c
      rcases le_total (m a) (m c) with hle | hle <;> nlinarith
    refine ⟨fun a c h => ?_, fun c => ?_⟩
    · simp only [S, Prod.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h1] at h3
      exact Prod.ext h1 (Prod.ext h2 ((hmono c.1).injective h3))
    · obtain ⟨t, u, s⟩ := c
      have hbound : ∀ r, 0 ≤ (t : ℝ) * m r ∧ (t : ℝ) * m r ≤ 1 := fun r =>
        ⟨mul_nonneg t.2.1 (le_max_left _ _), mul_le_one₀ t.2.2 (le_max_left _ _)
          (max_le zero_le_one (by linarith [abs_nonneg r]))⟩
      obtain ⟨r, -, hr⟩ := intermediate_value_Icc (show s - 2 ≤ s + 1 by linarith)
        (f := fun r => r + (t : ℝ) * m r) (by fun_prop)
        (show s ∈ Icc (s - 2 + (t : ℝ) * m (s - 2)) (s + 1 + (t : ℝ) * m (s + 1)) from
          ⟨by linarith [(hbound (s - 2)).2], by linarith [(hbound (s + 1)).1]⟩)
      exact ⟨(t, u, r), Prod.ext rfl (Prod.ext rfl hr)⟩
  have hK : IsCompact ((univ : Set Circle) ×ˢ closedBall (0 : ℝ) 3) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hfix : ∀ (t : I), ∀ q ∉ (univ : Set Circle) ×ˢ closedBall (0 : ℝ) 3,
      S (t, q) = (t, q) := fun t q hq => by
    have h3 : 3 < |q.2| := not_le.1 fun h => hq ⟨trivial, mem_closedBall_zero_iff.2 h⟩
    simp [S, m, max_eq_left (by linarith : 1 - |q.2| / 3 ≤ 0)]
  obtain ⟨G, hG⟩ := exists_homeomorph_of_eqOn_compl (by fun_prop : Continuous S) hSb
    (isCompact_univ.prod hK) (fun p hp => hfix p.1 p.2 fun h => hp ⟨trivial, h⟩)
  have key := areAmbientIsotopic_of_supported (isOpenEmbedding_of_injective_annulus hY hJc hJi) G
    (fun p => by rw [hG]) (fun q => by rw [hG]; simp [S]) hK
    (fun t q hq => by rw [hG]; exact hfix t q hq) {q | q.2 = 0}
  have e0 : J '' {q | q.2 = 0} = (P.component i).range := by
    rw [← hf0]
    ext y
    constructor
    · rintro ⟨⟨u, s⟩, rfl : s = 0, rfl⟩
      exact ⟨(u, 0), rfl, by simp [J, hθ₀]⟩
    · rintro ⟨⟨u, s⟩, rfl : s = 0, rfl⟩
      exact ⟨(u, 0), rfl, by simp [J, hθ₀]⟩
  have e1 : J '' ((fun x => (G (1, x)).2) '' {q | q.2 = 0}) = (P.component j).range := by
    rw [← hf1, image_image]
    have hval : ∀ u, J (G (1, (u, (0 : ℝ)))).2 = f (u, 1) := fun u => by
      rw [hG]
      simp [S, m, J, projIcc_right]
    ext y
    constructor
    · rintro ⟨⟨u, s⟩, rfl : s = 0, rfl⟩
      exact ⟨(u, 1), rfl, (hval u).symm⟩
    · rintro ⟨⟨u, s⟩, rfl : s = 1, rfl⟩
      exact ⟨(u, 0), rfl, hval u⟩
  rw [e0, e1] at key
  exact key.ambientIsotopic

end SimpleDiagram

end Canon

end
