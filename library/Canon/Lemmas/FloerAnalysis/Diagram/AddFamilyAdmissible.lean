/-
A small wave about one family keeps a multi-diagram admissible.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.AddFamily
import Canon.Lemmas.FloerAnalysis.HS.MultiDataExists
import Canon.Lemmas.FloerAnalysis.ISO.BandJump
import Canon.Lemmas.FloerAnalysis.ISO.BandSplit
import Canon.Lemmas.FloerAnalysis.ISO.MultiSplit
import Canon.Lemmas.FloerAnalysis.SURG.BandScale

/-!
# Admissibility with a small wave

A multi-periodic domain of a multi-diagram and a wave about one of its families is a
multi-periodic domain of the multi-diagram plus chains between the cores and the wave.  When the
wave is thin the first summand is read off at finitely many points that meet every region, so it
vanishes if the domain is nowhere negative and the multi-diagram admissible, and each chain takes
both signs.

## Main results

* `FloerAnalysis.IsBandSystem.continuousOn_bandWeight`: a chain off its ends.
* `FloerAnalysis.MultiDiagram.exists_periodic_add_bandWeight`: the decomposition.
* `FloerAnalysis.MultiDiagram.eventually_isAdmissible_addFamily`: the admissibility.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

/-- **A chain is locally constant** off the core and its graph. -/
theorem IsBandSystem.continuousOn_bandWeight {S ι : Type*} [TopologicalSpace S] [T2Space S]
    {G : ι → ℝ × ℝ → S} (hG : IsBandSystem G) {i : ι} {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Periodic f (2 * π)) (hbd : ∀ θ, f θ ∈ Ioo (-1 : ℝ) 1) :
    ContinuousOn (bandWeight G i f)
      ((range fun θ => G i (θ, 0)) ∪ range fun θ => G i (θ, f θ))ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure]
  by_cases hxi : ∃ p ∈ bandStrip, G i p = x
  · obtain ⟨⟨θ, y⟩, hp, rfl⟩ := hxi
    have h0 : y ≠ 0 := fun e => hx (Or.inl ⟨θ, by subst e; rfl⟩)
    have hne : y ≠ f θ := fun e => hx (Or.inr ⟨θ, by subst e; rfl⟩)
    have hev : ∀ᶠ q in 𝓝 (θ, y), q ∈ bandStrip ∧ (q.2 < f q.1 ↔ y < f θ) ∧ (q.2 < 0 ↔ y < 0) := by
      refine (eventually_mem_set.2 ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp)).and
        (Eventually.and ?_ ?_)
      · rcases hne.lt_or_gt with h | h
        · exact ((continuous_snd.tendsto (θ, y)).eventually_lt
            ((hf.comp continuous_fst).tendsto (θ, y)) h).mono fun q hq => iff_of_true hq h
        · exact (((hf.comp continuous_fst).tendsto (θ, y)).eventually_lt
            (continuous_snd.tendsto (θ, y)) h).mono fun q hq => iff_of_false hq.not_gt h.not_gt
      · rcases h0.lt_or_gt with h | h
        · exact ((continuous_snd.tendsto (θ, y)).eventually_lt_const h).mono
            fun q hq => iff_of_true hq h
        · exact ((continuous_snd.tendsto (θ, y)).eventually_const_lt h).mono
            fun q hq => iff_of_false hq.not_gt h.not_gt
    obtain ⟨O, hO, hOo, hmem⟩ := eventually_nhds_iff.1 hev
    filter_upwards [(hG.isOpen_image i O hOo fun q hq => (hO q hq).1).mem_nhds ⟨_, hmem, rfl⟩]
      with z ⟨q, hq, hz⟩
    obtain ⟨h1, h2, h3⟩ := hO q hq
    rw [← hz, hG.bandWeight_apply hper h1, hG.bandWeight_apply hper hp]
    simp only [graphWeight, h2, h3]
  -- off the band the chain keeps away
  set Z : Set S := (fun u : ℝ × ℝ => G i (u.1, u.2 * f u.1)) '' (Icc 0 (2 * π) ×ˢ Icc (0 : ℝ) 1)
  have hZc : IsClosed Z := ((isCompact_Icc.prod isCompact_Icc).image ((hG.continuous i).comp
    (continuous_fst.prodMk (continuous_snd.mul (hf.comp continuous_fst))))).isClosed
  have hxZ : x ∉ Z := by
    rintro ⟨⟨θ, t⟩, ⟨-, ht⟩, e⟩
    refine hxi ⟨(θ, t * f θ), ⟨mem_univ _, ?_⟩, e⟩
    obtain ⟨b0, b1⟩ := hbd θ
    exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  filter_upwards [hZc.isOpen_compl.mem_nhds hxZ] with z hz
  rw [show bandWeight G i f x = 0 by rw [bandWeight, dif_neg hxi]]
  by_cases hzi : ∃ p ∈ bandStrip, G i p = z
  swap
  · rw [bandWeight, dif_neg hzi]
  obtain ⟨⟨θ, y⟩, hp, rfl⟩ := hzi
  rw [hG.bandWeight_apply hper hp]
  by_contra hne
  have hbetween : (y < f θ ∧ 0 ≤ y) ∨ (f θ ≤ y ∧ y < 0) := by
    simp only [graphWeight] at hne
    split_ifs at hne with h1 h2 h3
    · simp at hne
    · exact Or.inl ⟨h1, not_lt.1 h2⟩
    · exact Or.inr ⟨not_lt.1 h1, h3⟩
    · simp at hne
  have hf0 : f θ ≠ 0 := by rcases hbetween with h | h <;> intro e <;> linarith [h.1, h.2]
  have ht : y / f θ ∈ Icc (0 : ℝ) 1 := by
    rcases hbetween with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨div_nonneg h2 (h2.trans h1.le), (div_le_one (h2.trans_lt h1)).2 h1.le⟩
    · exact ⟨div_nonneg_of_nonpos h2.le (h1.trans h2.le),
        (div_le_one_of_neg (h1.trans_lt h2)).2 h1⟩
  have hP : Periodic (fun s => G i (s, y / f θ * f s)) (2 * π) := fun s => by
    simp only [hper s]
    exact hG.periodic i _ s
  obtain ⟨θ', hθ', e⟩ := hP.exists_mem_Ico₀ Real.two_pi_pos θ
  refine hz ⟨(θ', y / f θ), ⟨Ico_subset_Icc_self hθ', ht⟩, e.symm.trans ?_⟩
  simp only [div_mul_cancel₀ _ hf0]

namespace MultiDiagram

open Isotopy (IsBandFamily wave bandCurve)

variable {n : ℕ} (T : MultiDiagram n) {i₀ : Fin n} {G : Fin T.d → ℝ × ℝ → T.Surface}

/-- **A domain with one more family** is a domain without it plus chains in the bands. -/
theorem exists_periodic_add_bandWeight (hG : IsBandFamily (range T.w) G)
    (hcore : ∀ m s, T.curve i₀ m (Circle.exp s) = G m (s, 0)) {u : ℝ × ℝ}
    (hu : |u.1| + |u.2| < 1) (h : T.IsFurtherFamily (bandCurve G u)) {φ : T.Surface → ℤ}
    (hφ : (T.addFamily h).IsMultiPeriodicDomain φ) :
    ∃ (c : Fin T.d → ℤ) (ψ : T.Surface → ℤ), T.IsMultiPeriodicDomain ψ ∧
      ∀ x ∉ ⋃ i, ⋃ m, range ((T.addFamily h).curve i m),
        φ x = ψ x + ∑ k, c k * bandWeight G k (wave u) x := by
  classical
  have : T2Space T.Surface := T.isOfType.t2Space
  set Q := T.addFamily h
  have hsys : IsBandSystem G := Isotopy.isBandSystem hG.isBand hG.eq_of_apply_eq
  set f : Fin T.d → Unit → ℝ → ℝ := fun _ _ => wave u
  have hbd : ∀ θ, wave u θ ∈ Ioo (-1 : ℝ) 1 := fun θ =>
    abs_lt.1 ((Isotopy.abs_wave_le u θ).trans_lt hu)
  set F : Fin n → Set T.Surface := fun j => circleSet (T.curve j) with hF
  have hFc : ∀ j, IsClosed (F j) := fun j => isClosed_familySet T.isCurveFamily_curve j
  have hcores : (bandGraph G fun _ _ => 0) = F i₀ := iUnion_congr fun m => by
    rw [← Circle.exp_surjective.range_comp (T.curve i₀ m)]
    exact congrArg range (funext fun s => (hcore m s).symm)
  have hgraph : ∀ j : Unit, (bandGraph G fun k => f k j) = circleSet (bandCurve G u) := fun _ =>
    iUnion_congr fun m => (hG.range_bandCurve u m).symm
  set A := ⋃ j ∈ {j | j ≠ i₀}, F j with hA
  have hAc : IsClosed A := (Set.toFinite _).isClosed_biUnion fun j _ => hFc j
  set C : Fin (n + 1) → Set T.Surface := fun i => ⋃ m, range (Q.curve i m)
  have hCc : ∀ i, IsClosed (C i) := fun i => isClosed_familySet Q.isCurveFamily_curve i
  have hClast : C (Fin.last n) = circleSet (bandCurve G u) := by simp [C, Q, circleSet]
  have hCcast : ∀ j : Fin n, C j.castSucc = F j := fun j => by simp [C, Q, F, circleSet]
  have h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → C i ∩ C j ∩ C l = ∅ := fun i j l h1 h2 h3 => by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    obtain ⟨a, ha⟩ := mem_iUnion.1 hx.1.1
    obtain ⟨b, hb⟩ := mem_iUnion.1 hx.1.2
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx.2
    exact (Q.no_triple_point i j l h1 h2 h3 a b c).le ⟨⟨ha, hb⟩, hc⟩
  have hsum := exists_sum_of_forall_isSplit hCc h3 fun i => hφ.isSplit i
  have hsplit : IsGraphSplit G A f φ := fun p => by
    obtain ⟨U, hU, hpU, g, hg, hgs⟩ := hsum p
    refine ⟨U, hU, hpU, fun x => ∑ j ∈ Finset.univ.erase i₀, g j.castSucc x, g i₀.castSucc,
      fun _ => g (Fin.last n), continuousOn_finsetSum _ fun j hj => (hg j.castSucc).mono ?_,
      hcores ▸ hCcast i₀ ▸ hg i₀.castSucc, fun j => hgraph j ▸ hClast ▸ hg (Fin.last n),
      fun x hx hxA hx0 hxj => ?_⟩
    · rw [hCcast]
      exact fun x hx => ⟨hx.1, fun e => hx.2 (mem_biUnion (Finset.ne_of_mem_erase hj) e)⟩
    rw [hgs x hx fun i => ?_, Fin.sum_univ_castSucc,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
    · simp
    cases i using Fin.lastCases with
    | last => rw [hClast, ← hgraph ()]; exact hxj ()
    | cast j =>
      rw [hCcast]
      by_cases hj : j = i₀
      · rw [hj, ← hcores]; exact hx0
      · exact fun e => hxA (mem_biUnion hj e)
  have hclear : ∀ k j, Dense (clearAngles G A f k j) := fun k j => by
    have key : ∀ {Z : Set T.Surface}, Z.Finite → {θ | G k (θ, wave u θ) ∈ Z}.Countable := by
      intro Z hZ
      refine Countable.mono (fun θ hθ => mem_iUnion₂.2 ⟨G k (θ, wave u θ), hθ, rfl⟩)
        (hZ.countable.biUnion (t := fun z _ => {θ | G k (θ, wave u θ) = z}) fun z _ => ?_)
      rcases eq_empty_or_nonempty {θ | G k (θ, wave u θ) = z} with he | ⟨θ₀, hθ₀⟩
      · exact he ▸ countable_empty
      refine (countable_range fun l : ℤ => θ₀ + l * (2 * π)).mono fun θ hθ => ?_
      obtain ⟨-, -, l, hl⟩ := hsys.eq_of_apply_eq k k (θ, wave u θ) (θ₀, wave u θ₀)
        ⟨mem_univ _, hbd θ⟩ ⟨mem_univ _, hbd θ₀⟩
        ((show G k (θ, wave u θ) = z from hθ).trans (show G k (θ₀, wave u θ₀) = z from hθ₀).symm)
      exact ⟨l, by simp only at hl ⊢; linarith⟩
    have hfin : ∀ i, (F i ∩ circleSet (bandCurve G u)).Finite := fun i => by
      rw [← hClast, ← hCcast i]
      exact Q.finite_inter (Fin.castSucc_ne_last i)
    have hmem : ∀ θ, G k (θ, wave u θ) ∈ circleSet (bandCurve G u) := fun θ =>
      hgraph () ▸ mem_iUnion.2 ⟨k, θ, rfl⟩
    refine FloerAnalysis.dense_clearAngles ((key (((Set.toFinite {j | j ≠ i₀}).biUnion fun i _ =>
      hfin i))).mono fun θ hθ => ?_) ((key (hfin i₀)).mono fun θ hθ =>
        show G k (θ, wave u θ) ∈ F i₀ ∩ _ from ⟨hcores ▸ mem_iUnion.2
          ⟨k, θ, by simp [show wave u θ = 0 from hθ]⟩, hmem θ⟩)
      fun l hl => absurd (Subsingleton.elim l j) hl
    obtain ⟨i, hi, hθi⟩ := mem_iUnion₂.1 hθ
    exact mem_biUnion hi ⟨hθi, hmem θ⟩
  have hAd : Dense Aᶜ := T.dense_compl_curves.mono fun x hx hxA => by
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hxA
    exact hx (mem_iUnion.2 ⟨j, hj⟩)
  obtain ⟨c, ψ, hψ, hφψ⟩ := exists_isSplit_sub_bandWeight hsys
    (fun _ _ => (Isotopy.contDiff_wave u).continuous) (fun _ _ => Isotopy.periodic_wave u)
    (fun _ _ => hbd) hAc hAd hsplit hclear
  rw [hcores] at hψ
  have hval : ∀ x ∉ ⋃ i, ⋃ m, range (Q.curve i m),
      φ x = ψ x + ∑ k, c k () * bandWeight G k (wave u) x := fun x hx => by
    have hx' : ∀ i, x ∉ C i := fun i e => hx (mem_iUnion.2 ⟨i, e⟩)
    rw [hφψ x (fun e => ?_) (hcores ▸ hCcast i₀ ▸ hx' i₀.castSucc)
      (fun j => hgraph j ▸ hClast ▸ hx' (Fin.last n))]
    · simp
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 e
    exact hx' j.castSucc ((hCcast j).symm ▸ hj)
  refine ⟨fun k => c k (), ψ, fun i => isPeriodicDomain_of_isSplit (fun p => ?_) fun y hy => ?_,
    hval⟩
  swap
  · obtain ⟨m, rfl⟩ := hy
    have hw : T.w m ∉ ⋃ i, ⋃ m, range (Q.curve i m) := fun e => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 e
      exact Q.w_notMem m i hi
    have h0 := hval _ hw
    rw [(hφ 0).2.1 _ (mem_range_self m), Finset.sum_eq_zero fun k _ => ?_, add_zero] at h0
    · exact h0.symm
    rw [bandWeight, dif_neg, mul_zero]
    rintro ⟨q, hq, e⟩
    exact hG.notMem k q (abs_lt.2 hq.2) ⟨m, e.symm⟩
  show ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ a b : T.Surface → ℤ, ContinuousOn a (U \ F i) ∧
    ContinuousOn b (U \ ⋃ j ∈ {j | j ≠ i}, F j) ∧
      EqOn ψ (a + b) (U \ (F i ∪ ⋃ j ∈ {j | j ≠ i}, F j))
  have hAi : i = i₀ → (⋃ j ∈ {j | j ≠ i}, F j) = A := fun e => e ▸ rfl
  have hall : ∀ x, x ∉ F i → x ∉ (⋃ j ∈ {j | j ≠ i}, F j) → ∀ j, x ∉ F j := fun x h1 h2 j hj => by
    by_cases e : j = i
    · exact h1 (e ▸ hj)
    · exact h2 (mem_biUnion e hj)
  rcases eq_or_ne i i₀ with hi | hi
  · obtain ⟨U, hU, hpU, a, b, ha, hb, hab⟩ := hψ p
    refine ⟨U, hU, hpU, b, a, hi ▸ hb, hAi hi ▸ ha, fun x hx => ?_⟩
    have hx' : x ∈ U \ (A ∪ F i₀) := ⟨hx.1, fun e => e.elim
      (fun e => hx.2 (Or.inr (show x ∈ ⋃ j ∈ {j | j ≠ i}, F j from (hAi hi).symm ▸ e)))
      fun e => hx.2 (Or.inl (hi.symm ▸ e))⟩
    rw [hab x hx', Pi.add_apply]
    exact add_comm _ _
  have hBc : IsClosed (⋃ j ∈ {j | j ≠ i}, F j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hFc j
  have hcont : ContinuousOn ψ (⋃ j, F j)ᶜ := hψ.continuousOn.mono fun x hx e => e.elim
    (fun e => by
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 e
      exact hx (mem_iUnion.2 ⟨j, hj⟩)) fun e => hx (mem_iUnion.2 ⟨i₀, e⟩)
  by_cases hp₁ : p ∈ F i
  swap
  · refine ⟨(F i)ᶜ, (hFc i).isOpen_compl, hp₁, 0, ψ, continuousOn_const, hcont.mono ?_,
      fun x _ => (zero_add _).symm⟩
    exact fun x hx e => let ⟨j, hj⟩ := mem_iUnion.1 e; hall x hx.1 hx.2 j hj
  by_cases hp₂ : p ∈ ⋃ j ∈ {j | j ≠ i}, F j
  swap
  · refine ⟨_, hBc.isOpen_compl, hp₂, ψ, 0, hcont.mono ?_, continuousOn_const,
      fun x _ => (add_zero _).symm⟩
    exact fun x hx e => let ⟨j, hj⟩ := mem_iUnion.1 e; hall x hx.2 hx.1 j hj
  obtain ⟨j, hji, hpj⟩ := mem_iUnion₂.1 hp₂
  -- at a common point with the cores
  by_cases hj : j = i₀
  · obtain ⟨U, hU, hpU, a, b, ha, hb, hab⟩ := hψ p
    set Z := ⋃ l ∈ {l | l ≠ i ∧ l ≠ i₀}, F l
    have hZ : IsClosed Z := (Set.toFinite _).isClosed_biUnion fun l _ => hFc l
    have hpZ : p ∉ Z := fun e => by
      obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 e
      subst hj
      obtain ⟨m, hm⟩ := mem_iUnion.1 hp₁
      obtain ⟨m', hm'⟩ := mem_iUnion.1 hpj
      obtain ⟨m'', hm''⟩ := mem_iUnion.1 hpl
      exact (T.no_triple_point i j l hji.symm hl.2.symm hl.1.symm m m' m'').le
        ⟨⟨hm, hm'⟩, hm''⟩
    refine ⟨U \ Z, hU.sdiff hZ, ⟨hpU, hpZ⟩, a, b, ha.mono ?_, hb.mono ?_, fun x hx => hab x ?_⟩
    · refine fun x hx => ⟨hx.1.1, fun e => ?_⟩
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 e
      by_cases hli : l = i
      · exact hx.2 (hli ▸ hxl)
      · exact hx.1.2 (mem_biUnion (show l ≠ i ∧ l ≠ i₀ from ⟨hli, hl⟩) hxl)
    · exact fun x hx => ⟨hx.1.1, fun e => hx.2 (mem_biUnion hi.symm e)⟩
    · have := hall x (fun e => hx.2 (Or.inl e)) fun e => hx.2 (Or.inr e)
      refine ⟨hx.1.1, fun e => e.elim (fun e => ?_) (this i₀)⟩
      obtain ⟨l, -, hxl⟩ := mem_iUnion₂.1 e
      exact this l hxl
  -- away from the cores and the wave the chains are constant
  obtain ⟨U, hU, hpU, g, hg, hgs⟩ := hsum p
  obtain ⟨m, hm⟩ := mem_iUnion.1 hp₁
  obtain ⟨m', hm'⟩ := mem_iUnion.1 hpj
  set Z := ⋃ l ∈ {l : Fin (n + 1) | l ≠ i.castSucc ∧ l ≠ j.castSucc}, C l
  have hZ : IsClosed Z := (Set.toFinite _).isClosed_biUnion fun l _ => hCc l
  have hpC : p ∈ C i.castSucc ∧ p ∈ C j.castSucc := ⟨(hCcast i).symm ▸ hp₁, (hCcast j).symm ▸ hpj⟩
  have hpZ : p ∉ Z := fun e => by
    obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 e
    exact (h3 i.castSucc j.castSucc l (fun e => hji (Fin.castSucc_injective _ e).symm) hl.2.symm
      hl.1.symm).le ⟨hpC, hpl⟩
  set W : T.Surface → ℤ := fun x => ∑ k, c k () * bandWeight G k (wave u) x
  have hW : ContinuousOn W Zᶜ := continuousOn_finsetSum _ fun k _ => continuousOn_const.mul
    ((hsys.continuousOn_bandWeight (Isotopy.contDiff_wave u).continuous (Isotopy.periodic_wave u)
      hbd).mono fun x hx e => hx (e.elim (fun ⟨s, hs⟩ => mem_biUnion (show
        i₀.castSucc ≠ i.castSucc ∧ i₀.castSucc ≠ j.castSucc from ⟨fun e => hi (Fin.castSucc_injective _ e).symm,
          fun e => hj (Fin.castSucc_injective _ e).symm⟩)
            ((hCcast i₀).symm ▸ hcores ▸ mem_iUnion.2 ⟨k, s, hs⟩))
      fun ⟨s, hs⟩ => mem_biUnion (show Fin.last n ≠ i.castSucc ∧ Fin.last n ≠ j.castSucc from
        ⟨(Fin.castSucc_ne_last _).symm, (Fin.castSucc_ne_last _).symm⟩)
          (hClast.symm ▸ hgraph () ▸ mem_iUnion.2 ⟨k, s, hs⟩)))
  have hij : i.castSucc ≠ j.castSucc := fun e => hji (Fin.castSucc_injective _ e).symm
  refine ⟨U \ Z, hU.sdiff hZ, ⟨hpU, hpZ⟩, fun x => g i.castSucc x,
    fun x => (∑ l ∈ Finset.univ.erase i.castSucc, g l x) - W x, (hg _).mono ?_,
    (continuousOn_finsetSum _ fun l hl => (hg l).mono ?_).sub (hW.mono fun x hx => hx.1.2),
    fun x hx => ?_⟩
  · exact fun x hx => ⟨hx.1.1, by rw [hCcast]; exact hx.2⟩
  · intro x hx
    refine ⟨hx.1.1, fun e => ?_⟩
    by_cases hlj : l = j.castSucc
    · exact hx.2 (mem_biUnion hji (hCcast j ▸ hlj ▸ e))
    · exact hx.1.2 (mem_biUnion (show l ≠ i.castSucc ∧ l ≠ j.castSucc from
        ⟨Finset.ne_of_mem_erase hl, hlj⟩) e)
  have hx' : ∀ l, x ∉ C l := fun l e => by
    by_cases hli : l = i.castSucc
    · exact hx.2 (Or.inl (hCcast i ▸ hli ▸ e))
    by_cases hlj : l = j.castSucc
    · exact hx.2 (Or.inr (mem_biUnion hji (hCcast j ▸ hlj ▸ e)))
    · exact hx.1.2 (mem_biUnion (show l ≠ i.castSucc ∧ l ≠ j.castSucc from ⟨hli, hlj⟩) e)
  have h1 := hval x (mem_iUnion.not.2 (not_exists.2 hx'))
  rw [hgs x hx.1.1 hx', ← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)] at h1
  simp only [Pi.add_apply, W]
  linarith

/-- **A small wave keeps admissibility.** -/
theorem eventually_isAdmissible_addFamily (i₀ : Fin n) (hadm : T.IsAdmissible)
    (hG : IsBandFamily (range T.w) G) (hcore : ∀ m s, T.curve i₀ m (Circle.exp s) = G m (s, 0))
    {φ : ℝ} : ∀ᶠ A in 𝓝[>] (0 : ℝ),
      ∀ h : T.IsFurtherFamily (bandCurve G (A * Real.cos φ, -(A * Real.sin φ))),
        (T.addFamily h).IsAdmissible := by
  classical
  have : T2Space T.Surface := T.isOfType.t2Space
  have hsys : IsBandSystem G := Isotopy.isBandSystem hG.isBand hG.eq_of_apply_eq
  set Y : Set T.Surface := ⋃ i, ⋃ m, range (T.curve i m)
  obtain ⟨B, hBfin, -, hBY, hmeet⟩ := Diag.exists_finite_meets_compl
    (exists_preconnected_cover T) finite_empty (disjoint_bot_left (a := Y))
  -- the test points are off thin bands
  have hthin : ∀ᶠ A in 𝓝 (0 : ℝ), ∀ b ∈ B, ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * π),
      ∀ s ∈ Icc (-1 : ℝ) 1, G k (t, s * A) ≠ b := by
    refine hBfin.eventually_all.2 fun b hb => eventually_all.2 fun k => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun A t => ∀ s ∈ Icc (-1 : ℝ) 1, G k (t, s * A) ≠ b) fun t _ => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun q : ℝ × ℝ => fun s => G k (q.2, s * q.1) ≠ b) fun s _ => ?_
    refine ((hG.isBand k).contMDiff.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.mul (continuous_fst.comp continuous_fst)))).continuousAt.eventually_ne ?_
    show G k (t, s * 0) ≠ b
    rw [mul_zero]
    exact fun e => disjoint_left.1 hBY hb (e ▸ mem_iUnion.2 ⟨i₀, mem_iUnion.2 ⟨k, _, hcore k t⟩⟩)
  filter_upwards [nhdsWithin_le_nhds hthin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with A hA hA1
  set u : ℝ × ℝ := (A * Real.cos φ, -(A * Real.sin φ)) with hudef
  intro h φ' hφ' hne
  have hwv : ∀ t, wave u t = A * Real.sin (t - φ) := fun t => Isotopy.wave_phase _ _ _
  have hlt : ∀ t, |wave u t| ≤ A := fun t => by
    rw [hwv, abs_mul, abs_of_pos hA1.1]
    exact mul_le_of_le_one_right hA1.1.le (Real.abs_sin_le_one _)
  let Q := T.addFamily h
  set X : Set T.Surface := ⋃ i, ⋃ m, range (Q.curve i m)
  have hYX : Y ⊆ X := iUnion_subset fun i =>
    subset_iUnion_of_subset i.castSucc (by simp [Q])
  have hu1 : |u.1| + |u.2| < 1 := by
    simp only [hudef, abs_neg, abs_mul, abs_of_pos hA1.1]
    nlinarith [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ, hA1.1, hA1.2]
  have key : ∀ φ : T.Surface → ℤ, Q.IsMultiPeriodicDomain φ → (∀ p ∉ X, 0 ≤ φ p) →
      ∀ p ∉ X, φ p = 0 := fun g hg hnn => by
    obtain ⟨c, ψ, hψ, hgψ⟩ := T.exists_periodic_add_bandWeight hG hcore hu1 h hg
    have hbX : ∀ b ∈ B, b ∉ X ∧ ∀ k, bandWeight G k (wave u) b = 0 := fun b hb => by
      have hoff : ∀ k θ y, |y| ≤ A → G k (θ, y) ≠ b := fun k θ y hy e => by
        obtain ⟨t, ht, et⟩ := (hsys.periodic k y).exists_mem_Ico₀ Real.two_pi_pos θ
        refine hA b hb k t (Ico_subset_Icc_self ht) (y / A) ?_ ?_
        · rw [mem_Icc, le_div_iff₀ hA1.1, div_le_iff₀ hA1.1]
          constructor <;> linarith [abs_le.1 hy]
        · rw [div_mul_cancel₀ _ hA1.1.ne']
          exact et.symm.trans e
      refine ⟨fun e => ?_, fun k => ?_⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 e
        cases i using Fin.lastCases with
        | last =>
          simp only [Q, Fin.snoc_last, mem_iUnion] at hi
          obtain ⟨m, hm⟩ := hi
          rw [hG.range_bandCurve] at hm
          obtain ⟨t, ht⟩ := hm
          exact hoff m t _ (hlt t) ht
        | cast j =>
          simp only [Q, Fin.snoc_castSucc] at hi
          exact disjoint_left.1 hBY hb (mem_iUnion.2 ⟨j, hi⟩)
      by_cases hk : ∃ q ∈ bandStrip, G k q = b
      swap
      · rw [bandWeight, dif_neg hk]
      obtain ⟨⟨θ, y⟩, hq, e⟩ := hk
      rw [← e, hsys.bandWeight_apply (Isotopy.periodic_wave u) hq]
      have hy : A < |y| := not_le.1 fun hy => hoff k θ y hy e
      obtain ⟨h1, h2⟩ := abs_le.1 (hlt θ)
      simp only [graphWeight]
      rcases lt_abs.1 hy with hy | hy
      · rw [if_neg (not_lt.2 (by linarith)), if_neg (not_lt.2 (by linarith [hA1.1]))]; rfl
      · rw [if_pos (show y < wave u θ by linarith), if_pos (show y < 0 by linarith [hA1.1])]; rfl
    have hY : (univ : Set T.Surface) \ ((⋃ m, range (T.curve i₀ m)) ∪
        ⋃ j ∈ {j | j ≠ i₀}, ⋃ m, range (T.curve j m)) = Yᶜ := by
      rw [← compl_eq_univ_sdiff]
      refine congrArg _ (Subset.antisymm (union_subset (subset_iUnion_of_subset i₀ subset_rfl)
        (iUnion₂_subset fun j _ => subset_iUnion_of_subset j subset_rfl))
        (iUnion_subset fun j => ?_))
      by_cases hj : j = i₀
      · exact hj ▸ subset_union_left
      · exact fun x hx => Or.inr (mem_biUnion hj hx)
    have hψ0 : ∀ p ∉ Y, 0 ≤ ψ p := fun p hp => by
      obtain ⟨b, hb, hbp⟩ := hmeet p hp
      have h0 := hgψ b (hbX b hb).1
      rw [Finset.sum_eq_zero fun k _ => by rw [(hbX b hb).2 k, mul_zero], add_zero] at h0
      rw [← (hψ i₀).1 p (hY.symm ▸ hp) b (hY.symm ▸ hbp), ← h0]
      exact hnn b (hbX b hb).1
    have hψz : ∀ p ∉ Y, ψ p = 0 := fun p hp => by
      by_contra hp0
      obtain ⟨-, q, hq, hq0⟩ := hadm ψ hψ ⟨p, hp, hp0⟩
      exact hq0.not_ge (hψ0 q hq)
    -- each chain takes both signs
    have hck : ∀ (k : Fin T.d) (σ : ℤ) (θ y : ℝ), |y| < 1 → y ≠ 0 → y ≠ wave u θ →
        graphWeight (wave u θ) y = σ → 0 ≤ c k * σ := fun k σ θ y hy hy0 hyw hw => by
      have hev : ∀ᶠ q in 𝓝 (θ, y), q ∈ bandStrip ∧
          graphWeight (wave u q.1) q.2 = σ := by
        refine (eventually_mem_set.2 ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, abs_lt.1 hy⟩)).and ?_
        have hwc := (Isotopy.contDiff_wave u).continuous.comp continuous_fst (X := ℝ × ℝ)
        have h1 : ∀ᶠ q in 𝓝 (θ, y), (q.2 < wave u q.1 ↔ y < wave u θ) := by
          rcases hyw.lt_or_gt with h | h
          · exact ((continuous_snd.tendsto (θ, y)).eventually_lt (hwc.tendsto (θ, y)) h).mono
              fun q hq => iff_of_true hq h
          · exact ((hwc.tendsto (θ, y)).eventually_lt (continuous_snd.tendsto (θ, y)) h).mono
              fun q hq => iff_of_false hq.not_gt h.not_gt
        have h2 : ∀ᶠ q in 𝓝 (θ, y), (q.2 < 0 ↔ y < 0) := by
          rcases hy0.lt_or_gt with h | h
          · exact ((continuous_snd.tendsto (θ, y)).eventually_lt_const h).mono
              fun q hq => iff_of_true hq h
          · exact ((continuous_snd.tendsto (θ, y)).eventually_const_lt h).mono
              fun q hq => iff_of_false hq.not_gt h.not_gt
        filter_upwards [h1, h2] with q e1 e2
        rw [← hw]
        simp only [graphWeight, e1, e2]
      obtain ⟨O, hO, hOo, hmem⟩ := eventually_nhds_iff.1 hev
      obtain ⟨_, ⟨q, hq, rfl⟩, hqX⟩ := Q.dense_compl_curves.inter_open_nonempty _
        (hsys.isOpen_image k O hOo fun q hq => (hO q hq).1) ⟨_, _, hmem, rfl⟩
      have h0 := hnn _ hqX
      rw [hgψ _ hqX, hψz _ fun e => hqX (hYX e), zero_add, Finset.sum_eq_single k
        (fun l _ hl => by rw [hsys.bandWeight_apply_of_ne hl (hO q hq).1, mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk),
        hsys.bandWeight_apply (Isotopy.periodic_wave u) (hO q hq).1, (hO q hq).2] at h0
      exact h0
    have hc : ∀ k, c k = 0 := fun k => by
      have e1 : wave u (φ + π / 2) = A := by rw [hwv]; simp
      have e2 : wave u (φ - π / 2) = -A := by rw [hwv]; simp [show φ - π / 2 - φ = -(π / 2) by ring]
      have hpos : 0 < A / 2 ∧ A / 2 < 1 := ⟨by linarith [hA1.1], by linarith [hA1.2]⟩
      have h1 := hck k 1 (φ + π / 2) (A / 2) (by rw [abs_of_pos hpos.1]; exact hpos.2) hpos.1.ne'
        (by rw [e1]; exact (half_lt_self hA1.1).ne) (by
          rw [e1, graphWeight, if_pos (half_lt_self hA1.1), if_neg hpos.1.not_gt]; rfl)
      have h2 := hck k (-1) (φ - π / 2) (-(A / 2))
        (by rw [abs_neg, abs_of_pos hpos.1]; exact hpos.2) (neg_ne_zero.2 hpos.1.ne')
        (by rw [e2]; exact (neg_lt_neg (half_lt_self hA1.1)).ne') (by
          rw [e2, graphWeight, if_neg (neg_lt_neg (half_lt_self hA1.1)).not_gt,
            if_pos (neg_neg_of_pos hpos.1)]; rfl)
      omega
    intro p hp
    rw [hgψ p hp, hψz p fun e => hp (hYX e)]
    simp [hc]
  constructor
  · by_contra hneg
    push Not at hneg
    obtain ⟨p, hp, hp0⟩ := hne
    exact hp0 (neg_eq_zero.1 (key _ hφ'.neg (fun q hq => neg_nonneg.2 (hneg q hq)) p hp))
  · by_contra hneg
    push Not at hneg
    obtain ⟨p, hp, hp0⟩ := hne
    exact hp0 (key _ hφ' hneg p hp)

end MultiDiagram

end FloerAnalysis

end
