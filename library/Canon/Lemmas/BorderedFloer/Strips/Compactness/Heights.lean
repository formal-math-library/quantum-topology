/-
The heights of the punctures of late curves settle in the levels.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Coincidences
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitPuncture
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Levels

/-!
# Heights in the levels

Between the levels the tuples of late curves are near crossings, which are away from the
puncture.  So along a subsequence every height of a puncture stays at bounded distance from one
level and converges there, the levels in the order of the heights, and a level meets the
puncture exactly at the limits of its heights.

## Main results

* `BorderedFloer.Strips.IsLevelSystem.exists_height_bound`: no height is between the levels.
* `BorderedFloer.Strips.IsLevelSystem.exists_height_limits`: the limits of the heights.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface} {x y : H.Generator}

variable (H) in
/-- The tuples containing the puncture form a closed set. -/
theorem isClosed_puncture_mem : IsClosed {s : SymmetricProductSpace H.Surface H.genus |
    H.puncture ∈ SymmetricProductSpace.points s} := by
  rw [← isOpen_compl_iff]
  convert SymmetricProductSpace.isOpen_setOf_forall_mem (d := H.genus)
    (isClosed_singleton (x := H.puncture)).isOpen_compl using 1
  ext s
  exact ⟨fun hs a ha e => hs ((mem_singleton_iff.1 e) ▸ ha), fun hs hp => hs _ hp rfl⟩

namespace IsLevelSystem

variable {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G} {m : ℕ}
  {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
  {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
  {c : ℕ → Fin m → ℝ}

/-- The tuples between the levels miss the puncture. -/
theorem puncture_notMem_tuple (h : IsLevelSystem H J M e x y w Q W B c) (j : Fin (m + 1)) :
    H.puncture ∉ SymmetricProductSpace.points (Q j) := fun hp => by
  obtain ⟨-, z, hz⟩ := h.generator j
  exact (z.2.1 ((hz _).1 hp)).1.2 rfl

/-- **No height between the levels.**  Late tuples with the puncture are at bounded distance from
a level. -/
theorem exists_height_bound (h : IsLevelSystem H J M e x y w Q W B c) (he : Continuous e)
    (he' : Function.Injective e) :
    ∃ R : ℝ, ∀ᶠ n in atTop, ∀ s : ℝ,
      H.puncture ∈ SymmetricProductSpace.points (stripForm (w n) (1, s)) →
        ∃ i, |s - c n i| ≤ R := by
  classical
  set C : Set (SymmetricProductSpace H.Surface H.genus) :=
    {a | H.puncture ∈ SymmetricProductSpace.points a}
  have hC : IsCompact (e '' C) := by
    have : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
      rw [← SymmetricProductSpace.mk_surjective.range_eq]
      exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
    exact (isClosed_puncture_mem H).isCompact.image he
  have hpos : ∀ j, ∃ ε > 0, ∀ a ∈ C, ε ≤ dist (e a) (e (Q j)) := fun j => by
    obtain ⟨ε, hε, hd⟩ := Metric.mem_nhds_iff.1 (hC.isClosed.isOpen_compl.mem_nhds
      (show e (Q j) ∈ (e '' C)ᶜ from fun ⟨a, ha, hae⟩ =>
        h.puncture_notMem_tuple j (he' hae ▸ ha)))
    exact ⟨ε, hε, fun a ha => not_lt.1 fun hlt => hd hlt (mem_image_of_mem e ha)⟩
  choose ε hε hsep using hpos
  obtain ⟨R, hR⟩ := h.chain.neck ((Finset.univ.inf' Finset.univ_nonempty ε))
    ((Finset.lt_inf'_iff _).2 fun j _ => hε j)
  refine ⟨R, ?_⟩
  have hsort : ∀ᶠ n in atTop, ∀ i i' : Fin m, i < i' → c n i < c n i' :=
    eventually_all.2 fun i => eventually_all.2 fun i' => eventually_imp_distrib_left.2 fun hii' =>
      ((h.chain.gap i i' hii').eventually (eventually_gt_atTop 0)).mono fun n hn => sub_pos.1 hn
  filter_upwards [hR, hsort] with n hn hs s hp
  by_contra hfar
  simp only [not_exists, not_le] at hfar
  set A : Finset (Fin m) := Finset.univ.filter fun i => c n i < s
  have hAle : A.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hdown : ∀ i : Fin m, (i : ℕ) < A.card ↔ c n i < s := fun i => by
    constructor
    · intro hi
      by_contra hns
      have hsub : A ⊆ Finset.univ.filter fun i' => i' < i := fun i' hi' => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        rcases lt_trichotomy i' i with h1 | h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hi') hns
        · exact absurd ((hs i i' h1).trans hi') hns
      have := Finset.card_le_card hsub
      simp only [Finset.filter_gt_eq_Iio, Fin.card_Iio] at this
      omega
    · intro hlt
      have hsub : (Finset.univ.filter fun i' => i' ≤ i) ⊆ A := fun i' hi' => by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
        rcases hi'.lt_or_eq with h1 | h1
        · exact (hs i' i h1).trans hlt
        · exact h1 ▸ hlt
      have := Finset.card_le_card hsub
      simp only [Finset.filter_ge_eq_Iic, Fin.card_Iic] at this
      omega
  have hd := hn ⟨A.card, Nat.lt_succ_of_le hAle⟩ (1, s) ⟨by simp, trivial⟩ (fun i hi => ?_)
    fun i hi => ?_
  · exact (hsep _ _ hp).not_gt (hd.trans_le (Finset.inf'_le _ (Finset.mem_univ _)))
  · have hi' := (hdown i).1 hi
    have h1 := hfar i
    rw [abs_of_pos (sub_pos.2 hi')] at h1
    show c n i + R ≤ s
    linarith
  · have hi' : ¬ c n i < s := fun h' => absurd ((hdown i).2 h') (not_lt.2 hi)
    have h1 := hfar i
    rw [abs_of_nonpos (sub_nonpos.2 (not_lt.1 hi'))] at h1
    show s ≤ c n i - R
    linarith

/-- **The limits of the heights.**  Along a subsequence each height settles in a level, in order,
and each level meets the puncture exactly at the limits of its heights. -/
theorem exists_height_limits (h : IsLevelSystem H J M e x y w Q W B c) (he : Continuous e)
    (he' : Function.Injective e)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {L : ℕ} {t : ℕ → Fin L → ℝ} (ht : ∀ n, StrictMono (t n))
    (hpt : ∀ n s, H.puncture ∈ SymmetricProductSpace.points (stripForm (w n) (1, s)) ↔
      ∃ l, t n l = s) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (blk : Fin L → Fin m) (τ : Fin L → ℝ), Monotone blk ∧
      (∀ l, Tendsto (fun n => t (ψ n) l - c (ψ n) (blk l)) atTop (𝓝 (τ l))) ∧
      (∀ l l', l ≤ l' → blk l = blk l' → τ l ≤ τ l') ∧
      ∀ i s, H.puncture ∈ SymmetricProductSpace.points (W i (1, s)) ↔
        ∃ l, blk l = i ∧ τ l = s := by
  classical
  obtain ⟨R, hR⟩ := h.exists_height_bound he he'
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hR
  choose g hg using fun (n : ℕ) (l : Fin L) =>
    hn₀ (n₀ + n) (Nat.le_add_right _ _) _ ((hpt _ _).2 ⟨l, rfl⟩)
  obtain ⟨blk, hblk⟩ := Finite.exists_infinite_fiber g
  rw [Set.infinite_coe_iff] at hblk
  obtain ⟨φ, hφ, hφb⟩ := extraction_of_frequently_atTop
    ((Nat.frequently_atTop_iff_infinite (p := fun n => g n = blk)).2 hblk)
  obtain ⟨τ, hτmem, θ, hθ, hθτ⟩ :=
    (isCompact_univ_pi fun _ : Fin L => isCompact_Icc (a := -R) (b := R)).tendsto_subseq
      (x := fun n l => t (n₀ + φ n) l - c (n₀ + φ n) (blk l)) fun n l _ => abs_le.1 (by
        have := hg (φ n) l
        rwa [hφb n] at this)
  set ψ : ℕ → ℕ := fun n => n₀ + φ (θ n)
  have hψ : StrictMono ψ := fun a b hab => Nat.add_lt_add_left (hφ (hθ hab)) n₀
  have hlim : ∀ l, Tendsto (fun n => t (ψ n) l - c (ψ n) (blk l)) atTop (𝓝 (τ l)) := fun l =>
    (tendsto_pi_nhds.1 hθτ l)
  have hmono : Monotone blk := fun l l' hll' => by
    by_contra hlt
    rw [not_le] at hlt
    have h1 := ((h.chain.gap _ _ hlt).comp hψ.tendsto_atTop)
    have h2 : Tendsto (fun n => (t (ψ n) l - c (ψ n) (blk l)) - (t (ψ n) l' - c (ψ n) (blk l')) +
        (c (ψ n) (blk l) - c (ψ n) (blk l'))) atTop atTop :=
      ((hlim l).sub (hlim l')).add_atTop h1
    obtain ⟨n, hn⟩ := (h2.eventually (eventually_gt_atTop 0)).exists
    have := (ht (ψ n)).monotone hll'
    linarith
  refine ⟨ψ, hψ, blk, τ, hmono, hlim, fun l l' hll' he'' => ?_, fun i s => ⟨fun hp => ?_, ?_⟩⟩
  · refine le_of_tendsto_of_tendsto' (hlim l) (hlim l') fun n => ?_
    rw [he'']
    linarith [(ht (ψ n)).monotone hll']
  · by_contra hno
    simp only [not_exists, not_and] at hno
    have hl := (h.limit i).comp hψ
    have hev : ∀ l, ∃ η > 0, ∀ᶠ n in atTop, η ≤ |t (ψ n) l - c (ψ n) i - s| := fun l => by
      by_cases hb : blk l = i
      · refine ⟨|τ l - s| / 2, half_pos (abs_pos.2 (sub_ne_zero.2 (hno l hb))), ?_⟩
        subst hb
        exact ((((hlim l).sub_const s).abs).eventually
          (eventually_ge_nhds (half_lt_self (abs_pos.2 (sub_ne_zero.2 (hno l rfl))))))
      · refine ⟨1, one_pos, ?_⟩
        have hdiv : Tendsto (fun n => |t (ψ n) l - c (ψ n) i - s|) atTop atTop := by
          rcases lt_or_gt_of_ne hb with hlt | hlt
          · refine tendsto_abs_atBot_atTop.comp ?_
            have := ((hlim l).sub_const s).add_atBot
              (tendsto_neg_atTop_atBot.comp ((h.chain.gap _ _ hlt).comp hψ.tendsto_atTop))
            exact this.congr fun n => by simp only [Function.comp_apply]; ring
          · refine tendsto_abs_atTop_atTop.comp ?_
            have := ((hlim l).sub_const s).add_atTop
              ((h.chain.gap _ _ hlt).comp hψ.tendsto_atTop)
            exact this.congr fun n => by simp only [Function.comp_apply]; ring
        exact hdiv.eventually (eventually_ge_atTop 1)
    choose η hη hfar using hev
    obtain ⟨η', hη', hle⟩ : ∃ η' > 0, ∀ l, η' ≤ η l := by
      rcases (Finset.univ : Finset (Fin L)).eq_empty_or_nonempty with he0 | hne
      · exact ⟨1, one_pos, fun l => absurd (Finset.mem_univ l) (he0 ▸ Finset.notMem_empty l)⟩
      · exact ⟨_, (Finset.lt_inf'_iff hne).2 fun l _ => hη l,
          fun l => Finset.inf'_le _ (Finset.mem_univ l)⟩
    refine hl.puncture_notMem_edge hJ hV hpV hη'
      ((eventually_all.2 hfar).mono fun n hn r hr hp' => ?_)
      hp
    rw [stripForm_translate_apply _ _ ⟨by simp, mem_univ _⟩] at hp'
    obtain ⟨l, hl'⟩ := (hpt _ _).1 hp'
    refine absurd ((hle l).trans (hn l)) (not_le.2 ?_)
    simpa [hl'] using hr
  · rintro ⟨l, rfl, rfl⟩
    refine (isClosed_puncture_mem H).mem_of_tendsto (((h.limit (blk l)).comp hψ).tendsto
      (1, τ l) ⟨by simp, mem_univ _⟩ |>.comp (tendsto_id.prodMk (tendsto_nhdsWithin_iff.2
        ⟨(tendsto_const_nhds (x := (1 : ℝ))).prodMk_nhds (hlim l),
          .of_forall fun n => ⟨by simp, mem_univ _⟩⟩))) (.of_forall fun n => ?_)
    show H.puncture ∈ SymmetricProductSpace.points _
    simp only [Function.comp_apply, id_eq]
    rw [stripForm_translate_apply _ _ ⟨by simp, mem_univ _⟩]
    refine (hpt _ _).2 ⟨l, ?_⟩
    simp

end IsLevelSystem

end BorderedFloer.Strips

end
