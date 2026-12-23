/-
Coordinates on what is added when an interval grows on one side.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue

/-!
# The coordinate of a growing interval

Let `A ⊆ B` be relatively open intervals of the interval `J`, with everything that `B` adds on
one side of `A` and inside an open part `Ω` of `J`.  Then an open interval in `Ω` around what is
added has a coordinate in which `A` is the negative half-line and the rays are closed in `B`.

## Main result

* `FactorizationHomology.IntervalOp.exists_stepCoordinate`
-/

open Set Topology

namespace FactorizationHomology.IntervalOp

variable {J A B Ω : Set ℝ}

/-- The coordinate when the interval grows upwards. -/
private theorem exists_stepCoordinate_above (hJ : J.OrdConnected)
    (hAJ : ∃ O, IsOpen O ∧ A = O ∩ J) (hBJ : ∃ O, IsOpen O ∧ B = O ∩ J)
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hne : A.Nonempty) (hAB : A ⊆ B)
    (hΩ : IsOpen Ω) (hΩJ : Ω ⊆ J) (hBA : B \ A ⊆ Ω) (hstep : (B \ A).Nonempty)
    (hside : ∀ x ∈ B \ A, ∀ a ∈ A, a ≤ x) :
    ∃ σ : ℝ → ℝ, IsOpenEmbedding σ ∧ range σ ⊆ Ω ∩ B ∧ B ⊆ A ∪ range σ ∧
      σ ⁻¹' A = Iio 0 ∧ ∀ v < 0, ∃ C : Set ℝ, IsClosed C ∧ C ∩ B = σ '' Ici v := by
  obtain ⟨OA, hOA, hAO⟩ := hAJ
  obtain ⟨OB, hOB, hBO⟩ := hBJ
  obtain ⟨x₀, hx₀⟩ := hstep
  set d := sSup A
  have hbdd : BddAbove A := ⟨x₀, fun a ha => hside x₀ hx₀ a ha⟩
  have hAd : ∀ a ∈ A, a ≤ d := fun a ha => le_csSup hbdd ha
  have hdx : ∀ x ∈ B \ A, d ≤ x := fun x hx => csSup_le hne (hside x hx)
  have hdB : d ∈ B := hB.out (hAB hne.some_mem) hx₀.1
    ⟨hAd _ hne.some_mem, hdx x₀ hx₀⟩
  have hdA : d ∉ A := fun h => by
    have hlt : d < x₀ := lt_of_le_of_ne (hdx x₀ hx₀) fun e => hx₀.2 (e ▸ h)
    obtain ⟨l, hl, hsub⟩ := exists_Ico_subset_of_mem_nhds'
      (hOA.mem_nhds (hAO ▸ h : d ∈ OA ∩ J).1) hlt
    have hy : (d + l) / 2 ∈ A := hAO.ge ⟨hsub ⟨by linarith [hl.1], by linarith [hl.1]⟩,
      hJ.out (hAO.le h).2 (hBO.le hx₀.1).2 ⟨by linarith [hl.1], by linarith [hl.1, hl.2]⟩⟩
    linarith [hAd _ hy, hl.1]
  have hdΩ : d ∈ Ω := hBA ⟨hdB, hdA⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ d hdΩ
  obtain ⟨e, he, hde⟩ := exists_lt_of_lt_csSup hne (show d - ε < sSup A by linarith)
  have hed : e < d := lt_of_le_of_ne (hAd e he) fun h => hdA (h ▸ he)
  have hlt : ∀ x, e < x → x < d → x ∈ A := fun x hx hx' => by
    obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup hne hx'
    exact hA.out he ha ⟨hx.le, hxa.le⟩
  have hnot : ∀ x, d ≤ x → x ∉ A := fun x hx hxA =>
    hdA ((le_antisymm (hAd x hxA) hx) ▸ hxA)
  set R := B ∩ Ioi e
  have hRΩ : R ⊆ Ω := fun x hx => by
    rcases lt_or_ge x d with h | h
    · refine hεΩ ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [show e < x from hx.2], by linarith⟩
    · exact hBA ⟨hx.1, hnot x h⟩
  have hR : IsOpen R := by
    have : R = OB ∩ Ω ∩ Ioi e := Subset.antisymm
      (fun x hx => ⟨⟨(hBO.le hx.1).1, hRΩ hx⟩, hx.2⟩)
      fun x hx => ⟨hBO.ge ⟨hx.1.1, hΩJ hx.1.2⟩, hx.2⟩
    exact this ▸ (hOB.inter hΩ).inter isOpen_Ioi
  obtain ⟨h⟩ := nonempty_homeomorph_real_of_ordConnected hR (hB.inter ordConnected_Ioi)
    ⟨d, hdB, hed⟩
  obtain ⟨σ, hσ, hσm, hσ0⟩ : ∃ σ : ℝ ≃ₜ R, Continuous (fun t => (σ t : ℝ)) ∧
      StrictMono (fun t => (σ t : ℝ)) ∧ (σ 0 : ℝ) = d := by
    have hd : d ∈ R := ⟨hdB, hed⟩
    let c := h ⟨d, hd⟩
    have hc : (h.symm c : ℝ) = d := congrArg Subtype.val (h.symm_apply_apply _)
    have hcont : Continuous fun t => (h.symm t : ℝ) :=
      continuous_subtype_val.comp h.symm.continuous
    rcases hcont.strictMono_of_inj (Subtype.val_injective.comp h.symm.injective) with hm | hm
    · exact ⟨(Homeomorph.addRight c).trans h.symm, hcont.comp (continuous_id.add continuous_const),
        hm.comp (fun _ _ h => by simpa using h), by simpa using hc⟩
    · exact ⟨((Homeomorph.neg ℝ).trans (Homeomorph.addRight c)).trans h.symm,
        hcont.comp (continuous_neg.add continuous_const),
        hm.comp (fun a b (h : a < b) => show -b + c < -a + c by linarith), by simpa using hc⟩
  have hrange : range (fun t => (σ t : ℝ)) = R := by
    rw [show (fun t => (σ t : ℝ)) = Subtype.val ∘ σ from rfl, σ.surjective.range_comp,
      Subtype.range_coe]
  refine ⟨fun t => (σ t : ℝ), hR.isOpenEmbedding_subtypeVal.comp σ.isOpenEmbedding, ?_, ?_, ?_,
    fun v hv => ⟨Ici (σ v : ℝ), isClosed_Ici, ?_⟩⟩
  · rw [hrange]
    exact fun x hx => ⟨hRΩ hx, hx.1⟩
  · rw [hrange]
    intro x hx
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hn.2 ⟨hx, hed.trans_le (hdx x ⟨hx, hn.1⟩)⟩
  · ext t
    constructor
    · intro ht
      by_contra hn
      exact hnot _ (hσ0 ▸ hσm.monotone (not_lt.1 hn)) ht
    · intro ht
      exact hlt _ (σ t).2.2 (hσ0 ▸ hσm ht)
  · ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have hxR : x ∈ range fun t => (σ t : ℝ) :=
        hrange.ge ⟨hxB, lt_of_lt_of_le (show e < (σ v : ℝ) from (σ v).2.2) hx⟩
      obtain ⟨t, rfl⟩ := hxR
      exact ⟨t, hσm.le_iff_le.1 hx, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hσm.monotone ht, (σ t).2.1⟩

/-- An interval that grows on one side has a coordinate around what is added. -/
theorem exists_stepCoordinate (hJ : J.OrdConnected)
    (hAJ : ∃ O, IsOpen O ∧ A = O ∩ J) (hBJ : ∃ O, IsOpen O ∧ B = O ∩ J)
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hne : A.Nonempty) (hAB : A ⊆ B)
    (hΩ : IsOpen Ω) (hΩJ : Ω ⊆ J) (hBA : B \ A ⊆ Ω) (hstep : (B \ A).Nonempty)
    (hside : (∀ x ∈ B \ A, ∀ a ∈ A, a ≤ x) ∨ ∀ x ∈ B \ A, ∀ a ∈ A, x ≤ a) :
    ∃ σ : ℝ → ℝ, IsOpenEmbedding σ ∧ range σ ⊆ Ω ∩ B ∧ B ⊆ A ∪ range σ ∧
      σ ⁻¹' A = Iio 0 ∧ ∀ v < 0, ∃ C : Set ℝ, IsClosed C ∧ C ∩ B = σ '' Ici v := by
  rcases hside with h | h
  · exact exists_stepCoordinate_above hJ hAJ hBJ hA hB hne hAB hΩ hΩJ hBA hstep h
  let N : ℝ ≃ₜ ℝ := Homeomorph.neg ℝ
  have hop : ∀ {S : Set ℝ}, (∃ O, IsOpen O ∧ S = O ∩ J) →
      ∃ O, IsOpen O ∧ N ⁻¹' S = O ∩ N ⁻¹' J := fun ⟨O, hO, e⟩ =>
    ⟨N ⁻¹' O, hO.preimage N.continuous, e ▸ preimage_inter⟩
  have hord : ∀ {S : Set ℝ}, S.OrdConnected → (N ⁻¹' S).OrdConnected := fun hS =>
    (N.isPreconnected_preimage.2 hS.isPreconnected).ordConnected
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨x₀, hx₀⟩ := hstep
  obtain ⟨σ, hσ, hσΩ, hσB, hσA, hσC⟩ := exists_stepCoordinate_above (hord hJ) (hop hAJ) (hop hBJ)
    (hord hA) (hord hB) ⟨-a₀, show -(-a₀) ∈ A by rwa [neg_neg]⟩ (preimage_mono hAB)
    (hΩ.preimage N.continuous) (preimage_mono hΩJ) (fun x hx => hBA hx)
    ⟨-x₀, show -(-x₀) ∈ B \ A by rwa [neg_neg]⟩
    fun x hx a ha => neg_le_neg_iff.1 (h (-x) hx (-a) ha)
  refine ⟨N ∘ σ, N.isOpenEmbedding.comp hσ, ?_, fun x hx => ?_, hσA, fun v hv => ?_⟩
  · rw [range_comp, image_subset_iff]
    exact hσΩ
  · rcases hσB (show -x ∈ N ⁻¹' B from show -(-x) ∈ B by rwa [neg_neg]) with h' | ⟨t, ht⟩
    · exact Or.inl (by rw [← neg_neg x]; exact h')
    · exact Or.inr ⟨t, show -σ t = x by rw [ht, neg_neg]⟩
  · obtain ⟨C, hC, hCB⟩ := hσC v hv
    refine ⟨N '' C, N.isClosedMap _ hC, ?_⟩
    rw [image_comp, ← hCB, image_inter N.injective, N.image_preimage]

end FactorizationHomology.IntervalOp
