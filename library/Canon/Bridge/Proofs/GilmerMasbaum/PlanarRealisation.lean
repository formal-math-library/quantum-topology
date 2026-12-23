/-
Every matching is carried at a planar row.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRow

/-!
# Matchings at planar rows of any three-manifold

A planar row carries a cap over a cup at two neighbours and stacks of what is carried in its two
halves, and so it carries every planar matching.

## Main results

* `Canon.Skein.BoxAlgebra.exists_stack_above_planar`, `exists_stack_below_planar`
* `Canon.Skein.BoxAlgebra.exists_beside_planar`
* `Canon.Skein.BoxAlgebra.exists_carriesMatching`
-/

noncomputable section

open Set Function Filter Bundle Topology CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

/-! ### The two halves of the plane -/

lemma range_lowerLevel_map : range (Prod.map (id : ℝ → ℝ) lowerLevel) = {z | z.2 < 0} := by
  ext z
  refine ⟨fun ⟨u, e⟩ => e ▸ lowerLevel_neg u.2, fun hz => ⟨(z.1, -Real.log (-z.2) - 1), ?_⟩⟩
  refine Prod.ext rfl ?_
  show lowerLevel _ = z.2
  have hneg : 0 < -z.2 := neg_pos.2 hz
  rw [lowerLevel, show -(-Real.log (-z.2) - 1) - 1 = Real.log (-z.2) by ring, Real.exp_log hneg,
    neg_neg]

lemma range_upperLevel_map : range (Prod.map (id : ℝ → ℝ) upperLevel) = {z | 0 < z.2} := by
  ext z
  refine ⟨fun ⟨u, e⟩ => e ▸ upperLevel_pos u.2, fun hz => ⟨(z.1, Real.log z.2 + 1), ?_⟩⟩
  refine Prod.ext rfl ?_
  show upperLevel _ = z.2
  rw [upperLevel, add_sub_cancel_right, Real.exp_log hz]

variable {N : ℕ} {x : Fin N → ℝ}

/-- The sets of two halves with the points of the row between them. -/
def halvesSet (x : Fin N → ℝ) (A B : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {z ∈ rowLines x | z.2 = 0} ∪ Prod.map id lowerLevel '' A ∪ Prod.map id upperLevel '' B

lemma preimage_upperLevel_glue (A : Set (ℝ × ℝ)) :
    Prod.map id upperLevel ⁻¹' ((rowLines x \ range (Prod.map id lowerLevel)) ∪
      Prod.map id lowerLevel '' A) = rowLines x := by
  ext z
  refine ⟨fun h => h.elim (fun h => h.1) fun ⟨u, _, e⟩ => ?_, fun h => .inl ⟨h, ?_⟩⟩
  · have := congrArg Prod.snd e
    exact absurd (upperLevel_pos z.2) (not_lt.2 (this.symm.le.trans (lowerLevel_neg u.2).le))
  · rw [range_lowerLevel_map]
    exact fun h' => (upperLevel_pos z.2).not_gt h'

lemma preimage_lowerLevel_glue (A : Set (ℝ × ℝ)) :
    Prod.map id lowerLevel ⁻¹' ((rowLines x \ range (Prod.map id upperLevel)) ∪
      Prod.map id upperLevel '' A) = rowLines x := by
  ext z
  refine ⟨fun h => h.elim (fun h => h.1) fun ⟨u, _, e⟩ => ?_, fun h => .inl ⟨h, ?_⟩⟩
  · have := congrArg Prod.snd e
    exact absurd (lowerLevel_neg z.2) (not_lt.2 ((upperLevel_pos u.2).le.trans this.le))
  · rw [range_upperLevel_map]
    exact fun h' => (lowerLevel_neg z.2).not_gt h'

lemma glue_upper_after_lower (A B : Set (ℝ × ℝ)) :
    ((rowLines x \ range (Prod.map id lowerLevel)) ∪ Prod.map id lowerLevel '' A) \
        range (Prod.map id upperLevel) ∪ Prod.map id upperLevel '' B = halvesSet x A B := by
  rw [halvesSet, range_lowerLevel_map, range_upperLevel_map]
  ext z
  simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  constructor
  · rintro (⟨⟨hl, h0⟩ | hA, h1⟩ | hB)
    exacts [.inl (.inl ⟨hl, le_antisymm h1 h0⟩), .inl (.inr hA), .inr hB]
  · rintro ((⟨hl, h0⟩ | hA) | hB)
    exacts [.inl ⟨.inl ⟨hl, h0.ge⟩, h0.le⟩,
      .inl ⟨.inr hA, (snd_of_mem_lower hA).le⟩, .inr hB]

lemma glue_lower_after_upper (A B : Set (ℝ × ℝ)) :
    ((rowLines x \ range (Prod.map id upperLevel)) ∪ Prod.map id upperLevel '' B) \
        range (Prod.map id lowerLevel) ∪ Prod.map id lowerLevel '' A = halvesSet x A B := by
  rw [halvesSet, range_lowerLevel_map, range_upperLevel_map]
  ext z
  simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq, not_lt]
  constructor
  · rintro (⟨⟨hl, h0⟩ | hB, h1⟩ | hA)
    exacts [.inl (.inl ⟨hl, le_antisymm h0 h1⟩), .inr hB, .inl (.inr hA)]
  · rintro ((⟨hl, h0⟩ | hA) | hB)
    exacts [.inl ⟨.inl ⟨hl, h0.le⟩, h0.ge⟩, .inr hA,
      .inl ⟨.inr hB, (snd_of_mem_upper hB).le⟩]

/-- Tangles in the two halves make a tangle of the stacked matching. -/
lemma exists_halves_tangle (hx : ∀ i, |x i| < 1) (hxi : Injective x) {D₁ D₂ : PlanarMatching N N}
    {c₁ c₂ : ℕ} {T₁ T₂ : Set (ℝ × ℝ)} (hT₁ : IsPlanarTangle x x (-1) 1 T₁ D₁ c₁)
    (hT₁w : ∀ z ∈ T₁, |z.1| < 1) (hT₂ : IsPlanarTangle x x (-1) 1 T₂ D₂ c₂)
    (hT₂w : ∀ z ∈ T₂, |z.1| < 1) :
    ∃ T, IsPlanarTangle x x (-1) 1 T (D₁.comp D₂) (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) ∧
      (∀ z ∈ T, |z.1| < 1) ∧
      halvesSet x (T₁ ∪ rowTails x) (T₂ ∪ rowTails x) = T ∪ rowTails x := by
  have himg : ∀ {f : ℝ → ℝ} {D : PlanarMatching N N} {c : ℕ} {T : Set (ℝ × ℝ)},
      StrictMono f → Continuous f → IsPlanarTangle x x (-1) 1 T D c →
      IsPlanarTangle x x (f (-1)) (f 1) (Prod.map id f '' T) D c := fun {f D c T} hf hfc hT =>
    hT.image (continuous_id.prodMap hfc) (injective_id.prodMap hf.injective)
      (fun _ => rfl) (fun _ => rfl) fun z hz =>
        ⟨⟨hf.monotone hz.1, hf.monotone hz.2⟩, fun e => hf.injective e,
          fun e => hf.injective e⟩
  have hg := strictMono_of_deriv_pos deriv_lowerLevel_pos
  have hk := strictMono_of_deriv_pos deriv_upperLevel_pos
  have hneg : lowerLevel 1 < upperLevel (-1) := (lowerLevel_neg 1).trans (upperLevel_pos (-1))
  have hall := ((himg hg contDiff_lowerLevel.continuous hT₁).stack (hg (by norm_num)) hneg hxi
    (isPlanarTangle_segments hxi hneg)).stack ((hg (by norm_num)).trans hneg) (hk (by norm_num))
      hxi (himg hk contDiff_upperLevel.continuous hT₂)
  rw [PlanarMatching.comp_id, PlanarMatching.loopCount_id_right, add_zero, add_zero,
    lowerLevel_neg_one, upperLevel_one] at hall
  refine ⟨_, hall, ?_, ?_⟩
  · rintro z ((⟨u, hu, rfl⟩ | hz) | ⟨u, hu, rfl⟩)
    · exact hT₁w u hu
    · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
      exact hi ▸ hx i
    · exact hT₂w u hu
  ext z
  constructor
  · rintro ((⟨⟨i, hi⟩, h0⟩ | ⟨u, hu | hu, rfl⟩) | ⟨u, hu | hu, rfl⟩)
    · refine .inl (.inl (.inr (mem_segments.2 ⟨⟨?_, ?_⟩, i, hi⟩)))
      exacts [h0 ▸ (lowerLevel_neg 1).le, h0 ▸ (upperLevel_pos (-1)).le]
    · exact .inl (.inl (.inl (mem_image_of_mem _ hu)))
    · obtain ⟨h1, i, hi⟩ := hu
      rcases le_abs'.1 h1 with h | h
      · refine .inr ⟨le_abs'.2 (.inl ?_), i, hi⟩
        show lowerLevel u.2 ≤ -1
        exact lowerLevel_neg_one ▸ hg.monotone h
      · refine .inl (.inl (.inr (mem_segments.2 ⟨⟨hg.monotone h, ?_⟩, i, hi⟩)))
        exact (lowerLevel_neg u.2).le.trans (upperLevel_pos (-1)).le
    · exact .inl (.inr (mem_image_of_mem _ hu))
    · obtain ⟨h1, i, hi⟩ := hu
      rcases le_abs'.1 h1 with h | h
      · refine .inl (.inl (.inr (mem_segments.2 ⟨⟨?_, hk.monotone h⟩, i, hi⟩)))
        exact (lowerLevel_neg 1).le.trans (upperLevel_pos u.2).le
      · refine .inr ⟨le_abs'.2 (.inr ?_), i, hi⟩
        show 1 ≤ upperLevel u.2
        exact upperLevel_one ▸ hk.monotone h
  · -- the straight parts
    have hline : ∀ {s : ℝ} {t : ℝ}, (∃ i, s = x i) →
        (t ≤ -1 ∨ (lowerLevel 1 ≤ t ∧ t ≤ upperLevel (-1)) ∨ 1 ≤ t) →
        (s, t) ∈ halvesSet x (T₁ ∪ rowTails x) (T₂ ∪ rowTails x) := by
      rintro s t ⟨i, hi⟩ ht
      rcases lt_trichotomy t 0 with h | h | h
      · obtain ⟨u, hu⟩ := (range_lowerLevel_map.symm.subset (show ((s, t) : ℝ × ℝ).2 < 0 from h))
        have hs : u.1 = s := congrArg Prod.fst hu
        have hv : lowerLevel u.2 = t := congrArg Prod.snd hu
        refine .inl (.inr ⟨u, .inr ⟨le_abs'.2 ?_, i, hs.trans hi⟩, hu⟩)
        rcases ht with ht | ⟨ht, -⟩ | ht
        · exact .inl (hg.le_iff_le.1 (by rw [hv, lowerLevel_neg_one]; exact ht))
        · exact .inr (hg.le_iff_le.1 (by rw [hv]; exact ht))
        · linarith
      · exact .inl (.inl ⟨⟨i, hi⟩, h⟩)
      · obtain ⟨u, hu⟩ := (range_upperLevel_map.symm.subset (show 0 < ((s, t) : ℝ × ℝ).2 from h))
        have hs : u.1 = s := congrArg Prod.fst hu
        have hv : upperLevel u.2 = t := congrArg Prod.snd hu
        refine .inr ⟨u, .inr ⟨le_abs'.2 ?_, i, hs.trans hi⟩, hu⟩
        rcases ht with ht | ⟨-, ht⟩ | ht
        · linarith
        · exact .inl (hk.le_iff_le.1 (by rw [hv]; exact ht))
        · exact .inr (hk.le_iff_le.1 (by rw [hv, upperLevel_one]; exact ht))
    rintro (((⟨u, hu, rfl⟩ | hz) | ⟨u, hu, rfl⟩) | ⟨h1, i, hi⟩)
    · exact .inl (.inr (mem_image_of_mem _ (.inl hu)))
    · obtain ⟨hst, hi⟩ := mem_segments.1 hz
      exact hline hi (.inr (.inl hst))
    · exact .inr (mem_image_of_mem _ (.inl hu))
    · exact hline ⟨i, hi⟩ ((le_abs'.1 h1).imp_right .inr)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L₀ : FramedLink I M}

/-- **Stacking from below.** Above each matching carried in the lower half of a planar row lies a
row of the upper half, and what is carried in both halves is stacked. -/
theorem exists_stack_above_planar (hφ : IsPositiveEmbedding o φ)
    (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1) (hm : StrictMono x) :
    ∃ φ₁ : Space → M, IsPositiveEmbedding o φ₁ ∧ IsPlanarOver φ₁ L₀ (rowLines x) ∧
      ∀ D₁ c₁ L₁, CarriesMatching φ₁ L₀ x D₁ c₁ L₁ →
        ∃ φ₂ : Space → M, IsPositiveEmbedding o φ₂ ∧ IsPlanarOver φ₂ L₁ (rowLines x) ∧
          ∀ D₂ c₂ L₂, CarriesMatching φ₂ L₁ x D₂ c₂ L₂ → CarriesMatching φ L₀ x (D₁.comp D₂)
            (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₂ := by
  have hid : ∀ t, (0 : ℝ) < deriv id t := fun t => by simp
  obtain ⟨φ₁, hφ₁, hs₁⟩ :=
    exists_isSubChart hφ contDiff_id contDiff_lowerLevel hid deriv_lowerLevel_pos
  obtain ⟨φ₂, hφ₂, hs₂⟩ :=
    exists_isSubChart hφ contDiff_id contDiff_upperLevel hid deriv_upperLevel_pos
  refine ⟨φ₁, hφ₁, hs₁.isPlanarOver hφ h₀, fun D₁ c₁ L₁ ⟨T₁, hT₁, hT₁w, hL₁, hout₁⟩ => ?_⟩
  have hg₁ := hs₁.glue hφ h₀ hL₁ hout₁
  refine ⟨φ₂, hφ₂, preimage_upperLevel_glue (x := x) (T₁ ∪ rowTails x) ▸ hs₂.isPlanarOver hφ hg₁,
    fun D₂ c₂ L₂ ⟨T₂, hT₂, hT₂w, hL₂, hout₂⟩ => ?_⟩
  obtain ⟨T, hT, hTw, heq⟩ := exists_halves_tangle hx hm.injective hT₁ hT₁w hT₂ hT₂w
  have hg₂ := hs₂.glue hφ hg₁ hL₂ hout₂
  rw [glue_upper_after_lower, heq] at hg₂
  exact ⟨T, hT, hTw, hg₂, (hs₂.agreesOff hout₂).trans (hs₁.agreesOff hout₁)⟩

/-- **Stacking from above.** Below each matching carried in the upper half of a planar row lies a
row of the lower half, and what is carried in both halves is stacked. -/
theorem exists_stack_below_planar (hφ : IsPositiveEmbedding o φ)
    (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1) (hm : StrictMono x) :
    ∃ φ₂ : Space → M, IsPositiveEmbedding o φ₂ ∧ IsPlanarOver φ₂ L₀ (rowLines x) ∧
      ∀ D₂ c₂ L₂, CarriesMatching φ₂ L₀ x D₂ c₂ L₂ →
        ∃ φ₁ : Space → M, IsPositiveEmbedding o φ₁ ∧ IsPlanarOver φ₁ L₂ (rowLines x) ∧
          ∀ D₁ c₁ L₁, CarriesMatching φ₁ L₂ x D₁ c₁ L₁ → CarriesMatching φ L₀ x (D₁.comp D₂)
            (c₁ + c₂ + PlanarMatching.loopCount D₁ D₂) L₁ := by
  have hid : ∀ t, (0 : ℝ) < deriv id t := fun t => by simp
  obtain ⟨φ₁, hφ₁, hs₁⟩ :=
    exists_isSubChart hφ contDiff_id contDiff_lowerLevel hid deriv_lowerLevel_pos
  obtain ⟨φ₂, hφ₂, hs₂⟩ :=
    exists_isSubChart hφ contDiff_id contDiff_upperLevel hid deriv_upperLevel_pos
  refine ⟨φ₂, hφ₂, hs₂.isPlanarOver hφ h₀, fun D₂ c₂ L₂ ⟨T₂, hT₂, hT₂w, hL₂, hout₂⟩ => ?_⟩
  have hg₂ := hs₂.glue hφ h₀ hL₂ hout₂
  refine ⟨φ₁, hφ₁, preimage_lowerLevel_glue (x := x) (T₂ ∪ rowTails x) ▸ hs₁.isPlanarOver hφ hg₂,
    fun D₁ c₁ L₁ ⟨T₁, hT₁, hT₁w, hL₁, hout₁⟩ => ?_⟩
  obtain ⟨T, hT, hTw, heq⟩ := exists_halves_tangle hx hm.injective hT₁ hT₁w hT₂ hT₂w
  have hg₁ := hs₁.glue hφ hg₂ hL₁ hout₁
  rw [glue_lower_after_upper, heq] at hg₁
  exact ⟨T, hT, hTw, hg₁, (hs₁.agreesOff hout₁).trans (hs₂.agreesOff hout₂)⟩

/-- An increasing map of the line takes some positions to the middle of a row and has its values
between the others. -/
lemma exists_middle_positions {k n l : ℕ} {x : Fin (k + n + l) → ℝ} (hx : ∀ i, |x i| < 1)
    (hm : StrictMono x) {η : ℝ} (hη : 0 < η) :
    ∃ (f : ℝ → ℝ) (y : Fin n → ℝ), ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ j, |y j| < η) ∧
      StrictMono y ∧ (∀ j, f (y j) = x (Fin.castAdd l (Fin.natAdd k j))) ∧ ∀ t, |f t| < 1 ∧
        (∀ j, x (Fin.castAdd l (Fin.castAdd n j)) < f t) ∧ ∀ j, f t < x (Fin.natAdd (k + n) j) := by
  classical
  set S₁ : Finset ℝ :=
    insert (-1) (Finset.univ.image fun j => x (Fin.castAdd l (Fin.castAdd n j)))
  set S₃ : Finset ℝ := insert 1 (Finset.univ.image fun j => x (Fin.natAdd (k + n) j))
  have hS₁ : S₁.Nonempty := Finset.insert_nonempty _ _
  have hS₃ : S₃.Nonempty := Finset.insert_nonempty _ _
  have h1 : ∀ u ∈ S₁, ∀ v : ℝ, -1 < v → (∀ j, x (Fin.castAdd l (Fin.castAdd n j)) < v) → u < v := by
    intro u hu v hv hv'
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hv
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
      exact hv' m
  have h3 : ∀ u ∈ S₃, ∀ v : ℝ, v < 1 → (∀ j, v < x (Fin.natAdd (k + n) j)) → v < u := by
    intro u hu v hv hv'
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact hv
    · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hu
      exact hv' m
  have hlt : S₁.max' hS₁ < S₃.min' hS₃ := by
    refine (Finset.max'_lt_iff S₁ hS₁).2 fun u hu => (Finset.lt_min'_iff S₃ hS₃).2 fun v hv =>
      h3 v hv u ?_ fun j => ?_
    · exact h1 u hu 1 (by norm_num) fun j => (abs_lt.1 (hx _)).2
    · exact h1 u hu _ (abs_lt.1 (hx _)).1 fun i => hm (Fin.lt_def.2 (by simp; omega))
  have h2 : ∀ j : Fin n,
      x (Fin.castAdd l (Fin.natAdd k j)) ∈ Ioo (S₁.max' hS₁) (S₃.min' hS₃) := fun j =>
    ⟨(Finset.max'_lt_iff S₁ hS₁).2 fun u hu =>
        h1 u hu _ (abs_lt.1 (hx _)).1 fun i => hm (Fin.lt_def.2 (by simp; omega)),
      (Finset.lt_min'_iff S₃ hS₃).2 fun u hu =>
        h3 u hu _ (abs_lt.1 (hx _)).2 fun i => hm (Fin.lt_def.2 (by simp; omega))⟩
  obtain ⟨f, y, hf, hf', hfr, hy, hfy⟩ := exists_squeeze hlt hη _ h2
  refine ⟨f, y, hf, hf', hy, fun i j hij => ?_, hfy, fun t => ⟨?_, fun j => ?_, fun j => ?_⟩⟩
  · refine (strictMono_of_deriv_pos hf').lt_iff_lt.1 ?_
    rw [hfy, hfy]
    exact hm (Fin.lt_def.2 (by simpa using hij))
  · exact abs_lt.2 ⟨(Finset.le_max' S₁ _ (Finset.mem_insert_self _ _)).trans_lt (hfr t).1,
      (hfr t).2.trans_le (Finset.min'_le S₃ _ (Finset.mem_insert_self _ _))⟩
  · exact (Finset.le_max' S₁ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j)))).trans_lt (hfr t).1
  · exact (hfr t).2.trans_le (Finset.min'_le S₃ _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ j))))

/-- **Juxtaposition.** The middle strands of a planar row make one of coordinates over an interval
that holds no other, and what is carried there stands beside straight strands. -/
theorem exists_beside_planar (hφ : IsPositiveEmbedding o φ) {k n l : ℕ}
    {x : Fin (k + n + l) → ℝ} (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1)
    (hm : StrictMono x) {f : ℝ → ℝ} {y : Fin n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) (hfy : ∀ j, f (y j) = x (Fin.castAdd l (Fin.natAdd k j)))
    (hrange : ∀ t, |f t| < 1 ∧ (∀ j, x (Fin.castAdd l (Fin.castAdd n j)) < f t) ∧
      ∀ j, f t < x (Fin.natAdd (k + n) j)) :
    ∃ φ' : Space → M, IsPositiveEmbedding o φ' ∧ IsPlanarOver φ' L₀ (rowLines y) ∧
      ∀ D c L, CarriesMatching φ' L₀ y D c L → CarriesMatching φ L₀ x
        (((PlanarMatching.id k).tensor D).tensor (PlanarMatching.id l)) c L := by
  set x₁ : Fin k → ℝ := fun j => x (Fin.castAdd l (Fin.castAdd n j))
  set x₂ : Fin n → ℝ := fun j => x (Fin.castAdd l (Fin.natAdd k j))
  set x₃ : Fin l → ℝ := fun j => x (Fin.natAdd (k + n) j)
  have happ : Fin.append (Fin.append x₁ x₂) x₃ = x := funext fun j =>
    Fin.addCases (fun j => Fin.addCases (fun j => by simp [x₁]) (fun j => by simp [x₂]) j)
      (fun j => by simp [x₃]) j
  obtain ⟨φ', hφ', hs⟩ := exists_isSubChart hφ hf contDiff_id hf' fun t => by simp
  have hfm : StrictMono f := strictMono_of_deriv_pos hf'
  have hcases : ∀ s, (∃ j, s = x j) → (∃ j, s = x₁ j) ∨ (∃ j, s = x₂ j) ∨ ∃ j, s = x₃ j := by
    rintro s ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left j =>
      induction j using Fin.addCases with
      | left j => exact .inl ⟨j, rfl⟩
      | right j => exact .inr (.inl ⟨j, rfl⟩)
    | right j => exact .inr (.inr ⟨j, rfl⟩)
  have hsub := hs.isPlanarOver hφ h₀
  rw [show Prod.map f id ⁻¹' rowLines x = rowLines y by
    ext z
    constructor
    · intro hz
      rcases hcases (f z.1) hz with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · exact absurd hj ((hrange z.1).2.1 j).ne'
      · exact ⟨j, hfm.injective (hj.trans (hfy j).symm)⟩
      · exact absurd hj ((hrange z.1).2.2 j).ne
    · rintro ⟨j, hj⟩
      exact ⟨Fin.castAdd l (Fin.natAdd k j), (congrArg f hj).trans (hfy j)⟩] at hsub
  refine ⟨φ', hφ', hsub, fun D c L ⟨T, hT, hTw, hL, hout⟩ => ?_⟩
  have hmid : IsPlanarTangle x₂ x₂ (-1) 1 (Prod.map f id '' T) D c :=
    hT.image (hf.continuous.prodMap continuous_id) (hfm.injective.prodMap injective_id)
      (fun j => Prod.ext (hfy j) rfl) (fun j => Prod.ext (hfy j) rfl) fun z hz => ⟨hz, id, id⟩
  have hinj : ∀ {m : ℕ} (e : Fin m → Fin (k + n + l)), Injective e → Injective fun j => x (e j) :=
    fun e he => hm.injective.comp he
  have h12 := (isPlanarTangle_segments (hinj (fun j => Fin.castAdd l (Fin.castAdd n j))
    ((Fin.castAdd_injective _ _).comp (Fin.castAdd_injective _ _)))
      (show (-1 : ℝ) < 1 by norm_num)).tensor hmid (disjoint_left.2 fun z hz hz' => by
        obtain ⟨-, j, hj⟩ := mem_segments.1 hz
        obtain ⟨v, -, rfl⟩ := hz'
        exact ((hrange v.1).2.1 j).ne' hj)
  have hall := h12.tensor (isPlanarTangle_segments (hinj (Fin.natAdd (k + n))
    (Fin.natAdd_injective _ _)) (show (-1 : ℝ) < 1 by norm_num)) (disjoint_left.2 fun z hz hz' => by
        obtain ⟨-, j, hj⟩ := mem_segments.1 hz'
        rcases hz with hz | ⟨v, -, rfl⟩
        · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
          exact (hm (show Fin.castAdd l (Fin.castAdd n i) < Fin.natAdd (k + n) j from
            Fin.lt_def.2 (by simp; omega))).ne (hi.symm.trans hj)
        · exact ((hrange v.1).2.2 j).ne hj)
  rw [happ, zero_add, add_zero] at hall
  refine ⟨_, hall, ?_, ?_, hs.agreesOff hout⟩
  · rintro z ((hz | ⟨v, -, rfl⟩) | hz)
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ hx _
    · exact (hrange v.1).1
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact hj ▸ hx _
  convert hs.glue hφ h₀ hL hout using 1
  ext z
  constructor
  · rintro (((hz | ⟨v, hv, rfl⟩) | hz) | hz)
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact .inl ⟨⟨_, hj⟩, fun ⟨v, e⟩ => ((hrange v.1).2.1 j).ne' ((congrArg Prod.fst e).trans hj)⟩
    · exact .inr (mem_image_of_mem _ (.inl hv))
    · obtain ⟨-, j, hj⟩ := mem_segments.1 hz
      exact .inl ⟨⟨_, hj⟩, fun ⟨v, e⟩ => ((hrange v.1).2.2 j).ne ((congrArg Prod.fst e).trans hj)⟩
    · obtain ⟨h1, i, hi⟩ := hz
      by_cases hr : z ∈ range (Prod.map f id)
      · obtain ⟨v, rfl⟩ := hr
        rcases hcases _ ⟨i, hi⟩ with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
        · exact absurd hj ((hrange v.1).2.1 j).ne'
        · exact .inr (mem_image_of_mem _ (.inr ⟨h1, j, hfm.injective (hj.trans (hfy j).symm)⟩))
        · exact absurd hj ((hrange v.1).2.2 j).ne
      · exact .inl ⟨⟨i, hi⟩, hr⟩
  · rintro (⟨hzl, hn⟩ | ⟨v, hv | hv, rfl⟩)
    · rcases hcases z.1 hzl with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · rcases le_total |z.2| 1 with h1 | h1
        · exact .inl (.inl (.inl (mem_segments.2 ⟨abs_le.1 h1, j, hj⟩)))
        · exact .inr ⟨h1, _, hj⟩
      · exact absurd ⟨(y j, z.2), Prod.ext ((hfy j).trans hj.symm) rfl⟩ hn
      · rcases le_total |z.2| 1 with h1 | h1
        · exact .inl (.inr (mem_segments.2 ⟨abs_le.1 h1, j, hj⟩))
        · exact .inr ⟨h1, _, hj⟩
    · exact .inl (.inl (.inr (mem_image_of_mem _ hv)))
    · obtain ⟨h1, j, hj⟩ := hv
      exact .inr ⟨h1, _, (congrArg f hj).trans (hfy j)⟩

variable [T2Space M]

/-- At the standard row of two strands a cap over a cup is carried. -/
theorem exists_carries_turn (hφ : IsPositiveEmbedding o φ)
    (h₀ : IsPlanarOver φ L₀
      (rowLines (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ))) :
    ∃ c L, CarriesMatching φ L₀ (Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0 : Fin 2 → ℝ)
      (PlanarMatching.capCup 0) c L := by
  set y₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  have hy₀ : ∀ j, |y₀ j| < 1 := fun j => by fin_cases j <;> norm_num [y₀, Fin.snoc]
  set x₀ : Fin 1 → ℝ := fun _ => -(1 / 32)
  have hrow : IsRow (1 / 1000) x₀ := by
    refine ⟨by norm_num, le_rfl, fun _ => by norm_num [x₀], fun i j hij => ?_,
      fun _ => by norm_num [x₀]⟩
    exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  have hL₀ : HoldsInBox φ (offBox φ L₀) (lineSet (Finset.univ.image y₀)) L₀ := by
    rw [show lineSet (Finset.univ.image y₀) = planarLift (rowLines y₀) by
      ext q; simp [lineSet, planarLift, rowLines, eq_comm]]
    exact h₀.holdsInBox hφ.1.injective
  rw [image_snoc_zero] at hL₀
  have hS := isStrand_of_holds hφ (fun u hu => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact (hrow.mem j).2) hL₀
  obtain ⟨V, hV⟩ := hS.exists_holds_path (hrow.isWinding_excursion true).isPath isFrame_vertical
    (fun _ => by simp) (by simpa [x₀] using (hrow.isWinding_excursion true).notMem)
  rw [framedGraph_vertical] at hV
  obtain ⟨L', hL', -⟩ := hrow.exists_winding_states (R := ℤ) hφ 1 true hL₀ hV
  obtain ⟨l, i, lower, upper, D₁, D₂, c₁, c₂, hl, hlow, hup, hwidth, hset⟩ :=
    hrow.exists_narrow_state true ∅ ⟨(0, true), by simp [IsGraphState]⟩
  obtain ⟨hl1, hl2⟩ := abs_lt.1 (show |l| < 1 / 4 - 1 / 8000 by linarith)
  rw [eq_of_two_zero D₁ (PlanarMatching.capAt 0)] at hlow
  rw [eq_of_zero_two D₂ (PlanarMatching.cupAt 0)] at hup
  have hlow' : IsPlanarTangle y₀ Fin.elim0 (-1) (l - 1 / 1000 / 8) lower
      (PlanarMatching.capAt (n := 0) 0) c₁ := by convert hlow using 1
  have hup' : IsPlanarTangle Fin.elim0 y₀ (l + 1 / 1000 / 8) 1 upper
      (PlanarMatching.cupAt (n := 0) 0) c₂ := by convert hup using 1
  have hmid := (hlow'.stack (by linarith) (show l - 1 / 1000 / 8 < l + 1 / 1000 / 8 by linarith)
    (fun j => j.elim0) (isPlanarTangle_empty _ _ _ _ (PlanarMatching.id 0))).stack (by linarith)
      (by linarith) (fun j => j.elim0) hup'
  rw [PlanarMatching.comp_id, (PlanarMatching.capAt_comp_cupAt (0 : Fin 1)).1, union_empty] at hmid
  have hw : ∀ z ∈ lower ∪ upper, |z.1| < 1 := fun z hz => (hwidth z hz).trans_lt (by norm_num)
  refine ⟨_, L' ∅, carriesMatching_of_holdsInBox hφ.1.injective h₀ hmid hw hy₀
    ((hL' ∅).congr (inBox_planarLift_congr fun z _ hz => ⟨fun hm => ?_, fun hm => ?_⟩))⟩
  · have := hset.subset ⟨hm, abs_le.1 hz.le⟩
    simpa using this
  · refine (hset.symm.subset (show z ∈ lower ∪ _ ∪ upper from ?_)).1
    rcases hm with hm | hm
    exacts [.inl (.inl hm), .inr hm]

/-- A cap over a cup at two neighbours is carried. -/
theorem exists_carries_capCup (hφ : IsPositiveEmbedding o φ)
    (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1) (hm : StrictMono x)
    (i : Fin (N - 1)) : ∃ c L, CarriesMatching φ L₀ x (PlanarMatching.capCup i) c L := by
  obtain ⟨k, hk⟩ := i
  obtain ⟨n, rfl⟩ : ∃ n, N = k + 2 + n := ⟨N - (k + 2), by omega⟩
  obtain ⟨f₀, u, hf₀, hf₀', -, hu, hfu, hrange⟩ := exists_middle_positions hx hm one_pos
  set α := 32 * (u 1 - u 0)
  have hα : 0 < α := by linarith [hu (show (0 : Fin 2) < 1 by decide)]
  set f : ℝ → ℝ := fun t => f₀ (α * t + u 1)
  have hfd : ∀ t, HasDerivAt f (deriv f₀ (α * t + u 1) * α) t := fun t => by
    have := ((hf₀.differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).const_mul α).add_const (u 1))
    simp only [mul_one, id] at this
    exact this
  set y₀ : Fin 2 → ℝ := Fin.snoc (fun _ : Fin 1 => (-(1 / 32) : ℝ)) 0
  have hfy : ∀ j, f (y₀ j) = x (Fin.castAdd n (Fin.natAdd k j)) := by
    intro j
    rw [← hfu]
    fin_cases j
    · show f₀ (α * -(1 / 32) + u 1) = f₀ (u 0)
      congr 1; simp only [α]; ring
    · show f₀ (α * 0 + u 1) = f₀ (u 1)
      congr 1; ring
  obtain ⟨φ', hφ', hrow, hbeside⟩ := exists_beside_planar hφ h₀ hx hm (f := f)
    (hf₀.comp (by fun_prop)) (fun t => by rw [(hfd t).deriv]; exact mul_pos (hf₀' _) hα) hfy
    fun t => hrange _
  obtain ⟨c, L, hL⟩ := exists_carries_turn hφ' hrow
  have h := hbeside _ c L hL
  rw [PlanarMatching.id_tensor_capCup, PlanarMatching.capCup_tensor_id] at h
  exact ⟨c, L, h⟩

open TL in
/-- **Every planar matching is carried by a planar row.** -/
theorem exists_carriesMatching (hφ : IsPositiveEmbedding o φ)
    (h₀ : IsPlanarOver φ L₀ (rowLines x)) (hx : ∀ i, |x i| < 1) (hm : StrictMono x)
    (D : PlanarMatching N N) : ∃ c L, CarriesMatching φ L₀ x D c L := by
  suffices H : ∀ z ∈ Submonoid.closure (range (e (1 : ℤ) (n := N))), ∃ D : PlanarMatching N N,
      z = diagram (1 : ℤ) D ∧ ∀ (φ : Space → M) L₀, IsPositiveEmbedding o φ →
        IsPlanarOver φ L₀ (rowLines x) → ∃ c L, CarriesMatching φ L₀ x D c L by
    obtain ⟨D', hD', hreal⟩ := H _ (diagram_mem_closure_range_e (1 : ℤ) D)
    obtain rfl : D = D' := (basis (1 : ℤ) N N).injective (by simpa using hD')
    exact hreal φ L₀ hφ h₀
  intro z hz
  induction hz using Submonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨_, rfl, fun φ L₀ hφ h₀ => exists_carries_capCup hφ h₀ hx hm i⟩
  | one =>
    refine ⟨_, (diagram_id (1 : ℤ) N).symm, fun φ L₀ hφ h₀ => ⟨0, L₀, _,
      isPlanarTangle_segments hm.injective (by norm_num : (-1 : ℝ) < 1), fun z hz => ?_, ?_, rfl⟩⟩
    · obtain ⟨-, i, hi⟩ := mem_segments.1 hz
      exact hi ▸ hx i
    · convert h₀ using 1
      ext z
      simp only [mem_union, mem_segments, rowTails, rowLines, mem_ofPred_eq]
      constructor
      · rintro (⟨-, hi⟩ | ⟨-, hi⟩) <;> exact hi
      · intro hi
        rcases le_total |z.2| 1 with h1 | h1
        exacts [.inl ⟨abs_le.1 h1, hi⟩, .inr ⟨h1, hi⟩]
  | mul a b _ _ ha hb =>
    obtain ⟨Da, rfl, hDa⟩ := ha
    obtain ⟨Db, rfl, hDb⟩ := hb
    refine ⟨Db.comp Da, by rw [diagram_mul, one_pow, one_smul], fun φ L₀ hφ h₀ => ?_⟩
    obtain ⟨φ₁, hφ₁, hrow₁, H⟩ := exists_stack_above_planar hφ h₀ hx hm
    obtain ⟨c₁, L₁, hL₁⟩ := hDb φ₁ L₀ hφ₁ hrow₁
    obtain ⟨φ₂, hφ₂, hrow₂, H₂⟩ := H Db c₁ L₁ hL₁
    obtain ⟨c₂, L₂, hL₂⟩ := hDa φ₂ L₁ hφ₂ hrow₂
    exact ⟨_, L₂, H₂ Da c₂ L₂ hL₂⟩

end Canon.Skein.BoxAlgebra

end
