/-
The punctures and cut-offs of two punctured strips glued at a long neck.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.SplicedPieces
import Canon.Lemmas.FloerAnalysis.TRI.GlueLinear
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedShift

/-!
# The cut-offs of a long neck

Two punctured strips, the first with its upper end free and the second with its lower end free,
are glued at the neck length `T` by moving the second up by `2 T`; the middle of the neck is then
at the height `T`.  The cut-offs of splicing and of patching are those of two glued strips,
centred there, and for a long neck they are shifts between the three punctured strips.

## Main definitions

* `FloerAnalysis.Punctured.gluePunctures`: the punctures of the glued strip.
* `FloerAnalysis.Punctured.IsLongNeck`: the neck is long against the punctures.
* `FloerAnalysis.Punctured.insCut`, `FloerAnalysis.Punctured.partCut`,
  `FloerAnalysis.Punctured.spliceCut`: the cut-offs.

## Main results

* `FloerAnalysis.Punctured.eventually_isLongNeck`.
* `FloerAnalysis.Punctured.IsLongNeck.isShiftCut_ins` and its companions.
* `FloerAnalysis.Punctured.sum_shiftJets_ins_res`: the patching is a partition of the identity.
-/

open MeasureTheory Set Filter Topology HeegaardFloer
open scoped Real ContDiff ENNReal NNReal

noncomputable section

namespace FloerAnalysis.Punctured

/-- The height of the piece `k` in the glued strip. -/
def glueShift (T : ℝ) (k : Bool) : ℝ :=
  bif k then 2 * T else 0

theorem glueShift_eq (T : ℝ) (k : Bool) : glueShift T k = T - GLUA.pieceShift T k := by
  cases k <;> simp [glueShift, GLUA.pieceShift]
  ring

/-- The punctures of the glued strip: those of the first piece and those of the second moved up
by `2 T`. -/
def gluePunctures (C : Bool → Finset ℝ) (T : ℝ) : Finset ℝ :=
  C false ∪ (C true).image (· + 2 * T)

variable {C : Bool → Finset ℝ} {T : ℝ}

theorem mem_gluePunctures {c : ℝ} :
    c ∈ gluePunctures C T ↔ c ∈ C false ∨ c - 2 * T ∈ C true := by
  simp [gluePunctures, sub_eq_add_neg]

theorem card_gluePunctures_le (C : Bool → Finset ℝ) (T : ℝ) :
    (gluePunctures C T).card ≤ (C false).card + (C true).card :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

/-- The neck is long against the heights of the punctures. -/
structure IsLongNeck (C : Bool → Finset ℝ) (T : ℝ) : Prop where
  four_le : 4 ≤ T
  bound : ∀ k, ∀ c ∈ C k, 4 * (|c| + 1) < T

/-- All long enough necks are long. -/
theorem eventually_isLongNeck (C : Bool → Finset ℝ) : ∀ᶠ T in atTop, IsLongNeck C T := by
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    eventually_all.2 fun k => (C k).eventually_all.2 fun c _ =>
      eventually_gt_atTop (4 * (|c| + 1))] with T h₁ h₂
  exact ⟨h₁, h₂⟩

theorem IsLongNeck.pos (hN : IsLongNeck C T) : 0 < T :=
  four_pos.trans_le hN.four_le

/-- Every puncture of the glued strip is that of a piece. -/
theorem exists_of_mem_gluePunctures {c : ℝ} (hc : c ∈ gluePunctures C T) :
    ∃ j, c - glueShift T j ∈ C j := by
  rcases mem_gluePunctures.1 hc with h | h
  exacts [⟨false, by simpa [glueShift] using h⟩, ⟨true, by simpa [glueShift] using h⟩]

theorem mem_gluePunctures_of_mem {k : Bool} {c : ℝ} (hc : c - glueShift T k ∈ C k) :
    c ∈ gluePunctures C T :=
  mem_gluePunctures.2 <| by
    cases k
    · exact Or.inl (by simpa [glueShift] using hc)
    · exact Or.inr (by simpa [glueShift] using hc)

/-- The glued punctures are spaced. -/
theorem IsLongNeck.isSpaced (hN : IsLongNeck C T) (hC : ∀ k, IsSpaced (C k)) :
    IsSpaced (gluePunctures C T) := by
  intro a ha b hb hne
  rcases mem_gluePunctures.1 ha with ha | ha <;> rcases mem_gluePunctures.1 hb with hb | hb
  · exact hC false a ha b hb hne
  · have h₁ := hN.bound false a ha
    have h₂ := hN.bound true _ hb
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith [le_abs_self a, neg_abs_le (b - 2 * T), hN.four_le]
  · have h₁ := hN.bound true _ ha
    have h₂ := hN.bound false b hb
    refine le_trans ?_ (le_abs_self _)
    linarith [le_abs_self b, neg_abs_le (a - 2 * T), hN.four_le]
  · simpa using hC true _ ha _ hb (fun h => hne (by linarith))

/-- Insertion of the piece `k`: one where it is seen in patching. -/
def insCut (T : ℝ) (k : Bool) (t : ℝ) : ℝ :=
  GLUA.pieceCut T k (t - T)

/-- The partition of the identity on the glued strip. -/
def partCut (T : ℝ) (k : Bool) (t : ℝ) : ℝ :=
  GLUA.piecePartition T k (t - T)

/-- The cut-off of the zero of the piece `k` in splicing. -/
def spliceCut (T : ℝ) (k : Bool) (t : ℝ) : ℝ :=
  (bif k then GLUA.rightCutoff else GLUA.leftCutoff) (t - T)

/-- A cut-off of the height moved by `T` is one. -/
theorem isCutoff_comp_sub {χ : ℝ → ℝ} (h : GLUA.IsCutoff χ) (T : ℝ) :
    GLUA.IsCutoff fun t => χ (t - T) :=
  ⟨h.contDiff.comp (contDiff_id.sub contDiff_const), fun _ => h.abs_le_one _,
    h.exists_slope.imp fun K hK t => by rw [deriv_comp_sub_const]; exact hK _⟩

theorem isCutoff_insCut (T : ℝ) (k : Bool) : GLUA.IsCutoff (insCut T k) :=
  isCutoff_comp_sub (GLUA.isCutoff_pieceCut T k) T

theorem isCutoff_partCut (T : ℝ) (k : Bool) : GLUA.IsCutoff (partCut T k) :=
  isCutoff_comp_sub (GLUA.isCutoff_piecePartition T k) T

theorem isCutoff_spliceCut (T : ℝ) (k : Bool) : GLUA.IsCutoff (spliceCut T k) := by
  cases k <;> [exact isCutoff_comp_sub GLUA.isCutoff_leftCutoff T;
    exact isCutoff_comp_sub GLUA.isCutoff_rightCutoff T]

/-- The slopes of the cut-offs of patching. -/
theorem exists_slope_insCut :
    ∃ K, 0 ≤ K ∧ ∀ T k t, |deriv (insCut T k) t| ≤ K / |T| ∧ |deriv (partCut T k) t| ≤ K / |T| := by
  obtain ⟨K, hK₀, hK⟩ := GLUA.exists_slope_upperCut
  refine ⟨K, hK₀, fun T k t => ?_⟩
  rw [show insCut T k = fun t => GLUA.pieceCut T k (t - T) from rfl,
    show partCut T k = fun t => GLUA.piecePartition T k (t - T) from rfl,
    deriv_comp_sub_const, deriv_comp_sub_const]
  exact GLUA.abs_deriv_pieceCut_le hK T _ k

/-- The slopes of the cut-offs of splicing. -/
theorem exists_slope_spliceCut : ∃ K, 0 ≤ K ∧ ∀ T k t, |deriv (spliceCut T k) t| ≤ K := by
  obtain ⟨L₁, hL₁⟩ := GLUA.isCutoff_leftCutoff.exists_slope
  obtain ⟨L₂, hL₂⟩ := GLUA.isCutoff_rightCutoff.exists_slope
  refine ⟨max L₁ L₂, (abs_nonneg _).trans ((hL₁ 0).trans (le_max_left _ _)), fun T k t => ?_⟩
  rw [show spliceCut T k = fun t => (bif k then GLUA.rightCutoff else GLUA.leftCutoff) (t - T)
    from rfl, deriv_comp_sub_const]
  cases k <;> [exact (hL₁ _).trans (le_max_left _ _); exact (hL₂ _).trans (le_max_right _ _)]

/-- The heights at which the piece `k` is seen. -/
theorem le_of_insCut_ne_zero (hT : 0 < T) {k : Bool} {t : ℝ} (h : insCut T k t ≠ 0) :
    bif k then T / 2 ≤ t else t ≤ 3 * T / 2 := by
  cases k
  · have := (GLUA.pieceCut_support (t := t - T) hT).1 h
    simp only [cond_false]
    linarith
  · have := (GLUA.pieceCut_support (t := t - T) hT).2 h
    simp only [cond_true]
    linarith

theorem insCut_mul_partCut (T : ℝ) (k : Bool) (t : ℝ) :
    insCut T k t * partCut T k t = partCut T k t :=
  (GLUA.pieceCut_mul T k (t - T)).1

theorem partCut_add (T t : ℝ) : partCut T true t + partCut T false t = 1 := by
  simpa [partCut] using GLUA.piecePartition_sum T (t - T)

/-- The zero of a piece is inserted where it is spliced. -/
theorem insCut_mul_spliceCut (hT : 4 ≤ T) (k : Bool) (t : ℝ) :
    insCut T k t * spliceCut T k t = spliceCut T k t := by
  cases k <;> simp only [insCut, spliceCut, GLUA.pieceCut, cond_true, cond_false]
  · rcases le_or_gt (-1) (t - T) with h | h
    · rw [GLUA.leftCutoff_eq_zero h, mul_zero]
    · rw [GLUA.lowerCut_eq_one, one_mul]
      have : 4 * (t - T) / T ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  · rcases le_or_gt (t - T) 1 with h | h
    · rw [GLUA.rightCutoff_eq_zero h, mul_zero]
    · rw [GLUA.upperCut_eq_one, one_mul]
      have : -1 ≤ 4 * (t - T) / T := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith

/-- Near the window of a piece its cut-offs are one and those of the other piece zero. -/
theorem cuts_eq_of_abs_le {w t : ℝ} {j : Bool} (hT : 4 ≤ T) (hw : 4 * w ≤ T)
    (ht : |t - glueShift T j| ≤ w) (k : Bool) :
    (insCut T k t = if k = j then 1 else 0) ∧ deriv (insCut T k) t = 0 ∧
      (partCut T k t = if k = j then 1 else 0) ∧ deriv (partCut T k) t = 0 ∧
      spliceCut T k t = if k = j then 1 else 0 := by
  have e : t - T = (t - glueShift T j) - GLUA.pieceShift T j := by
    rw [glueShift_eq]; ring
  obtain ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, hne⟩ :=
    GLUA.pieceCut_window (show (0 : ℝ) < T by linarith) hw j ht
  rw [← e] at a₁ a₂ b₁ b₂ hne
  have hd : ∀ f : ℝ → ℝ, deriv (fun t => f (t - T)) t = deriv f (t - T) := fun f =>
    deriv_comp_sub_const ..
  have hs : spliceCut T k t = if k = j then 1 else 0 := by
    obtain ⟨l₁, l₂⟩ := abs_le.1 ht
    cases j <;> cases k <;>
      simp only [glueShift, spliceCut, cond_true, cond_false, if_true, if_false,
        Bool.false_eq_true, Bool.true_eq_false] at l₁ l₂ ⊢
    · exact GLUA.leftCutoff_eq_one (by linarith)
    · exact GLUA.rightCutoff_eq_zero (by linarith)
    · exact GLUA.leftCutoff_eq_zero (by linarith)
    · exact GLUA.rightCutoff_eq_one (by linarith)
  refine ⟨?_, ?_, ?_, ?_, hs⟩
  · by_cases hk : k = j
    · subst hk; simpa [insCut] using a₁
    · simpa [hk, insCut] using (hne k hk).1
  · rw [show insCut T k = fun t => GLUA.pieceCut T k (t - T) from rfl, hd]
    by_cases hk : k = j
    · subst hk; exact a₂
    · exact (hne k hk).2
  · by_cases hk : k = j
    · subst hk; simpa [partCut] using b₁
    · have := GLUA.piecePartition_sum T (t - T)
      rw [if_neg hk, partCut]
      cases j <;> cases k <;> simp_all
  · rw [show partCut T k = fun t => GLUA.piecePartition T k (t - T) from rfl, hd]
    by_cases hk : k = j
    · subst hk; exact b₂
    · have h0 : deriv (GLUA.piecePartition T k) (t - T) = -deriv (GLUA.piecePartition T j) (t - T) := by
        cases j <;> cases k <;>
          first | exact absurd rfl hk | simp [GLUA.piecePartition, GLUA.deriv_lowerCut]
      rw [h0, b₂, neg_zero]

/-- A cut-off that is constant near the windows of the pieces and sees only the piece `k` is a
shift of that piece to the glued strip. -/
theorem IsLongNeck.isShiftCut (hN : IsLongNeck C T) {χ : ℝ → ℝ} (hχ : GLUA.IsCutoff χ) {k : Bool}
    (hwin : ∀ j w t, 4 * w ≤ T → |t - glueShift T j| ≤ w → χ t = if k = j then 1 else 0) :
    IsShiftCut (C k) (gluePunctures C T) χ (glueShift T k) := by
  have hmem : ∀ c, (c ∈ gluePunctures C T ∨ c - glueShift T k ∈ C k) →
      ∃ j, c - glueShift T j ∈ C j := fun c hc => hc.elim exists_of_mem_gluePunctures fun h => ⟨k, h⟩
  refine ⟨hχ, fun c hc t ht => ?_, fun c hne => ⟨fun hc => ?_, mem_gluePunctures_of_mem⟩⟩
  · obtain ⟨j, hj⟩ := hmem c hc
    have hw := hN.bound j _ hj
    rw [hwin j _ c hw.le (by linarith), hwin j _ t hw.le ?_]
    calc |t - glueShift T j| = |(t - c) + (c - glueShift T j)| := by rw [sub_add_sub_cancel]
      _ ≤ |c - glueShift T j| + 1 := (abs_add_le _ _).trans (by linarith)
  · obtain ⟨j, hj⟩ := hmem c (Or.inl hc)
    have hw := hN.bound j _ hj
    rcases eq_or_ne k j with rfl | h
    · exact hj
    · exact absurd (by simpa [h] using hwin j _ c hw.le (by linarith)) hne

theorem IsLongNeck.isShiftCut_ins (hN : IsLongNeck C T) (k : Bool) :
    IsShiftCut (C k) (gluePunctures C T) (insCut T k) (glueShift T k) :=
  hN.isShiftCut (isCutoff_insCut T k) fun _ _ _ hw ht =>
    (cuts_eq_of_abs_le hN.four_le hw ht k).1

theorem IsLongNeck.isShiftCut_part (hN : IsLongNeck C T) (k : Bool) :
    IsShiftCut (C k) (gluePunctures C T) (partCut T k) (glueShift T k) :=
  hN.isShiftCut (isCutoff_partCut T k) fun _ _ _ hw ht =>
    (cuts_eq_of_abs_le hN.four_le hw ht k).2.2.1

theorem IsLongNeck.isShiftCut_splice (hN : IsLongNeck C T) (k : Bool) :
    IsShiftCut (C k) (gluePunctures C T) (spliceCut T k) (glueShift T k) :=
  hN.isShiftCut (isCutoff_spliceCut T k) fun _ _ _ hw ht =>
    (cuts_eq_of_abs_le hN.four_le hw ht k).2.2.2.2

/-- The restriction to the piece `k`. -/
theorem IsLongNeck.isShiftCut_res (hN : IsLongNeck C T) (k : Bool) :
    IsShiftCut (gluePunctures C T) (C k) (fun t => partCut T k (t + glueShift T k))
      (-glueShift T k) :=
  (hN.isShiftCut_part k).symm

/-- The cut-offs of the partition on the glued strip. -/
theorem IsLongNeck.isShiftCut_self (hN : IsLongNeck C T) (k : Bool) :
    IsShiftCut (gluePunctures C T) (gluePunctures C T) (partCut T k) 0 :=
  ⟨isCutoff_partCut T k, fun c hc t ht => (hN.isShiftCut_part k).eq_near c
    (Or.inl (by simpa using hc)) t ht, fun c _ => by simp⟩

/-- Restricting to the pieces and inserting again gives back every class. -/
theorem sum_shiftJets_ins_res {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hN : IsLongNeck C T)
    (ξ : Lp (V × V × V) p (puncturedMeasure (gluePunctures C T))) :
    ∑ k, shiftJets (hN.isShiftCut_ins k) (shiftJets (hN.isShiftCut_res k) ξ) = ξ := by
  have hfun : ∀ k, (fun t => insCut T k t *
      partCut T k (t - glueShift T k + glueShift T k)) = partCut T k := fun k =>
    funext fun t => by rw [sub_add_cancel, insCut_mul_partCut]
  have hone : (fun t => partCut T true t + partCut T false t) = fun _ => 1 :=
    funext (partCut_add T)
  have h1 : IsShiftCut (gluePunctures C T) (gluePunctures C T) (fun _ : ℝ => 1) 0 :=
    ⟨⟨contDiff_const, fun _ => (abs_one).le, 0, fun t => by simp⟩, fun _ _ _ _ => rfl,
      fun c _ => by simp⟩
  have key : ∀ k, shiftJets (hN.isShiftCut_ins k) (shiftJets (hN.isShiftCut_res k) ξ) =
      shiftJets (hN.isShiftCut_self k) ξ := fun k => by
    have h' := hN.isShiftCut_self k
    rw [← hfun k, ← neg_add_cancel (glueShift T k)] at h'
    rw [shiftJets_shiftJets (hN.isShiftCut_res k) (hN.isShiftCut_ins k) h']
    congr! 2
    · exact hfun k
    · exact neg_add_cancel _
  rw [Fintype.sum_bool, key, key,
    shiftJets_add (hN.isShiftCut_self true) (hN.isShiftCut_self false) (hone ▸ h1)]
  calc _ = shiftJets h1 ξ := by congr! 2
    _ = ξ := shiftJets_one h1 ξ

/-- The same for values of the equation. -/
theorem sum_shiftValue_ins_res {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hN : IsLongNeck C T) (f : Lp V p (puncturedMeasure (gluePunctures C T))) :
    ∑ k, shiftValue (hN.isShiftCut_ins k) (shiftValue (hN.isShiftCut_res k) f) = f := by
  have hfun : ∀ k, (fun t => insCut T k t *
      partCut T k (t - glueShift T k + glueShift T k)) = partCut T k := fun k =>
    funext fun t => by rw [sub_add_cancel, insCut_mul_partCut]
  have hone : (fun t => partCut T true t + partCut T false t) = fun _ => 1 :=
    funext (partCut_add T)
  have h1 : IsShiftCut (gluePunctures C T) (gluePunctures C T) (fun _ : ℝ => 1) 0 :=
    ⟨⟨contDiff_const, fun _ => (abs_one).le, 0, fun t => by simp⟩, fun _ _ _ _ => rfl,
      fun c _ => by simp⟩
  have key : ∀ k, shiftValue (hN.isShiftCut_ins k) (shiftValue (hN.isShiftCut_res k) f) =
      shiftValue (hN.isShiftCut_self k) f := fun k => by
    have h' := hN.isShiftCut_self k
    rw [← hfun k, ← neg_add_cancel (glueShift T k)] at h'
    rw [shiftValue_shiftValue (hN.isShiftCut_res k) (hN.isShiftCut_ins k) h']
    congr! 2
    · exact hfun k
    · exact neg_add_cancel _
  rw [Fintype.sum_bool, key, key,
    shiftValue_add (hN.isShiftCut_self true) (hN.isShiftCut_self false) (hone ▸ h1)]
  calc _ = shiftValue h1 f := by congr! 2
    _ = f := shiftValue_one h1 f

end FloerAnalysis.Punctured
