/-
The defect of the corrected bijection in the window of a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Strand
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Tables

/-!
# The defect in the window

Without input, and on a letter of the strand, the corrected bijection carries the operations of
one side of a trident to those of the other, by the tables.

## Main results

* `BorderedKnot.TridentWindow.window_defect_nil`: no input.
* `BorderedKnot.TridentWindow.window_defect_strand`: a letter of the strand.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p u : Bool}

/-- The terms of a list of the window are pure between the states below. -/
theorem isPureList_below {low : Bool} (hup : upAt o 3 T = upOut u (decide (o + 1 ∈ S)))
    (g g' : TridentGen m k o low) (t : Terms) :
    IsPureList o 3 T g.below g'.below
      (pureTerms (upOut u (decide (o + 1 ∈ S))) (bottom low g.code) (bottom low g'.code) t) := by
  rw [g.bottom_code, g'.bottom_code]
  exact isPureList_pureTerms hup _ _ t

/-- States below agree beside the window where the states between the rows do. -/
theorem TridentGen.sameOutside_below_of {low : Bool} {g g' : TridentGen m k o low}
    (h : SameOutside o 3 g.mid.1 g'.mid.1) : SameOutside o 3 g.below.1 g'.below.1 := fun a ha =>
  (g.sameOutside_below a ha).trans ((h a ha).trans (g'.sameOutside_below a ha).symm)

variable (hom : o + 3 ≤ m + 2)
  (hL : (maximumPoints (o + maxPos false) u S).image
    (Equiv.swap (o + crossPos false) (o + crossPos false + 1)) = T)
  (hR : (maximumPoints (o + maxPos true) u S).image
    (Equiv.swap (o + crossPos true) (o + crossPos true + 1)) = T)
include hom

include hL in
/-- The correction in the window. -/
theorem perturbation_eq (g g' : TridentGen m k o false) (h : SameOutside o 3 g.mid.1 g'.mid.1) :
    perturbation T p u g g' =
      winValue T g g' (perturb p u (decide (o + 1 ∈ S)) g.code g'.code) := by
  have hab : g.above = g'.above ↔ aboveBits false g.code.2 = aboveBits false g'.code.2 :=
    (aboveMaximum_eq_iff rfl rfl g.1.2 g'.1.2).trans ⟨fun e => e.2, fun e => ⟨h, e⟩⟩
  rw [perturb, winValue_pureTerms hL, perturbation,
    if_congr (and_congr Iff.rfl (and_congr Iff.rfl hab)) rfl rfl]
  refine (if_congr Iff.rfl ?_ ?_).trans (apply_ite (winValue T g g') _ _ _).symm
  · rw [winValue, outValue_singleton _ _ (TridentGen.sameOutside_below_of h) hom]
    intro a
    by_cases ha : a ∈ spreadGens o 3 (hGens u)
    · obtain ⟨h1, h2, h3⟩ := mem_spreadGens.1 ha
      rw [if_pos ha, spreadWt, if_pos ⟨h1, h2⟩]
      obtain ⟨r, rfl⟩ : ∃ r, a = o + r := ⟨a - o, by omega⟩
      rw [Nat.add_sub_cancel_left] at h3 ⊢
      have key : ∀ u : Bool, ∀ r ∈ [1, 2, 3], genAt (hGens u) r = true →
          2 ≤ wtAt (hWeights u) r := by decide
      exact key u r (by simp; omega) h3
    · rw [if_neg ha]
      exact Nat.zero_le _
  · exact (outValue_nil _ _ _).symm

/-- A product through a middle generator is a sum over the data in the window. -/
theorem sum_middle (g : TridentGen m k o false)
    (F : TridentGen m k o false → SliceAlgebra (m + 2) (k + 1) T)
    (G : Code → SliceAlgebra (m + 2) (k + 1) T)
    (hout : ∀ z, ¬ SameOutside o 3 g.mid.1 z.mid.1 → F z = 0)
    (hval : ∀ z, SameOutside o 3 g.mid.1 z.mid.1 → F z = G z.code)
    (hcount : ∀ d ∈ codes false, G d ≠ 0 →
      count 3 (bottom false g.code) 0 = count 3 (bottom false d) 0) :
    ∑ z, F z = ((codes false).map G).sum := by
  have hsame : ∀ z, F z ≠ 0 → SameOutside o 3 g.mid.1 z.mid.1 := fun z hz => by
    by_contra e
    exact hz (hout z e)
  refine sum_eq_sum_data TridentGen.code _ (by decide) F G
    (fun z z' hz hz' e => TridentGen.ext
      (fun a ha => (hsame z hz a ha).symm.trans (hsame z' hz' a ha)) e)
    (fun z _ => z.code_mem) (fun z hz => hval z (hsame z hz)) fun d hd hne => ?_
  have hc : count 3 (bitsAt o 3 g.mid.1) 0 = count 3 d.2 0 := by
    rw [← count_codes false d hd, ← hcount d hd hne, count_codes false _ g.code_mem]
    rfl
  obtain ⟨z, hz, hzc⟩ := exists_of_code hom g.mid hd hc
  exact ⟨z, hzc, (hval z hz).trans (by rw [hzc])⟩

include hL hR in
/-- The defect without input. -/
theorem window_defect_nil (g g' : TridentGen m k o false) :
    sideOp p false u hL g [] g' + otherOp (!p) u hom hR g [] g' +
        ∑ z, sideOp p false u hL g [] z * perturbation T p u z g' +
        ∑ z, perturbation T p u g z * otherOp (!p) u hom hR z [] g' +
        differential (perturbation T p u g g') = 0 := by
  have hup := upAt_trident hL
  have hzero : ∀ {low : Bool} (x y : TridentGen m k o low) {q : Bool}
      (h : (maximumPoints (o + maxPos low) u S).image
        (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T),
      ¬ SameOutside o 3 x.mid.1 y.mid.1 → sideOp q low u h x [] y = 0 := fun x y q h hn => by
    rw [sideOp_eq h, if_neg fun e => hn (by rw [TridentGen.mid, e.2]; exact fun _ _ => Iff.rfl),
      zero_add, maxOp_nil_of_not _ _ hn, map_zero, zero_add]
    simp only [splitSum]
    rw [Finset.sum_eq_zero fun z _ => ?_, map_zero]
    by_cases h1 : SameOutside o 3 x.mid.1 z.1.1
    · rw [maxOp_nil_of_not z _ fun h2 => hn fun a ha => (h1 a ha).trans (h2 a ha)]
      simp [extend_zero_fun]
    · rw [maxOp_nil_of_not _ _ h1, map_zero]
  have hflip : ∀ {z z' : TridentGen m k o false}, SameOutside o 3 z.mid.1 z'.mid.1 ↔
      SameOutside o 3 (flipSide hom z).mid.1 (flipSide hom z').mid.1 := fun {z z'} => by
    obtain ⟨-, -, h1, -⟩ := flipSide_spec hom z
    obtain ⟨-, -, h2, -⟩ := flipSide_spec hom z'
    exact ⟨fun h a ha => (h1 a ha).symm.trans ((h a ha).trans (h2 a ha)),
      fun h a ha => (h1 a ha).trans ((h a ha).trans (h2 a ha).symm)⟩
  have hpert : ∀ z z' : TridentGen m k o false, ¬ SameOutside o 3 z.mid.1 z'.mid.1 →
      perturbation T p u z z' = 0 := fun z z' hn => by
    rw [perturbation, if_neg fun e => hn ((aboveMaximum_eq_iff rfl rfl _ _).1 e.2.2).1]
  have hG : ∀ z z' : TridentGen m k o false, SameOutside o 3 z.mid.1 z'.mid.1 →
      otherOp (!p) u hom hR z [] z' = winValue T z z'
        (noInput (!p) true u (decide (o + 1 ∈ S)) (partner z.code) (partner z'.code)) := by
    intro z z' h
    obtain ⟨hb, -, -, hc⟩ := flipSide_spec hom z
    obtain ⟨hb', -, -, hc'⟩ := flipSide_spec hom z'
    rw [otherOp, sideOp_nil hR hom _ _ (hflip.1 h), winValue, hb, hb', hc, hc']
  by_cases hgg : SameOutside o 3 g.mid.1 g'.mid.1
  swap
  · rw [hzero g g' hL hgg, otherOp, hzero _ _ hR (fun h => hgg (hflip.2 h)),
      hpert g g' hgg, map_zero, Finset.sum_eq_zero fun z _ => ?_,
      Finset.sum_eq_zero fun z _ => ?_]
    · simp
    · by_cases h1 : SameOutside o 3 g.mid.1 z.mid.1
      · rw [otherOp, hzero _ _ hR fun h2 => hgg fun a ha => (h1 a ha).trans (hflip.2 h2 a ha),
          mul_zero]
      · rw [hpert _ _ h1, zero_mul]
    · by_cases h1 : SameOutside o 3 g.mid.1 z.mid.1
      · rw [hpert _ _ fun h2 => hgg fun a ha => (h1 a ha).trans (h2 a ha), mul_zero]
      · rw [hzero _ _ hL h1, zero_mul]
  have hzg : ∀ z : TridentGen m k o false, SameOutside o 3 g.mid.1 z.mid.1 →
      SameOutside o 3 z.mid.1 g'.mid.1 := fun z h a ha => (h a ha).symm.trans (hgg a ha)
  have hlist : ∀ l : Terms, winValue T g g' (pureTerms (upOut u (decide (o + 1 ∈ S)))
      (bottom false g.code) (bottom false g'.code) l) = winValue T g g' l :=
    winValue_pureTerms hL g g'
  have heq : winValue T g g' (defectNone p u (decide (o + 1 ∈ S)) g.code g'.code) = 0 :=
    outValue_eq_zero_of_isEven (isPureList_below hup g g' _)
      (isEven_defectNone p u _ _ g.code_mem _ g'.code_mem)
  rw [defectNone, hlist] at heq
  simp only [winValue, outValue_append, outValue_flatMap] at heq
  have hpp : IsPureList o 3 T g.below g'.below
      (perturb p u (decide (o + 1 ∈ S)) g.code g'.code) := isPureList_below hup g g' _
  rw [sideOp_nil hL hom g g' hgg, hG g g' hgg, perturbation_eq hom hL g g' hgg, winValue, winValue,
    winValue, differential_outValue hom (TridentGen.sameOutside_below_of hgg) hpp,
    sum_middle hom g _ (fun d => winValue T g g'
      (mulTerms (noInput p false u (decide (o + 1 ∈ S)) g.code d)
        (perturb p u (decide (o + 1 ∈ S)) d g'.code)))
      (fun z hz => by rw [hzero _ _ hL hz, zero_mul]) (fun z hz => ?_) (fun d _ hd => ?_),
    sum_middle hom g _ (fun d => winValue T g g'
      (mulTerms (perturb p u (decide (o + 1 ∈ S)) g.code d)
        (noInput (!p) true u (decide (o + 1 ∈ S)) (partner d) (partner g'.code))))
      (fun z hz => by rw [hpert _ _ hz, zero_mul]) (fun z hz => ?_) (fun d _ hd => ?_)]
  · exact heq
  · rw [perturbation_eq hom hL g z hz, hG z g' (hzg z hz)]
    refine outValue_mul hom (TridentGen.sameOutside_below_of hz)
      (TridentGen.sameOutside_below_of (hzg z hz)) (isPureList_below hup _ _ _) ?_
    obtain ⟨hb, -, -, hc⟩ := flipSide_spec hom z
    obtain ⟨hb', -, -, hc'⟩ := flipSide_spec hom g'
    have := isPureList_below (upAt_trident hR) (flipSide hom z) (flipSide hom g')
    simp only [hc, hc', hb, hb'] at this
    exact this _
  · have hne : perturb p u (decide (o + 1 ∈ S)) g.code d ≠ [] := fun e => hd (by
      rw [mulTerms, e, List.flatMap_nil, winValue, outValue_nil])
    exact count_eq_of_pureTerms_ne_nil hne
  · rw [sideOp_nil hL hom g z hz, perturbation_eq hom hL z g' (hzg z hz)]
    exact outValue_mul hom (TridentGen.sameOutside_below_of hz)
      (TridentGen.sameOutside_below_of (hzg z hz)) (isPureList_below hup _ _ _)
      (isPureList_below hup _ _ _)
  · have hne : noInput p false u (decide (o + 1 ∈ S)) g.code d ≠ [] := fun e => hd (by
      rw [mulTerms, e, List.flatMap_nil, winValue, outValue_nil])
    exact count_eq_of_pureTerms_ne_nil hne

omit hom in
/-- A letter is read only between the states above. -/
theorem sideMap_place_eq_zero {low : Bool} {q : Bool} (hS : S ⊆ Finset.Icc 1 m)
    (hom : o + 3 ≤ m + 2)
    (h : (maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)
    (g g' : TridentGen m k o low) {n w : ℕ} {x y : IdemState m k} {V : List ℕ} {J : List Bool}
    (hne : ¬ (g.above = x ∧ g'.above = y)) :
    sideMap h q g g' (place n w x y V J) = 0 := by
  rw [place, elemOf]
  rcases hq : PureElement.ofData (S := S) x y
      (fun t => spreadWt n w V t - if t ∈ spreadGens n w J then 2 else 0) (spreadGens n w J) with
    _ | a
  · simp [ofOption]
  · rw [ofOption, sideMap_basisElem]
    refine sideOp_single_eq_zero h hS hom g g' a fun e => hne ?_
    exact ⟨e.1.symm.trans (PureElement.data_of_ofData hq).1,
      e.2.symm.trans (PureElement.data_of_ofData hq).2.1⟩

include hL hR in
/-- The defect on a letter of the strand. -/
theorem window_defect_strand (hS : S ⊆ Finset.Icc 1 m) (x y : IdemState m k) {v : ℕ} {b : Bool}
    (hv : v = 1 ∧ b = false ∨ v = 2) (g g' : TridentGen m k o false) :
    sideMap hL p g g' (place o 1 x y [v] [b]) +
          sideMap hR (!p) (flipSide hom g) (flipSide hom g') (place o 1 x y [v] [b]) +
        ∑ z, sideMap hL p g z (place o 1 x y [v] [b]) * perturbation T p u z g' +
      ∑ z, perturbation T p u g z *
        sideMap hR (!p) (flipSide hom z) (flipSide hom g') (place o 1 x y [v] [b]) = 0 := by
  have hup := upAt_trident hL
  have hab : ∀ z : TridentGen m k o false, (flipSide hom z).above = z.above := fun z =>
    (flipSide_spec hom z).2.1
  by_cases hxy : g.above = x ∧ g'.above = y
  swap
  · rw [sideMap_place_eq_zero hS hom hL g g' hxy, sideMap_place_eq_zero hS hom hR _ _
      (by rwa [hab, hab]), Finset.sum_eq_zero fun z _ => ?_, Finset.sum_eq_zero fun z _ => ?_]
    · simp
    · unfold perturbation
      split_ifs with e
      · rw [sideMap_place_eq_zero hS hom hR _ _ (by
          rw [hab, hab]
          exact fun e' => hxy ⟨e.2.2.trans e'.1, e'.2⟩), mul_zero]
      · exact zero_mul _
    · unfold perturbation
      split_ifs with e
      · rw [sideMap_place_eq_zero hS hom hL _ _ fun e' => hxy ⟨e'.1, e.2.2.symm.trans e'.2⟩,
          zero_mul]
      · exact mul_zero _
  obtain ⟨rfl, rfl⟩ := hxy
  by_cases hso : SameOutside o 1 g.above.1 g'.above.1
  swap
  · rw [show (place o 1 g.above g'.above [v] [b] : SliceAlgebra m k S) = 0 from
      by_contra fun e => hso (sameOutside_of_place_ne_zero e)]
    simp
  have hgg : SameOutside o 3 g.mid.1 g'.mid.1 := (sameOutside_above_iff rfl rfl _ _).1 hso
  have hflip : ∀ {z z' : TridentGen m k o false}, SameOutside o 3 z.mid.1 z'.mid.1 →
      SameOutside o 3 (flipSide hom z).mid.1 (flipSide hom z').mid.1 := fun {z z'} h a ha => by
    obtain ⟨-, -, h1, -⟩ := flipSide_spec hom z
    obtain ⟨-, -, h2, -⟩ := flipSide_spec hom z'
    exact (h1 a ha).symm.trans ((h a ha).trans (h2 a ha))
  have hF : ∀ z z' : TridentGen m k o false, SameOutside o 3 z.mid.1 z'.mid.1 →
      sideMap hL p z z' (place o 1 z.above z'.above [v] [b]) = winValue T z z'
        (onLetter p false u (decide (o + 1 ∈ S)) v b z.code z'.code) := fun z z' h =>
    sideMap_strand hL hom z z' h hv
  have hG : ∀ z z' : TridentGen m k o false, SameOutside o 3 z.mid.1 z'.mid.1 →
      sideMap hR (!p) (flipSide hom z) (flipSide hom z') (place o 1 z.above z'.above [v] [b]) =
        winValue T z z'
          (onLetter (!p) true u (decide (o + 1 ∈ S)) v b (partner z.code) (partner z'.code)) := by
    intro z z' h
    obtain ⟨hb, -, -, hc⟩ := flipSide_spec hom z
    obtain ⟨hb', -, -, hc'⟩ := flipSide_spec hom z'
    rw [← hab z, ← hab z', sideMap_strand hR hom _ _ (hflip h) hv, winValue, hb, hb', hc, hc']
  have hzg : ∀ z : TridentGen m k o false, SameOutside o 3 g.mid.1 z.mid.1 →
      SameOutside o 3 z.mid.1 g'.mid.1 := fun z h a ha => (h a ha).symm.trans (hgg a ha)
  have hvb : (v, b) ∈ [(1, false), (2, false), (2, true)] := by
    rcases hv with ⟨rfl, rfl⟩ | rfl <;> (try cases b) <;> simp
  have heq : winValue T g g'
      (defectLetter p u (decide (o + 1 ∈ S)) v b g.code g'.code) = 0 :=
    outValue_eq_zero_of_isEven (isPureList_below hup g g' _)
      (isEven_defectLetter p u _ (v, b) hvb _ g.code_mem _ g'.code_mem)
  rw [defectLetter, winValue_pureTerms hL] at heq
  simp only [winValue, outValue_append, outValue_flatMap] at heq
  rw [hF g g' hgg, hG g g' hgg,
    sum_middle hom g _ (fun d => winValue T g g'
      (mulTerms (onLetter p false u (decide (o + 1 ∈ S)) v b g.code d)
        (perturb p u (decide (o + 1 ∈ S)) d g'.code)))
      (fun z hz => ?_) (fun z hz => ?_) (fun d _ hd => ?_),
    sum_middle hom g _ (fun d => winValue T g g'
      (mulTerms (perturb p u (decide (o + 1 ∈ S)) g.code d)
        (onLetter (!p) true u (decide (o + 1 ∈ S)) v b (partner d) (partner g'.code))))
      (fun z hz => ?_) (fun z hz => ?_) (fun d _ hd => ?_)]
  · exact heq
  · rw [perturbation, if_neg fun e => hz ((aboveMaximum_eq_iff rfl rfl _ _).1 e.2.2).1, zero_mul]
  · rw [perturbation_eq hom hL g z hz]
    by_cases hz' : g.above = z.above
    · rw [hz', hG z g' (hzg z hz)]
      refine outValue_mul hom (TridentGen.sameOutside_below_of hz)
        (TridentGen.sameOutside_below_of (hzg z hz)) (isPureList_below hup _ _ _) ?_
      obtain ⟨hb, -, -, hc⟩ := flipSide_spec hom z
      obtain ⟨hb', -, -, hc'⟩ := flipSide_spec hom g'
      have := isPureList_below (upAt_trident hR) (flipSide hom z) (flipSide hom g')
      simp only [hc, hc', hb, hb'] at this
      exact this _
    · have hne : perturb p u (decide (o + 1 ∈ S)) g.code z.code = [] := by
        rw [perturb, if_neg fun e => hz' ((aboveMaximum_eq_iff rfl rfl g.1.2 z.1.2).2 ⟨hz, e.2.2⟩)]
        rfl
      simp [hne, mulTerms, winValue, outValue_nil]
  · have hne : perturb p u (decide (o + 1 ∈ S)) g.code d ≠ [] := fun e => hd (by
      rw [mulTerms, e, List.flatMap_nil, winValue, outValue_nil])
    exact count_eq_of_pureTerms_ne_nil hne
  · by_cases hz' : z.above = g'.above
    · have hz'' : ¬ SameOutside o 1 g.above.1 g'.above.1 := fun _ =>
        hz fun a ha => ((hgg a ha).trans
          (((aboveMaximum_eq_iff rfl rfl z.1.2 g'.1.2).1 hz').1 a ha).symm)
      exact absurd hso hz''
    · rw [sideMap_place_eq_zero hS hom hL _ _ fun e => hz' e.2, zero_mul]
  · rw [perturbation_eq hom hL z g' (hzg z hz)]
    by_cases hz' : z.above = g'.above
    · rw [← hz', hF g z hz]
      exact outValue_mul hom (TridentGen.sameOutside_below_of hz)
        (TridentGen.sameOutside_below_of (hzg z hz)) (isPureList_below hup _ _ _)
        (isPureList_below hup _ _ _)
    · have hne : perturb p u (decide (o + 1 ∈ S)) z.code g'.code = [] := by
        rw [perturb, if_neg fun e => hz'
          ((aboveMaximum_eq_iff rfl rfl z.1.2 g'.1.2).2 ⟨hzg z hz, e.2.2⟩)]
        rfl
      have hnil : mulTerms (onLetter p false u (decide (o + 1 ∈ S)) v b g.code z.code) [] = [] :=
        List.flatMap_eq_nil_iff.2 fun _ _ => rfl
      simp [hne, hnil, winValue, outValue_nil]
  · have hne : onLetter p false u (decide (o + 1 ∈ S)) v b g.code d ≠ [] := fun e => hd (by
      rw [mulTerms, e, List.flatMap_nil, winValue, outValue_nil])
    exact count_eq_of_pureTerms_ne_nil hne

end BorderedKnot.TridentWindow
