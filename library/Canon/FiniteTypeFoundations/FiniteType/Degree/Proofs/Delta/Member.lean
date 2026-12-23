/-
A member of the class of a word with a band of straight strands between two parts of the word.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.StandardRealised
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.NormalForm
import Canon.Lemmas.Tangle.Ribbon.SlabSplit
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.LevelCut
import Canon.Lemmas.Tangle.MorseWordInvariance
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.ProductClass

/-!
# A member with a window

Every framed tangle with standard ends in the class of a word which has two parts is isotopic to
a blackboard tangle with standard ends in which straight vertical strands run through a band
between the two parts, some neighbouring ones of them equally spaced.

## Main results

* `FiniteTypeFoundations.exists_windowMember`.
-/

open Set TangleB
open Autonomous.WordCat (Slab IsPath)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {a c : ℕ}

/-- A word which has two parts is read below and above some regular level. -/
theorem exists_cut_append {T : TangleB a c} {W₁ W₂ : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord (W₁ ++ W₂)) :
    ∃ (ζ : ℝ) (l : List Bool), 0 < ζ ∧ ζ < T.height ∧ T.IsLevelWord 0 T.width ζ l ∧
      T.IsWordIn 0 T.width 0 ζ [] W₁ ∧ T.IsWordIn 0 T.width ζ T.height [] W₂ := by
  obtain ⟨zs, ws, hpw, hmem, hitems, hflat, hreg⟩ := h
  have hlen : ∀ {zs : List ℝ} {ws : List (List (Slab RibbonCat.sig))},
      List.Forall₂ (T.IsItemAt 0 T.width []) zs ws → ws.flatten.length = zs.length := by
    intro zs ws h'
    induction h' with
    | nil => rfl
    | cons hi _ ih =>
      obtain ⟨s, -, rfl⟩ := isItemAt_nil_iff.1 hi
      simp [ih]
  set n := W₁.length
  have h1 := List.forall₂_take n hitems
  have h2 := List.forall₂_drop n hitems
  have hn : n ≤ zs.length := by
    rw [← hlen hitems, ← hflat]
    simp [n]
  have hf1 : (ws.take n).flatten.length = n := by
    rw [hlen h1, List.length_take, min_eq_left hn]
  have hsplit : (ws.take n).flatten = W₁ ∧ (ws.drop n).flatten = W₂ := by
    have e : (ws.take n).flatten ++ (ws.drop n).flatten = W₁ ++ W₂ := by
      rw [← List.flatten_append, List.take_append_drop, hflat]
    exact List.append_inj e hf1
  have hcat := List.take_append_drop n zs
  have hlt : ∀ z ∈ zs.take n, ∀ z' ∈ zs.drop n, z < z' := by
    rw [← hcat, List.pairwise_append] at hpw
    exact hpw.2.2
  let A := insert (0 : ℝ) (zs.take n).toFinset
  let B := insert T.height (zs.drop n).toFinset
  obtain ⟨lo, hlo, hlo'⟩ := A.exists_max_image id ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨hi, hhi, hhi'⟩ := B.exists_min_image id ⟨_, Finset.mem_insert_self _ _⟩
  have hlt' : lo < hi := by
    simp only [A, B, Finset.mem_insert, List.mem_toFinset] at hlo hhi
    rcases hlo with rfl | hlo <;> rcases hhi with rfl | hhi
    · exact T.height_pos
    · exact (hmem hi (List.mem_of_mem_drop hhi)).1
    · exact (hmem lo (List.mem_of_mem_take hlo)).2
    · exact hlt lo hlo hi hhi
  have hb1 : ∀ z ∈ zs.take n, z ≤ lo := fun z hz => hlo' z (by simp [A, hz])
  have hb2 : ∀ z ∈ zs.drop n, hi ≤ z := fun z hz => hhi' z (by simp [B, hz])
  have hlo0 : 0 ≤ lo := hlo' 0 (Finset.mem_insert_self _ _)
  have hhiH : hi ≤ T.height := hhi' _ (Finset.mem_insert_self _ _)
  obtain ⟨ζ, hζ1, hζ2⟩ : ∃ ζ, lo < ζ ∧ ζ < hi := exists_between hlt'
  have hmem' : ∀ z, z ∈ zs ↔ z ∈ zs.take n ∨ z ∈ zs.drop n := fun z => by
    conv_lhs => rw [← hcat]
    exact List.mem_append
  have hnot : ζ ∉ zs := fun hm => by
    rcases (hmem' ζ).1 hm with hm | hm
    · linarith [hb1 ζ hm]
    · linarith [hb2 ζ hm]
  obtain ⟨⟨l, hl⟩, -⟩ := hreg ζ ⟨by linarith, by linarith⟩ hnot
  refine ⟨ζ, l, by linarith, by linarith, hl,
    ⟨zs.take n, ws.take n, hpw.sublist (List.take_sublist n zs), fun z hz =>
      ⟨(hmem z (List.mem_of_mem_take hz)).1, by linarith [hb1 z hz]⟩, h1, hsplit.1.symm,
      fun z hz hzn => hreg z ⟨hz.1, by linarith [hz.2]⟩ fun hm => ?_⟩,
    ⟨zs.drop n, ws.drop n, hpw.sublist (List.drop_sublist n zs), fun z hz =>
      ⟨by linarith [hb2 z hz], (hmem z (List.mem_of_mem_drop hz)).2⟩, h2, hsplit.2.symm,
      fun z hz hzn => hreg z ⟨by linarith [hz.1], hz.2⟩ fun hm => ?_⟩⟩
  · rcases (hmem' z).1 hm with hm | hm
    · exact hzn hm
    · linarith [hb2 z hm, hz.2]
  · rcases (hmem' z).1 hm with hm | hm
    · linarith [hb1 z hm, hz.1]
    · exact hzn hm

/-- **Straight lines near a vertical level.**  Near a regular level at which it is vertical a
tangle is the row of vertical lines through the points of the level. -/
theorem exists_forall_mem_orientedCarrier_iff {T : TangleB a c} {ζ : ℝ} (hv : T.IsVerticalAt ζ)
    (hζ : 0 < ζ ∧ ζ < T.height) {l : List Bool} (hl : T.IsLevelWord 0 T.width ζ l) :
    ∃ η, 0 < η ∧ η < ζ ∧ ζ + η < T.height ∧ ∃ x : Fin l.length → ℝ, StrictMono x ∧
      (∀ i, x i ∈ Ioo 0 T.width) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
        (q ∈ T.orientedCarrier ↔ ∃ i, ∃ k : ℝ, 0 < k ∧
          q = ((x i, 0, q.1.2.2), (0, 0, if l[i] then -k else k))) := by
  obtain ⟨δ, hδ, H⟩ := id hv
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η, 0 < η ∧ η < δ ∧ η < ζ ∧ ζ + η < T.height := by
    obtain ⟨η, h0, h1⟩ := exists_between (show 0 < min δ (min ζ (T.height - ζ)) from
      lt_min hδ (lt_min hζ.1 (sub_pos.2 hζ.2)))
    simp only [lt_min_iff] at h1
    exact ⟨η, h0, h1.1, h1.2.1, by linarith [h1.2.2]⟩
  have hva : ∀ z, |z - ζ| ≤ η → T.IsVerticalAt z := fun z hz => ⟨δ - η, by linarith, fun j hj hj' =>
    H j hj (by linarith [abs_sub_le j.1.2.2 z ζ])⟩
  have hband : ∀ κ : Fin a ⊕ Fin c, ∀ t ∈ familyDomain κ,
      |(T.comp κ t).2.2 - ζ| ≤ η → (T.comp κ t).2.1 = 0 ∧ (deriv (T.comp κ) t).1 = 0 ∧
        (deriv (T.comp κ) t).2.1 = 0 ∧ (deriv (T.comp κ) t).2.2 ≠ 0 := fun κ t ht hz => by
    obtain ⟨h1, h2, h3⟩ := H _ (T.comp_mem_jets κ ht) (lt_of_le_of_lt hz hη1)
    exact ⟨h1, h2, h3, fun h0 => T.comp_deriv_ne_zero_of_mem_familyDomain ht
      (Prod.ext h2 (Prod.ext h3 h0))⟩
  have hnocirc : ¬ ∃ j, ∀ t, (T.circle j t).2.2 ∈ Ioo (ζ - η) (ζ + η) := by
    rintro ⟨j, hj⟩
    have hper : Function.Periodic (fun t => (T.comp (Sum.inr j) t).2.2) 1 := fun t => by
      show (T.circle j (t + 1)).2.2 = (T.circle j t).2.2
      rw [T.circle_periodic j t]
    obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero
      (f' := fun t => (deriv (T.comp (Sum.inr j)) t).2.2)
      (zero_lt_one (α := ℝ)) (T.contDiff_comp_height (Sum.inr j)).continuous.continuousOn
      (by simpa using (hper 0).symm) fun t _ => T.hasDerivAt_comp_height _ t
    refine (hband (Sum.inr j) t (mem_univ _) ?_).2.2.2 ht
    exact abs_le.2 ⟨by linarith [(hj t).1, (show (T.comp (Sum.inr j) t).2.2 = (T.circle j t).2.2
      from rfl)], by linarith [(hj t).2, (show (T.comp (Sum.inr j) t).2.2 = (T.circle j t).2.2
      from rfl)]⟩
  -- on a piece the line is straight and monotone
  have hpiece : ∀ (κ : Fin a ⊕ Fin c) (s t : ℝ), T.IsPiece (ζ - η) (ζ + η) (κ, s, t) →
      ∃ up : Bool, ∀ z ∈ Icc (ζ - η) (ζ + η), ∃ u ∈ Icc s t, (T.comp κ u).2.2 = z ∧
        ∀ u' ∈ Icc s t, (T.comp κ u').2.1 = 0 ∧ (T.comp κ u').1 = (T.comp κ u).1 ∧
          (deriv (T.comp κ) u').1 = 0 ∧ (deriv (T.comp κ) u').2.1 = 0 ∧
          if up then 0 < (deriv (T.comp κ) u').2.2 else (deriv (T.comp κ) u').2.2 < 0 := by
    intro κ s t hp
    have hst : s < t := hp.1.1
    have hin : ∀ u ∈ Icc s t, |(T.comp κ u).2.2 - ζ| ≤ η := fun u hu => by
      rcases eq_or_lt_of_le hu.1 with rfl | hs
      · rcases hp.1.2.1 with e | e <;> simp only at e <;> rw [e, abs_le] <;>
          constructor <;> linarith
      rcases eq_or_lt_of_le hu.2 with rfl | ht
      · rcases hp.1.2.2.1 with e | e <;> simp only at e <;> rw [e, abs_le] <;>
          constructor <;> linarith
      · have := hp.1.2.2.2 u ⟨hs, ht⟩
        exact abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    have hprop := fun u hu => hband κ u (hp.mem_familyDomain hu) (hin u hu)
    have hd : ∀ u, HasDerivAt (fun t => (T.comp κ t).1) (deriv (T.comp κ) u).1 u := fun u =>
      (hasDerivAt_coords ((T.comp_contDiff κ).differentiable (by simp) u).hasDerivAt).1
    have hconst : ∀ u ∈ Icc s t, (T.comp κ u).1 = (T.comp κ s).1 :=
      constant_of_has_deriv_right_zero (fun u _ => (hd u).continuousAt.continuousWithinAt)
        fun u hu => by
          have := (hd u).hasDerivWithinAt (s := Ici u)
          rwa [(hprop u (Ico_subset_Icc_self hu)).2.1] at this
    have hc : ContinuousOn (fun u => (deriv (T.comp κ) u).2.2) (Icc s t) :=
      ((contDiff_infty_iff_deriv.1 (T.comp_contDiff κ)).2.continuous.snd.snd).continuousOn
    obtain ⟨up, hup⟩ : ∃ up : Bool, ∀ u ∈ Icc s t,
        if up then 0 < (deriv (T.comp κ) u).2.2 else (deriv (T.comp κ) u).2.2 < 0 := by
      rcases lt_or_gt_of_ne (hprop s (left_mem_Icc.2 hst.le)).2.2.2 with h0 | h0
      · refine ⟨false, fun u hu => ?_⟩
        by_contra hneg
        simp at hneg
        obtain ⟨v, hv', hv0⟩ := intermediate_value_Icc hu.1 (hc.mono (Icc_subset_Icc_right hu.2))
          (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, hneg⟩)
        exact (hprop v ⟨hv'.1, hv'.2.trans hu.2⟩).2.2.2 hv0
      · refine ⟨true, fun u hu => ?_⟩
        by_contra hneg
        simp at hneg
        obtain ⟨v, hv', hv0⟩ := intermediate_value_Icc' hu.1 (hc.mono (Icc_subset_Icc_right hu.2))
          (show (0 : ℝ) ∈ Icc _ _ from ⟨hneg, h0.le⟩)
        exact (hprop v ⟨hv'.1, hv'.2.trans hu.2⟩).2.2.2 hv0
    have hzc : ContinuousOn (fun u => (T.comp κ u).2.2) (uIcc s t) :=
      (T.contDiff_comp_height κ).continuous.continuousOn
    have hne : (T.comp κ s).2.2 ≠ (T.comp κ t).2.2 := fun e => by
      obtain ⟨v, hv', hv0⟩ := exists_hasDerivAt_eq_zero hst
        (T.contDiff_comp_height κ).continuous.continuousOn e
        fun u _ => T.hasDerivAt_comp_height κ u
      exact (hprop v (Ioo_subset_Icc_self hv')).2.2.2 hv0
    refine ⟨up, fun z hz => ?_⟩
    obtain ⟨u, hu, hzu⟩ := intermediate_value_uIcc hzc
      (show z ∈ uIcc (T.comp κ s).2.2 (T.comp κ t).2.2 by
        rcases hp.1.2.1 with e | e <;> rcases hp.1.2.2.1 with e' | e' <;> simp only at e e' <;>
          first
          | exact absurd (e.trans e'.symm) hne
          | (rw [e, e', mem_uIcc]; first | exact Or.inl hz | exact Or.inr hz))
    rw [uIcc_of_le hst.le] at hu
    exact ⟨u, hu, hzu, fun u' hu' => ⟨(hprop u' hu').1,
      (hconst u' hu').trans (hconst u hu).symm, (hprop u' hu').2.1, (hprop u' hu').2.2.1,
      hup u' hu'⟩⟩
  have hmove : ∀ q ∈ T.orientedCarrier, |q.1.2.2 - ζ| ≤ η → ∀ z ∈ Icc (ζ - η) (ζ + η),
      ∀ k : ℝ, 0 < k → ((q.1.1, 0, z), (0, 0, if 0 < q.2.2.2 then k else -k)) ∈
        T.orientedCarrier ∧ q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 ≠ 0 := by
    intro q hq hqz z hz k hk
    obtain ⟨κ, τ, hτ, k', hk', rfl⟩ := T.mem_orientedCarrier_iff_comp.1 hq
    rcases exists_isPiece_of_mem_Icc (z₀ := ζ - η) (z₁ := ζ + η) (by linarith) (by linarith)
        hη3.le (hva _ (by simp [abs_of_pos hη])) (hva _ (by simp [abs_of_pos hη])) hτ
        (show (T.comp κ τ).2.2 ∈ Icc (ζ - η) (ζ + η) from
          ⟨by linarith [(abs_le.1 hqz).1], by linarith [(abs_le.1 hqz).2]⟩)
      with ⟨j, -, hj⟩ | ⟨s, t, n, hp, hn, hτn⟩
    · exact absurd ⟨j, hj⟩ hnocirc
    obtain ⟨up, hupz⟩ := hpiece κ s t hp
    obtain ⟨u, hu, huz, hall⟩ := hupz z hz
    obtain ⟨e1, e2⟩ := T.comp_sub_int κ τ hn
    obtain ⟨a1, a2, a3, a4, a5⟩ := hall _ hτn
    obtain ⟨b1, -, b3, b4, b5⟩ := hall u hu
    rw [e1] at a1 a2
    rw [e2] at a3 a4 a5
    have hd0 : (deriv (T.comp κ) τ).2.2 ≠ 0 := by
      cases up <;> simp at a5 <;> linarith [a5]
    refine ⟨?_, a1, by simp [a3], by simp [a4], by simp [hk'.ne', hd0]⟩
    have hd : 0 < k / |(deriv (T.comp κ) u).2.2| := div_pos hk (abs_pos.2 (by
      cases up <;> simp at b5 <;> linarith [b5]))
    refine T.mem_orientedCarrier_iff_comp.2 ⟨κ, u, hp.mem_familyDomain hu, _, hd, ?_⟩
    refine Prod.ext (Prod.ext a2 (Prod.ext b1.symm huz.symm)) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp [b3]
    · simp [b4]
    · cases up <;> simp at a5 b5
      · have hneg : ¬ 0 < k' * (deriv (T.comp κ) τ).2.2 := by nlinarith
        simp only [Prod.smul_snd, smul_eq_mul, hneg, if_false, abs_of_neg b5]
        field_simp [b5.ne]
      · have hpos : 0 < k' * (deriv (T.comp κ) τ).2.2 := mul_pos hk' a5
        simp only [Prod.smul_snd, smul_eq_mul, hpos, if_true, abs_of_pos b5]
        field_simp [b5.ne']
  obtain ⟨-, js, hjs, hpw, hne, rfl⟩ := hl
  have hlen : (jetSigns js).length = js.length := List.length_map _
  have hi' : ∀ i : Fin (jetSigns js).length, i.1 < js.length := fun i => i.2.trans_eq hlen
  have hsign : ∀ i : Fin (jetSigns js).length,
      (jetSigns js)[i] = decide ((js[i.1]'(hi' i)).2.2.2 < 0) := fun i => by
    rw [Fin.getElem_fin]; exact List.getElem_map _
  refine ⟨η, hη, hη2, hη3, fun i => (js[i.1]'(hi' i)).1.1, fun i k hik => ?_, fun i => ?_,
    fun q hq => ⟨fun hqc => ?_, ?_⟩⟩
  · exact List.pairwise_iff_getElem.1 hpw _ _ _ _ (Fin.lt_def.1 hik)
  · obtain ⟨-, -, h0, h1⟩ := (hjs _).1 (List.getElem_mem (hi' i))
    exact ⟨h0, h1⟩
  · obtain ⟨hm, hy, hx', hy', hz'⟩ :=
      hmove q hqc hq.le ζ ⟨by linarith, by linarith⟩ 1 one_pos
    obtain ⟨κ, t, ht, k, hk, e⟩ := T.mem_orientedCarrier_iff_comp.1 hm
    have hjm : (T.comp κ t, deriv (T.comp κ) t) ∈ js := (hjs _).2
      ⟨T.comp_mem_jets κ ht, (congrArg (fun q => q.1.2.2) e).symm,
        (T.comp_fst_mem_Ioo ht).1, (T.comp_fst_mem_Ioo ht).2⟩
    obtain ⟨i, hi, hje⟩ := List.getElem_of_mem hjm
    refine ⟨⟨i, hi.trans_eq hlen.symm⟩, |q.2.2.2|, abs_pos.2 hz', ?_⟩
    have ex : q.1.1 = (T.comp κ t).1 := congrArg (fun q => q.1.1) e
    have ez : (if 0 < q.2.2.2 then (1 : ℝ) else -1) = k * (deriv (T.comp κ) t).2.2 :=
      congrArg (fun q => q.2.2.2) e
    refine Prod.ext (Prod.ext ?_ (Prod.ext hy rfl)) (Prod.ext hx' (Prod.ext hy' ?_))
    · simp only [hje]
      exact ex
    · rw [hsign]
      simp only [hje, decide_eq_true_eq]
      by_cases hpos : 0 < q.2.2.2
      · rw [if_pos hpos] at ez
        rw [if_neg (by nlinarith : ¬ (deriv (T.comp κ) t).2.2 < 0), abs_of_pos hpos]
      · rw [if_neg hpos] at ez
        rw [if_pos (by nlinarith : (deriv (T.comp κ) t).2.2 < 0),
          abs_of_nonpos (not_lt.1 hpos), neg_neg]
  · rintro ⟨i, k, hk, e⟩
    obtain ⟨hjet, hjz, -, -⟩ := (hjs _).1 (List.getElem_mem (hi' i))
    set j := js[i.1]'(hi' i)
    have hjd : j.2.2.2 ≠ 0 := hne j (List.getElem_mem _)
    obtain ⟨hm, -⟩ := hmove j (T.jets_subset_orientedCarrier hjet) (by simp [hjz, hη.le]) q.1.2.2
      ⟨by linarith [(abs_lt.1 hq).1], by linarith [(abs_lt.1 hq).2]⟩ k hk
    rw [e]
    convert hm using 3
    rw [hsign]
    simp only [decide_eq_true_eq]
    by_cases hpos : 0 < j.2.2.2
    · rw [if_pos hpos, if_neg (by linarith : ¬ j.2.2.2 < 0)]
    · rw [if_neg hpos, if_pos (lt_of_le_of_ne (not_lt.1 hpos) hjd)]

/-- The places to which the points of the level are moved: equally spaced with distance `ε`,
with two further gaps around the points from `p` to `p + m`. -/
def windowPlace (ε : ℝ) (p m : ℕ) (i : ℕ) : ℝ :=
  ε * ((i : ℝ) + 1 + (if p ≤ i then 1 else 0) + (if p + m ≤ i then 1 else 0))

theorem windowPlace_lt {ε : ℝ} (hε : 0 < ε) (p m : ℕ) {i k : ℕ} (h : i < k) :
    windowPlace ε p m i < windowPlace ε p m k := by
  have h' : (i : ℝ) < k := by exact_mod_cast h
  unfold windowPlace
  refine mul_lt_mul_of_pos_left ?_ hε
  split_ifs <;> linarith

variable {g f k : ℕ}

/-- **A member with a window.**  A framed tangle with standard ends in the class of the word
`W₁ ++ W₂` is isotopic, with free ends, to a blackboard tangle with standard ends that reads
`W₁` below and `W₂` above a band of straight vertical strands, in which the strands of `mid`
have the distance `ε` and the gap to the others is larger. -/
theorem exists_windowMember {S : FramedTangleB (g + f) k} (hS : HasStandardEnds S)
    {v w : List Bool} {W₁ W₂ : List (Slab RibbonCat.sig)} {l mid r : List Bool}
    (h₁ : IsPath v W₁ (l ++ mid ++ r)) (h₂ : IsPath (l ++ mid ++ r) W₂ w)
    (hc : (FramedHom.stacking.wordClass (W₁ ++ W₂) (h₁.append h₂)).IsClassOf S) :
    ∃ (T : FramedTangleB (g + f) k) (ζ η ε : ℝ), HasStandardEnds T ∧
      T.toTangleB.HasVerticalEnds ∧ T.IsBlackboard ∧ S.FreeEndIsotopic T ∧
      0 < η ∧ η < ζ ∧ ζ + η < T.height ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      ε * (((l ++ mid ++ r).length : ℝ) + 4) ≤ T.width ∧
      T.toTangleB.IsWordIn 0 T.width 0 ζ [] W₁ ∧
      T.toTangleB.IsWordIn 0 T.width ζ T.height [] W₂ ∧
      T.toTangleB.IsLevelWord 0 T.width ζ (l ++ mid ++ r) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |q.1.2.2 - ζ| < η →
        (q ∈ T.toTangleB.orientedCarrier ↔ ∃ i : Fin (l ++ mid ++ r).length, ∃ c : ℝ, 0 < c ∧
          q = ((windowPlace ε l.length mid.length i, 0, q.1.2.2),
            (0, 0, if (l ++ mid ++ r)[i] then -c else c))) := by
  -- a blackboard member with standard ends
  obtain ⟨a', c', T₀, hb₀, hv₀, he₀, hM₀⟩ := exists_isMorseWord_of_isPath _ (h₁.append h₂)
  have hcT := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T₀ hb₀ hv₀ hM₀
    (h₁.append h₂) he₀.1
  obtain ⟨rfl, rfl⟩ := hcT.components hc
  obtain ⟨σ, τ, T₁, hR, F, hF, r₀, r₁⟩ :=
    exists_numbered_of_freeEndIsotopic (hcT.freeEndIsotopic hc)
  obtain ⟨f₁, g₁, hf, hg, hf0, hg0, rfl⟩ := hR.exists_eq_rescale
  let T₁ := (renumbered T₀ σ τ).rescale f₁ g₁ hf hg hf0 hg0
  have hb₁ : T₁.IsBlackboard := (isBlackboard_renumbered hb₀).rescale hf hg hf0 hg0
  have hv₁ : T₁.toTangleB.HasVerticalEnds :=
    HasVerticalEnds.rescale (fun i => hv₀ (σ i)) hf hg hf0 hg0
  have hM₁ : T₁.toTangleB.IsMorseWord (W₁ ++ W₂) :=
    (isMorseWord_renumbered hM₀).rescale hf hg hf0 hg0
  obtain ⟨φ₀, ψ₀, hr₀, -⟩ := r₀
  obtain ⟨φ₁, ψ₁, hr₁, -⟩ := r₁
  obtain ⟨hw₀, hh₀, -, -⟩ := id hr₀
  obtain ⟨hw₁, hh₁, -, -⟩ := id hr₁
  obtain ⟨X, -, hX, hlo, hhi, -, hXe⟩ := hF.1.exists_xShear_family
  have hX₀ : IsXShear (X 0) T₁.width := hw₀ ▸ hX 0
  let T₂ := T₁.xShear (X 0) hX₀
  have hb₂ : T₂.IsBlackboard := by
    refine ⟨fun i t ht => ?_, fun j t => ?_⟩
    · rw [FramedTangleB.xShear_arcFrame, hb₁.1 i t ht]
      exact xShearVec_zero_neg_one_zero _ _
    · rw [FramedTangleB.xShear_circleFrame, hb₁.2 j t]
      exact xShearVec_zero_neg_one_zero _ _
  have hH : (F 0).height = T₁.height := hh₀.symm
  have hv₂ : T₂.toTangleB.HasVerticalEnds :=
    hv₁.xShear hX₀ (δ := T₁.height / 3) (by linarith [T₁.height_pos])
      (fun x z hz => hlo 0 x z (hH.symm ▸ hz))
      (fun x z hz => by
        rw [hhi 0 x z (by rw [hH]; linarith), hH])
  have hM₂ : T₂.toTangleB.IsMorseWord (W₁ ++ W₂) := hM₁.xShear hX₀
  have hS₂ : HasStandardEnds T₂ := fun i d => by
    have e₀ := IsReparamVia.endPoint_eq hr₀ (finSumFinEquiv i, d)
    have e₁ := IsReparamVia.endPoint_eq hr₁ (finSumFinEquiv i, d)
    have hX' := hXe (finSumFinEquiv i, d) 0
    simp only [Equiv.Perm.coe_one, id_eq] at e₀ e₁
    have hpt : T₂.endPoint (finSumFinEquiv i, d) = S.endPoint (finSumFinEquiv i, d) := by
      rw [e₁, ← hX', e₀]
      cases d <;> rfl
    have hwS : T₂.width = S.width := hw₀.trans ((hF.1.1 1).symm.trans hw₁)
    have hhS : T₂.height = S.height := hh₀.trans ((hF.1.2.1 1).symm.trans hh₁)
    have := hS i d
    simp only [boxToCube] at this ⊢
    rw [hpt, hwS, hhS]
    exact this
  have hbot₂ : T₂.botWord = v := by
    rw [← (FramedTangleB.freeEndIsotopic_xShear T₁ hX₀).botWord_eq]
    show T₁.toTangleB.botWord = v
    obtain ⟨f', g', hR', -⟩ := id hR
    rw [← IsRescaling.botWord_eq (T := (renumbered T₀ σ τ).toTangleB) ⟨f', g', hR'⟩]
    exact (faceWord_renumbered false).trans he₀.1
  -- straight strands at a level between the parts
  obtain ⟨ζ, l₀, hζ0, hζ1, hl₀, hlow, hup⟩ := exists_cut_append hM₂
  obtain ⟨T₃, hiso, hvert, -, hv₃, -, -, hM₃, hl₃, hbb, hwin⟩ :=
    FramedTangleB.exists_fixedEndIsotopic_isVerticalAt_of_isWordIn hv₂ (hb₂.isFlatAt _)
      (hb₂.isFlatAt _) hM₂ ⟨hζ0, hζ1⟩ hl₀
  obtain ⟨π, hiso', hend⟩ := exists_renumber_fixedEndIsotopic hiso
  have hw₃ : T₃.width = T₂.width := hiso.toTangleB.width_eq.symm
  have hh₃ : T₃.height = T₂.height := hiso.toTangleB.height_eq.symm
  let T₄ := renumberArcs T₃ π
  have hoc : ∀ q, q ∈ T₄.toTangleB.orientedCarrier ↔ q ∈ T₃.toTangleB.orientedCarrier := by
    intro q
    constructor
    · rintro (⟨i, t, ht, c, hc, rfl⟩ | h)
      · exact Or.inl ⟨π i, t, ht, c, hc, rfl⟩
      · exact Or.inr h
    · rintro (⟨i, t, ht, c, hc, rfl⟩ | h)
      · refine Or.inl ⟨π.symm i, t, ht, c, hc, ?_⟩
        show (T₃.arc i t, _) = (T₃.arc (π (π.symm i)) t, c • deriv (T₃.arc (π (π.symm i))) t)
        rw [Equiv.apply_symm_apply]
      · exact Or.inr h
  have hwi : ∀ {z₀ z₁ : ℝ} {u : List (Slab RibbonCat.sig)}, 0 ≤ z₀ → z₁ ≤ T₂.height →
      T₂.toTangleB.IsWordIn 0 T₂.width z₀ z₁ [] u →
      T₄.toTangleB.IsWordIn 0 T₂.width z₀ z₁ [] u := fun {z₀ z₁ u} h0 h1 hu => by
    have := IsWordIn.of_orientedCarrier (S := T₄.toTangleB) (d := 0) (hwin _ _ _ hu) h0
      (h1.trans hh₃.ge) fun p v _ _ => by
        rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
        exact (hoc (p, v)).symm
    simpa using this
  have hl₄ : T₄.toTangleB.IsLevelWord 0 T₄.width ζ l₀ := by
    have := hl₃.of_orientedCarrier_window (S := T₄.toTangleB) (dx := 0) (dz := 0)
      T₂.width_pos.le fun p v _ _ _ => by
        rw [show p + ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = p from add_zero p]
        exact (hoc (p, v)).symm
    show T₄.toTangleB.IsLevelWord 0 T₃.width ζ l₀
    rw [hw₃]
    simpa using this
  obtain rfl : l₀ = l ++ mid ++ r := by
    obtain ⟨zs, ws, -, hmem, -, -, hreg⟩ := id hlow
    obtain ⟨⟨lb, hlb⟩, -⟩ := hreg 0 ⟨le_rfl, hζ0.le⟩ fun hz => lt_irrefl _ (hmem 0 hz).1
    have hp := hlow.isPath hζ0.le le_rfl hζ1.le hlb hl₀
    rw [hlb.eq_botWord, hbot₂] at hp
    exact RibbonCat.isPath_tgt_unique hp h₁
  have hvert₄ : T₄.toTangleB.IsVerticalAt ζ := by
    obtain ⟨δ, hδ, H⟩ := hvert
    refine ⟨δ, hδ, fun j hj hjz => H j ?_ hjz⟩
    obtain ⟨i, t, ht, rfl⟩ | hj := hj
    · exact Or.inl ⟨π i, t, ht, rfl⟩
    · exact Or.inr hj
  have hv₄ : T₄.toTangleB.HasVerticalEnds := fun i => hv₃ (π i)
  have hb₄ : T₄.IsBlackboard := ⟨fun i => (hbb hb₂).1 (π i), (hbb hb₂).2⟩
  have hh₄ : T₄.height = T₂.height := hh₃
  obtain ⟨η₀, hη₀, hη1, hη2, x, hx, hxI, hline⟩ :=
    exists_forall_mem_orientedCarrier_iff hvert₄ ⟨hζ0, hh₄.symm ▸ hζ1⟩ hl₄
  -- the shear which spaces them
  let L := l ++ mid ++ r
  have hW : 0 < T₄.width := T₄.width_pos
  obtain ⟨ε, hε, hε2, hεW⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε * ((L.length : ℝ) + 4) ≤ T₄.width := by
    refine ⟨min (1 / 2) (T₄.width / ((L.length : ℝ) + 4)), lt_min (by norm_num)
      (div_pos hW (by positivity)), min_le_left _ _, ?_⟩
    calc min (1 / 2) (T₄.width / ((L.length : ℝ) + 4)) * ((L.length : ℝ) + 4)
        ≤ T₄.width / ((L.length : ℝ) + 4) * ((L.length : ℝ) + 4) := by
          gcongr; exact min_le_right _ _
      _ = T₄.width := div_mul_cancel₀ _ (by positivity)
  let q : Fin L.length → ℝ := fun i => windowPlace ε l.length mid.length i
  have hqI : ∀ i, q i ∈ Ioo 0 T₄.width := fun i => by
    have hi : ((i : ℕ) : ℝ) + 1 ≤ L.length := by exact_mod_cast i.2
    constructor
    · exact mul_pos hε (by positivity)
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hε) hεW
      split_ifs <;> linarith
  obtain ⟨gz, hgz, hgz0, hgzW, hgzx⟩ := exists_isIncrDiffeo_apply hW x q hxI hqI hx.injective
    fun i k h => windowPlace_lt hε _ _ (Fin.lt_def.1 (hx.lt_iff_lt.1 h))
  let ρ : ℝ → ℝ := fun z => Real.smoothTransition ((z - (ζ - η₀)) / (η₀ / 2)) *
    Real.smoothTransition ((ζ + η₀ - z) / (η₀ / 2))
  have hρ1 : ∀ z, |z - ζ| ≤ η₀ / 2 → ρ z = 1 := fun z hz => by
    have := abs_le.1 hz
    simp only [ρ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith)), one_mul]
  have hρ0 : ∀ z, η₀ ≤ |z - ζ| → ρ z = 0 := fun z hz => by
    simp only [ρ]
    rcases le_abs'.1 hz with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by linarith)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (ζ + η₀ - z) / (η₀ / 2))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero]
  let χ : ℝ × ℝ → ℝ := fun p => (1 - ρ p.2) * p.1 + ρ p.2 * gz p.1
  have hχ : IsXShear χ T₄.width := isXShear_lerp isIncrDiffeo_id hgz rfl rfl hgz0 hgzW
    (((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))
    fun z => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  let T := T₄.xShear χ hχ
  have hfar : ∀ x z, η₀ ≤ |z - ζ| → χ (x, z) = x := fun x z hz => by
    simp [χ, hρ0 z hz]
  have hbT : T.IsBlackboard := by
    refine ⟨fun i t ht => ?_, fun j t => ?_⟩
    · rw [FramedTangleB.xShear_arcFrame, hb₄.1 i t ht]
      exact xShearVec_zero_neg_one_zero _ _
    · rw [FramedTangleB.xShear_circleFrame, hb₄.2 j t]
      exact xShearVec_zero_neg_one_zero _ _
  have hvT : T.toTangleB.HasVerticalEnds := by
    refine hv₄.xShear hχ (δ := min (ζ - η₀) (T₄.height - (ζ + η₀)))
      (lt_min (by linarith) (by linarith)) (fun x z hz => ?_) fun x z hz => ?_
    · have := min_le_left (ζ - η₀) (T₄.height - (ζ + η₀))
      rw [hfar x z (le_abs.2 (Or.inr (by linarith))),
        hfar x 0 (le_abs.2 (Or.inr (by linarith)))]
    · have := min_le_right (ζ - η₀) (T₄.height - (ζ + η₀))
      rw [hfar x z (le_abs.2 (Or.inl (by linarith))),
        hfar x _ (le_abs.2 (Or.inl (by linarith)))]
  have hwT : ∀ {z₀ z₁ : ℝ} {u : List (Slab RibbonCat.sig)},
      T₄.toTangleB.IsWordIn 0 T₄.width z₀ z₁ [] u →
      T.toTangleB.IsWordIn 0 T.width z₀ z₁ [] u := fun {z₀ z₁ u} hu =>
    IsWordIn.of_isLevelMap (X := fun z x => χ (x, z)) (g := fun z => z) hu strictMono_id
      Function.surjective_id (fun z _ => T₄.toTangleB.isLevelMap_xShear hχ z)
      (fun z _ => hχ.apply_zero z) (fun z _ => hχ.apply_width z)
      fun _ _ _ _ _ _ ht => ht.xShear hχ
  have hW₂ : T₂.width = T₄.width := hw₃.symm
  have hlow' := hwT (hW₂ ▸ hwi le_rfl hζ1.le hlow)
  have hup' := hwT (hW₂ ▸ hwi hζ0.le le_rfl hup)
  have hST : HasStandardEnds T := fun i d => by
    have e : T.endPoint (finSumFinEquiv i, d) = T₄.endPoint (finSumFinEquiv i, d) := by
      have hz := (T₄.toTangleB.endPoint_mem_endLines (finSumFinEquiv i, d)).2.2.2
      show xShearMap χ _ = _
      refine Prod.ext (hfar _ _ ?_) rfl
      show η₀ ≤ |(T₄.endPoint (finSumFinEquiv i, d)).2.2 - ζ|
      rcases hz with h | h <;> rw [h]
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    have hpt : T₄.endPoint (finSumFinEquiv i, d) = T₂.endPoint (finSumFinEquiv i, d) := hend _
    have := hS₂ i d
    simp only [boxToCube] at this ⊢
    rw [e, hpt, show T.width = T₂.width from hw₃, show T.height = T₂.height from hh₃]
    exact this
  have hMT : T.toTangleB.IsMorseWord (W₁ ++ W₂) := by
    refine IsWordIn.append hζ0.le ?_ hlow' ?_
    · exact hζ1.le.trans hh₄.ge
    · exact hh₄ ▸ hup'
  have hlT : T.toTangleB.IsLevelWord 0 T.width ζ L := by
    have := (T₄.toTangleB.isLevelMap_xShear hχ ζ).isLevelWord hl₄
    rwa [hχ.apply_zero, hχ.apply_width] at this
  have hbotT : T.botWord = v := by
    rw [← (FramedTangleB.freeEndIsotopic_xShear T₄ hχ).botWord_eq, ← hbot₂]
    exact hiso'.toTangleB.botWord_eq.symm
  have hline' : ∀ p, |p.1.2.2 - ζ| < η₀ / 2 → (p ∈ T.toTangleB.orientedCarrier ↔
      ∃ i : Fin L.length, ∃ c : ℝ, 0 < c ∧
        p = ((q i, 0, p.1.2.2), (0, 0, if L[i] then -c else c))) := by
    intro p hp
    have hχd : ∀ y z, |z - ζ| < η₀ / 2 → χ (y, z) = gz y ∧ fderiv ℝ χ (y, z) (0, 1) = 0 := by
      intro y z hz
      refine ⟨by simp [χ, hρ1 z hz.le], ?_⟩
      have he : χ =ᶠ[nhds (y, z)] fun p => gz p.1 := by
        have : ∀ᶠ p : ℝ × ℝ in nhds (y, z), |p.2 - ζ| < η₀ / 2 :=
          (isOpen_lt (continuous_snd.sub continuous_const).abs continuous_const).mem_nhds hz
        filter_upwards [this] with p hp
        simp [χ, hρ1 p.2 hp.le]
      have hd : HasFDerivAt (fun p : ℝ × ℝ => gz p.1) _ (y, z) :=
        (hgz.hasDerivAt y).hasFDerivAt.comp (y, z) hasFDerivAt_fst
      rw [he.fderiv_eq, hd.fderiv]
      simp
    have hvec : ∀ y z c, |z - ζ| < η₀ / 2 →
        xShearVec χ (y, 0, z) ((0 : ℝ), (0 : ℝ), c) = (0, 0, c) := fun y z c hz => by
      have : fderiv ℝ χ (y, z) ((0 : ℝ), c) = 0 := by
        rw [show ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, (hχd y z hz).2,
          smul_zero]
      simp [xShearVec, this]
    have hmap : p ∈ T.toTangleB.orientedCarrier ↔ ∃ p' ∈ T₄.toTangleB.orientedCarrier,
        p = (xShearMap χ p'.1, xShearVec χ p'.1 p'.2) := by
      constructor
      · intro hpT
        obtain ⟨κ, t, ht, c, hc, rfl⟩ := T.toTangleB.mem_orientedCarrier_iff_comp.1 hpT
        refine ⟨(T₄.toTangleB.comp κ t, c • deriv (T₄.toTangleB.comp κ) t),
          T₄.toTangleB.mem_orientedCarrier_iff_comp.2 ⟨κ, t, ht, c, hc, rfl⟩, ?_⟩
        rw [xShearVec_smul]
        exact Prod.ext (congrFun (xShear_comp T₄.toTangleB hχ κ) t)
          (congrArg (c • ·) (deriv_xShear_comp T₄.toTangleB hχ κ t))
      · rintro ⟨p', hp', rfl⟩
        obtain ⟨κ, t, ht, c, hc, rfl⟩ := T₄.toTangleB.mem_orientedCarrier_iff_comp.1 hp'
        refine T.toTangleB.mem_orientedCarrier_iff_comp.2 ⟨κ, t, ht, c, hc, ?_⟩
        rw [xShearVec_smul]
        exact Prod.ext (congrFun (xShear_comp T₄.toTangleB hχ κ) t).symm
          (congrArg (c • ·) (deriv_xShear_comp T₄.toTangleB hχ κ t).symm)
    rw [hmap]
    constructor
    · rintro ⟨p', hp', rfl⟩
      have hz : |p'.1.2.2 - ζ| < η₀ / 2 := hp
      obtain ⟨i, c, hc, e⟩ := (hline p' (by linarith)).1 hp'
      refine ⟨i, c, hc, ?_⟩
      rw [e, hvec _ _ _ hz]
      show ((χ (x i, p'.1.2.2), (0 : ℝ), p'.1.2.2), _) = _
      rw [(hχd _ _ hz).1, hgzx i]
      rfl
    · rintro ⟨i, c, hc, e⟩
      refine ⟨((x i, 0, p.1.2.2), (0, 0, if L[i] then -c else c)),
        (hline ((x i, 0, p.1.2.2), (0, 0, if L[i] then -c else c))
          (show |p.1.2.2 - ζ| < η₀ by linarith)).2 ⟨i, c, hc, rfl⟩, ?_⟩
      rw [hvec _ _ _ hp]
      show p = ((χ (x i, p.1.2.2), (0 : ℝ), p.1.2.2), _)
      rw [(hχd _ _ hp).1, hgzx i]
      exact e
  refine ⟨T, ζ, η₀ / 2, ε, hST, hvT, hbT,
    (hc.freeEndIsotopic (FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T hbT hvT hMT
      (h₁.append h₂) hbotT)), by linarith, by linarith,
    show ζ + η₀ / 2 < T₄.height by linarith, hε, hε2, hεW, hlow', hh₄ ▸ hup', hlT, hline'⟩

end FiniteTypeFoundations

end
