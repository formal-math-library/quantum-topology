/-
The outputs of a maximum to the right read by a leftmost minimum.
-/
import Canon.Lemmas.BorderedKnot.BoxBimodule
import Canon.Lemmas.BorderedKnot.Invariance.Minimum.MaximumFirstStates
import Canon.Lemmas.BorderedKnot.MaximumBimodule

/-!
# What a leftmost minimum reads from a maximum to its right

Steps of a maximum at `d + 2` without input put out elements free of both legs, so a path of the
leftmost minimum below contains none.  Steps with one input keep the weights and exterior
generators at the legs, and the minimum puts out from them what it puts out from the inputs,
spread at `d`.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MaximumFirst.Pushed`: an input and what is put out for it.

## Main results

* `BorderedKnot.MaximumFirst.path_pushed`: what steps put out.
* `BorderedKnot.MaximumFirst.steps_unique`, `BorderedKnot.MaximumFirst.exists_steps`: the steps.
-/

namespace BorderedKnot.MaximumFirst

open SliceState SliceAlgebra MinimumQuotient MinimumVertex DAOperations

attribute [local instance] Classical.propDecidable

variable {n j d : ℕ} {S : Finset ℕ} {u : Bool}

/-- The output of a spread input: its weight and exterior generators. -/
def Pushed (d : ℕ) (a : PureElement (n + 2) (j + 1) S)
    (b : PureElement (n + 2 + 2) (j + 1 + 1) (maximumPoints (d + 2) u S)) : Prop :=
  b.weight = spreadAt (d + 2) a.weight ∧ b.gens = a.gens.image (shiftUp (d + 2))

/-- An element free of both legs. -/
def LegFree {m k : ℕ} {T : Finset ℕ} (b : PureElement m k T) : Prop :=
  b.weight 1 = 0 ∧ b.weight 2 = 0 ∧ 1 ∉ b.gens ∧ 2 ∉ b.gens

/-- The upward points at the legs are those above the maximum. -/
theorem mem_maximumPoints_low (hd : 1 ≤ d) {t : ℕ} (ht : t ≤ 2) :
    t ∈ maximumPoints (d + 2) u S ↔ t ∈ S := by
  have h : ∀ a, shiftUp (d + 2) a = t ↔ a = t := fun a => by
    unfold shiftUp; split_ifs <;> omega
  simp only [maximumPoints, Finset.mem_insert, Finset.mem_image, h, exists_eq_right]
  exact or_iff_right (by cases u <;> simp <;> omega)

/-- The right leg is upward on both lines or on neither. -/
theorem decide_right_up (hd : 1 ≤ d) :
    decide (2 ∈ maximumPoints (d + 2) u S) = decide (2 ∈ S) :=
  Bool.decide_congr (mem_maximumPoints_low hd le_rfl)

variable {as : List (PureElement (n + 2) (j + 1) S)}
  {l : List (PureElement (n + 2 + 2) (j + 1 + 1) (maximumPoints (d + 2) u S))}

/-- What steps of the maximum put out, and where they lead. -/
theorem path_pushed (hd : 1 ≤ d) (steps : List (maximum (n + 2) (j + 1) S (d + 2) u).Step)
    (g g' : MaxGen (n + 2) (j + 1) (d + 2))
    (h : (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g steps g' ≠ 0) :
    Composable g.1 ((maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps) g'.1 ∧
      Composable (aboveMaximum g.1 g.2) (steps.map fun s => s.1).flatten
        (aboveMaximum g'.1 g'.2) ∧
      ((List.Forall₂ (Pushed d) (steps.map fun s => s.1).flatten
            ((maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps) ∧
          countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2)) ∨
        ((∃ b ∈ (maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps, LegFree b) ∧
          (steps.map fun s => s.1).flatten.length < steps.length)) ∧
      (steps.map fun s => s.1).flatten.length ≤ steps.length := by
  rw [show steps.length = ((maximum (n + 2) (j + 1) S (d + 2) u).outputsOf steps).length from
    (List.length_map ..).symm]
  refine path_induction (fun (g : MaxGen (n + 2) (j + 1) (d + 2)) as l
      (g' : MaxGen (n + 2) (j + 1) (d + 2)) => Composable g.1 l g'.1 ∧
    Composable (aboveMaximum g.1 g.2) as (aboveMaximum g'.1 g'.2) ∧
      ((List.Forall₂ (Pushed d) as l ∧ countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2)) ∨
        ((∃ b ∈ l, LegFree b) ∧ as.length < l.length)) ∧ as.length ≤ l.length)
    (fun g => ⟨rfl, rfl, Or.inl ⟨.nil, rfl⟩, le_rfl⟩) (fun g v b z w l g' hb hrec => ?_)
    steps g g' h
  obtain ⟨i1, i2, i3, i4⟩ := hrec
  obtain ⟨e1, e2, hcase⟩ := maximum_coeff_cases hb
  rcases hcase with ⟨rfl, habove, hd'⟩ | ⟨a, rfl, hw, hg⟩
  · refine ⟨⟨e1, e2 ▸ i1⟩, habove ▸ i2,
      Or.inr ⟨⟨b, List.mem_cons_self, ?_⟩, by simp; omega⟩, by simp; omega⟩
    rcases hd' with ⟨-, hw, hg⟩ | ⟨hw, hg⟩
    · cases u <;> simp [LegFree, hw, hg, maxEnds, SlicePure.raise] <;> omega
    · simp [LegFree, hw, hg]
      omega
  · replace hb : coeff (ofOption (pushed u g a z)) b ≠ 0 := maximum_op_single (up := u) g a z ▸ hb
    have hp := eq_some_of_coeff_ne_zero hb
    unfold pushed at hp
    split_ifs at hp with hc
    refine ⟨⟨e1, e2 ▸ i1⟩, ⟨hc.2.1, hc.2.2 ▸ i2⟩, ?_, by simpa using i4⟩
    rcases i3 with ⟨h1, h2⟩ | ⟨⟨c, hc', hf⟩, h2⟩
    · exact Or.inl ⟨.cons ⟨hw, hg⟩ h1, hc.1.trans h2⟩
    · exact Or.inr ⟨⟨c, List.mem_cons_of_mem _ hc', hf⟩, by simpa using h2⟩

/-- An element free of both legs is on no path with a second one. -/
theorem not_spells_of_legFree {m k : ℕ} {T : Finset ℕ} {r : Bool} {v : MinimumVertex}
    {l : List (PureElement m k T)} (hl : 2 ≤ l.length) (h : ∃ b ∈ l, LegFree b) :
    ¬ Spells r v l := by
  have hpath : ∀ (l : List (PureElement m k T)) (v w : MinimumVertex), IsPath r v l w →
      ∀ b ∈ l, ¬ LegFree b := by
    have hedge : ∀ (v w : MinimumVertex) (b : PureElement m k T), LegFree b →
        edgeOf r b v ≠ some w := fun v w b ⟨h1, h2, h3, h4⟩ => by
      cases r <;> cases v <;> simp [edgeOf, edge, h1, h2, h3, h4]
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro v w hp
      rcases l with _ | ⟨b, l⟩
      · simpa using fun hf => hedge v w a hf hp.1
      · obtain ⟨x, he, -, hp⟩ := hp
        exact List.forall_mem_cons.2 ⟨fun hf => hedge v x a hf he, ih x w hp⟩
  rintro ⟨w, ⟨⟨a, rfl, -⟩, -⟩ | hp⟩
  · simp at hl
  · obtain ⟨b, hb, hf⟩ := h
    exact hpath l v w hp b hb hf

/-- A point from above is one of the first two exactly when it stays. -/
theorem mem_image_shiftUp_low (hd : 1 ≤ d) {J : Finset ℕ} {t : ℕ} (ht : t ≤ 2) :
    t ∈ J.image (shiftUp (d + 2)) ↔ t ∈ J := by
  conv_lhs => rw [show t = shiftUp (d + 2) t by simp [shiftUp]; omega]
  exact (shiftUp_injective _).mem_finset_image

/-- A spread input is the same edge. -/
theorem Pushed.edgeOf_eq (hd : 1 ≤ d) {r : Bool} {a : PureElement (n + 2) (j + 1) S}
    {b : PureElement (n + 2 + 2) (j + 1 + 1) (maximumPoints (d + 2) u S)} (h : Pushed d a b)
    (v : MinimumVertex) : edgeOf r b v = edgeOf r a v := by
  simp only [edgeOf, h.1, h.2, mem_image_shiftUp_low hd (t := 1) (by omega),
    mem_image_shiftUp_low hd (t := 2) le_rfl, spreadAt, show 1 < d + 2 by omega,
    show 2 < d + 2 by omega, if_true]

/-- The spread inputs spell what the inputs spell. -/
theorem spells_pushed (hd : 1 ≤ d) (h : List.Forall₂ (Pushed d) as l) (r : Bool)
    (v : MinimumVertex) : Spells r v l ↔ Spells r v as := by
  have hpath : ∀ v w, IsPath r v l w ↔ IsPath r v as w := by
    induction h with
    | nil => exact fun v w => Iff.rfl
    | @cons a b as l hab hrest ih =>
      intro v w
      cases hrest with
      | nil => simp only [IsPath, hab.edgeOf_eq hd]
      | cons _ _ =>
        refine exists_congr fun x => ?_
        rw [hab.edgeOf_eq hd, ih x w]
  refine exists_congr fun w => or_congr (and_congr_left' ?_) (hpath v w)
  unfold IsLoop
  rcases h with _ | ⟨hab, hrest⟩
  · simp
  rcases hrest with _ | _
  · obtain ⟨hw, hg⟩ := hab
    simp only [List.cons.injEq, and_true, exists_eq_left', hw, hg, spreadAt,
      show 1 < d + 2 by omega, show 2 < d + 2 by omega, if_true]
    cases r <;>
      simp [mem_image_shiftUp_low hd (t := 1), mem_image_shiftUp_low hd (t := 2) le_rfl]
  · simp

/-- The spread inputs repeat an exterior generator away from the legs when the inputs do. -/
theorem pairwise_pushed (hd : 1 ≤ d) (h : List.Forall₂ (Pushed d) as l) :
    (l.Pairwise fun a b => ∀ i ∈ a.gens, 2 < i → i ∉ b.gens) ↔
      as.Pairwise fun a b => ∀ i ∈ a.gens, 2 < i → i ∉ b.gens := by
  induction h with
  | nil => simp
  | @cons a b as l hab hrest ih =>
    rw [List.pairwise_cons, List.pairwise_cons, ih]
    refine and_congr ?_ Iff.rfl
    clear ih
    induction hrest with
    | nil => simp
    | @cons a' b' as l hab' _ ih =>
      rw [List.forall_mem_cons, List.forall_mem_cons, ih]
      refine and_congr ?_ Iff.rfl
      have hs : ∀ i, 2 < shiftUp (d + 2) i ↔ 2 < i := fun i => by
        unfold shiftUp; split_ifs <;> omega
      rw [hab.2, hab'.2]
      simp only [Finset.forall_mem_image, hs, (shiftUp_injective _).mem_finset_image]

/-- The weight put out for spread inputs. -/
theorem outWeight_pushed (hd : 1 ≤ d) (h : List.Forall₂ (Pushed d) as l) :
    outWeight l = spreadAt d (outWeight as) := by
  have hsum : ∀ t, (l.map fun b => b.weight t).sum =
      spreadAt (d + 2) (fun t => (as.map fun a => a.weight t).sum) t := fun t => by
    induction h with
    | nil => simp [spreadAt]
    | cons hab _ ih =>
      simp only [List.map_cons, List.sum_cons, ih, hab.1, spreadAt]
      split_ifs <;> rfl
  funext t
  simp only [outWeight, hsum, spreadAt]
  split_ifs <;> first | rfl | omega | (simp only [show t - 2 + 2 = t by omega, Nat.add_sub_cancel])

/-- The exterior generators put out for spread inputs. -/
theorem outGens_pushed (hd : 1 ≤ d) (h : List.Forall₂ (Pushed d) as l) :
    outGens l = (outGens as).image (shiftUp d) := by
  have hmem : ∀ t, (∃ b ∈ l, t ∈ b.gens) ↔ ∃ a ∈ as, ∃ i ∈ a.gens, shiftUp (d + 2) i = t :=
    fun t => by
    induction h with
    | nil => simp
    | cons hab _ ih => simp [ih, hab.2]
  have hs : ∀ i, 3 ≤ i → shiftUp (d + 2) i = shiftUp d (i - 2) + 2 := fun i hi => by
    unfold shiftUp; split_ifs <;> omega
  ext t
  rw [mem_outGens, hmem]
  simp only [Finset.mem_image, mem_outGens]
  constructor
  · rintro ⟨ht, a, ha, i, hi, e⟩
    have h3 : 3 ≤ i := by unfold shiftUp at e; split_ifs at e <;> omega
    exact ⟨i - 2, ⟨by omega, a, ha, by rwa [show i - 2 + 2 = i by omega]⟩,
      by rw [hs i h3] at e; omega⟩
  · rintro ⟨i, ⟨hi, a, ha, hia⟩, rfl⟩
    refine ⟨by unfold shiftUp; split_ifs <;> omega, a, ha, i + 2, hia, ?_⟩
    rw [hs _ (by omega), Nat.add_sub_cancel]

/-- Steps that read one input each are fixed by their inputs. -/
theorem steps_unique (hd : 1 ≤ d) :
    ∀ (s s' : List (maximum (n + 2) (j + 1) S (d + 2) u).Step)
      (g g' : MaxGen (n + 2) (j + 1) (d + 2)),
      (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g s g' ≠ 0 →
        (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g s' g' ≠ 0 →
          (s.map fun x => x.1).flatten = (s'.map fun x => x.1).flatten →
            s.length = (s.map fun x => x.1).flatten.length →
              s'.length = (s'.map fun x => x.1).flatten.length → s = s'
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], x :: s', g, g', _, h', e, _, h2 => by
    rw [← e] at h2
    simp at h2
  | x :: s, [], g, g', h, _, e, h1, _ => by
    rw [e] at h1
    simp at h1
  | (v, b, z) :: s, (v', b', z') :: s', g, g', h, h', e, h1, h2 => by
    simp only [pathCoeff] at h h'
    obtain ⟨hb, hs⟩ := mul_ne_zero_iff.1 h
    obtain ⟨hb', hs'⟩ := mul_ne_zero_iff.1 h'
    have l1 := (path_pushed hd s z g' hs).2.2.2
    have l2 := (path_pushed hd s' z' g' hs').2.2.2
    simp only [List.map_cons, List.flatten_cons, List.length_cons, List.length_append] at e h1 h2
    obtain ⟨-, -, ⟨rfl, -⟩ | ⟨a, rfl, -⟩⟩ := maximum_coeff_cases hb
    · simp only [List.length_nil, Nat.zero_add] at h1
      omega
    obtain ⟨-, -, ⟨rfl, -⟩ | ⟨a', rfl, -⟩⟩ := maximum_coeff_cases hb'
    · simp only [List.length_nil, Nat.zero_add] at h2
      omega
    simp only [List.length_singleton, List.cons_append, List.nil_append, List.cons.injEq] at e h1 h2
    obtain ⟨rfl, e⟩ := e
    replace hb : coeff (ofOption (pushed u g a z)) b ≠ 0 := maximum_op_single (up := u) g a z ▸ hb
    replace hb' : coeff (ofOption (pushed u g a z')) b' ≠ 0 :=
      maximum_op_single (up := u) g a z' ▸ hb'
    have hp := eq_some_of_coeff_ne_zero hb
    have hp' := eq_some_of_coeff_ne_zero hb'
    have key : ∀ w c, pushed u g a w = some c →
        countFrom g.1.1 (d + 2) = countFrom w.1.1 (d + 2) ∧
          a.right = aboveMaximum w.1 w.2 := fun w c hc => by
      unfold pushed at hc
      split_ifs at hc with h
      exact ⟨h.1, h.2.2⟩
    obtain rfl : z = z' := maxGen_ext ((key z b hp).2.symm.trans (key z' b' hp').2)
      ((key z b hp).1.symm.trans (key z' b' hp').1)
    obtain rfl : b = b' := Option.some.inj (hp.symm.trans hp')
    rw [steps_unique hd s s' z g' hs hs' e (by omega) (by omega)]

/-- When all states on the way lift with one count and all spread inputs survive, steps read one
input each. -/
theorem exists_steps : ∀ (as : List (PureElement (n + 2) (j + 1) S))
    (g g' : MaxGen (n + 2) (j + 1) (d + 2)),
    countFrom g.1.1 (d + 2) = countFrom g'.1.1 (d + 2) →
      Composable (aboveMaximum g.1 g.2) as (aboveMaximum g'.1 g'.2) →
        (∀ a ∈ as, HasLift d (countFrom g.1.1 (d + 2)) a.right) →
          (∀ a ∈ as, ∀ b b' : MaxGen (n + 2) (j + 1) (d + 2), aboveMaximum b.1 b.2 = a.left →
            aboveMaximum b'.1 b'.2 = a.right →
              countFrom b.1.1 (d + 2) = countFrom g.1.1 (d + 2) →
                countFrom b'.1.1 (d + 2) = countFrom g.1.1 (d + 2) →
                  ¬ Vanishes (n + 2 + 2) b.1.1 b'.1.1 (spreadAt (d + 2) a.weight)) →
            ∃ steps : List (maximum (n + 2) (j + 1) S (d + 2) u).Step,
              (steps.map fun s => s.1).flatten = as ∧ steps.length = as.length ∧
                (maximum (n + 2) (j + 1) S (d + 2) u).pathCoeff g steps g' ≠ 0
  | [], g, g', he, hc, _, _ => by
    obtain rfl : g = g' := maxGen_ext hc he
    exact ⟨[], rfl, rfl, by
      simp only [pathCoeff]
      exact ne_of_eq_of_ne (if_pos rfl) one_ne_zero⟩
  | a :: as, g, g', he, ⟨hl, hc⟩, hlift, hpush => by
    obtain ⟨z, hz, hzn⟩ := hlift a (List.mem_cons_self ..)
    obtain ⟨b, hb⟩ : ∃ b, pushed u g a z = some b := by
      refine Option.ne_none_iff_exists'.1 fun hn => ?_
      have hmap := map_pushed (up := u) g a z
      rw [hn, if_pos ⟨hzn.symm, hl, hz.symm⟩, SlicePure.spreadMax, SlicePure.keep] at hmap
      split_ifs at hmap with hv
      · exact hpush a (List.mem_cons_self ..) g z hl.symm hz rfl hzn hv
      · cases hmap
    obtain ⟨steps, hfl, hlen, hp⟩ := exists_steps as z g' (hzn.trans he) (hz ▸ hc)
      (fun a' ha' => hzn ▸ hlift a' (List.mem_cons_of_mem _ ha'))
      (fun a' ha' => hzn ▸ hpush a' (List.mem_cons_of_mem _ ha'))
    refine ⟨([a], b, z) :: steps, by simp [hfl], by simp [hlen], ?_⟩
    simp only [pathCoeff]
    refine mul_ne_zero_iff.2 ⟨?_, hp⟩
    rw [maximum_op_single, hb, ofOption, coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]
    exact one_ne_zero

end BorderedKnot.MaximumFirst
