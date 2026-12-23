import Canon.Lemmas.Kontsevich.Bracketed.FallingStrands
import Canon.Lemmas.Kontsevich.Milnor.BridgeTerm
import Canon.Lemmas.Kontsevich.ShearStrandsOrder

/-!
# The Kontsevich integral of strands that fall at constant speed

Every strand of such a tangle is one edge of its picture, and at every level there is one chord for
every pair of strands. So the terms of the Kontsevich integral are sums, over the words of pairs of
strands, of iterated integrals of the forms `d log (z_i - z_j)`.

## Main definitions

* `ComparisonTheorems.StringLinkLog.fallingForm T q`: the form of the chord between two strands.
* `ComparisonTheorems.StringLinkLog.fallingIntegral T w`: the iterated integral of a word of chords.

## Main results

* `ComparisonTheorems.StringLinkLog.unframedTerm_of_falls`: the terms as sums over words.
* `ComparisonTheorems.StringLinkLog.unframedTerm_one_of_falls`: the term of degree one.
* `ComparisonTheorems.StringLinkLog.so3Strands_unframedTerm_two_of_falls`: the value of a weight system on
  the term of degree two, for three strands.
-/

open Kontsevich Kontsevich.Invariance Kontsevich.Milnor Kontsevich.stringLinkIntegral
open MeasureTheory FurtherNotions.BracketedIntegral Set

noncomputable section

namespace ComparisonTheorems.StringLinkLog

variable {m : ℕ}

/-- The picture of strands that fall at constant speed: every strand is one descending edge. -/
def fallingPicture (T : TangleB m 0) : StringPicture m where
  c := m
  up := fun _ => false
  lo := fun _ => 0
  hi := fun _ => T.height
  pos := fun i t => planar T i (1 - t / T.height)
  strand := fun i => i

variable {T : TangleB m 0}

/-- The picture of falling strands presents them. -/
theorem presents_fallingPicture (hT : Falls T) : (fallingPicture T).Presents T := by
  have hh := T.height_pos
  have htip : ∀ e, ¬ (fallingPicture T).IsTip e := fun e ⟨h, he⟩ => by
    have := congrArg Fin.val (show (⟨(e : ℕ) + 1, h⟩ : Fin m) = e from he)
    simp at this
  have hH : ∀ (i : Fin m) s, T.arcHeight i s = T.height * (1 - s) := fun i s => hT i s
  have h0 : ∀ i, T.arcHeight i 0 = T.height := fun i => by rw [hH, sub_zero, mul_one]
  have h1 : ∀ i, T.arcHeight i 1 = 0 := fun i => by rw [hH, sub_self, mul_zero]
  have key : ∀ e : Fin m, (∀ x ∈ Ioo (0 : ℝ) 1, deriv (T.arcHeight e) x ≠ 0) ∧
      (false = true ↔ T.arcHeight e 0 < T.arcHeight e 1) ∧
      0 = min (T.arcHeight e 0) (T.arcHeight e 1) ∧
      T.height = max (T.arcHeight e 0) (T.arcHeight e 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, planar T e (1 - T.arcHeight e x / T.height) = planar T e x := fun e => by
    refine ⟨fun x _ => ?_, ?_, ?_, ?_, fun x _ => ?_⟩
    · rw [funext (hH e), (((hasDerivAt_id' x).const_sub 1).const_mul T.height).deriv, mul_neg_one]
      exact neg_ne_zero.2 hh.ne'
    · rw [h0, h1]
      exact ⟨fun h => Bool.noConfusion h, fun h => absurd h hh.not_gt⟩
    · rw [h0, h1, min_eq_right hh.le]
    · rw [h0, h1, max_eq_left hh.le]
    · rw [hH, mul_div_cancel_left₀ _ hh.ne', sub_sub_cancel]
  exact ⟨fun _ => 0, fun _ => 1, fun _ => ⟨le_rfl, zero_lt_one, le_rfl⟩, fun _ _ => rfl,
    fun _ _ => rfl, fun e he => absurd he (htip e), key⟩

/-- The feet of a word of chords along falling strands. -/
theorem wordFeet_fallingPicture {d : ℕ} (w : Fin d → Fin m × Fin m) :
    (fallingPicture T).wordFeet w = chordsWord w := by
  funext i
  have h : (List.finRange m).filter (fun e => decide (e = i)) = [i] := by
    rw [List.filter_eq, List.count_finRange, List.replicate_one]
  exact (congrArg (List.flatMap ((fallingPicture T).edgeFeet w)) h).trans
    (List.flatMap_singleton _ _)

/-- The coefficient of `dt` in `d log (z_i - z_j)` for two falling strands, as a function of the
height. -/
def fallingForm (T : TangleB m 0) (q : Fin m × Fin m) (t : ℝ) : ℂ :=
  (fallingPicture T).form q t

open scoped ContDiff in
/-- The positions of falling strands are smooth functions of the height. -/
theorem contDiff_pos (T : TangleB m 0) (i : Fin m) : ContDiff ℝ ∞ ((fallingPicture T).pos i) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => planar T i s :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((T.arc_contDiff i).fst.prodMk (T.arc_contDiff i).snd.fst)
  exact h.comp (contDiff_const.sub (contDiff_id.div_const _))

/-- The forms of the chords of falling strands are continuous. -/
theorem continuousOn_fallingForm (hT : Falls T) {q : Fin m × Fin m} (hq : q.1 ≠ q.2) :
    ContinuousOn (fallingForm T q) (Icc 0 T.height) := by
  have hd : ∀ i, Continuous (deriv ((fallingPicture T).pos i)) := fun i =>
    (contDiff_pos T i).continuous_deriv (by simp)
  refine ContinuousOn.div ((hd _).sub (hd _)).continuousOn
    ((contDiff_pos T _).continuous.sub (contDiff_pos T _).continuous).continuousOn fun t ht h => ?_
  have hs : 1 - t / T.height ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 ((div_le_one T.height_pos).2 ht.2),
      sub_le_self _ (div_nonneg ht.1 T.height_pos.le)⟩
  have e := sub_eq_zero.1 h
  refine hq (T.arc_injective q.1 q.2 _ hs _ hs ?_).1
  exact Prod.ext (congrArg Complex.re e) (Prod.ext (congrArg Complex.im e)
    ((hT _ _).trans (hT _ _).symm))

/-- The integrand of a word of chords of falling strands is integrable. -/
theorem integrable_wordIntegrand (hT : Falls T) {d : ℕ} {w : Fin d → Fin m × Fin m}
    (hw : ∀ j, (w j).1 ≠ (w j).2) : Integrable ((fallingPicture T).wordIntegrand w) := by
  classical
  have h : ∀ j, Integrable ((Ioo 0 T.height).indicator (fallingForm T (w j))) :=
    fun j => ((continuousOn_fallingForm hT (hw j)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  refine (Integrable.fintype_prod h).congr (.of_forall fun τ => ?_)
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [indicator_apply]
  refine if_congr ⟨fun h => ⟨h, h⟩, fun h => h.1⟩ rfl rfl

/-- The iterated integral of a word of chords between falling strands. -/
def fallingIntegral (T : TangleB m 0) {d : ℕ} (w : Fin d → Fin m × Fin m) : ℂ :=
  (fallingPicture T).wordIntegral w

/-- **The terms of the integral of falling strands** are sums over the words of pairs of strands. -/
theorem unframedTerm_of_falls (hT : Falls T) (d : ℕ) :
    unframedTerm T d = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d •
      ∑ w : Fin d → Fin m × Fin m, if ∀ j, (w j).1 < (w j).2 then
        fallingIntegral T w • ofFeet (chordsWord w) else 0 := by
  have h (w : Fin d → Fin m × Fin m) (hw : ∀ j, (w j).1 < (w j).2) :
      (((wordSign (fun _ : Fin m => false) w : ℤ) : ℂ) * fallingIntegral T w) •
        deframed ((fallingPicture T).wordFeet w) = fallingIntegral T w • ofFeet (chordsWord w) := by
    have h1 : wordSign (fun _ : Fin m => false) w = 1 := Finset.prod_eq_one fun j _ => by simp
    rw [h1, wordFeet_fallingPicture, deframed_of_selfChords_eq_empty
      (selfChords_chordsWord fun j => (hw j).ne), Int.cast_one, one_mul]
  refine ((presents_fallingPicture hT).unframedTerm_eq_sum monotone_id Function.surjective_id d
    fun w hw _ => (integrable_wordIntegrand hT fun j => (hw j).ne).integrableOn).trans
      (congrArg _ (Finset.sum_congr rfl fun w _ => ?_))
  exact ite_congr rfl (h w) fun _ => rfl

/-- The integrand of a word vanishes outside the box. -/
theorem fallingIntegral_eq (T : TangleB m 0) {d : ℕ} (w : Fin d → Fin m × Fin m)
    {S : Set (Fin d → ℝ)} (hS : ∀ τ, τ ∈ S ↔ StrictAnti τ ∧ ∀ j, τ j ∈ Ioo 0 T.height) :
    fallingIntegral T w = ∫ τ in S, ∏ j, fallingForm T (w j) (τ j) := by
  have hM : MeasurableSet {τ : Fin d → ℝ | StrictAnti τ} := measurableSet_strictAnti d
  have hSe : S = {τ | StrictAnti τ} ∩ Set.pi univ fun _ => Ioo 0 T.height :=
    Set.ext fun τ => by simp [hS]
  have hSm : MeasurableSet S := hSe ▸ hM.inter (.univ_pi fun _ => measurableSet_Ioo)
  have h : ∀ τ ∈ S, (fallingPicture T).wordIntegrand w τ = ∏ j, fallingForm T (w j) (τ j) :=
    fun τ hτ => Finset.prod_congr rfl fun j _ => if_pos ⟨((hS τ).1 hτ).2 j, ((hS τ).1 hτ).2 j⟩
  rw [← setIntegral_congr_fun hSm h]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hM (fun τ hτ => ((hS τ).1 hτ).1)
    fun τ hτ => ?_
  have h' : ¬ ∀ j, τ j ∈ Ioo 0 T.height := fun h => hτ.2 ((hS τ).2 ⟨hτ.1, h⟩)
  obtain ⟨j, hj⟩ := not_forall.1 h'
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun h => hj h.1)

/-- The iterated integral of one chord. -/
theorem fallingIntegral_one (T : TangleB m 0) (a : Fin m × Fin m) :
    fallingIntegral T ![a] = ∫ t in Ioo 0 T.height, fallingForm T a t := by
  have hS : ∀ τ : Fin 1 → ℝ, τ ∈ {τ : Fin 1 → ℝ | 0 < τ 0 ∧ τ 0 < T.height} ↔
      StrictAnti τ ∧ ∀ j, τ j ∈ Ioo 0 T.height := fun τ => by
    simp [Subsingleton.strictAnti]
  rw [fallingIntegral_eq T _ hS]
  exact setIntegral_level_comp T.height (fun τ => Iff.rfl) fun τ _ => by simp

/-- The iterated integral of two chords, the first one above the second one. -/
theorem fallingIntegral_two (hT : Falls T) {a b : Fin m × Fin m} (ha : a.1 ≠ a.2)
    (hb : b.1 ≠ b.2) : fallingIntegral T ![a, b] =
      ∫ t in Ioo 0 T.height, fallingForm T a t * ∫ u in Ioo 0 t, fallingForm T b u := by
  have hS : ∀ τ : Fin 2 → ℝ, τ ∈ {τ : Fin 2 → ℝ | τ 1 < τ 0 ∧ 0 < τ 1 ∧ τ 0 < T.height} ↔
      StrictAnti τ ∧ ∀ j, τ j ∈ Ioo 0 T.height := fun τ => by
    rw [Fin.strictAnti_iff_succ_lt, Fin.forall_fin_one, Fin.forall_fin_two]
    exact ⟨fun ⟨h, h1, h0⟩ => ⟨h, ⟨h1.trans h, h0⟩, h1, h.trans h0⟩,
      fun ⟨h, h0, h1⟩ => ⟨h, h1.1, h0.2⟩⟩
  have hi : ∀ {a : Fin m × Fin m}, a.1 ≠ a.2 → IntegrableOn (fallingForm T a) (Ioo 0 T.height) :=
    fun ha => (continuousOn_fallingForm hT ha).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [fallingIntegral_eq T _ hS]
  exact setIntegral_two_levels_eq_iterated T.height (fun τ => Iff.rfl)
    (fun τ _ => by simp) (hi ha) (hi hb)

/-- **The term of degree one** is a combination of the chords between two strands. -/
theorem unframedTerm_one_of_falls (hT : Falls T) :
    unframedTerm T 1 = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∑ a : Fin m × Fin m with a.1 < a.2,
      (∫ t in Ioo 0 T.height, fallingForm T a t) • ofFeet (chordsWord ![a]) := by
  rw [unframedTerm_of_falls hT, pow_one, ← (Equiv.funUnique (Fin 1) (Fin m × Fin m)).symm.sum_comp,
    Finset.sum_filter]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  have h : (Equiv.funUnique (Fin 1) (Fin m × Fin m)).symm a = ![a] := funext fun j => by
    fin_cases j; rfl
  rw [h, ← fallingIntegral_one]
  exact if_congr Fin.forall_fin_one rfl rfl

/-- **The term of degree two** for three strands, seen by the weight system of the cross product. -/
theorem so3Strands_unframedTerm_two_of_falls {T : TangleB 3 0} (hT : Falls T) :
    Jacobi.so3Strands ℂ ![1, 1, 2] ![2, 0, 0] (unframedTerm T 2) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ 2 * (fallingIntegral T ![(0, 1), (1, 2)] -
        fallingIntegral T ![(0, 1), (0, 2)] - fallingIntegral T ![(0, 2), (1, 2)]) := by
  have h (a b : Fin 3 × Fin 3) : Jacobi.so3Strands ℂ ![1, 1, 2] ![2, 0, 0]
      (if ∀ j, (![a, b] j).1 < (![a, b] j).2 then
        fallingIntegral T ![a, b] • ofFeet (chordsWord ![a, b]) else 0) =
      fallingIntegral T ![a, b] * if a = (0, 1) ∧ b = (1, 2) then 1
        else if a = (0, 1) ∧ b = (0, 2) ∨ a = (0, 2) ∧ b = (1, 2) then -1 else 0 := by
    by_cases hab : ∀ j, (![a, b] j).1 < (![a, b] j).2
    · rw [if_pos hab, map_smul, so3Strands_ofFeet_chordsWord_two (a := a) (b := b) (hab 0) (hab 1),
        smul_eq_mul]
    · rw [if_neg hab, map_zero, if_neg, if_neg, mul_zero]
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hab (by decide)
      · rintro ⟨rfl, rfl⟩
        exact hab (by decide)
  rw [unframedTerm_of_falls hT, map_smul, smul_eq_mul, map_sum,
    ← (finTwoArrowEquiv (Fin 3 × Fin 3)).symm.sum_comp, Fintype.sum_prod_type]
  refine congrArg _ ?_
  refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b).trans ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, Prod.mk.injEq]
  simp
  ring

end ComparisonTheorems.StringLinkLog

end
