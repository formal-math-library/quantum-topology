/-
Straight presentations of framed tangles with standard ends.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.Respeed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TubeUnique.Unique
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PresentedExists

/-!
# Straight presentations of framed tangles

Up to isotopy with free ends a framed tangle with standard ends has arcs running into the cube
at one constant speed, and linear tubes around them, continued straight outside; the speed is then
changed to one.  So every presented class can be stacked.

## Main results

* `FiniteTypeFoundations.HasStandardEnds.exists_isStraightPresentation`.
-/

open Set Topology
open scoped ContDiff
open Real (smoothTransition)

noncomputable section

namespace FiniteTypeFoundations

open RelativeKirby

variable {g f k : ℕ} {S : FramedTangleB (g + f) k}

/-- The line into the cube over an end, with the parameter running as on the arc. -/
private def endLine (c : ℝ) (a : ArcIndex g f) (e : Bool) (p : ℝ × ℂ) : Space :=
  flatEnd a e p.2 + (c * (if e then 1 - p.1 else p.1)) • inward a

private theorem contDiff_endLine (c : ℝ) (a : ArcIndex g f) (e : Bool) :
    ContDiff ℝ ∞ (endLine c a e) := by
  have h : endLine c a e = fun p : ℝ × ℂ =>
      endLinear a e (c * (if e then 1 - p.1 else p.1), p.2) + flatEnd a e 0 :=
    funext fun p => (endChart_apply a e (c * (if e then 1 - p.1 else p.1), p.2)).symm.trans rfl
  rw [h]
  refine ((endLinear a e).contDiff.comp ((contDiff_const.mul ?_).prodMk contDiff_snd)).add
    contDiff_const
  cases e
  · simpa using contDiff_fst
  · simpa using contDiff_const.sub contDiff_fst

/-- Linear tubes over ends of constant speed are straight. -/
private theorem arcLinearTube_eq_endLine (hb : S.HasBlackboardEnds) {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hcore : ∀ (a : ArcIndex g f) (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - (if e then 1 else 0)| ≤ η → arcCore S a t = endLine c a e (t, 0)) :
    ∃ δ > 0, δ ≤ η ∧ ∀ a (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1, |t - (if e then 1 else 0)| ≤ δ →
      (∀ w, arcLinearTube S a (t, w) = endLine c a e (t, w)) ∧
        S.arcFrame (finSumFinEquiv a) t = (0, -1, 0) := by
  obtain ⟨ε, hε, hframe⟩ := hb.exists_forall
  refine ⟨min η ε, lt_min hη hε, min_le_left _ _, fun a e t ht hte => ?_⟩
  have hte' := hte.trans (min_le_left η ε)
  have hF : S.arcFrame (finSumFinEquiv a) t = (0, -1, 0) := by
    refine hframe _ t ?_
    have := abs_le.1 (hte.trans (min_le_right η ε))
    cases e <;> simp at this
    · exact Or.inl ⟨ht.1, by linarith⟩
    · exact Or.inr ⟨by linarith, ht.2⟩
  refine ⟨fun w => ?_, hF⟩
  set z : ℝ := if e then -c else c
  let I : Set ℝ := if e then Icc (1 - η) 1 else Icc 0 η
  have hI : t ∈ I ∧ UniqueDiffOn ℝ I ∧
      ∀ s ∈ I, s ∈ Icc (0 : ℝ) 1 ∧ |s - (if e then 1 else 0)| ≤ η := by
    have := abs_le.1 hte'
    cases e <;> simp only [I, Bool.false_eq_true, if_false, if_true] at this ⊢
    · refine ⟨⟨ht.1, by linarith⟩, uniqueDiffOn_Icc hη, fun s hs =>
        ⟨⟨hs.1, by linarith [hs.2]⟩, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩⟩
    · refine ⟨⟨by linarith, ht.2⟩, uniqueDiffOn_Icc (by linarith), fun s hs =>
        ⟨⟨by linarith [hs.1], hs.2⟩, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩⟩
  have hl : HasDerivAt (fun s => endLine c a e (s, (0 : ℂ))) (z • inward a) t := by
    refine ((HasDerivAt.smul_const ?_ (inward a)).const_add (flatEnd a e 0))
    cases e <;> simp only [z, Bool.false_eq_true, if_false, if_true]
    · simpa using (hasDerivAt_id t).const_mul c
    · simpa using ((hasDerivAt_id t).const_sub 1).const_mul c
  have hd : deriv (arcCore S a) t = z • inward a := by
    have h := (hl.hasDerivWithinAt (s := I)).congr
      (fun s hs => hcore a e s (hI.2.2 s hs).1 (hI.2.2 s hs).2)
      (hcore a e t ht hte')
    rw [← h.derivWithin (hI.2.1 t hI.1)]
    exact ((((contDiff_arcCore S a).differentiable (by simp)) t).derivWithin (hI.2.1 t hI.1)).symm
  have hA : arcSide S a t = !₂[0, -(1 / 12), 0] := by
    rw [arcSide, hF, boxLinear_apply]
    ext i
    fin_cases i <;> simp [boxToCubeLinear]
  have ht' := hcore a e t ht hte'
  have hdepth : endDepth a (arcCore S a t) = c * (if e then 1 - t else t) := by
    rw [ht']
    rcases a with i | i <;> cases e <;>
      simp [endLine, endDepth, flatEnd, inward, ArcIndex.isTop, faceHeight]
  rw [arcLinearTube_eq_flatEnd a e ht (by rw [ht']; cases e <;> simp [endLine, flatEnd, inward])
    (by rw [ht']; cases e <;> simp [endLine, flatEnd, inward]) (by rw [hd]; simp [inward])
    (by rw [hd]; simp [inward]) hA ?_ w, hdepth]
  · rfl
  · rw [hd]
    rcases a with i | i <;> cases e <;>
      simp [z, inward, ArcIndex.isTop, faceHeight, hc]

/-- A map equal to another over one parameter has the same derivative across it. -/
private theorem fderiv_across_congr {K K' : ℝ × ℂ → Space} {t : ℝ} (hK : ContDiff ℝ ∞ K)
    (hK' : ContDiff ℝ ∞ K') (h : ∀ w, K' (t, w) = K (t, w)) :
    fderiv ℝ K' (t, 0) (0, 1) = fderiv ℝ K (t, 0) (0, 1) := by
  have key : ∀ {F : ℝ × ℂ → Space}, ContDiff ℝ ∞ F →
      fderiv ℝ (fun w : ℂ => F (t, w)) 0 1 = fderiv ℝ F (t, 0) (0, 1) := fun {F} hF => by
    have h := (((hF.differentiable (by simp)) (t, 0)).hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))).fderiv
    rw [show (fun w : ℂ => F (t, w)) = F ∘ Prod.mk t from rfl, h]
    simp
  rw [← key hK, ← key hK', funext h]

/-- Tubes continued straight beyond the ends. -/
private theorem exists_areTubesOf_straight (hS : HasStandardEnds S)
    (hv : S.toTangleB.HasVerticalEnds) (hb : S.HasBlackboardEnds) {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η) (hη' : η ≤ 1 / 2)
    (hcore : ∀ (a : ArcIndex g f) (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - (if e then 1 else 0)| ≤ η → arcCore S a t = endLine c a e (t, 0)) :
    ∃ K J, ∃ δ > 0, AreTubesOf S K J ∧ TubesStraight K (fun _ => c) δ ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → t < δ ∨ 1 - δ < t → S.arcFrame i t = (0, -1, 0) := by
  obtain ⟨K, J, hT, δ₁, hδ₁, hK⟩ := hS.exists_areTubesOf_linear_ends hv hb
  obtain ⟨δ₂, hδ₂, hδ₂η, hline⟩ := arcLinearTube_eq_endLine hb hc hη hη' hcore
  set δ : ℝ := min (min δ₁ δ₂) (1 / 4)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hle₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : δ ≤ 1 / 4 := min_le_right _ _
  let χ : ℝ → ℝ := fun t => 1 - smoothTransition (2 * t / δ - 1)
  have hχ : ContDiff ℝ ∞ χ := contDiff_const.sub (smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const))
  have hχ0 : ∀ t, δ ≤ t → χ t = 0 := fun t ht => by
    simp only [χ]
    rw [smoothTransition.one_of_one_le
      (by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith), sub_self]
  have hχ1 : ∀ t, t ≤ δ / 2 → χ t = 1 := fun t ht => by
    simp [χ, smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((div_le_one hδ).2 (by linarith : 2 * t ≤ δ)))]
  let K' : ArcIndex g f → ℝ × ℂ → Space := fun a p =>
    K a p + χ p.1 • (endLine c a false p - K a p) + χ (1 - p.1) • (endLine c a true p - K a p)
  have hsm : ∀ a, ContDiff ℝ ∞ (K' a) := fun a => by
    have hKa := (hT.1 a).1
    exact (hKa.add ((hχ.comp contDiff_fst).smul ((contDiff_endLine c a false).sub hKa))).add
      ((hχ.comp (contDiff_const.sub contDiff_fst)).smul ((contDiff_endLine c a true).sub hKa))
  -- nothing changes over the parameters of the arcs
  have heq : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, K' a (t, w) = K a (t, w) := fun a t ht w => by
    have h0 : χ t • (endLine c a false (t, w) - K a (t, w)) = 0 := by
      rcases le_total δ t with h | h
      · simp [hχ0 t h]
      · rw [hK a t (Or.inl (h.trans hle₁)) w, (hline a false t ht
          (by simpa [abs_of_nonneg ht.1] using h.trans hle₂)).1 w, sub_self, smul_zero]
    have h1 : χ (1 - t) • (endLine c a true (t, w) - K a (t, w)) = 0 := by
      rcases le_total δ (1 - t) with h | h
      · simp [hχ0 _ h]
      · rw [hK a t (Or.inr (by linarith)) w, (hline a true t ht (by
          rw [if_pos rfl, abs_le]; constructor <;> linarith [ht.2])).1 w, sub_self, smul_zero]
    simp only [K', h0, h1, add_zero]
  obtain ⟨hA, hJ, he, hi, hj, hKi, hJi, hd⟩ := hT
  refine ⟨K', J, δ / 2, half_pos hδ, ⟨fun a => ⟨hsm a, fun t ht => ?_⟩, hJ, fun a w hw => ?_,
    fun a t ht w hw => ?_, hj, ?_, hJi, fun a j t w t' w' ht hw hw' => ?_⟩,
    fun a w t ht => ?_, fun i t ht ht' => ?_⟩
  · obtain ⟨h0, c', d', hc', hd'⟩ := (hA a).2 t ht
    exact ⟨(heq a t ht 0).trans h0, c', d', hc',
      (fderiv_across_congr (hA a).1 (hsm a) (heq a t ht)).trans hd'⟩
  · rw [heq a 0 (left_mem_Icc.2 zero_le_one), heq a 1 (right_mem_Icc.2 zero_le_one)]
    exact he a w hw
  · rw [heq a t (Ioo_subset_Icc_self ht)]; exact hi a t ht w hw
  · refine hKi.congr ?_
    rintro ⟨a, t, w⟩ ⟨ht, -⟩
    exact (heq a t ht w).symm
  · rw [heq a t ht]; exact hd a j t w t' w' ht hw hw'
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    constructor
    · simp only [K', hχ1 t h2.le, hχ0 (1 - t) (by linarith)]
      simp [endLine]
    · simp only [K', hχ0 (1 + t) (by linarith), hχ1 (1 - (1 + t)) (by linarith)]
      simp [endLine, mul_comm c]
      abel
  · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
    rcases ht' with h | h
    · exact (hline a false t ht (by simp [abs_of_nonneg ht.1]; linarith)).2
    · exact (hline a true t ht (by rw [if_pos rfl, abs_le]; constructor <;> linarith [ht.2])).2

/-- **A framed tangle with standard ends is isotopic to a straight presentation.** -/
theorem HasStandardEnds.exists_isStraightPresentation (hS : HasStandardEnds S) :
    ∃ (S' : FramedTangleB (g + f) k) (B : BottomTopTangle g f),
      S'.FreeEndIsotopic S ∧ IsStraightPresentation S' B fun _ => 1 := by
  obtain ⟨S₁, -, -, h₁, B₁, -, hB₁, -⟩ := exists_freeEndIsotopic_isPresentedClass hS
  obtain ⟨S₂, hr, hw, hh, hB₂⟩ := exists_rescale_two hB₁
  obtain ⟨c₀, hc₀, hn⟩ := exists_normalTubes hB₂ hw hh
  obtain ⟨S₃, K₀, J₀, η, hiso, hN⟩ := hn (c₀ / 2) ⟨half_pos hc₀, half_lt_self hc₀⟩
  have hη := hN.length_pos
  have hη' : η ≤ 1 / 2 := hN.length_le.trans (by norm_num)
  have hcore : ∀ (a : ArcIndex g f) (e : Bool), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - (if e then 1 else 0)| ≤ η → arcCore S₃ a t = endLine (c₀ / 2) a e (t, 0) := by
    intro a e t ht hte
    rw [show arcCore S₃ a t = K₀ a (t, 0) from ((hN.soft.arc_core a t ht).2.1).symm]
    have := abs_le.1 hte
    cases e <;> simp at this
    · have h := hN.straight a false t 0 ⟨ht.1, by linarith⟩ (by norm_num)
      simpa [endParam, endLine, straightEnd_eq] using h
    · have h := hN.straight a true (1 - t) 0 ⟨by linarith [ht.2], by linarith⟩ (by norm_num)
      simpa [endParam, endLine, straightEnd_eq] using h
  have hends : HasStandardEnds S₃ := fun a e => by
    have he := hN.soft.arc_ends a 0 (by norm_num)
    cases e
    · exact ((hN.soft.arc_core a 0 (left_mem_Icc.2 zero_le_one)).2.1.symm).trans he.1
    · exact ((hN.soft.arc_core a 1 (right_mem_Icc.2 zero_le_one)).2.1.symm).trans he.2
  obtain ⟨K, J, δ, hδ, hT, hstr, hframe⟩ :=
    exists_areTubesOf_straight hends hN.vertical hN.blackboard (half_pos hc₀) hη hη' hcore
  obtain ⟨B, hB⟩ := hT.exists_isFilledBy
  have h₃ : IsStraightPresentation S₃ B fun _ => c₀ / 2 :=
    ⟨hN.soft.width, fun _ => half_pos hc₀, K, J, δ, hδ, hT, hstr, hframe, hB⟩
  obtain ⟨S', hS', -, hS's⟩ := h₃.exists_respeed (H := 2) (α := 2 / c₀) (β := 2 / c₀) two_pos
    (by positivity) (by positivity)
  refine ⟨S', B, ?_, ?_⟩
  · exact hS'.trans (((FramedTangleB.IsotopicB.freeEndIsotopic
      ⟨S₂, FramedTangleB.IsRescaling.refl S₂, hiso⟩).symm).trans
        (hr.isotopic.freeEndIsotopic.symm.trans h₁.symm))
  · have e : (fun a : ArcIndex g f =>
        (if ArcIndex.isTop a then 2 / c₀ else 2 / c₀) * (c₀ / 2)) = fun _ => 1 :=
      funext fun a => by rw [ite_self]; field_simp
    exact e ▸ hS's

end FiniteTypeFoundations

end
