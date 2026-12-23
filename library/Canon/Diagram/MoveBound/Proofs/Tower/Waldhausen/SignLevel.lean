/-
Numbers of discs between two classes of labels of a listed space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCut
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.MemberLabels
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.SignDiscs
import Canon.Manifold3.SphereRecognition.Proofs.SpanComplex

/-!
# The surface between two classes of labels

Two disjoint classes of labels such that a tetrahedron meeting both has all its labels in them
give numbers of discs with at most one point on every edge.  The flat surface is where the weights
of the two classes are equal, and rescaling the weights of a list is a homeomorphism of its space.

## Main results

* `LowDimensionalTopology.Tower.exists_rescaling`, `LowDimensionalTopology.Tower.exists_signLevelNumbers`.

This file contains auxiliary lemmas only.
-/

open Set Function Manifold3 NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **Rescaling the weights** is a homeomorphism of the space of a list. -/
theorem exists_rescaling (d : ℕ × List (List ℕ)) {w : Fin (d.1 + 1) → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ e : tetrahedraSpace d ≃ₜ tetrahedraSpace d, ∀ u, 0 < ∑ j, u.1 j * w j ∧
      ∀ i, (e u).1 i = u.1 i * w i / ∑ j, u.1 j * w j := by
  have hpos : ∀ w : Fin (d.1 + 1) → ℝ, (∀ i, 0 < w i) → ∀ u : tetrahedraSpace d,
      0 < ∑ j, u.1 j * w j := fun w hw u => by
    obtain ⟨⟨h0, h1⟩, -⟩ := mem_space_iff_support.1 u.2
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (h0 j) (hw j).le)
      ⟨i, Finset.mem_univ i, mul_pos ((h0 i).lt_of_ne' hi) (hw i)⟩
  let f : ∀ w : Fin (d.1 + 1) → ℝ, (∀ i, 0 < w i) → tetrahedraSpace d → tetrahedraSpace d :=
    fun w hw u => ⟨fun i => u.1 i * w i / ∑ j, u.1 j * w j, by
      obtain ⟨⟨h0, -⟩, l, hl, hsupp⟩ := mem_space_iff_support.1 u.2
      refine mem_space_iff_support.2 ⟨⟨fun i =>
        div_nonneg (mul_nonneg (h0 i) (hw i).le) (hpos w hw u).le, ?_⟩, l, hl, fun i hi => ?_⟩
      · rw [← Finset.sum_div, div_self (hpos w hw u).ne']
      · exact hsupp i fun h => hi (by simp [h])⟩
  have hc : ∀ w hw, Continuous (f w hw) := fun w hw => by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (((continuous_apply i).comp continuous_subtype_val).mul continuous_const).div
      (continuous_finsetSum _ fun j _ =>
        ((continuous_apply j).comp continuous_subtype_val).mul continuous_const)
      fun u => (hpos w hw u).ne'
  have hinv : ∀ w hw w' hw', (∀ i, w i * w' i = 1) → LeftInverse (f w' hw') (f w hw) :=
    fun w hw w' hw' h u => by
    have hN := (hpos w hw u).ne'
    refine Subtype.ext (funext fun i => ?_)
    have key : ∀ j, u.1 j * w j / (∑ k, u.1 k * w k) * w' j = u.1 j / ∑ k, u.1 k * w k :=
      fun j => by rw [div_mul_eq_mul_div, mul_assoc, h j, mul_one]
    simp only [f, key, ← Finset.sum_div, (mem_space_iff_support.1 u.2).1.2]
    field_simp
  have hw' : ∀ i, 0 < (w i)⁻¹ := fun i => inv_pos.2 (hw i)
  let e : tetrahedraSpace d ≃ₜ tetrahedraSpace d :=
    { toFun := f w hw, invFun := f (fun i => (w i)⁻¹) hw'
      left_inv := hinv w hw _ hw' fun i => mul_inv_cancel₀ (hw i).ne'
      right_inv := hinv _ hw' w hw fun i => inv_mul_cancel₀ (hw i).ne'
      continuous_toFun := hc w hw, continuous_invFun := hc _ hw' }
  exact ⟨e, fun u => ⟨hpos w hw u, fun i => rfl⟩⟩

/-- A tetrahedron holds one disc of signs at most. -/
theorem sum_signType_le : ∀ u : Fin 4 → Bool, ∑ k : Fin 10, signType u k ≤ 1 := by
  decide

/-- Every type separates some corner. -/
theorem separatedCorners_nonempty : ∀ k : Fin 7, (separatedCorners k).Nonempty := by
  decide

open scoped Classical in
/-- Weights with equal sums over a class and off it meet both. -/
theorem exists_both_of_equal_sums {n : ℕ} {P : Fin n → Prop} {v : Fin n → ℝ}
    (hpos : 0 < ∑ i, v i)
    (he : (∑ i, if P i then v i else 0) = ∑ i, if P i then 0 else v i) :
    (∃ i, v i ≠ 0 ∧ P i) ∧ ∃ i, v i ≠ 0 ∧ ¬ P i := by
  have hsum : (∑ i, if P i then v i else 0) + (∑ i, if P i then 0 else v i) = ∑ i, v i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  constructor <;> by_contra hcon <;> push Not at hcon
  · have : (∑ i, if P i then v i else 0) = 0 := Finset.sum_eq_zero fun i _ => by
      split_ifs with h
      · exact by_contra fun hi => hcon i hi h
      · rfl
    linarith
  · have : (∑ i, if P i then 0 else v i) = 0 := Finset.sum_eq_zero fun i _ => by
      split_ifs with h
      · rfl
      · exact by_contra fun hi => h (hcon i hi)
    linarith

open scoped Classical in
/-- **The numbers of discs between two classes of labels.** -/
theorem exists_signLevelNumbers {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {plus minus : Fin (d.1 + 1) → Prop} (hpm : ∀ v, minus v → ¬ plus v)
    (hboth : ∀ m ∈ d.2, (∃ v : Fin (d.1 + 1), (v : ℕ) ∈ m ∧ plus v) →
      (∃ v : Fin (d.1 + 1), (v : ℕ) ∈ m ∧ minus v) →
      ∀ v : Fin (d.1 + 1), (v : ℕ) ∈ m → plus v ∨ minus v) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ t, ∑ k : Fin 10, y (t, k) ≤ 1) ∧
      (∀ t a b, edgeGaps y t a b ≤ 2) ∧
      (∃ pos : Fin (d.1 + 1) → Fin (d.1 + 1) → Prop,
        ∀ t (k : Fin 7) (a b : Fin 4), y (t, k.castLE (by norm_num)) ≠ 0 →
          a ∈ separatedCorners k → b ∉ separatedCorners k →
          (pos (V t a) (V t b) ↔ ¬ pos (V t b) (V t a)) ∧
          ∀ a' b', a' ∈ separatedCorners k → b' ∉ separatedCorners k →
            (pos (V t a) (V t b) ↔ pos (V t a') (V t b'))) ∧
      (∃ ν, IsEdgeSideChoice V y ν) ∧
      ∀ u ∈ tetrahedraSpace d, u ∈ placedBand V y {0} ↔
        (∀ i, u i ≠ 0 → plus i ∨ minus i) ∧
          (∑ i, if plus i then u i else 0) = ∑ i, if plus i then 0 else u i := by
  obtain ⟨V, hlab, hVinj, hrange, hVmem, hspace⟩ := exists_memberLabels hd
  have hall : ∀ t, (∃ b, plus (V t b)) → (∃ b, minus (V t b)) →
      ∀ b, plus (V t b) ∨ minus (V t b) := fun t hp hm b => by
    obtain ⟨m, hm', hmV⟩ := hVmem t
    exact hboth m hm' (hp.imp' (V t) fun b h => ⟨(hmV _).1 ⟨b, rfl⟩, h⟩)
      (hm.imp' (V t) fun b h => ⟨(hmV _).1 ⟨b, rfl⟩, h⟩) _ ((hmV _).1 ⟨b, rfl⟩)
  let sgn : Fin (tetraList d).length → Fin 4 → Bool := fun t b =>
    decide ((∃ b', plus (V t b')) ∧ (∃ b', minus (V t b')) ∧ plus (V t b))
  have hsgn : ∀ t b, sgn t b = true ↔
      (∃ b', plus (V t b')) ∧ (∃ b', minus (V t b')) ∧ plus (V t b) :=
    fun t b => decide_eq_true_iff
  have hdiff : ∀ t b b', sgn t b ≠ sgn t b' ↔
      plus (V t b) ∧ minus (V t b') ∨ minus (V t b) ∧ plus (V t b') := by
    intro t b b'
    constructor
    · intro hne
      cases hb : sgn t b with
      | true =>
        obtain ⟨hp, hm, hpb⟩ := (hsgn t b).1 hb
        refine Or.inl ⟨hpb, (hall t hp hm b').resolve_left fun h => hne ?_⟩
        rw [hb, (hsgn t b').2 ⟨hp, hm, h⟩]
      | false =>
        have hb' : sgn t b' = true := by
          cases hc : sgn t b' with
          | false => exact absurd (hb.trans hc.symm) hne
          | true => rfl
        obtain ⟨hp, hm, hpb⟩ := (hsgn t b').1 hb'
        refine Or.inr ⟨(hall t hp hm b).resolve_left fun h => ?_, hpb⟩
        simp [(hsgn t b).2 ⟨hp, hm, h⟩] at hb
    · rintro (⟨hp, hm⟩ | ⟨hm, hp⟩) e
      · exact hpm _ hm ((hsgn t b').1 (e ▸ (hsgn t b).2 ⟨⟨b, hp⟩, ⟨b', hm⟩, hp⟩)).2.2
      · exact hpm _ hm ((hsgn t b).1 (e.symm ▸ (hsgn t b').2 ⟨⟨b', hp⟩, ⟨b, hm⟩, hp⟩)).2.2
  have hcross : ∀ t b b', sgn t b ≠ sgn t b' → (∃ b, plus (V t b)) ∧ ∃ b, minus (V t b) := by
    intro t b b' h
    rcases (hdiff t b b').1 h with ⟨hp, hm⟩ | ⟨hm, hp⟩
    exacts [⟨⟨b, hp⟩, b', hm⟩, ⟨⟨b', hp⟩, b, hm⟩]
  have hone : ∀ t, (∃ b, plus (V t b)) → (∃ b, minus (V t b)) →
      ∀ b, sgn t b = true ↔ plus (V t b) := fun t hp hm b =>
    (hsgn t b).trans ⟨fun e => e.2.2, fun e => ⟨hp, hm, e⟩⟩
  have hsep : ∀ t (k : Fin 7), signCoords sgn (t, k.castLE (by norm_num)) ≠ 0 →
      (∃ b, plus (V t b)) ∧ (∃ b, minus (V t b)) ∧
        ((∀ b, b ∈ separatedCorners k ↔ sgn t b = false) ∨
          ∀ b, b ∈ separatedCorners k ↔ sgn t b = true) := by
    intro t k hk
    have hk' : separatesSigns (sgn t) k = true := by
      by_contra hc
      simp [signCoords, signType, hc] at hk
    obtain ⟨b, b', hbb⟩ := (exists_separatesSigns _).1 ⟨k, hk'⟩
    obtain ⟨hp, hm⟩ := hcross t b b' hbb
    exact ⟨hp, hm, mem_separatedCorners_of_separatesSigns _ k hk'⟩
  refine ⟨V, signCoords sgn, hlab,
    isLabelledNumbers_signCoords _ hVinj hrange fun t u b e b' e' hb he => by
      rw [← not_iff_not, ← ne_eq, ← ne_eq, hdiff, hdiff, hb, he],
    fun t => sum_signType_le _, fun t a b => ?_, ?_, ?_, fun u hu => ?_⟩
  · rw [edgeGaps_signCoords]
    split_ifs <;> norm_num
  · refine ⟨fun v _ => plus v, fun t k a b hk ha hb => ?_⟩
    obtain ⟨hp, hm, hcase⟩ := hsep t k hk
    simp only [← hone t hp hm]
    constructor
    · rcases hcase with hc | hc <;> rw [hc] at ha hb <;> simp_all
    · intro a' b' ha' hb'
      rcases hcase with hc | hc <;> rw [hc] at ha ha' <;> simp_all
  · refine ⟨fun q => decide (∀ b ∈ separatedCorners q.2.1, sgn q.1 b = false),
      fun t u k k' j j' z z' b b' hj hj' _ _ _ _ _ hbb => ?_⟩
    have hval : ∀ t (k : Fin 7) (b : Fin 4),
        signCoords sgn (t, k.castLE (by norm_num)) ≠ 0 →
        xor (decide (b ∈ separatedCorners k))
            (decide (∀ b ∈ separatedCorners k, sgn t b = false)) = decide (plus (V t b)) := by
      intro t k b hk
      obtain ⟨hp, hm, hcase⟩ := hsep t k hk
      rw [show decide (plus (V t b)) = sgn t b by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, hone t hp hm]]
      obtain ⟨b₀, hb₀⟩ := separatedCorners_nonempty k
      rcases hcase with hc | hc
      · rw [decide_eq_true (p := ∀ c ∈ separatedCorners k, sgn t c = false)
          fun c hcs => (hc c).1 hcs]
        cases hsb : sgn t b <;> simp [hc, hsb]
      · rw [decide_eq_false (p := ∀ c ∈ separatedCorners k, sgn t c = false)
          fun hz => by simpa [(hc b₀).1 hb₀] using hz b₀ hb₀]
        cases hsb : sgn t b <;> simp [hc, hsb]
    rw [hval t k b (by omega), hval u k' b' (by omega)]
    simp only [hbb]
  -- the flat surface
  obtain ⟨t, z, rfl⟩ := (hspace u).1 hu
  have hu1 := Haken.placeMap_mem_stdSimplex t hVinj z
  have hsum : (∑ i, if plus i then placeMap V t z i else 0) +
      (∑ i, if plus i then 0 else placeMap V t z i) = 1 := by
    rw [← Finset.sum_add_distrib, ← hu1.2]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hQ : ∀ (t : Fin (tetraList d).length) (z : stdSimplex ℝ (Fin 4)),
      (∃ b, plus (V t b)) → (∃ b, minus (V t b)) →
      (∑ i, if plus i then placeMap V t z i else 0) =
        ∑ b, if sgn t b = true then (z : Fin 4 → ℝ) b else 0 := by
    intro t z hp hm
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (V t))) fun v _ hv => by
      rw [placeMap_apply_of_notMem t _ fun b e =>
        hv (Finset.mem_image.2 ⟨b, Finset.mem_univ b, e⟩), ite_self],
      Finset.sum_image fun a _ b _ e => hVinj t e]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [placeMap_apply_label hVinj, hone t hp hm]
  constructor
  · intro hband
    obtain ⟨t', z', hz', he⟩ := mem_iUnion.1 hband
    obtain ⟨⟨b, b', hbb⟩, hlev⟩ := (mem_flatBand_signCoords sgn (by simp) t' z').1 hz'
    obtain ⟨hp, hm⟩ := hcross t' b b' hbb
    simp only at he
    refine ⟨fun i hi => ?_, ?_⟩
    · by_contra hcon
      refine hi ?_
      rw [← he]
      exact placeMap_apply_of_notMem t' _ fun b e => hcon (e ▸ hall t' hp hm b)
    · have h2 := hQ t' z' hp hm
      rw [mem_singleton_iff] at hlev
      rw [he] at h2
      linarith
  · rintro ⟨hsupp, heq⟩
    have hmem : ∀ i, placeMap V t z i ≠ 0 → ∃ b, V t b = i := fun i hi => by
      by_contra hcon
      push Not at hcon
      exact hi (placeMap_apply_of_notMem t _ hcon)
    obtain ⟨⟨i, hi, hpi⟩, ⟨j, hj, hnj⟩⟩ :=
      exists_both_of_equal_sums (hu1.2.symm ▸ one_pos) heq
    obtain ⟨bi, rfl⟩ := hmem i hi
    obtain ⟨bj, rfl⟩ := hmem j hj
    have hmj := (hsupp _ hj).resolve_left hnj
    refine mem_iUnion.2 ⟨t, z, (mem_flatBand_signCoords sgn (by simp) t z).2
      ⟨⟨bi, bj, (hdiff t bi bj).2 (Or.inl ⟨hpi, hmj⟩)⟩, ?_⟩, rfl⟩
    rw [mem_singleton_iff, ← hQ t z ⟨bi, hpi⟩ ⟨bj, hmj⟩]
    linarith

end LowDimensionalTopology.Tower
