/-
All saddles of one index are put at one height.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Ordering

/-!
# Levelling the saddles

Two heights that increase along one field and agree at the ends are joined by a segment of such
heights.  So a saddle of index one that can be moved below a level can be moved onto it, and all
saddles of index one can be put at one height, and those of index two at another.

## Main results

* `Sutured.EndFlow.IsEndPair.segment`: the segment of two pairs with one field.
* `Sutured.EndFlow.IsEndPair.exists_levelled_height`: two levels for the saddles.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f f' : M → ℝ}

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

omit [IsManifold (𝓡 n) ∞ P] in
/-- Two pairs with one field whose heights agree off a compact part of the interior are joined by
a segment of pairs. -/
theorem segment (h' : IsEndPair ι v f') (hc : IsChange ι v f v f') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsEndPair ι v (fun q => f q + t * (f' q - f q)) ∧
      IsChange ι v f v fun q => f q + t * (f' q - f q) := by
  obtain ⟨K, hK, hKe⟩ := hc.exists_compact
  have hι := h.isInteriorModel
  have hb : ∀ q, (𝓡∂ n).IsBoundaryPoint q → f' q = f q := fun q hq =>
    (hKe q fun ⟨y, _, hy⟩ =>
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hy ▸ hι.mem_interior y) hq).2
  have habs : ∀ {a b c : ℝ}, |a| ≤ c → |b| ≤ c → |a + t * (b - a)| ≤ c := fun {a b c} ha hb => by
    simp only [_root_.abs_le] at ha hb ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  refine ⟨⟨hι, h.contMDiff_field,
    h.contMDiff_height.add (contMDiff_const.mul (h'.contMDiff_height.sub h.contMDiff_height)),
    fun q => habs (h.abs_le q) (h'.abs_le q), fun y => ?_, h.tangent, fun q hq => ?_, h.linear,
    h.finite_zero, fun q hq => ?_⟩, ⟨⟨K, hK, fun q hq => ⟨rfl, ?_⟩⟩, fun y hy =>
      ⟨hy, Eventually.of_forall fun _ => rfl⟩⟩⟩
  · exact (habs (le_max_left _ |f' (ι y)|) (le_max_right _ _)).trans_lt
      (max_lt (h.abs_lt y) (h'.abs_lt y))
  · simpa [hb q hq] using h.eq_zero_iff q hq
  · have hd : HasMFDerivAt (𝓡∂ n) 𝓘(ℝ, ℝ) (fun r => f r + t * (f' r - f r)) q
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from
          (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q) +
            t • ((show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f' q) -
              (show EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q))) :=
      (h.contMDiff_height.mdifferentiable (by simp) q).hasMFDerivAt.add
        (((h'.contMDiff_height.mdifferentiable (by simp) q).hasMFDerivAt.sub
          (h.contMDiff_height.mdifferentiable (by simp) q).hasMFDerivAt).const_smul t)
    rw [hd.mfderiv]
    have h1 := h.increases q hq
    have h2 := h'.increases q hq
    show 0 < (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (v q)) + t *
      ((show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f' q (v q)) -
        (show ℝ from mfderiv (𝓡∂ n) 𝓘(ℝ, ℝ) f q (v q)))
    rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; linarith
    · nlinarith [mul_pos h0 h2, mul_nonneg (sub_nonneg.2 ht.2) h1.le]
  · simp [(hKe q hq).2]

variable [T2Space M] [T2Space P] [CompactSpace M]

/-- The saddles of index one are put at one height not above any of them by a change of the height
alone, which keeps the heights of the other zeros. -/
theorem exists_levelled_saddles (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) {α : ℝ} (hα : -1 < α)
    (hle : ∀ p, IsLinearZero (pullField ι v) p 1 → α ≤ f (ι p)) :
    ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧
      (∀ p, IsLinearZero (pullField ι v) p 1 → f' (ι p) = α) ∧
      ∀ p, IsLinearZero (pullField ι v) p 2 → f' (ι p) = f (ι p) := by
  classical
  have hfin : {p | IsLinearZero (pullField ι v) p 1}.Finite :=
    h.finite_zero.subset fun p hp => pullField_eq_zero_of_isLinearZero hp
  suffices ∀ s : Finset P, (∀ p ∈ s, IsLinearZero (pullField ι v) p 1) →
      ∃ f', IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ (∀ p ∈ s, f' (ι p) = α) ∧
        ∀ r, pullField ι v r = 0 → r ∉ s → f' (ι r) = f (ι r) by
    obtain ⟨f', h', hc', hs, hr⟩ := this hfin.toFinset fun p hp => hfin.mem_toFinset.1 hp
    refine ⟨f', h', hc', fun p hp => hs p (hfin.mem_toFinset.2 hp), fun p hp => hr p
      (pullField_eq_zero_of_isLinearZero hp) fun hps => ?_⟩
    exact absurd (IsLinearZero.unique (hfin.mem_toFinset.1 hps) hp) (by norm_num)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨f, h, IsChange.refl, by simp, fun _ _ _ => rfl⟩
  | insert p s hps ih =>
    intro hs
    obtain ⟨f₁, h₁, hc₁, hs₁, hr₁⟩ := ih fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hp := hs p (Finset.mem_insert_self _ _)
    have hp₁ : α ≤ f₁ (ι p) :=
      (hr₁ p (pullField_eq_zero_of_isLinearZero hp) hps).symm ▸ hle p hp
    obtain ⟨f₂, h₂, hc₂, hp₂, -, hr₂⟩ :=
      h₁.exists_lowered_saddle hz (HasLowBranches.of_isChange h hc₁ hlow) hp hα hp₁
        isClosed_empty (by simp) (notMem_empty p)
    have hne : (0 : ℝ) < f₁ (ι p) - f₂ (ι p) := by linarith
    set t := (f₁ (ι p) - α) / (f₁ (ι p) - f₂ (ι p)) with htdef
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hp₁) hne.le, (div_le_one hne).2 (by linarith)⟩
    obtain ⟨h₃, hc₃⟩ := h₁.segment h₂ hc₂ ht
    refine ⟨_, h₃, hc₁.trans hc₃, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun q hq => ?_⟩,
      fun r hr hrs => ?_⟩
    · have := div_mul_cancel₀ (f₁ (ι p) - α) hne.ne'
      show f₁ (ι p) + t * (f₂ (ι p) - f₁ (ι p)) = α
      rw [htdef]
      linarith
    · show f₁ (ι q) + t * (f₂ (ι q) - f₁ (ι q)) = α
      rw [hr₂ q (pullField_eq_zero_of_isLinearZero (hs q (Finset.mem_insert_of_mem hq)))
        fun e => hps (e ▸ hq), hs₁ q hq]
      ring
    · rw [Finset.mem_insert, not_or] at hrs
      show f₁ (ι r) + t * (f₂ (ι r) - f₁ (ι r)) = f (ι r)
      rw [hr₂ r hr hrs.1, hr₁ r hr hrs.2]
      ring

end IsEndPair

/-! ## Both sides in dimension three -/

section Three

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin 3)} {f : M → ℝ} [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

/-- A pair with saddles only, whose branches come from the ends, has a height with all saddles of
index one at one negative level and all of index two at one positive level. -/
theorem exists_levelled_height (hz : ∀ z, pullField ι v z = 0 →
      IsLinearZero (pullField ι v) z 1 ∨ IsLinearZero (pullField ι v) z 2)
    (hlow : HasLowBranches ι v f) (hhigh : HasLowBranches ι (fun q => -v q) fun q => -f q) :
    ∃ f' α β, IsEndPair ι v f' ∧ IsChange ι v f v f' ∧ α ∈ Ioo (-1 : ℝ) 0 ∧
      β ∈ Ioo (0 : ℝ) 1 ∧ (∀ p, IsLinearZero (pullField ι v) p 1 → f' (ι p) = α) ∧
      ∀ p, IsLinearZero (pullField ι v) p 2 → f' (ι p) = β := by
  classical
  obtain ⟨g, hg, hcg, hneg, hpos⟩ := h.exists_ordered_height hz hlow hhigh
  -- a level in `(-1, 0)` below the given negative values, and likewise above the positive ones
  have key : ∀ (u : P → ℝ) (S : Set P), S.Finite → (∀ p ∈ S, u p ∈ Ioo (-1 : ℝ) 0) →
      ∃ α ∈ Ioo (-1 : ℝ) 0, ∀ p ∈ S, α ≤ u p := fun u S hS hu => by
    obtain ⟨α, hα, hmin⟩ := Set.exists_min_image _ id ((hS.image u).insert (-(1 / 2)))
      (Set.insert_nonempty _ _)
    refine ⟨α, ?_, fun p hp => hmin _ (Or.inr (mem_image_of_mem u hp))⟩
    rcases hα with rfl | ⟨p, hp, rfl⟩
    · norm_num
    · exact hu p hp
  have hfin : ∀ k, {p | IsLinearZero (pullField ι v) p k}.Finite := fun k =>
    h.finite_zero.subset fun p hp => pullField_eq_zero_of_isLinearZero hp
  obtain ⟨α, hα, hαle⟩ := key (fun p => g (ι p)) _ (hfin 1) fun p hp =>
    ⟨(_root_.abs_lt.1 (hg.abs_lt p)).1, hneg p hp⟩
  obtain ⟨β, hβ, hβle⟩ := key (fun p => -g (ι p)) _ (hfin 2) fun p hp =>
    ⟨by linarith [(_root_.abs_lt.1 (hg.abs_lt p)).2], neg_lt_zero.2 (hpos p hp)⟩
  obtain ⟨g₁, hg₁, hc₁, h11, h12⟩ :=
    hg.exists_levelled_saddles hz (HasLowBranches.of_isChange h hcg hlow) hα.1 hαle
  -- the opposite pair
  have hn : (fun y => pullField ι (fun q => -v q) y) = fun y => -pullField ι v y :=
    funext fun y => h.isInteriorModel.pullField_neg v y
  have hidx : ∀ p i, IsLinearZero (pullField ι v) p i →
      IsLinearZero (pullField ι fun q => -v q) p (3 - i) := fun p i hp =>
    (show pullField ι (fun q => -v q) = fun y => -pullField ι v y from hn) ▸ hp.neg
  have hidx' : ∀ p i, i ≤ 3 → IsLinearZero (pullField ι fun q => -v q) p i →
      IsLinearZero (pullField ι v) p (3 - i) := fun p i hi hp => by
    have h0 : pullField ι v p = 0 := by
      have := pullField_eq_zero_of_isLinearZero hp
      rwa [h.isInteriorModel.pullField_neg, neg_eq_zero] at this
    rcases hz p h0 with h1 | h1 <;> have := IsLinearZero.unique hp (hidx p _ h1) <;>
      subst this <;> simpa using h1
  have hc₀ := hcg.trans hc₁
  obtain ⟨g₂, hg₂, hc₂, h21, h22⟩ := hg₁.neg.exists_levelled_saddles
    (fun z hz0 => by
      rw [h.isInteriorModel.pullField_neg, neg_eq_zero] at hz0
      exact (hz z hz0).symm.imp (hidx z 2) (hidx z 1))
    (HasLowBranches.of_isChange h.neg (hc₀.neg h.isInteriorModel) hhigh) hβ.1
    (fun p hp => (hβle p (hidx' p 1 (by norm_num) hp)).trans_eq
      (by rw [h12 p (hidx' p 1 (by norm_num) hp)]))
  refine ⟨fun q => -g₂ q, α, -β, ?_, hc₀.trans ?_, hα,
    ⟨neg_pos.2 hβ.2, by linarith [hβ.1]⟩, fun p hp => ?_, fun p hp => ?_⟩
  · simpa only [neg_neg] using hg₂.neg
  · simpa only [neg_neg] using hc₂.neg h.isInteriorModel
  · simp only [h22 p (hidx p 1 hp), neg_neg, h11 p hp]
  · simp only [h21 p (hidx p 2 hp)]

end IsEndPair

end Three

end Sutured.EndFlow
