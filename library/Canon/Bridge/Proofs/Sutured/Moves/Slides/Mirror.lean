/-
Upper families of circles by reversal.
-/
import Canon.Lemmas.Sutured.Reversal
import Canon.Lemmas.Sutured.Slides.RealisedSystems
import Canon.Lemmas.Sutured.StandardZeroNeg

/-!
# The mirror

A balanced diagram of a sutured manifold is, with the negated field and height and the two
families exchanged, one of the reversed sutured manifold with the same surface, and moves go to
moves.  So steps of upper systems are realised when those of lower systems are realised for the
reversal.

## Main definitions

* `Sutured.BalancedDiagram.reversal`: the diagram of the reversal.

## Main results

* `Sutured.BalancedDiagram.realises_upper_of_lower`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o o' : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'}

omit [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] in
/-- The negated height rises along the negated field as fast as the height along the field. -/
theorem mfderiv_neg_neg (w : ∀ q : M, TangentSpace (𝓡∂ 3) q) (f : M → ℝ) (q : M) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun y => -f y) q (-w q)) =
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) := by
  rw [show (fun y => -f y) = -f from rfl, mfderiv_neg]
  exact (congrArg Neg.neg ((mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q).map_neg (w q))).trans (neg_neg _)

/-- The negated pair is gradient-like for the reversal. -/
theorem IsGradientLike.reversal (hγ : γ.IsReversal γ') {d : ℕ}
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}
    (h : IsGradientLike γ w f a b) :
    IsGradientLike γ' (fun q => -w q) (fun q => -f q) b a := by
  obtain ⟨hw, hf, ⟨ha, hb, hab⟩, hz, hlow, hup, ⟨hr, hm, hp, hsut⟩, hinc, hbd⟩ := h
  refine ⟨hw.neg_section, hf.neg, ⟨hb, ha, hab.symm⟩, fun q => ?_,
    fun j => ⟨(hup j).1.neg (by norm_num), neg_lt_zero.2 (hup j).2⟩,
    fun i => ⟨(hlow i).1.neg (by norm_num), neg_pos.2 (hlow i).2⟩,
    ⟨fun q => ⟨neg_le_neg (hr q).2, neg_le.1 (hr q).1⟩, fun q hq => ?_, fun q hq => ?_,
      fun i' z => ?_⟩, fun q hq hne => ?_, fun q => hγ.isBoundaryVector_neg (hbd q)⟩
  · rw [union_comm, ← hz q, neg_eq_zero]
  · show -f q = -1
    rw [hp q (hγ.rMinus_eq ▸ hq)]
  · show -f q = 1
    rw [hm q (hγ.rPlus_eq ▸ hq), neg_neg]
  · obtain ⟨i, hi⟩ := hγ.exists_collar i'
    show -f (γ'.collar i' (z, 0)) = 0
    rw [hi, neg_zero]
    exact neg_eq_zero.2 (hsut i z)
  · rw [mfderiv_neg_neg]
    refine hinc q (fun ⟨i, z, he⟩ => hq ?_) fun h0 => hne (neg_eq_zero.2 h0)
    obtain ⟨i', hi'⟩ := hγ.exists_collar' i
    exact ⟨i', z, he.elim (fun e => Or.inr (by rw [e, hi'])) fun e =>
      Or.inl (by rw [e, hi', neg_neg])⟩

namespace BalancedDiagram

/-- A diagram read as a diagram of the reversal: field and height negated, the families
exchanged. -/
def reversal (D : BalancedDiagram γ) (hγ : γ.IsReversal γ') : BalancedDiagram γ' where
  size := D.size
  Surface := D.Surface
  inclusion := D.inclusion
  lower := D.upper
  upper := D.lower
  field q := -D.field q
  height q := -D.height q
  lowerZero := D.upperZero
  upperZero := D.lowerZero
  tori_eq_empty := hγ.tori_eq.trans D.tori_eq_empty
  isGradientLike := D.isGradientLike.reversal hγ
  isEmbedding := D.isEmbedding
  contMDiff := D.contMDiff
  injective_mfderiv := D.injective_mfderiv
  range_inclusion := by simpa only [neg_eq_zero] using D.range_inclusion
  positive z := (D.positive z).neg_entry (hγ.orientation_eq _) 0 rfl fun l hl => by
    fin_cases l
    · exact absurd rfl hl
    · rfl
    · rfl
  lower_isSmoothEmbedding := D.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := D.lower_isSmoothEmbedding
  range_lower j := by
    rw [D.range_upper j]
    ext q
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, hc, h0, hl⟩
      refine ⟨fun t => c (-t), ?_, by simpa using h0, hl.comp tendsto_neg_atBot_atTop⟩
      have h := hc.comp_mul (-1)
      simp [comp_def, Pi.neg_def] at h
      exact h
    · rintro ⟨c, hc, h0, hl⟩
      refine ⟨fun t => c (-t), ?_, by simpa using h0, hl.comp tendsto_neg_atTop_atBot⟩
      have h := hc.comp_mul (-1)
      simp [comp_def, Pi.neg_def] at h
      exact h
  range_upper i := by
    rw [D.range_lower i]
    ext q
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨c, hc, h0, hl⟩
      refine ⟨fun t => c (-t), ?_, by simpa using h0, hl.comp tendsto_neg_atTop_atBot⟩
      have h := hc.comp_mul (-1)
      simp [comp_def, Pi.neg_def] at h
      exact h
    · rintro ⟨c, hc, h0, hl⟩
      refine ⟨fun t => c (-t), ?_, by simpa using h0, hl.comp tendsto_neg_atBot_atTop⟩
      have h := hc.comp_mul (-1)
      simp [comp_def, Pi.neg_def] at h
      exact h
  transverse i j s t hst h := D.transverse j i t s hst.symm (by
    rw [← neg_eq_zero, ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
    exact h)
  lower_reaches := D.upper_reaches
  upper_reaches := D.lower_reaches

/-- Reversing twice gives the diagram back. -/
theorem reversal_reversal (D : BalancedDiagram γ) (hγ : γ.IsReversal γ') :
    (D.reversal hγ).reversal hγ.symm = D := by
  cases D
  simp [reversal]

/-- Moves are moves of the reversal. -/
theorem isMove_reversal (hγ : γ.IsReversal γ') {A B : BalancedDiagram γ}
    (h : A.IsIsotopy B ∨ A.IsHandleslide B) :
    (A.reversal hγ).IsIsotopy (B.reversal hγ) ∨ (A.reversal hγ).IsHandleslide (B.reversal hγ) :=
  h.imp (fun ⟨e, hr, hl, hu⟩ => ⟨e, hr, hu, hl⟩) fun ⟨e, hr, hs⟩ => ⟨e, hr, hs.symm⟩

/-- **Mirror.** Steps of the upper systems are realised when those of the lower systems of the
reversed sutured manifold are. -/
theorem realises_upper_of_lower
    (hlow : ∀ (E : BalancedDiagram γ.reversed) (δ : Fin E.size → Circle → E.Surface),
      Slides.IsSystemStep E.lower δ → Realises (fun E => E.lower) (fun E => E.upper) E δ)
    (E : BalancedDiagram γ) (δ : Fin E.size → Circle → E.Surface)
    (h : Slides.IsSystemStep E.upper δ) :
    Realises (fun E => E.upper) (fun E => E.lower) E δ := by
  have hγ := γ.isReversal_reversed
  obtain ⟨E', hm, hr, hπ, L, hL, Φ, σ, hσ⟩ := hlow (E.reversal hγ) δ h
  refine ⟨E'.reversal hγ.symm, ?_, hr, hπ, L, hL, Φ, σ, hσ⟩
  have hlift := Relation.ReflTransGen.lift
    (fun A : BalancedDiagram γ.reversed => A.reversal hγ.symm)
    (p := fun A B : BalancedDiagram γ => A.IsIsotopy B ∨ A.IsHandleslide B)
    (fun _ _ hab => isMove_reversal hγ.symm hab) _ _ hm
  simp only [Function.onFun, reversal_reversal] at hlift
  exact hlift

end BalancedDiagram

end Sutured

end
