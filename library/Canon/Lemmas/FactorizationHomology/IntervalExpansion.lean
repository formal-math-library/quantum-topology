/-
Smooth expansions of one basic interval onto a larger one, and their inverses.
-/
import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.FactorizationHomology.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Expansions of basic intervals

An inclusion of basic intervals of `[-1, 1]` that keeps the end points is undone smoothly: there
is a monotone smooth `κ`, zero at a point `c` of the smaller interval and near the end points that
lie in the larger one, with `s + κ s` in the larger interval only for `s` in the smaller.  The
inverse of `s ↦ s + T(e) κ(s)`, `T` the smooth transition, is a contraction towards `c`: it is the
identity at `e = 0` and puts the larger interval into the smaller at `e = 1`.

## Main results

* `FactorizationHomology.IntervalOp.exists_isExpansion`: expansions exist.
* `FactorizationHomology.IntervalOp.IsExpansion.contDiff_contraction`: contractions are smooth.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace FactorizationHomology

namespace IntervalOp

/-- The monotone smooth function `κ` expands `I` onto at least `I'`, about the point `c`. -/
structure IsExpansion (I I' : Set ℝ) (c : ℝ) (κ : ℝ → ℝ) : Prop where
  /-- The expansion is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) κ
  /-- The expansion is monotone. -/
  monotone : Monotone κ
  /-- The centre does not move. -/
  apply_center : κ c = 0
  /-- The centre lies in the smaller interval. -/
  center_mem : c ∈ I
  /-- The centre is an inner level. -/
  center_mem_Ioo : c ∈ Ioo (-1 : ℝ) 1
  /-- Only points of the smaller interval reach the larger one. -/
  mem_of_add_mem : ∀ s, s + κ s ∈ I' → s ∈ I
  /-- Nothing moves near the lower end, if the larger interval contains it. -/
  lower : (-1 : ℝ) ∈ I' → ∃ d > (-1 : ℝ), ∀ s ≤ d, κ s = 0
  /-- Nothing moves near the upper end, if the larger interval contains it. -/
  upper : (1 : ℝ) ∈ I' → ∃ d < (1 : ℝ), ∀ s, d ≤ s → κ s = 0

theorem expNegInvGlue_eq_zero_of_sub {c s : ℝ} (h : s ≤ c) : expNegInvGlue (s - c) = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h)

/-- An inclusion of basic intervals keeping the end points has an expansion. -/
theorem exists_isExpansion {I I' : Set ℝ} (hI : IsBasic (Icc (-1 : ℝ) 1) I)
    (hI' : IsBasic (Icc (-1 : ℝ) 1) I') (hsub : I ⊆ I')
    (hend : ∀ x ∈ I', IsLeast (Icc (-1 : ℝ) 1) x ∨ IsGreatest (Icc (-1 : ℝ) 1) x → x ∈ I) :
    ∃ c κ, IsExpansion I I' c κ := by
  have hlo : (-1 : ℝ) ∈ I' → (-1 : ℝ) ∈ I := fun h =>
    hend _ h (Or.inl (isLeast_Icc (by norm_num)))
  have hhi : (1 : ℝ) ∈ I' → (1 : ℝ) ∈ I := fun h =>
    hend _ h (Or.inr (isGreatest_Icc (by norm_num)))
  let E := expNegInvGlue
  have hE : Monotone E := expNegInvGlue.monotone
  have hup : ∀ c M : ℝ, 0 ≤ M → Monotone fun s => M * E (s - c) := fun c M hM a b hab =>
    mul_le_mul_of_nonneg_left (hE (sub_le_sub_right hab c)) hM
  have hdn : ∀ c M : ℝ, 0 ≤ M → Monotone fun s => -(M * E (c - s)) := fun c M hM a b hab =>
    neg_le_neg (mul_le_mul_of_nonneg_left (hE (sub_le_sub_left hab c)) hM)
  have hupd : ∀ c M : ℝ, ContDiff ℝ (⊤ : ℕ∞) fun s => M * E (s - c) := fun c M =>
    contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))
  have hdnd : ∀ c M : ℝ, ContDiff ℝ (⊤ : ℕ∞) fun s => -(M * E (c - s)) := fun c M =>
    (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).neg
  rcases isBasic_Icc_iff.1 hI' with ⟨a', ha', ha'1, rfl⟩ | ⟨a', b', ha', hab', hb', rfl⟩ |
    ⟨b', hb', hb'1, rfl⟩
  · rcases isBasic_Icc_iff.1 hI with ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
      ⟨b, hb, hb1, rfl⟩
    · have hle : a ≤ a' := (Ico_subset_Ico_iff ha).1 hsub |>.2
      let c := (-1 + a) / 2
      have hc : 0 < E (a - c) := expNegInvGlue.pos_of_pos (by simp only [c]; linarith)
      let M := (a' - a) / E (a - c)
      have hM : 0 ≤ M := div_nonneg (by linarith) hc.le
      have hMa : M * E (a - c) = a' - a := div_mul_cancel₀ _ hc.ne'
      refine ⟨c, fun s => M * E (s - c), hupd c M, hup c M hM, by simp [E],
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩,
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩, fun s hs => ⟨?_, ?_⟩,
        fun _ => ⟨c, by simp only [c]; linarith, fun s hs => ?_⟩,
        fun h => absurd h.2 (by simp [ha'1])⟩
      · by_contra hs'
        have : M * E (s - c) = 0 := by
          simp [E, expNegInvGlue_eq_zero_of_sub (c := c) (s := s) (by simp only [c]; linarith)]
        have h1 := hs.1
        simp only [this] at h1
        linarith
      · by_contra hs'
        have h1 : M * E (a - c) ≤ M * E (s - c) := hup c M hM (not_lt.1 hs')
        have h2 : s + M * E (s - c) < a' := hs.2
        linarith [not_lt.1 hs']
      · simp [E, expNegInvGlue_eq_zero_of_sub hs]
    · exact absurd (hlo ⟨le_rfl, ha'⟩) (fun h => (not_lt.2 ha) h.1)
    · exact absurd (hlo ⟨le_rfl, ha'⟩) (fun h => (not_lt.2 hb) h.1)
  · rcases isBasic_Icc_iff.1 hI with ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
      ⟨b, hb, hb1, rfl⟩
    · exact absurd (hsub ⟨le_rfl, ha⟩) (fun h => (not_lt.2 ha') h.1)
    · obtain ⟨hle, hle'⟩ := (Ioo_subset_Ioo_iff hab).1 hsub
      let c := (a + b) / 2
      have hca : 0 < E (c - a) := expNegInvGlue.pos_of_pos (by simp only [c]; linarith)
      have hcb : 0 < E (b - c) := expNegInvGlue.pos_of_pos (by simp only [c]; linarith)
      let M := (b' - b) / E (b - c)
      let N := (a - a') / E (c - a)
      have hM : 0 ≤ M := div_nonneg (by linarith) hcb.le
      have hN : 0 ≤ N := div_nonneg (by linarith) hca.le
      have hMb : M * E (b - c) = b' - b := div_mul_cancel₀ _ hcb.ne'
      have hNa : N * E (c - a) = a - a' := div_mul_cancel₀ _ hca.ne'
      refine ⟨c, fun s => M * E (s - c) + -(N * E (c - s)), (hupd c M).add (hdnd c N),
        (hup c M hM).add (hdn c N hN), by simp [E],
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩,
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩, fun s hs => ⟨?_, ?_⟩,
        fun h => absurd h.1 (not_lt.2 ha'), fun h => absurd h.2 (not_lt.2 hb')⟩
      · by_contra hs'
        have h0 : E (s - c) = 0 :=
          expNegInvGlue_eq_zero_of_sub (by simp only [c]; linarith)
        have h1 : N * E (c - a) ≤ N * E (c - s) :=
          mul_le_mul_of_nonneg_left (hE (by linarith)) hN
        have h2 : a' < s + (M * E (s - c) + -(N * E (c - s))) := hs.1
        rw [h0] at h2
        linarith [not_lt.1 hs']
      · by_contra hs'
        have h0 : E (c - s) = 0 :=
          expNegInvGlue.zero_of_nonpos (by simp only [c]; linarith)
        have h1 : M * E (b - c) ≤ M * E (s - c) :=
          mul_le_mul_of_nonneg_left (hE (by linarith)) hM
        have h2 : s + (M * E (s - c) + -(N * E (c - s))) < b' := hs.2
        rw [h0] at h2
        linarith [not_lt.1 hs']
    · exact absurd (hsub ⟨hb1, le_rfl⟩) (fun h => (not_lt.2 hb') h.2)
  · rcases isBasic_Icc_iff.1 hI with ⟨a, ha, ha1, rfl⟩ | ⟨a, b, ha, hab, hb, rfl⟩ |
      ⟨b, hb, hb1, rfl⟩
    · exact absurd (hhi ⟨hb'1, le_rfl⟩) (fun h => (not_lt.2 ha1) h.2)
    · exact absurd (hhi ⟨hb'1, le_rfl⟩) (fun h => (not_lt.2 hb) h.2)
    · have hle : b' ≤ b := (Ioc_subset_Ioc_iff hb1).1 hsub |>.2
      let c := (b + 1) / 2
      have hc : 0 < E (c - b) := expNegInvGlue.pos_of_pos (by simp only [c]; linarith)
      let N := (b - b') / E (c - b)
      have hN : 0 ≤ N := div_nonneg (by linarith) hc.le
      have hNb : N * E (c - b) = b - b' := div_mul_cancel₀ _ hc.ne'
      refine ⟨c, fun s => -(N * E (c - s)), hdnd c N, hdn c N hN, by simp [E],
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩,
        ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩, fun s hs => ⟨?_, ?_⟩,
        fun h => absurd h.1 (by simp [hb']), fun _ => ⟨c, by simp only [c]; linarith,
          fun s hs => ?_⟩⟩
      · by_contra hs'
        have h1 : N * E (c - b) ≤ N * E (c - s) :=
          mul_le_mul_of_nonneg_left (hE (by linarith [not_lt.1 hs'])) hN
        have h2 : b' < s + -(N * E (c - s)) := hs.1
        linarith [not_lt.1 hs']
      · by_contra hs'
        have h0 : E (c - s) = 0 :=
          expNegInvGlue.zero_of_nonpos (by simp only [c]; linarith [not_le.1 hs'])
        have h2 : s + -(N * E (c - s)) ≤ 1 := hs.2
        rw [h0] at h2
        linarith [not_le.1 hs']
      · simp [E, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hs)]

/-- The expansion by a part of `κ` that grows smoothly with the parameter. -/
def expand (κ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 + Real.smoothTransition z.1 * κ z.2

/-- The contraction: the inverse of the expansion in the second variable. -/
def contraction (κ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Function.invFun (fun s => expand κ (z.1, s)) z.2

namespace IsExpansion

variable {I I' : Set ℝ} {c : ℝ} {κ : ℝ → ℝ} (h : IsExpansion I I' c κ)

include h

theorem monotone_mul (e : ℝ) : Monotone fun s => Real.smoothTransition e * κ s :=
  h.monotone.const_mul (Real.smoothTransition.nonneg e)

theorem strictMono_expand (e : ℝ) : StrictMono fun s => expand κ (e, s) :=
  strictMono_id.add_monotone (h.monotone_mul e)

theorem contDiff_expand : ContDiff ℝ (⊤ : ℕ∞) (expand κ) :=
  contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (h.contDiff.comp contDiff_snd))

theorem expand_center (e : ℝ) : expand κ (e, c) = c := by
  simp [expand, h.apply_center]

theorem surjective_expand (e : ℝ) : Function.Surjective fun s => expand κ (e, s) := by
  have hc : Continuous fun s => expand κ (e, s) :=
    h.contDiff_expand.continuous.comp (Continuous.prodMk continuous_const continuous_id)
  intro y
  have hsub := hc.continuousOn (s := Icc (min y c) (max y c))
  refine (intermediate_value_Icc (min_le_max : min y c ≤ max y c) hsub ⟨?_, ?_⟩).imp fun _ => And.right
  · have h1 : Real.smoothTransition e * κ (min y c) ≤ Real.smoothTransition e * κ c :=
      h.monotone_mul e (min_le_right y c)
    rw [h.apply_center, mul_zero] at h1
    show min y c + _ ≤ y
    linarith [min_le_left y c]
  · have h1 : Real.smoothTransition e * κ c ≤ Real.smoothTransition e * κ (max y c) :=
      h.monotone_mul e (le_max_right y c)
    rw [h.apply_center, mul_zero] at h1
    show y ≤ max y c + _
    linarith [le_max_left y c]

theorem contraction_expand (e s : ℝ) : contraction κ (e, expand κ (e, s)) = s :=
  Function.leftInverse_invFun (h.strictMono_expand e).injective s

theorem expand_contraction (e y : ℝ) : expand κ (e, contraction κ (e, y)) = y :=
  Function.invFun_eq (h.surjective_expand e y)

/-- The contraction is smooth in the parameter and the level. -/
theorem contDiff_contraction : ContDiff ℝ (⊤ : ℕ∞) (contraction κ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  obtain ⟨e, y⟩ := z
  let s := contraction κ (e, y)
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, expand κ p)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_fst.prodMk h.contDiff_expand
  let T := Real.smoothTransition
  have hdκ : HasDerivAt κ (deriv κ s) s := (h.contDiff.differentiable (by simp) s).hasDerivAt
  have hdT : HasDerivAt T (deriv T e) e :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero e).hasDerivAt
  let α := deriv T e * κ s
  let β := 1 + T e * deriv κ s
  have hβ : 0 < β :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Real.smoothTransition.nonneg e) h.monotone.deriv_nonneg)
  let A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun p => (p.1, α * p.1 + β * p.2)
        map_add' := fun p q => Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add]; ring)
        map_smul' := fun r p => Prod.ext rfl (by simp [mul_add, mul_left_comm])
        invFun := fun p => (p.1, (p.2 - α * p.1) / β)
        left_inv := fun p => Prod.ext rfl (by simp [hβ.ne'])
        right_inv := fun p => Prod.ext rfl (by
          show α * p.1 + β * ((p.2 - α * p.1) / β) = p.2
          field_simp
          ring) }
  have hd : HasFDerivAt G (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (e, s) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => T p.1)
        ((deriv T e) • ContinuousLinearMap.fst ℝ ℝ ℝ) (e, s) :=
      hdT.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.1) (e, s) hasFDerivAt_fst
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => κ p.2)
        ((deriv κ s) • ContinuousLinearMap.snd ℝ ℝ ℝ) (e, s) :=
      hdκ.comp_hasFDerivAt (f := fun p : ℝ × ℝ => p.2) (e, s) hasFDerivAt_snd
    have h3 := hasFDerivAt_fst.prodMk
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (e, s))).add (h1.mul h2))
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun p => ?_)
    refine Prod.ext rfl ?_
    show p.2 + (T e * (deriv κ s * p.2) + κ s * (deriv T e * p.1)) = α * p.1 + β * p.2
    simp only [α, β]
    ring
  have hy : G (e, s) = (e, y) := Prod.ext rfl (h.expand_contraction e y)
  have hloc := hG.contDiffAt.to_localInverse hd (by simp)
  have huniq := (hG.contDiffAt.hasStrictFDerivAt' hd (by simp)).localInverse_unique
    (g := fun q : ℝ × ℝ => (q.1, contraction κ q))
    (Eventually.of_forall fun p => Prod.ext rfl (h.contraction_expand p.1 p.2))
  rw [hy] at hloc huniq
  exact (hloc.congr_of_eventuallyEq huniq).snd

/-- The contraction moves a level towards the centre. -/
theorem contraction_mem_uIcc (e y : ℝ) : contraction κ (e, y) ∈ uIcc c y := by
  have hy := h.expand_contraction e y
  rcases le_total c (contraction κ (e, y)) with hle | hle
  · have := h.monotone_mul e hle
    simp only [h.apply_center, mul_zero] at this
    exact mem_uIcc.2 (Or.inl ⟨hle, by simp only [expand] at hy; linarith⟩)
  · have := h.monotone_mul e hle
    simp only [h.apply_center, mul_zero] at this
    exact mem_uIcc.2 (Or.inr ⟨by simp only [expand] at hy; linarith, hle⟩)

theorem contraction_mem {S : Set ℝ} (hS : S.OrdConnected) (hc : c ∈ S) (e : ℝ) {y : ℝ}
    (hy : y ∈ S) : contraction κ (e, y) ∈ S :=
  hS.uIcc_subset hc hy (h.contraction_mem_uIcc e y)

theorem contraction_zero (y : ℝ) : contraction κ (0, y) = y := by
  conv_lhs => rw [show y = expand κ (0, y) by simp [expand]]
  exact h.contraction_expand 0 y

theorem contraction_one_mem {y : ℝ} (hy : y ∈ I') : contraction κ (1, y) ∈ I := by
  refine h.mem_of_add_mem _ ?_
  have := h.expand_contraction 1 y
  simp only [expand, Real.smoothTransition.one, one_mul] at this
  exact this.symm ▸ hy

theorem contraction_eq_self {y : ℝ} (hy : κ y = 0) (e : ℝ) : contraction κ (e, y) = y := by
  conv_lhs => rw [show y = expand κ (e, y) by simp [expand, hy]]
  exact h.contraction_expand e y

end IsExpansion

end IntervalOp

end FactorizationHomology
