/-
One dimension more for product immersions.
-/
import Canon.Lemmas.Analysis.PuncturedTorus.Revolve
import Canon.Lemmas.Analysis.PuncturedTorus.Spread
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The induction step

Given a product immersion `g` in dimension `m + 1`, the map `(x, θ, t) ↦ (revolve (y, θ), ℓ)`
with `(y, ℓ) = g (x, t)` is an immersion in dimension `m + 2`.  Away from the punctures of `g` it
is a product already; near integral `θ` conjugating `g × id` by plane rotations of `(θ, t)`
joins it through immersions to a product.

## Main results

* `PuncturedTorus.IsProductImmersion.exists_succ`.
-/

open Filter Set
open scoped Topology ContDiff Real

noncomputable section

namespace PuncturedTorus

variable {m : ℕ}

theorem IsImmersiveAt.prodMap_id {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {q : E × ℝ}
    (hg : IsImmersiveAt g q.1) : IsImmersiveAt (Prod.map g (id : ℝ → ℝ)) q := by
  refine ⟨((continuous_fst.tendsto q).eventually hg.1).mono
    fun p hp => hp.prodMap' contDiffAt_id, ?_⟩
  rw [(hg.differentiableAt.hasFDerivAt.prodMap q (hasFDerivAt_id q.2)).fderiv]
  exact fun a b hab => Prod.ext (hg.2 (congrArg Prod.fst hab))
    (congrArg Prod.snd hab :)

/-- An affine injective map is immersive. -/
theorem isImmersiveAt_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (c : F) (hL : Function.Injective L)
    (p : E) : IsImmersiveAt (fun q => L q + c) p :=
  (isImmersiveAt_add_const c).comp (isImmersiveAt_of_linear L hL)

/-- The distance from the integers. -/
theorem continuous_abs_sub_round : Continuous fun s : ℝ => |s - round s| := by
  simp only [abs_sub_round_eq_min]
  exact ContinuousOn.comp_fract'' (f := fun s : ℝ => min s (1 - s)) (by fun_prop) (by simp)

private theorem round_eq_of_abs_lt {s : ℝ} {k : ℤ} (h : |s - k| < 1 / 2) : round s = k := by
  rw [abs_lt] at h
  rw [round_eq, Int.floor_eq_iff]
  constructor <;> linarith

private abbrev Strip (m : ℕ) := EuclideanSpace ℝ (Fin m) × ℝ

private def splitLast (m : ℕ) : Strip (m + 1) →L[ℝ] Strip m × ℝ :=
  (((initVec m).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
    (ContinuousLinearMap.snd ℝ _ ℝ)).prod ((lastCoord m).comp (ContinuousLinearMap.fst ℝ _ ℝ))

private def reorder (m : ℕ) : Strip m × ℝ →L[ℝ] Strip m × ℝ :=
  (((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ (Strip m) ℝ)).prod
    (ContinuousLinearMap.snd ℝ (Strip m) ℝ)).prod
      ((ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ (Strip m) ℝ))

private def rotate (m : ℕ) (c s : ℝ) : Strip m × ℝ →L[ℝ] Strip m × ℝ :=
  (((ContinuousLinearMap.fst ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ (Strip m) ℝ)).prod
    (c • (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ (Strip m) ℝ) +
      s • ContinuousLinearMap.snd ℝ (Strip m) ℝ)).prod
    (c • ContinuousLinearMap.snd ℝ (Strip m) ℝ -
      s • (ContinuousLinearMap.snd ℝ _ ℝ).comp (ContinuousLinearMap.fst ℝ (Strip m) ℝ))

@[simp] private theorem splitLast_apply (p : Strip (m + 1)) :
    splitLast m p = ((initVec m p.1, p.2), lastCoord m p.1) := rfl

@[simp] private theorem reorder_apply (q : Strip m × ℝ) :
    reorder m q = ((q.1.1, q.2), q.1.2) := rfl

@[simp] private theorem rotate_apply (c s : ℝ) (q : Strip m × ℝ) :
    rotate m c s q = ((q.1.1, c * q.1.2 + s * q.2), c * q.2 - s * q.1.2) := rfl

private theorem injective_splitLast : Function.Injective (splitLast m) := fun p p' h => by
  simp only [splitLast_apply, Prod.mk.injEq] at h
  exact Prod.ext (ext_init_last h.1.1 h.2) h.1.2

private theorem injective_reorder : Function.Injective (reorder m) := fun q q' h => by
  simp only [reorder_apply, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext h.1.1 h.2) h.1.2

private theorem injective_rotate {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Function.Injective (rotate m c s) := by
  intro q q' hq
  simp only [rotate_apply, Prod.mk.injEq] at hq
  obtain ⟨⟨h1, h2⟩, h3⟩ := hq
  exact Prod.ext (Prod.ext h1 (by linear_combination c * h2 - s * h3 - (q.1.2 - q'.1.2) * h))
    (by linear_combination s * h2 + c * h3 - (q.2 - q'.2) * h)

/-- The immersion in one dimension more. -/
private def revolved (g : Strip (m + 1) → Strip (m + 1)) (p : Strip (m + 2)) : Strip (m + 2) :=
  (revolve m ((g (initVec (m + 1) p.1, p.2)).1, lastCoord (m + 1) p.1),
    (g (initVec (m + 1) p.1, p.2)).2)

private theorem revolved_eq (g : Strip (m + 1) → Strip (m + 1)) :
    revolved g =
      Prod.map (revolve m) id ∘ (reorder (m + 1)) ∘ Prod.map g id ∘ (splitLast (m + 1)) := by
  funext p
  simp [revolved, Function.comp]

private def angle (τ : ℝ) : ℝ := π / 2 * (1 - τ)

/-- The composite of `revolve` with the conjugate of `g × id` by the rotation of angle `angle τ`,
about the integer `k`, of the plane of the last coordinate and the height. -/
private def twist (g : Strip (m + 1) → Strip (m + 1)) (k : ℤ) (τ : ℝ) (p : Strip (m + 2)) :
    Strip (m + 2) :=
  let c := Real.cos (angle τ)
  let s := Real.sin (angle τ)
  let ℓ := c * (lastCoord (m + 1) p.1 - k) + s * p.2
  let μ := c * p.2 - s * (lastCoord (m + 1) p.1 - k)
  let w := g (initVec (m + 1) p.1, ℓ)
  (revolve m (w.1, k + (c * w.2 - s * μ)), s * w.2 + c * μ)

private theorem twist_eq (g : Strip (m + 1) → Strip (m + 1)) (k : ℤ) (τ : ℝ) :
    twist g k τ = Prod.map (revolve m) id ∘
      (fun q => q + (((0 : EuclideanSpace ℝ (Fin (m + 1))), (k : ℝ)), (0 : ℝ))) ∘
      (rotate (m + 1) (Real.cos (angle τ)) (-Real.sin (angle τ))) ∘ Prod.map g id ∘
      (fun p => rotate (m + 1) (Real.cos (angle τ)) (Real.sin (angle τ))
        (reorder (m + 1) (splitLast (m + 1) p) +
          (((0 : EuclideanSpace ℝ (Fin (m + 1))), -(k : ℝ)), (0 : ℝ)))) := by
  funext p
  simp [twist, Function.comp, ← sub_eq_add_neg]
  constructor
  · congr 2
    ring
  · ring

private theorem twist_eq_revolved {g : Strip (m + 1) → Strip (m + 1)} {r : ℝ}
    (hg : IsProductImmersion g r) (k : ℤ) (τ : ℝ) {p : Strip (m + 2)}
    (hp : r < puncDist (initVec (m + 1) p.1)) (ht : |p.2| < 1 / 4)
    (hk : |lastCoord (m + 1) p.1 - k| < 3 / 4) :
    twist g k τ p = revolved g p := by
  have hl : |Real.cos (angle τ) * (lastCoord (m + 1) p.1 - k) + Real.sin (angle τ) * p.2| < 1 :=
    calc |Real.cos (angle τ) * (lastCoord (m + 1) p.1 - k) + Real.sin (angle τ) * p.2|
        ≤ |lastCoord (m + 1) p.1 - k| + |p.2| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;>
            rw [abs_mul] <;> refine mul_le_of_le_one_left (abs_nonneg _) ?_
          exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ < 1 := by linarith
  have h := Real.cos_sq_add_sin_sq (angle τ)
  simp only [twist, revolved, hg.product _ _ hp hl,
    hg.product _ p.2 hp (ht.trans (by norm_num))]
  refine Prod.ext (congrArg (fun θ => revolve m (_, θ)) ?_) (by linear_combination p.2 * h)
  linear_combination (lastCoord (m + 1) p.1 - k) * h

private theorem isImmersiveAt_twist {g : Strip (m + 1) → Strip (m + 1)} (k : ℤ) (τ : ℝ)
    {p : Strip (m + 2)} (hg : IsImmersiveAt g (initVec (m + 1) p.1,
      Real.cos (angle τ) * (lastCoord (m + 1) p.1 - k) + Real.sin (angle τ) * p.2)) :
    IsImmersiveAt (twist g k τ) p := by
  have h := Real.cos_sq_add_sin_sq (angle τ)
  have h0 : IsImmersiveAt (fun p => rotate (m + 1) (Real.cos (angle τ)) (Real.sin (angle τ))
      (reorder (m + 1) (splitLast (m + 1) p) +
        (((0 : EuclideanSpace ℝ (Fin (m + 1))), -(k : ℝ)), (0 : ℝ)))) p :=
    (isImmersiveAt_of_linear _ (injective_rotate h)).comp
      (isImmersiveAt_affine ((reorder (m + 1)).comp (splitLast (m + 1))) _
        (injective_reorder.comp injective_splitLast) p)
  rw [twist_eq]
  refine IsImmersiveAt.comp (IsImmersiveAt.prodMap_id (isImmersiveAt_revolve _))
    (IsImmersiveAt.comp (isImmersiveAt_add_const _)
      (IsImmersiveAt.comp (isImmersiveAt_of_linear _ (injective_rotate (by linear_combination h)))
        (IsImmersiveAt.comp (IsImmersiveAt.prodMap_id ?_) h0)))
  simpa [← sub_eq_add_neg] using hg

/-- **One dimension more.** -/
theorem IsProductImmersion.exists_succ
    {g : EuclideanSpace ℝ (Fin (m + 1)) × ℝ → EuclideanSpace ℝ (Fin (m + 1)) × ℝ} {r : ℝ}
    (hg : IsProductImmersion g r) :
    ∃ g' : EuclideanSpace ℝ (Fin (m + 2)) × ℝ → EuclideanSpace ℝ (Fin (m + 2)) × ℝ, ∃ r',
      IsProductImmersion g' r' := by
  classical
  set R := max r 0
  have hR0 : 0 ≤ R := le_max_right _ _
  have hR : R < 1 / 2 := max_lt hg.radius_lt (by norm_num)
  set e := 1 / 4 - R ^ 2 with hedef
  have he0 : 0 < e := by
    have : R ^ 2 < 1 / 4 := by nlinarith
    rw [hedef]
    linarith
  have he : e ≤ 1 / 4 := by rw [hedef]; nlinarith [sq_nonneg R]
  set a : ℝ := 1 / 2 - e with hadef
  set r₀ := Real.sqrt (R ^ 2 + e ^ 2)
  have hr₀ : r₀ < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [hedef]
  let O : Set (Strip (m + 2)) := {p | |p.2| < 1 / 4 ∧
    (r < puncDist (initVec (m + 1) p.1) ∨
      |lastCoord (m + 1) p.1 - round (lastCoord (m + 1) p.1)| < a)}
  let H : ℝ → Strip (m + 2) → Strip (m + 2) := fun τ p =>
    if r < puncDist (initVec (m + 1) p.1) then revolved g p
    else twist g (round (lastCoord (m + 1) p.1)) τ p
  have hcinit : Continuous fun p : Strip (m + 2) => puncDist (initVec (m + 1) p.1) :=
    continuous_puncDist.comp ((initVec (m + 1)).continuous.comp continuous_fst)
  have hcl : Continuous fun p : Strip (m + 2) => lastCoord (m + 1) p.1 :=
    (lastCoord (m + 1)).continuous.comp continuous_fst
  have hct : Continuous fun p : Strip (m + 2) => |p.2| := continuous_snd.abs
  have hO : IsOpen O := (isOpen_lt hct continuous_const).inter
    ((isOpen_lt continuous_const hcinit).union
      (isOpen_lt (continuous_abs_sub_round.comp hcl) continuous_const))
  -- the immersion revolved
  have hG₀ : ∀ p : Strip (m + 2), |p.2| < 1 → IsImmersiveAt (revolved g) p := fun p hp => by
    rw [revolved_eq]
    exact IsImmersiveAt.comp (IsImmersiveAt.prodMap_id (isImmersiveAt_revolve _))
      (IsImmersiveAt.comp (isImmersiveAt_of_linear _ injective_reorder)
        (IsImmersiveAt.comp (IsImmersiveAt.prodMap_id (hg.immersive _ _ hp))
          (isImmersiveAt_of_linear _ injective_splitLast)))
  -- the two local forms of the homotopy
  have hloc : ∀ p₀ ∈ O, (∀ᶠ p in 𝓝 p₀, |p.2| < 1 / 4 ∧ ∀ τ, H τ p = revolved g p) ∨
      ∃ k : ℤ, |lastCoord (m + 1) p₀.1 - k| < a ∧
        ∀ᶠ p in 𝓝 p₀, ∀ τ, H τ p = twist g k τ p := by
    rintro p₀ ⟨ht, hp⟩
    have hband : ∀ᶠ p : Strip (m + 2) in 𝓝 p₀, |p.2| < 1 / 4 :=
      (isOpen_lt hct continuous_const).mem_nhds ht
    by_cases hr' : r < puncDist (initVec (m + 1) p₀.1)
    · have hgood : ∀ᶠ p in 𝓝 p₀, r < puncDist (initVec (m + 1) p.1) :=
        (isOpen_lt continuous_const hcinit).mem_nhds hr'
      exact Or.inl ((hband.and hgood).mono fun p h => ⟨h.1, fun τ => if_pos h.2⟩)
    · have hp' := hp.resolve_left hr'
      refine Or.inr ⟨round (lastCoord (m + 1) p₀.1), hp', ?_⟩
      have hnear : ∀ᶠ p in 𝓝 p₀,
          |lastCoord (m + 1) p.1 - round (lastCoord (m + 1) p₀.1)| < a :=
        (isOpen_lt (hcl.sub continuous_const).abs continuous_const).mem_nhds hp'
      filter_upwards [hband, hnear] with p ht' hn τ
      have hk := round_eq_of_abs_lt (hn.trans (by linarith : a < 1 / 2))
      simp only [H, hk]
      split_ifs with h
      · exact (twist_eq_revolved hg _ τ h ht' (hn.trans (by linarith))).symm
      · rfl
  have harg : ∀ (τ : ℝ) (p : Strip (m + 2)) (k : ℤ), |p.2| < 1 / 4 →
      |lastCoord (m + 1) p.1 - k| < a → IsImmersiveAt g (initVec (m + 1) p.1,
        Real.cos (angle τ) * (lastCoord (m + 1) p.1 - k) + Real.sin (angle τ) * p.2) := by
    intro τ p k ht hk
    refine hg.immersive _ _ ?_
    refine ((abs_add_le _ _).trans (add_le_add (b := |lastCoord (m + 1) p.1 - k|) (d := |p.2|)
      ?_ ?_)).trans_lt (by linarith)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have hper₀ : ∀ x k t, revolved g (x + intVec k, t) = revolved g (x, t) := fun x k t => by
    simp only [revolved, map_add, initVec_intVec, lastCoord_intVec, hg.periodic, revolve_add_int]
  refine exists_isProductImmersion_of_homotopy (G₀ := revolved g) (H := H) (O := O) (r := r₀)
    (η := 1 / 4) (Real.sqrt_nonneg _) hr₀ (by norm_num) hper₀
    (fun x => hG₀ _ (by simp)) hO ?_ ?_ ?_ ?_ ?_ ?_
  · intro x t hx ht
    refine ⟨ht, ?_⟩
    by_cases h : r < puncDist (initVec (m + 1) x)
    · exact Or.inl h
    refine Or.inr ?_
    have h1 : puncDist x ^ 2 = puncDist (initVec (m + 1) x) ^ 2 +
        (Int.fract (lastCoord (m + 1) x) - 1 / 2) ^ 2 := by
      simp [puncDist_sq, Fin.sum_univ_castSucc]
    have h2 : r₀ ^ 2 < puncDist x ^ 2 := pow_lt_pow_left₀ hx (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by positivity), h1] at h2
    have h3 : puncDist (initVec (m + 1) x) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (puncDist_nonneg _) ((not_lt.1 h).trans (le_max_left _ _)) 2
    have h4 : e < |Int.fract (lastCoord (m + 1) x) - 1 / 2| := by
      rw [← abs_of_pos he0]
      exact sq_lt_sq.1 (by linarith)
    rw [abs_sub_round_eq_min]
    rcases lt_abs.1 h4 with h5 | h5
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (by linarith)
  · intro τ x k t
    simp only [H, map_add, initVec_intVec, puncDist_add_intVec, lastCoord_intVec,
      round_add_intCast]
    split_ifs with h
    · exact hper₀ x k t
    · simp only [twist, map_add, initVec_intVec, lastCoord_intVec, hg.periodic, Int.cast_add,
        add_sub_add_right_eq_sub]
      rw [add_right_comm (round (lastCoord (m + 1) x) : ℝ), revolve_add_int]
  · intro τ p hp
    rcases hloc p hp with h | ⟨k, hk, h⟩
    · refine ContDiffAt.congr_of_eventuallyEq ?_
        (((continuous_snd.tendsto (τ, p)).eventually h).mono fun q hq => hq.2 q.1)
      exact (hG₀ p (hp.1.trans (by norm_num))).contDiffAt.comp (τ, p) contDiffAt_snd
    · refine ContDiffAt.congr_of_eventuallyEq ?_
        (((continuous_snd.tendsto (τ, p)).eventually h).mono fun q hq => hq q.1)
      have hcs : ContDiff ℝ ∞ fun q : ℝ × Strip (m + 2) => angle q.1 :=
        contDiff_const.mul (contDiff_const.sub contDiff_fst)
      have hi : ContDiff ℝ ∞ fun q : ℝ × Strip (m + 2) => initVec (m + 1) q.2.1 :=
        (initVec (m + 1)).contDiff.comp (contDiff_fst.comp contDiff_snd)
      have hl : ContDiff ℝ ∞ fun q : ℝ × Strip (m + 2) => lastCoord (m + 1) q.2.1 - k :=
        ((lastCoord (m + 1)).contDiff.comp (contDiff_fst.comp contDiff_snd)).sub contDiff_const
      have ht' : ContDiff ℝ ∞ fun q : ℝ × Strip (m + 2) => q.2.2 :=
        contDiff_snd.comp contDiff_snd
      have hw := (harg τ p k hp.1 hk).contDiffAt.comp (τ, p)
        (f := fun q : ℝ × Strip (m + 2) => (initVec (m + 1) q.2.1,
          Real.cos (angle q.1) * (lastCoord (m + 1) q.2.1 - k) + Real.sin (angle q.1) * q.2.2))
        (hi.prodMk ((hcs.cos.mul hl).add (hcs.sin.mul ht'))).contDiffAt
      have hμ : ContDiff ℝ ∞ fun q : ℝ × Strip (m + 2) =>
          Real.cos (angle q.1) * q.2.2 - Real.sin (angle q.1) * (lastCoord (m + 1) q.2.1 - k) :=
        (hcs.cos.mul ht').sub (hcs.sin.mul hl)
      exact (contDiff_revolve.contDiffAt.comp _ (hw.fst.prodMk (contDiffAt_const.add
        ((hcs.cos.contDiffAt.mul hw.snd).sub (hcs.sin.mul hμ).contDiffAt)))).prodMk
          ((hcs.sin.contDiffAt.mul hw.snd).add (hcs.cos.mul hμ).contDiffAt)
  · intro τ p hp
    rcases hloc p hp with h | ⟨k, hk, h⟩
    · exact ((hG₀ p (hp.1.trans (by norm_num))).congr (h.mono fun q hq => hq.2 τ)).2
    · exact ((isImmersiveAt_twist k τ (harg τ p k hp.1 hk)).congr
        (h.mono fun q hq => hq τ)).2
  · intro p hp
    simp only [H]
    split_ifs
    · rfl
    · simp [twist, revolved, angle]
  · intro p hp hp0
    simp only [H]
    split_ifs with h
    · simp only [revolved]
      rw [hg.product _ p.2 h (hp.1.trans (by norm_num))]
    · simp [twist, angle]

end PuncturedTorus

end
