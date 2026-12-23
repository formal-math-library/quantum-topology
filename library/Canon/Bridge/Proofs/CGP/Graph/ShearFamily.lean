/-
Changes of parameter of the square along horizontal lines, depending on a time.
-/
import Canon.Bridge.Proofs.CGP.Graph.Shear
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth families of changes of parameter of the square

When the prescribed positions and slopes on the two bases of the square depend smoothly on a time,
so can the change of parameter: near each time the one for that time is corrected linearly, and
the local choices are averaged by a partition of unity.

## Main results

* `RibbonGraphB.exists_baseShearFamily`
-/

noncomputable section

open Set Filter
open scoped ContDiff Manifold Topology

namespace RibbonGraphB

/-- The cubic with value one at one base and zero at the other, flat at both. -/
def baseValue (b : Bool) (v : ℝ) : ℝ := if b then v ^ 2 * (3 - 2 * v) else (1 - v) ^ 2 * (1 + 2 * v)

/-- The cubic with slope one at one base and zero at the other, zero at both. -/
def baseSlope (b : Bool) (v : ℝ) : ℝ := if b then v ^ 2 * (v - 1) else v * (1 - v) ^ 2

/-- Values and slopes of the two cubics at the bases. -/
theorem baseValue_baseSlope (b b' : Bool) :
    ContDiff ℝ ∞ (baseValue b) ∧ ContDiff ℝ ∞ (baseSlope b) ∧
      baseValue b (level b') = (if b = b' then 1 else 0) ∧ deriv (baseValue b) (level b') = 0 ∧
      baseSlope b (level b') = 0 ∧ deriv (baseSlope b) (level b') = if b = b' then 1 else 0 := by
  have hsq : ∀ x : ℝ, HasDerivAt (fun v : ℝ => v ^ 2) (2 * x) x := fun x => by
    simpa using hasDerivAt_pow 2 x
  have h1 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => 1 - v) (-1) x := fun x => by
    simpa using (hasDerivAt_id x).const_sub 1
  have h2 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => (1 - v) ^ 2) (-(2 * (1 - x))) x := fun x => by
    exact ((h1 x).pow 2).congr_deriv (by simp)
  have d1 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => v ^ 2 * (3 - 2 * v)) (6 * x - 6 * x ^ 2) x :=
    fun x => ((hsq x).mul (((hasDerivAt_id x).const_mul 2).const_sub 3)).congr_deriv (by
      simp only [id]; ring)
  have d2 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => (1 - v) ^ 2 * (1 + 2 * v))
      (6 * x ^ 2 - 6 * x) x :=
    fun x => ((h2 x).mul (((hasDerivAt_id x).const_mul 2).const_add 1)).congr_deriv (by
      simp only [id]; ring)
  have d3 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => v ^ 2 * (v - 1)) (3 * x ^ 2 - 2 * x) x :=
    fun x => ((hsq x).mul ((hasDerivAt_id x).sub_const 1)).congr_deriv (by simp only [id]; ring)
  have d4 : ∀ x : ℝ, HasDerivAt (fun v : ℝ => v * (1 - v) ^ 2) ((1 - x) * (1 - 3 * x)) x :=
    fun x => ((hasDerivAt_id x).mul (h2 x)).congr_deriv (by simp only [id]; ring)
  cases b <;> unfold baseValue baseSlope <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨by fun_prop, by fun_prop, ?_⟩
  · rw [(d2 _).deriv, (d4 _).deriv]
    cases b' <;> simp [level]
  · rw [(d1 _).deriv, (d3 _).deriv]
    cases b' <;> norm_num [level]

/-- **A smooth family of changes of parameter with given values and slopes on the two bases.** -/
theorem exists_baseShearFamily {n : Bool → ℕ} (u : ∀ b, Fin (n b) → ℝ)
    (x k : ∀ b, Fin (n b) → ℝ → ℝ) (hu : ∀ b, StrictMono (u b))
    (hx : ∀ t b, StrictMono fun i => x b i t) (hu' : ∀ b i, u b i ∈ Ioo (0 : ℝ) 1)
    (hx' : ∀ t b i, x b i t ∈ Ioo (0 : ℝ) 1) (hxs : ∀ b i, ContDiff ℝ ∞ (x b i))
    (hks : ∀ b i, ContDiff ℝ ∞ (k b i)) :
    ∃ G : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ ∀ t, (∀ v, G (t, 0, v) = 0 ∧ G (t, 1, v) = 1) ∧
      (∀ p ∈ unitSquare, 0 < fderiv ℝ (fun q => G (t, q)) p (1, 0)) ∧
      ∀ b i, G (t, u b i, level b) = x b i t ∧
        fderiv ℝ (fun q => G (t, q)) (u b i, level b) (0, 1) = k b i t := by
  classical
  choose g hg hg01 hgpos hgport using fun t₀ : ℝ =>
    exists_baseShear u (fun b i => x b i t₀) (fun b i => k b i t₀) hu (hx t₀) hu' (hx' t₀)
  choose s hs hs0 hs1 hsu using fun b (i : Fin (n b)) =>
    exists_contDiff_apply_eq (u b) (Pi.single i 1) (hu b).injective (hu' b)
  have hV : ∀ b, ContDiff ℝ ∞ (baseValue b) := fun b => (baseValue_baseSlope b b).1
  have hS : ∀ b, ContDiff ℝ ∞ (baseSlope b) := fun b => (baseValue_baseSlope b b).2.1
  -- the change of parameter near a time
  set A : ℝ → ℝ → ∀ b, Fin (n b) → ℝ → ℝ := fun t₀ t b i v =>
    (x b i t - x b i t₀) * baseValue b v + (k b i t - k b i t₀) * baseSlope b v
  set G₀ : ℝ → ℝ × ℝ × ℝ → ℝ := fun t₀ z =>
    g t₀ z.2 + ∑ b, ∑ i, s b i z.2.1 * A t₀ z.1 b i z.2.2
  have hA : ∀ t₀ b i, ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => A t₀ z.1 b i z.2.2 := fun t₀ b i =>
    ((((hxs b i).comp contDiff_fst).sub contDiff_const).mul
      ((hV b).comp (contDiff_snd.comp contDiff_snd))).add
      ((((hks b i).comp contDiff_fst).sub contDiff_const).mul
      ((hS b).comp (contDiff_snd.comp contDiff_snd)))
  have hG₀ : ∀ t₀, ContDiff ℝ ∞ (G₀ t₀) := fun t₀ => ((hg t₀).comp contDiff_snd).add
    (ContDiff.sum fun b _ => ContDiff.sum fun i _ =>
      ((hs b i).comp (contDiff_fst.comp contDiff_snd)).mul (hA t₀ b i))
  have hsl : ∀ {f : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, ContDiff ℝ ∞ fun q => f (t, q) :=
    fun hf t => hf.comp (contDiff_prodMk_right t)
  have hside₀ : ∀ t₀ t v, G₀ t₀ (t, 0, v) = 0 ∧ G₀ t₀ (t, 1, v) = 1 := fun t₀ t v => by
    simp [G₀, hg01 t₀ v, hs0, hs1]
  have hAport : ∀ t₀ t b i b',
      A t₀ t b i (level b') = (if b = b' then x b i t - x b i t₀ else 0) ∧
        HasDerivAt (A t₀ t b i) (if b = b' then k b i t - k b i t₀ else 0) (level b') := by
    intro t₀ t b i b'
    obtain ⟨hv, hs, e1, e2, e3, e4⟩ := baseValue_baseSlope b b'
    refine ⟨by simp [A, e1, e3], ((((hv.differentiable (by simp) _).hasDerivAt).const_mul
      (x b i t - x b i t₀)).add (((hs.differentiable (by simp) _).hasDerivAt).const_mul
        (k b i t - k b i t₀))).congr_deriv ?_⟩
    simp [e2, e4]
  have hport₀ : ∀ t₀ t b i, G₀ t₀ (t, u b i, level b) = x b i t ∧
      fderiv ℝ (fun q => G₀ t₀ (t, q)) (u b i, level b) (0, 1) = k b i t := by
    intro t₀ t b i
    obtain ⟨hgx, hgk⟩ := hgport t₀ b i
    have hsum : ∀ (f : ∀ b, Fin (n b) → ℝ),
        ∑ c, ∑ j, s c j (u b i) * (if c = b then f c j else 0) = f b i := fun f => by
      rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),
        Finset.sum_eq_single i (fun j _ hj => by simp [hsu, Ne.symm hj]) (by simp)]
      simp [hsu]
    constructor
    · simp only [G₀, (hAport _ _ _ _ _).1, hgx, hsum fun c j => x c j t - x c j t₀]
      exact add_sub_cancel _ _
    have hc : HasDerivAt (fun v : ℝ => (u b i, v)) ((0 : ℝ), (1 : ℝ)) (level b) :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
    have h1 : HasFDerivAt (fun q => G₀ t₀ (t, q)) (fderiv ℝ (fun q => G₀ t₀ (t, q))
        (u b i, level b)) (u b i, level b) :=
      ((hsl (hG₀ t₀) t).differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt (g t₀) (fderiv ℝ (g t₀) (u b i, level b)) (u b i, level b) :=
      ((hg t₀).differentiable (by simp) _).hasFDerivAt
    refine ((HasFDerivAt.comp_hasDerivAt (l := fun q => G₀ t₀ (t, q)) _ h1 hc).unique
      (((HasFDerivAt.comp_hasDerivAt (l := g t₀) _ h2 hc).add (HasDerivAt.fun_sum fun c _ =>
        HasDerivAt.fun_sum fun j _ => ((hAport t₀ t c j b).2).const_mul (s c j (u b i)))))).trans ?_
    rw [hgk, hsum fun c j => k c j t - k c j t₀]
    exact add_sub_cancel _ _
  -- it is increasing near the time
  set D : ℝ → ℝ × ℝ × ℝ → ℝ := fun t₀ z => fderiv ℝ (G₀ t₀) z (0, 1, 0)
  have hD : ∀ t₀, Continuous (D t₀) := fun t₀ =>
    ((hG₀ t₀).continuous_fderiv (by simp)).clm_apply continuous_const
  have hDeq : ∀ t₀ t p, fderiv ℝ (fun q => G₀ t₀ (t, q)) p (1, 0) = D t₀ (t, p) := by
    intro t₀ t p
    have h := HasFDerivAt.comp (g := G₀ t₀) p
      (((hG₀ t₀).differentiable (by simp) _).hasFDerivAt) (hasFDerivAt_prodMk_right (𝕜 := ℝ) t p)
    rw [show fderiv ℝ (fun q => G₀ t₀ (t, q)) p = _ from h.fderiv]
    rfl
  set W : ℝ → Set ℝ := fun t₀ => interior {t | ∀ p ∈ unitSquare, 0 < D t₀ (t, p)}
  have hW : ∀ t₀, t₀ ∈ W t₀ := fun t₀ => by
    refine mem_interior_iff_mem_nhds.2 ((isCompact_Icc.prod isCompact_Icc)
      |>.eventually_forall_of_forall_eventually (P := fun t p => 0 < D t₀ (t, p)) fun p hp => ?_)
    refine ((hD t₀).tendsto (t₀, p)).eventually (lt_mem_nhds ?_)
    rw [← hDeq, show (fun q => G₀ t₀ (t₀, q)) = g t₀ from funext fun q => by simp [G₀, A]]
    exact hgpos t₀ p hp
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ) (isClosed_univ (X := ℝ)) W
    (fun _ => isOpen_interior) fun t _ => mem_iUnion.2 ⟨t, hW t⟩
  set G : ℝ × ℝ × ℝ → ℝ := fun z => ∑ᶠ j, ρ j z.1 * G₀ j z
  have hsmooth : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.1 <| contMDiff_finsum
    (fun j => (((contMDiff_iff_contDiff.1 (ρ j).contMDiff).comp contDiff_fst).mul
      (hG₀ j)).contMDiff)
    ((ρ.locallyFinite.preimage_continuous continuous_fst).subset fun j z hz => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hz
      exact hz.1)
  refine ⟨G, hsmooth, fun t => ?_⟩
  set J := (ρ.locallyFinite.point_finite t).toFinset
  have hρJ : ∀ j, j ∈ J ↔ ρ j t ≠ 0 := fun j => by simp [J]
  have hGt : ∀ p, G (t, p) = ∑ j ∈ J, ρ j t * G₀ j (t, p) := fun p =>
    finsum_eq_sum_of_support_subset _ fun j hj => by
      simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hj
      exact Finset.mem_coe.2 ((hρJ j).2 hj.1)
  have h1 : ∑ j ∈ J, ρ j t = 1 := by
    rw [← finsum_eq_sum_of_support_subset _ fun j hj => Finset.mem_coe.2 ((hρJ j).2 hj)]
    exact ρ.sum_eq_one (mem_univ t)
  have hconst : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ j ∈ J, f j = c) → ∑ j ∈ J, ρ j t * f j = c :=
    fun f c hf => by
      rw [Finset.sum_congr rfl fun j hj => by rw [hf j hj], ← Finset.sum_mul, h1, one_mul]
  have hd : ∀ p v, fderiv ℝ (fun q => G (t, q)) p v =
      ∑ j ∈ J, ρ j t * fderiv ℝ (fun q => G₀ j (t, q)) p v := fun p v => by
    have h : HasFDerivAt (fun q => ∑ j ∈ J, ρ j t * G₀ j (t, q))
        (∑ j ∈ J, ρ j t • fderiv ℝ (fun q => G₀ j (t, q)) p) p :=
      HasFDerivAt.fun_sum fun j _ =>
        (((hsl (hG₀ j) t).differentiable (by simp) p).hasFDerivAt).const_mul (ρ j t)
    rw [show (fun q => G (t, q)) = _ from funext hGt, h.fderiv]
    simp
  refine ⟨fun v => ⟨(hGt _).trans (hconst _ 0 fun j _ => (hside₀ j t v).1),
    (hGt _).trans (hconst _ 1 fun j _ => (hside₀ j t v).2)⟩, fun p hp => ?_, fun b i =>
    ⟨(hGt _).trans (hconst _ _ fun j _ => (hport₀ j t b i).1),
      (hd _ _).trans (hconst _ _ fun j _ => (hport₀ j t b i).2)⟩⟩
  rw [hd]
  have hpos : ∀ j ∈ J, 0 < fderiv ℝ (fun q => G₀ j (t, q)) p (1, 0) := fun j hj => by
    rw [hDeq]
    exact interior_subset (hρ j (subset_tsupport _ ((hρJ j).1 hj))) p hp
  obtain ⟨j, hj⟩ : J.Nonempty := Finset.nonempty_of_ne_empty fun h => by simp [h] at h1
  exact Finset.sum_pos (fun j hj => mul_pos
    ((ρ.nonneg j t).lt_of_ne (((hρJ j).1 hj)).symm) (hpos j hj)) ⟨j, hj⟩

end RibbonGraphB

end
