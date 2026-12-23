import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepConditions
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldExtend
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldWindow
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical

/-!
# Neighbourhoods with a fold form

A critical point of the last time at which the Hessian has a sign on the kernel of the differential
of the first time has, in every neighbourhood, an open part of the family with a fold form: concave
at a saddle, with positive third derivative at a birth whose kernel is oriented by the first time as
by the cubic term.

## Main results

* `CobordismLow.Sites.exists_isFoldForm_nhds`: neighbourhoods with a fold form.
* `CobordismLow.Sites.exists_isFoldForm_isConcave_nhds`: saddles.
* `CobordismLow.Sites.exists_isFoldForm_hasPositiveThird_nhds`: births.
-/

open Set Filter Function Canon Canon.Bordism
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

/-- A smooth injective immersion of an open set of the plane into one member, whose times are a
fold with a sign of one derivative, gives neighbourhoods with a fold form in the family. -/
theorem exists_isFoldForm_of_member {l N : ℕ} {M : Set (Point 2 l)}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hS : IsFibrewiseSubmanifold 2 (inclPoint N ⁻¹' M)) {x : Canon.TopologicalSimplex l}
    {D : Set (Fin 2 → ℝ)} (hD : IsOpen D) {φ₀ : (Fin 2 → ℝ) → (Fin N → ℝ) × (Fin 2 → ℝ)}
    (hφ₀ : ContDiffOn ℝ ∞ φ₀ D) (hinj : InjOn φ₀ D)
    (himm : ∀ e ∈ D, Injective (fderiv ℝ φ₀ e)) (hmem : ∀ e ∈ D, inclPoint N (φ₀ e, x) ∈ M)
    {e₀ : Fin 2 → ℝ} (he₀ : e₀ ∈ D) {m₀ : ℝ → ℝ} (hm₀ : ContDiff ℝ ∞ m₀) {ε κ : ℝ}
    (hε : ε = 1 ∨ ε = -1) {r : ℕ} {R : (ℝ → ℝ) → Prop}
    (hR : ∀ f, R f ↔ ∀ X, 0 < κ * iteratedDeriv r f X) (hm₀R : R m₀)
    (ht : ∀ e ∈ D, (φ₀ e).2 0 = e 0 ∧ (φ₀ e).2 1 = m₀ (e 0) + ε * e 1 ^ 2)
    {W₀ : Set (Point 2 l)} (hW₀ : IsOpen W₀) (hW₀e : inclPoint N (φ₀ e₀, x) ∈ W₀) :
    ∃ W, IsOpen W ∧ inclPoint N (φ₀ e₀, x) ∈ W ∧ W ⊆ W₀ ∧ IsFoldForm ε R M W := by
  obtain ⟨U, Φ, hU, hKU, hΦ, hΦinj, hΦimm, hΦS, hΦx⟩ := exists_immersion_extension hS (x := x)
    hD hφ₀ hmem hinj himm (K := {e₀}) isCompact_singleton (singleton_subset_iff.2 he₀)
  obtain ⟨W, dom, φ, μ, hW, hφ, hμ, hμr, ht', -, hφx, hCd⟩ :=
    exists_fold_patch_near (M := M) hU hΦ
      (fun E hE hEo ↦ exists_isPatchOf_of_immersion hN hS hEo (hΦ.mono hE) (hΦinj.mono hE)
        (fun q hq ↦ hΦimm q (hE hq)) fun q hq ↦ hΦS q (hE hq))
      (C := {e₀}) isCompact_singleton (fun e he ↦ hKU ⟨he, rfl⟩) hm₀ hε ((hR _).1 hm₀R)
      fun e he ↦ by
        rw [(hΦx e he).2]
        exact ht e (hΦx e he).1
  have h₀ := hφ.image_eq.subset (mem_image_of_mem _ (hCd e₀ rfl))
  simp only [(hφx e₀ (hCd e₀ rfl)).2, (hΦx e₀ (hKU ⟨rfl, rfl⟩)).2] at h₀
  exact ⟨W ∩ W₀, hW.inter hW₀, ⟨h₀.1, hW₀e⟩, inter_subset_right,
    IsFoldForm.restrict ⟨N, dom, φ, μ, hφ, hμ, fun s ↦ (hR _).2 (hμr s), ht'⟩
      (hW.inter hW₀) fun z hz ↦ hz.1.1⟩

/-- A linear form and a symmetric bilinear form on the plane whose value `Q` on the kernel of the
linear form is not zero: vectors `z`, `w` with values one and zero of the linear form, and the
determinant in their terms. -/
theorem exists_vectors_of_kernel_ne_zero (S : ℝ × ℝ →L[ℝ] ℝ) (H : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ)
    (hsym : H (0, 1) (1, 0) = H (1, 0) (0, 1))
    (hQ : H (0, 1) (0, 1) * S (1, 0) ^ 2 - 2 * H (1, 0) (0, 1) * S (1, 0) * S (0, 1) +
      H (1, 0) (1, 0) * S (0, 1) ^ 2 ≠ 0) :
    ∃ z w, S z = 1 ∧ S w = 0 ∧ H w w = H (0, 1) (0, 1) * S (1, 0) ^ 2 -
        2 * H (1, 0) (0, 1) * S (1, 0) * S (0, 1) + H (1, 0) (1, 0) * S (0, 1) ^ 2 ∧
      H z z * H w w - H z w ^ 2 =
        H (0, 1) (0, 1) * H (1, 0) (1, 0) - H (1, 0) (0, 1) ^ 2 := by
  set s₀ := S (1, 0)
  set s₁ := S (0, 1)
  have hSv : ∀ v : ℝ × ℝ, S v = v.1 * s₀ + v.2 * s₁ := fun v ↦ by
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
    rfl
  have hH : ∀ v w : ℝ × ℝ, H v w = v.1 * w.1 * H (1, 0) (1, 0) +
      (v.1 * w.2 + v.2 * w.1) * H (1, 0) (0, 1) + v.2 * w.2 * H (0, 1) (0, 1) := fun v w ↦ by
    conv_lhs => rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp,
      show w = w.1 • (1, 0) + w.2 • (0, 1) by ext <;> simp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  have hs : 0 < s₀ ^ 2 + s₁ ^ 2 := by
    by_contra h
    obtain ⟨h₀, h₁⟩ : s₀ = 0 ∧ s₁ = 0 := by constructor <;> nlinarith [sq_nonneg s₀, sq_nonneg s₁]
    simp [h₀, h₁] at hQ
  refine ⟨(s₀ / (s₀ ^ 2 + s₁ ^ 2), s₁ / (s₀ ^ 2 + s₁ ^ 2)), (s₁, -s₀), ?_, ?_, ?_, ?_⟩
  · rw [hSv]
    field_simp
  · rw [hSv]
    ring
  · rw [hH]
    ring
  · simp only [hH (s₀ / (s₀ ^ 2 + s₁ ^ 2), s₁ / (s₀ ^ 2 + s₁ ^ 2)), hH (s₁, -s₀) (s₁, -s₀)]
    field_simp
    ring

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a) (p : σ.family.total)

/-- **Neighbourhoods with a fold form.** At a critical point whose Hessian has the sign `ε` on the
kernel of the differential of the first time, small open sets have a fold form of that sign with
critical values in a class asking the sign of one derivative, when the jets of the fold at the
point have that sign. -/
theorem exists_isFoldForm_nhds {ε κ : ℝ} (hε : ε = 1 ∨ ε = -1) {r : ℕ} {R : (ℝ → ℝ) → Prop}
    (hR : ∀ f, R f ↔ ∀ X, 0 < κ * iteratedDeriv r f X) {c₀ : ℝ × ℝ → Ambient 2}
    (hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀)
    (hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0)
    (hJ : ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
      0 < ε * (criticalData c (value σ p).2).slopeForm ∧
        ∀ (f : ℝ → ℝ) (X : ℝ), iteratedDeriv 2 f X =
            (criticalData c (value σ p).2).det / (criticalData c (value σ p).2).slopeForm →
          (∀ u, (∀ y, (criticalData c (value σ p).2).hessian u y = 0) →
            iteratedDeriv 3 f X * (criticalData c (value σ p).2).slope u ^ 3 =
              (criticalData c (value σ p).2).cubic u) →
          0 < κ * iteratedDeriv r f X)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsFoldForm ε R σ.family.total W := by
  obtain ⟨N, hN, hS⟩ := σ.family.isBordismFamily_total.exists_chart
  obtain ⟨D, ψ, hD, h0D, hψ, hψinj, hψimm, hψM, hc⟩ :=
    Slices.exists_smooth_isFrameChart σ hN hS p
  -- the data of the chart
  set c : ℝ × ℝ → Ambient 2 := fun ξ ↦ inclLinear 2 N (ψ ξ)
  have hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 := ContinuousLinearMap.ext fun v ↦
    (Slices.fderiv_lastTime hc v).trans
      ((Slices.fderiv_lastTime hc₀ v).symm.trans (DFunLike.congr_fun hcrit₀ v))
  obtain ⟨hform, hjets⟩ := hJ c hc hcrit
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hform hjets
  set T : ℝ × ℝ → ℝ × ℝ := fun ξ ↦ ((ψ ξ).2 0, (ψ ξ).2 1)
  have hT : ContDiffOn ℝ ∞ T D :=
    ((contDiff_apply ℝ ℝ 0).comp_contDiffOn hψ.snd).prodMk
      ((contDiff_apply ℝ ℝ 1).comp_contDiffOn hψ.snd)
  set S := fderiv ℝ (fun ξ ↦ (T ξ).1) 0
  set H := fderiv ℝ (fderiv ℝ fun ξ ↦ (T ξ).2) 0
  have hsym : H (0, 1) (1, 0) = H (1, 0) (0, 1) :=
    ((contDiffAt_lastTime hc.contDiffAt_snd).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt
      (by simp) _ _
  change 0 < ε * (H (0, 1) (0, 1) * S (1, 0) ^ 2 - 2 * H (1, 0) (0, 1) * S (1, 0) * S (0, 1) +
    H (1, 0) (1, 0) * S (0, 1) ^ 2) at hform
  obtain ⟨z, w, hz, hw, hww, hdet⟩ :=
    exists_vectors_of_kernel_ne_zero S H hsym (right_ne_zero_of_mul hform.ne')
  -- the fold in the member
  obtain ⟨V, ξ, f, X₀, hV, hy₀, hξ, hξinj, hξimm, hξD, hξ₀, hf, heq, hc₂, hc₃⟩ :=
    exists_fold_plane hD h0D hT hcrit hε hz hw (show 0 < ε * H w w by rwa [hww])
  change iteratedDeriv 2 f X₀ = (H z z * H w w - H z w ^ 2) / H w w at hc₂
  rw [hdet, hww] at hc₂
  obtain ⟨m₀, hm₀, hm₀r, hm₀f⟩ :=
    exists_extension_iteratedDeriv_pos r hf (hjets f X₀ hc₂ fun u hu ↦
      hc₃ u (ContinuousLinearMap.ext hu))
  obtain ⟨O, hOf, hO, hX₀O⟩ := _root_.eventually_nhds_iff.1 hm₀f
  -- the coordinates of the member
  let u := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let D' : Set (Fin 2 → ℝ) := u ⁻¹' (V ∩ Prod.fst ⁻¹' O)
  have hD' : IsOpen D' := (hV.inter (hO.preimage continuous_fst)).preimage u.continuous
  have he₀ : u.symm (X₀, 0) ∈ D' := by simp [D', hy₀, hX₀O]
  have hpt : inclPoint N (ψ (ξ (u (u.symm (X₀, 0)))), p.1.2) = p.1 := by
    rw [ContinuousLinearEquiv.apply_symm_apply, hξ₀, inclPoint_eq]
    exact Prod.ext hc.apply_zero rfl
  rw [← hpt] at hp ⊢
  refine exists_isFoldForm_of_member (x := p.1.2) hN
    (φ₀ := fun e ↦ ψ (ξ (u e))) (e₀ := u.symm (X₀, 0)) hS hD'
    ((hψ.comp hξ hξD).comp u.contDiff.contDiffOn fun e he ↦ he.1)
    (fun e he e' he' h ↦ u.injective (hξinj he.1 he'.1 (hψinj (hξD he.1) (hξD he'.1) h)))
    (fun e he ↦ ?_) (fun e he ↦ hψM _ (hξD he.1)) he₀ hm₀ hε hR ((hR _).2 hm₀r)
    (fun e he ↦ ?_) hW₀ hp
  · have hd₁ := ((hξ.contDiffAt (hV.mem_nhds he.1)).differentiableAt (by simp)).hasFDerivAt.comp e
      u.hasFDerivAt
    have hd := ((hψ.contDiffAt (hD.mem_nhds (hξD he.1))).differentiableAt
      (by simp)).hasFDerivAt.comp e hd₁
    rw [show fderiv ℝ (fun e ↦ ψ (ξ (u e))) e = _ from hd.fderiv]
    exact (hψimm _ (hξD he.1)).comp ((hξimm _ he.1).comp u.injective)
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (heq (u e) he.1)
    refine ⟨h₁, h₂.trans ?_⟩
    rw [← hOf _ he.2]
    rfl

/-- **Neighbourhoods of saddles.** A critical point with negative determinant and positive Hessian
on the kernel of the differential of the first time has small open sets with a concave fold
form. -/
theorem exists_isFoldForm_isConcave_nhds {c₀ : ℝ × ℝ → Ambient 2}
    (hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀)
    (hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0)
    (hJ : ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
      (criticalData c (value σ p).2).det < 0 ∧ 0 < (criticalData c (value σ p).2).slopeForm)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsFoldForm 1 IsConcave σ.family.total W := by
  refine exists_isFoldForm_nhds σ p (κ := -1) (r := 2) (Or.inl rfl)
    (fun f ↦ by simp [IsConcave]) hc₀ hcrit₀ (fun c hc hcrit ↦ ?_) hW₀ hp
  obtain ⟨hd, hform⟩ := hJ c hc hcrit
  refine ⟨by simpa using hform, fun f X hf _ ↦ ?_⟩
  rw [hf, neg_one_mul, neg_pos]
  exact div_neg_of_neg_of_pos hd hform

/-- **Neighbourhoods of births.** A critical point whose Hessian has the sign `ε` on the kernel of
the differential of the first time and which has a vector of the kernel of the Hessian on which
this differential and the cubic term agree has small open sets with a fold form of positive third
derivative. -/
theorem exists_isFoldForm_hasPositiveThird_nhds {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    {c₀ : ℝ × ℝ → Ambient 2}
    (hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀)
    (hcrit₀ : fderiv ℝ (fun ξ ↦ (c₀ ξ).2 1) 0 = 0)
    (hJ : ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
      0 < ε * (criticalData c (value σ p).2).slopeForm ∧
        ∃ u, (∀ y, (criticalData c (value σ p).2).hessian u y = 0) ∧
          0 < (criticalData c (value σ p).2).slope u * (criticalData c (value σ p).2).cubic u)
    {W₀ : Set (Point 2 a.len)} (hW₀ : IsOpen W₀) (hp : p.1 ∈ W₀) :
    ∃ W, IsOpen W ∧ p.1 ∈ W ∧ W ⊆ W₀ ∧ IsFoldForm ε HasPositiveThird σ.family.total W := by
  refine exists_isFoldForm_nhds σ p (κ := 1) (r := 3) hε
    (fun f ↦ by simp [HasPositiveThird]) hc₀ hcrit₀ (fun c hc hcrit ↦ ?_) hW₀ hp
  obtain ⟨hform, u, hu, hsu⟩ := hJ c hc hcrit
  refine ⟨hform, fun f X _ hf ↦ ?_⟩
  set s := (criticalData c (value σ p).2).slope u
  rw [← hf u hu] at hsu
  have hs : 0 < s * s ^ 3 := by
    rcases eq_or_ne s 0 with e | e
    · simp [e] at hsu
    · rw [← pow_succ']; exact (by decide : Even (3 + 1)).pow_pos e
  rw [one_mul]
  exact pos_of_mul_pos_left (by linarith : 0 < iteratedDeriv 3 f X * (s * s ^ 3)) hs.le

end CobordismLow.Sites
