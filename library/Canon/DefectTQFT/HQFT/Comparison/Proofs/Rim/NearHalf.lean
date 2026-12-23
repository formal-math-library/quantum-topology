/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.BoxDegree

/-!
# The viewer's half of a rectangle

The half of the rectangle of a coupon on the viewer's side is contractible.  A curve in it from the
bottom to the left end of a slot can be pushed down to the long side, along it to the port and
round the hole to the end.  So its degree is that of a curve in two boxes, when one box carries the
half away from the holes and the other one carries it next to this hole.

## Main definitions

* `FurtherProofs.HQFTComparison.nearHalf`: the half.

## Main results

* `FurtherProofs.HQFTComparison.contractibleSpace_nearHalf`: it is contractible.
* `FurtherProofs.HQFTComparison.deg_nearHalf`: the degree of a curve in it.
-/

open Set Complex FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT (PathDegree)
open DefectTQFT.SurgeryHQFT.OpenBook (endOffset norm_endOffset)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open scoped unitInterval

universe w'

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- The viewer's half of the rectangle of a coupon. -/
def nearHalf (r : ℕ) : Set ℂ :=
  {z | z ∈ couponPage r ∧ z.im < 0}

/-- It is contractible: it slides down to its long side, and along it to a point. -/
theorem contractibleSpace_nearHalf {r : ℕ} (hr : 0 < r) : ContractibleSpace (nearHalf r) := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  set m : ℝ := ((r : ℝ) - 1) / 2 with hm
  set d : I → ℝ := fun s => min 1 (2 * s)
  set e : I → ℝ := fun s => max 0 (2 * s - 1)
  let F : I × nearHalf r → ℂ := fun y =>
    ⟨(1 - e y.1) * (y.2 : ℂ).re + e y.1 * m, (1 - d y.1) * (y.2 : ℂ).im + d y.1 * (-(1 / 8))⟩
  have hF : ∀ y, F y ∈ nearHalf r := fun y => by
    obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₅⟩ := y.2.2
    obtain ⟨a₃, a₃'⟩ := abs_le.1 h₃
    have hd : d y.1 ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (by linarith [y.1.2.1]), min_le_left _ _⟩
    have he : e y.1 ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith [y.1.2.2])⟩
    have him : (F y).im ≤ (y.2 : ℂ).im := by
      show _ + _ ≤ _
      nlinarith [hd.1]
    refine ⟨⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, by linarith⟩, fun j => ?_⟩, by linarith⟩
    · show _ ≤ _ + _
      nlinarith [he.1, he.2]
    · show _ + _ ≤ _
      nlinarith [he.1, he.2]
    · show _ ≤ _ + _
      nlinarith [hd.1, hd.2]
    · rcases le_total (y.1 : ℝ) (1 / 2) with hs | hs
      · refine (h₄ j).trans (Real.sqrt_le_sqrt ?_)
        have he₀ : e y.1 = 0 := max_eq_left (by linarith)
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
          Complex.natCast_im, sub_zero, F, he₀, zero_mul, add_zero, one_mul]
        simp only [F] at him
        nlinarith [mul_self_le_mul_self (neg_nonneg.2 h₅.le) (neg_le_neg him)]
      · refine le_trans ?_ (Complex.abs_im_le_norm _)
        have hd₁ : d y.1 = 1 := min_eq_left (by linarith)
        simp [F, hd₁]
        norm_num
  let z₀ : nearHalf r := ⟨⟨m, -(1 / 8)⟩, ⟨⟨by simp [hm]; linarith, by simp [hm]; linarith⟩,
    by simp, fun j => le_trans (by norm_num) (Complex.abs_im_le_norm _)⟩, by norm_num⟩
  refine (contractible_iff_id_nullhomotopic _).2 ⟨z₀, ⟨{
    toFun := fun y => ⟨F y, hF y⟩
    continuous_toFun := Continuous.subtype_mk
      (Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))) _
    map_zero_left := fun y => Subtype.ext ?_
    map_one_left := fun y => Subtype.ext ?_ }⟩⟩
  · apply Complex.ext <;> simp [F, d, e]
  · apply Complex.ext <;> norm_num [F, d, e, z₀]

variable {M : Type} [TopologicalSpace M] [T2Space M] {A : Set M} {G : Type w'} [Group G]
  (ν : PathDegree A G)

/-- **From the bottom of a coupon to the left end of a slot**: a curve in the viewer's half, carried
to the upper halves of the boxes `e₁` and `e₂`, has the degree of curves `l` in the first one to the
port and `m` in the second one. -/
theorem deg_nearHalf {r : ℕ} (j : Fin r) {F : C(nearHalf r, A)} {e₁ e₂ : ℝ × ℝ × ℝ → M}
    (h₁ : ContinuousOn e₁ box) (i₁ : InjOn e₁ box) (o₁ : ∀ p ∈ upperBox, e₁ p ∈ A)
    (h₂ : ContinuousOn e₂ box) (i₂ : InjOn e₂ box) (o₂ : ∀ p ∈ upperBox, e₂ p ∈ A)
    (far : ∀ z : nearHalf r, (∀ l : Fin r, 1 / 20 + stripWidth / 2 ≤ ‖(z : ℂ) - (l : ℕ)‖) →
      (F z : M) ∈ e₁ '' upperBox)
    (near : ∀ z : nearHalf r, ‖(z : ℂ) - (j : ℕ)‖ ≤ 1 / 20 + stripWidth / 2 →
      (F z : M) ∈ e₂ '' upperBox)
    (γ : C(I, nearHalf r)) (γ₀ : (γ 0 : ℂ) = cornerPlace r j 0)
    (γ₁ : (γ 1 : ℂ) = (j : ℕ) + endOffset false) {u v i a : A} (q : Path u v)
    (hq : ∀ s, q s = F (γ s))
    (hi : ∀ z : nearHalf r, (z : ℂ) = (j : ℕ) + ((-(9 / 160) : ℝ) : ℂ) * Complex.I → F z = i)
    (l : Path u i) (hl : ∀ t, (l t : M) ∈ e₁ '' upperBox)
    (m : Path i a) (hm : ∀ t, (m t : M) ∈ e₂ '' upperBox)
    (n : Path v a) (hn : ∀ t, (n t : M) ∈ e₂ '' upperBox) :
    ν.deg q * ν.deg n = ν.deg l * ν.deg m := by
  have hw : (stripWidth : ℝ) = 1 / 80 := rfl
  have hj : ((j : ℕ) : ℝ) + 1 ≤ r := by exact_mod_cast j.isLt
  have hj₀ : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  set δ : ℝ := 9 / 160 with hδ
  have : ContractibleSpace (nearHalf r) := contractibleSpace_nearHalf j.pos
  -- down to the port, and round to the end
  let z₁ : I → ℂ := fun s => ⟨(1 - s : ℝ) * (((r : ℝ) - 1) / 2) + s * j,
    -((1 - s : ℝ) * (1 / 8) + s * δ)⟩
  let o : I → ℂ := fun s => ⟨(s : ℝ) * (endOffset false).re,
    (1 - s : ℝ) * (-δ) + s * (endOffset false).im⟩
  let z₂ : I → ℂ := fun s =>
    (j : ℕ) + (((1 - s : ℝ) * δ + s * (1 / 20)) / ‖o s‖) • o s
  have hend : (endOffset false).im < 0 := by
    norm_num [endOffset, DefectTQFT.SurgeryHQFT.OpenBook.Model.slitDir]
  have k₁ : ∀ s, z₁ s ∈ nearHalf r ∧ ∀ l : Fin r, δ ≤ ‖z₁ s - (l : ℕ)‖ := fun s => by
    obtain ⟨s₀, s₁⟩ := s.2
    have him : (z₁ s).im ≤ -δ := by show -_ ≤ _; rw [hδ]; nlinarith
    have hfar : ∀ l : Fin r, δ ≤ ‖z₁ s - (l : ℕ)‖ := fun l => by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
      linarith [neg_le_abs (z₁ s).im]
    have him' : (z₁ s).im < 0 := by rw [hδ] at him; linarith
    refine ⟨⟨⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, by linarith⟩, fun l => le_trans (by norm_num [hδ]) (hfar l)⟩,
      by linarith⟩, hfar⟩
    · show _ ≤ _ + _; nlinarith
    · show _ + _ ≤ _; nlinarith
    · show _ ≤ -_; rw [hδ]; nlinarith
  have ho : ∀ s, (o s).im < 0 := fun s => by
    obtain ⟨s₀, s₁⟩ := s.2
    show _ + _ < _
    rcases s₀.eq_or_lt with h | h
    · rw [← h]; norm_num [hδ]
    · have := mul_neg_of_pos_of_neg h hend
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s₁) (show -δ ≤ 0 by norm_num [hδ])
      linarith
  have ho₀ : ∀ s, 0 < ‖o s‖ := fun s =>
    norm_pos_iff.2 fun e => by simpa [e] using ho s
  have hn₂ : ∀ s, ‖z₂ s - (j : ℕ)‖ = (1 - s : ℝ) * δ + s * (1 / 20) := fun s => by
    obtain ⟨s₀, s₁⟩ := s.2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
      div_mul_cancel₀ _ (ho₀ s).ne', abs_of_nonneg]
    rw [hδ]; nlinarith
  have k₂ : ∀ s, z₂ s ∈ nearHalf r ∧ ‖z₂ s - (j : ℕ)‖ ≤ δ := fun s => by
    obtain ⟨s₀, s₁⟩ := s.2
    have hle : ‖z₂ s - (j : ℕ)‖ ≤ δ := by rw [hn₂, hδ]; nlinarith
    have hge : 1 / 20 ≤ ‖z₂ s - (j : ℕ)‖ := by rw [hn₂, hδ]; nlinarith
    obtain ⟨a₁, a₂⟩ := abs_le.1 ((Complex.abs_re_le_norm _).trans hle)
    obtain ⟨a₃, a₄⟩ := abs_le.1 ((Complex.abs_im_le_norm _).trans hle)
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im,
      sub_zero] at a₁ a₂ a₃ a₄
    refine ⟨⟨⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, fun l => ?_⟩, ?_⟩, hle⟩
    · rw [hδ] at a₁; linarith
    · rw [hδ] at a₂; linarith
    · rw [hδ] at a₃; linarith
    · rw [hδ] at a₄; linarith
    · rcases eq_or_ne l j with rfl | hne
      · exact hge
      · refine le_of_lt (lt_of_not_ge fun h => hne ?_)
        exact slot_eq_of_near (z := z₂ s) (lt_of_le_of_lt h (by norm_num))
          (hle.trans (by norm_num [hδ]))
    · simp only [z₂, Complex.add_im, Complex.natCast_im, zero_add, Complex.smul_im, smul_eq_mul]
      refine mul_neg_of_pos_of_neg (div_pos ?_ (ho₀ s)) (ho s)
      rw [hδ]; nlinarith
  have hc₂ : Continuous z₂ := by
    have hoc : Continuous o :=
      Complex.equivRealProdCLM.symm.continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    exact continuous_const.add (Continuous.smul
      ((by fun_prop : Continuous fun s : I => (1 - s : ℝ) * δ + s * (1 / 20)).div hoc.norm
        fun s => (ho₀ s).ne') hoc)
  let B₁ : C(I, nearHalf r) := ⟨fun s => ⟨z₁ s, (k₁ s).1⟩, Continuous.subtype_mk
    (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (by fun_prop) (by fun_prop))) _⟩
  let B₂ : C(I, nearHalf r) := ⟨fun s => ⟨z₂ s, (k₂ s).1⟩, hc₂.subtype_mk _⟩
  -- their ends
  have hmid : z₁ 1 = (j : ℕ) + ((-δ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z₁]
  have hmid' : z₂ 0 = (j : ℕ) + ((-δ : ℝ) : ℂ) * Complex.I := by
    have ho' : o 0 = ((-δ : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp [o]
    have : ‖o 0‖ = δ := by simp [ho', hδ]
    simp only [z₂, ho', Set.Icc.coe_zero]
    rw [ho'] at this
    rw [this]
    simp [hδ]
  have e₀ : B₁ 0 = γ 0 := Subtype.ext <| by
    rw [γ₀]
    apply Complex.ext <;> simp [B₁, z₁, cornerPlace]
  have e₁ : B₂ 1 = γ 1 := Subtype.ext <| by
    rw [γ₁]
    have ho' : o 1 = endOffset false := by apply Complex.ext <;> simp [o]
    simp [B₂, z₂, ho', norm_endOffset]
  -- the paths
  let P₁ : Path (B₁ 0) (B₁ 1) := ⟨B₁, rfl, rfl⟩
  let P₂ : Path (B₁ 1) (B₂ 1) := ⟨B₂, Subtype.ext (hmid'.trans hmid.symm), rfl⟩
  let P : Path (B₁ 0) (B₂ 1) := ⟨γ, e₀.symm, e₁.symm⟩
  have split : ν.deg q = ν.deg (P₁.map F.continuous) * ν.deg (P₂.map F.continuous) := by
    rw [ν.deg_eq_of_apply_eq q (P.map F.continuous) hq, ← ν.deg_trans, ← Path.map_trans]
    exact ν.deg_congr ((SimplyConnectedSpace.paths_homotopic P (P₁.trans P₂)).map F)
  have hu : F (B₁ 0) = u := by rw [e₀, ← hq, q.source]
  have hv : v = F (B₂ 1) := by rw [e₁, ← hq, q.target]
  have d₁ : ν.deg (P₁.map F.continuous) = ν.deg l :=
    deg_eq_of_mem_box ν h₁ i₁ starConvex_upperBox (fun _ h => h.1) o₁ _ l hu (hi _ hmid)
      (fun t => far _ fun k => le_trans (by rw [hw, hδ]; norm_num) ((k₁ t).2 k)) hl
  rw [split, d₁, mul_assoc]
  refine congrArg (ν.deg l * ·) ?_
  rw [← ν.deg_eq_of_apply_eq (n.cast hv.symm rfl) n fun _ => rfl, ← ν.deg_trans]
  refine deg_eq_of_mem_box ν h₂ i₂ starConvex_upperBox (fun _ h => h.1) o₂ _ m (hi _ hmid) rfl
    (fun t => ?_) hm
  rw [Path.trans_apply]
  split_ifs
  · exact near _ ((k₂ _).2.trans (by rw [hw, hδ]; norm_num))
  · exact hn _

end FurtherProofs.HQFTComparison

end
