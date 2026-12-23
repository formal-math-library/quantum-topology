/-
The exact pair of saddles at a crossing of two like parallels.
-/
import Canon.Lasagna.SphereProduct.Proofs.LikePair.Columns
import Canon.Lasagna.SphereProduct.Proofs.LikePair.OneSaddle
import Canon.Lasagna.SphereProduct.Proofs.LikePair.SimpleOver

/-!
# Two saddles at a crossing of two like parallels

Of two like parallels in a narrow model tube with turned discs, one saddle makes a closed curve, and
another one makes the parallels, one of them reversed, out of the edge of the flat disc between
them.  If both saddles are narrow, they lie over one disc with one crossing of the parallels, so
what the first one kills on Khovanov homology comes through the second one.

## Main results

* `StatementNotions.LikePair.IsFree.eventually_exists_khMap_eq`: kernel and image.
-/

open scoped Topology Manifold ContDiff
open Set Filter Real Lasagna Lasagna.CableBraid Lasagna.DrawnRecord Metric

noncomputable section

namespace StatementNotions.LikePair

variable {m : ℕ} {W : Winding m} {ε η σ γ b d A : ℝ} {j : Fin m} {q : Fin m → ℕ}

/-- **Kernel and image of the two saddles.** -/
theorem IsFree.eventually_exists_khMap_eq (h : IsFree W j η b d A) (hW : W.IsWindows η σ γ)
    (hN : Strings.IsNarrow W ε σ γ 1) (hA : A * W.turns j < 0)
    {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L'}
    (hT : IsTurned W ε j b d A T) (hq : q j = 2) {X : DrawnRecord}
    {e : Fin X.frame.n ≃ Strand ((q, 0) : (Fin m → ℕ) × (Fin m → ℕ))}
    (hX : ∀ i t, X.link.mirror i t = T (e i).1 (t, (e i).point)) {a : Fin X.frame.n → Bool}
    (ha : ∀ i, a i = decide (e i = ⟨j, .inl ⟨0, by simp [hq]⟩⟩)) (so : StateOrders) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ {Y Z : DrawnRecord} {eY : Fin Y.frame.n ≃ OtherStrand q j ⊕ Unit}
      {eZ : Fin Z.frame.n ≃ OtherStrand q j ⊕ Unit} {ρ : ℝ → ℂ} (_ : ContDiff ℝ ∞ ρ)
      (_ : ∀ θ, ρ (θ + 2 * π) = -ρ θ) (_ : ∀ θ, ρ θ ^ 2 = cover s b d A θ)
      (_ : ∀ i t, Y.link.mirror i t = Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (2 * t, 7 / 12 + turnedRoot b d A ρ (2 * t))) (eY i))
      (_ : ∀ i t, Z.link.mirror i t = Sum.elim (fun a => T a.1.1 (t, a.1.point))
        (fun _ => T j (bend s b t, 7 / 12 + (reach s t / 12 : ℝ))) (eZ i))
      {S₁ : Knot.LinkCobordism X.link Y.link} {S₂ : Knot.LinkCobordism Z.link (X.flipRecord a).link}
      {R : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (_ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S₁.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈
        coverLevel T.toSphere (q, 0) j (saddleCover s b d A) t)
      (_ : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S₂.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈ R ∨
        ∃ θ y : ℝ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere j (θ, (7 / 12 + y : ℝ)) ∧
          y ^ 2 = (1 / 12) ^ 2 * (1 - (1 - Saddle.profile (1 / 2) ((1 + t) / 2)) * bump s b θ))
      (p p' : ℤ) (hp : X.flipShift a + p = p') (x : khTotal so X.diagram p'),
      (khMap so X Y S₁ p').hom x = 0 → ∃ n : ℤ, n ≠ 0 ∧ ∃ z,
        (khMap so Z (X.flipRecord a) S₂ p).hom z = n • (X.flipIso a so p p' hp).inv.hom x := by
  have hd := h.pos
  obtain ⟨c, r, hD⟩ := exists_isSaddleDisc (κ := 2 * d) hN hW
    (fun i s₀ t₀ hm => by linarith [h.le_abs i s₀ t₀ hm, hW.width_pos]) (by linarith)
    X.frame.toDrawing.generic
  obtain ⟨s₀, hs₀, hbump⟩ := exists_bump_eq_zero (κ := 2 * d) (by linarith)
  filter_upwards [hD.eventually_isElementaryColumn d A, Ioo_mem_nhdsGT hs₀.1]
    with s hs hs1 Y Z eY eZ ρ hρ hper hsq hY hZ S₁ S₂ R hS₁ hS₂ p p' hp x hx
  have hs2 : s < 1 / 2 := hs1.2.trans hs₀.2
  have hs3 : s < 1 := by linarith
  obtain ⟨hcol₁, hcol₂⟩ := hs hT
  -- the three links over the disc
  set e' := e.trans (pairEquiv hq).symm with he'
  have hX' : ∀ i t, X.link.mirror i t =
      ((others q j).sum (crossed j b d A)).curve W ε (e' i) t := fun i t => by
    rw [hT.curve_pair hq, hX, he', Equiv.trans_apply, Equiv.apply_symm_apply]
  have hY' := h.isSimpleOver_merged le_rfl hD.near (fun a => a.2) hW hN hs1.1 hs3 hsq
    fun i t => (hY i t).trans (hT.curve_sum_merged (hρ := hρ) (hper := hper) hs1.1 hs2 hsq _ t).symm
  have hZ' := h.isSimpleOver_thin le_rfl hD.near (fun a => a.2) hW hN
    fun i t => (hZ i t).trans (hT.curve_sum_thin (hs := hs1.1) (hs1 := hs3) _ t).symm
  -- the two saddles
  obtain ⟨t₁, h₁⟩ := exists_isOneSaddle_cover hs1.1 hs3 hd h.lt_pi h.ne_zero h.abs_lt
    (h.bump_sub_eq_zero (hbump s hs1 b)) hS₁
  obtain ⟨t₂, h₂⟩ := exists_isOneSaddle_ribbon hs1.1 hs2.le hS₂
  refine exists_khMap_eq_smul_of_columns (hcol₁ hY'.1 hS₁ h₁) (hcol₂ (f := fun t =>
    1 - Saddle.profile (1 / 2) ((1 + t) / 2)) (fun t => ?_) hZ'.1 hS₂ h₂)
    (h.isSingleCrossing le_rfl hD.near (fun a => a.2) hW hN hX' ?_) (h.planeCross_pos hN hA hX') ?_
    hY'.2 hZ'.2 p p' hp x hx
  · have := Saddle.profile_mem_Icc (r := 1 / 2) ((1 + t) / 2)
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  · rw [hD.centre]
    show (c.1 - c.1) ^ 2 + (c.2 - c.2) ^ 2 < r ^ 2
    simpa using pow_pos hD.pos 2
  · have h0 : ∀ u, a (e'.symm (.inr u)) =
        decide (pairEquiv hq (.inr u) = pairEquiv hq (.inr false)) := fun u => by
      rw [ha, he', Equiv.symm_trans_apply, Equiv.apply_symm_apply]
      rfl
    rw [h0, h0]
    simp

end StatementNotions.LikePair
