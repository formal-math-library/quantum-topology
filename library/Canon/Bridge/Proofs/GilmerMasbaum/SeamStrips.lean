/-
The pieces of parametrised relative links and the strips across the seam of a gluing.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RunningField
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Skein.Relative.CollaredGluing

/-!
# Pieces and strips across a seam

The middle lines of the pieces of a parametrised relative link are smooth, immersed and disjoint,
and inside the manifold at inner parameters.  When links end at a seam in products of one speed,
the strips across the seam over the ends are, off the seam, pieces of the links run along.

## Main results

* `Skein.IsRelLinkParam.piece_smooth`, `Skein.IsRelLinkParam.piece_unique`;
* `BordismB.IsGluing.exists_piece_of_strip_pos`, `BordismB.IsGluing.exists_piece_of_strip_neg`.
-/

noncomputable section

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

open Canon.Skein.BoxAlgebra (pieceVel pieceWidth)

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- A piece is smooth and immersed at inner parameters, and off the boundary there. -/
theorem IsRelLinkParam.piece_smooth (h : IsRelLinkParam I univ ξ b a) (y : Fin n ⊕ Fin m) {σ : ℝ}
    (hσ : σ ∈ interior (KRel.coreDom y)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (Sum.elim b a y) (σ, 0) ∧
      LinearIndependent ℝ ![pieceVel I (Sum.elim b a y) σ, pieceWidth I (Sum.elim b a y) σ] ∧
      I.IsInteriorPoint (Sum.elim b a y (σ, 0)) := by
  have key : ∀ {f : ℝ × ℝ → W}, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (σ, 0)) →
      LinearIndependent ℝ ![pieceVel I f σ, pieceWidth I f σ] := fun {f} hf =>
    (OtherBridge.injective_mfderiv_iff_linearIndependent (I := I) (M := W)
      (fun _ : Fin 1 => f) 0 σ).1 hf
  rcases y with i | j
  · exact ⟨(h.1.1 i).contMDiffAt, key (h.1.2.2.1 i σ 0 (by simp)),
      h.1.2.2.2.2 i σ 0 (by simp)⟩
  · simp only [KRel.coreDom, Sum.elim_inr, interior_Icc] at hσ
    have hn : Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 ∈ 𝓝 ((σ, 0) : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds hσ.1 hσ.2) (Icc_mem_nhds (by norm_num) (by norm_num))
    have hm : ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := mem_of_mem_nhds hn
    refine ⟨(h.2.2.1 j).contMDiffAt hn, key ?_, ?_⟩
    · have := h.2.2.2.1 j _ hm
      rwa [mfderivWithin_of_mem_nhds hn] at this
    · refine (I.isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
      have := ((h.2.2.2.2.2.2.1 j _ hm).2).1 (by
        rw [regionBoundary_univ_eq_boundary]
        exact hb)
      rcases this with h0 | h1
      · exact hσ.1.ne' h0
      · exact hσ.2.ne h1

/-- Two inner parameters of one point are parameters of one piece, which runs alike near both. -/
theorem IsRelLinkParam.piece_unique (h : IsRelLinkParam I univ ξ b a) {y y' : Fin n ⊕ Fin m}
    {σ σ' : ℝ} (hσ : σ ∈ interior (KRel.coreDom y)) (hσ' : σ' ∈ interior (KRel.coreDom y'))
    (he : Sum.elim b a y (σ, 0) = Sum.elim b a y' (σ', 0)) :
    y = y' ∧ Sum.elim b a y =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)]
      fun q => Sum.elim b a y' (σ' + 1 * (q.1 - σ), 1 * q.2) := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsub : ∀ {u : ℝ}, u ∈ interior (Icc (0 : ℝ) 1) → ((u, 0) : ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hu => ⟨interior_subset hu, h0⟩
  rcases y with i | j <;> rcases y' with i' | j'
  · obtain ⟨rfl, -, k, rfl⟩ := h.1.2.2.2.1 i i' σ 0 σ' 0 (by simp) (by simp) he
    refine ⟨rfl, Eventually.of_forall fun q => ?_⟩
    have hp : Periodic (fun s => b i (s, q.2)) 1 := fun s => h.1.2.1 i s q.2
    have := hp.int_mul k q.1
    rw [mul_one] at this
    simp only [Sum.elim_inl, one_mul]
    rw [show σ + (k : ℝ) + (q.1 - σ) = q.1 + k by ring]
    exact this.symm
  · exact absurd he (h.2.2.2.2.2.1 i j' σ 0 (by simp) _ (hsub hσ'))
  · exact absurd he.symm (h.2.2.2.2.2.1 i' j σ' 0 (by simp) _ (hsub hσ))
  · obtain ⟨rfl, e⟩ := h.2.2.2.2.1 j j' _ (hsub hσ) _ (hsub hσ') he
    obtain rfl : σ = σ' := congrArg Prod.fst e
    exact ⟨rfl, Eventually.of_forall fun q => by simp⟩

end Skein

namespace BordismB.IsGluing

open _root_.Skein

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {l : ℕ} {η : Fin l → ℝ → N.carrier}

/-- The strips across the seam are injective along their middle lines. -/
theorem seamStrip_inj (h : IsGluing W₁ W₂ X j₁ j₂)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t') {κ : ℝ} (hκ : κ ≠ 0) {i i' : Fin l} {x x' : ℝ}
    (he : seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ (x, 0) =
      seamStrip (bicollar W₁ W₂ j₁ j₂) (η i') κ (x', 0)) : i = i' ∧ x = x' := by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (h.injective_bicollar he)
  exact ⟨(hηi i i' 0 (by norm_num) 0 (by norm_num) e2).1, mul_left_cancel₀ hκ e1⟩

variable {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier} {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier}
  {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}

/-- **Above the seam a strip is a piece of the second link**, run along with both
parameters kept or both reversed. -/
theorem exists_piece_of_strip_pos
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    (hp₂ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (fun i t => W₂.inCollar (halfLineMk 0, η i (-t))) b₂ a₂)
    {κ δ : ℝ} (hδ1 : δ ≤ 1)
    (hprod₂ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) = W₂.inCollar (halfLineMk 0, η i (-t))) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₂ j) e (s, t) = productEnd W₂.inCollar (fun t => η i (-t)) κ (s, t))
    (i : Fin l) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) δ) :
    ∃ (y : Fin n₂ ⊕ Fin m₂) (σ v w : ℝ), σ ∈ interior (KRel.coreDom y) ∧ v * w = 1 ∧
      productEnd W₂.inCollar (η i) κ =ᶠ[𝓝 ((x, 0) : ℝ × ℝ)]
        fun q => Sum.elim b₂ a₂ y (σ + v * (q.1 - x), w * q.2) := by
  obtain ⟨j, e, hje⟩ := hp₂.exists_end_centre i
  obtain ⟨i', hi'⟩ := hp₂.exists_end_eq j e
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  obtain rfl : i' = i := (hηi i' i _ (hneg 0 h0) _ (hneg 0 h0) (Prod.ext_iff.1
    (W₂.injective_inCollar ((hi' 0 h0).symm.trans hje))).2).1
  have hev : ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℝ), q.1 ∈ Icc (0 : ℝ) δ ∧ q.2 ∈ Icc (-1 : ℝ) 1 :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  cases e
  · refine ⟨Sum.inr j, x, 1, 1, by simp [KRel.coreDom, hx.1, hx.2.trans_le hδ1], by norm_num,
      hev.mono fun q hq => ?_⟩
    have e := hprod₂ j false _ hi' q.1 hq.1 (-q.2) (hneg _ hq.2)
    simp only [productEnd, neg_neg] at e ⊢
    simp only [endGerm] at e
    rw [← e]
    simp
  · refine ⟨Sum.inr j, 1 - x, -1, -1, by simp [KRel.coreDom, hx.1, hx.2.trans_le hδ1], by norm_num,
      hev.mono fun q hq => ?_⟩
    have e := hprod₂ j true _ hi' q.1 hq.1 (-q.2) (hneg _ hq.2)
    simp only [productEnd, neg_neg] at e ⊢
    simp only [endGerm] at e
    rw [← e]
    simp only [Sum.elim_inr, if_true]
    congr 1
    exact Prod.ext (by ring) (by ring)

/-- **Below the seam a strip is a piece of the first link**, run along with both
parameters kept or both reversed. -/
theorem exists_piece_of_strip_neg
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    (hp₁ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (fun i t => W₁.outCollar (halfLineMk 0, η i t)) b₁ a₁)
    {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ1 : δ ≤ 1)
    (hprod₁ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, η i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (η i) κ (s, t))
    (i : Fin l) {x : ℝ} (hx : x ∈ Ioo (-δ) 0) :
    ∃ (y : Fin n₁ ⊕ Fin m₁) (σ v w : ℝ), σ ∈ interior (KRel.coreDom y) ∧ v * w = 1 ∧
      seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ =ᶠ[𝓝 ((x, 0) : ℝ × ℝ)]
        fun q => j₁ (Sum.elim b₁ a₁ y (σ + v * (q.1 - x), w * q.2)) := by
  obtain ⟨j, e, hje⟩ := hp₁.exists_end_centre i
  obtain ⟨i', hi'⟩ := hp₁.exists_end_eq j e
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain rfl : i' = i := (hηi i' i _ h0 _ h0 (Prod.ext_iff.1
    (W₁.injective_outCollar ((hi' 0 h0).symm.trans hje))).2).1
  have hev : ∀ᶠ q in 𝓝 ((x, 0) : ℝ × ℝ), q.1 ∈ Icc (-δ) 0 ∧ q.2 ∈ Icc (-1 : ℝ) 1 :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) (Icc_mem_nhds (by norm_num) (by norm_num))
  have key : ∀ q : ℝ × ℝ, q.1 ∈ Icc (-δ) 0 → q.2 ∈ Icc (-1 : ℝ) 1 →
      seamStrip (bicollar W₁ W₂ j₁ j₂) (η i') κ q = j₁ (endGerm (a₁ j) e (-q.1, q.2)) := by
    intro q hq1 hq2
    rw [seamStrip, bicollar_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hκ hq1.2),
      hprod₁ j e _ hi' _ ⟨by linarith [hq1.2], by linarith [hq1.1]⟩ _ hq2, productEnd]
    simp only [mul_neg]
  cases e
  · refine ⟨Sum.inr j, -x, -1, -1, ?_, by norm_num, hev.mono fun q hq => ?_⟩
    · simp only [KRel.coreDom, Sum.elim_inr, interior_Icc]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [key q hq.1 hq.2]
    simp only [endGerm, Sum.elim_inr, Bool.false_eq_true, if_false]
    congr 2
    exact Prod.ext (by ring) (by ring)
  · refine ⟨Sum.inr j, 1 + x, 1, 1, ?_, by norm_num, hev.mono fun q hq => ?_⟩
    · simp only [KRel.coreDom, Sum.elim_inr, interior_Icc]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [key q hq.1 hq.2]
    simp only [endGerm, Sum.elim_inr, if_true]
    congr 2
    exact Prod.ext (by ring) (by ring)

end BordismB.IsGluing

end
