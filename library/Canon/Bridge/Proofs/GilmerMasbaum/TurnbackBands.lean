/-
The bands of a test tangle glued to a filling with a turnback, and their field.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SeamField
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackPicture

/-!
# Bands glued at a turnback

The bands of a box test glued to the bands of a filling with an arc turning back in the window
satisfy the conditions for the field across glued bands.  So all the glued links have one field
across them, vertical in the coordinates across the seam, and their middle lines are those of the
two links.

## Main results

* `WRT.TurnbackBox.seamFieldData`;
* `WRT.TurnbackBox.exists_bands`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace WRT

open BordismB
open Canon (PlanarMatching)
open Canon.Skein.BoxAlgebra (flatPt coreSet isTransverseField_of_runsAlong coreSet_eq_of_runsAlong
  IsTransverseField IsFieldAlong)
open Canon.Skein.LineKink (Space)
open Canon.Skein (vertical)
open _root_.Skein (IsRelLinkParam coreLines cableStrand cableCentre endGerm productEnd RunsAlong
  bandSet arcSet IsBandFamily)
open _root_.Skein.KRel (coreDom)

/-- The parameters of bands may number the framed points in another way. -/
private theorem param_reindex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [T2Space W] [IsManifold I ∞ W] {l n m : ℕ} {ξ : Fin l → ℝ → W}
    {F : Fin 0 → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ ξ b a) :
    IsRelLinkParam I univ (Fin.append F ξ) b a := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, fun j => ?_, fun i => ?_⟩
  · obtain ⟨i, i', hi⟩ := h₈ j
    exact ⟨Fin.natAdd 0 i, Fin.natAdd 0 i', fun t ht => by
      rw [Fin.append_right, Fin.append_right]; exact hi t ht⟩
  · induction i using Fin.addCases with
    | left i => exact i.elim0
    | right i => rw [Fin.append_right]; exact h₉ i

variable {S : ExtendedSurface} {P : BandedPoints S} {i₀ : Fin P.count}
  {k k' : Fin (P.colour i₀)}

/-- The middle lines of glued bands running along two links and the strips at the seam are those
of the two links. -/
private theorem coreSet_glued {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface}
    {W₂ : BordismB S.surface R} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (hg : IsGluing W₁ W₂ X j₁ j₂) {n₁ m₁ n₂ m₂ N : ℕ}
    {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}
    {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier} {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier}
    (hp₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₁.outCollar (Manifold.halfLineMk 0, P.cable i t)) b₁ a₁)
    (hp₂ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₂.inCollar (Manifold.halfLineMk 0, P.cable i (-t))) b₂ a₂)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : δ ≤ 1)
    (hprod₁ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (0, t) = W₁.outCollar (Manifold.halfLineMk 0, P.cable i t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (P.cable i) κ (s, t))
    (hprod₂ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (0, t) = W₂.inCollar (Manifold.halfLineMk 0, P.cable i (-t))) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (s, t) = productEnd W₂.inCollar (fun t => P.cable i (-t)) κ (s, t))
    {c : Fin N → ℝ × ℝ → X.carrier}
    (hrun : RunsAlong (fun _ => univ) c
      (Sum.elim (Sum.elim (coreDom (n := n₁) (m := m₁)) (coreDom (n := n₂) (m := m₂)))
        fun _ : Fin P.strandCount => Ioo (-δ) δ)
      (Sum.elim (Sum.elim (fun y q => j₁ (Sum.elim b₁ a₁ y q))
          fun y q => j₂ (Sum.elim b₂ a₂ y q))
        fun i => _root_.Skein.seamStrip (bicollar W₁ W₂ j₁ j₂) (P.cable i) κ)) :
    coreSet c = j₁ '' coreLines b₁ a₁ ∪ j₂ '' coreLines b₂ a₂ := by
  have hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      P.cable i t = P.cable i' t' → i = i' ∧ t = t' := fun _ _ _ ht _ ht' =>
    BandedPoints.cable_eq_cable ht ht'
  rw [coreSet_eq_of_runsAlong hrun]
  refine Subset.antisymm (iUnion_subset ?_) ?_
  · rintro ((y | y) | l) _ ⟨σ, hσ, rfl⟩
    · exact .inl ⟨_, mem_iUnion.2 ⟨y, σ, hσ, rfl⟩, rfl⟩
    · exact .inr ⟨_, mem_iUnion.2 ⟨y, σ, hσ, rfl⟩, rfl⟩
    · obtain ⟨hσ1, hσ2⟩ : σ ∈ Ioo (-δ) δ := hσ
      rcases lt_trichotomy σ 0 with h0 | rfl | h0
      · obtain ⟨y, σ', v, w, hy, -, hev⟩ := IsGluing.exists_piece_of_strip_neg (X := X) (j₁ := j₁)
          (W₂ := W₂) (j₂ := j₂) hηi hp₁ hκ.le hδ hprod₁ l (x := σ) ⟨hσ1, h0⟩
        refine .inl ⟨_, mem_iUnion.2 ⟨y, σ', interior_subset hy, rfl⟩, ?_⟩
        simpa using hev.eq_of_nhds.symm
      · obtain ⟨r, e, hr⟩ := hp₂.exists_end_centre l
        refine .inr ⟨_, endGerm_mem_coreLines b₂ a₂ r e, ?_⟩
        show _ = bicollar W₁ W₂ j₁ j₂ (κ * (((0 : ℝ), (0 : ℝ)) : ℝ × ℝ).1, P.cable l 0)
        rw [hr, hg.bicollar_of_nonneg (by simp)]
        simp
      · obtain ⟨y, σ', v, w, hy, -, hev⟩ := IsGluing.exists_piece_of_strip_pos hηi hp₂ hδ hprod₂ l
          (x := σ) ⟨h0, hσ2⟩
        refine .inr ⟨_, mem_iUnion.2 ⟨y, σ', interior_subset hy, rfl⟩, ?_⟩
        show _ = bicollar W₁ W₂ j₁ j₂ (κ * σ, P.cable l 0)
        rw [hg.bicollar_of_nonneg (mul_nonneg hκ.le h0.le)]
        exact congrArg j₂ (by simpa [productEnd] using hev.eq_of_nhds.symm)
  · rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> obtain ⟨y, σ, hσ, rfl⟩ := mem_iUnion.1 hv
    exacts [mem_iUnion.2 ⟨.inl (.inl y), σ, hσ, rfl⟩, mem_iUnion.2 ⟨.inl (.inr y), σ, hσ, rfl⟩]

variable {M R : ClosedOrientedManifold 2} {N : BordismB S.surface R} {ι : Type*} {s : Finset ι}
  {K : ι → Set N.carrier} {m n : ℕ} {D : ι → PlanarMatching m (n + 2)} {c : ι → ℕ}
  {i : Fin (n + 1)} (B : TurnbackBox P N i₀ k k' s K D c i)
  {W₁ : BordismB M S.surface} {X : BordismB M R} {j₁ : W₁.carrier → X.carrier}
  {j₂ : N.carrier → X.carrier} {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier}
  {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier} {δs : ℝ} {φ : Space → X.carrier}

namespace TurnbackBox

include B

/-- The bands of a box test and of a filling with an arc turning back in the window meet the
conditions for a field across the glued bands. -/
theorem seamFieldData (hk : (k : ℕ) + 1 = k') {Q : ℝ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (hch : IsSeamChart j₁ j₂ B.χ B.ψ B.u B.v φ Q h₀)
    (hφl : IsLocalDiffeomorph (𝓡 3) (𝓡∂ (2 + 1)) ∞ φ)
    (hp₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₁.outCollar (Manifold.halfLineMk 0, P.cable i t)) b₁ a₁)
    (hprod₁ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (0, t) = W₁.outCollar (Manifold.halfLineMk 0, P.cable i t)) →
      ∀ σ ∈ Icc (0 : ℝ) δs, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (σ, t) = productEnd W₁.outCollar (P.cable i) B.κ (σ, t))
    (hδs : 0 < δs) (hs₂ : δs < B.δ₂) (hs₄ : δs < 1 / 4) (hsd : B.κ * δs < B.depth)
    (hs1 : B.κ * δs < 1) {ρ : ℝ} (hsρ : B.κ * δs < ρ)
    (flat₁ : ∀ y, (∀ σ ∈ interior (coreDom y), ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ),
        j₁ (Sum.elim b₁ a₁ y q) ∈ φ '' {z | z 2 = 0}) ∨
      ∀ σ ∈ interior (coreDom y), j₁ (Sum.elim b₁ a₁ y (σ, 0)) ∉ range φ)
    (hsurj : ∀ t ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1), ∀ σ, 1 ≤ σ → σ ≤ 2 + ρ →
      ∃ y, Q (B.α * t + B.β) y = σ)
    (hinR : ∀ q ∈ bandSet b₁ ∪ arcSet a₁, j₁ q ∈ range φ →
      ∃ p : ℝ × ℝ, p.2 ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) ∧
        W₁.outCollar (Manifold.halfLineMk p.1, P.interval i₀ p.2) = q)
    {j : ι} (hj : j ∈ s) :
    SeamFieldData j₁ j₂ P.cable b₁ a₁ (B.b j) (B.a j) B.κ δs φ (P.IsCapped i₀ k k') B.Z B.ε := by
  have hg := hch.gluing
  have hηi : ∀ l l', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      P.cable l t = P.cable l' t' → l = l' ∧ t = t' := fun _ _ _ ht _ ht' =>
    BandedPoints.cable_eq_cable ht ht'
  have hprod₂ : ∀ r e l, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (B.a j r) e (0, t) =
      N.inCollar (Manifold.halfLineMk 0, P.cable l (-t))) →
      ∀ σ ∈ Icc (0 : ℝ) δs, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (B.a j r) e (σ, t) =
        productEnd N.inCollar (fun t => P.cable l (-t)) B.κ (σ, t) :=
    fun r e l h σ hσ => B.product j hj r e l h σ ⟨hσ.1, hσ.2.trans hs₂.le⟩
  have hflatwin : ∀ t σ, t ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) → -δs < σ → σ < δs →
      bicollar W₁ N j₁ j₂ (B.κ * σ, B.χ !₂[B.α * t + B.β, 0]) ∈ φ '' {z | z 2 = 0} := by
    intro t σ ht hσ1 hσ2
    have hκσ : B.κ * σ < B.κ * δs := mul_lt_mul_of_pos_left hσ2 B.κ_pos
    have hκσ' : B.κ * -δs < B.κ * σ := mul_lt_mul_of_pos_left hσ1 B.κ_pos
    obtain ⟨hu, hv⟩ := (B.line t ht).2
    rcases le_or_gt 0 σ with h0 | h0
    · have hnn := mul_nonneg B.κ_pos.le h0
      obtain ⟨y, hy⟩ := hsurj t ht (2 - B.κ * σ) (by linarith) (by linarith)
      refine ⟨flatPt (B.α * t + B.β, y), (IsSeamChart.flatPt_apply _).2.2, ?_⟩
      rw [hg.bicollar_of_nonneg hnn, hch.low_flat (w := (B.α * t + B.β, y)) (by linarith), hy]
      obtain ⟨e0, e1, e2⟩ := IsSeamChart.flatPt_apply (B.α * t + B.β, 2 - B.κ * σ)
      rw [B.window _ (by rw [e0]; exact hu) (by rw [e0]; exact hv)
        (by rw [e1]; linarith) (by rw [e1]; linarith), e0, e1, e2]
      simp
    · have hneg := mul_neg_of_pos_of_neg B.κ_pos h0
      obtain ⟨y, hy⟩ := hsurj t ht (2 - B.κ * σ) (by linarith) (by linarith)
      refine ⟨flatPt (B.α * t + B.β, y), (IsSeamChart.flatPt_apply _).2.2, ?_⟩
      rw [IsGluing.bicollar_of_nonpos hneg.le, hch.high_flat (w := (B.α * t + B.β, y))
        (by linarith), hy]
      simp [sub_eq_add_neg]
  refine
    { gluing := hg
      smooth_ends := P.contMDiffOn_cable
      immersed_ends := P.mfderivWithin_cable_ne_zero
      ends_injective := hηi
      param₁ := hp₁
      param₂ := B.param j hj
      speed_pos := B.κ_pos
      depth_mem := ⟨hδs, hs₄.le⟩
      product₁ := hprod₁
      product₂ := hprod₂
      chart := hφl
      chart_injective := hch.injective
      field := B.field j hj
      field_vertical := ?_
      sign_sq := B.sign_sq
      field_side := fun l hl σ hσ => B.field_side l hl σ ⟨hσ.1, hσ.2.trans hs₂⟩
      flat₁ := ?_
      flat_strip := ?_
      miss_strip := ?_ }
  · intro y σ hσ z hz
    rcases hch.cases_second hz.symm with ⟨hQ, hq⟩ | ⟨-, -, -, hq⟩
    · have hm : Sum.elim (B.b j) (B.a j) y (σ, 0) ∈ B.ψ '' {q | q 1 < 2} :=
        ⟨_, by simpa using hQ, hq.symm⟩
      obtain ⟨w, ⟨hw, hw2⟩, hwq⟩ := (B.flat j hj).subset
        ⟨mem_iUnion.2 ⟨y, σ, interior_subset hσ, rfl⟩, hm⟩
      obtain ⟨e0, e1, e2⟩ := IsSeamChart.flatPt_apply w
      have e := B.injOn (show flatPt w 1 ≤ 2 by rw [e1]; exact hw2.le)
        (show (!₂[z 0, Q (z 0) (z 1), h₀ (z 2)] : Space) 1 ≤ 2 by simpa using hQ.le)
        (hwq.trans hq)
      have a0 : w.1 = z 0 := by simpa [e0] using congrArg (fun p : Space => p 0) e
      have a1 : w.2 = Q (z 0) (z 1) := by simpa [e1] using congrArg (fun p : Space => p 1) e
      have a2 : 0 = h₀ (z 2) := by simpa [e2] using congrArg (fun p : Space => p 2) e
      rw [hch.eq_flatPt a2.symm, hch.mfderiv_vertical B.contMDiffOn (w := (z 0, z 1)) hQ]
      dsimp only at hwq ⊢
      rw [← a1, ← a0, ← hwq]
      exact congrArg _ (B.field_vertical j hj w hw hw2).symm
    · have hb : Sum.elim (B.b j) (B.a j) y (σ, 0) ∈
          (𝓡∂ (2 + 1)).boundary N.carrier := by
        rw [N.boundary_eq, hq]
        exact Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩
      exact absurd hb (((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
        ((B.param j hj).piece_smooth y hσ).2.2)
  · exact flat₁
  · intro l hl σ hσ
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds (show ((σ, 0) : ℝ × ℝ) ∈
      Ioo (-δs) δs ×ˢ Ioo (-1 : ℝ) 1 from ⟨hσ, by norm_num⟩)] with q hq
    obtain ⟨t, ht, het⟩ : ∃ t ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1), P.cable l q.2 = P.interval i₀ t := by
      have hk0 : (k : ℝ) + 1 = (k' : ℝ) := by exact_mod_cast hk
      have hn : (0 : ℝ) < P.colour i₀ := by exact_mod_cast k.pos
      obtain ⟨hq1, hq2⟩ := hq.2
      rcases hl with rfl | rfl <;> refine ⟨_, ?_, P.cable_finSigma _ _⟩ <;>
        simp only [cableStrand, cableCentre, ← hk0, mem_Icc] <;>
        constructor <;> field_simp <;> linarith
    show bicollar _ _ j₁ j₂ (B.κ * q.1, P.cable l q.2) ∈ _
    rw [het, ← (B.line t ht).1]
    exact hflatwin t q.1 ht hq.1.1 hq.1.2
  · intro l hl σ hσ hr
    have hκσ : B.κ * σ < B.κ * δs := mul_lt_mul_of_pos_left hσ.2 B.κ_pos
    rcases lt_or_ge 0 σ with h0 | h0
    · obtain ⟨z, hz⟩ := hr
      have hz' : φ z = j₂ (productEnd N.inCollar (P.cable l) B.κ (σ, 0)) :=
        hz.trans (hg.bicollar_of_nonneg (mul_nonneg B.κ_pos.le h0.le) _)
      rcases hch.cases_second hz'.symm with ⟨hQ, hq⟩ | ⟨-, -, -, hq⟩
      · exact B.miss l hl σ ⟨h0, hσ.2.trans hs₂⟩ ⟨_, by simpa using hQ, hq.symm⟩
      · have e := congrArg Manifold.halfLineCoord (Prod.ext_iff.1
          (N.injective_inCollar hq)).1
        rw [Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg B.κ_pos.le h0.le),
          Manifold.halfLineCoord_mk_of_nonneg le_rfl] at e
        exact (mul_pos B.κ_pos h0).ne' e
    · have hz : j₁ (productEnd W₁.outCollar (P.cable l) B.κ (-σ, 0)) ∈ range φ := by
        obtain ⟨z, hz⟩ := hr
        refine ⟨z, hz.trans ((IsGluing.bicollar_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos B.κ_pos.le h0) _).trans ?_)⟩
        simp [productEnd]
      obtain ⟨r', e', hr'⟩ := hp₁.exists_end_centre l
      obtain ⟨l', hl'⟩ := hp₁.exists_end_eq r' e'
      obtain rfl : l' = l := (hηi l' l 0 (by norm_num) 0 (by norm_num) (Prod.ext_iff.1
        (W₁.injective_outCollar ((hl' 0 (by norm_num)).symm.trans hr'))).2).1
      have hp := hprod₁ r' e' l' hl' (-σ) ⟨by linarith, by linarith [hσ.1]⟩ 0 (by norm_num)
      have hmem : productEnd W₁.outCollar (P.cable l') B.κ (-σ, 0) ∈ (bandSet b₁ ∪ arcSet a₁) := by
        rw [← hp]
        refine .inr ⟨r', ?_⟩
        cases e'
        · exact ⟨-σ, 0, by linarith, by linarith [hσ.1, hs₄], by norm_num, by simp [endGerm]⟩
        · exact ⟨1 + σ, 0, by linarith [hσ.1, hs₄], by linarith, by norm_num, by
            simp [endGerm]⟩
      obtain ⟨q, hq2, hq⟩ := hinR _ hmem hz
      exact hl (P.isCapped_of_interval_eq hk hq2
        (Prod.ext_iff.1 (W₁.injective_outCollar hq)).2)

/-- **The glued bands and their field.**  With the bands of every test of the box the bands of
the filling glue to bands of one field, vertical in the coordinates across the seam. -/
theorem exists_bands (hg : IsGluing W₁ N X j₁ j₂) (hφi : Injective φ)
    (hp₁ : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₁.outCollar (Manifold.halfLineMk 0, P.cable i t)) b₁ a₁)
    (hdata : ∀ j ∈ s, SeamFieldData j₁ j₂ P.cable b₁ a₁ (B.b j) (B.a j) B.κ δs φ
      (P.IsCapped i₀ k k') B.Z B.ε) :
    ∃ W' : X.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
      (∀ z, W' (φ z) = mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toOtherDiffeomorph (φ z)
        (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) φ z vertical)) ∧
      ∀ j, ∃ (nn : ℕ) (c' : Fin nn → ℝ × ℝ → X.carrier), IsBandFamily (𝓡∂ (2 + 1)) c' ∧
        (j ∈ s → bandSet c' = j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ j₂ '' K j ∧
          IsTransverseField (M := X.toOther.carrier) (Canon.collarModel 2) c' W' ∧
          coreSet c' = j₁ '' coreLines b₁ a₁ ∪ j₂ '' coreLines (B.b j) (B.a j)) := by
  obtain ⟨W, hWφ, hWfield⟩ := SeamFieldData.exists_field (j₁ := j₁) (j₂ := j₂) (η := P.cable)
    (b₁ := b₁) (a₁ := a₁) (κ := B.κ) (δ := δs) (win := P.IsCapped i₀ k k') (Z := B.Z) (ε := B.ε)
    (φ := φ) hφi
  refine ⟨fun x => mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toOtherDiffeomorph
    (X.toOtherDiffeomorph.symm x) (W (X.toOtherDiffeomorph.symm x)), fun z => ?_, fun j => ?_⟩
  · show mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) X.toOtherDiffeomorph (φ z) (W (φ z)) = _
    rw [hWφ]
  · by_cases hj : j ∈ s
    swap
    · exact ⟨0, Fin.elim0, ⟨fun l => l.elim0, fun l => l.elim0, fun l => l.elim0, fun l => l.elim0,
        fun l => l.elim0⟩, fun h => absurd h hj⟩
    have h := hdata j hj
    obtain ⟨nn, mm, c', a', hpu, hset, hrun, -⟩ := hg.exists_relLinkParam_union
      P.contMDiffOn_cable h.ends_injective (F₁ := Fin.elim0) (fun l => l.elim0) (F₂ := Fin.elim0)
      (fun l => l.elim0) (param_reindex hp₁) (param_reindex (B.param j hj)) B.κ_pos
      h.depth_mem.1 h.depth_mem.2
      h.product₁ h.depth_mem.1 h.product₂
    obtain rfl : mm = 0 := by
      rcases mm with _ | mm
      · rfl
      · obtain ⟨l, -⟩ := hpu.2.2.2.2.2.2.2.1 0
        exact l.elim0
    rw [min_self] at hrun
    have hrun' : RunsAlong (fun _ => univ) c'
        (Sum.elim (Sum.elim (coreDom (n := n₁) (m := m₁))
            (coreDom (n := B.nb j) (m := B.nm j)))
          fun _ : Fin P.strandCount => Ioo (-δs) δs)
        (Sum.elim (Sum.elim (fun y q => j₁ (Sum.elim b₁ a₁ y q))
            fun y q => j₂ (Sum.elim (B.b j) (B.a j) y q))
          fun l => _root_.Skein.seamStrip
            (bicollar W₁ N j₁ j₂) (P.cable l) B.κ) := by
      refine ⟨fun x σ hσ => hrun.1 (.inl x) σ hσ, fun y σ hσ => ?_⟩
      obtain ⟨x, σ', hσ', hx⟩ := hrun.2 y σ hσ
      rcases x with x | x
      exacts [⟨x, σ', trivial, hx⟩, x.elim0]
    refine ⟨nn, c', hpu.1, fun _ => ⟨?_, ?_, coreSet_glued hg hp₁ (B.param j hj) B.κ_pos
      (h.depth_mem.2.trans (by norm_num)) h.product₁ h.product₂ hrun'⟩⟩
    · have ha : arcSet a' = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨l, _⟩ => l.elim0
      rw [ha, union_empty, ← B.set_eq j hj] at hset
      exact hset
    · refine isTransverseField_of_runsAlong (M := X.toOther.carrier)
        (I := Canon.collarModel 2) (dr := _) (r := fun y q =>
          X.toOtherDiffeomorph (Sum.elim (Sum.elim (fun y q => j₁ (Sum.elim b₁ a₁ y q))
            fun y q => j₂ (Sum.elim (B.b j) (B.a j) y q))
          (fun l => _root_.Skein.seamStrip
            (bicollar W₁ N j₁ j₂) (P.cable l) B.κ) y q)) hrun' ?_
      intro y σ hσ
      have hf : Canon.Skein.BoxAlgebra.IsFieldAlong (𝓡∂ (2 + 1))
          (Sum.elim (Sum.elim (fun y q => j₁ (Sum.elim b₁ a₁ y q))
            fun y q => j₂ (Sum.elim (B.b j) (B.a j) y q))
          (fun l => _root_.Skein.seamStrip
            (bicollar W₁ N j₁ j₂) (P.cable l) B.κ) y) σ W := by
        rcases y with (y | y) | l
        exacts [hWfield h (.inl y) σ hσ, hWfield h (.inr (.inl y)) σ hσ,
          hWfield h (.inr (.inr l)) σ hσ]
      refine hf.map X.toOtherDiffeomorph.contMDiff
        (X.toOtherDiffeomorph.mfderivToContinuousLinearEquiv (by simp) _).injective ?_
      refine .of_forall fun q => ?_
      rw [Diffeomorph.symm_apply_apply]

end TurnbackBox

end WRT

end
