/-
The planar picture of test tangles glued with a turnback.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SeamStrips
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackBox
import Canon.Bridge.Proofs.GilmerMasbaum.TurnbackSeam

/-!
# The planar picture at a turnback

In coordinates of space across the seam at two neighbouring strands, the middle lines of a test
tangle of a box, glued to an arc which turns back between the two strands in their plane, are the
flat tangle of the box stacked with the cap and straight tails.

## Main results

* `WRT.TurnbackBox.exists_picture`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace WRT

open BordismB
open Canon (PlanarMatching)
open Canon.PlanarMatching (capAt)
open Canon.Skein.BoxAlgebra (flatPt besideCap unsqueeze axisAffine_flatPt exists_cappedTangle
  continuous_flatPt planeProj_flatPt)
open Canon.Skein.BoxAlgebra.TailEnds (stripTails)
open Canon.Skein.LineKink (Space)
open Canon.Skein (IsPlanarTangle axisAffine)
open _root_.Skein (coreLines cableStrand cableCentre endGerm)
open _root_.Skein.KRel (coreDom)

/-- The end of a rectangle is on its middle line. -/
theorem endGerm_mem_coreLines {W : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → W)
    (a : Fin m → ℝ × ℝ → W) (j : Fin m) (e : Bool) : endGerm (a j) e (0, 0) ∈ coreLines b a := by
  refine mem_iUnion.2 ⟨Sum.inr j, ?_⟩
  cases e
  · exact ⟨0, by simp [coreDom], by simp [endGerm]⟩
  · exact ⟨1, by simp [coreDom], by simp [endGerm]⟩

variable {S : ExtendedSurface} {P : BandedPoints S} {R R' : ClosedOrientedManifold 2}
  {N : BordismB S.surface R} {i₀ : Fin P.count} {k k' : Fin (P.colour i₀)}
  {ι : Type*} {s : Finset ι} {K : ι → Set N.carrier} {m n : ℕ}
  {D : ι → PlanarMatching m (n + 2)} {c : ι → ℕ} {i : Fin (n + 1)}
  (B : TurnbackBox P N i₀ k k' s K D c i)

namespace TurnbackBox

include B

/-- The two neighbouring ends are the centres of the two strands in the window. -/
theorem end_eq (hk : (k : ℕ) + 1 = k') {r : ℝ} (hr : r = B.x i.castSucc ∨ r = B.x i.succ) :
    r ∈ Ioo B.u B.v ∧ ∃ l, P.IsCapped i₀ k k' l ∧ B.χ !₂[r, 0] = P.cable l 0 := by
  have h := B.window_ends.subset (show r ∈ ({B.x i.castSucc, B.x i.succ} : Set ℝ) from hr)
  obtain ⟨hc, hc'⟩ := P.cableCentre_mem hk
  rcases h with rfl | rfl
  · refine ⟨(B.line _ hc).2, _, .inl rfl, ?_⟩
    rw [(B.line _ hc).1, P.cable_finSigma]
    simp [cableStrand]
  · refine ⟨(B.line _ hc').2, _, .inr rfl, ?_⟩
    rw [(B.line _ hc').1, P.cable_finSigma]
    simp [cableStrand]

/-- The centre of a capped strand is one of the two neighbouring ends in the window. -/
theorem end_of_capped (hk : (k : ℕ) + 1 = k') {l : Fin P.strandCount}
    (hl : P.IsCapped i₀ k k' l) {z : EuclideanSpace ℝ (Fin 2)} (hz : B.χ z = P.cable l 0) :
    z 1 = 0 ∧ (z 0 = B.x i.castSucc ∨ z 0 = B.x i.succ) := by
  obtain ⟨hc, hc'⟩ := P.cableCentre_mem hk
  obtain ⟨q, hq, hqe, hqm⟩ : ∃ q, q ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) ∧
      P.cable l 0 = P.interval i₀ q ∧
      B.α * q + B.β ∈ ({B.x i.castSucc, B.x i.succ} : Set ℝ) := by
    rcases hl with rfl | rfl
    · exact ⟨_, hc, by rw [P.cable_finSigma]; simp [cableStrand],
        B.window_ends.superset (.inl rfl)⟩
    · exact ⟨_, hc', by rw [P.cable_finSigma]; simp [cableStrand],
        B.window_ends.superset (.inr rfl)⟩
  have e : z = !₂[B.α * q + B.β, 0] :=
    B.chart_injective (hz.trans (hqe.trans (B.line q hq).1.symm))
  subst e
  exact ⟨by simp, by simpa using hqm⟩

/-- **The planar picture.**  In coordinates across the seam, where the first link has a compact
connected arc `C` over the window which joins the two strands and no other middle line, the
middle lines are flat tangles of the stacks with the cap, with straight tails. -/
theorem exists_picture (hk : (k : ℕ) + 1 = k') {W₁ : BordismB R' S.surface} {X : BordismB R' R}
    {j₁ : W₁.carrier → X.carrier} {j₂ : N.carrier → X.carrier} {φ : Space → X.carrier}
    {Q : ℝ → ℝ → ℝ} {h₀ : ℝ → ℝ}
    (hch : IsSeamChart j₁ j₂ B.χ B.ψ B.u B.v φ Q h₀) (hemb : Topology.IsEmbedding φ)
    (hsurj : ∀ r, (r = B.x i.castSucc ∨ r = B.x i.succ) → ∃ y, Q r y = 2)
    (hoff : ∀ r, r ∉ Ioo B.u B.v → ∀ y, Q r y < 2)
    {c₁ C : Set W₁.carrier} (hCc : IsCompact C) (hCp : IsPreconnected C) (hC₁ : C ⊆ c₁)
    (hC₂ : ∀ q ∈ c₁, j₁ q ∈ range φ → q ∈ C)
    (hCflat : ∀ q ∈ C, ∃ w : ℝ × ℝ, w.1 ∈ Ioo B.u B.v ∧ φ (flatPt w) = j₁ q)
    (hCe : ∀ l, P.IsCapped i₀ k k' l →
      W₁.outCollar (Manifold.halfLineMk 0, P.cable l 0) ∈ C) :
    ∃ (Y : ℝ) (T' : ι → Set (ℝ × ℝ)), 1 < Y ∧
      (∀ j ∈ s, IsPlanarTangle B.x₀ (besideCap B.x i) (-1) 1 (T' j) ((D j).comp (capAt i))
        (c j + 0 + PlanarMatching.loopCount (D j) (capAt i))) ∧
      (∀ j ∈ s, ∀ w ∈ T' j, |w.1| < 1) ∧
      ∀ j ∈ s, (j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j)) ∩ range φ =
        (φ ∘ axisAffine ![1, (Y + 1) / 2, 1] !₂[0, (Y - 1) / 2, 0] ∘ flatPt) ''
          (T' j ∪ stripTails B.x₀ (besideCap B.x i)) := by
  classical
  have hu₁ : ∀ r : ℝ, r ∈ Ioo B.u B.v → |r| < 1 := fun r hr => abs_lt.2
    ⟨B.neg_one_le_u.trans_lt hr.1, hr.2.trans_le B.v_le_one⟩
  obtain ⟨y₀, hy₀⟩ := hsurj _ (.inl rfl)
  obtain ⟨y₁, hy₁⟩ := hsurj _ (.inr rfl)
  have hy1 : ∀ {r y : ℝ}, Q r y = 2 → 1 < y := fun {r y} he => not_le.1 fun hy => by
    rw [hch.stretch_eq r y hy] at he
    linarith
  -- the cap
  let g : ℝ × ℝ → X.carrier := fun w => φ (flatPt w)
  have hg : Topology.IsEmbedding g := hemb.comp (Function.LeftInverse.isEmbedding
    (f := fun q : Space => (q 0, q 1)) planeProj_flatPt (by fun_prop) continuous_flatPt)
  let K' : Set (ℝ × ℝ) := g ⁻¹' (j₁ '' C)
  have hgK : g '' K' = j₁ '' C := image_preimage_eq_of_subset fun x ⟨q, hq, he⟩ =>
    let ⟨w, _, hw⟩ := hCflat q hq
    ⟨w, hw.trans he⟩
  have hK'c : IsCompact K' := hg.isCompact_iff.2 (hgK ▸ hCc.image hch.gluing.contMDiff_left.continuous)
  have hK'p : IsPreconnected K' := hg.isInducing.isPreconnected_image.1
    (hgK ▸ hCp.image j₁ hch.gluing.contMDiff_left.continuous.continuousOn)
  have hK'lev : ∀ w ∈ K', 2 ≤ Q w.1 w.2 ∧ w.1 ∈ Ioo B.u B.v := by
    rintro w ⟨q, hq, he⟩
    obtain ⟨e0, e1, -⟩ := IsSeamChart.flatPt_apply w
    have h2 := hch.two_le_of_first (z := flatPt w) he
    rw [e0, e1] at h2
    obtain ⟨w', hw', hwe⟩ := hCflat q hq
    obtain rfl : w' = w := hg.injective (hwe.trans he)
    exact ⟨h2, hw'⟩
  have hend : ∀ r y, (r = B.x i.castSucc ∨ r = B.x i.succ) → Q r y = 2 → (r, y) ∈ K' := by
    intro r y hr hy
    obtain ⟨-, l, hl, hlc⟩ := B.end_eq hk hr
    refine ⟨_, hCe l hl, ?_⟩
    show _ = φ (flatPt (r, y))
    rw [hch.high_flat (w := (r, y)) hy.ge, hy, sub_self, hlc]
  let Kc : Set (ℝ × ℝ) :=
    {B.x i.castSucc} ×ˢ Icc 1 y₀ ∪ K' ∪ {B.x i.succ} ×ˢ Icc 1 y₁
  have hKcc : IsCompact Kc := ((isCompact_singleton.prod isCompact_Icc).union hK'c).union
    (isCompact_singleton.prod isCompact_Icc)
  have hKcp : IsPreconnected Kc :=
    IsPreconnected.union (B.x i.succ, y₁) (Or.inr (hend _ _ (.inr rfl) hy₁))
      ⟨rfl, (hy1 hy₁).le, le_rfl⟩
      (IsPreconnected.union (B.x i.castSucc, y₀) ⟨rfl, (hy1 hy₀).le, le_rfl⟩
        (hend _ _ (.inl rfl) hy₀) (isPreconnected_singleton.prod isPreconnected_Icc) hK'p)
      (isPreconnected_singleton.prod isPreconnected_Icc)
  obtain ⟨Y₀, hY₀⟩ := (hKcc.image continuous_snd).bddAbove
  have hKw : ∀ w ∈ Kc, w.1 ∈ Ioo B.u B.v := by
    rintro w ((⟨hw, -⟩ | hw) | ⟨hw, -⟩)
    exacts [(B.end_eq hk (.inl hw)).1, (hK'lev w hw).2, (B.end_eq hk (.inr hw)).1]
  have hlev : ∀ w ∈ Kc, w.2 ∈ Ico 1 (max Y₀ 1 + 1) ∧
      (w.2 = 1 → w.1 = B.x i.castSucc ∨ w.1 = B.x i.succ) := by
    intro w hw
    have hY : w.2 < max Y₀ 1 + 1 := (hY₀ ⟨w, hw, rfl⟩).trans_lt
      ((le_max_left _ _).trans_lt (lt_add_one _))
    rcases hw with (⟨hw, hw'⟩ | hw) | ⟨hw, hw'⟩
    · exact ⟨⟨hw'.1, hY⟩, fun _ => .inl hw⟩
    · have h1 : 1 < w.2 := not_le.1 fun h1 => by
        have := (hK'lev w hw).1
        rw [hch.stretch_eq _ _ h1] at this
        linarith
      exact ⟨⟨h1.le, hY⟩, fun h => absurd h h1.ne'⟩
    · exact ⟨⟨hw'.1, hY⟩, fun _ => .inr hw⟩
  have hY1 : (1 : ℝ) < max Y₀ 1 + 1 := (le_max_right _ _).trans_lt (lt_add_one _)
  choose! T' hT' hT'x hT'mem using fun j (hj : j ∈ s) =>
    exists_cappedTangle B.x_injective hKcc hKcp (.inl (.inl ⟨rfl, le_rfl, (hy1 hy₀).le⟩))
      (.inr ⟨rfl, le_rfl, (hy1 hy₁).le⟩) hY1 hlev (fun l w hw he => B.outside l (he ▸ hKw w hw))
      (B.tangle j hj)
  refine ⟨_, T', hY1, hT', fun j hj w hw => ?_, fun j hj => ?_⟩
  · rcases hT'x j hj w hw with ⟨z, hz, e⟩ | ⟨z, hz, e⟩ | ⟨l, e⟩
    exacts [e ▸ B.abs_fst_lt j hj z hz, e ▸ hu₁ _ (hKw z hz), e ▸ B.abs_x _]
  -- the middle lines in the coordinates
  have key : (j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j)) ∩ range φ =
      g '' (B.T j ∪ Kc ∪ stripTails B.x₀ (besideCap B.x i)) := by
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩, hr⟩
      · obtain ⟨w, -, hw⟩ := hCflat q (hC₂ q hq hr)
        exact ⟨w, .inl (.inr (.inl (.inr ⟨q, hC₂ q hq hr, hw.symm⟩))), hw⟩
      obtain ⟨z, hz⟩ := hr
      have hfl : h₀ (z 2) = 0 ∧
          (z 0, z 1) ∈ B.T j ∪ Kc ∪ stripTails B.x₀ (besideCap B.x i) := by
        rcases hch.cases_second hz.symm with ⟨hQ, hq'⟩ | ⟨hQ, hzu, hzv, hq'⟩
        · have hm : q ∈ B.ψ '' {q | q 1 < 2} :=
            ⟨_, by simpa using hQ, hq'.symm⟩
          obtain ⟨w, ⟨hw, hw2⟩, hwq⟩ := (B.flat j hj).subset ⟨hq, hm⟩
          have hw2' : flatPt w 1 ≤ 2 := (IsSeamChart.flatPt_apply w).2.1.le.trans hw2.le
          have e := B.injOn hw2' (by simpa using hQ.le) (hwq.trans hq')
          obtain ⟨e0, e1, e2⟩ := IsSeamChart.flatPt_apply w
          have a0 : w.1 = z 0 := by simpa [e0] using congrArg (fun p : Space => p 0) e
          have a1 : w.2 = Q (z 0) (z 1) := by simpa [e1] using congrArg (fun p : Space => p 1) e
          have a2 : 0 = h₀ (z 2) := by simpa [e2] using congrArg (fun p : Space => p 2) e
          refine ⟨a2.symm, ?_⟩
          rcases hw with hw | ⟨hwl, l, hl⟩ | ⟨hwl, l, hl⟩
          · have hQ1 : Q (z 0) (z 1) ≤ 1 := by
              obtain ⟨Kp, O, hT, hK, hO, -⟩ := (B.tangle j hj).exists_pieces
              rw [← a1]
              rw [hT] at hw
              rcases hw with hw | hw <;> obtain ⟨o, ho⟩ := mem_iUnion.1 hw
              exacts [((hK o).2.2.2.2 w ho).1.2, ((hO o).2.2 w ho).2.le]
            rw [hch.stretch_eq _ _ (hch.le_one_iff.1 hQ1)] at a1
            exact .inl (.inl (by rw [← a0, ← a1]; exact hw))
          · rw [a1] at hwl
            rw [hch.stretch_eq _ _ (hch.le_one_iff.1 (hwl.trans (by norm_num)))] at hwl
            exact .inr (.inl ⟨hwl, l, a0 ▸ hl⟩)
          · rw [a1] at hwl
            have hz1 : 1 ≤ z 1 := not_lt.1 fun hlt => by
              rw [hch.stretch_eq _ _ hlt.le] at hwl
              linarith
            obtain ⟨v, rfl⟩ := (PlanarMatching.skipEquiv i).surjective l
            rcases v with e' | l
            · refine .inl (.inr ?_)
              have hle : ∀ {r y : ℝ}, z 0 = r → Q r y = 2 → z 1 ≤ y := fun {r y} hr hy =>
                ((hch.stretch_mono r).lt_iff_lt.1 (by rw [hy]; exact hr ▸ hQ)).le
              have hs : PlanarMatching.skipEquiv i (Sum.inl 0) = i.castSucc ∧
                  PlanarMatching.skipEquiv i (Sum.inl 1) = i.succ :=
                ⟨Fin.ext (by simp), Fin.ext (by simp)⟩
              fin_cases e'
              · have hr : z 0 = B.x i.castSucc :=
                  a0.symm.trans (hl.trans (congrArg B.x hs.1))
                exact .inl (.inl ⟨hr, hz1, hle hr hy₀⟩)
              · have hr : z 0 = B.x i.succ := a0.symm.trans (hl.trans (congrArg B.x hs.2))
                exact .inr ⟨hr, hz1, hle hr hy₁⟩
            · exact .inr (.inr ⟨hz1, l, a0 ▸ hl⟩)
        · -- on the seam
          obtain ⟨y, hy⟩ := mem_iUnion.1 hq
          obtain ⟨σ, hσ, hσq⟩ := hy
          have hb : q ∈ (𝓡∂ (2 + 1)).boundary N.carrier := by
            rw [N.boundary_eq, hq']
            exact Or.inl ⟨_, by simp [Manifold.halfLineMk], rfl⟩
          have hni : σ ∉ interior (coreDom y) := fun hin =>
            ((𝓡∂ (2 + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1
              ((congrArg (fun q => (𝓡∂ (2 + 1)).IsInteriorPoint q) hσq).mp
                (_root_.Skein.IsRelLinkParam.piece_smooth (B.param j hj) y hin).2.2) hb
          rcases y with y | y
          · exact absurd (by simp [coreDom]) hni
          have hσ01 : σ = 0 ∨ σ = 1 := by
            simp only [coreDom, Sum.elim_inr, interior_Icc, mem_Ioo, not_and_or, not_lt] at hni
            have hσ' : σ ∈ Icc (0 : ℝ) 1 := hσ
            rcases hni with h | h
            exacts [.inl (le_antisymm h hσ'.1), .inr (le_antisymm hσ'.2 h)]
          obtain ⟨e, he⟩ : ∃ e, endGerm (B.a j y) e (0, 0) = q := by
            rcases hσ01 with rfl | rfl
            exacts [⟨false, by simpa [endGerm] using hσq⟩, ⟨true, by simpa [endGerm] using hσq⟩]
          obtain ⟨l, hl⟩ := (B.param j hj).exists_end_eq y e
          have hc := ((hl 0 (by norm_num)).symm.trans he).trans hq'
          simp only [neg_zero] at hc
          have hc' := ((Prod.ext_iff.1 (N.injective_inCollar hc)).2).symm
          have hcap : P.IsCapped i₀ k k' l := by
            by_contra hn
            exact B.not_window hn _ hc' ⟨by simpa using hzu, by simpa using hzv⟩
          obtain ⟨h1, h0⟩ := B.end_of_capped hk hcap hc'
          refine ⟨by simpa using h1, .inl (.inr (.inl (.inr ?_)))⟩
          exact hend _ _ (by simpa using h0) hQ
      refine ⟨(z 0, z 1), hfl.2, ?_⟩
      show φ (flatPt (z 0, z 1)) = _
      rw [← hch.eq_flatPt hfl.1, hz]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, ⟨_, rfl⟩⟩
      have hlow : Q w.1 w.2 < 2 → (w.1, Q w.1 w.2) ∈ B.T j ∪ stripTails B.x₀ B.x →
          g w ∈ j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j) := fun hQ hm =>
        .inr ⟨_, ((B.flat j hj).superset ⟨_, ⟨hm, hQ⟩, rfl⟩).1, (hch.low_flat hQ.le).symm⟩
      have hbottom : w.2 ≤ 1 → w ∈ B.T j ∪ stripTails B.x₀ B.x →
          g w ∈ j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j) := fun h1 hm => by
        have hQ := hch.stretch_eq w.1 w.2 h1
        exact hlow (by rw [hQ]; linarith) (by rw [hQ]; exact hm)
      have htail : ∀ l, w.1 = B.x l → 1 ≤ w.2 → Q w.1 w.2 < 2 →
          g w ∈ j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j) := fun l hl h1 hQ => by
        refine hlow hQ (.inr (.inr ⟨?_, l, hl⟩))
        have := (hch.stretch_mono w.1).monotone h1
        rwa [hch.stretch_eq _ 1 le_rfl] at this
      have hseg : ∀ l y, (l = i.castSucc ∨ l = i.succ) → Q (B.x l) y = 2 →
          w ∈ ({B.x l} : Set ℝ) ×ˢ Icc 1 y →
            g w ∈ j₁ '' c₁ ∪ j₂ '' coreLines (B.b j) (B.a j) := by
        rintro l y hl hy ⟨hw1, hw2⟩
        rcases hw2.2.eq_or_lt with e | e
        · have hK : w ∈ K' := by
            have := hend (B.x l) y (hl.imp (congrArg B.x) (congrArg B.x)) hy
            rwa [show w = (B.x l, y) from Prod.ext hw1 e]
          obtain ⟨q, hq, hqe⟩ := hK
          exact .inl ⟨q, hC₁ hq, hqe⟩
        · refine htail l hw1 hw2.1 ?_
          rw [show w.1 = B.x l from hw1, ← hy]
          exact hch.stretch_mono _ e
      rcases hw with (hw | ((hw | hw) | hw)) | ⟨hw, l, hl⟩ | ⟨hw, l, hl⟩
      · refine hbottom ?_ (.inl hw)
        obtain ⟨Kp, O, hT, hK, hO, -⟩ := (B.tangle j hj).exists_pieces
        rw [hT] at hw
        rcases hw with hw | hw <;> obtain ⟨o, ho⟩ := mem_iUnion.1 hw
        exacts [((hK o).2.2.2.2 w ho).1.2, ((hO o).2.2 w ho).2.le]
      · exact hseg _ _ (.inl rfl) hy₀ hw
      · obtain ⟨q, hq, hqe⟩ := hw
        exact .inl ⟨q, hC₁ hq, hqe⟩
      · exact hseg _ _ (.inr rfl) hy₁ hw
      · exact hbottom (hw.trans (by norm_num)) (.inr (.inl ⟨hw, l, hl⟩))
      · exact htail _ hl hw (hoff _ (hl ▸ B.outside l) _)
  rw [key]
  ext x
  simp only [mem_image, comp_apply, axisAffine_flatPt]
  constructor
  · rintro ⟨w, hw, rfl⟩
    let p : ℝ × ℝ := (w.1, (2 * w.2 + 1 - (max Y₀ 1 + 1)) / (max Y₀ 1 + 1 + 1))
    have hp : (p.1, unsqueeze (max Y₀ 1 + 1) p.2) = w := by
      refine Prod.ext rfl ?_
      have : (max Y₀ 1 + 1 + 1) ≠ 0 := by positivity
      simp only [p, unsqueeze]
      field_simp
      ring
    exact ⟨p, (hT'mem j hj p).2 (by rw [hp]; exact hw), by rw [hp]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (hT'mem j hj p).1 hp, rfl⟩

end TurnbackBox

end WRT

end
