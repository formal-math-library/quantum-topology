/-
The stretches of tangencies at which two moving links reverse the two branches.
-/
import Canon.Bridge.Proofs.Lasagna.CableBraid.PairStretch.SecondMove
import Canon.Bridge.Proofs.Lasagna.CableBraid.Sweep.Resting
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.TangencyMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Circles

/-!
# Tangencies of two moving links

If two moving links with one shadow have the two branches of a tangency in opposite orders of
height, the two crossings that are born or die there are reversed: the pair is born or dies in a
pair stretch.

## Main definitions

* `LinkCobordism.HasContact`.

## Main results

* `LinkCobordism.exists_hasContact`.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open LinkHomology

namespace LinkHomology.ReidemeisterTwoData

/-- The reversed crossings after a second move with two reversed crossings. -/
theorem eq_switchedArc {D E : LinkDiagram} (M : ReidemeisterTwoData D E)
    {U : Finset (Fin D.numCrossings)} {U' : Finset (Fin E.numCrossings)}
    (hA : M.crossingA ∈ U') (hB : M.crossingB ∈ U') (hold : ∀ c, M.old c ∈ U' ↔ c ∈ U) :
    U' = M.switchedArc U := by
  ext z
  by_cases ha : z = M.crossingA
  · exact iff_of_true (ha ▸ hA) (by simp [switchedArc, ha])
  by_cases hb : z = M.crossingB
  · exact iff_of_true (hb ▸ hB) (by simp [switchedArc, hb])
  obtain ⟨c, rfl⟩ := M.exists_old_of_ne ha hb
  rw [M.old_mem_switchedArc, hold]

end LinkHomology.ReidemeisterTwoData

namespace LinkCobordism

variable {A B A' B' : Link}

/-- Drawings at two times between which a pair stretch bears a reversed pair of crossings with
different parities, and, if none is reversed after, one carries such a pair to its death. -/
def HasContact (T : LinkCobordism A B) (T' : LinkCobordism A' B') {F F' : CurveFamily}
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) (t t' : ℝ) :
    Prop :=
  ∃ (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (D E : LinkDiagram)
    (V : D.Drawing (F.link ht)) (W : E.Drawing (F.link ht')),
    (∀ hV : V.reversedCrossings (F'.link ht) e = ∅, ∀ odd : Fin D.numCrossings → Bool,
      ∃ x y, x ≠ y ∧ ∃ hW : W.reversedCrossings (F'.link ht') e = {x, y},
        ∃ odd' : Fin E.numCrossings → Bool, odd' x ≠ odd' y ∧
          HasPairStretch T T' t t' (V.reversedSwitching (he.shadow_eq _) hV)
            (W.reversedSwitching (he.shadow_eq _) hW) odd odd') ∧
    ∀ x y, ∀ hV : V.reversedCrossings (F'.link ht) e = {x, y},
      ∀ hW : W.reversedCrossings (F'.link ht') e = ∅, ∀ odd : Fin D.numCrossings → Bool,
        odd x ≠ odd y → ∀ odd' : Fin E.numCrossings → Bool,
          HasPairStretch T T' t t' (V.reversedSwitching (he.shadow_eq _) hV)
            (W.reversedSwitching (he.shadow_eq _) hW) odd odd'

variable {T : LinkCobordism A B} {T' : LinkCobordism A' B'} {F F' : CurveFamily}

/-- **A tangency of branches in opposite orders of height is a contact of a reversed pair.** -/
theorem exists_hasContact
    (hT : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ (F.link hτ))
    (hT' : ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, T'.IsSliceAt τ (F'.link hτ))
    {e : Fin F.numComponents ≃ Fin F'.numComponents} (he : F.IsShadowTwin F' e) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Ioo (0 : ℝ) 1) {a b : Fin F.numComponents × ℝ} (h : F.IsTangencyAt τ₀ a b)
    {ρ r : ℝ}
    (hw : F.IsWindowed τ₀ (fun k => cond k a b) (F.plane a.1 (τ₀, a.2)) ρ r)
    (hrest : F.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hrest' : F'.RestsOff τ₀ (openRoundDisc (F.plane a.1 (τ₀, a.2)) r))
    (hgen : ∀ᶠ τ in 𝓝[≠] τ₀, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric)
    (hrev : (F.height b.1 (τ₀, b.2) < F.height a.1 (τ₀, a.2) ∧
        F'.height (e a.1) (τ₀, a.2) < F'.height (e b.1) (τ₀, b.2)) ∨
      (F.height a.1 (τ₀, a.2) < F.height b.1 (τ₀, b.2) ∧
        F'.height (e b.1) (τ₀, b.2) < F'.height (e a.1) (τ₀, a.2)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t t', τ₀ - δ < t ∧ t < τ₀ ∧ τ₀ < t' ∧ t' < τ₀ + δ ∧ HasContact T T' he t t' := by
  set O := openRoundDisc (F.plane a.1 (τ₀, a.2)) r
  have hsub : O ⊆ roundDisc (F.plane a.1 (τ₀, a.2)) r :=
    subset_closure.trans (closure_openRoundDisc_subset _ _)
  have hI₀ := Ioo_subset_Icc_self hτ₀
  have hout : ∀ i, ∀ᶠ τ in 𝓝 τ₀, ∃ u, F.plane i (τ, u) ∉ closure O := fun i => by
    obtain ⟨u, hu⟩ := hw.out i
    exact (((F.contDiff_plane i).continuous.comp
      (continuous_id.prodMk continuous_const)).continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds (show F.plane i (τ₀, u) ∈ (closure _)ᶜ from
          fun hc => hu (closure_openRoundDisc_subset _ _ hc)))).mono fun τ hτ => ⟨u, hτ⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((isOpen_Ioo.eventually_mem hτ₀).and ((eventually_nhdsWithin_iff.1 hgen).and
      (hrest.and (hrest'.and ((hw.eventually_crossing h.immersed hI₀ he).and
        (eventually_all.2 hout))))))
  have hset : ∀ τ, τ₀ - min ε δ < τ → τ < τ₀ + min ε δ → _ := fun τ a₁ a₂ =>
    hball (y := τ) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_left ε δ])
  obtain ⟨s, s', hs, hs', D, E, V, W, h₁, h₂, h₃, h₄, hm⟩ :=
    h.exists_isDrawnOver hτ₀ (isOpen_openRoundDisc _ _)
      (by simpa [openRoundDisc] using sq_pos_of_pos hw.radius_pos)
      (fun p q hpq hx hc => hw.far p q hpq hx (closure_openRoundDisc_subset _ _ hc))
      ⟨ρ, hw.pos, hw.le_quarter, fun d hd hs' => hw.sep true false (by decide) (a.2 + d / 2)
          (b.2 - d / 2) (by simpa [abs_div] using by linarith)
          (by simpa [abs_div, abs_neg] using by linarith)
          ⟨hs'.1, hs'.2.imp fun k hk => by simp only at hk ⊢; linarith⟩,
        fun k d hd hc => by
          rcases eq_or_eq_neg_of_abs_eq hd with rfl | rfl
          · exact (hw.ends k).2 (closure_openRoundDisc_subset _ _ hc)
          · rw [← sub_eq_add_neg] at hc
            exact (hw.ends k).1 (closure_openRoundDisc_subset _ _ hc)⟩
      (fun i => let ⟨u, hu⟩ := hw.out i
        ⟨u, fun hc => hu (closure_openRoundDisc_subset _ _ hc)⟩)
      (hrest.eventually_image_eq hI₀) (min ε δ) (lt_min hε hδ)
  have hss : s ≤ s' := (h₂.trans h₃).le
  have hgood : ∀ τ, τ₀ - min ε δ < τ → τ < τ₀ + min ε δ → τ ∈ Icc (0 : ℝ) 1 := fun τ a₁ a₂ =>
    Ioo_subset_Icc_self (hset τ a₁ a₂).1
  obtain ⟨-, hgens, hags, hags', hcs, houts⟩ := hset s h₁ (by linarith)
  obtain ⟨-, hgens', hagu, hagu', hcu, -⟩ := hset s' (by linarith) h₄
  have hsubI : Icc s s' ⊆ Icc (0 : ℝ) 1 := fun τ hτ =>
    hgood τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)
  have hoff : ∀ τ ∈ Icc s s', F.AgreesOff O τ s ∧ F'.AgreesOff O τ s := fun τ hτ =>
    ⟨(hset τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)).2.2.1.trans hags.symm,
      (hset τ (h₁.trans_le hτ.1) (hτ.2.trans_lt h₄)).2.2.2.1.trans hags'.symm⟩
  have houts' : ∀ i, ∃ u, F'.plane i (s, u) ∉ closure O := fun i => by
    obtain ⟨u, hu⟩ := houts (e.symm i)
    exact ⟨u, by rwa [← e.apply_symm_apply i, he]⟩
  have hp := isLocalIsotopyPiece_of_agreesOff hT hss hsubI (fun τ hτ => (hoff τ hτ).1) houts
  have hp' := isLocalIsotopyPiece_of_agreesOff hT' hss hsubI (fun τ hτ => (hoff τ hτ).2) houts'
  have hag : F.AgreesOff O s s' ∧ F'.AgreesOff O s s' :=
    ⟨hags.trans hagu.symm, hags'.trans hagu'.symm⟩
  -- a crossing over the disc is reversed
  have hflip : ∀ {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {K : LinkDiagram} {X : K.Drawing (F.link hτ)}
      {c : Fin K.numCrossings}, (∃ i j : Bool,
        CurveFamily.IsNearParam ρ (X.strand (c, true)) (cond i a b) ∧
        CurveFamily.IsNearParam ρ (X.strand (c, false)) (cond j a b) ∧
        F.height (cond j a b).1 (τ₀, (cond j a b).2) <
          F.height (cond i a b).1 (τ₀, (cond i a b).2) ∧
        (c ∈ X.reversedCrossings (F'.link hτ) e ↔ F'.height (e (cond i a b).1)
          (τ₀, (cond i a b).2) < F'.height (e (cond j a b).1) (τ₀, (cond j a b).2))) →
      c ∈ X.reversedCrossings (F'.link hτ) e := by
    rintro τ hτ K X c ⟨i, j, -, -, hlt, hiff⟩
    refine hiff.2 ?_
    rcases hrev with ⟨h₁', h₂'⟩ | ⟨h₁', h₂'⟩ <;> cases i <;> cases j <;>
      first
        | exact absurd hlt (lt_irrefl _)
        | exact absurd hlt h₁'.not_gt
        | exact h₂'
  rcases hm with ⟨M, hM⟩ | ⟨M, hM⟩
  · -- a birth
    obtain ⟨u, hsu, hu⟩ := exists_between h₄
    obtain ⟨t', ht', W₁, hst', htu', hW₁, hr₁, hr₁'⟩ := exists_flank_after hT hT' he hsu
      (fun τ hτ => hgood τ (lt_of_lt_of_le (by linarith) hτ.1) (hτ.2.trans_lt hu))
      (fun τ hτ => (hset τ (lt_of_lt_of_le (by linarith) hτ.1) (hτ.2.trans_lt hu)).2.1
        (h₃.trans_le hτ.1).ne' _) W
    have hnew : W.reversedCrossings (F'.link hs') e =
        M.switchedArc (V.reversedCrossings (F'.link hs) e) := by
      obtain ⟨⟨hold, -, hin, -, -⟩, -⟩ := hM
      refine M.eq_switchedArc (hflip hs' (hcu hs' E W _ (hsub
          (hin _ (Finset.mem_insert_self _ _)))))
        (hflip hs' (hcu hs' E W _ (hsub
          (hin _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))) fun c => ?_
      obtain ⟨-, hco, hcp⟩ := hold c (Finset.notMem_empty c)
      exact he.mem_reversedCrossings_iff_of_agreesOff hag.1 hag.2 (hgens' h₃.ne' hs') hcp
        fun hc => hco (subset_closure hc)
    refine ⟨s, t', by linarith [min_le_right ε δ], h₂, h₃.trans hst',
      by linarith [min_le_right ε δ], hs, ht', D, E, V, W₁, fun hV odd => ?_,
      fun x y _ hW => ?_⟩
    · have hWs : W.reversedCrossings (F'.link hs') e = M.switchedArc ∅ := hV ▸ hnew
      obtain ⟨himage, hpoint⟩ := he.agree_of_agreesOff hag.1 hag.2 hV hWs
      have key : ∀ U, U = M.switchedArc ∅ → ∀ hU : W₁.reversedCrossings (F'.link ht') e = U,
          HasPairStretch T T' s t' (V.reversedSwitching (he.shadow_eq _) hV)
            (W₁.reversedSwitching (he.shadow_eq _) hU) odd
            (fun z => decide (z = M.crossingA)) := by
        rintro U rfl hU
        exact hasPairStretch_birth hp hp' hM himage hpoint (h₂.trans h₃) hst' (hT s' hs')
          (hT' s' hs') (hT t' ht') (hT' t' ht') hr₁ (hr₁' hWs hU _) odd
          (by simp [M.crossingA_ne_crossingB.symm])
      have hpair : ({M.crossingA, M.crossingB} : Finset (Fin E.numCrossings)) =
          M.switchedArc ∅ := by
        simp [ReidemeisterTwoData.switchedArc]
      exact ⟨M.crossingA, M.crossingB, M.crossingA_ne_crossingB,
        hW₁.trans (hWs.trans hpair.symm), fun z => decide (z = M.crossingA),
        by simp [M.crossingA_ne_crossingB.symm], key _ hpair _⟩
    · have hA : M.crossingA ∈ (∅ : Finset (Fin E.numCrossings)) := by
        rw [← hW, hW₁, hnew]
        exact Finset.mem_insert_self _ _
      exact absurd hA (Finset.notMem_empty _)
  · -- a death
    obtain ⟨l, hl, hls⟩ := exists_between h₁
    obtain ⟨t, ht, V₀, hlt, hts, hV₀, hr₀, hr₀'⟩ := exists_flank_before hT hT' he hls
      (fun τ hτ => hgood τ (hl.trans_le hτ.1) (hτ.2.trans_lt (by linarith)))
      (fun τ hτ => (hset τ (hl.trans_le hτ.1) (hτ.2.trans_lt (by linarith))).2.1
        (hτ.2.trans_lt h₂).ne _) V
    have hnew : V.reversedCrossings (F'.link hs) e =
        M.switchedArc (W.reversedCrossings (F'.link hs') e) := by
      obtain ⟨⟨hold, -, hin, -, -⟩, -⟩ := hM
      refine M.eq_switchedArc (hflip hs (hcs hs D V _ (hsub
          (hin _ (Finset.mem_insert_self _ _)))))
        (hflip hs (hcs hs D V _ (hsub
          (hin _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))) fun c => ?_
      obtain ⟨-, hco, hcp⟩ := hold c (Finset.notMem_empty c)
      exact he.mem_reversedCrossings_iff_of_agreesOff hag.1.symm hag.2.symm (hgens h₂.ne hs) hcp
        fun hc => hco (subset_closure hc)
    refine ⟨t, s', by linarith [min_le_right ε δ], hts.trans h₂, h₃,
      by linarith [min_le_right ε δ], ht, hs', D, E, V₀, W, fun hV => ?_,
      fun x y hV hW odd hodd odd' => ?_⟩
    · have hA : M.crossingA ∈ (∅ : Finset (Fin D.numCrossings)) := by
        rw [← hV, hV₀, hnew]
        exact Finset.mem_insert_self _ _
      exact absurd hA (Finset.notMem_empty _)
    · have hVs : V.reversedCrossings (F'.link hs) e = M.switchedArc ∅ := hW ▸ hnew
      have hU : ({x, y} : Finset (Fin D.numCrossings)) = M.switchedArc ∅ :=
        (hV₀.symm.trans hV).symm.trans hVs
      have hne : odd M.crossingA ≠ odd M.crossingB := by
        have hA : M.crossingA ∈ ({x, y} : Finset (Fin D.numCrossings)) :=
          hU ▸ Finset.mem_insert_self _ _
        have hB : M.crossingB ∈ ({x, y} : Finset (Fin D.numCrossings)) :=
          hU ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
        rcases hA with e₁ | e₁ <;> rcases hB with e₂ | e₂
        · exact absurd (e₁.trans e₂.symm) M.crossingA_ne_crossingB
        · exact e₁ ▸ e₂ ▸ hodd
        · exact e₁ ▸ e₂ ▸ hodd.symm
        · exact absurd (e₁.trans e₂.symm) M.crossingA_ne_crossingB
      obtain ⟨himage, hpoint⟩ := he.agree_of_agreesOff hag.1.symm hag.2.symm hW hVs
      have key : ∀ U, U = M.switchedArc ∅ → ∀ hU' : V₀.reversedCrossings (F'.link ht) e = U,
          HasPairStretch T T' t s' (V₀.reversedSwitching (he.shadow_eq _) hU')
            (W.reversedSwitching (he.shadow_eq _) hW) odd odd' := by
        rintro U rfl hU'
        exact hasPairStretch_death hp hp' hM himage hpoint hts (h₂.trans h₃) (hT s hs) (hT' s hs)
          hr₀ (hr₀' hVs hU' _) (hT s' hs') (hT' s' hs') odd' hne
      exact key _ hU _

end LinkCobordism

end Canon

end
