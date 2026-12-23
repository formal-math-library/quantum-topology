import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.BandValue
import Canon.CobordismSingularities.Structured.Proofs.Extend.Formula.Segment
import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Ends

/-!
# The moved free coordinates over the sources

Over a source of the wall of codimension `i + 1` the retracted value of the approximation is
defined and lies in the coordinates of the link and of its stratum.  In a band it is the old
coordinates outside the slots of the deeper stratum and its retracted value in them, so the moved
free coordinates are a product there.

## Main results

* `CobordismSingularities.Extend.IsStage.retract_sourceApprox_band`: the retracted values.
* `CobordismSingularities.Extend.IsStage.bandValue_band`: the moved coordinates.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l r : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k} {i : Fin k}
  {R : ∀ x : (X.toStructured.bundle i.succ).Base, LinkRetraction X.toStructured i x}
  {W : ℝ} {τ A C : (Fin (l + 1) → ℝ) → ℝ}
  {G : Fin ((i : ℕ) + 1) → Fin m → (ℕ → ℝ) → TotalInf n l → ℕ → ℝ}
  {p : X.toStructured.Tuple m K l} {j : Fin ((i : ℕ) + 1)} {β : Fin m}
  {q : FamilyVector n l × PointVector} {zS : X.toStructured.Graph i.succ l}

/-- The retracted values are zero off the coordinates of the link and of its stratum. -/
theorem retract_eq_zero (hX : ∀ i x, X.IsLink i x) {x : (X.toStructured.bundle i.succ).Base}
    {v : ℕ → ℝ} (hv : (restrictSeq (R x).N v, 0) ∈ (R x).O j) {c : ℕ}
    (hc : c ∉ range (linkCoord k i) ∨ c ∉ stratumCoords k (j : ℕ)) :
    retract X i R x j v c = 0 := by
  obtain ⟨e, he, heq⟩ := retract_mem_linkDouble (R := R) hv
  rw [heq]
  exact apply_eq_zero_of_mem_linkDouble hX he hc

variable (h : IsStage X i R W τ A C G p) (hX : ∀ i x, X.IsLink i x) (hk : k ≤ n)
  (hq : q ∈ wallSource p i j β) (hS : zS ∈ p.strata i.succ β) (hzS : zS.1 = q.1)

include h hq hS hzS in
/-- The retraction is defined at the value of the approximation at a source. -/
theorem IsStage.sourceApprox_mem :
    (restrictSeq (R zS.2.proj).N (sourceApprox i W G p j β q), 0) ∈ (R zS.2.proj).O j := by
  have h1 := (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).1
  simpa [segPoint] using h1

include h hX hk hq hS hzS in
/-- **The retracted values in a band** are the free part outside the slots of the deeper stratum
and the retracted value over it in them. -/
theorem IsStage.retract_sourceApprox_band {m' : Fin (i : ℕ)} (hj : j ≤ m'.castSucc)
    (hlt : (wallFun p i j β q).1 (radialCoord k m') < W / 2) :
    ∃ eS, (q.1, eS) ∈ wallSource p i m'.succ β ∧
      (linkSlots k i m').indicator (freePart k i (wallFun p i j β q).1) =
        freePart k i (wallFun p i m'.succ β (q.1, eS)).1 ∧
      (∀ c ∉ linkSlots k i m', retract X i R zS.2.proj j (sourceApprox i W G p j β q) c =
          freePart k i (wallFun p i j β q).1 c) ∧
      (linkSlots k i m').indicator (retract X i R zS.2.proj j (sourceApprox i W G p j β q)) =
        retract X i R zS.2.proj m'.succ (sourceApprox i W G p m'.succ β (q.1, eS)) := by
  have hW := h.pos
  obtain ⟨eS, hqS, ⟨hi1, -⟩, ⟨hd1, -⟩, -⟩ :=
    exists_band_source h.flat hW h.straight hX hk m' hj hq (by linarith)
  obtain ⟨eS', hqS', hE1, -, hy, hc, -, hz, hzO, hsplit, b, hby, hbz⟩ :=
    h.exists_segment_band hX hk hq hS hzS hj hlt (right_mem_Icc.2 zero_le_one)
  have hfixS := (indicator_linkSlots_of_mem_linkVectors hX
    (mem_linkVectors_of_mem_wallSource hqS hS hzS)).1
  have hpt : ∀ c, (linkSlots k i m').indicator (linkEmb k i q.2.1) c = linkEmb k i eS.1 c := by
    intro c
    have h1 := congrFun hd1 c
    have h2 := congrFun hi1 c
    have h3 := congrFun hfixS c
    by_cases hc : c ∈ linkSlots k i m'
    · simp only [Pi.sub_apply, indicator_of_mem hc] at h1 h2 ⊢
      linarith
    · simp only [indicator_of_notMem hc] at h3 ⊢
      exact h3
  have heS : eS'.1 = eS.1 :=
    linkEmb_injective i.isLt.le (hE1.symm.trans (funext hpt))
  have hsame : sourceApprox i W G p m'.succ β (q.1, eS') =
      sourceApprox i W G p m'.succ β (q.1, eS) := by
    simp only [sourceApprox, wallFun_fst_eq hqS' hqS rfl heS]
  have hval := ((R zS.2.proj).replace hX (i.isLt.trans_le hk) hj hy hc hz hzO
    (by rw [hsplit]; exact (h.segPoint_mem hq hS hzS (right_mem_Icc.2 zero_le_one)).1) hby hbz).1
  rw [hsplit] at hval
  have hseg : ∀ (j : Fin ((i : ℕ) + 1)) (q : FamilyVector n l × PointVector),
      segPoint R W G p j β zS.2.proj q 1 =
        restrictSeq (R zS.2.proj).N (sourceApprox i W G p j β q) := fun j q => by simp [segPoint]
  rw [hseg, hseg, hsame] at hval
  rw [hseg, hsame] at hzO
  have hlk := mem_linkVectors_of_mem_wallSource hq hS hzS
  have hsucc : (linkSlots k i m').indicator
      (retract X i R zS.2.proj m'.succ (sourceApprox i W G p m'.succ β (q.1, eS))) =
        retract X i R zS.2.proj m'.succ (sourceApprox i W G p m'.succ β (q.1, eS)) := by
    rw [retract, ← extendZero_keepCoords]
    exact congrArg _ ((R zS.2.proj).proj_apply m' hzO)
  have hfun : retract X i R zS.2.proj j (sourceApprox i W G p j β q) =
      linkEmb k i q.2.1 + (retract X i R zS.2.proj m'.succ
        (sourceApprox i W G p m'.succ β (q.1, eS)) -
          (linkSlots k i m').indicator (linkEmb k i q.2.1)) := by
    have h1 : extendZero (R zS.2.proj).N (restrictSeq (R zS.2.proj).N (linkEmb k i q.2.1)) =
        linkEmb k i q.2.1 := (extendZero_restrictSeq_linkVectors hlk).1
    conv_rhs => rw [← h1, ← extendZero_keepCoords]
    simp only [retract, hval, BandCoords.replace]
    funext c
    by_cases hc : c < (R zS.2.proj).N <;> simp [extendZero, hc, linkBandCoords]
  refine ⟨eS, hqS, hi1, fun c hc => ?_, ?_⟩
  · have h1 := congrFun hd1 c
    have h2 := congrFun hfixS c
    have h3 := congrFun hi1 c
    have h4 := congrFun hsucc c
    simp only [indicator_of_notMem hc] at h2 h3 h4
    simp only [Pi.sub_apply, ← h2, ← h3] at h1
    rw [hfun]
    simp only [Pi.add_apply, Pi.sub_apply, indicator_of_notMem hc, ← h4]
    linarith
  · rw [hfun, indicator_add', indicator_sub', hsucc, indicator_indicator, inter_self,
      add_sub_cancel]

include h hX hk hq hS hzS in
/-- **The moved free coordinates are products in the bands.** -/
theorem IsStage.bandValue_band {y : TotalInf n l} (hy : stratumPoint k i y = q.1.1)
    {e : Fin r → ℝ} (he : extendZero r e = freePart k i (wallFun p i j β q).1) {m' : Fin (i : ℕ)}
    (hj : j ≤ m'.castSucc) (hlt : |extendZero r e (radialCoord k m')| ≤ W / 16) :
    bandValue i R W τ A C G zS.2.proj j β e y =
      (linkBandCoords r i.isLt).replace m' e
        (bandValue i R W τ A C G zS.2.proj m'.succ β ((linkBandCoords r i.isLt).proj m' e) y) := by
  have hW := h.pos
  have hrad : (wallFun p i j β q).1 (radialCoord k m') = extendZero r e (radialCoord k m') := by
    rw [he, freePart_radialCoord]
  obtain ⟨eS, hqS, hfS, hoff, hon⟩ := h.retract_sourceApprox_band hX hk hq hS hzS hj (by
    rw [hrad]
    linarith [le_abs_self (extendZero r e (radialCoord k m'))])
  have hfS' : extendZero r ((linkBandCoords r i.isLt).proj m' e) =
      freePart k i (wallFun p i m'.succ β (q.1, eS)).1 := by
    show extendZero r (keepCoords r (linkSlots k i m') e) = _
    rw [extendZero_keepCoords, he, hfS]
  have hO := h.sourceApprox_mem hqS hS hzS
  have hG : G j β (extendZero r e) (squashPoint k i W (stratumPoint k i y)) =
      sourceApprox i W G p j β q := by rw [sourceApprox, hy, he]
  have hG' : G m'.succ β (extendZero r ((linkBandCoords r i.isLt).proj m' e))
      (squashPoint k i W (stratumPoint k i y)) =
        sourceApprox i W G p m'.succ β (q.1, eS) := by rw [sourceApprox, hy, hfS']
  have hkeep := keepCoords_bandValue (R := R) (W := W) (τ := τ) (A := A) (C := C) (G := G)
    (x := zS.2.proj) (β := β) (m' := m') (e := (linkBandCoords r i.isLt).proj m' e) (y := y)
    ((linkBandCoords r i.isLt).proj_proj le_rfl e).1 (by rw [hG']; exact hO)
  classical
  have hq2 : (fun p => if p ∈ linkSlots k i m' then extendZero r e p else 0) =
      extendZero r ((linkBandCoords r i.isLt).proj m' e) := by
    show _ = extendZero r (keepCoords r (linkSlots k i m') e)
    rw [extendZero_keepCoords]
    funext p
    rw [indicator_apply]
  have hu2 : (fun c => if c ∈ linkSlots k i m' then
        retract X i R zS.2.proj j (sourceApprox i W G p j β q) c else 0) =
      retract X i R zS.2.proj m'.succ (sourceApprox i W G p m'.succ β (q.1, eS)) := by
    rw [← hon]
    funext p
    rw [indicator_apply]
  funext c
  have hc' := congrFun hkeep c
  rw [keepCoords_apply] at hc'
  simp only [BandCoords.replace, Pi.add_apply, Pi.sub_apply]
  show _ = e c + (_ - keepCoords r (linkSlots k i m') e c)
  rw [keepCoords_apply]
  simp only [bandValue, restrictSeq, hG, hG'] at hc' ⊢
  rw [isotopy_band i.isLt (show 0 < W / 8 by linarith) m'.isLt
      (show |extendZero r e (radialCoord k m')| ≤ W / 8 / 2 from hlt.trans_eq (by ring))
      (fun c hc => by rw [he]; exact hoff c hc), hq2, hu2, Pi.add_apply]
  have hec : extendZero r e c = e c := dif_pos c.isLt
  by_cases hc : (c : ℕ) ∈ linkSlots k i m'
  · simp [hc]
  · rw [if_neg hc] at hc'
    simp [hc, hec, ← hc']

end CobordismSingularities.Extend
