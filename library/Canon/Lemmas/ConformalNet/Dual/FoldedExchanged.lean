/-
Evaluation and coevaluation defects with the colours exchanged.
-/
import Canon.Lemmas.ConformalNet.Dual.DoubleReverse
import Canon.Lemmas.ConformalNet.Dual.Exchanged
import Canon.Lemmas.ConformalNet.Dual.FoldedElements
import Canon.Lemmas.ConformalNet.Dual.FoldedUnique
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# Evaluation and coevaluation defects with the colours exchanged

The doubled white part of an interval is the doubled black part of that interval with the colours
exchanged. So an evaluation defect with the colours exchanged is a coevaluation defect for the
exchanged tensor product, and the other way round.

## Main results

* `ConformalNet.Net.IsEvaluation.exchanged`, `ConformalNet.Net.IsCoevaluation.exchanged`.
* `ConformalNet.Net.IsEvaluation.nonempty_iso_exchanged`,
  `ConformalNet.Net.IsCoevaluation.nonempty_iso_exchanged`: the mirror of each defect of an
  adjunction is the other one.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace BiInterval

/-- The doubled white part of the exchanged interval inside the doubled black part. -/
def whiteDoubleExchanged (I : BiInterval) :
    Interval.Emb I.exchanged.mirrorWhite.oriented I.mirrorBlack.oriented :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, exchanged, mirrorWhite, mirrorBlack, h])
    (by cases h : I.positive <;> simp [oriented, exchanged, mirrorWhite, mirrorBlack, h])

/-- The doubled black part of the exchanged interval inside the doubled white part. -/
def blackDoubleExchanged (I : BiInterval) :
    Interval.Emb I.exchanged.mirrorBlack.oriented I.mirrorWhite.oriented :=
  Interval.Emb.incl
    (by cases h : I.positive <;> simp [oriented, exchanged, mirrorWhite, mirrorBlack, h])
    (by cases h : I.positive <;> simp [oriented, exchanged, mirrorWhite, mirrorBlack, h])

variable {I J : BiInterval}

/-- The double of an exchanged embedding is the mirror image of the double. -/
theorem IsBlackDouble.apply_eq_neg {f : Emb I J} {G : Emb I.mirrorBlack J.mirrorBlack}
    (hG : IsBlackDouble f G) (u : I.exchanged.mirrorWhite.toInterval.carrier)
    (v : I.mirrorBlack.toInterval.carrier) (h : (v : ℝ) = -u) :
    (f.exchanged.whiteDouble.toFun u : ℝ) = -G.toFun v := by
  have hv := v.2
  rcases le_total 0 (v : ℝ) with h0 | h0
  · have hx : (v : ℝ) ∈ I.toInterval.carrier := ⟨I.lo_neg.le.trans h0, hv.2⟩
    have hu : (u : ℝ) ∈ I.exchanged.toInterval.carrier := by
      rw [show (u : ℝ) = -(v : ℝ) by linarith]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    rw [((Emb.isWhiteDouble_whiteDouble f.exchanged ⟨_, hu⟩ u (by
        show (u : ℝ) ≤ 0
        linarith)).1 rfl), (hG ⟨_, hx⟩ v h0).1 rfl]
    show -(f.toFun ⟨-(u : ℝ), _⟩ : ℝ) = _
    exact congrArg (fun y => -(f.toFun y : ℝ)) (Subtype.ext h.symm)
  · have hx : -(v : ℝ) ∈ I.toInterval.carrier :=
      ⟨I.lo_neg.le.trans (neg_nonneg.2 h0), neg_le.2 hv.1⟩
    have hu : (v : ℝ) ∈ I.exchanged.toInterval.carrier := by
      exact ⟨neg_le.1 hx.2, le_neg.1 hx.1⟩
    rw [((Emb.isWhiteDouble_whiteDouble f.exchanged ⟨_, hu⟩ u h0).2 (by
        show (u : ℝ) = -(v : ℝ)
        linarith)), (hG ⟨_, hx⟩ v (neg_nonneg.2 h0)).2 (neg_neg _).symm]
    exact neg_inj.2 rfl

/-- The double of an exchanged embedding is the mirror image of the double. -/
theorem IsWhiteDouble.apply_eq_neg {f : Emb I J} {G : Emb I.mirrorWhite J.mirrorWhite}
    (hG : IsWhiteDouble f G) (u : I.exchanged.mirrorBlack.toInterval.carrier)
    (v : I.mirrorWhite.toInterval.carrier) (h : (v : ℝ) = -u) :
    (f.exchanged.blackDouble.toFun u : ℝ) = -G.toFun v := by
  have hv := v.2
  rcases le_total (v : ℝ) 0 with h0 | h0
  · have hx : (v : ℝ) ∈ I.toInterval.carrier := ⟨hv.1, h0.trans I.hi_pos.le⟩
    have hu : (u : ℝ) ∈ I.exchanged.toInterval.carrier := by
      rw [show (u : ℝ) = -(v : ℝ) by linarith]
      exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩
    rw [((Emb.isBlackDouble_blackDouble f.exchanged ⟨_, hu⟩ u (by
        show 0 ≤ (u : ℝ)
        linarith)).1 rfl), (hG ⟨_, hx⟩ v h0).1 rfl]
    show -(f.toFun ⟨-(u : ℝ), _⟩ : ℝ) = _
    exact congrArg (fun y => -(f.toFun y : ℝ)) (Subtype.ext h.symm)
  · have hx : -(v : ℝ) ∈ I.toInterval.carrier :=
      ⟨le_neg.1 hv.2, (neg_nonpos.2 h0).trans I.hi_pos.le⟩
    have hu : (v : ℝ) ∈ I.exchanged.toInterval.carrier := by
      exact ⟨neg_le.1 hx.2, le_neg.1 hx.1⟩
    rw [((Emb.isBlackDouble_blackDouble f.exchanged ⟨_, hu⟩ u h0).2 (by
        show (u : ℝ) = -(v : ℝ)
        linarith)), (hG ⟨_, hx⟩ v (neg_nonpos.2 h0)).2 (neg_neg _).symm]
    exact neg_inj.2 rfl

end BiInterval

namespace Net

variable {A T : Net}

/-- **An evaluation defect with the colours exchanged is a coevaluation defect.** -/
theorem IsEvaluation.exchanged {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    (h : IsEvaluation τ r) : IsCoevaluation τ.swap r.exchanged := by
  obtain ⟨e, he, hmap, hl, hr⟩ := h
  refine ⟨fun I => (A.normalMapHom I.whiteDoubleExchanged
    (Interval.Emb.isPreserving_incl _ _)).comp (e I.exchanged), fun I => ?_, ?_, ?_, ?_⟩
  · exact (bijective_map_of_inverse A _ (Interval.Emb.incl (I := I.mirrorBlack.oriented)
      (J := I.exchanged.mirrorWhite.oriented)
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged,
        BiInterval.mirrorWhite, BiInterval.mirrorBlack, h])
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged,
        BiInterval.mirrorWhite, BiInterval.mirrorBlack, h])) rfl rfl).comp (he I.exchanged)
  · intro I J f G hG x
    refine (congrArg (A.map J.whiteDoubleExchanged) (hmap f.exchanged _
      (BiInterval.Emb.isWhiteDouble_whiteDouble f.exchanged) x)).trans ?_
    refine ((A.map_comp _ f.exchanged.whiteDouble.oriented _).symm.trans
      (A.map_congr (g := G.oriented.comp I.whiteDoubleExchanged) (fun t => ?_) _)).trans
        (A.map_comp G.oriented I.whiteDoubleExchanged _)
    show J.exchanged.sign * (f.exchanged.whiteDouble.toFun ⟨I.exchanged.sign * (t : ℝ), _⟩ : ℝ) =
      J.sign * (G.toFun ⟨I.sign * (t : ℝ), _⟩ : ℝ)
    rw [hG.apply_eq_neg _ ⟨I.sign * (t : ℝ), BiInterval.sign_mul_mem_of_oriented
      (I := I.mirrorBlack) (I.whiteDoubleExchanged t).2⟩
      (show I.sign * (t : ℝ) = -(I.exchanged.sign * (t : ℝ)) by
        rw [BiInterval.sign_exchanged, neg_mul, neg_neg]),
      BiInterval.sign_exchanged, neg_mul_neg]
  · intro K I g g' hg' z x hz
    refine (congrArg (A.map I.whiteDoubleExchanged) (hr g.exchanged
      (BiInterval.whiteMirror g.exchanged) (fun _ => rfl) z x
      (τ.swap_iso_eq_leftFactor_iff.1 hz))).trans ?_
    refine (A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x)
    show I.exchanged.sign * -(-(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)) = I.sign * (g'.toFun t : ℝ)
    rw [hg' t, BiInterval.sign_exchanged, neg_mul_neg]
  · intro K I g g' hg' z y hz
    refine (congrArg (A.map I.whiteDoubleExchanged) (hl g.exchanged
      (BiInterval.whiteInPlace g.exchanged) (fun _ => rfl) z y
      (τ.swap_iso_eq_rightFactor_iff.1 hz))).trans ?_
    refine (A.map_comp _ _ y).symm.trans (A.map_congr (fun t => ?_) y)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g'.toFun t : ℝ)
    rw [hg' t, BiInterval.sign_exchanged, neg_mul_neg]

/-- **A coevaluation defect with the colours exchanged is an evaluation defect.** -/
theorem IsCoevaluation.exchanged {τ : TensorProduct A A.reverse T} {s : BicolouredNet trivial T}
    (h : IsCoevaluation τ.swap s) : IsEvaluation τ s.exchanged := by
  obtain ⟨e, he, hmap, hl, hr⟩ := h
  refine ⟨fun I => (A.normalMapHom I.blackDoubleExchanged
    (Interval.Emb.isPreserving_incl _ _)).comp (e I.exchanged), fun I => ?_, ?_, ?_, ?_⟩
  · exact (bijective_map_of_inverse A _ (Interval.Emb.incl (I := I.mirrorWhite.oriented)
      (J := I.exchanged.mirrorBlack.oriented)
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged,
        BiInterval.mirrorWhite, BiInterval.mirrorBlack, h])
      (by cases h : I.positive <;> simp [BiInterval.oriented, BiInterval.exchanged,
        BiInterval.mirrorWhite, BiInterval.mirrorBlack, h])) rfl rfl).comp (he I.exchanged)
  · intro I J f G hG x
    refine (congrArg (A.map J.blackDoubleExchanged) (hmap f.exchanged _
      (BiInterval.Emb.isBlackDouble_blackDouble f.exchanged) x)).trans ?_
    refine ((A.map_comp _ f.exchanged.blackDouble.oriented _).symm.trans
      (A.map_congr (g := G.oriented.comp I.blackDoubleExchanged) (fun t => ?_) _)).trans
        (A.map_comp G.oriented I.blackDoubleExchanged _)
    show J.exchanged.sign * (f.exchanged.blackDouble.toFun ⟨I.exchanged.sign * (t : ℝ), _⟩ : ℝ) =
      J.sign * (G.toFun ⟨I.sign * (t : ℝ), _⟩ : ℝ)
    rw [hG.apply_eq_neg _ ⟨I.sign * (t : ℝ), BiInterval.sign_mul_mem_of_oriented
      (I := I.mirrorWhite) (I.blackDoubleExchanged t).2⟩
      (show I.sign * (t : ℝ) = -(I.exchanged.sign * (t : ℝ)) by
        rw [BiInterval.sign_exchanged, neg_mul, neg_neg]),
      BiInterval.sign_exchanged, neg_mul_neg]
  · intro K I g g' hg' z x hz
    refine (congrArg (A.map I.blackDoubleExchanged) (hr g.exchanged
      (BiInterval.blackInPlace g.exchanged) (fun _ => rfl) z x
      (τ.swap_iso_eq_rightFactor_iff.2 hz))).trans ?_
    refine (A.map_comp _ _ x).symm.trans (A.map_congr (fun t => ?_) x)
    show I.exchanged.sign * -(g.toFun t : ℝ) = I.sign * (g'.toFun t : ℝ)
    rw [hg' t, BiInterval.sign_exchanged, neg_mul_neg]
  · intro K I g g' hg' z y hz
    refine (congrArg (A.map I.blackDoubleExchanged) (hl g.exchanged
      (BiInterval.blackMirror g.exchanged) (fun _ => rfl) z y
      (τ.swap_iso_eq_leftFactor_iff.2 hz))).trans ?_
    refine (A.map_comp _ _ y).symm.trans (A.map_congr (fun t => ?_) y)
    show I.exchanged.sign * -(-(g.toFun ⟨-(t : ℝ), _⟩ : ℝ)) = I.sign * (g'.toFun t : ℝ)
    rw [hg' t, BiInterval.sign_exchanged, neg_mul_neg]

variable {τ : TensorProduct A A.reverse T} {r : BicolouredNet T trivial}
    {s : BicolouredNet trivial T}

/-- **The mirror of the evaluation is the coevaluation of the exchanged product.** -/
theorem IsEvaluation.nonempty_iso_exchanged (hr : IsEvaluation τ r)
    (hs : IsCoevaluation τ.swap s) : Nonempty (DefectIso r.exchanged s) :=
  hr.exchanged.nonempty_iso hs

/-- **The mirror of the coevaluation of the exchanged product is the evaluation.** -/
theorem IsCoevaluation.nonempty_iso_exchanged (hs : IsCoevaluation τ.swap s)
    (hr : IsEvaluation τ r) : Nonempty (DefectIso s.exchanged r) :=
  hs.exchanged.nonempty_iso hr

end Net

end ConformalNet
