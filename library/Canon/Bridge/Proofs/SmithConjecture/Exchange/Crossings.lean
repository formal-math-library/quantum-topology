/-
The crossings of two placed patterns.
-/
import Canon.Bridge.Proofs.SmithConjecture.Exchange.Side
import Canon.Bridge.Proofs.SmithConjecture.Engine.Touching
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count

/-!
# Crossings of two placed patterns

Of two placed patterns without a common place an arc of one separates the ends of an arc of the
other exactly when the two cross, and then they meet in one point, inside both. The crossings on
one arc are at different parameters, and passing one changes the side of the arc crossed there.

## Main definitions

* `SmithConjecture.Exchange.Setting`: two placed patterns to be exchanged.
* `SmithConjecture.Exchange.crossings`, `SmithConjecture.Exchange.meetParam`: the crossings.

## Main results

* `SmithConjecture.Exchange.Setting.separates_iff`: crossings are common inner points.
* `SmithConjecture.Exchange.Setting.sideBit_onArc`: sides along an arc.
-/

open Finset

noncomputable section

namespace SmithConjecture.Exchange

open Canon Canon.TetraComplex SmithConjecture.Engine

variable {V : Type*} [LinearOrder V] {K : TetraComplex V}

/-- Two placed reduced disc patterns without a common place. -/
structure Setting (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern)
    (s : Finset V × ℤ → ℝ) : Prop where
  isPseudoManifold : K.IsPseudoManifold
  left_reduced : P.IsReduced
  right_reduced : Q.IsReduced
  left_connected : P.IsConnected
  right_connected : Q.IsConnected
  left_acyclic : P.IsAcyclic
  right_acyclic : Q.IsAcyclic
  left_placing : IsPlacing P t
  right_placing : IsPlacing Q s
  noCommon : NoCommonPlace P t Q s

variable {P Q : K.Pattern} {t s : Finset V × ℤ → ℝ}

/-- The roles of the two patterns can be exchanged. -/
theorem Setting.symm (h : Setting P t Q s) : Setting Q s P t :=
  ⟨h.isPseudoManifold, h.right_reduced, h.left_reduced, h.right_connected, h.left_connected,
    h.right_acyclic, h.left_acyclic, h.right_placing, h.left_placing,
    fun x hx z hz e e' => h.noCommon z hz x hx e.symm e'.symm⟩

/-- A triangle with an arc of each of two patterns. -/
abbrev ArcPair (V : Type*) := Finset V × (Finset V × ℤ) × (Finset V × ℤ)

/-- The same triangle and arcs with the patterns exchanged. -/
def flipPair (c : ArcPair V) : ArcPair V := (c.1, c.2.2, c.2.1)

/-- Whether the arc at `x` separates the ends of the arc at `z`. -/
def Separates (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (c : ArcPair V) : Prop :=
  sideBit P t c.1 c.2.1 (location c.2.2.1 (s c.2.2)) ≠
    sideBit P t c.1 c.2.1 (location (Q.partner c.1 c.2.2).1 (s (Q.partner c.1 c.2.2)))

instance (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (c : ArcPair V) : Decidable (Separates P t Q s c) := by
  unfold Separates
  infer_instance

/-- The crossings, each given by its triangle and one end of each of the two arcs. -/
def crossings (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ) :
    Finset (ArcPair V) :=
  {c ∈ K.triangles ×ˢ P.pts ×ˢ Q.pts | (c.1, c.2.1) ∈ P.arcs ∧ (c.1, c.2.2) ∈ Q.arcs ∧
    Separates P t Q s c}

/-- The parameter on the first arc at which it meets the line of the second. -/
def meetParam (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (c : ArcPair V) : ℝ :=
  arcSide Q s c.1 c.2.2 (location c.2.1.1 (t c.2.1)) /
    (arcSide Q s c.1 c.2.2 (location c.2.1.1 (t c.2.1)) -
      arcSide Q s c.1 c.2.2 (location (P.partner c.1 c.2.1).1 (t (P.partner c.1 c.2.1))))

/-- The point of a crossing. -/
def meetPoint (P : K.Pattern) (t : Finset V × ℤ → ℝ) (Q : K.Pattern) (s : Finset V × ℤ → ℝ)
    (c : ArcPair V) : V → ℝ :=
  onArc P t c.1 c.2.1 (meetParam P t Q s c)

variable {F : Finset V} {x z w : Finset V × ℤ}

/-- The affine function of an arc along another arc. -/
theorem arcSide_onArc_eq (hz : Q.IsIncidence F z) (x : Finset V × ℤ) (a : ℝ) :
    arcSide Q s F z (onArc P t F x a) = (1 - a) * arcSide Q s F z (location x.1 (t x)) +
      a * arcSide Q s F z (location (P.partner F x).1 (t (P.partner F x))) :=
  arcSide_combine hz fun _ _ => rfl

/-- The ends of an arc are off every arc of the other pattern. -/
theorem Setting.arcSide_end_ne (h : Setting P t Q s) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) : arcSide Q s F z (location x.1 (t x)) ≠ 0 :=
  arcSide_location_ne_zero h.right_reduced h.right_placing hz hx.2.2 (P.card_fst hx.2.1)
    ⟨h.left_placing.pos x hx.2.1, h.left_placing.lt_one x hx.2.1⟩
    (fun e => h.noCommon x hx.2.1 z hz.2.1 e.1 e.2)
    fun e => h.noCommon x hx.2.1 _ hz.partner.2.1 e.1 e.2

/-- An arc separates the ends of another exactly when they have a common inner point. -/
theorem Setting.separates_iff (h : Setting P t Q s) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) :
    Separates P t Q s (F, x, z) ↔ ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∃ b ∈ Set.Ioo (0 : ℝ) 1,
      ∀ v ∈ F, onArc P t F x a v = onArc Q s F z b v := by
  have hA := h.symm.arcSide_end_ne hz hx
  have hB := h.symm.arcSide_end_ne hz.partner hx
  rw [Separates, sideBit, sideBit, ← exists_zero_iff hA hB]
  constructor
  · rintro ⟨b, hb, e⟩
    rw [← arcSide_onArc_eq hx z b] at e
    obtain ⟨a, ha, ea⟩ := exists_onArc_of_arcSide_eq_zero h.left_reduced h.left_placing hx
      (fun v hv => onArc_pos h.right_reduced h.right_placing hz hb hv) (sum_onArc hz b) e
    exact ⟨a, ha, b, hb, fun v hv => (ea v hv).symm⟩
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨b, hb, ?_⟩
    rw [← arcSide_onArc_eq hx z b, ← arcSide_congr hx e, arcSide_onArc hx]

/-- Separation is symmetric. -/
theorem Setting.separates_flip (h : Setting P t Q s) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) : Separates Q s P t (F, z, x) ↔ Separates P t Q s (F, x, z) := by
  rw [h.separates_iff hx hz, h.symm.separates_iff hz hx]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;> exact ⟨b, hb, a, ha, fun v hv => (e v hv).symm⟩

/-- The data of a crossing. -/
theorem mem_crossings {c : ArcPair V} :
    c ∈ crossings P t Q s ↔ P.IsIncidence c.1 c.2.1 ∧ Q.IsIncidence c.1 c.2.2 ∧
      (c.1, c.2.1) ∈ P.arcs ∧ (c.1, c.2.2) ∈ Q.arcs ∧ Separates P t Q s c := by
  constructor
  · intro hc
    obtain ⟨-, h₁, h₂, h₃⟩ := Finset.mem_filter.1 hc
    exact ⟨Pattern.mem_incidences.1 (Finset.mem_filter.1 h₁).1,
      Pattern.mem_incidences.1 (Finset.mem_filter.1 h₂).1, h₁, h₂, h₃⟩
  · rintro ⟨i₁, i₂, h⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨i₁.1, Finset.mem_product.2 ⟨i₁.2.1, i₂.2.1⟩⟩, h⟩

/-- The crossings with the patterns exchanged. -/
theorem Setting.flipPair_mem_crossings (h : Setting P t Q s) {c : ArcPair V} :
    flipPair c ∈ crossings Q s P t ↔ c ∈ crossings P t Q s := by
  rw [mem_crossings, mem_crossings]
  constructor
  · rintro ⟨i₁, i₂, h₁, h₂, h₃⟩
    exact ⟨i₂, i₁, h₂, h₁, (h.separates_flip i₂ i₁).1 h₃⟩
  · rintro ⟨i₁, i₂, h₁, h₂, h₃⟩
    exact ⟨i₂, i₁, h₂, h₁, (h.separates_flip i₁ i₂).2 h₃⟩

/-- A common point of two arcs lies at the parameter of their meeting. -/
theorem Setting.eq_meetParam (h : Setting P t Q s) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) {a b : ℝ}
    (e : ∀ v ∈ F, onArc P t F x a v = onArc Q s F z b v) : a = meetParam P t Q s (F, x, z) := by
  have h0 : arcSide Q s F z (onArc P t F x a) = 0 := by
    rw [arcSide_congr hz e, arcSide_onArc hz]
  rw [arcSide_onArc_eq hz] at h0
  have hA := h.arcSide_end_ne hx hz
  have hne : arcSide Q s F z (location x.1 (t x)) -
      arcSide Q s F z (location (P.partner F x).1 (t (P.partner F x))) ≠ 0 := fun e' => hA <| by
    rw [← sub_eq_zero.1 e'] at h0
    linarith
  rw [meetParam, eq_div_iff hne]
  linarith

/-- A crossing is inside both arcs. -/
theorem Setting.meet_spec (h : Setting P t Q s) {c : ArcPair V} (hc : c ∈ crossings P t Q s) :
    meetParam P t Q s c ∈ Set.Ioo (0 : ℝ) 1 ∧
      meetParam Q s P t (flipPair c) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ v ∈ c.1, meetPoint P t Q s c v = meetPoint Q s P t (flipPair c) v := by
  obtain ⟨F, x, z⟩ := c
  obtain ⟨hx, hz, -, -, hs⟩ := mem_crossings.1 hc
  obtain ⟨a, ha, b, hb, e⟩ := (h.separates_iff hx hz).1 hs
  have ea := h.eq_meetParam hx hz e
  have eb := h.symm.eq_meetParam hz hx fun v hv => (e v hv).symm
  exact ⟨ea ▸ ha, eb ▸ hb, fun v hv => by
    simp only [meetPoint, flipPair, ← ea, ← eb]; exact e v hv⟩

/-- The crossings on one arc are at different parameters. -/
theorem Setting.meetParam_inj (h : Setting P t Q s) {c c' : ArcPair V}
    (hc : c ∈ crossings P t Q s) (hc' : c' ∈ crossings P t Q s) (h₁ : c.1 = c'.1)
    (h₂ : c.2.1 = c'.2.1) (he : meetParam P t Q s c = meetParam P t Q s c') : c = c' := by
  obtain ⟨F, x, z⟩ := c
  obtain ⟨F', x', z'⟩ := c'
  obtain rfl : F = F' := h₁
  obtain rfl : x = x' := h₂
  obtain ⟨-, hz, -, ha, -⟩ := mem_crossings.1 hc
  obtain ⟨-, hz', -, ha', -⟩ := mem_crossings.1 hc'
  by_contra hne
  obtain ⟨-, hb, e⟩ := h.meet_spec hc
  obtain ⟨-, hb', e'⟩ := h.meet_spec hc'
  obtain ⟨v, hv, hv'⟩ := onArc_ne h.right_reduced.hasNoReturn h.right_placing hz hz'
    (fun e => hne (by dsimp only at e; rw [e]))
    (fun e => (Pattern.mem_arcs_partner_iff hz).1 (e ▸ ha') ha)
    (Set.Ioo_subset_Icc_self hb) (Set.Ioo_subset_Icc_self hb')
  refine hv' ((e v hv).symm.trans (Eq.trans ?_ (e' v hv)))
  simp only [meetPoint] at he ⊢
  rw [he]

/-- **Sides along an arc**: the side of a crossed arc changes at the crossing. -/
theorem Setting.sideBit_onArc (h : Setting P t Q s) (hx : P.IsIncidence F x)
    (hz : Q.IsIncidence F z) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hne : a ≠ meetParam P t Q s (F, x, z)) :
    sideBit Q s F z (onArc P t F x a) = sideBit Q s F z (location x.1 (t x)) +
      (if Separates Q s P t (F, z, x) then
        (if meetParam P t Q s (F, x, z) < a then 1 else 0) else 0) := by
  have hA := h.arcSide_end_ne hx hz
  have hB := h.arcSide_end_ne hx.partner hz
  rw [sideBit, arcSide_onArc_eq hz]
  by_cases hs : Separates Q s P t (F, z, x)
  · rw [if_pos hs]
    obtain ⟨b, hb, a', ha', e⟩ := (h.symm.separates_iff hz hx).1 hs
    have ea := h.eq_meetParam hx hz fun v hv => (e v hv).symm
    refine signBit_affine_step hA (ea ▸ ha') ?_ hne
    rw [← ea, ← arcSide_onArc_eq hz, arcSide_congr hz fun v hv => (e v hv).symm,
      arcSide_onArc hz]
  · rw [if_neg hs, add_zero]
    refine signBit_affine_const hA hB ha fun c hc e => hs ?_
    exact (exists_zero_iff hA hB).1 ⟨c, hc, e⟩

/-- An arc stays on one side of the other arcs of its own pattern. -/
theorem sideBit_onArc_self (hR : P.IsReduced) (hu : IsPlacing P t) (hx : P.IsIncidence F x)
    (hw : P.IsIncidence F w) (hne : w ≠ x) (hne' : w ≠ P.partner F x) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    sideBit P t F x (onArc P t F w a) = sideBit P t F x (location w.1 (t w)) := by
  have off : ∀ {y : Finset V × ℤ}, P.IsIncidence F y → y ≠ x → y ≠ P.partner F x →
      arcSide P t F x (location y.1 (t y)) ≠ 0 := fun hy n₁ n₂ =>
    arcSide_location_ne_zero hR hu hx hy.2.2 (P.card_fst hy.2.1)
      ⟨hu.pos _ hy.2.1, hu.lt_one _ hy.2.1⟩
      (fun e => n₁ (hu.eq_of_eq hy.2.1 hx.2.1 e.1 e.2))
      fun e => n₂ (hu.eq_of_eq hy.2.1 hx.partner.2.1 e.1 e.2)
  rw [sideBit, arcSide_onArc_eq hx]
  refine signBit_affine_const (off hw hne hne') (off hw.partner
    (fun e => hne' (by rw [← e, hw.partner_partner])) fun e => hne (hw.partner_inj hx e)) ha
    fun c hc e => ?_
  rw [← arcSide_onArc_eq hx] at e
  obtain ⟨b, hb, eb⟩ := exists_onArc_of_arcSide_eq_zero hR hu hx
    (fun v hv => onArc_pos hR hu hw hc hv) (sum_onArc hw c) e
  obtain ⟨v, hv, hv'⟩ := onArc_ne hR.hasNoReturn hu hx hw hne hne' (Set.Ioo_subset_Icc_self hb)
    (Set.Ioo_subset_Icc_self hc)
  exact hv' (eb v hv).symm

end SmithConjecture.Exchange
