/-
The summands of the formal complex of a coloured diagram.
-/
import Canon.Khovanov.ColouredHomology.KauffmanLins
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.Vanishing
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.StackSummands

/-!
# The summands of the complex of a coloured diagram

A summand is a state of the crossings of the cable and one summand of the complex in every box.
Its degree and its shift are the number of `1`-smoothings plus those of the summands in the
boxes, and its circles are those of the state with the diagrams of these summands in the boxes,
together with the circles of the summands.

## Main results

* `BarNatan.ArcDiagram.loopCount_smoothing`: the circles of smoothings put into holes.
* `BarNatan.exists_crossingBracket_summandEquiv`: the two summands of a crossing.
* `Diagram.PD.exists_cutCableComplex_summandEquiv`: the summands of a coloured diagram.
-/

open CategoryTheory

namespace BarNatan

section Loops

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The circles of smoothings put into holes are those of smoothings with the same arcs and no
circles, and the circles put in. -/
theorem ArcDiagram.loopCount_smoothing (D : ArcDiagram ι ks k) (O O' : ∀ i, Smoothing (ks i))
    (h : ∀ i, (O i).pair = (O' i).pair) (h0 : ∀ i, (O' i).loopCount = 0) :
    (D.smoothing O).loopCount = (D.smoothing O').loopCount + ∑ i, (O i).loopCount := by
  have key : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (a a' b : Z → Z)
      (ha : Function.Involutive a) (ha' : Function.Involutive a') (hb : Function.Involutive b),
      a = a' → Fintype.card (ClosedCurve ha hb) = Fintype.card (ClosedCurve ha' hb) := by
    intro Z _ _ a a' b ha ha' hb e
    subst e
    rfl
  have hsub : Fintype.card (D.SubstLoop fun i => (O i).toArcDiagram) =
      Fintype.card (D.SubstLoop fun i => (O' i).toArcDiagram) := by
    refine key _ _ _ (ArcDiagram.substArc_involutive D fun i => (O i).toArcDiagram)
      (ArcDiagram.substArc_involutive D fun i => (O' i).toArcDiagram) _ ?_
    funext z
    rcases z with x | ⟨i, (p | y)⟩
    · rfl
    · simp [ArcDiagram.substArc, Sigma.map, Smoothing.toArcDiagram, h]
    · exact y.1.elim0
  show Fintype.card (D.SmoothingLoop O) = Fintype.card (D.SmoothingLoop O') + _
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_sigma,
    Fintype.card_sigma, hsub]
  have h0' : ∀ i, Fintype.card (O' i).Loop = 0 := h0
  simp only [h0', Finset.sum_const_zero, Smoothing.loopCount]
  omega

end Loops

/-- The bracket of a crossing has two summands: in the degree and with the shift `0` the
`0`-smoothing, in the degree and with the shift `1` the `1`-smoothing. -/
theorem exists_crossingBracket_summandEquiv (R : Type) [CommRing R] [Nontrivial R] (ov : Bool) :
    ∃ φ : ComplexSummand (crossingBracket R ov) ≃ Bool, ∀ x,
      (x.1 : ℤ) = bif φ x then 1 else 0 := by
  classical
  have h0 : (crossingBracket R ov).X 0 = (Mat_.embedding (ShiftedDotted R 4)).obj
      (ShiftedDotted.of R (crossingSmoothing ov false) 0) := dif_pos rfl
  have h1 : (crossingBracket R ov).X 1 = (Mat_.embedding (ShiftedDotted R 4)).obj
      (ShiftedDotted.of R (crossingSmoothing ov true) 1) := by
    dsimp only [crossingBracket, HomologicalComplex.double]
    rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]
  have hu0 : Unique ((crossingBracket R ov).X 0).ι := by rw [h0]; exact PUnit.instUnique
  have hu1 : Unique ((crossingBracket R ov).X 1).ι := by rw [h1]; exact PUnit.instUnique
  have hdeg : ∀ x : ComplexSummand (crossingBracket R ov), (x.1 : ℤ) = 0 ∨ (x.1 : ℤ) = 1 := by
    intro x
    by_contra h
    rw [not_or] at h
    exact x.1.2 (HomologicalComplex.isZero_double_X _ _ _ h.1 h.2)
  let f : ComplexSummand (crossingBracket R ov) → Bool := fun x => decide ((x.1 : ℤ) = 1)
  have hf : Function.Bijective f := by
    refine ⟨?_, fun b => ?_⟩
    · rintro ⟨⟨p, hp⟩, i⟩ ⟨⟨q, hq⟩, j⟩ h
      have hpq : p = q := by
        rcases hdeg ⟨⟨p, hp⟩, i⟩ with hp' | hp' <;> rcases hdeg ⟨⟨q, hq⟩, j⟩ with hq' | hq' <;>
          simp only at hp' hq' <;> simp_all [f]
      subst hpq
      rcases hdeg ⟨⟨p, hp⟩, i⟩ with hp' | hp' <;> simp only at hp' <;> subst hp'
      · rw [Subsingleton.elim i j]
      · rw [Subsingleton.elim i j]
    · cases b
      · exact ⟨⟨⟨0, not_isZero_of_summand hu0.default⟩, hu0.default⟩, rfl⟩
      · exact ⟨⟨⟨1, not_isZero_of_summand hu1.default⟩, hu1.default⟩, rfl⟩
  refine ⟨Equiv.ofBijective f hf, fun x => ?_⟩
  rw [Equiv.ofBijective_apply]
  rcases hdeg x with h | h <;> simp [f, h]

/-- The shift and the smoothing of a summand of the bracket of a crossing, by its degree. -/
theorem crossingBracket_summand (R : Type) [CommRing R] (ov : Bool)
    (x : ComplexSummand (crossingBracket R ov)) {b : Bool}
    (h : (x.1 : ℤ) = bif b then 1 else 0) :
    ((crossingBracket R ov).X x.1).X x.2 =
      ShiftedDotted.of R (crossingSmoothing ov b) (bif b then 1 else 0) := by
  obtain ⟨⟨p, hp⟩, i⟩ := x
  simp only at h
  have key : ∀ (M : Mat_ (ShiftedDotted R 4)) (Y : ShiftedDotted R 4),
      M = (Mat_.embedding (ShiftedDotted R 4)).obj Y → ∀ i : M.ι, M.X i = Y := by
    rintro M Y rfl i
    rfl
  subst h
  cases b
  · exact key _ _ (dif_pos rfl) i
  · refine key _ _ ?_ i
    dsimp only [crossingBracket, HomologicalComplex.double, cond]
    rw [if_neg (by decide : ¬ (1 : ℤ) = 0), if_pos rfl]

end BarNatan

namespace Diagram

namespace PD

open BarNatan

variable {P : PD} {k : ℕ} {o : P.Orientation} (e : P.Component ≃ Fin k) (n : Fin k → ℕ)
  (hn : ∀ i, 0 < n i) (cut : P.CutPoints o)

/-- **The summands of the complex of a coloured diagram.** -/
theorem exists_cutCableComplex_summandEquiv
    (C : ∀ j, CochainComplex (Mat_ (ShiftedDotted ℚ (n j + n j))) ℤ)
    (hC : ∀ j, boundedAbove (C j)) :
    ∃ Φ : (Σ r, ((cutCableComplex e n hn cut C hC).X r).ι) ≃
        (P.cable (colourMult e n)).State × ∀ j, Σ p, ((C j).X p).ι,
      ∀ w, w.1 = (Finset.univ.filter fun c => (Φ w).1 c = true).card + ∑ j, ((Φ w).2 j).1 ∧
        (((cutCableComplex e n hn cut C hC).X w.1).X w.2).shift =
          (Finset.univ.filter fun c => (Φ w).1 c = true).card +
            ∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).shift ∧
        (((cutCableComplex e n hn cut C hC).X w.1).X w.2).smoothing.loopCount =
          stateLoops e n hn cut (Φ w).1
              (fun j => (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.toDiagram) +
            ∑ j, (((C j).X ((Φ w).2 j).1).X ((Φ w).2 j).2).smoothing.loopCount := by
  classical
  let Q := P.cable (colourMult e n)
  choose φ hφ using fun c => exists_crossingBracket_summandEquiv ℚ (Q.oddOver c)
  let Ω := cutSlots ℚ Q n C
  let mkC : ∀ j, (Σ p, ((C j).X p).ι) → ComplexSummand (C j) :=
    fun j x => ⟨⟨x.1, not_isZero_of_summand x.2⟩, x.2⟩
  let slots : Q.State × (∀ j, Σ p, ((C j).X p).ι) → ∀ i, ComplexSummand (Ω i) := fun y i =>
    match i with
    | Sum.inl c => (φ c).symm (y.1 c)
    | Sum.inr j => mkC j (y.2 j)
  let Φ : (Σ r, ((cutCableComplex e n hn cut C hC).X r).ι) ≃
      Q.State × ∀ j, Σ p, ((C j).X p).ι :=
    { toFun := fun w => (fun c => φ c (w.2.1 (toLex (Sum.inl c))),
        fun j => ⟨(w.2.1 (toLex (Sum.inr j))).1, (w.2.1 (toLex (Sum.inr j))).2⟩)
      invFun := fun y => ⟨_, ⟨slots y, rfl⟩⟩
      left_inv := fun w => by
        have hx : slots (fun c => φ c (w.2.1 (toLex (Sum.inl c))),
            fun j => ⟨(w.2.1 (toLex (Sum.inr j))).1, (w.2.1 (toLex (Sum.inr j))).2⟩) = w.2.1 := by
          funext i
          rcases i with c | j
          · exact (φ c).symm_apply_apply _
          · rfl
        refine Sigma.subtype_ext ?_ hx
        exact (congrArg (fun f : ∀ i, ComplexSummand (Ω i) => ∑ i, ((f i).1 : ℤ)) hx).trans w.2.2
      right_inv := fun y => by
        refine Prod.ext (funext fun c => ?_) rfl
        exact (φ c).apply_symm_apply _ }
  refine ⟨Φ, fun w => ?_⟩
  let X : ∀ i, ShiftedDotted ℚ (ArcDiagram.cutSizes (fun _ => 4) n i) := fun i =>
    ((Ω i).X (w.2.1 i).1).X (w.2.1 i).2
  have hX : ∀ c, X (toLex (Sum.inl c)) = ShiftedDotted.of ℚ (crossingSmoothing (Q.oddOver c)
      ((Φ w).1 c)) (bif (Φ w).1 c then 1 else 0) := fun c =>
    crossingBracket_summand ℚ _ _ (hφ c _)
  have hsum : ∀ f : Fin Q.numCrossings ⊕ₗ Fin k → ℤ,
      ∑ i, f i = (∑ c, f (toLex (Sum.inl c))) + ∑ j, f (toLex (Sum.inr j)) := fun f =>
    (Equiv.sum_comp toLex f).symm.trans (Fintype.sum_sum_type _)
  have hcard : ∀ s : Q.State, ∑ c, (bif s c then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun c => s c = true).card : ℤ) := fun s => by
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun c _ => by cases s c <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · refine w.2.2.symm.trans ((hsum _).trans ?_)
    rw [← hcard]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => hφ c _) rfl
  · show ∑ i, (X i).obj.shift = _
    refine (hsum _).trans ?_
    rw [← hcard]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => ?_) rfl
    rw [hX]
    rfl
  · show ((cutCable e n hn cut).smoothing fun i => (X i).smoothing).loopCount = _
    rw [(cutCable e n hn cut).loopCount_smoothing (fun i => (X i).smoothing)
      (stateSlots Q (Φ w).1 fun j => (X (toLex (Sum.inr j))).smoothing.toDiagram)]
    · refine congrArg₂ (· + ·) rfl ?_
      rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type, Finset.sum_eq_zero fun c _ => ?_, zero_add]
      · rfl
      · rw [hX]
        rfl
    · intro i
      rcases i with c | j
      · show (X (toLex (Sum.inl c))).smoothing.pair = _
        rw [hX]
        rfl
      · refine funext fun q => ?_
        simp [stateSlots, Smoothing.ofDiagram, Smoothing.toDiagram, X]
        rfl
    · intro i
      rcases i with c | j
      · exact Fintype.card_fin 0
      · exact Fintype.card_fin 0

end PD

end Diagram
