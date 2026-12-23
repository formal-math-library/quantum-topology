import Canon.AlgebraicTopology.Spectrum.Diagram.Linear

open unitInterval ContinuousMap

namespace HomotopySquareEmptyApex

/-- The square `∅ → ∗`, `∅ → ∗`, `∗ → {true, false}` at `true`, `∗ → {true, false}` at `false`
is homotopy cocartesian: the comparison map from the double mapping cylinder `∗ ⊔ ∗` to
`{true, false}` is a homeomorphism, hence a weak homotopy equivalence. -/
theorem isHomotopyPushout_emptyApex :
    IsHomotopyPushout (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit))
      (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit))
      (ContinuousMap.const Unit true) (ContinuousMap.const Unit false) := by
  have key : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (φ : C(P, Q))
      (ψ : C(Q, P)), (∀ x, ψ (φ x) = x) → (∀ y, φ (ψ y) = y) → φ.IsWeakHomotopyEquiv := by
    intro P Q _ _ φ ψ hgf hfg
    refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨γ⟩ := Quotient.exact h
      exact Quotient.sound ⟨(γ.map ψ.continuous).cast (hgf x).symm (hgf y).symm⟩
    · rintro ⟨y⟩
      exact ⟨ZerothHomotopy.mk (ψ y), congrArg ZerothHomotopy.mk (hfg y)⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      obtain ⟨H⟩ := Quotient.exact h
      refine Quotient.sound ⟨(H.compContinuousMap ψ).cast ?_ ?_⟩ <;>
        exact ContinuousMap.ext fun t => hgf _
    · rintro ⟨p⟩
      exact ⟨Quot.mk _ ⟨ψ.comp p.1, fun t ht => (congrArg ψ (p.2 t ht)).trans (hgf a)⟩,
        congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩
  refine ⟨ContinuousMap.ext fun e => e.elim, key _
    ⟨fun b => if b then Quot.mk _ (.inl ()) else Quot.mk _ (.inr (.inr ())),
      continuous_of_discreteTopology⟩ ?_ ?_⟩
  · intro m
    induction m using Quot.ind with
    | mk m =>
      rcases m with ⟨⟩ | ⟨e, _⟩ | ⟨⟩
      · rfl
      · exact e.elim
      · rfl
  · intro b
    cases b <;> rfl

/-- The square `∅ → ∗`, `∅ → ∗`, `∗ → {true, false}` at `true`, `∗ → {true, false}` at `false`
is homotopy cartesian: its double mapping path space is empty, as a path in the discrete space
`{true, false}` is constant, so the comparison map is one between empty spaces. -/
theorem isHomotopyPullback_emptyApex :
    IsHomotopyPullback (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit))
      (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit))
      (ContinuousMap.const Unit true) (ContinuousMap.const Unit false) := by
  have hP : HomotopyPullback (ContinuousMap.const Unit true) (ContinuousMap.const Unit false) →
      False := by
    rintro ⟨⟨γ, x, b⟩, h0, h1⟩
    have hc := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
    have h0' : γ 0 = true := h0
    have h1' : γ 1 = false := h1
    rw [h0', h1'] at hc
    exact Bool.noConfusion hc
  refine ⟨ContinuousMap.ext fun e => e.elim, ⟨fun a _ _ => ?_, fun c => ?_⟩, fun _ e => e.elim⟩
  · obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact e.elim
  · obtain ⟨p, rfl⟩ := ZerothHomotopy.mk_surjective c
    exact (hP p).elim

/-- The square above is no square of based spaces: there are no points `a`, `x`, `b`, `y` of its
four corners such that `i`, `f`, `g`, `j` carry basepoints to basepoints (`i a = x`, `f a = b`,
`g x = y`, `j b = y`), since its apex `∅` has no point. -/
theorem emptyApex_not_based :
    ¬ ∃ (a : Empty) (x : Unit) (b : Unit) (y : Bool),
      (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit)) a = x ∧
      (⟨fun e => e.elim, continuous_of_discreteTopology⟩ : C(Empty, Unit)) a = b ∧
      ContinuousMap.const Unit true x = y ∧ ContinuousMap.const Unit false b = y :=
  fun ⟨a, _⟩ => a.elim

/-- Even without its apex the square cannot be based: no points `x` of `X` and `b` of `B` have
the same image under `g = true` and `j = false`. -/
theorem emptyApex_cospan_not_based :
    ¬ ∃ (x : Unit) (b : Unit),
      ContinuousMap.const Unit true x = ContinuousMap.const Unit false b := by
  rintro ⟨x, b, h⟩
  exact Bool.noConfusion h

/-- The printed case, for contrast: the square of based spaces `∗ = ∗`, `∗ → {true, false}` at
`true` twice, is homotopy cartesian, its double mapping path space being the single constant loop
at `true`; unlike the square above, it is based at `∗`, `∗`, `∗`, `true`. -/
theorem isHomotopyPullback_basedTwin :
    IsHomotopyPullback (ContinuousMap.id Unit) (ContinuousMap.id Unit)
      (ContinuousMap.const Unit true) (ContinuousMap.const Unit true) ∧
    ∃ (a : Unit) (x : Unit) (b : Unit) (y : Bool), ContinuousMap.id Unit a = x ∧
      ContinuousMap.id Unit a = b ∧ ContinuousMap.const Unit true x = y ∧
      ContinuousMap.const Unit true b = y := by
  refine ⟨?_, ⟨(), (), (), true, rfl, rfl, rfl, rfl⟩⟩
  have key : ∀ {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q] (φ : C(P, Q))
      (ψ : C(Q, P)), (∀ x, ψ (φ x) = x) → (∀ y, φ (ψ y) = y) → φ.IsWeakHomotopyEquiv := by
    intro P Q _ _ φ ψ hgf hfg
    refine ⟨⟨?_, ?_⟩, fun k a => ⟨?_, ?_⟩⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      obtain ⟨γ⟩ := Quotient.exact h
      exact Quotient.sound ⟨(γ.map ψ.continuous).cast (hgf x).symm (hgf y).symm⟩
    · rintro ⟨y⟩
      exact ⟨ZerothHomotopy.mk (ψ y), congrArg ZerothHomotopy.mk (hfg y)⟩
    · rintro ⟨p⟩ ⟨q⟩ h
      obtain ⟨H⟩ := Quotient.exact h
      refine Quotient.sound ⟨(H.compContinuousMap ψ).cast ?_ ?_⟩ <;>
        exact ContinuousMap.ext fun t => hgf _
    · rintro ⟨p⟩
      exact ⟨Quot.mk _ ⟨ψ.comp p.1, fun t ht => (congrArg ψ (p.2 t ht)).trans (hgf a)⟩,
        congrArg (Quot.mk _) (GenLoop.ext _ _ fun t => hfg _)⟩
  refine ⟨rfl, key _ (ContinuousMap.const _ ()) (fun _ => rfl) fun p => ?_⟩
  have hγ : ∀ t : I, p.1.1 t = true := fun t =>
    (PreconnectedSpace.constant inferInstance p.1.1.continuous (x := t) (y := 0)).trans p.2.1
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (hγ t).symm) rfl)

end HomotopySquareEmptyApex
