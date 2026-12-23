/-
Proof: the limit of the complexes of the full twists exists and is idempotent.
-/
import Canon.Lemmas.FurtherTheorems.TwistLimit.ConeOrder
import Canon.FurtherTheorems.TwistLimit.Statements

/-!
# The limit of the torus braids: proof

Every chain map between the complexes of consecutive numbers of full twists that is an isomorphism
in degree `0` has a cone as small as the special maps have.  For every sequence of such maps a
categorified projector is a limit, and all limits are homotopy equivalent.
-/

open CategoryTheory HomologicalComplex BarNatan FoamCat FurtherTheorems.SequenceLimit

namespace FurtherTheorems.TwistLimit

/-- **The limit of the torus braids is idempotent.**

Route: the complex of a braid has the identity tangle once, in degree `0`, and turnbacks below by
`BarNatan.exists_identity_braidWordComplex`, and the connecting maps are `exists_hom_twistKom`.
Turnbacks on full twists are homologically small by `isContractibleOn_top_twistKom`, as a cap passes
through a full twist, `BarNatan.TwistSlide.slide_fullTwist_pow`; so the cones have the order of the
source, `le_homologicalOrder_mappingCone`.  Limits are unique by
`IsSequenceLimit.nonempty_homotopyEquiv`.
Departures: the bound on the cones holds for every map that is an isomorphism in degree `0` and is
not read off from a special map.  The limit does not come from the Cauchy property of the sequence:
the bar complex of the turnbacks, a projector by `BarNatan.exists_isCategorifiedProjector_cochain`,
is a limit by `isSequenceLimit_projector`, and caps, cups and composition act on every limit as on
it. -/
theorem twistLimit_idempotent_proved (n : ℕ) :
    (∃ f : ∀ m : ℕ, twistComplex ℤ n m ⟶ twistComplex ℤ n (m + 1 : ℕ), ∀ m, IsIso ((f m).f 0) ∧
      ((2 * m * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f m))) ∧
    ∀ f : ∀ m : ℕ, twistComplex ℤ n m ⟶ twistComplex ℤ n (m + 1 : ℕ),
      (∀ m, IsIso ((f m).f 0) ∧ ((2 * m * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone (f m))) →
      (∃ P, boundedAbove P ∧ IsSequenceLimit (fun m : ℕ => twistComplex ℤ n m) f P) ∧
      ∀ (P : CochainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ) (hP : boundedAbove P),
        IsSequenceLimit (fun m : ℕ => twistComplex ℤ n m) f P →
          IsContractibleUnderTurnbacks (Or.inl rfl) P hP ∧
          Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) P P hP hP) P) := by
  refine ⟨?_, fun f hf => ?_⟩
  · choose f hf using exists_hom_twistKom (R := ℤ) (n := n)
    exact ⟨f, fun m => ⟨(hf m).1, le_homologicalOrder_mappingCone (f m) (hf m).1⟩⟩
  obtain ⟨B, hB, -⟩ := exists_isCategorifiedProjector_cochain ℤ n
  have bounded := hB.boundedAbove
  have limit : IsSequenceLimit (fun m : ℕ => twistComplex ℤ n m) f B :=
    isSequenceLimit_projector (B := ⟨B, bounded⟩) hB f fun m => (hf m).1
  refine ⟨⟨B, bounded, limit⟩, fun P hP hlim => ?_⟩
  -- a limit is the projector up to homotopy, also in stacks
  obtain ⟨e⟩ := hlim.nonempty_homotopyEquiv limit
  obtain ⟨square⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) hP hP bounded bounded ⟨e⟩ ⟨e⟩
  obtain ⟨idem⟩ := hB.idempotent
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, ⟨(square.trans idem).trans e.symm⟩⟩
  · obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl)
      (boundedAbove_diagramComplex ℤ _ _) bounded (boundedAbove_diagramComplex ℤ _ _) hP
      ⟨.refl _⟩ ⟨e.symm⟩
    exact FurtherNotions.isContractibleComplex_of_homotopyEquiv E (hB.cap_contractible i hi)
  · obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (Or.inl rfl) bounded
      (boundedAbove_diagramComplex ℤ _ _) hP (boundedAbove_diagramComplex ℤ _ _)
      ⟨e.symm⟩ ⟨.refl _⟩
    exact FurtherNotions.isContractibleComplex_of_homotopyEquiv E (hB.cup_contractible i hi)

end FurtherTheorems.TwistLimit
