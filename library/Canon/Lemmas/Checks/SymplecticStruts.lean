import Canon.FiniteTypeFoundations.SymplecticJacobi.Matching
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.MatchingBracket

/-!
# Symplectic Jacobi diagrams and struts

The space `A(H)` is formed from all diagrams with legs coloured by `H`, those with a strut
component being set to zero. As AS, IHX and the linearity in the colours relate diagrams with a
strut component to such diagrams only, `A(H)` is the span of the diagrams without strut component
in the space of all diagrams.

## Main definitions

* `Checks.SymplecticStruts.WithStruts H`: the combinations of all coloured diagrams modulo AS, IHX
  and linearity in the colours.
* `Checks.SymplecticStruts.strutless H`: the span of the diagrams without strut component in it.

## Main results

* `Checks.SymplecticStruts.exists_linearEquiv_strutless`: this span is `A(H)`.
* `Checks.SymplecticStruts.matchingSum_eq_zero`: the sum over the matchings of two diagrams is
  zero when one of them has a strut component.
-/

open FiniteTypeFoundations FiniteTypeFoundations.SymplecticJacobi Jacobi

noncomputable section

namespace Checks.SymplecticStruts

variable (H : Type) [AddCommGroup H] [Module ℚ H]

/-- The relations on all coloured diagrams: renamed points carry their colours along, and a
diagram is linear in the colour of each point. -/
def allRelators : Set (Coloured H) :=
  {x | ∃ (m m' : ℕ) (e : Fin m ≃ Fin m') (c : Fin m' → H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured c (Jacobi.Space.relabelLegs ℚ e y) - coloured (c ∘ e) y} ∪
  {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (a b : H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured (Function.update c l (a + b)) y - coloured (Function.update c l a) y
        - coloured (Function.update c l b) y} ∪
  {x | ∃ (m : ℕ) (c : Fin m → H) (l : Fin m) (r : ℚ) (a : H) (y : Jacobi.Space ℚ (Fin m)),
      x = coloured (Function.update c l (r • a)) y - r • coloured (Function.update c l a) y}

/-- The combinations of all diagrams with legs coloured by `H`, struts included, modulo AS, IHX
and linearity in the colours. -/
abbrev WithStruts : Type := Coloured H ⧸ Submodule.span ℚ (allRelators H)

variable {H}

/-- The class of a coloured diagram among all diagrams. -/
def cls {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (c : Fin m → H) : WithStruts H :=
  Submodule.mkQ _ (coloured c (Jacobi.Space.of ℚ n D))

variable (H) in
/-- The span of the diagrams without strut component. -/
def strutless : Submodule ℚ (WithStruts H) :=
  Submodule.span ℚ {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H),
    D.LegsOnVertices ∧ x = cls D c}

variable (H) in
open Classical in
/-- The projection that leaves out the diagrams with a strut component. -/
def leaveOut : Coloured H →ₗ[ℚ] Coloured H :=
  DirectSum.toModule ℚ _ _ fun p => (coloured p.2).comp strutFree

omit [AddCommGroup H] [Module ℚ H] in
/-- Leaving out the struts keeps the colours: diagrams coloured by `c` go to those among them
without struts, coloured by `c`. -/
theorem leaveOut_coloured {m : ℕ} (c : Fin m → H) (y : Jacobi.Space ℚ (Fin m)) :
    leaveOut H (coloured c y) = coloured c (strutFree y) := by
  classical
  exact DirectSum.toModule_lof (M := fun p : Σ m : ℕ, Fin m → H => Jacobi.Space ℚ (Fin p.1))
    ℚ (φ := fun p => (coloured p.2).comp strutFree) ⟨m, c⟩ y

/-- The relations without struts are among those with struts set to zero. -/
theorem allRelators_subset : allRelators H ⊆ relators H := by
  rintro x ((h | h) | h)
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- Leaving out the struts turns relations into relations in which no strut occurs. -/
theorem leaveOut_mem {x : Coloured H} (hx : x ∈ Submodule.span ℚ (relators H)) :
    leaveOut H x ∈ Submodule.span ℚ (allRelators H) := by
  have hle : Submodule.span ℚ (relators H) ≤
      (Submodule.span ℚ (allRelators H)).comap (leaveOut H) := Submodule.span_le.2 ?_
  · exact hle hx
  rintro x (((⟨m, m', e, c, y, rfl⟩ | ⟨n, m, D, c, hD, rfl⟩) | ⟨m, c, l, a, b, y, rfl⟩) |
      ⟨m, c, l, r, a, y, rfl⟩)
  · refine Submodule.subset_span (Or.inl (Or.inl ⟨m, m', e, c, strutFree y, ?_⟩))
    rw [map_sub, leaveOut_coloured, leaveOut_coloured, strutFree_relabelLegs]
  · change leaveOut H _ ∈ Submodule.span ℚ (allRelators H)
    rw [leaveOut_coloured, strutFree_of, if_neg hD, map_zero]
    exact zero_mem _
  · refine Submodule.subset_span (Or.inl (Or.inr ⟨m, c, l, a, b, strutFree y, ?_⟩))
    rw [map_sub, map_sub, leaveOut_coloured, leaveOut_coloured, leaveOut_coloured]
  · refine Submodule.subset_span (Or.inr ⟨m, c, l, r, a, strutFree y, ?_⟩)
    rw [map_sub, map_smul, leaveOut_coloured, leaveOut_coloured]

/-- A combination of diagrams differs from the one with the struts left out by struts. -/
theorem mk_leaveOut (x : Coloured H) :
    SymplecticJacobi.Space.mk (leaveOut H x) = SymplecticJacobi.Space.mk x := by
  classical
  refine LinearMap.congr_fun (f := SymplecticJacobi.Space.mk.comp (leaveOut H))
    (g := SymplecticJacobi.Space.mk) ?_ x
  refine DirectSum.linearMap_ext ℚ fun p => Jacobi.Space.hom_ext fun n D => ?_
  change SymplecticJacobi.Space.mk (leaveOut H (coloured p.2 (Jacobi.Space.of ℚ n D))) =
    SymplecticJacobi.Space.ofFin D p.2
  rw [leaveOut_coloured, strutFree_of]
  split_ifs with h
  · rfl
  · rw [map_zero, map_zero, SymplecticJacobi.Space.ofFin_eq_zero h]

variable (H) in
/-- The map from `A(H)` to the space of all coloured diagrams that leaves out the struts. -/
def inclusion : SymplecticJacobi.Space H →ₗ[ℚ] WithStruts H :=
  Submodule.mapQ _ _ (leaveOut H) fun _ hx => leaveOut_mem hx

/-- A coloured diagram without strut component goes from `A(H)` to its class among all diagrams. -/
theorem inclusion_ofFin {n m : ℕ} {D : Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices)
    (c : Fin m → H) : inclusion H (SymplecticJacobi.Space.ofFin D c) = cls D c := by
  change Submodule.mkQ _ (leaveOut H (coloured c (Jacobi.Space.of ℚ n D))) = cls D c
  rw [leaveOut_coloured, strutFree_of, if_pos hD]
  rfl

/-- The map from `A(H)` to the space of all coloured diagrams is injective. -/
theorem injective_inclusion : Function.Injective (inclusion H) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := SymplecticJacobi.Space.mk_surjective x
  have h : leaveOut H y ∈ Submodule.span ℚ (allRelators H) :=
    (Submodule.Quotient.mk_eq_zero _).1 hx
  rw [← mk_leaveOut]
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_mono allRelators_subset h)

/-- The image of `A(H)` in the space of all coloured diagrams is the span of the diagrams without
strut component. -/
theorem range_inclusion : LinearMap.range (inclusion H) = strutless H := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨x, rfl⟩
    induction x using SymplecticJacobi.Space.induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hof n m D c =>
      by_cases hD : D.LegsOnVertices
      · exact Submodule.subset_span ⟨n, m, D, c, hD, inclusion_ofFin hD c⟩
      · rw [SymplecticJacobi.Space.ofFin_eq_zero hD, map_zero]
        exact zero_mem _
    | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
    | hsmul r x hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  · rintro _ ⟨n, m, D, c, hD, rfl⟩
    exact ⟨_, inclusion_ofFin hD c⟩

variable (H) in
/-- **Setting the diagrams with a strut component to zero is leaving them out**: `A(H)` is the
span of the diagrams without strut component in the space of all coloured diagrams. -/
theorem exists_linearEquiv_strutless : ∃ e : SymplecticJacobi.Space H ≃ₗ[ℚ] strutless H,
    ∀ (n m : ℕ) (D : Diagram (Fin n) (Fin m)) (c : Fin m → H), D.LegsOnVertices →
      (e (SymplecticJacobi.Space.ofFin D c) : WithStruts H) = cls D c :=
  ⟨(LinearEquiv.ofInjective _ injective_inclusion).trans (LinearEquiv.ofEq _ _ range_inclusion),
    fun _ _ _ c hD => inclusion_ofFin hD c⟩

/-- The sum over the matchings of two diagrams is zero when one of them has a strut component. -/
theorem matchingSum_eq_zero (ω : H →ₗ[ℚ] H →ₗ[ℚ] ℚ) (r : ℕ) {n m n' m' : ℕ}
    {D : Diagram (Fin n) (Fin m)} (c : Fin m → H) {E : Diagram (Fin n') (Fin m')}
    (d : Fin m' → H) (h : ¬(D.LegsOnVertices ∧ E.LegsOnVertices)) :
    SymplecticJacobi.Space.matchingSum ω r D c E d = 0 := by
  refine Finset.sum_eq_zero fun P _ => ?_
  rw [SymplecticJacobi.Space.strutFree_cls_sum_eq_zero D E h, map_zero, smul_zero, ite_self]

end Checks.SymplecticStruts

end
