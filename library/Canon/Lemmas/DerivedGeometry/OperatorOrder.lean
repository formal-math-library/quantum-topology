/-
Differential operators on quasi-compact opens have bounded order.
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf

/-!
# The order of a differential operator on a quasi-compact open

The order of a sheaf differential operator is bounded near every point by definition. The bound
is local: an operator on the sections of `V` has order at most `n` as soon as it has so on the
members of an open cover of `V`. So on a quasi-compact open it has finite order.

## Main results

* `DerivedGeometry.isDifferentialOperatorLE_of_cover`
* `DerivedGeometry.exists_isDifferentialOperatorLE_of_isCompact`
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- Two functions that agree on the members of a cover are equal. -/
theorem eq_of_restrictSections_eq {ι : Type u} {V : X.left.Opens} (T : ι → X.left.Opens)
    (hT : ∀ i, T i ≤ V) (hcover : V ≤ iSup T) (s t : Γ(X.left, V))
    (h : ∀ i, restrictSections X (hT i) s = restrictSections X (hT i) t) : s = t :=
  X.left.sheaf.eq_of_locally_eq' T V (fun i => homOfLE (hT i)) hcover s t h

/-- A family of endomorphisms of sections that commutes with restriction and has order at most
`n` on every open inside a member of a cover has order at most `n`. -/
theorem isDifferentialOperatorLE_of_cover {U : X.left.Opens} (n : ℕ) (Q : SectionwiseEnd X U)
    (hQ : ∀ (V W : {V : X.left.Opens // V ≤ U}) (h : W.1 ≤ V.1) (s : Γ(X.left, V.1)),
      restrictSections X h (Q V s) = Q W (restrictSections X h s))
    {ι : Type u} (T : ι → X.left.Opens) (V : {V : X.left.Opens // V ≤ U})
    (hT : ∀ i, T i ≤ V.1) (hcover : V.1 ≤ iSup T)
    (h : ∀ i, IsDifferentialOperatorLE Γ(X.left, T i) n (Q ⟨T i, (hT i).trans V.2⟩)) :
    IsDifferentialOperatorLE Γ(X.left, V.1) n (Q V) := by
  suffices key : ∀ (n : ℕ) (P : SectionwiseEnd X V.1),
      (∀ (A B : {A : X.left.Opens // A ≤ V.1}) (h : B.1 ≤ A.1) (s : Γ(X.left, A.1)),
        restrictSections X h (P A s) = P B (restrictSections X h s)) →
      (∀ i, IsDifferentialOperatorLE Γ(X.left, T i) n (P ⟨T i, hT i⟩)) →
      IsDifferentialOperatorLE Γ(X.left, V.1) n (P ⟨V.1, le_rfl⟩) from
    key n (fun A => Q ⟨A.1, A.2.trans V.2⟩)
      (fun A B h s => hQ ⟨A.1, A.2.trans V.2⟩ ⟨B.1, B.2.trans V.2⟩ h s) h
  intro n
  induction n with
  | zero =>
    intro P hP hn a m
    refine eq_of_restrictSections_eq X T hT hcover _ _ fun i => ?_
    have e := hn i (restrictSections X (hT i) a) (restrictSections X (hT i) m)
    simp only [smul_eq_mul] at e ⊢
    rw [map_mul (restrictSections X (hT i)) a, hP ⟨V.1, le_rfl⟩ ⟨T i, hT i⟩ (hT i),
      hP ⟨V.1, le_rfl⟩ ⟨T i, hT i⟩ (hT i), map_mul (restrictSections X (hT i)) a]
    exact e
  | succ n ih =>
    intro P hP hn a
    have := ih (fun A => scalarCommutator (P A) (restrictSections X A.2 a))
      (fun A B h s => by
        simp only [scalarCommutator_apply, map_sub, smul_eq_mul, map_mul, hP A B h,
          restrictSections_restrictSections])
      (fun i => hn i (restrictSections X (hT i) a))
    simpa using this

/-- On a quasi-compact open a differential operator has finite order. -/
theorem exists_isDifferentialOperatorLE_of_isCompact {U : X.left.Opens}
    (P : differentialOperatorsOn X U) (V : {V : X.left.Opens // V ≤ U})
    (hV : IsCompact (V.1 : Set X.left)) :
    ∃ n, IsDifferentialOperatorLE Γ(X.left, V.1) n (P.1 V) := by
  have hloc : ∀ x : (V.1 : Set X.left), ∃ W : X.left.Opens, x.1 ∈ W ∧ ∃ n : ℕ,
      ∀ T : {T : X.left.Opens // T ≤ U}, T.1 ≤ W →
        IsDifferentialOperatorLE Γ(X.left, T.1) n (P.1 T) :=
    fun x => P.2.2 x.1 (V.2 x.2)
  choose W hW n hn using hloc
  obtain ⟨t, ht⟩ := hV.elim_finite_subcover (fun x => (W x : Set X.left)) (fun x => (W x).2)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩
  refine ⟨t.sup n, isDifferentialOperatorLE_of_cover X _ P.1 P.2.1
    (fun x : {x // x ∈ t} => V.1 ⊓ W x.1) V (fun _ => inf_le_left) ?_ fun x => ?_⟩
  · intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hy, hyx⟩
  · exact (hn x.1 ⟨_, inf_le_left.trans V.2⟩ inf_le_right).mono (Finset.le_sup x.2)

end DerivedGeometry
