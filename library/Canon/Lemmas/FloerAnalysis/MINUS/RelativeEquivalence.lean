/-
Equivalence of minus complexes for relative gradings.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HS.EntryProjection
import Canon.Lemmas.FloerAnalysis.MINUS.MoveChain
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Equivalence up to shifts of the gradings

A move of diagrams knows nothing of normalisations: it gives, for gradings that change along
classes as the index and the multiplicities say, an equivalence after shifting both gradings of
one side by constants.  This relation is symmetric and transitive.  It carries the normalisation
by the top class and the symmetry of the hat homology to the other side, so it gives
corresponding complexes.

## Main definitions

* `FloerAnalysis.DoublyPointed.IsRelativeGrading`: gradings up to shifts.
* `FloerAnalysis.DoublyPointed.AreRelativelyEquivalent`: equivalence up to shifts.

## Main results

* `FloerAnalysis.FilteredHomotopyEquivalent.shift`: both sides shifted alike.
* `FloerAnalysis.DoublyPointed.AreRelativelyEquivalent.symm`, `.trans`.
-/

open Set
open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis

section Shift

variable {l : ℕ} {ι : Type*} [DecidableEq ι] {comp : Fin l → ι} {G G' : Type*} {M : G → ℤ}
  {A : G → ι → ℚ} {M' : G' → ℤ} {A' : G' → ι → ℚ}

/-- The pieces of a shifted grading are the pieces, renumbered. -/
theorem maslovPiece_shift (a e : ℤ) :
    maslovPiece (l := l) (fun x => M x - a) e = maslovPiece M (e + a) := by
  ext c
  simp only [MinusLaws.mem_maslovPiece_iff]
  exact forall_congr' fun x => forall₂_congr fun m _ => by omega

/-- The levels of a shifted grading are the levels, renumbered. -/
theorem alexanderLevel_shift (b s : ι → ℚ) :
    alexanderLevel comp (fun x => A x - b) s = alexanderLevel comp A (s + b) := by
  ext c
  simp only [MinusLaws.mem_alexanderLevel_iff, Pi.sub_apply, Pi.add_apply]
  exact forall_congr' fun x => forall₂_congr fun m _ => forall_congr' fun j => by
    constructor <;> intro h <;> linarith

/-- A filtered complex stays one when the gradings are shifted. -/
theorem isFilteredComplex_shift [Finite G]
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    (h : Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ) (a : ℤ) (b : ι → ℚ) :
    Grid.IsFilteredComplex (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece fun x => M x - a) (alexanderLevel comp fun x => A x - b) δ := by
  have := Fintype.ofFinite G
  refine MinusLaws.isFilteredComplex _ comp _ δ (fun x y m hm => ?_) (fun x y m hm j => ?_)
    h.d_comp_d
  · have := MinusLaws.mem_maslovPiece_iff.1
      (h.d_mem_grade _ _ (single_mem_maslovPiece x)) y m hm
    omega
  · have := MinusLaws.mem_alexanderLevel_iff.1
      (h.d_mem_level _ _ (single_mem_alexanderLevel x)) y m hm j
    simp only [Pi.sub_apply]
    linarith

/-- An equivalence stays one when both sides are shifted alike. -/
theorem FilteredHomotopyEquivalent.shift [Finite G] [Finite G']
    {δ : (G →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G →₀ MvPolynomial (Fin l) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin l) (ZMod 2)) →ₗ[MvPolynomial (Fin l) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin l) (ZMod 2))}
    (e : FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
      (alexanderLevel comp A) δ (maslovPiece M') (alexanderLevel comp A') δ') (a : ℤ) (b : ι → ℚ) :
    FilteredHomotopyEquivalent (fun i : Fin l => Pi.single (comp i) (1 : ℚ))
      (maslovPiece fun x => M x - a) (alexanderLevel comp fun x => A x - b) δ
      (maslovPiece fun x => M' x - a) (alexanderLevel comp fun x => A' x - b) δ' := by
  obtain ⟨h, h', φ, ψ, H, H', f1, g1, u1, v1, f2, g2, u2, v2, rest⟩ := e
  refine ⟨isFilteredComplex_shift h a b, isFilteredComplex_shift h' a b, φ, ψ, H, H', ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, rest⟩
  · intro e c hc
    rw [maslovPiece_shift] at hc ⊢
    exact f1 _ c hc
  · intro e c hc
    rw [maslovPiece_shift] at hc ⊢
    exact g1 _ c hc
  · intro e c hc
    rw [maslovPiece_shift] at hc ⊢
    rw [add_right_comm]
    exact u1 _ c hc
  · intro e c hc
    rw [maslovPiece_shift] at hc ⊢
    rw [add_right_comm]
    exact v1 _ c hc
  all_goals intro s c hc; rw [alexanderLevel_shift] at hc ⊢
  exacts [f2 _ c hc, g2 _ c hc, u2 _ c hc, v2 _ c hc]

end Shift

namespace DoublyPointed

/-- Gradings up to shifts: along every class they change by `μ - 2 n_w` and by `n_z - n_w`. -/
def IsRelativeGrading (P : DoublyPointed) (M : P.D.Generator → ℤ)
    (A : P.D.Generator → Fin 1 → ℚ) : Prop :=
  (∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ : ℤ)
    (nw : Fin 1 → ℤ),
    HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ →
    (∀ i, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper)
      (P.D.w P.m) φ (nw i)) →
    M x - M y = maslovDifference μ nw) ∧
  ∀ (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (j : Fin 1)
    (nw nz : Fin 1 → ℤ),
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) (P.D.w P.m) φ (nw i)) →
    (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P.D.lower)
      (range ∘ P.D.upper) P.z φ (nz i)) →
    A x j - A y j = alexanderDifference id nw nz j

/-- Gradings of the minus complex are relative gradings. -/
theorem IsKnotGrading.isRelativeGrading {P : DoublyPointed} {J : P.Path}
    {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin 1 → ℚ} (h : P.IsKnotGrading J M A) :
    P.IsRelativeGrading M A :=
  ⟨h.1, h.2.1⟩

/-- Shifted relative gradings are relative gradings. -/
theorem IsRelativeGrading.shift {P : DoublyPointed} {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin 1 → ℚ} (h : P.IsRelativeGrading M A) (a : ℤ) (b : Fin 1 → ℚ) :
    P.IsRelativeGrading (fun x => M x - a) (fun x => A x - b) :=
  ⟨fun x y φ μ nw hμ hn => (sub_sub_sub_cancel_right _ _ _).trans (h.1 x y φ μ nw hμ hn),
    fun x y φ j nw nz hw hz => (sub_sub_sub_cancel_right (A x j) (A y j) (b j)).trans
      (h.2 x y φ j nw nz hw hz)⟩

/-- The minus complexes are equivalent up to shifts, for all relative gradings. -/
def AreRelativelyEquivalent (P : DoublyPointed) (J : P.Path) (Q : DoublyPointed) (J' : Q.Path) :
    Prop :=
  ∀ M A, P.IsRelativeGrading M A → ∀ M' A', Q.IsRelativeGrading M' A' →
    ∃ (a : ℤ) (b : Fin 1 → ℚ), FilteredHomotopyEquivalent
      (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M) (alexanderLevel id A) (P.differential J)
      (maslovPiece fun x => M' x - a) (alexanderLevel id fun x => A' x - b) (Q.differential J')

variable {P Q R : DoublyPointed} {J : P.Path} {J' : Q.Path} {J'' : R.Path}

/-- The equivalence up to shifts is symmetric. -/
theorem AreRelativelyEquivalent.symm (h : P.AreRelativelyEquivalent J Q J') :
    Q.AreRelativelyEquivalent J' P J := fun M' A' hQ M A hP => by
  obtain ⟨a, b, e⟩ := h M A hP M' A' hQ
  have := P.D.finite_generator
  have := Q.D.finite_generator
  have he := (e.shift (comp := (id : Fin 1 → Fin 1)) (-a) (-b)).symm
  beta_reduce at he
  rw [show (fun x => M' x - a - -a) = M' from funext fun x => by ring,
    show (fun x => A' x - b - -b) = A' from funext fun x => by abel] at he
  exact ⟨-a, -b, he⟩

/-- The equivalence up to shifts is transitive through a diagram with relative gradings. -/
theorem AreRelativelyEquivalent.trans (h : P.AreRelativelyEquivalent J Q J')
    (h' : Q.AreRelativelyEquivalent J' R J'') (hQ : ∃ M A, Q.IsRelativeGrading M A) :
    P.AreRelativelyEquivalent J R J'' := fun M A hP M'' A'' hR => by
  obtain ⟨M', A', hQ⟩ := hQ
  obtain ⟨a, b, e⟩ := h M A hP M' A' hQ
  obtain ⟨a', b', e'⟩ := h' M' A' hQ M'' A'' hR
  have := Q.D.finite_generator
  have := R.D.finite_generator
  have he := e'.shift (comp := (id : Fin 1 → Fin 1)) a b
  beta_reduce at he
  rw [show (fun x => M'' x - a' - a) = fun x => M'' x - (a' + a) from funext fun x => by ring,
    show (fun x => A'' x - b' - b) = fun x => A'' x - (b' + b) from funext fun x => by abel] at he
  exact ⟨a' + a, b' + b, e.trans he⟩

end DoublyPointed

end FloerAnalysis
