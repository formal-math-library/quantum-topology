import Canon.AlgebraicTopology.Chromatic.HoSpectra
import Canon.AlgebraicTopology.StableHomotopy.ExtendedSupercohomology.Sanity

/-!
# Tests for the spectrum of a cohomology theory

A spectrum represents at most one cohomology theory, its homotopy groups are the coefficient groups
of the theory, and the product with the class of the circle is the suspension isomorphism.
-/

namespace ComplementaryLemmas.RepresentsTheory

universe u

open CategoryTheory ExtendedSupercohomology Limits Opposite SequentialSpectrum

variable {E E' : MultiplicativeCohomologyTheory.{u}} {S S' : SequentialSpectrum.{u}}

/-- A spectrum represents at most one cohomology theory. -/
theorem nonempty_iso (h : RepresentsTheory E S) (h' : RepresentsTheory E' S')
    (e : toHomotopyCategory.obj S ≅ toHomotopyCategory.obj S') (n : ℤ) :
    Nonempty (absoluteGroups E n ≅ absoluteGroups E' n) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  obtain ⟨i, -⟩ := h.exists_iso h' e
  exact ⟨i n⟩

/-- The product with a class of the circle is a bijection of `Eⁿ(X)` onto the classes of
`Eⁿ⁺¹(X × S¹)` that vanish on `X`. -/
theorem exists_bijOn (h : RepresentsTheory E S) : ∃ t, ∀ (n : ℤ) (X : TopCat.{u}),
    Set.BijOn ((circleProduct E t n).app (op X)) Set.univ
      {b | (absoluteGroups E (n + 1)).map (atZero X).op b = 0} := by
  obtain ⟨t, h⟩ := h
  exact ⟨t, h.bijOn_suspension⟩

/-- The coefficient group `Eⁿ(∗)` is `π₋ₙ` of the spectrum. -/
theorem nonempty_coeff_equiv (h : RepresentsTheory E S) (n : ℤ) :
    Nonempty ((TopPair.incl.op ⋙ E.A n).obj (op (TopCat.of PUnit.{u + 1})) ≃+
      Additive (S.homotopyGroup (-n))) := by
  obtain ⟨t, φ, -⟩ := h
  obtain ⟨e⟩ := nonempty_addEquiv_representedCohomology_punit S n
  exact ⟨(AddEquiv.ulift.symm.trans ((φ n).app _).addCommGroupIsoToAddEquiv).trans e⟩

/-- A represented theory vanishes if its coefficient groups do. -/
theorem subsingleton_of_coeff (h : RepresentsTheory E S)
    (hE : ∀ n, Subsingleton ((TopPair.incl.op ⋙ E.A n).obj (op (TopCat.of PUnit.{u + 1}))))
    (n : ℤ) (X : TopCat.{u}) : Subsingleton ((TopPair.incl.op ⋙ E.A n).obj (op X)) := by
  have hS (k : ℤ) : Subsingleton (S.homotopyGroup k) := by
    obtain ⟨e⟩ := h.nonempty_coeff_equiv (-k)
    have := hE (-k)
    rw [neg_neg] at e
    exact (e.toEquiv.trans Additive.toMul).symm.subsingleton
  have hn (k : ℤ) : Subsingleton
      ((suspension^[n.toNat] (loop^[(-n).toNat] S)).homotopyGroup k) := by
    obtain ⟨e⟩ := nonempty_mulEquiv_homotopyGroup_shift (X := S) n (k - n)
    have := hS (k - n)
    rw [sub_add_cancel] at e
    exact e.toEquiv.subsingleton
  obtain ⟨i⟩ := (nonempty_iso_point_iff _).2 hn
  have : Subsingleton ((representedCohomology S n).obj (op X)) :=
    ⟨fun a b => (cancel_mono i.hom).1 (pointIsTerminalHo.hom_ext _ _)⟩
  obtain ⟨t, φ, -⟩ := h
  exact (AddEquiv.ulift.symm.trans ((φ n).app _).addCommGroupIsoToAddEquiv).toEquiv.subsingleton

end ComplementaryLemmas.RepresentsTheory
