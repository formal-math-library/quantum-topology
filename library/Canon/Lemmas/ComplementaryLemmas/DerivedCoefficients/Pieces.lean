import Canon.Lemmas.ComplementaryLemmas.DerivedCoefficients.Support
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duality and weights of the constant sheaf

The perverse cohomology sheaf of the constant sheaf, placed in degree `0`, is the unit of the tensor
product. Its stalks have trivial Frobenius.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.DerivedCoefficients

/-- A zero object is its own dual. -/
@[implicit_reducible]
def exactPairingZero {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C] {X : C}
    (h : IsZero X) : ExactPairing X X where
  coevaluation' := 0
  evaluation' := 0
  coevaluation_evaluation' := (h.of_iso (ρ_ X)).eq_of_src _ _
  evaluation_coevaluation' := (h.of_iso (λ_ X)).eq_of_src _ _

attribute [local instance] HasDerivedCategory.standard TensorComplexes.derivedMonoidal

variable (E : Type v) [Field E] (d c n : ℤ)

/-- The perverse cohomology sheaves of the constant sheaf. -/
abbrev piece : DerivedCategory (ModuleCat.{v} E) := (((t E d).homology n).obj (line E c)).obj

/-- The nonzero perverse cohomology sheaf, placed in degree `0`, is the unit. -/
def pieceShiftIso : (piece E d c (c + d))⟦-d⟧ ≅ 𝟙_ (DerivedCategory (ModuleCat.{v} E)) :=
  (shiftFunctor _ (-d)).mapIso (homologyLineIso E d c) ≪≫
    ((DerivedCategory.singleFunctors (ModuleCat.{v} E)).shiftIso (-d) 0 (-d) (by lia)).app _

theorem isZero_piece {n : ℤ} (hn : n ≠ c + d) : IsZero (piece E d c n) :=
  (t E d).heart.ι.map_isZero (isZero_homology_obj (t E d) (line E c) (c + d) hn)

/-- The perverse cohomology sheaves of the constant sheaf have duals. -/
theorem nonempty_hasRightDual : Nonempty (HasRightDual ((piece E d c n)⟦-d⟧)) := by
  by_cases hn : n = c + d
  · subst hn
    exact ⟨{ rightDual := 𝟙_ _, exact := exactPairingCongrLeft (pieceShiftIso E d c) }⟩
  · exact ⟨{ rightDual := _
             exact := exactPairingZero
              ((shiftFunctor _ (-d)).map_isZero (isZero_piece E d c hn)) }⟩

/-- The constant sheaf in degree `c` has no cohomology in another degree. -/
theorem isZero_homologyFunctor_line {i : ℤ} (hi : i ≠ c) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj (line E c)) := by
  have : (line E c).IsGE c := inferInstanceAs (DerivedCategory.IsGE
    ((DerivedCategory.singleFunctor (ModuleCat.{v} E) c).obj _) c)
  have : (line E c).IsLE c := inferInstanceAs (DerivedCategory.IsLE
    ((DerivedCategory.singleFunctor (ModuleCat.{v} E) c).obj _) c)
  rcases lt_or_gt_of_ne hi with h | h
  · exact (line E c).isZero_of_isGE c i h
  · exact (line E c).isZero_of_isLE c i h

variable (k : Type u) [Field k] [Fintype k] [CharZero E] [IsAlgClosed E] (m : ℕ+)

/-- Placed in degree `0`, the perverse cohomology sheaves have stalks in degree `0`. -/
theorem subsingleton_stalk_shift {i : ℤ} (hi : i ≠ 0) : Subsingleton
    (stalk k E m ((DerivedCategory.homologyFunctor _ i).obj ((piece E d c n)⟦-d⟧))).V := by
  refine subsingleton_stalk m ?_
  by_cases hn : n = c + d
  · subst hn
    exact (isZero_homologyFunctor_line E 0 hi).of_iso
      ((DerivedCategory.homologyFunctor _ i).mapIso (pieceShiftIso E d c))
  · exact (DerivedCategory.homologyFunctor _ i).map_isZero
      ((shiftFunctor _ (-d)).map_isZero (isZero_piece E d c hn))

variable {E k d c n m} in
/-- The eigenvalues of Frobenius on the perverse cohomology sheaves of the constant sheaf in degree
`c`. -/
theorem eq_of_hasEigenvalue {i : ℤ} {α : E} (h : Module.End.HasEigenvalue
    ((stalk k E m ((DerivedCategory.homologyFunctor _ i).obj (piece E d c n))).frobenius :
      Module.End E (stalk k E m ((DerivedCategory.homologyFunctor _ i).obj (piece E d c n))).V) α) :
    α = 1 ∧ n + i = c := by
  refine ⟨eq_one_of_hasEigenvalue m _ α h, ?_⟩
  by_contra hc
  have hz : IsZero ((DerivedCategory.homologyFunctor _ i).obj (piece E d c n)) := by
    by_cases hn : n = c + d
    · subst hn
      exact (isZero_homologyFunctor_line E (-d) (by lia)).of_iso
        ((DerivedCategory.homologyFunctor _ i).mapIso (homologyLineIso E d c))
    · exact (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_piece E d c hn)
  have := subsingleton_stalk (k := k) m hz
  obtain ⟨x, hx⟩ := h.exists_hasEigenvector
  exact hx.2 (Subsingleton.elim _ _)

/-- The constant sheaf in degree `c` has the eigenvalue `1` of Frobenius. -/
theorem hasEigenvalue_piece : Module.End.HasEigenvalue
    ((stalk k E m ((DerivedCategory.homologyFunctor _ (-d)).obj (piece E d c (c + d)))).frobenius :
      Module.End E (stalk k E m
        ((DerivedCategory.homologyFunctor _ (-d)).obj (piece E d c (c + d)))).V) 1 :=
  hasEigenvalue_one m ((DerivedCategory.homologyFunctor _ (-d)).mapIso (homologyLineIso E d c) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-d)).app _)

/-- Placed in another degree, it has a nonzero stalk in that degree. -/
theorem not_subsingleton_stalk_shift (a b : ℤ) (h : -b + a = -d) : ¬ Subsingleton
    (stalk k E m ((DerivedCategory.homologyFunctor _ a).obj ((piece E d c (c + d))⟦-b⟧))).V := by
  intro hs
  have h1 := hasEigenvalue_one (k := k) m ((DerivedCategory.homologyFunctor _ a).mapIso
    ((shiftFunctor _ (-b)).mapIso (homologyLineIso E d c) ≪≫
      ((DerivedCategory.singleFunctors (ModuleCat.{v} E)).shiftIso (-b) a (-d) h).app _) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ a).app _)
  obtain ⟨x, hx⟩ := h1.exists_hasEigenvector
  exact hx.2 (Subsingleton.elim _ _)

end ComplementaryLemmas.DerivedCoefficients
