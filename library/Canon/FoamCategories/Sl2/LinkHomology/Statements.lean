/-
Khovanov homology from a skew Howe 2-representation on sl2 foams.
-/
import Canon.FoamCategories.Sl2.BarNatan
import Canon.FoamCategories.Sl2.CrossingComplex
import Canon.FoamCategories.Sl2.LinkHomology
import Canon.Khovanov.KhovanovHomology

/-!
# Khovanov homology as a skew Howe 2-representation

The statement of the theorem of Lauda, Queffelec and Rose over `ℤ`: the 2-representation on
`sl_2` foams, the complexes of crossings and the homology of closed composites.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

/-- Catalogue: qt-thm-w-khovanov-homology-from-a-skew-howe-2-representat

Over `ℤ`, for every `m ≥ 2`, foams with vanishing parameter satisfy Bar-Natan's relations, and
for every `N` the foamation 2-functor is a 2-representation of skew Howe type; there is one as well
if nodes and uprights are numbered from the back. After setting the parameter to `0` the foamation
sends the Rickard complexes to the complexes of crossings between two uprights labelled `1` and to
single shifted ladders otherwise, and it computes the Khovanov homology of the link diagram of a
closed composite up to a shift of the two gradings. Every link diagram comes from a closed composite:
given by its code, up to relabelling, and drawn in the plane, up to planar isotopy, which puts it
into rows with one crossing, maximum or minimum each.
First proved or stated (we believe): Lauda, Queffelec, Rose (2012), Khovanov homology is a skew Howe 2-representation of categorified quantum sl(m). -/
theorem khovanovHomology_skewHowe :
    (∀ m : ℕ, 2 ≤ m → SatisfiesBarNatan (FoamZero.Equal (m := m)) ∧
      (∀ N : ℕ, IsSkewHowe true N (foamation (m := m) N).1 ∧
        ∃ Φ : Pseudofunctor (UdotSl ℤ m) (Foam m), IsSkewHowe false N Φ) ∧
      (∀ (a : Step m) (ℓ : Labels m) (h : (Letter.crossing a).act (some ℓ) = some ℓ)
        (hl : ℓ a.left = 1) (hr : ℓ a.right = 1),
        Nonempty (HomotopyEquiv ((Letter.crossing a).complex h) (crossingComplex a hl hr))) ∧
      (∀ (a : Step m) (ℓ ℓ' : Labels m) (h : (Letter.crossing a).act (some ℓ) = some ℓ'),
        ¬(ℓ a.left = 1 ∧ ℓ a.right = 1) →
        haveI : HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ')) :=
          hasZeroObject_of_hasFiniteBiproducts _
        ∃ (v : List (Rung m)) (t p : ℤ) (hv : v.foldr Rung.act (some ℓ) = some ℓ'),
          Nonempty (HomotopyEquiv ((Letter.crossing a).complex h)
            ((HomologicalComplex.single _ (ComplexShape.up ℤ) p).obj (FoamZero.web v t hv)))) ∧
      ∀ (ℓ : Labels m) (hℓ : ∀ j, ℓ j ≠ 1) (w : List (Letter m))
        (hw : w.foldr Letter.act (some ℓ) = some ℓ),
        ∃ a b : ℤ, ∀ (o : (linkDiagram ℓ w).Orientation) (h k : ℤ),
          Nonempty (linkHomology hℓ w hw o h k ≃+
            KhovanovB.khovanovHomology (linkDiagram ℓ w) o (h + a) (k + b))) ∧
    (∀ D : Diagram.PD, ∃ (m : ℕ) (ℓ : Labels m) (w : List (Letter m)), 2 ≤ m ∧ (∀ j, ℓ j ≠ 1) ∧
      w.foldr Letter.act (some ℓ) = some ℓ ∧ (linkDiagram ℓ w).Iso D) ∧
    ∀ D : List (List Diagram.Elementary), Diagram.IsSliced D 0 0 →
      (∀ r ∈ D, r.countP (· ≠ .id) = 1) →
      ∃ (m : ℕ) (ℓ : Labels m) (w : List (Letter m)), 2 ≤ m ∧ (∀ j, ℓ j ≠ 1) ∧
        w.foldr Letter.act (some ℓ) = some ℓ ∧ linkPicture ℓ w = D := by
  sorry

end FoamCat.Sl2

end
