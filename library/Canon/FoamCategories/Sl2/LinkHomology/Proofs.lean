/-
Khovanov homology is the skew Howe 2-representation on sl2 foams: the proof.
-/
import Canon.FoamCategories.Sl2.LinkHomology.Statements
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.BarNatanFoamZero
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedComposites
import Canon.Lemmas.FoamCategories.Sl2.DrawnRows
import Canon.Lemmas.FoamCategories.Sl2.RickardCrossing

/-!
# Khovanov homology as a skew Howe 2-representation: the proof

The foamation sends the Rickard complexes to the complexes of crossings, so the complex of a closed
composite is a cube of resolution webs whose foams from the empty web are the chains of the
Khovanov bracket and whose edges are the edge maps up to sign.
-/

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

/-- Catalogue: qt-thm-w-khovanov-homology-from-a-skew-howe-2-representat

Route: that the foamation is a 2-representation, which the published proof takes from the same
paper, is `isSkewHowe_foamation`, and `FurtherNotions.Foamation.exists_isSkewHowe` for the other
numbering; for Cautis and Lauda's theorem, which leaves fewer relations to check there, stands
`subst_imgUA_mem_A_ideal`: all follow from Rouquier's, which hold by `foamImage_mem_foamIdeal`; the
complexes of crossings, from there too, are `nonempty_crossing_iso` and
`exists_crossing_homotopyEquiv_single`; the cups with at most one dot are a basis by
`IsDottedCups.exists_coeff` and `IsDottedCups.eq_zero_of_mem`; the edge maps are `m` and `Δ` up to
sign by `exists_signs_edgeFoam`; the argument of Ozsváth, Rasmussen and Szabó for anticommuting
cubes is `CubeComparison.nonempty_linearEquiv_bracketHomology`; Bar-Natan's relations are
`FurtherTheory.BarNatan.satisfiesBarNatan_foamZero`. Departures: the work is over `ℤ`; the
2-representation is built on thin ladders and reaches divided powers as the foam categories split
idempotents (`isIdempotentComplete_foam`); any boundary labels `0`, `2` are allowed; the shifts are
counted crossing by crossing (`FurtherTheory.Sl2Homology.nonempty_equiv_khovanov`), so framed
invariance is not used; that every diagram is drawn by a closed composite is
`exists_linkDiagram_iso` for its code and `exists_properRows_linkRows` for its picture. -/
theorem khovanovHomology_skewHowe_proved :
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
        w.foldr Letter.act (some ℓ) = some ℓ ∧ linkPicture ℓ w = D :=
  ⟨fun m _ => ⟨FurtherTheory.BarNatan.satisfiesBarNatan_foamZero,
    fun N => ⟨isSkewHowe_foamation N, FurtherNotions.Foamation.exists_isSkewHowe m N false⟩,
    fun a _ h hl hr => (nonempty_crossing_iso a h hl hr).map .ofIso,
    fun a _ _ h hnot => exists_crossing_homotopyEquiv_single a h hnot,
    fun _ hℓ w hw => ⟨0, 0, fun o h k => by
      rw [add_zero, add_zero]
      exact FurtherTheory.Sl2Homology.nonempty_equiv_khovanov hℓ w hw o h k⟩⟩,
    exists_linkDiagram_iso, fun _ => exists_properRows_linkRows⟩

end FoamCat.Sl2

end
