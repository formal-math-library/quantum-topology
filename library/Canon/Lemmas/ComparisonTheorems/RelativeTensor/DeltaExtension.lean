import Canon.InfinityCat.DeltaAlgebra
import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Extending a map along a localization to an algebra

Let `q` be a symmetric monoidal ∞-category and `p` its pullback to the nerve of the opposite of
`Δⁿ`.  A map to `q` that inverts the edges inverted by a localization `L` extends along `L`, up to
natural equivalence, to a map to `p`, which is unique up to natural equivalence.  The extension is
an algebra if the inert edges come from edges that the map sends to coCartesian edges.

## Main results

* `ComparisonTheorems.RelativeTensor.exists_isDeltaAlg_extension`
* `ComparisonTheorems.RelativeTensor.areNaturallyEquivalentOver_of_extensions`
-/

universe u

open CategoryTheory SSet Simplicial Limits InfinityCat CobordismGeneral.Localisation

namespace ComparisonTheorems.RelativeTensor

variable {n : ℕ} {X O C V : SSet.{u}} [Quasicategory X] [Quasicategory O] {S : X _⦋1⦌ → Prop}
  {L : X ⟶ O} {π : O ⟶ NDelta.{u} n} {q : V ⟶ NFin.{u}} {t : C ⟶ V} {p : C ⟶ NDelta.{u} n}
  {F : X ⟶ V}

/-- **Extension to an algebra.**  A map that inverts the edges inverted by a localization, and sends
lifts of the inert edges to coCartesian edges, extends to an algebra. -/
theorem exists_isDeltaAlg_extension (hL : IsLocalizationAt S L) (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q (NDelta.cut n)) (hF : F ≫ q = L ≫ π ≫ NDelta.cut n)
    (hS : ∀ e, S e → V.IsInvertibleEdge (F.app _ e))
    (hlift : ∀ e : O _⦋1⦌, IsCoCartesianEdge π e → NDelta.IsInertEdge (π.app _ e) →
      ∃ d : X _⦋1⦌, L.app _ d = e ∧ IsCoCartesianEdge q (F.app _ d)) :
    ∃ B : O ⟶ C, IsDeltaAlg π p B ∧ AreNaturallyEquivalentOver q (L ≫ B ≫ t) F := by
  obtain ⟨T, hT, h⟩ := exists_extension_over_of_isLocalizationAt (I := FinPtd.{u})
    (q := π ≫ NDelta.cut n) hq hL hS hF.symm
  obtain ⟨B, rfl, hB⟩ : ∃ B : O ⟶ C, B ≫ t = T ∧ B ≫ p = π :=
    ⟨sq.lift T π hT, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  refine ⟨B, ⟨hB, fun e he hi => IsCoCartesianEdge.of_isPullback sq ?_⟩, h⟩
  obtain ⟨d, rfl, hd⟩ := hlift e he hi
  exact (h.isCoCartesianEdge_app_iff hq d).2 hd

/-- **Uniqueness of the extension.** -/
theorem areNaturallyEquivalentOver_of_extensions (hL : IsLocalizationAt S L)
    (hq : IsCoCartesianFibration q) (sq : IsPullback t p q (NDelta.cut n)) {B B' : O ⟶ C}
    (hB : B ≫ p = B' ≫ p) (h : AreNaturallyEquivalentOver q (L ≫ B ≫ t) F)
    (h' : AreNaturallyEquivalentOver q (L ≫ B' ≫ t) F) : AreNaturallyEquivalentOver p B B' := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have e : (B ≫ t) ≫ q = (B' ≫ t) ≫ q := by
    rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, hB, Category.assoc]
  exact areNaturallyEquivalentOver_of_isPullback sq hq hB
    (areNaturallyEquivalentOver_of_isLocalizationAt (I := FinPtd.{u}) hL e
      (CatTransfer.areNaturallyEquivalentOver_trans hq h
        (CatTransfer.areNaturallyEquivalentOver_symm hq h')))

end ComparisonTheorems.RelativeTensor
