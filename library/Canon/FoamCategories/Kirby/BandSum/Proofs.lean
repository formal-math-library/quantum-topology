/-
Existence of a Kirby colour for Khovanov homology: the proof.
-/
import Canon.FoamCategories.Kirby.BandSum.Statements
import Canon.Lemmas.FurtherTheory.KirbySlide
import Canon.Lemmas.FoamCategories.Kirby.BandSumFraming
import Canon.Lemmas.FoamCategories.Kirby.KirbyColourNonzero
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# A Kirby colour for Khovanov homology: the proof

The Kirby colour is nonzero and slides over every component.

## Main results

* `FoamCat.exists_kirbyColour_proved`: the theorem.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

/-- Existence of a Kirby colour for Khovanov homology.

Route: as published.  The Kirby colour is a formal colimit of symmetrised tensor powers along maps
whose composites are not zero (`not_isZero_kirbyColour`), and a slide over one component is made
of saddles compatible with these maps and with the other colours (`exists_shortBandSlides`), where
the symmetrisers are absorbed (`symmetrizer_comp_of_cup_comp`).  This gives the elementary handle
slide and its naturality (`BandSlides.nonempty_iso_kirbyColour`).
Departures: the saddles are compared with dots, cups and caps directly, without the source's
presentation of a relative annular category by generators and relations, and no half-braiding of
the Kirby colour is formed.  That its two parts do not change when two strands are added is not
used, as a slide is compared with all stages of one parity.  The saddles act on complexes of cables
of layered diagrams (`exists_isSatelliteFunctor`), not by functoriality of Khovanov homology.  So
the marked points of the components are proved immaterial (`TangleMarking.agree`), and isotopy
invariance of satellites reduces a band sum to a short one
(`FurtherTheory.nonempty_iso_kirbyColour`).  Extensions to colours exist and are unique
(`exists_isColourExtension`, `IsColourExtension.nonempty_iso`), which carries the slide to the
idempotent completion (`FurtherTheory.nonempty_iso_kirbyColour_comp`).  The framing is counted on
diagrams (`IsFramedBandSum.framing_eq`). -/
theorem exists_kirbyColour_proved (k : Type) [Field k] [CharZero k] :
    (∀ (r : ℕ) (u v : List Bool) (T : FramedTangle r u v),
      ∃ (Φ : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
        (Ψ : (Fin r → AnnularColour k) ⥤ Ind (HomotopyCategory
          (Karoubi (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length)))) (ComplexShape.up ℤ))),
        IsSatelliteFunctor T Φ ∧
          IsColourExtension (Φ ⋙ (toKaroubi _).mapHomotopyCategory _ ⋙ Ind.yoneda) Ψ) ∧
    (∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)),
      IsFramedBandSum T T' i J → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ c : Fin r, T'.framing c =
        if some c = J then T.framing c + T.framing i + 2 * e * T.linkingNumber c i
        else T.framing c) ∧
    ¬ IsZero (kirbyColour k) ∧
    ∀ (r : ℕ) (u v : List Bool) (T T' : FramedTangle r u v) (i : Fin r) (J : Option (Fin r)),
      IsFramedBandSum T T' i J →
      ∀ (Φ Φ' : (Fin r → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length))
        (Ψ Ψ' : (Fin r → AnnularColour k) ⥤ Ind (HomotopyCategory
          (Karoubi (Mat_ (BarNatan.ShiftedDotted k (u.length + v.length)))) (ComplexShape.up ℤ))),
        IsSatelliteFunctor T Φ →
        IsColourExtension (Φ ⋙ (toKaroubi _).mapHomotopyCategory _ ⋙ Ind.yoneda) Ψ →
        IsSatelliteFunctor T' Φ' →
        IsColourExtension (Φ' ⋙ (toKaroubi _).mapHomotopyCategory _ ⋙ Ind.yoneda) Ψ' →
        Nonempty
          (Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙
              colourInsert i ⋙ Ψ ≅
            Prod.sectL ({j : Fin r // j ≠ i} → AnnularColour k) (kirbyColour k) ⋙
              colourInsert i ⋙ Ψ') := by
  have hasBiproducts (m : ℕ) : HasFiniteBiproducts (HomotopyCategory
      (Karoubi (Mat_ (BarNatan.ShiftedDotted k m))) (ComplexShape.up ℤ)) :=
    have := Karoubi.karoubi_hasFiniteBiproducts (C := Mat_ (BarNatan.ShiftedDotted k m))
    hasFiniteBiproducts_homotopyCategory _ _
  refine ⟨fun r u v T => ?_, fun r u v T T' i J h => h.framing_eq, not_isZero_kirbyColour k,
    fun r u v T T' i J h Φ Φ' Ψ Ψ' hΦ hΨ hΦ' hΨ' =>
      FurtherTheory.nonempty_iso_kirbyColour_comp h hΦ hΦ' _ hΨ hΨ'⟩
  obtain ⟨Φ, hΦ⟩ := exists_isSatelliteFunctor k T
  obtain ⟨Ψ, hΨ⟩ := FurtherTheory.exists_isColourExtension_comp hΦ
    ((toKaroubi _).mapHomotopyCategory _)
  exact ⟨Φ, Ψ, hΦ, hΨ⟩

end FoamCat

end
