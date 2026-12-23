/-
Existence of a Kirby colour for Khovanov homology: statement.
-/
import Canon.FoamCategories.Kirby.BandSum
import Mathlib.CategoryTheory.Idempotents.HomologicalComplex

/-!
# A Kirby colour for Khovanov homology

The Kirby colour is nonzero, and satellites cannot tell a component of a framed tangle from its
band sums with the push-off of a component of that colour.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

/-- **Existence of a Kirby colour for Khovanov homology.**  Over a field of characteristic zero,
every framed tangle `T` has a satellite functor: its Bar-Natan complex, functorial in the colour
of each closed component.  It extends objectwise to all annular colours, with values in
ind-objects of the homotopy category of complexes over the idempotent completion of Bar-Natan's
category for the ends of `T`.  The Kirby colour `ω` is nonzero and has this property: whenever
`T'` is a framed band sum of another component `J` of `T`, closed or an arc, with the push-off of
the closed component `i`, the satellites of `T` and `T'` with `ω` on `i` are isomorphic, naturally
in the colours of all other closed components, which are arbitrary and may be `ω` too.  In `T'` a
closed `J` has gained the framing of `i` and, with the sign of the band, twice their linking
number; the other framings are unchanged.

Catalogue: qt-thm-w-existence-of-a-kirby-colour-for-khovanov-homolog

First proved or stated (we believe): Hogancamp, Rose, Wedrich (2022), A Kirby color for Khovanov homology.
See more: hrw-kirby-color-khovanov p.69
See more: hrw-kirby-color-khovanov p.68
See more: hrw-kirby-color-khovanov p.3
See more: hrw-kirby-color-khovanov p.34
See more: hrw-kirby-color-khovanov p.67
Convention: foams: dotted cobordisms (p.19), the maps of annuli up to units: a sign correction only chooses these units and plays no role (p.67), so the claim covers every satellite functor; colours have no differentials, so values lie in the ind-completion of Bar-Natan's homotopy category; `T'` fixes the sign `e` of the band unless `lk = 0`. -/
theorem exists_kirbyColour (k : Type) [Field k] [CharZero k] :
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
              colourInsert i ⋙ Ψ') :=
  sorry

end FoamCat
