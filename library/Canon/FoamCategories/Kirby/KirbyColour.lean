import Canon.FoamCategories.Kirby.DottedTemperleyLieb
import Canon.Lemmas.FoamCategories.Kirby.DottedTLRelations
import Canon.Lemmas.FoamCategories.Kirby.TLSymmetrizer
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# The Kirby colour

Over a field of characteristic zero the crossing `1 - cup ∘ cap` gives an action of the symmetric
group on `cⁿ` in the dotted Temperley–Lieb category, whose average cuts out the symmetric power
`Symⁿ`. A dotted cup followed by the larger symmetriser goes from `Symⁿ` to `Symⁿ⁺²` with degree
`2`. The colimits of the two resulting sequences of shifted symmetric powers, among the
ind-objects of the idempotent completion of the additive closure, are the two halves of the Kirby
colour of Hogancamp, Rose and Wedrich.

## Main definitions

* `FoamCat.AnnularColour`: the category of colours.
* `FoamCat.dottedSymmetrizer`: the symmetriser.
* `FoamCat.symPower`: the shifted symmetric power.
* `FoamCat.kirbyColourPart`: the colour `ω_m`.
* `FoamCat.kirbyColour`: the Kirby colour `ω = ω_0 ⊕ ω_1`.
-/

noncomputable section

namespace FoamCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

/-- The category of annular colours: ind-objects of the idempotent completion of the annular
Bar-Natan category.

See more: hrw-kirby-color-khovanov p.34
Convention: idempotents are split after the formal sums are formed: the ind-objects are over retracts of formal sums, each of which is among ind-objects the colimit of the sequence of the sum with its idempotent. -/
abbrev AnnularColour (k : Type) [CommRing k] : Type 1 := Ind (Karoubi (AnnularBarNatan k))

/-- The category of colours. -/
instance AnnularColour.category (k : Type) [CommRing k] : Category.{0} (AnnularColour k) :=
  inferInstance

variable (k : Type) [Field k] [CharZero k]

/-- The symmetriser on `q^t cⁿ`, the average of the action of the symmetric group by which a
neighbouring transposition acts as `1 - cup ∘ cap`; on at most one strand it is the identity.

See more: hrw-kirby-color-khovanov p.23
Convention: the source's field has characteristic zero; where `n!` vanishes in `k` the average is the default with `1 / n!` read as `0`. -/
def dottedSymmetrizer (t : ℤ) : ∀ n, End (ShiftedDottedTL.obj k t n)
  | 0 => 1
  | _ + 1 => (ShiftedDottedTL.tlTwo_turnback t).symmetrizer k

/-- The symmetriser is idempotent. -/
theorem isIdempotentElem_dottedSymmetrizer (t : ℤ) :
    ∀ n, IsIdempotentElem (dottedSymmetrizer k t n)
  | 0 => one_mul _
  | _ + 1 => (ShiftedDottedTL.tlTwo_turnback t).isIdempotentElem_symmetrizer k

/-- The shifted symmetric power `q^t Symⁿ`: the image of the symmetriser on `q^t cⁿ`.

See more: hrw-kirby-color-khovanov p.23
See more: hrw-kirby-color-khovanov p.35
Convention: for `t = 0` it is the source's `Symⁿ`; another `t` is its grading shift by `t`, the terms `q^(-n) Symⁿ` of the Kirby colour being such shifts. -/
def symPower (t : ℤ) (n : ℕ) : Karoubi (AnnularBarNatan k) where
  X := (Mat_.embedding _).obj (ShiftedDottedTL.obj k t n)
  p := (Mat_.embedding _).map (dottedSymmetrizer k t n)
  idem := by
    rw [← Functor.map_comp]
    exact congrArg _ (isIdempotentElem_dottedSymmetrizer k t n)

variable {k}

/-- A cup on the right of `n` strands with a dot on its right end, of degree `2`. -/
def ShiftedDottedTL.dottedCup {t s : ℤ} (n : ℕ) (h : t - s = 2) :
    ShiftedDottedTL.obj k t n ⟶ ShiftedDottedTL.obj k s (n + 2) :=
  ShiftedDottedTL.gen .cup n 0 rfl rfl (sub_self t).symm ≫
    ShiftedDottedTL.gen .dot (n + 1) 0 rfl rfl h.symm

/-- The map `U_n : q^t Symⁿ ⟶ q^s Symⁿ⁺²` with `t - s = 2`: a dotted cup beside the strands,
between the two symmetrisers. -/
def symPowerStep {t s : ℤ} (n : ℕ) (h : t - s = 2) : symPower k t n ⟶ symPower k s (n + 2) where
  f := (Mat_.embedding _).map
    (dottedSymmetrizer k t n ≫ ShiftedDottedTL.dottedCup n h ≫ dottedSymmetrizer k s (n + 2))
  comm := by
    have ht : dottedSymmetrizer k t n ≫ dottedSymmetrizer k t n = dottedSymmetrizer k t n :=
      isIdempotentElem_dottedSymmetrizer k t n
    have hs : dottedSymmetrizer k s (n + 2) ≫ dottedSymmetrizer k s (n + 2) =
        dottedSymmetrizer k s (n + 2) :=
      isIdempotentElem_dottedSymmetrizer k s (n + 2)
    simp only [symPower, ← Functor.map_comp, Category.assoc, hs]
    rw [reassoc_of% ht]

variable (k)

/-- The directed system `q^(-m) Symᵐ ⟶ q^(-m-2) Symᵐ⁺² ⟶ ⋯` with the maps `U`. -/
def kirbySystem (m : ℕ) : ℕ ⥤ Karoubi (AnnularBarNatan k) :=
  Functor.ofSequence
    (X := fun i : ℕ => symPower k (-((m + 2 * i : ℕ) : ℤ)) (m + 2 * i))
    fun i => symPowerStep (m + 2 * i) (by push_cast; ring)

/-- The colour `ω_m`: the ind-object of the system `q^(-m-2i) Sym^(m+2i)`.

See more: hrw-kirby-color-khovanov p.35
Convention: `m` is a natural number; the colour of a negative winding number is by the definition of the source that of its absolute value. -/
def kirbyColourPart (m : ℕ) : AnnularColour k := colimit (kirbySystem k m ⋙ Ind.yoneda)

/-- The Kirby colour `ω = ω_0 ⊕ ω_1`.

See more: hrw-kirby-color-khovanov p.35 -/
def kirbyColour : AnnularColour k := kirbyColourPart k 0 ⨿ kirbyColourPart k 1

end FoamCat
