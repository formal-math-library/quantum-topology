import Canon.CategoryTheory.Omega.Cell

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.InfinityCatModel

variable (M : SSet.InfinityCatModel.{u})

/-- The source-evaluation test: evaluation at the source `Map(D¹, C) → Map(∗, C)` is a
homotopy equivalence, so every arrow of `C` is fixed by its source. It sees the `1`-cells only.
A chosen characterisation: the source prints `0Cat = S`. Auxiliary: the `k = 0` layer of
`IsSpace`; no sentence of the source prints it.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1.
Catalogue: ht-not-n-categories-embedded-in-infinity-cat. -/
def IsSourceEvalEquiv (C : M.cat _⦋0⦌) : Prop :=
  SSet.IsHomotopyEquivalence (M.evalEnds C ≫ fst _ _)

/-- `C` is a space (a `0`-category): for every `k`, each `k`-fold iterated morphism
∞-category of `C` passes the source-evaluation test. A chosen characterisation: the source
prints `0Cat = S`, not this test.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1.
Catalogue: ht-not-n-categories-embedded-in-infinity-cat. -/
def IsSpace (C : M.cat _⦋0⦌) : Prop :=
  ∀ k : ℕ, Nat.rec (motive := fun _ => M.cat _⦋0⦌ → Prop) M.IsSourceEvalEquiv
    (fun _ ih C => ∀ x y, ih (M.mor C x y)) k C

/-- `C` is an `n`-category: a space for `n = 0`; for `n + 1`, every `Mor_C(x, y)` is an
`n`-category (`(n + 1)Cat = nCat-Cat`).
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Definition 2.4.1.
Catalogue: ht-not-n-categories-embedded-in-infinity-cat. -/
def IsNCategory (n : ℕ) (C : M.cat _⦋0⦌) : Prop :=
  Nat.rec (motive := fun _ => M.cat _⦋0⦌ → Prop) M.IsSpace
    (fun _ ih C => ∀ x y, ih (M.mor C x y)) n C

/-- `C` is an `n`-gaunt′ `n`-category: the source's clause ⸤an `n`-category⸥ carried as a
conjunct beside `n`-gaunt′. For `n = 0` the value is a space whose objects form a set: supplied,
not printed; the printed base of gaunt′ is `n = 1`.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, Remark 2.5.12.
Catalogue: ht-def-elementary-inductive-characterization-of-gaunt-n-categories. -/
def IsNGauntPrimeNCat (n : ℕ) (C : M.cat _⦋0⦌) : Prop :=
  M.IsNCategory n C ∧ M.IsNGauntPrime n C

end SSet.InfinityCatModel
