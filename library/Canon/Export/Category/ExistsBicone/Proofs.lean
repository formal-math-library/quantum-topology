/-
Proof of the multiplicity decomposition of objects of a split semisimple category.
-/
import Canon.Bridge.Proofs.Export.Category.SplittingFamily
import Canon.Export.Category.ExistsBicone.Statements

/-!
# Multiplicity decomposition in a split semisimple category, proved

The hypotheses give a splitting family of the older part of the library, in which bases of the spaces
`S i ⟶ X` are the injections of a biproduct.
-/

open CategoryTheory Limits Module

namespace Export

universe w v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w}

/-- Bases of the spaces `S i ⟶ X`, `i ∈ T`, are the injections of a biproduct with apex `X`.

Route: standard multiplicity decomposition (Etingof–Gelaki–Nikshych–Ostrik, §1.5);
`Export.isSplittingFamily_of_isBilimit` turns the hypotheses into a splitting family and
`Canon.IsSplittingFamily.exists_bicone` gives the bicone from dual bases. No departure. -/
theorem exists_bicone_proved (S : ι → C) (hsimple : ∀ i, Simple (S i))
    (hend : ∀ i, CategoryTheory.IsSimpleObject k (S i))
    (horth : ∀ i j, i ≠ j → ∀ f : S i ⟶ S j, f = 0)
    (hdecomp : ∀ Y : C, ∃ (n : ℕ) (idx : Fin n → ι) (b : Bicone fun a => S (idx a)),
      Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (X : C) (T : Finset ι) (hT : ∀ i ∉ T, ∀ f : S i ⟶ X, f = 0) :
    ∃ b : Bicone fun p : Σ i : T, Fin (finrank k (S i ⟶ X)) => S p.1,
      Nonempty b.IsBilimit ∧ b.pt = X :=
  (isSplittingFamily_of_isBilimit
    (fun i => have := hsimple i; id_nonzero (S i))
    (fun i f => exists_smul_of_bijective (hend i) f) horth hdecomp).exists_bicone X T hT

end Export
