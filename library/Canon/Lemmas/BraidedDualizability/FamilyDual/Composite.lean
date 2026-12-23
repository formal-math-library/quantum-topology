/-
The composite of the two bimodule categories of families in a zigzag is the identity.
-/
import Canon.Lemmas.BraidedDualizability.FamilyDual.PullbackComposite

/-!
# The composite of the zigzag of families

Let `g (i, j) = (i, (j, j))` and `h (i, j) = (i, (i, j))`. The bimodule categories of families
indexed by pairs, over `Fam I` and `Fam (I × (I × I))` along `(fst, g)` and along `(h, snd)`,
compose to `Fam I`, through `(x, y) ↦ (i ↦ x (i, i) ⊗ y (i, i))`.

* `FamilyDual.diagComposite k I`: the composite.
-/

namespace BraidedDualizability.FamilyDual

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k] {I : Type u}

attribute [local instance] famPreadditive famLinear

/-- The indices at which the triple product acts on the first factor of the zigzag. -/
abbrev diagRight (s : I × I) : I × (I × I) :=
  (s.1, (s.2, s.2))

/-- The indices at which the triple product acts on the second factor of the zigzag. -/
abbrev diagLeft (s : I × I) : I × (I × I) :=
  (s.1, (s.1, s.2))

variable (k I) in
/-- The first factor of the zigzag. -/
noncomputable abbrev zigzagFirst : BimodCatB (famTens k I) (famTens k (I × (I × I))) :=
  famBimod Prod.fst diagRight

variable (k I) in
/-- The second factor of the zigzag. -/
noncomputable abbrev zigzagSecond : BimodCatB (famTens k (I × (I × I))) (famTens k I) :=
  famBimod diagLeft Prod.snd

variable (k I) in
/-- The composite of the two factors of the zigzag is the identity bimodule category. -/
noncomputable def diagComposite :
    BimodCatB.Composite (zigzagFirst k I) (zigzagSecond k I)
      (BimodCatB.regular (famTens k I)) :=
  famComposite (α := fun i : I => (i, i)) (β := fun i : I => (i, i)) Prod.fst Prod.snd
    (fun _ => rfl) (fun _ _ h => congrArg Prod.fst h)
    (fun _ _ h => Prod.ext (congrArg (fun w => w.1) h) (congrArg (fun w => w.2.2) h))
    fun s _ h => ⟨s.1, Prod.ext rfl
      ((congrArg (fun w => w.1) h).trans (congrArg (fun w => w.2.1) h).symm)⟩

end BraidedDualizability.FamilyDual
