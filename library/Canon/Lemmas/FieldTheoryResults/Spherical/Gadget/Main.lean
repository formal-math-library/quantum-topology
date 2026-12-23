/-
A bimodule category that fixes every module category is regular.
-/
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Comparison
import Canon.Lemmas.FusionFieldTheory.Dualizable.RegularInvertible
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Bimodule categories fixing all module categories

Over a fusion category, let an invertible bimodule category be free of rank one on both sides and
let composition with it send every module category to an equivalent one. The gadget at the sum
`G` of the simple objects is one of these module categories, and so the bimodule category is
regular.

* `FieldTheoryResults.Spherical.Gadget.nonempty_equivalence_regular_of_fixes_modules`: the statement.
-/

namespace FieldTheoryResults.Spherical.Gadget

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- An object that splits a category detects its zero objects. -/
theorem Splits.detects {G : C.carrier} (h : Splits G) : Detects G := fun x hx => by
  obtain ⟨ι, _, p, q, hpq⟩ := h x
  rw [IsZero.iff_id_eq_zero, ← hpq]
  simp [hx]

/-- The sum of the members of a simple basis splits the category. -/
theorem splits_biproduct [HasFiniteBiproducts C.carrier] (S : SimpleBasis k C.carrier) :
    Splits (⨁ S.obj) := fun x => by
  obtain ⟨n, σ, i, p, -, -, hsum⟩ := S.exists_decomposition x
  refine ⟨Fin n, inferInstance, fun q => p q ≫ biproduct.ι S.obj (σ q),
    fun q => biproduct.π S.obj (σ q) ≫ i q, ?_⟩
  simpa using hsum

/-- A bimodule category over a fusion category that is free of rank one on both sides and whose
composite with every module category is equivalent to that module category is equivalent to the
regular one. -/
theorem nonempty_equivalence_regular_of_fixes_modules [IsFusion k C.carrier]
    (Z : FinBimodCat k C C)
    (hR : ∃ z : Z.carrier, (MonoidalRightAction.actionLeft C.carrier z).IsEquivalence)
    (hL : ∃ z : Z.carrier, (MonoidalLeftAction.actionRight C.carrier z).IsEquivalence)
    (h : ∀ M : FinBimodCat k (FinTensorCat.vect k) C, ∃ P, Nonempty (Composite M Z P) ∧
      Nonempty (Bicategory.Equivalence P M)) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  obtain ⟨g, hg⟩ := hR
  obtain ⟨m, hm⟩ := hL
  have : (MonoidalRightAction.actionLeft C.carrier m).IsEquivalence :=
    isEquivalence_actionLeft_of_free g m
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  obtain ⟨S⟩ := exists_simpleBasis (k := k) (C := C.carrier)
  let G := ⨁ S.obj
  have hS : Splits G := splits_biproduct S
  have := C.isFiniteAbelian.finite_hom (G ⊗ G) G
  let b := Module.finBasis k (G ⊗ G ⟶ G)
  obtain ⟨P, ⟨c⟩, ⟨e⟩⟩ := h (bimodule (basisWithSum b) hS.detects)
  exact nonempty_equivalence_regular_of_composite b hS
    (c.postcomp e.hom (isEquivalence_of_equivalence e)) m

end

end FieldTheoryResults.Spherical.Gadget
