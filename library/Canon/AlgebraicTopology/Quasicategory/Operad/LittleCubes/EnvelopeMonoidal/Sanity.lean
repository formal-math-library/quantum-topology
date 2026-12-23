import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.EnvelopeMonoidal

/-!
# Tests of the monoidal envelope of the little cubes

The unit is initial, a single cube is not, and the symmetry exchanges the components.
-/

open CategoryTheory MonoidalCategory

namespace Operad.LittleCubesTensor.EnvelopeMonoidalSanity

open Envelope

/-- The disjoint-union symmetric monoidal structure on `Env(E_2)`, a closed term; it is not
degenerate: its symmetry on `⟨1⟩ ⊔ ⟨1⟩` is not the identity (`braiding_ne_id`).
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
example : SymmetricCategory (Envelope 2) := inferInstance

/-- The underlying monoidal structure on `Env(E_2)`, a closed term.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
example : MonoidalCategory (Envelope 2) := inferInstance

/-- The unit is the empty union `⟨0⟩`: it has a morphism to every object (the empty embedding).
A reading with the single cube `⟨1⟩` as unit fails this at the target `⟨0⟩`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem unit_hom_nonempty (k : ℕ) (X : Envelope k) : Nonempty (𝟙_ (Envelope k) ⟶ X) :=
  ⟨⟨⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩, fun a ↦ a.elim0⟩⟩

/-- The unit is the empty union: its morphism to any object is unique.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem unit_hom_subsingleton (k : ℕ) (X : Envelope k) : Subsingleton (𝟙_ (Envelope k) ⟶ X) :=
  ⟨fun _ _ ↦ WideSubcategory.hom_ext _ (Subtype.ext (funext fun a ↦ a.elim0))⟩

/-- Non-example: one cube does not embed into the empty union, so `⟨1⟩` is not initial, unlike
the unit.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem isEmpty_one_to_unit (k : ℕ) :
    IsEmpty ((⟨(1 : ℕ)⟩ : Envelope k) ⟶ 𝟙_ (Envelope k)) :=
  ⟨fun f ↦ f.2 0 (by
    rcases (f.hom : Hom k 1 0).1 0 with _ | ⟨j, _⟩
    · rfl
    · exact j.elim0)⟩

/-- The symmetry of `⟨1⟩ ⊔ ⟨1⟩` is not the identity: it exchanges the two cubes. A reading of the
structure as strict with trivial symmetry fails this.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem braiding_ne_id (k : ℕ) :
    (β_ (⟨(1 : ℕ)⟩ : Envelope k) ⟨(1 : ℕ)⟩).hom ≠ 𝟙 _ := by
  intro h
  have h0 := congrArg (fun f ↦ (f.hom : Hom k 2 2).1 0) h
  change some (finAddFlip (m := 1) (n := 1) 0, LittleCube.unit) = some (0, LittleCube.unit) at h0
  have hflip : finAddFlip (m := 1) (n := 1) 0 ≠ 0 := by decide
  exact hflip (congrArg Prod.fst (Option.some.inj h0))

/-- The symmetry `⟨2⟩ ⊔ ⟨1⟩ ≅ ⟨1⟩ ⊔ ⟨2⟩` exchanges the blocks: the second cube of the first
block goes to place `2`. A reading of the symmetry as the reversal of the components would send
it to place `1`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem braiding_apply_one (k : ℕ) :
    (show Hom k 3 3 from (β_ (⟨(2 : ℕ)⟩ : Envelope k) ⟨(1 : ℕ)⟩).hom.hom).1 1 =
      some (2, LittleCube.unit) := by
  change some (finAddFlip (m := 2) (n := 1) 1, LittleCube.unit) = _
  rw [show finAddFlip (m := 2) (n := 1) 1 = 2 by decide]

/-- The tensor product of morphisms is their disjoint union: with `σ` the exchange of the two
cubes of `⟨2⟩`, `σ ⊔ σ` sends the first cube of the second block (place `2`) to place `3`. A
reading that does not shift the second block's targets fails this.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem tensorHom_swap_apply (k : ℕ) :
    (show Hom k 4 4 from ((relabel k (Equiv.swap (0 : Fin 2) 1)).hom ⊗ₘ
      (relabel k (Equiv.swap (0 : Fin 2) 1)).hom).hom).1 2 = some (3, LittleCube.unit) := by
  change (Hom.sum (Hom.ofEquiv (Equiv.swap (0 : Fin 2) 1))
    (Hom.ofEquiv (k := k) (Equiv.swap (0 : Fin 2) 1))).1 (Fin.natAdd 2 0) = _
  rw [Hom.val_sum_natAdd, Hom.val_ofEquiv, Equiv.swap_apply_left]
  rfl

/-- The associator of `⟨1⟩ ⊔ ⟨1⟩ ⊔ ⟨1⟩` fixes every cube: the two bracketings of a disjoint union
are the same space.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem associator_apply (k : ℕ) (a : Fin 3) :
    (show Hom k 3 3 from (α_ (⟨(1 : ℕ)⟩ : Envelope k) ⟨(1 : ℕ)⟩ ⟨(1 : ℕ)⟩).hom.hom).1 a =
      some (a, LittleCube.unit) := by
  fin_cases a <;> rfl

/-- Relabellings compose: relabelling along `e` and then `e'` is relabelling along `e.trans e'`.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem relabel_trans (k : ℕ) {l m n : ℕ} (e : Fin l ≃ Fin m) (e' : Fin m ≃ Fin n) :
    relabel k e ≪≫ relabel k e' = relabel k (e.trans e') :=
  Iso.ext (WideSubcategory.hom_ext _ (Subtype.ext (funext fun a ↦ by
    change some (e' (e a), LittleCube.unit.comp LittleCube.unit) = some (e' (e a), _)
    rw [LittleCube.unit_comp'])))

/-- The structure is symmetric, not merely braided: the symmetry of `⟨2⟩ ⊔ ⟨1⟩` followed by that
of `⟨1⟩ ⊔ ⟨2⟩` is the identity.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem braiding_braiding (k : ℕ) :
    (β_ (⟨(2 : ℕ)⟩ : Envelope k) ⟨(1 : ℕ)⟩).hom ≫ (β_ (⟨(1 : ℕ)⟩ : Envelope k) ⟨(2 : ℕ)⟩).hom =
      𝟙 _ :=
  SymmetricCategory.symmetry _ _

/-- Disjoint union is a structure of topological categories: adding a fixed cube `⟨1⟩` beside an
embedding of `⟨2⟩` into `⟨1⟩` in `Env(E_1)` depends continuously on the embedding.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem continuous_whiskerRight_one :
    Continuous fun f : (⟨(2 : ℕ)⟩ : Envelope 1) ⟶ ⟨(1 : ℕ)⟩ ↦ f ▷ (⟨(1 : ℕ)⟩ : Envelope 1) :=
  (continuous_tensorHom _ _ _ _).comp (continuous_id.prodMk continuous_const)

/-- Mathlib's coherence consequence `λ_𝟙 = ρ_𝟙` holds for the empty union.
See more: Lurie, Higher Algebra, Remark 5.1.0.5, pdf p. 759.
Catalogue: ht-con-symmetric-monoidal-envelope. -/
theorem unitors_equal' (k : ℕ) :
    (λ_ (𝟙_ (Envelope k))).hom = (ρ_ (𝟙_ (Envelope k))).hom :=
  unitors_equal

end Operad.LittleCubesTensor.EnvelopeMonoidalSanity
