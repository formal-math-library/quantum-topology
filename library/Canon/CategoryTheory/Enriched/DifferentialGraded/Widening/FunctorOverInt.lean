import Canon.CategoryTheory.Enriched.DifferentialGraded
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Int.Field

open CategoryTheory

namespace DGFunctorWidening

/-- The complex of the dg algebra `R[t, t⁻¹]`, `|t| = 1`, over `k`: `R` in every degree, with
`d_n = id` for `n` odd and `d_n = 0` for `n` even.

See more: Lurie, Higher Algebra, Definition 1.3.1.18, pdf p. 85 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
@[reducible] noncomputable def laurentComplex (k R : Type) [CommRing k] [CommRing R]
    [Algebra k R] : ChainComplex (ModuleCat.{0} k) ℤ where
  X _ := ModuleCat.of k R
  d i j := if j + 1 = i ∧ i % 2 = 1 then 𝟙 _ else 0
  shape i j h := if_neg fun h' ↦ h h'.1
  d_comp_d' i j l hij hjl := by
    simp only [ComplexShape.down_Rel] at hij hjl
    split_ifs <;> first | omega | simp

/-- The Leibniz rule `d(g ∘ f) = dg ∘ f + (-1)^p g ∘ df` for the product of `R[t, t⁻¹]`.

See more: Lurie, Higher Algebra, Definition 1.3.1.1, pdf p. 80.
Catalogue: ht-def-differential-graded-functor. -/
theorem laurent_leibniz (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (p q n p' q' n' : ℤ) (h : p + q = n) (hp : p' + 1 = p) (hq : q' + 1 = q) (hn : n' + 1 = n)
    (g : (laurentComplex k R).X p) (f : (laurentComplex k R).X q) :
    ((laurentComplex k R).d n n').hom (LinearMap.mul k R g f) =
      LinearMap.mul k R (((laurentComplex k R).d p p').hom g) f +
        p.negOnePow • LinearMap.mul k R g (((laurentComplex k R).d q q').hom f) := by
  dsimp only [laurentComplex]
  rcases Int.emod_two_eq_zero_or_one p with hp2 | hp2
  · rw [Int.negOnePow_even p (Int.even_iff.2 hp2)]
    split_ifs <;> first | omega | simp
  · rw [Int.negOnePow_odd p (Int.odd_iff.2 hp2)]
    split_ifs <;> first | omega | simp

/-- The dg category over `k` on a type `C` whose every mapping complex is `R[t, t⁻¹]`:
composition the product, identities `1`.

See more: Lurie, Higher Algebra, Definition 1.3.1.1, pdf p. 80 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
@[reducible] noncomputable def laurentDG (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (C : Type) : EnrichedDGCategory.{0} k C where
  hom _ _ := laurentComplex k R
  comp _ _ _ _ := LinearMap.mul k R
  id _ := (1 : R)
  leibniz := laurent_leibniz k R
  id_comp _ f := one_mul f
  comp_id _ g := mul_one g
  assoc _ _ _ _ _ _ _ _ _ _ h g f := mul_assoc h g f

/-- `ℤ[t, t⁻¹]` as a one-object dg category over `ℤ`, on `Unit`.

See more: Lurie, Higher Algebra, Definition 1.3.1.1, pdf p. 80 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
noncomputable scoped instance intLaurent : EnrichedDGCategory.{0} ℤ Unit :=
  laurentDG ℤ ℤ Unit

/-- `𝔽₂[t, t⁻¹]` as a one-object dg category over `ℤ`, on `Fin 1`.

See more: Lurie, Higher Algebra, Definition 1.3.1.1, pdf p. 80 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
noncomputable scoped instance modTwoLaurent : EnrichedDGCategory.{0} ℤ (Fin 1) :=
  laurentDG ℤ (ZMod 2) (Fin 1)

/-- `𝔽₂[t, t⁻¹]` as a one-object dg category over the field `𝔽₂`, on `Unit` (the printed case).

See more: Lurie, Higher Algebra, Definition 1.3.1.1, pdf p. 80 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
noncomputable scoped instance fieldLaurent : EnrichedDGCategory.{0} (ZMod 2) Unit :=
  laurentDG (ZMod 2) (ZMod 2) Unit

/-- Reduction mod 2 on the complexes, `ℤ[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, a chain map of `ℤ`-modules.

See more: Lurie, Higher Algebra, Definition 1.3.1.18, pdf p. 85 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
noncomputable def reductionChainMap : laurentComplex ℤ ℤ ⟶ laurentComplex ℤ (ZMod 2) where
  f _ := ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    dsimp only [laurentComplex]
    split_ifs <;> simp

/-- Reduction mod 2, `ℤ[t, t⁻¹] → 𝔽₂[t, t⁻¹]`, as a differential graded functor over `ℤ`:
the coefficient ring `ℤ` is not a field, a case that Lurie's definition excludes.
See more: Lurie, Higher Algebra, Definition 1.3.1.18, p. 85 (the example itself is not from the
source).
Catalogue: ht-def-differential-graded-functor. -/
noncomputable def reductionModTwo : EnrichedDGFunctor ℤ Unit (Fin 1) where
  obj _ := 0
  map _ _ := reductionChainMap
  map_id _ := map_one (Int.castRingHom (ZMod 2))
  map_comp _ _ _ _ g f := map_mul (Int.castRingHom (ZMod 2)) (show ℤ from g) (show ℤ from f)

/-- Fact (1), the declaration at the named instance: the dg functor `reductionModTwo` over `ℤ`
sends `3t` to `t` (and so is not zero).
See more: Lurie, Higher Algebra, Definition 1.3.1.18, pdf p. 85 (the example is uncited).
Catalogue: ht-def-differential-graded-functor. -/
theorem reductionModTwo_three :
    ((reductionModTwo.map () ()).f 1).hom (3 : ℤ) = (1 : ZMod 2) := by
  simp [reductionModTwo, reductionChainMap]
  rfl

/-- Fact (2), the dropped assumption negated at that instance: the ring `ℤ` of coefficients of
`reductionModTwo` is not a field.
See more: Lurie, Higher Algebra, Definition 1.3.1.18, p. 85 (where the ground ring is assumed to
be a field).
Catalogue: ht-def-differential-graded-functor. -/
theorem coefficients_not_isField : ¬ IsField ℤ :=
  Int.not_isField

/-- The two facts in one statement: a dg functor over `ℤ` exists that sends `3t` to `t`, and `ℤ` is
not a field.
See more: Lurie, Higher Algebra, Definition 1.3.1.18, pdf p. 85.
Catalogue: ht-def-differential-graded-functor. -/
theorem widening_witness :
    (∃ F : EnrichedDGFunctor ℤ Unit (Fin 1), ((F.map () ()).f 1).hom (3 : ℤ) = (1 : ZMod 2)) ∧
      ¬ IsField ℤ :=
  ⟨⟨reductionModTwo, reductionModTwo_three⟩, coefficients_not_isField⟩

/-- An instance in the printed case (the definition of `EnrichedDGFunctor.id` evaluated; true over
every commutative ring): over the field `𝔽₂`, `𝔽₂[t, t⁻¹]` has a dg functor (the
identity), which sends `t` to `t` (by evaluation alone).
See more: Lurie, Higher Algebra, Definition 1.3.1.18, pdf p. 85.
Catalogue: ht-def-differential-graded-functor. -/
theorem printed_case :
    IsField (ZMod 2) ∧
      (((EnrichedDGFunctor.id (k := ZMod 2) Unit).map () ()).f 1).hom (1 : ZMod 2) =
        (1 : ZMod 2) :=
  ⟨Field.toIsField (ZMod 2), rfl⟩

end DGFunctorWidening
