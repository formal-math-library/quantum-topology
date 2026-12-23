import Canon.CategoryTheory.Bicategory.AdjointSubcategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

open Set CategoryTheory MonoidalCategory Manifold
open scoped Manifold ContDiff

noncomputable section
universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "𝔽" n:max =>
  EuclideanSpace ℝ (Fin (n + 1 - Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))

open ClosedFramedManifold in
/-- The symmetric monoidal structure of `Bord^fr⟨n, n+1⟩` (Freed's `Bordfr⟨n-1,n⟩`, index shifted
by one) given by disjoint union: a monoidal and symmetric structure on `C.toCategory`, with the
tensor of objects a disjoint union of framed manifolds, the unit empty, the tensor of bordisms a
disjoint union of framed bordisms, and associator, unitors and braiding the classes of cylinders
over framing-preserving diffeomorphisms, carrying the product framing (time vector chart-free).
The print fixes only that the monoidal structure is disjoint union; the empty unit, the swap
cylinder as symmetry and the product framing of the cylinders are readings, not print.
See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
See more: Daniel S. Freed, The cobordism hypothesis, pdf p. 6, prose, unnumbered.
Catalogue: qt-def-framed-bordism-category. -/
structure UnstablyFramedBordismCategory.DisjointUnionBraiding {n : ℕ}
    (C : UnstablyFramedBordismCategory.{u} n) where
  /-- The monoidal structure on `C.toCategory`.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  monoidal : @MonoidalCategory (ClosedFramedManifold.{u} n) C.toCategory
  /-- The symmetry on the monoidal structure.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  symmetric : @SymmetricCategory (ClosedFramedManifold.{u} n) C.toCategory monoidal
  /-- The inclusion of the left summand into the carrier of `Y ⊗ Y'`.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  inl : ∀ Y Y' : ClosedFramedManifold.{u} n, Y.carrier → (monoidal.tensorObj Y Y').carrier
  /-- The inclusion of the right summand into the carrier of `Y ⊗ Y'`.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  inr : ∀ Y Y' : ClosedFramedManifold.{u} n, Y'.carrier → (monoidal.tensorObj Y Y').carrier
  /-- `Y ⊗ Y'` is the disjoint union of `Y` and `Y'`: smooth embeddings with complementary ranges,
  along which the framing of `Y ⊗ Y'` restricts to those of the summands.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  isDisjointUnion : ∀ Y Y' : ClosedFramedManifold.{u} n,
    IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ (inl Y Y') ∧ IsSmoothEmbedding (𝓡 n) (𝓡 n) ∞ (inr Y Y') ∧
    (∀ y a v, ((monoidal.tensorObj Y Y').framing.toFraming.toTrivialization
        ⟨inl Y Y' y, (a, mfderiv (𝓡 n) (𝓡 n) (inl Y Y') y v)⟩).2 =
      (Y.framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2) ∧
    (∀ y a v, ((monoidal.tensorObj Y Y').framing.toFraming.toTrivialization
        ⟨inr Y Y' y, (a, mfderiv (𝓡 n) (𝓡 n) (inr Y Y') y v)⟩).2 =
      (Y'.framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2) ∧
    IsCompl (range (inl Y Y')) (range (inr Y Y'))
  /-- The unit has an empty carrier (a reading, not print).
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  isEmpty_tensorUnit : IsEmpty (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
    monoidal.toMonoidalCategoryStruct).carrier
  /-- The tensor of two bordism classes is the class of a disjoint union of representatives.
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  tensorHom_eq : ∀ {Y₀ Y₁ Y₀' Y₁' : ClosedFramedManifold.{u} n} (W : Cobordism Y₀ Y₁)
    (W' : Cobordism Y₀' Y₁'), ∃ V : Cobordism (monoidal.tensorObj Y₀ Y₀')
      (monoidal.tensorObj Y₁ Y₁'), (∃ (k : W.W → V.W) (k' : W'.W → V.W),
        IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k ∧ IsSmoothEmbedding (𝓑 n) (𝓑 n) ∞ k' ∧
        IsCarriedBy W.framing V.framing k ∧ IsCarriedBy W'.framing V.framing k' ∧
        IsCompl (range k) (range k') ∧
        k ∘ W.inclIn = V.inclIn ∘ inl Y₀ Y₀' ∧ k' ∘ W'.inclIn = V.inclIn ∘ inr Y₀ Y₀' ∧
        k ∘ W.inclOut = V.inclOut ∘ inl Y₁ Y₁' ∧ k' ∘ W'.inclOut = V.inclOut ∘ inr Y₁ Y₁') ∧
      monoidal.tensorHom (Quot.mk _ W) (Quot.mk _ W') = Quot.mk _ V
  /-- The associator is the class of a cylinder over a framing-preserving diffeomorphism that
  re-brackets the summands, the cylinder carrying the product framing (a reading, not print).
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  associator_eq : ∀ X Y Z : ClosedFramedManifold.{u} n,
    ∃ (V : Cobordism (monoidal.tensorObj (monoidal.tensorObj X Y) Z)
      (monoidal.tensorObj X (monoidal.tensorObj Y Z)))
      (φ : Diffeomorph (𝓡 n) (𝓡 n) (monoidal.tensorObj (monoidal.tensorObj X Y) Z).carrier
        (monoidal.tensorObj X (monoidal.tensorObj Y Z)).carrier ∞)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((monoidal.tensorObj (monoidal.tensorObj X Y) Z).carrier ×
        unitInterval) V.W ∞),
      (∀ y, F (y, 0) = V.inclIn y) ∧ (∀ y, F (y, 1) = V.inclOut (φ y)) ∧
      (∀ y (a : 𝔽 n) v,
        ((monoidal.tensorObj X (monoidal.tensorObj Y Z)).framing.toFraming.toTrivialization
          ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((monoidal.tensorObj (monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
          ⟨y, (a, v)⟩).2) ∧
      (∀ y (t : unitInterval) (a : 𝔽 n) v, (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 =
        (((monoidal.tensorObj (monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((monoidal.tensorObj (monoidal.tensorObj X Y) Z).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) ∧
      (∀ x, φ (inl _ _ (inl X Y x)) = inl _ _ x) ∧ (∀ z, φ (inr _ _ z) = inr X _ (inr Y Z z)) ∧
      (∀ y, φ (inl _ _ (inr X Y y)) = inr _ _ (inl _ Z y)) ∧
      @Iso.hom _ C.toCategory _ _ (monoidal.associator X Y Z) = Quot.mk _ V
  /-- The left unitor is the class of a cylinder over a framing-preserving diffeomorphism that is
  the identity on the summand `X`, the cylinder carrying the product framing (a reading).
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  leftUnitor_eq : ∀ X : ClosedFramedManifold.{u} n,
    ∃ (V : Cobordism (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X) X)
      (φ : Diffeomorph (𝓡 n) (𝓡 n) (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X).carrier X.carrier ∞)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X).carrier × unitInterval) V.W ∞),
      (∀ y, F (y, 0) = V.inclIn y) ∧ (∀ y, F (y, 1) = V.inclOut (φ y)) ∧
      (∀ y (a : 𝔽 n) v, (X.framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2) ∧
      (∀ y (t : unitInterval) (a : 𝔽 n) v, (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 =
        (((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct) X).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) ∧
      (∀ x, φ (inr _ X x) = x) ∧ @Iso.hom _ C.toCategory _ _ (monoidal.leftUnitor X) = Quot.mk _ V
  /-- The right unitor is the class of a cylinder over a framing-preserving diffeomorphism that
  is the identity on the summand `X`, the cylinder carrying the product framing (a reading).
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  rightUnitor_eq : ∀ X : ClosedFramedManifold.{u} n,
    ∃ (V : Cobordism (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)) X)
      (φ : Diffeomorph (𝓡 n) (𝓡 n) (@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)).carrier X.carrier ∞)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)).carrier × unitInterval) V.W ∞),
      (∀ y, F (y, 0) = V.inclIn y) ∧ (∀ y, F (y, 1) = V.inclOut (φ y)) ∧
      (∀ y (a : 𝔽 n) v, (X.framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2) ∧
      (∀ y (t : unitInterval) (a : 𝔽 n) v, (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 =
        (((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
            ⟨y, (a, v)⟩).2.2, WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((@MonoidalCategoryStruct.tensorObj _ C.toCategory
        monoidal.toMonoidalCategoryStruct X (@MonoidalCategoryStruct.tensorUnit _ C.toCategory
          monoidal.toMonoidalCategoryStruct)).framing.toFraming.toTrivialization
              ⟨y, (a, v)⟩).2.1 i)) ∧
      (∀ x, φ (inl X _ x) = x) ∧ @Iso.hom _ C.toCategory _ _ (monoidal.rightUnitor X) = Quot.mk _ V
  /-- The braiding is the class of the cylinder over a framing-preserving diffeomorphism that
  swaps the summands, the cylinder carrying the product framing (a reading, not print).
  See more: Daniel S. Freed, The cobordism hypothesis, Definition 2.5, pdf p. 5.
  Catalogue: qt-def-framed-bordism-category. -/
  braiding_eq : ∀ Y Y' : ClosedFramedManifold.{u} n,
    ∃ (V : Cobordism (monoidal.tensorObj Y Y') (monoidal.tensorObj Y' Y))
      (φ : Diffeomorph (𝓡 n) (𝓡 n) (monoidal.tensorObj Y Y').carrier
        (monoidal.tensorObj Y' Y).carrier ∞)
      (F : Diffeomorph (𝓑 n) (𝓑 n) ((monoidal.tensorObj Y Y').carrier × unitInterval) V.W ∞),
      (∀ y, F (y, 0) = V.inclIn y) ∧ (∀ y, F (y, 1) = V.inclOut (φ y)) ∧
      (∀ y (a : 𝔽 n) v, ((monoidal.tensorObj Y' Y).framing.toFraming.toTrivialization
        ⟨φ y, (a, mfderiv (𝓡 n) (𝓡 n) φ y v)⟩).2 =
        ((monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2) ∧
      (∀ y (t : unitInterval) (a : 𝔽 n) v, (V.framing.toFraming.toTrivialization ⟨F (y, t),
          (0, (∑ i, WithLp.ofLp a i) • (show TangentSpace (𝓑 n) (F (y, t)) from
              mfderivWithin 𝓘(ℝ, ℝ) (𝓑 n) (fun s : ℝ => F (y, projIcc 0 1 zero_le_one s))
                (Icc 0 1) (t : ℝ) (1 : ℝ)) +
            mfderiv (𝓑 n) (𝓑 n) F (y, t) (v, (0 : EuclideanSpace ℝ (Fin 1))))⟩).2.2 =
        (((monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2.2,
          WithLp.toLp 2 fun _ => ∑ i, WithLp.ofLp
            ((monoidal.tensorObj Y Y').framing.toFraming.toTrivialization ⟨y, (a, v)⟩).2.1 i)) ∧
      φ ∘ Sum.elim (inl Y Y') (inr Y Y') = Sum.elim (inr Y' Y) (inl Y' Y) ∧
      @Iso.hom _ C.toCategory _ _ (symmetric.braiding Y Y') = Quot.mk _ V

end
