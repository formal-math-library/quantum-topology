import Canon.CategoryTheory.Triangulated.ExtensionClosure

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C : Type*} [Category* C]

/-- The zero objects form an isomorphism-closed property. -/
private lemma isZero_isClosedUnderIsomorphisms :
    IsClosedUnderIsomorphisms (fun X : C => IsZero X) :=
  ⟨fun e h => h.of_iso e.symm⟩

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

/-- The zero objects are stable under extensions. -/
private lemma isZero_isTriangulatedClosed₂ :
    IsTriangulatedClosed₂ (fun X : C => IsZero X) := by
  have : IsClosedUnderIsomorphisms (fun X : C => IsZero X) := isZero_isClosedUnderIsomorphisms
  exact IsTriangulatedClosed₂.mk' fun T hT h₁ h₃ => Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃

/-- `A * {[0]}` is the isomorphism closure of `A` (Mathlib notions only). -/
private lemma extensionProduct_isZero (A : ObjectProperty C) :
    extensionProduct A (fun X => IsZero X) = A.isoClosure := by
  apply le_antisymm
  · rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hZ
    exact ⟨Y, hY, ⟨(asIso f).symm⟩⟩
  · rw [isoClosure_le_iff]
    exact le_extensionProduct_left (fun X => IsZero X)

/-- Degenerate case: the `*`-product of the one-term sequence `[A]` is the set of classes `[A]`,
i.e. the isomorphism closure of `A` (neither empty nor everything).
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
theorem iteratedExtensionProduct_singleton (A : ObjectProperty C) :
    iteratedExtensionProduct [A] = A.isoClosure := by
  rw [iteratedExtensionProduct_cons, iteratedExtensionProduct_nil, extensionProduct_isZero]

/-- Agreement with Mathlib's binary `*`: the product of `[A, B]` is `extensionProduct A B`, the
classes `[X]` with a distinguished triangle `U ⟶ X ⟶ V ⟶ U⟦1⟧`, `U ∈ A`, `V ∈ B` (in this order).
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
theorem iteratedExtensionProduct_pair (A B : ObjectProperty C) :
    iteratedExtensionProduct [A, B] = extensionProduct A B := by
  rw [iteratedExtensionProduct_cons, iteratedExtensionProduct_singleton,
    extensionProduct_isoClosure_right]

/-- Agreement with Mathlib's powers: the product of `n + 1` copies of `A` is
`A.isoClosure.extensionProductIter n`.
Catalogue: rt-con-iterated-star-product-sequence-subsets. -/
theorem iteratedExtensionProduct_replicate (A : ObjectProperty C) (n : ℕ) :
    iteratedExtensionProduct (List.replicate (n + 1) A) = A.isoClosure.extensionProductIter n := by
  induction n with
  | zero => exact iteratedExtensionProduct_singleton A
  | succ n ih =>
    rw [List.replicate_succ, iteratedExtensionProduct_cons, ih, extensionProductIter_succ,
      extensionProduct_isoClosure_left]

/-- The extension closure of the zero objects is the zero objects (the `q = 0` term
`{[0]}` of BBD 1.3.11 (i)).
Catalogue: rt-con-extension-closure-subcategory. -/
theorem triangExtensionClosure_isZero :
    triangExtensionClosure (fun X : C => IsZero X) = fun X => IsZero X := by
  funext X
  apply propext
  constructor
  · intro hX
    exact hX _ isZero_isClosedUnderIsomorphisms isZero_isTriangulatedClosed₂ le_rfl
      (fun _ h => h)
  · intro hX Q _ _ _ hZ
    exact hZ X hX

/-- Degenerate case: the extension closure of the empty class is the zero objects, not empty
(BBD's empty `*`-product is `{[0]}`).
Catalogue: rt-con-extension-closure-subcategory. -/
theorem triangExtensionClosure_bot :
    triangExtensionClosure (⊥ : ObjectProperty C) = fun X => IsZero X := by
  funext X
  apply propext
  constructor
  · intro hX
    exact hX _ isZero_isClosedUnderIsomorphisms isZero_isTriangulatedClosed₂ bot_le
      (fun _ h => h)
  · intro hX Q _ _ _ hZ
    exact hZ X hX

/-- Characterisation, easy half of `[EA] = ⋃_q [A] * ⋯ * [A]`: every `q`-fold `*`-product of `A`
(including `q = 0`, the zero objects) lies in `EA`.
Catalogue: rt-con-extension-closure-subcategory. -/
theorem iteratedExtensionProduct_replicate_le_triangExtensionClosure (A : ObjectProperty C)
    (q : ℕ) : iteratedExtensionProduct (List.replicate q A) ≤ triangExtensionClosure A := by
  induction q with
  | zero =>
    intro X hX Q _ _ _ hZ
    exact hZ X hX
  | succ q ih =>
    rintro X ⟨Y, Z, f, g, h, hT, hY, hZ⟩ Q hQi hQe hA hQ0
    have := hQi
    have := hQe
    exact ext_of_isTriangulatedClosed₂ Q _ hT (hA Y hY) (ih Z hZ Q hQi hQe hA hQ0)

/-- Characterisation: `EA` is strictly full (closed under isomorphisms).
Catalogue: rt-con-extension-closure-subcategory. -/
theorem triangExtensionClosure_isClosedUnderIsomorphisms (A : ObjectProperty C) :
    (triangExtensionClosure A).IsClosedUnderIsomorphisms :=
  ⟨fun e hX Q hQi hQe hA hQ0 => by
    have := hQi
    exact Q.prop_of_iso e (hX Q hQi hQe hA hQ0)⟩

end CategoryTheory.ObjectProperty
