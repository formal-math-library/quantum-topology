import Canon.Lemmas.EtaleDuality.Biduality

/-!
# Reflexive objects of a triangulated category with a duality

Let `D` be an exact functor from `𝒯ᵒᵖ` to `𝒯` with natural morphisms `K ⟶ D (D K)`, and let
`c` be a triangulated subcategory. The objects of `c` that are reflexive and whose duals belong to
`c` form a triangulated subcategory.

## Main definitions

* `EtaleDuality.isReflexive`: these objects.

## Main results

* `EtaleDuality.isReflexive_of_dual`: reflexivity descends along a pair of functors that detects
  zero, if one of them takes duals to duals and the other does so up to a shift.
-/

open CategoryTheory Limits Pretriangulated Opposite

namespace EtaleDuality

section

variable {𝒯 : Type*} [Category* 𝒯] [HasShift 𝒯 ℤ] {D : 𝒯ᵒᵖ ⥤ 𝒯}

/-- The objects with a property `c` that are reflexive for a duality `D`, as well as their shifts,
and whose duals have the property. -/
def isReflexive (c : ObjectProperty 𝒯) (η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D) : ObjectProperty 𝒯 :=
  c ⊓ (c.inverseImage D).unop ⊓ η.shiftInvertible

variable {c : ObjectProperty 𝒯} {η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D} {K : 𝒯}

/-- A reflexive object is isomorphic to the dual of its dual. -/
theorem isIso_of_isReflexive (hK : isReflexive c η K) : IsIso (η.app K) :=
  (NatTrans.isIso_app_iff_of_iso η ((shiftFunctorZero 𝒯 ℤ).app K)).1 (hK.2 0)

variable [c.IsClosedUnderIsomorphisms]

instance : (isReflexive c η).IsClosedUnderIsomorphisms := by
  unfold isReflexive
  infer_instance

variable [Preadditive 𝒯] [HasZeroObject 𝒯] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive]
  [Pretriangulated 𝒯] [D.IsOpExact]

instance [c.IsTriangulated] : (isReflexive c η).IsTriangulated := by
  unfold isReflexive
  infer_instance

/-- The dual of a reflexive object is reflexive. -/
theorem isReflexive_dual (hη : ∀ K, η.app (D.obj (op K)) ≫ D.map (η.app K).op = 𝟙 _)
    (hK : isReflexive c η K) : isReflexive c η (D.obj (op K)) := by
  have := isIso_of_isReflexive hK
  refine ⟨⟨hK.1.2, c.prop_of_iso (asIso (η.app K)) hK.1.1⟩, fun n ↦ ?_⟩
  have := hK.2 (-n)
  have : IsIso (η.app (D.obj (op (K⟦-n⟧))) ≫ D.map (η.app (K⟦-n⟧)).op) :=
    (hη _).symm ▸ inferInstance
  have h : IsIso (η.app (D.obj (op (K⟦-n⟧)))) :=
    .of_isIso_comp_right _ (D.map (η.app (K⟦-n⟧)).op)
  exact (NatTrans.isIso_app_iff_of_iso η
    (D.nonempty_obj_shift_iso K (-n) n (neg_add_cancel n)).some).1 h

end

variable {𝒯 𝒱 𝒮 : Type*} [Category* 𝒯] [Category* 𝒱] [Category* 𝒮] [Preadditive 𝒯]
  [Preadditive 𝒱] [Preadditive 𝒮] [HasZeroObject 𝒯] [HasZeroObject 𝒱] [HasZeroObject 𝒮]
  [HasShift 𝒯 ℤ] [HasShift 𝒱 ℤ] [HasShift 𝒮 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive]
  [∀ n : ℤ, (shiftFunctor 𝒱 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive]
  [Pretriangulated 𝒯] [Pretriangulated 𝒱] [Pretriangulated 𝒮]
  {D : 𝒯ᵒᵖ ⥤ 𝒯} [D.IsOpExact] {D' : 𝒱ᵒᵖ ⥤ 𝒱} [D'.IsOpExact] {E : 𝒮ᵒᵖ ⥤ 𝒮} [E.IsOpExact]
  {c : ObjectProperty 𝒯} [c.IsTriangulated] [c.IsClosedUnderIsomorphisms]
  {c' : ObjectProperty 𝒱} [c'.IsTriangulated] [c'.IsClosedUnderIsomorphisms]
  {η : 𝟭 𝒯 ⟶ D.rightOp ⋙ D} {η' : 𝟭 𝒱 ⟶ D'.rightOp ⋙ D'}
  (V : 𝒯 ⥤ 𝒱) [V.CommShift ℤ] [V.IsTriangulated]
  (R : c.FullSubcategory ⥤ 𝒮) [R.CommShift ℤ] [R.IsTriangulated] (m : ℤ)

/-- An object `K` of `𝒯` is reflexive if its image in `𝒱` is, all objects of `𝒮` are, the functor
`V` takes duals to duals, `R` does so up to a shift, and `V` and `R` together detect zero. -/
theorem isReflexive_of_dual (hη : ∀ K, η.app (D.obj (op K)) ≫ D.map (η.app K).op = 𝟙 _)
    (hη' : ∀ K, η'.app (D'.obj (op K)) ≫ D'.map (η'.app K).op = 𝟙 _)
    (hV : ∀ K, Nonempty (V.obj (D.obj (op K)) ≅ D'.obj (op (V.obj K))))
    (hV' : ∀ K, IsIso (η'.app (V.obj K)) → IsIso (V.map (η.app K)))
    (hR : ∀ K L : c.FullSubcategory, Nonempty (L.obj ≅ D.obj (op K.obj)) →
      Nonempty (R.obj L ≅ (E.obj (op (R.obj K)))⟦m⟧))
    (hE : ∀ N, Nonempty (N ≅ E.obj (op (E.obj (op N)))))
    (hS : ∀ A C : 𝒮, Nonempty (A ≅ A ⊞ C) → IsZero C)
    (h₁ : ∀ K, c K → isReflexive c' η' (V.obj K) → c (D.obj (op K)))
    (h₂ : ∀ K : c.FullSubcategory, IsZero (V.obj K.obj) → IsZero (R.obj K) → IsZero K.obj)
    {K : 𝒯} (hK : c K) (hVK : isReflexive c' η' (V.obj K)) : isReflexive c η K := by
  let P : ObjectProperty 𝒯 := c ⊓ (isReflexive c' η').inverseImage V
  have hD (K : P.FullSubcategoryᵒᵖ) : P (D.obj (op K.unop.obj)) :=
    ⟨h₁ _ K.unop.2.1 K.unop.2.2,
      (isReflexive c' η').prop_of_iso (hV _).some.symm (isReflexive_dual hη' K.unop.2.2)⟩
  let DP : P.FullSubcategoryᵒᵖ ⥤ P.FullSubcategory := P.lift (P.ι.op ⋙ D) hD
  let ηP : 𝟭 P.FullSubcategory ⟶ DP.rightOp ⋙ DP :=
    { app K := ObjectProperty.homMk (η.app K.obj)
      naturality _ _ f := ObjectProperty.hom_ext _ (η.naturality f.hom) }
  have : (DP ⋙ P.ι).IsOpExact := inferInstanceAs (P.ι.op ⋙ D).IsOpExact
  have : DP.IsOpExact := DP.isOpExact_of_comp P.ι
  refine ⟨⟨hK, h₁ _ hK hVK⟩, fun n ↦ ?_⟩
  have hKn : P (K⟦n⟧) := P.le_shift n _ ⟨hK, hVK⟩
  have := isIso_of_dual (D := DP) (E := E) (c.lift P.ι (fun K ↦ K.2.1) ⋙ R) m ηP
    (fun K ↦ ObjectProperty.hom_ext _ (hη K.obj)) (fun K ↦ hR _ _ ⟨Iso.refl _⟩) hE hS
    (fun {K C} f g hT hC ↦ ?_) ⟨_, hKn⟩
  · exact inferInstanceAs (IsIso (P.ι.map (ηP.app ⟨_, hKn⟩)))
  · exact .of_full_of_faithful_of_isZero P.ι C (h₂ ⟨C.obj, C.2.1⟩
      ((Triangle.isZero₃_iff_isIso₁ _ (V.map_distinguished _ (P.ι.map_distinguished _ hT))).2
        (hV' _ (isIso_of_isReflexive K.2.2))) hC)

end EtaleDuality
