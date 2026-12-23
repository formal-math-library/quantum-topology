import Canon.CategoryTheory.Triangulated.TStructure.Amplitude
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Products.Basic

namespace CategoryTheory.Triangulated.TStructure.AmplitudeSanity

open Limits ZeroObject Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-- The translation `⟦1⟧` has cohomological amplitude `[-1, -1]`.
Catalogue: rt-def-cohomological-amplitude-functor. -/
theorem shift_one_hasCohomologicalAmplitude :
    (shiftFunctor C (1 : ℤ)).HasCohomologicalAmplitude t t ((-1 : ℤ) : WithBot ℤ)
      ((-1 : ℤ) : WithTop ℤ) where
  ge n hn X hX := by
    obtain rfl : (-1 : ℤ) = n := by exact_mod_cast hn
    exact t.ge_shift 0 1 (-1) (by omega) X hX
  le n hn X hX := by
    obtain rfl : (-1 : ℤ) = n := by exact_mod_cast hn
    exact t.le_shift 0 1 (-1) (by omega) X hX

/-- The identity functor has cohomological amplitude `[0, 1]`.
Catalogue: rt-def-cohomological-amplitude-functor. -/
theorem id_hasCohomologicalAmplitude_zero_one :
    (𝟭 C).HasCohomologicalAmplitude t t ((0 : ℤ) : WithBot ℤ) ((1 : ℤ) : WithTop ℤ) where
  ge n hn X hX := by
    obtain rfl : (0 : ℤ) = n := by exact_mod_cast hn
    exact hX
  le n hn X hX := by
    obtain rfl : (1 : ℤ) = n := by exact_mod_cast hn
    exact t.le_monotone (by omega) X hX

/-- Every functor has cohomological amplitude `[-∞, +∞]`.
Catalogue: rt-def-cohomological-amplitude-functor. -/
theorem hasCohomologicalAmplitude_bot_top (T : C ⥤ C) :
    T.HasCohomologicalAmplitude t t ⊥ ⊤ where
  ge _ hn := (WithBot.bot_ne_coe hn).elim
  le _ hn := (WithTop.top_ne_coe hn).elim

/-- Non-instance: the identity functor is not of amplitude `[1, 1]` as soon as the heart has a
nonzero object.
Catalogue: rt-def-cohomological-amplitude-functor. -/
theorem not_id_hasCohomologicalAmplitude_one_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X) :
    ¬ (𝟭 C).HasCohomologicalAmplitude t t ((1 : ℤ) : WithBot ℤ) ((1 : ℤ) : WithTop ℤ) :=
  fun h => by
    have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
    have : t.IsGE X 1 := ⟨h.ge 1 rfl X ((t.mem_heart_iff X).1 hX).2.ge⟩
    exact h0 (t.isZero X 0 1)

/-- The evaluation (identity) multifunctor in one variable is t-exact.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
theorem isTExactMulti_eval :
    IsTExactMulti (fun _ : Unit => t) t (Pi.eval (fun _ : Unit => C) ()) :=
  ⟨fun _ hK => hK (), fun _ hK => hK ()⟩

/-- Non-instance: `⟦1⟧` is not t-exact (not left t-exact) when the heart has a nonzero object.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
theorem not_isTExactMulti_shift_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X) :
    ¬ IsTExactMulti (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (1 : ℤ)) := fun h => by
  have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
  have : t.IsGE (X⟦(1 : ℤ)⟧) 0 :=
    ⟨h.isLeftTExact (fun _ => X) fun _ => ((t.mem_heart_iff X).1 hX).2.ge⟩
  have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
  exact h0 (((shiftFunctor C (-1 : ℤ)).map_isZero (t.isZero (X⟦(1 : ℤ)⟧) (-1) 0)).of_iso
    ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by omega)).app X).symm)

/-- Non-instance: `⟦-1⟧` is not t-exact (not right t-exact) when the heart has a nonzero object.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
theorem not_isTExactMulti_shift_neg_one (X : C) (hX : t.heart X) (h0 : ¬ IsZero X) :
    ¬ IsTExactMulti (fun _ : Unit => t) t
      (Pi.eval (fun _ : Unit => C) () ⋙ shiftFunctor C (-1 : ℤ)) := fun h => by
  have : t.IsGE X 0 := ((t.mem_heart_iff X).1 hX).2
  have : t.IsLE (X⟦(-1 : ℤ)⟧) 0 :=
    ⟨h.isRightTExact (fun _ => X) fun _ => ((t.mem_heart_iff X).1 hX).1.le⟩
  have : t.IsGE (X⟦(-1 : ℤ)⟧) 1 := t.isGE_shift X 0 (-1) 1
  exact h0 (((shiftFunctor C (1 : ℤ)).map_isZero (t.isZero (X⟦(-1 : ℤ)⟧) 0 1)).of_iso
    ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by omega)).app X).symm)

section Hearts

variable {ι : Type*} {P : ι → Type*} [∀ i, Category* (P i)] [∀ i, Preadditive (P i)]
  [∀ i, HasZeroObject (P i)] [∀ i, HasShift (P i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]
  (tP : ∀ i, TStructure (P i)) [IsTriangulated C]

/-- For a t-exact multifunctor `T` and objects `K_i` of the hearts, `ᵖT(K_i)` is `T(K_i)` itself
(up to isomorphism): `T(K_i)` already lies in the heart.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
theorem nonempty_pHeartMulti_obj_iso {T : (∀ i, P i) ⥤ C} (hT : IsTExactMulti tP t T)
    (K : ∀ i, (tP i).heart.FullSubcategory) :
    Nonempty (((T.pHeartMulti tP t).obj K).obj ≅ T.obj fun i => (K i).obj) := by
  have : t.IsLE (T.obj fun i => (K i).obj) 0 :=
    ⟨hT.isRightTExact _ fun i => (((tP i).mem_heart_iff _).1 (K i).property).1.le⟩
  have : t.IsGE (T.obj fun i => (K i).obj) 0 :=
    ⟨hT.isLeftTExact _ fun i => (((tP i).mem_heart_iff _).1 (K i).property).2.ge⟩
  let e₀ : (T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧ ≅ T.obj fun i => (K i).obj :=
    (shiftFunctorZero C ℤ).app _
  have : t.IsLE ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧) 0 := t.isLE_of_iso e₀.symm 0
  have : t.IsGE ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧) 0 := t.isGE_of_iso e₀.symm 0
  let e₁ : (t.truncLE 0).obj ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧) ≅
      (T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧ :=
    asIso ((t.truncLEι 0).app ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧))
  have : t.IsGE ((t.truncLE 0).obj ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧)) 0 :=
    t.isGE_of_iso e₁.symm 0
  let e₂ : (t.truncGE 0).obj ((t.truncLE 0).obj ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧)) ≅
      (t.truncLE 0).obj ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧) :=
    (asIso ((t.truncGEπ 0).app
      ((t.truncLE 0).obj ((T.obj fun i => (K i).obj)⟦(0 : ℤ)⟧)))).symm
  exact ⟨e₂ ≪≫ e₁ ≪≫ e₀⟩

/-- The constant multifunctor with value `0` induces the zero functor on the hearts.
Catalogue: rt-def-t-exact-multifunctor-induced-functor-hearts. -/
theorem isZero_pHeartMulti_const_zero (K : ∀ i, (tP i).heart.FullSubcategory) :
    IsZero ((((Functor.const (∀ i, P i)).obj (0 : C)).pHeartMulti tP t).obj K).obj :=
  (t.truncGELE 0 0).map_isZero ((shiftFunctor C (0 : ℤ)).map_isZero (isZero_zero C))

end Hearts

instance : (⊤ : ObjectProperty C).IsStableUnderShift ℤ where
  isStableUnderShiftBy _ := ⟨fun _ _ => trivial⟩

instance : (⊤ : ObjectProperty C).IsTriangulatedClosed₂ where
  ext₂' _ _ _ _ := ObjectProperty.le_isoClosure _ _ trivial

instance : (⊤ : ObjectProperty C).IsTriangulated where

instance : ObjectProperty.IsStableUnderShift (IsZero (C := C)) ℤ where
  isStableUnderShiftBy a := ⟨fun _ hX => (shiftFunctor C a).map_isZero hX⟩

instance : ObjectProperty.IsTriangulatedClosed₂ (IsZero (C := C)) where
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)

instance : ObjectProperty.IsTriangulated (IsZero (C := C)) where

/-- The zero subcategory `C' = 0` is compatible with every t-structure.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem isZero_isCompatibleWithTStructure :
    ObjectProperty.IsCompatibleWithTStructure (IsZero (C := C)) t where
  isTriangulated := inferInstance
  mem_iff_of_shortExact := by
    intro X Y Z f g h
    obtain ⟨hX, -, hZ, d, hT⟩ := h
    refine ⟨fun hY => ?_, fun h => Triangle.isZero₂_of_isZero₁₃ _ hT h.1 h.2⟩
    have : IsIso d := (Triangle.isZero₂_iff_isIso₃ _ hT).1 hY
    have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
    have : t.IsGE Z 0 := ((t.mem_heart_iff Z).1 hZ).2
    have : t.IsLE (X⟦(1 : ℤ)⟧) (-1) := t.isLE_shift X 0 1 (-1)
    have : t.IsLE Z (-1) := t.isLE_of_iso (asIso d).symm (-1)
    have hZ0 : IsZero Z := t.isZero Z (-1) 0
    exact ⟨Triangle.isZero₁_of_isZero₂₃ _ hT hY hZ0, hZ0⟩
  hasInducedTStructure := .mk' fun _ hX n =>
    ⟨(t.truncLE n).map_isZero hX, (t.truncGE n).map_isZero hX⟩

/-- The whole category `C' = C` is compatible with every t-structure.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem top_isCompatibleWithTStructure :
    (⊤ : ObjectProperty C).IsCompatibleWithTStructure t where
  isTriangulated := inferInstance
  mem_iff_of_shortExact := by
    intro _ _ _ _ _ _
    exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  hasInducedTStructure := .mk' fun _ _ _ => ⟨trivial, trivial⟩

/-- Condition (2) of the source, that `C'` contains the truncations `τ≤0 X` and `τ>0 X` of each
of its objects `X`, is Mathlib's `HasInducedTStructure` for a triangulated subcategory closed
under isomorphisms.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem hasInducedTStructure_iff_truncLE_truncGT (S : ObjectProperty C) [S.IsTriangulated]
    [S.IsClosedUnderIsomorphisms] :
    S.HasInducedTStructure t ↔
      ∀ X, S X → S ((t.truncLE 0).obj X) ∧ S ((t.truncGT 0).obj X) := by
  refine ⟨fun _ X hX => S.mem_of_hasInductedTStructure t ((t.triangleLEGT 0).obj X)
      (t.triangleLEGT_distinguished 0 X) 0 (0 + 1) rfl
      (show t.IsLE ((t.truncLE 0).obj X) 0 from inferInstance) hX
      (show t.IsGE ((t.truncGT 0).obj X) (0 + 1) from inferInstance), fun h => ⟨fun A hA => ?_⟩⟩
  exact ⟨_, _, inferInstance, t.isGE_truncGT_obj A 0 1, _, _, _,
    t.triangleLEGT_distinguished 0 A, S.le_isoClosure _ (h A hA).1,
    S.le_isoClosure _ (h A hA).2⟩

/-- For a triangulated subcategory closed under isomorphisms, compatibility is the source's
definition read literally: (1) the Serre condition on the heart and (2) `τ≤0 S, τ>0 S ∈ C'`
whenever `S ∈ C'`.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem isCompatibleWithTStructure_iff_of_isClosedUnderIsomorphisms (S : ObjectProperty C)
    [S.IsTriangulated] [S.IsClosedUnderIsomorphisms] :
    S.IsCompatibleWithTStructure t ↔
      (∀ ⦃X Y Z : C⦄ (f : X ⟶ Y) (g : Y ⟶ Z), t.heart.IsAdmissibleShortExact f g →
        (S Y ↔ S X ∧ S Z)) ∧
      ∀ X, S X → S ((t.truncLE 0).obj X) ∧ S ((t.truncGT 0).obj X) :=
  ⟨fun h => ⟨h.mem_iff_of_shortExact,
      (hasInducedTStructure_iff_truncLE_truncGT t S).1 h.hasInducedTStructure⟩,
    fun h => ⟨inferInstance, h.1, (hasInducedTStructure_iff_truncLE_truncGT t S).2 h.2⟩⟩

/-- A compatible subcategory closed under isomorphisms contains `τ≤n S` and `τ≥n S` for every
`S` in it and every `n`.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem IsCompatibleWithTStructure.truncLE_truncGE_mem {S : ObjectProperty C}
    [S.IsClosedUnderIsomorphisms] (h : S.IsCompatibleWithTStructure t) (X : C) (hX : S X)
    (n : ℤ) : S ((t.truncLE n).obj X) ∧ S ((t.truncGE n).obj X) := by
  have := h.isTriangulated
  have := h.hasInducedTStructure
  exact ⟨(S.mem_of_hasInductedTStructure t _ (t.triangleLEGE_distinguished n (n + 1) rfl X) n
      (n + 1) rfl (show t.IsLE ((t.truncLE n).obj X) n from inferInstance) hX
      (show t.IsGE ((t.truncGE (n + 1)).obj X) (n + 1) from inferInstance)).1,
    (S.mem_of_hasInductedTStructure t _ (t.triangleLEGE_distinguished (n - 1) n (by omega) X)
      (n - 1) n (by omega) (show t.IsLE ((t.truncLE (n - 1)).obj X) (n - 1) from inferInstance)
      hX (show t.IsGE ((t.truncGE n).obj X) n from inferInstance)).2⟩

/-- In a compatible subcategory, `P(C')` is closed under direct summands in the heart: if
`X ⊞ Z ∈ C'` with `X`, `Z` in the heart, then `X, Z ∈ C'`.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem IsCompatibleWithTStructure.mem_of_mem_biprod {S : ObjectProperty C}
    (h : S.IsCompatibleWithTStructure t) {X Z : C} (hX : t.heart X) (hZ : t.heart Z)
    (hXZ : S (X ⊞ Z)) : S X ∧ S Z := by
  have : t.IsLE X 0 := ((t.mem_heart_iff X).1 hX).1
  have : t.IsGE X 0 := ((t.mem_heart_iff X).1 hX).2
  have : t.IsLE Z 0 := ((t.mem_heart_iff Z).1 hZ).1
  have : t.IsGE Z 0 := ((t.mem_heart_iff Z).1 hZ).2
  have hXZh : t.heart (X ⊞ Z) := (t.mem_heart_iff _).2
    ⟨t.isLE₂ _ (binaryBiproductTriangle_distinguished X Z) 0 ‹t.IsLE X 0› ‹t.IsLE Z 0›,
      t.isGE₂ _ (binaryBiproductTriangle_distinguished X Z) 0 ‹t.IsGE X 0› ‹t.IsGE Z 0›⟩
  exact (h.mem_iff_of_shortExact _ _
    ⟨hX, hXZh, hZ, _, binaryBiproductTriangle_distinguished X Z⟩).1 hXZ

section DerivedInt

attribute [local instance] HasDerivedCategory.standard

/-- Test (non-instance): in `D(ℤ-Mod)` with its canonical t-structure, the objects on which `2`
is invertible form a triangulated subcategory (closed under isomorphisms) that is not
compatible: it contains `ℚ` but not its subobject `ℤ` in the heart (`0 → ℤ → ℚ → ℚ/ℤ → 0`), so
condition (1) fails.
Catalogue: rt-def-triangulated-subcategory-compatible-t-structure. -/
theorem not_isCompatibleWithTStructure_isIso_two_smul :
    ObjectProperty.IsTriangulated
        (fun X : DerivedCategory (ModuleCat.{0} ℤ) => IsIso ((2 : ℤ) • 𝟙 X)) ∧
      ¬ ObjectProperty.IsCompatibleWithTStructure
        (fun X : DerivedCategory (ModuleCat.{0} ℤ) => IsIso ((2 : ℤ) • 𝟙 X))
        DerivedCategory.TStructure.t := by
  refine ⟨{
    exists_zero := ⟨0, isZero_zero _, ⟨⟨0, by simp, by simp⟩⟩⟩
    isStableUnderShiftBy a := ⟨fun X (hX : IsIso ((2 : ℤ) • 𝟙 X)) => by
      change IsIso ((2 : ℤ) • 𝟙 (X⟦a⟧))
      rw [← Functor.map_id, ← Functor.map_zsmul]
      infer_instance⟩
    ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _
      (isIso₂_of_isIso₁₃ (Triangle.homMk T T ((2 : ℤ) • 𝟙 _) ((2 : ℤ) • 𝟙 _) ((2 : ℤ) • 𝟙 _)
        (by simp) (by simp) (by simp)) hT hT h₁ h₃) }, fun h => ?_⟩
  let f := ModuleCat.ofHom (Int.castAddHom ℚ).toIntLinearMap
  have : Mono f := (ModuleCat.mono_iff_injective _).2 Int.cast_injective
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  have hheart : ∀ M : ModuleCat.{0} ℤ, DerivedCategory.TStructure.t.heart
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj M) := fun M =>
    (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  have hsingle : ∀ M : ModuleCat.{0} ℤ,
      IsIso ((2 : ℤ) • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj M)) ↔
        IsIso ((2 : ℤ) • 𝟙 M) := fun M => by
    rw [← Functor.map_id, ← Functor.map_zsmul]
    exact ⟨fun _ => isIso_of_fully_faithful (DerivedCategory.singleFunctor _ 0) _,
      fun _ => inferInstance⟩
  have hQ : IsIso ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℚ)) :=
    ⟨ModuleCat.ofHom ((LinearMap.lsmul ℚ ℚ (1 / 2 : ℚ)).restrictScalars ℤ), by
      ext x; simp, by ext x; simp⟩
  have hZ : ¬ IsIso ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ)) := fun _ => by
    obtain ⟨k, hk⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi ((2 : ℤ) • 𝟙 (ModuleCat.of ℤ ℤ))) 1
    simp at hk
    omega
  exact hZ ((hsingle _).1 ((h.mem_iff_of_shortExact _ _
    ⟨hheart _, hheart _, hheart _, hS.singleδ, hS.singleTriangle_distinguished⟩).1
      ((hsingle _).2 hQ)).1)

end DerivedInt

/-- The swap of the factors of `Discrete Bool × Discrete Bool` is `2`-periodic.
Catalogue: rt-def-n-periodic-k-linear-functor. -/
theorem swap_isPeriodic_two : (Prod.swap (Discrete Bool) (Discrete Bool)).IsPeriodic 2 :=
  ⟨by decide, rfl⟩

/-- Non-instance: the swap of the factors of `Discrete Bool × Discrete Bool` is not `1`-periodic.
Catalogue: rt-def-n-periodic-k-linear-functor. -/
theorem not_swap_isPeriodic_one : ¬ (Prod.swap (Discrete Bool) (Discrete Bool)).IsPeriodic 1 :=
  fun h => Bool.false_ne_true (congrArg (fun p : Discrete Bool × Discrete Bool => p.1.as)
    (Functor.congr_obj h.2 (⟨true⟩, ⟨false⟩)))

/-- Degenerate case `n = 0`: no functor is `0`-periodic.
Catalogue: rt-def-n-periodic-k-linear-functor. -/
theorem not_isPeriodic_zero {A : Type*} [Category* A] (F : A ⥤ A) : ¬ F.IsPeriodic 0 :=
  fun h => lt_irrefl 0 h.1

end CategoryTheory.Triangulated.TStructure.AmplitudeSanity
