import Canon.AlgebraicTopology.KTheory.Waldhausen.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.Rat.Init

universe v u

open CategoryTheory Limits ZeroObject HomotopicalAlgebra Opposite
open scoped HomotopicalAlgebra.Waldhausen

local notation "Ar[" n "]" => {p : Fin (n + 1) × Fin (n + 1) // Prod.fst p ≤ Prod.snd p}

namespace HomotopicalAlgebra.WaldhausenSanity

/-- Every morphism is a w-cofibration. -/
abbrev topCof (C : Type u) [Category.{v} C] : CategoryWithCofibrations C := ⟨⊤⟩

/-- The w-cofibrations are the isomorphisms. -/
abbrev isoCof (C : Type u) [Category.{v} C] : CategoryWithCofibrations C :=
  ⟨MorphismProperty.isomorphisms C⟩

/-- Every morphism is a weak equivalence. -/
abbrev topWE (C : Type u) [Category.{v} C] : CategoryWithWeakEquivalences C := ⟨⊤⟩

/-- The weak equivalences are the isomorphisms. -/
abbrev isoWE (C : Type u) [Category.{v} C] : CategoryWithWeakEquivalences C :=
  ⟨MorphismProperty.isomorphisms C⟩

/-- The module `ℤ` is not a zero object of `ModuleCat ℤ`. -/
theorem not_isZero_int : ¬ IsZero (ModuleCat.of ℤ ℤ) := by
  rw [ModuleCat.isZero_of_iff_subsingleton]
  exact not_subsingleton ℤ

section iso

attribute [local instance] isoCof isoWE

/-- With the isomorphisms as w-cofibrations, `ModuleCat ℤ` is not a category with
w-cofibrations: `0 → ℤ` is not an isomorphism. -/
theorem not_isCategoryWithWCofibrations_isomorphisms :
    ¬ IsCategoryWithWCofibrations (ModuleCat.{0} ℤ) := fun h ↦
  not_isZero_int ((isZero_zero _).of_iso
    (@asIso _ _ _ _ _ (h.cofibrations_from_zero (ModuleCat.of ℤ ℤ))).symm)

/-- In `MOR V`, the square `(𝟙 0, 0 → ℤ)` from `𝟙 0` to `0 → ℤ` is not a w-cofibration although
its source component is: both components are tested. -/
theorem arrow_not_cofibration_of_right :
    ¬ cofibrations (Arrow (ModuleCat.{0} ℤ))
      (Arrow.homMk (f := Arrow.mk (𝟙 (0 : ModuleCat.{0} ℤ)))
        (g := Arrow.mk ((isZero_zero (ModuleCat.{0} ℤ)).to_ (ModuleCat.of ℤ ℤ)))
        (𝟙 0) ((isZero_zero _).to_ _) rfl) := fun h ↦
  not_isZero_int ((isZero_zero _).of_iso (@asIso _ _ _ _ _ h.2).symm)

/-- In `MOR V`, with the isomorphisms as weak equivalences, the square `(𝟙 0, 0 → ℤ)` from `𝟙 0` to
`0 → ℤ` is not a weak equivalence although its source component is: both components are tested. -/
theorem arrow_not_weakEquivalence_of_right :
    ¬ weakEquivalences (Arrow (ModuleCat.{0} ℤ))
      (Arrow.homMk (f := Arrow.mk (𝟙 (0 : ModuleCat.{0} ℤ)))
        (g := Arrow.mk ((isZero_zero (ModuleCat.{0} ℤ)).to_ (ModuleCat.of ℤ ℤ)))
        (𝟙 0) ((isZero_zero _).to_ _) rfl) := fun h ↦
  not_isZero_int ((isZero_zero _).of_iso (@asIso _ _ _ _ _ h.2).symm)

/-- In `MOR V`, the square `(0 → ℤ, 𝟙 0)` from `𝟙 0` to `ℤ → 0` is not a w-cofibration although
its target component is: both components are tested. -/
theorem arrow_not_cofibration_of_left :
    ¬ cofibrations (Arrow (ModuleCat.{0} ℤ))
      (Arrow.homMk (f := Arrow.mk (𝟙 (0 : ModuleCat.{0} ℤ)))
        (g := Arrow.mk ((isZero_zero (ModuleCat.{0} ℤ)).from_ (ModuleCat.of ℤ ℤ)))
        ((isZero_zero _).to_ _) (𝟙 0) ((isZero_zero _).eq_of_src _ _)) := fun h ↦
  not_isZero_int ((isZero_zero _).of_iso (@asIso _ _ _ _ _ h.1).symm)

/-- In `MOR V`, with the isomorphisms as weak equivalences, the square `(0 → ℤ, 𝟙 0)` from `𝟙 0` to
`ℤ → 0` is not a weak equivalence although its target component is: both components are tested. -/
theorem arrow_not_weakEquivalence_of_left :
    ¬ weakEquivalences (Arrow (ModuleCat.{0} ℤ))
      (Arrow.homMk (f := Arrow.mk (𝟙 (0 : ModuleCat.{0} ℤ)))
        (g := Arrow.mk ((isZero_zero (ModuleCat.{0} ℤ)).from_ (ModuleCat.of ℤ ℤ)))
        ((isZero_zero _).to_ _) (𝟙 0) ((isZero_zero _).eq_of_src _ _)) := fun h ↦
  not_isZero_int ((isZero_zero _).of_iso (@asIso _ _ _ _ _ h.1).symm)

end iso

/-- On `ModuleCat ℤ`, the w-cofibrations are the monomorphisms. -/
abbrev monoCof : CategoryWithCofibrations (ModuleCat.{0} ℤ) :=
  ⟨MorphismProperty.monomorphisms _⟩

section mono

attribute [local instance] monoCof isoWE

/-- `ModuleCat ℤ`, with the monomorphisms as w-cofibrations, is a category with w-cofibrations
(the algebraic analogue of the cellular inclusions); not every map is a w-cofibration. -/
theorem isCategoryWithWCofibrations_monomorphisms :
    IsCategoryWithWCofibrations (ModuleCat.{0} ℤ) where
  isMultiplicative := inferInstanceAs (MorphismProperty.monomorphisms _).IsMultiplicative
  isomorphisms_le _ _ f (_ : IsIso f) := (inferInstance : Mono f)
  cofibrations_from_zero _ := (show Mono _ from ⟨fun _ _ _ ↦ (isZero_zero _).eq_of_tgt _ _⟩)
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange :=
    inferInstanceAs (MorphismProperty.monomorphisms _).IsStableUnderCobaseChange

/-- `ModuleCat ℤ`, with the monomorphisms as w-cofibrations and the isomorphisms as weak
equivalences, is a saturated Waldhausen category; not every map is a weak equivalence. -/
theorem isSaturatedWaldhausenCategory_monomorphisms :
    IsSaturatedWaldhausenCategory (ModuleCat.{0} ℤ) where
  toIsCategoryWithWCofibrations := isCategoryWithWCofibrations_monomorphisms
  isMultiplicative_weakEquivalences :=
    inferInstanceAs (MorphismProperty.isomorphisms _).IsMultiplicative
  isomorphisms_le_weakEquivalences _ _ _ h := h
  gluing {A B B' P A₁ B₁ B₁' P₁ i f u u' i₁ f₁ v v'} sq sq₁ a b c hb hc _ _ wa wb wc := by
    have : IsIso a := wa
    have : IsIso b := wb
    have : IsIso c := wc
    refine ⟨sq₁.desc (inv c ≫ u') (inv b ≫ u) ?_, ?_, ?_⟩
    · rw [← cancel_epi a, ← reassoc_of% hc, ← reassoc_of% hb]
      simp only [IsIso.hom_inv_id_assoc, sq.w]
    · apply sq.hom_ext <;>
        simp only [IsPushout.inl_desc_assoc, IsPushout.inr_desc_assoc, Category.assoc,
          IsPushout.inl_desc, IsPushout.inr_desc, IsIso.hom_inv_id_assoc, Category.comp_id]
    · apply sq₁.hom_ext <;>
        simp only [IsPushout.inl_desc_assoc, IsPushout.inr_desc_assoc, Category.assoc,
          IsPushout.inl_desc, IsPushout.inr_desc, IsIso.inv_hom_id_assoc, Category.comp_id]
  twoOutOfThree := inferInstanceAs (MorphismProperty.isomorphisms _).HasTwoOutOfThreeProperty

end mono

section top

attribute [local instance] topCof topWE

/-- `ModuleCat ℤ`, with all maps as w-cofibrations, is a category with w-cofibrations. -/
theorem isCategoryWithWCofibrations_top : IsCategoryWithWCofibrations (ModuleCat.{0} ℤ) where
  isMultiplicative := { id_mem := fun _ ↦ trivial, comp_mem := fun _ _ _ _ ↦ trivial }
  isomorphisms_le _ _ _ _ := trivial
  cofibrations_from_zero _ := trivial
  hasPushout _ _ _ := inferInstance
  isStableUnderCobaseChange := ⟨fun _ _ ↦ trivial⟩

/-- `ModuleCat ℤ`, with all maps as w-cofibrations and as weak equivalences, is a Waldhausen
category. -/
theorem isWaldhausenCategory_top : IsWaldhausenCategory (ModuleCat.{0} ℤ) where
  toIsCategoryWithWCofibrations := isCategoryWithWCofibrations_top
  isMultiplicative_weakEquivalences :=
    { id_mem := fun _ ↦ trivial, comp_mem := fun _ _ _ _ ↦ trivial }
  isomorphisms_le_weakEquivalences _ _ _ _ := trivial
  gluing := by intros; trivial

/-- `ModuleCat ℤ`, with all maps as w-cofibrations and as weak equivalences, is a saturated
Waldhausen category. -/
theorem isSaturatedWaldhausenCategory_top : IsSaturatedWaldhausenCategory (ModuleCat.{0} ℤ) where
  toIsWaldhausenCategory := isWaldhausenCategory_top
  twoOutOfThree :=
    inferInstanceAs (⊤ : MorphismProperty (ModuleCat.{0} ℤ)).HasTwoOutOfThreeProperty

/-- The constant functor at the non-zero module `ℤ` preserves w-cofibrations, weak equivalences
and pushouts but not the zero object, so it is not exact. -/
theorem not_isWaldhausenExact_const :
    ¬ IsWaldhausenExact ((Functor.const (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)) := fun h ↦
  not_isZero_int h.isZero_obj_zero

end top

section general

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C]
  [CategoryWithWeakEquivalences C] [HasZeroObject C]

/-- The identity functor of a Waldhausen category is exact. -/
theorem isWaldhausenExact_id : IsWaldhausenExact (𝟭 C) :=
  ⟨fun _ _ _ h ↦ h, fun _ _ _ h ↦ h, isZero_zero C, fun sq _ ↦ sq⟩

/-- In a Waldhausen category the sum `A ⊔ B → A' ⊔ B'` (pushout under `0`) of two weak
equivalences is a weak equivalence. -/
theorem weakEquivalences_desc_of_isPushout_zero [IsWaldhausenCategory C] {A B A' B' P P' : C}
    {u : A ⟶ P} {v : B ⟶ P} {u' : A' ⟶ P'} {v' : B' ⟶ P'}
    (sq : IsPushout ((isZero_zero C).to_ B) ((isZero_zero C).to_ A) v u)
    (sq' : IsPushout ((isZero_zero C).to_ B') ((isZero_zero C).to_ A') v' u')
    (f : A ⟶ A') (g : B ⟶ B') (hf : weakEquivalences C f) (hg : weakEquivalences C g) :
    weakEquivalences C (sq.desc (g ≫ v') (f ≫ u') ((isZero_zero C).eq_of_src _ _)) :=
  IsWaldhausenCategory.gluing sq sq' (𝟙 0) f g ((isZero_zero C).eq_of_src _ _)
    ((isZero_zero C).eq_of_src _ _) (IsCategoryWithWCofibrations.cofibrations_from_zero _)
    (IsCategoryWithWCofibrations.cofibrations_from_zero _) ((weakEquivalences C).id_mem _) hf hg

/-- In a saturated Waldhausen category, if `f` and `f ≫ g` are weak equivalences, so is `g`. -/
theorem weakEquivalences_of_precomp_of_saturated [IsSaturatedWaldhausenCategory C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) (hf : weakEquivalences C f) (hfg : weakEquivalences C (f ≫ g)) :
    weakEquivalences C g :=
  have := IsSaturatedWaldhausenCategory.twoOutOfThree (C := C)
  (weakEquivalences C).of_precomp f g hf hfg

omit [CategoryWithCofibrations C] [CategoryWithWeakEquivalences C] in
/-- The identity `0 → 0` is a zero object of `MOR V`. -/
theorem isZero_arrow_id_zero : IsZero (Arrow.mk (𝟙 (0 : C))) :=
  ⟨fun _ ↦ ⟨⟨⟨Arrow.homMk ((isZero_zero C).to_ _) ((isZero_zero C).to_ _)
    ((isZero_zero C).eq_of_src _ _)⟩, fun _ ↦ Arrow.hom_ext _ _
    ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _)⟩⟩, fun _ ↦ ⟨⟨⟨Arrow.homMk
    ((isZero_zero C).from_ _) ((isZero_zero C).from_ _) ((isZero_zero C).eq_of_tgt _ _)⟩, fun _ ↦
    Arrow.hom_ext _ _ ((isZero_zero C).eq_of_tgt _ _) ((isZero_zero C).eq_of_tgt _ _)⟩⟩⟩

omit [CategoryWithWeakEquivalences C] in
/-- `CMOR V` has a zero object: the identity `0 → 0`, which is a w-cofibration. -/
theorem hasZeroObject_cofibrationArrow [IsCategoryWithWCofibrations C] :
    HasZeroObject (CofibrationArrow C) :=
  ⟨⟨⟨Arrow.mk (𝟙 0), (cofibrations C).id_mem _⟩,
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ isZero_arrow_id_zero⟩⟩

omit [CategoryWithWeakEquivalences C] in
/-- In `CMOR V`, the map from the zero object `0 → 0` to a w-cofibration `i : A ↣ B` is a
w-cofibration: `0 → A` is one, and the induced map `A ⊔_0 0 = A → B` is `i`. -/
theorem cofibrationArrow_cofibration_from_zero [IsCategoryWithWCofibrations C] {A B : C}
    (i : A ⟶ B) (hi : cofibrations C i) :
    cofibrations (CofibrationArrow C)
      (X := ⟨Arrow.mk (𝟙 (0 : C)), (cofibrations C).id_mem _⟩) (Y := ⟨Arrow.mk i, hi⟩)
      (ObjectProperty.homMk (Arrow.homMk ((isZero_zero C).to_ A) ((isZero_zero C).to_ B)
        ((isZero_zero C).eq_of_src _ _))) := by
  refine ⟨IsCategoryWithWCofibrations.cofibrations_from_zero _, A, (isZero_zero C).to_ A, 𝟙 A,
    IsPushout.id_horiz _, ?_⟩
  have h := (IsPushout.id_horiz ((isZero_zero C).to_ A)).inr_desc ((isZero_zero C).to_ B) i
    ((isZero_zero C).eq_of_src _ _)
  rw [Category.id_comp] at h
  rw [← h] at hi
  exact hi

omit [CategoryWithWeakEquivalences C] [HasZeroObject C] in
/-- `S_0V` is trivial: every object of `S_0V` is a zero object. -/
theorem isZero_sCategory_zero (A : SCategory C 0) : IsZero A :=
  IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) A <| Functor.isZero _ fun
    | ⟨(i, j), h⟩ => by
      obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
      exact A.2.1 _

/-- For a Waldhausen category `V` and every `n`, the constant diagram at `0` is a zero object of
`S_nV` (the base vertex of `wS•V`). -/
theorem hasZeroObject_sCategory [IsWaldhausenCategory C] (n : ℕ) :
    HasZeroObject (SCategory C n) :=
  ⟨⟨⟨(Functor.const _).obj 0, fun _ ↦ isZero_zero C, fun _ _ _ _ _ ↦
      ⟨(cofibrations C).id_mem _, IsPushout.id_vert (𝟙 _)⟩⟩,
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ <|
      Functor.isZero _ fun _ ↦ isZero_zero C⟩⟩

/-- `K_nV` is trivial for `n < 0`. -/
theorem kGroup_negSucc_subsingleton [IsWaldhausenCategory C] (k : ℕ) :
    Subsingleton (Waldhausen.KGroup C (Int.negSucc k)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The group law of `K_{n+1}V` is commutative: it is `π_{n+2}` of `|wS•V|`, a higher homotopy
group, and not the possibly non-abelian `π₁`. -/
theorem kGroup_succ_mul_comm [IsWaldhausenCategory C] (n : ℕ)
    (a b : Waldhausen.KGroup C ((n + 1 : ℕ) : ℤ)) : a * b = b * a := by
  dsimp only [Waldhausen.KGroup] at a b ⊢
  exact mul_comm a b

end general

section diagrams

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

/-- The diagram `* → X → *` of `V`, as a functor `Fin 3 ⥤ V`. -/
noncomputable def zxz (X : C) : Fin 3 ⥤ C :=
  ComposableArrows.mk₂ ((isZero_zero C).to_ X) ((isZero_zero C).from_ X)

/-- `zxz X` is zero away from `1`. -/
theorem zxz_isZero (X : C) {a : Fin 3} (h : a ≠ 1) : IsZero ((zxz X).obj a) := by
  fin_cases a
  · exact isZero_zero C
  · exact absurd rfl h
  · exact isZero_zero C

/-- `zxz X` sends a map between equal points to an isomorphism. -/
theorem zxz_isIso_map (X : C) {a b : Fin 3} (u : a ⟶ b) (h : a = b) :
    IsIso ((zxz X).map u) := by
  subst h
  rw [Subsingleton.elim u (𝟙 a), CategoryTheory.Functor.map_id]
  infer_instance

/-- The same for `zxz X` along a monotone map. -/
theorem zxz_comp_isIso_map (X : C) {n : ℕ} {g : Ar[n] → Fin 3} (hg : Monotone g) {p q : Ar[n]}
    (u : p ⟶ q) (h : g p = g q) : IsIso ((hg.functor ⋙ zxz X).map u) :=
  zxz_isIso_map X (hg.functor.map u) h

omit [HasZeroObject C] in
/-- `IsPushout.of_horiz_isIso` with explicit isomorphism hypotheses. -/
theorem isPushout_of_horiz {Z X Y P : C} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (sq : CommSq f g inl inr) (hf : IsIso f) (hinr : IsIso inr) : IsPushout f g inl inr :=
  IsPushout.of_horiz_isIso sq

omit [HasZeroObject C] in
/-- `IsPushout.of_vert_isIso` with explicit isomorphism hypotheses. -/
theorem isPushout_of_vert {Z X Y P : C} {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P} {inr : Y ⟶ P}
    (sq : CommSq f g inl inr) (hg : IsIso g) (hinl : IsIso inl) : IsPushout f g inl inr :=
  IsPushout.of_vert_isIso sq

variable [CategoryWithCofibrations C]

/-- The object `A` of `S_nV` with `A_p = zxz X (g p)` for a monotone `g : Ar[n] → Fin 3`
that sends the diagonal away from `1`, whose row maps are cofibrations, and for which every square
`A_{i,j}, A_{i,k}, A_{j,j}, A_{j,k}` has parallel sides sent to equal points. -/
noncomputable def sObj {n : ℕ} (X : C) (g : Ar[n] → Fin 3) (hg : Monotone g)
    (h0 : ∀ i, g ⟨(i, i), le_rfl⟩ ≠ 1)
    (hcof : ∀ {a b : Fin 3} (u : a ⟶ b), a ≠ 1 ∨ a = b → cofibrations C ((zxz X).map u))
    (hrow : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
      g ⟨(i, j), hij⟩ ≠ 1 ∨ g ⟨(i, j), hij⟩ = g ⟨(i, k), hij.trans hjk⟩)
    (hsq : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
      (g ⟨(i, j), hij⟩ = g ⟨(j, j), le_rfl⟩ ∧ g ⟨(i, k), hij.trans hjk⟩ = g ⟨(j, k), hjk⟩) ∨
      (g ⟨(i, j), hij⟩ = g ⟨(i, k), hij.trans hjk⟩ ∧ g ⟨(j, j), le_rfl⟩ = g ⟨(j, k), hjk⟩)) :
    SCategory C n :=
  ⟨hg.functor ⋙ zxz X, fun i ↦ zxz_isZero X (h0 i), fun i j k hij hjk ↦
    ⟨hcof (hg.functor.map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n])) (y := ⟨(i, k), hij.trans hjk⟩)
      (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨le_rfl, hjk⟩)))) (hrow i j k hij hjk), by
      have sq : CommSq ((hg.functor ⋙ zxz X).map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n]))
          (y := ⟨(j, j), le_rfl⟩) (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨hij, le_rfl⟩))))
        ((hg.functor ⋙ zxz X).map (homOfLE (x := (⟨(i, j), hij⟩ : Ar[n]))
          (y := ⟨(i, k), hij.trans hjk⟩) (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨le_rfl, hjk⟩))))
        ((hg.functor ⋙ zxz X).map (homOfLE (x := (⟨(j, j), le_rfl⟩ : Ar[n]))
          (y := ⟨(j, k), hjk⟩) (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨le_rfl, hjk⟩))))
        ((hg.functor ⋙ zxz X).map (homOfLE (x := (⟨(i, k), hij.trans hjk⟩ : Ar[n]))
          (y := ⟨(j, k), hjk⟩) (Subtype.mk_le_mk.2 (Prod.mk_le_mk.2 ⟨hij, le_rfl⟩)))) :=
        ⟨by rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg _ (Subsingleton.elim _ _)⟩
      rcases hsq i j k hij hjk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact isPushout_of_horiz sq (zxz_comp_isIso_map X hg _ h1) (zxz_comp_isIso_map X hg _ h2)
      · exact isPushout_of_vert sq (zxz_comp_isIso_map X hg _ h1) (zxz_comp_isIso_map X hg _ h2)⟩⟩

omit [CategoryWithCofibrations C] in
/-- A pushout of `X ← Z → Y` over a zero object `Z`, with both `X → P → T` and
`Y → P → T` isomorphisms onto a non-zero `T`, admits no `P → T` that is an isomorphism, or has a
zero source, or a zero target. -/
theorem corner_absurd {Z X Y P T : C} (hZ : IsZero Z) {f : Z ⟶ X} {g : Z ⟶ Y} {inl : X ⟶ P}
    {inr : Y ⟶ P} (sq : IsPushout f g inl inr) {d : P ⟶ T} (hd : IsIso d ∨ IsZero P ∨ IsZero T)
    (hX : IsIso (inl ≫ d)) (hY : IsIso (inr ≫ d)) (hT : ¬ IsZero T) : False := by
  let _ : HasZeroMorphisms C := HasZeroObject.zeroMorphismsOfZeroObject
  rcases hd with hd | hP | hT'
  · have : IsIso inl := IsIso.of_isIso_comp_right inl d
    have : IsIso inr := IsIso.of_isIso_comp_right inr d
    let e := sq.desc (𝟙 X) (hZ.from_ Y ≫ f) (hZ.eq_of_src _ _)
    have he : inl ≫ e = 𝟙 X := sq.inl_desc _ _ (hZ.eq_of_src _ _)
    have : IsIso (inl ≫ e) := by rw [he]; infer_instance
    have : IsIso e := IsIso.of_isIso_comp_left inl e
    have : IsIso (hZ.from_ Y ≫ f) := by
      rw [← sq.inr_desc (𝟙 X) (hZ.from_ Y ≫ f) (hZ.eq_of_src _ _)]; infer_instance
    have : Epi f := epi_of_epi (hZ.from_ Y) f
    exact hT ((IsZero.of_epi f hZ).of_iso (asIso (inl ≫ d)).symm)
  · have : Epi d := epi_of_epi inl d
    exact hT (IsZero.of_epi d hP)
  · exact hT hT'

end diagrams

/-- `A_{0,1} = X`, `A_{0,0} = A_{1,1} = 0` in `S_1V`. -/
def gOne : Ar[1] → Fin 3 := fun p ↦ if p.1.2 = 0 then 0 else if p.1.1 = 0 then 1 else 2

theorem gOne_mono : Monotone gOne := by
  show ∀ a b, a ≤ b → gOne a ≤ gOne b
  decide

/-- The w-cofibrations of `V` contain every map `zxz X a ⟶ zxz X b` out of a zero
object and the identities. -/
theorem zxz_cof {C : Type u} [Category.{v} C] [HasZeroObject C] [CategoryWithCofibrations C]
    [IsCategoryWithWCofibrations C] (X : C) {a b : Fin 3} (u : a ⟶ b) (h : a ≠ 1 ∨ a = b) :
    cofibrations C ((zxz X).map u) := by
  rcases h with h | rfl
  · have hZ := zxz_isZero X h
    have hz := isZero_zero C
    rw [hZ.eq_of_src ((zxz X).map u) ((hZ.iso hz).hom ≫ hz.to_ _)]
    exact (cofibrations C).comp_mem _ _ (IsCategoryWithWCofibrations.isomorphisms_le _
      (MorphismProperty.isomorphisms.infer_property _))
      (IsCategoryWithWCofibrations.cofibrations_from_zero _)
  · rw [Subsingleton.elim u (𝟙 a), CategoryTheory.Functor.map_id]
    exact (cofibrations C).id_mem _

/-- On `ModuleCat ℤ`, the w-cofibrations are the isomorphisms and the maps out of or into
a zero object. Not a Waldhausen structure: a class on which the componentwise and the corner
conditions of `S_nV` differ (for monomorphisms of modules they agree, by the snake lemma). -/
abbrev isoOrZeroCof : CategoryWithCofibrations (ModuleCat.{0} ℤ) :=
  ⟨fun X Y f ↦ IsIso f ∨ IsZero X ∨ IsZero Y⟩

/-- On `ModuleCat ℤ`, the weak equivalences are the isomorphisms. -/
abbrev isoWEInt : CategoryWithWeakEquivalences (ModuleCat.{0} ℤ) :=
  ⟨MorphismProperty.isomorphisms _⟩

section corner

attribute [local instance] isoOrZeroCof

/-- `A_{0,2} = A_{1,2} = ℤ`, the other entries `0`. -/
def gA : Ar[2] → Fin 3 := fun p ↦ if p.1.2 < 2 then 0 else if p.1.1 < 2 then 1 else 2

/-- `B_{0,1} = B_{0,2} = ℤ`, the other entries `0`. -/
def gB : Ar[2] → Fin 3 := fun p ↦ if p.1.1 = 0 then (if p.1.2 = 0 then 0 else 1) else 2

theorem gA_mono : Monotone gA := by
  show ∀ a b, a ≤ b → gA a ≤ gA b
  decide

theorem gB_mono : Monotone gB := by
  show ∀ a b, a ≤ b → gB a ≤ gB b
  decide

/-- `gA ≤ gB`, so that `sA ⟶ sB` exists. -/
theorem gA_le_gB : ∀ p, gA p ≤ gB p := by decide

/-- `zxz ℤ` is not zero at `1`. -/
theorem zxz_int_not_isZero {a : Fin 3} (h : a = 1) :
    ¬ IsZero ((zxz (ModuleCat.of ℤ ℤ)).obj a) := by
  subst h; exact not_isZero_int

/-- Every map of `zxz ℤ` lies in `isoOrZeroCof`. -/
theorem zxz_mem {a b : Fin 3} (u : a ⟶ b) :
    cofibrations (ModuleCat.{0} ℤ) ((zxz (ModuleCat.of ℤ ℤ)).map u) := by
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · exact Or.inl (zxz_isIso_map _ u (ha.trans hb.symm))
    · exact Or.inr (Or.inr (zxz_isZero _ hb))
  · exact Or.inr (Or.inl (zxz_isZero _ ha))

/-- The object `0 ↣ ℤ = ℤ` of `S_2(ModuleCat ℤ)`. -/
noncomputable def sA : SCategory (ModuleCat.{0} ℤ) 2 :=
  sObj (ModuleCat.of ℤ ℤ) gA gA_mono (by decide) (fun u _ ↦ zxz_mem u) (by decide) (by decide)

/-- The object `ℤ = ℤ ↠ 0` of `S_2(ModuleCat ℤ)`. -/
noncomputable def sB : SCategory (ModuleCat.{0} ℤ) 2 :=
  sObj (ModuleCat.of ℤ ℤ) gB gB_mono (by decide) (fun u _ ↦ zxz_mem u) (by decide) (by decide)

/-- The map `(0 → ℤ, 𝟙 ℤ, ℤ → 0) : sA ⟶ sB`. -/
noncomputable def sAB : sA ⟶ sB :=
  ObjectProperty.homMk (Functor.whiskerRight (F := zxz (ModuleCat.of ℤ ℤ))
    (G := gA_mono.functor) (H := gB_mono.functor)
    { app := fun p ↦ homOfLE (gA_le_gB p)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } : sA.obj ⟶ sB.obj)

/-- Every component `A_{i,j} → B_{i,j}` of `sAB` is a w-cofibration. -/
theorem sAB_app_mem (p : Ar[2]) : cofibrations (ModuleCat.{0} ℤ) (sAB.hom.app p) :=
  zxz_mem (homOfLE (gA_le_gB p))

/-- In `S_2V`, `sAB` is not a w-cofibration: its corner map `A_{0,2} ⊔_{A_{0,1}} B_{0,1} → B_{0,2}`,
`ℤ ⊕ ℤ → ℤ`, is not, although every component is (`sAB_app_mem`). -/
theorem not_cofibration_sAB : ¬ cofibrations (SCategory (ModuleCat.{0} ℤ) 2) sAB := by
  intro h
  obtain ⟨P, inl, inr, sq, hc⟩ := h 0 1 2 (by decide) (by decide)
  refine corner_absurd (zxz_isZero (ModuleCat.of ℤ ℤ) (a := gA ⟨(0, 1), by decide⟩) (by decide))
    sq hc ?_ ?_ (zxz_int_not_isZero (a := gB ⟨(0, 2), by decide⟩) (by decide))
  · rw [sq.inl_desc]
    exact zxz_isIso_map _ (homOfLE (gA_le_gB ⟨(0, 2), by decide⟩)) (by decide)
  · rw [sq.inr_desc]
    exact zxz_isIso_map _ (homOfLE (gB_mono (a := ⟨(0, 1), by decide⟩) (b := ⟨(0, 2), by decide⟩)
      (by decide))) (by decide)

end corner

/-- On `ModuleCat ℤ`, every map is a w-cofibration. -/
abbrev topCofInt : CategoryWithCofibrations (ModuleCat.{0} ℤ) := ⟨⊤⟩

section wS

attribute [local instance] topCofInt isoWEInt

local instance : (weakEquivalences (ModuleCat.{0} ℤ)).IsMultiplicative :=
  inferInstanceAs (MorphismProperty.isomorphisms _).IsMultiplicative

/-- The zero diagram in `S_1(ModuleCat ℤ)` (every map a w-cofibration). -/
noncomputable def sZero : SCategory (ModuleCat.{0} ℤ) 1 :=
  sObj (ModuleCat.of ℤ ℤ) (fun _ ↦ 0) (fun _ _ _ ↦ le_rfl) (by decide) (fun _ _ ↦ trivial)
    (by decide) (by decide)

/-- The diagram `0 → ℤ → 0` in `S_1(ModuleCat ℤ)` (every map a w-cofibration). -/
noncomputable def sInt : SCategory (ModuleCat.{0} ℤ) 1 :=
  sObj (ModuleCat.of ℤ ℤ) gOne gOne_mono (by decide) (fun _ _ ↦ trivial) (by decide) (by decide)

/-- With the isomorphisms as weak equivalences, `wS_1(ModuleCat ℤ)` has no map from the zero
diagram to `0 → ℤ → 0` (in `S_1` it has one): `wS•V` keeps only weak equivalences. -/
theorem isEmpty_hom_wSConstruction_one :
    IsEmpty ((⟨sZero⟩ : (wSConstruction (ModuleCat.{0} ℤ)).obj (op (SimplexCategory.mk 1))) ⟶
      ⟨sInt⟩) :=
  ⟨fun φ ↦ not_isZero_int ((zxz_isZero (ModuleCat.of ℤ ℤ) (a := 0) (by decide)).of_iso
    (@asIso _ _ _ _ _ (φ.property ⟨(0, 1), by decide⟩)).symm)⟩

end wS

section sGeneral

variable {C : Type u} [Category.{v} C] [CategoryWithCofibrations C] [HasZeroObject C]

omit [HasZeroObject C] in
/-- A morphism of `wS_nV` has weak-equivalence components `A_{i,j} → B_{i,j}`. -/
theorem weakEquivalences_app_of_wSConstruction [CategoryWithWeakEquivalences C]
    [(weakEquivalences C).IsMultiplicative] {n : SimplexCategoryᵒᵖ}
    {X Y : (wSConstruction C).obj n} (φ : X ⟶ Y) (p) :
    weakEquivalences C (φ.hom.hom.app p) :=
  φ.property p

/-- `S_1V → V`, `A ↦ A_{0,1}`, is essentially surjective. -/
theorem essSurj_sCategory_one [IsCategoryWithWCofibrations C] :
    (ObjectProperty.ι _ ⋙ (evaluation Ar[1] C).obj ⟨(0, 1), by decide⟩ :
      SCategory C 1 ⥤ C).EssSurj :=
  ⟨fun X ↦ ⟨sObj X gOne gOne_mono (by decide) (zxz_cof X) (by decide) (by decide), ⟨Iso.refl _⟩⟩⟩

/-- In `S_nV`, the identity of every object is a w-cofibration: each corner map is the identity. -/
theorem cofibrations_sCategory_id [IsCategoryWithWCofibrations C] (n : ℕ) (A : SCategory C n) :
    cofibrations (SCategory C n) (𝟙 A) := by
  intro i j k hij hjk
  refine ⟨_, 𝟙 _, _, IsPushout.id_vert _, ?_⟩
  rw [← Category.id_comp (IsPushout.desc _ _ _ _), IsPushout.inl_desc]
  exact (cofibrations C).id_mem _

omit [HasZeroObject C] in
/-- The face `d_0 : S_2V → S_1V` forgets the first vertex: `(d_0 A)_{0,1} = A_{1,2}`. -/
theorem sConstruction_δ_zero_obj (A : SCategory C 2) :
    (((sConstruction C).map (SimplexCategory.δ (n := 1) 0).op).toFunctor.obj A).obj.obj
      ⟨(0, 1), by decide⟩ = A.obj.obj ⟨(1, 2), by decide⟩ := rfl

omit [HasZeroObject C] in
/-- The face `d_2 : S_2V → S_1V` forgets the last vertex: `(d_2 A)_{0,1} = A_{0,1}`. -/
theorem sConstruction_δ_two_obj (A : SCategory C 2) :
    (((sConstruction C).map (SimplexCategory.δ (n := 1) 2).op).toFunctor.obj A).obj.obj
      ⟨(0, 1), by decide⟩ = A.obj.obj ⟨(0, 1), by decide⟩ := rfl

end sGeneral

/-- On `ModuleCat ℚ`, the w-cofibrations are the monomorphisms. -/
abbrev monoCofRatPrep : CategoryWithCofibrations (ModuleCat.{0} ℚ) :=
  ⟨MorphismProperty.monomorphisms _⟩

section modelPrep

attribute [local instance] monoCof monoCofRatPrep isoWE

/-- `ModuleCat ℤ`, with the monomorphisms as w-cofibrations and the isomorphisms as weak
equivalences, is a Waldhausen category (the exact category of abelian groups, whose K-theory is
Quillen's); not every map is a w-cofibration or a weak equivalence.
Catalogue: ht-def-waldhausen-category-2. -/
theorem isWaldhausenCategory_monomorphisms_prepWitness : IsWaldhausenCategory (ModuleCat.{0} ℤ) :=
  isSaturatedWaldhausenCategory_monomorphisms.toIsWaldhausenCategory

/-- Restriction of scalars along `ℤ → ℚ`, from rational vector spaces to abelian groups, with
monomorphisms and isomorphisms on both sides, is an exact functor of Waldhausen categories.
Catalogue: ht-def-exact-functor-waldhausen-category. -/
theorem isWaldhausenExact_restrictScalars_int_rat_prepWitness :
    IsWaldhausenExact (ModuleCat.restrictScalars.{0} (algebraMap ℤ ℚ)) where
  map_cofibrations _ _ f (_ : Mono f) :=
    (inferInstance : Mono ((ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map f))
  map_weakEquivalences _ _ f (_ : IsIso f) :=
    (inferInstance : IsIso ((ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map f))
  isZero_obj_zero := Functor.map_isZero _ (isZero_zero _)
  isPushout_map sq _ := sq.map _

/-- With the monomorphisms as w-cofibrations, `S_1(ModuleCat ℤ)` has an object `0 ↣ ℤ ↠ 0` whose
`A_{0,1}` is not zero. Catches an `S_nV` that asks the quotient maps `A_{i,k} → A_{j,k}` (instead of
the maps `A_{i,j} ↣ A_{i,k}`) to be w-cofibrations: then `A_{0,1} ↣ A_{1,1} = *` forces
`A_{0,1} = *`.
Catalogue: ht-con-waldhausen-s-construction-3. -/
theorem exists_sCategory_one_not_isZero_monomorphisms :
    ∃ A : SCategory (ModuleCat.{0} ℤ) 1, ¬ IsZero (A.obj.obj ⟨(0, 1), by decide⟩) :=
  haveI := isCategoryWithWCofibrations_monomorphisms
  ⟨sObj (ModuleCat.of ℤ ℤ) gOne gOne_mono (by decide) (zxz_cof _) (by decide) (by decide),
    zxz_int_not_isZero (a := gOne ⟨(0, 1), by decide⟩) (by decide)⟩

end modelPrep

end HomotopicalAlgebra.WaldhausenSanity

