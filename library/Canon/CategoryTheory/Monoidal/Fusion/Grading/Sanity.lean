import Canon.CategoryTheory.Monoidal.Fusion.Grading
import Canon.CategoryTheory.Monoidal.Fusion.Grading.Widening.ExampleSignGrading
import Canon.Lemmas.CategoryTheory.RepSeries.FiniteLength
import Canon.Lemmas.CategoryTheory.RepSeries.QuarterTurn
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GradingSerre
import Canon.Lemmas.TensorCat.IntegralRep
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradingSanity

section Grading

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

omit [HasFiniteBiproducts C] in
/-- `0 ⊗ Y = 0`. -/
theorem isZero_tensor_left {X : C} (hX : IsZero X) (Y : C) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
    MonoidalPreadditive.zero_whiskerRight]

omit [HasFiniteBiproducts C] in
/-- `X ⊗ 0 = 0`. -/
theorem isZero_tensor_right (X : C) {Y : C} (hY : IsZero Y) : IsZero (X ⊗ Y) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
    MonoidalPreadditive.whiskerLeft_zero]

variable (G : Type w) [Group G] (C) in
/-- The trivial grading of `C` by `G`, `C_1 = C` and `C_g = 0` for `g ≠ 1`. -/
def trivialGrading : GroupGrading G C where
  component g X := g = 1 ∨ IsZero X
  isClosedUnderIsomorphisms _ := ⟨fun e h => h.imp id fun hz => hz.of_iso e.symm⟩
  containsZero _ :=
    have hZ : IsZero (⨁ fun i : PEmpty.{1} => (i.elim : C)) :=
      (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext' _ _ fun j : PEmpty.{1} => j.elim)
    ⟨⟨_, hZ, Or.inr hZ⟩⟩
  hom_eq_zero := by
    intro g h hgh X Y hX hY f
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact absurd rfl hgh
      · exact hY.eq_of_tgt _ _
    · exact hX.eq_of_src _ _
  exists_iso_biproduct X := ⟨{1}, fun _ => X, fun i => Or.inl (Finset.mem_singleton.1 i.2),
    ⟨{ hom := biproduct.lift fun _ => 𝟙 X
       inv := biproduct.π _ ⟨1, Finset.mem_singleton_self _⟩
       inv_hom_id := biproduct.hom_ext _ _ fun j => by
         obtain rfl : j = ⟨1, Finset.mem_singleton_self _⟩ :=
           Subtype.ext (Finset.mem_singleton.1 j.2)
         simp only [Category.assoc, biproduct.lift_π, Category.comp_id, Category.id_comp] }⟩⟩
  tensor_mem := by
    intro g h X Y hX hY
    rcases hX with rfl | hX
    · rcases hY with rfl | hY
      · exact Or.inl (one_mul 1)
      · exact Or.inr (isZero_tensor_right X hY)
    · exact Or.inr (isZero_tensor_left hX Y)

/-- The trivial component of the trivial grading is all of `C`.
Catalogue: qt-def-trivial-component-of-a-grading. -/
theorem trivialGrading_trivialComponent (G : Type w) [Group G] :
    (trivialGrading C G).trivialComponent = ⊤ := by
  funext X
  exact propext ⟨fun _ => trivial, fun _ => Or.inl rfl⟩

/-- Non-instance: an object of `C_g`, `g ≠ 1`, lying in the trivial component is zero.
Catalogue: qt-def-trivial-component-of-a-grading. -/
theorem isZero_of_trivialComponent {G : Type w} [Group G] (γ : GroupGrading G C) {g : G}
    (hg : g ≠ 1) {X : C} (h1 : γ.trivialComponent X) (hX : γ.component g X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (γ.hom_eq_zero (Ne.symm hg) h1 hX (𝟙 X))

/-- Characterisation: the trivial component is closed under `⊗`.
Catalogue: qt-def-trivial-component-of-a-grading. -/
theorem trivialComponent_tensor {G : Type w} [Group G] (γ : GroupGrading G C) {X Y : C}
    (hX : γ.trivialComponent X) (hY : γ.trivialComponent Y) : γ.trivialComponent (X ⊗ Y) := by
  show γ.component 1 (X ⊗ Y)
  simpa only [mul_one] using γ.tensor_mem hX hY

/-- `C` is an extension of itself, by every group.
Catalogue: qt-def-trivial-component-of-a-grading. -/
theorem isGradedExtension_top (G : Type w) [Group G] : IsGradedExtension G (⊤ : ObjectProperty C) :=
  ⟨trivialGrading C G, trivialGrading_trivialComponent G⟩

/-- Non-instance: `C` is not an extension of the empty subcategory (`C_1` contains `0`).
Catalogue: qt-def-trivial-component-of-a-grading. -/
theorem not_isGradedExtension_bot (G : Type w) [Group G] :
    ¬ IsGradedExtension G (⊥ : ObjectProperty C) := by
  rintro ⟨γ, hγ⟩
  obtain ⟨Z, -, hZ⟩ := (γ.containsZero 1).exists_zero
  have h : γ.trivialComponent Z := hZ
  rw [hγ] at h
  exact h

/-- Characterisation: on a `TensorGrading` (upstream, `Fusion.FrobeniusPerron`), faithfulness is
the upstream `TensorGrading.IsFaithful`.
Catalogue: qt-def-faithful-grading. -/
theorem TensorGrading.isFaithful_iff [RightRigidCategory C] {G : Type w} [Group G]
    (γ : TensorGrading C G) : γ.IsFaithful ↔ γ.toGroupGrading.IsFaithful :=
  Iff.rfl

/-- Every grading by a trivial group is trivial.
Catalogue: qt-def-trivial-grading. -/
theorem isTrivial_of_subsingleton {G : Type w} [Group G] [Subsingleton G]
    (γ : GroupGrading G C) : γ.IsTrivial := by
  show γ.trivialComponent = ⊤
  funext X
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  show γ.component 1 X
  obtain ⟨s, Y, hY, ⟨e⟩⟩ := γ.exists_iso_biproduct X
  have := γ.isClosedUnderIsomorphisms 1
  have := γ.containsZero 1
  by_cases h1 : (1 : G) ∈ s
  · let i : s := ⟨1, h1⟩
    let : Unique s := ⟨⟨i⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
    exact (γ.component 1).prop_of_iso (e ≪≫ biproductUniqueIso Y).symm (hY i)
  · have hs : s = ∅ :=
      Finset.eq_empty_of_forall_notMem fun k hk => h1 (Subsingleton.elim k 1 ▸ hk)
    subst hs
    refine ObjectProperty.prop_of_isZero _ (IsZero.of_iso ?_ e)
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext' _ _ fun j => (Finset.notMem_empty _ j.2).elim

/-- Characterisation: in a trivial grading every `C_g`, `g ≠ 1`, is zero.
Catalogue: qt-def-trivial-grading. -/
theorem isZero_of_isTrivial {G : Type w} [Group G] (γ : GroupGrading G C) (hγ : γ.IsTrivial)
    {g : G} (hg : g ≠ 1) {X : C} (hX : γ.component g X) : IsZero X := by
  have h1 : γ.trivialComponent X := by
    rw [show γ.trivialComponent = ⊤ from hγ]
    trivial
  exact isZero_of_trivialComponent γ hg h1 hX

/-- Instance by a nontrivial group: the trivial grading by any `G` is trivial.
Catalogue: qt-def-trivial-grading. -/
theorem trivialGrading_isTrivial (G : Type w) [Group G] : (trivialGrading C G).IsTrivial :=
  trivialGrading_trivialComponent G

/-- A trivial grading by a group with some `g ≠ 1` is not faithful.
Catalogue: qt-def-faithful-grading. -/
theorem not_isFaithful_of_isTrivial {G : Type w} [Group G] (γ : GroupGrading G C)
    (hγ : γ.IsTrivial) {g : G} (hg : g ≠ 1) : ¬ γ.IsFaithful := fun hf =>
  let ⟨_, hX, hnz⟩ := hf g
  hnz (isZero_of_isTrivial γ hγ hg hX)

/-- Degenerate case: the grading by a trivial group is faithful iff `C ≠ 0`.
Catalogue: qt-def-faithful-grading. -/
theorem trivialGrading_isFaithful_iff (G : Type w) [Group G] [Subsingleton G] :
    (trivialGrading C G).IsFaithful ↔ ∃ X : C, ¬ IsZero X :=
  ⟨fun hf => let ⟨X, _, hX⟩ := hf 1; ⟨X, hX⟩,
    fun ⟨X, hX⟩ g => ⟨X, Or.inl (Subsingleton.elim g 1), hX⟩⟩

end Grading

section Tensor

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- Characterisation: `[X ⊗ Y : Z] ≠ 0` forces `deg Z = deg X · deg Y`, in this order.
Catalogue: qt-def-universal-grading-group-2. -/
theorem tensorUniversalGrading_mul (i j l : SimpleClass C) (h : jordanHolderFusionCoeff i j l ≠ 0) :
    tensorUniversalGrading C l = tensorUniversalGrading C i * tensorUniversalGrading C j := by
  have hr : (FreeGroup.of l)⁻¹ * (FreeGroup.of i * FreeGroup.of j) ∈
      {r : FreeGroup (SimpleClass C) | ∃ i j l : SimpleClass C, jordanHolderFusionCoeff i j l ≠ 0 ∧
        r = (FreeGroup.of l)⁻¹ * (FreeGroup.of i * FreeGroup.of j)} := ⟨i, j, l, h, rfl⟩
  exact (PresentedGroup.mk_eq_mk_of_inv_mul_mem hr).trans (map_mul _ _ _)

/-- Characterisation: every degree function multiplicative on composition factors of `X ⊗ Y`
factors uniquely through `U_C` (universality).
Catalogue: qt-def-universal-grading-group-2. -/
theorem tensorUniversalGrading_universal {G : Type w} [Group G] (d : SimpleClass C → G)
    (hd : ∀ i j l, jordanHolderFusionCoeff i j l ≠ 0 → d l = d i * d j) :
    ∃! f : TensorUniversalGradingGroup C →* G, ∀ i, f (tensorUniversalGrading C i) = d i := by
  have hrel : ∀ r ∈ {r : FreeGroup (SimpleClass C) | ∃ i j l : SimpleClass C,
      jordanHolderFusionCoeff i j l ≠ 0 ∧
        r = (FreeGroup.of l)⁻¹ * (FreeGroup.of i * FreeGroup.of j)}, FreeGroup.lift d r = 1 := by
    rintro _ ⟨i, j, l, h, rfl⟩
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hd i j l h, mul_inv_rev,
      mul_inv_mul_mul_cancel, inv_mul_cancel]
  exact ⟨PresentedGroup.toGroup hrel, fun i => PresentedGroup.toGroup.of hrel,
    fun f hf => PresentedGroup.ext fun i => (hf i).trans (PresentedGroup.toGroup.of hrel).symm⟩

/-- `U_C` is generated by the degrees of the simple objects (as is every group presented
on the simple classes, whatever the relations). -/
theorem tensorUniversalGrading_closure :
    Subgroup.closure (Set.range (tensorUniversalGrading C)) = ⊤ :=
  PresentedGroup.closure_range_of _

/-- Degenerate case: if `C` has no simple objects (e.g. `C = 0`), `U_C` is trivial.
Catalogue: qt-def-universal-grading-group-2. -/
theorem tensorUniversalGradingGroup_subsingleton (h : ∀ X : C, ¬ Simple X) :
    Subsingleton (TensorUniversalGradingGroup C) := by
  have : IsEmpty (SimpleClass C) := ⟨fun i => h _ i.2⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rw [Subsingleton.elim x y]

/-- Characterisation: two simple composition factors of one indecomposable object have the same
degree, as in a decomposition `C = ⊕ C_g` (in `U(Gr(C))` they need not).
Catalogue: qt-def-universal-grading-group-2. -/
theorem blockUniversalGrading_eq_of_linked {M : C} (hM : Indecomposable M) (i j : SimpleClass C)
    (hi : jordanHolderMultiplicity M i.1.out ≠ 0) (hj : jordanHolderMultiplicity M j.1.out ≠ 0) :
    blockUniversalGrading C i = blockUniversalGrading C j := by
  apply PresentedGroup.mk_eq_mk_of_inv_mul_mem
  exact Or.inr ⟨i, j, M, hM, hi, hj, rfl⟩

/-- Characterisation: `[X ⊗ Y : Z] ≠ 0` forces `deg Z = deg X · deg Y`, in this order.
Catalogue: qt-def-universal-grading-group-2. -/
theorem blockUniversalGrading_mul (i j l : SimpleClass C) (h : jordanHolderFusionCoeff i j l ≠ 0) :
    blockUniversalGrading C l = blockUniversalGrading C i * blockUniversalGrading C j := by
  refine (PresentedGroup.mk_eq_mk_of_inv_mul_mem ?_).trans (map_mul _ _ _)
  exact Or.inl ⟨i, j, l, h, rfl⟩

/-- Characterisation: every degree function multiplicative on composition factors of `X ⊗ Y` and
constant on the simple composition factors of each indecomposable object factors uniquely through
`U_C` (universality of the presentation).
Catalogue: qt-def-universal-grading-group-2. -/
theorem blockUniversalGrading_universal {G : Type w} [Group G] (d : SimpleClass C → G)
    (hd : ∀ i j l, jordanHolderFusionCoeff i j l ≠ 0 → d l = d i * d j)
    (hlink : ∀ M : C, Indecomposable M → ∀ i j : SimpleClass C,
      jordanHolderMultiplicity M i.1.out ≠ 0 → jordanHolderMultiplicity M j.1.out ≠ 0 →
        d i = d j) :
    ∃! f : BlockUniversalGradingGroup C →* G, ∀ i, f (blockUniversalGrading C i) = d i := by
  have hrel : ∀ r ∈ ({r : FreeGroup (SimpleClass C) | ∃ i j l : SimpleClass C,
      jordanHolderFusionCoeff i j l ≠ 0 ∧
        r = (FreeGroup.of l)⁻¹ * (FreeGroup.of i * FreeGroup.of j)}
      ∪ {r : FreeGroup (SimpleClass C) | ∃ (i j : SimpleClass C) (M : C), Indecomposable M ∧
        jordanHolderMultiplicity M i.1.out ≠ 0 ∧ jordanHolderMultiplicity M j.1.out ≠ 0 ∧
          r = (FreeGroup.of i)⁻¹ * FreeGroup.of j}), FreeGroup.lift d r = 1 := by
    rintro _ (⟨i, j, l, h, rfl⟩ | ⟨i, j, M, hM, hi, hj, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hd i j l h, mul_inv_rev,
        mul_inv_mul_mul_cancel, inv_mul_cancel]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, hlink M hM i j hi hj, inv_mul_cancel]
  exact ⟨PresentedGroup.toGroup hrel, fun i => PresentedGroup.toGroup.of hrel,
    fun f hf => PresentedGroup.ext fun i => (hf i).trans (PresentedGroup.toGroup.of hrel).symm⟩

/-- Characterisation: `U_C` is a quotient of `U(Gr(C))` (`TensorUniversalGradingGroup C`), by a
homomorphism sending each generator `[X]` to `[X]`.
Catalogue: qt-def-universal-grading-group-2. -/
theorem exists_surjective_tensorUniversalGradingGroup_block :
    ∃ f : TensorUniversalGradingGroup C →* BlockUniversalGradingGroup C,
      Function.Surjective f ∧ ∀ i, f (tensorUniversalGrading C i) = blockUniversalGrading C i := by
  obtain ⟨f, hf, -⟩ := CategoryTheory.GradingSanity.tensorUniversalGrading_universal
    (blockUniversalGrading C) (CategoryTheory.GradingSanity.blockUniversalGrading_mul (C := C))
  refine ⟨f, ?_, hf⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← PresentedGroup.closure_range_of,
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨tensorUniversalGrading C i, hf i⟩

/-- Degenerate case: if `C` has no simple objects (e.g. `C = 0`), `U_C` is trivial.
Catalogue: qt-def-universal-grading-group-2. -/
theorem blockUniversalGradingGroup_subsingleton (h : ∀ X : C, ¬ Simple X) :
    Subsingleton (BlockUniversalGradingGroup C) := by
  have : IsEmpty (SimpleClass C) := ⟨fun i => h _ i.2⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
  rw [Subsingleton.elim x y]

/-- Instance: `C` is tensor-generated by all of its objects.
Catalogue: qt-def-tensor-generation. -/
theorem isTensorGeneratedBy_id : IsTensorGeneratedBy (id : C → C) := fun Y =>
  let E : Y ≅ ∐ fun _ : Fin 1 => Y ⊗ 𝟙_ C :=
    (ρ_ Y).symm ≪≫ (coproductUniqueIso fun _ : Fin 1 => Y ⊗ 𝟙_ C).symm
  ⟨1, fun _ => [Y], Y, E.hom, 𝟙 Y, ⟨fun g h hgh => (Iso.cancel_iso_hom_right _ _ E).1 hgh⟩,
    inferInstance⟩

/-- Degenerate case: the empty family tensor-generates `C` as soon as every object is a
subquotient of some `𝟙ⁿ` (the empty tensor product is `𝟙`).
Catalogue: qt-def-tensor-generation. -/
theorem isTensorGeneratedBy_empty (h : ∀ Y : C, ∃ (n : ℕ) (W : C)
      (i : W ⟶ ∐ fun _ : Fin n => 𝟙_ C) (p : W ⟶ Y), Mono i ∧ Epi p) :
    IsTensorGeneratedBy (PEmpty.elim : PEmpty.{w + 1} → C) := fun Y =>
  let ⟨n, W, i, p, hi, hp⟩ := h Y
  ⟨n, fun _ => [], W, i, p, hi, hp⟩

variable [RightRigidCategory C] [LeftRigidCategory C]

open ObjectProperty

/-- Degenerate case: `C` itself is a tensor Serre subcategory.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem isTensorSerreClass_top : (⊤ : ObjectProperty C).IsTensorSerreClass where
  prop_unit := trivial
  prop_tensor _ _ _ _ := trivial
  prop_rightDual _ := trivial
  prop_leftDual _ := trivial

/-- Non-instance: the zero subcategory is not a tensor Serre subcategory when `𝟙 ≠ 0`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem not_isTensorSerreClass_isZero (h : ¬ IsZero (𝟙_ C)) :
    ¬ ObjectProperty.IsTensorSerreClass (IsZero (C := C)) := fun hP => by
  have := hP
  exact h (ObjectProperty.prop_unit (IsZero (C := C)))

/-- Characterisation: a tensor Serre subcategory contains `X ⊗ Xᘁ` for each of its objects.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem isTensorSerreClass_tensor_rightDual {P : ObjectProperty C} (hP : P.IsTensorSerreClass)
    {X : C} (hX : P X) : P (X ⊗ Xᘁ) := by
  have := hP
  exact ObjectProperty.prop_tensor hX (hP.prop_rightDual hX)

/-- Characterisation: the generated subcategory is itself a tensor Serre subcategory.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem tensorSerreClosure_isTensorSerreClass (S : ObjectProperty C) :
    (tensorSerreClosure S).IsTensorSerreClass where
  exists_zero := by
    obtain ⟨Z, hZ, -⟩ := (⊤ : ObjectProperty C).exists_prop_of_containsZero
    exact ⟨Z, hZ, fun Q hQ _ => by have := hQ; exact Q.prop_of_isZero hZ⟩
  prop_of_mono := by
    intro X Y f _ hY Q hQ hS
    have := hQ
    exact Q.prop_of_mono f (hY Q hQ hS)
  prop_of_epi := by
    intro X Y f _ hX Q hQ hS
    have := hQ
    exact Q.prop_of_epi f (hX Q hQ hS)
  prop_X₂_of_shortExact := by
    intro T hT h₁ h₃ Q hQ hS
    have := hQ
    exact Q.prop_X₂_of_shortExact hT (h₁ Q hQ hS) (h₃ Q hQ hS)
  prop_unit := fun Q hQ _ => by have := hQ; exact Q.prop_unit
  prop_tensor := by
    intro X₁ X₂ h₁ h₂ Q hQ hS
    have := hQ
    exact ObjectProperty.prop_tensor (h₁ Q hQ hS) (h₂ Q hQ hS)
  prop_rightDual := fun h Q hQ hS => hQ.prop_rightDual (h Q hQ hS)
  prop_leftDual := fun h Q hQ hS => hQ.prop_leftDual (h Q hQ hS)

/-- The generators lie in the generated subcategory. -/
theorem le_tensorSerreClosure (S : ObjectProperty C) : S ≤ tensorSerreClosure S :=
  fun _ hX _ _ hSQ => hSQ _ hX

/-- Minimality of the generated subcategory. -/
theorem tensorSerreClosure_le {S Q : ObjectProperty C} (hQ : Q.IsTensorSerreClass) (h : S ≤ Q) :
    tensorSerreClosure S ≤ Q :=
  fun _ hX => hX Q hQ h

/-- Degenerate case: the subcategory generated by nothing contains `𝟙` (it is `⟨𝟙⟩`, not `0`).
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem tensorSerreClosure_bot_unit : tensorSerreClosure (⊥ : ObjectProperty C) (𝟙_ C) := by
  have := tensorSerreClosure_isTensorSerreClass (⊥ : ObjectProperty C)
  exact ObjectProperty.prop_unit _

/-- Characterisation: a tensor Serre subcategory generates itself.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem tensorSerreClosure_eq_self {P : ObjectProperty C} (hP : P.IsTensorSerreClass) :
    tensorSerreClosure P = P :=
  le_antisymm (tensorSerreClosure_le hP le_rfl) (le_tensorSerreClosure P)

/-- Characterisation: `P_ad ⊆ P` for a tensor Serre subcategory `P`.
Catalogue: qt-def-upper-central-series-of-a-tensor-category. -/
theorem adjoint_le {P : ObjectProperty C} (hP : P.IsTensorSerreClass) : P.adjoint ≤ P :=
  tensorSerreClosure_le hP fun _ ⟨_, _, hX, hY⟩ => hY ▸ isTensorSerreClass_tensor_rightDual hP hX

/-- Characterisation: `P_ad` lies in every tensor Serre subcategory that contains `X ⊗ Xᘁ` for
the simple `X ∈ P`.
Catalogue: qt-def-upper-central-series-of-a-tensor-category. -/
theorem adjoint_le_of {P Q : ObjectProperty C} (hQ : Q.IsTensorSerreClass)
    (h : ∀ X : C, Simple X → P X → Q (X ⊗ Xᘁ)) : P.adjoint ≤ Q :=
  tensorSerreClosure_le hQ fun _ ⟨X, hX, hP, hY⟩ => hY ▸ h X hX hP

/-- Characterisation: `X ⊗ Xᘁ ∈ P_ad` for every simple `X ∈ P`.
Catalogue: qt-def-upper-central-series-of-a-tensor-category. -/
theorem adjoint_tensor_rightDual {P : ObjectProperty C} {X : C} (hX : Simple X) (hPX : P X) :
    P.adjoint (X ⊗ Xᘁ) :=
  le_tensorSerreClosure _ _ ⟨X, hX, hPX, rfl⟩

/-- Characterisation: `P_ad` is a tensor Serre subcategory.
Catalogue: qt-def-upper-central-series-of-a-tensor-category. -/
theorem adjoint_isTensorSerreClass (P : ObjectProperty C) : P.adjoint.IsTensorSerreClass :=
  tensorSerreClosure_isTensorSerreClass _

/-- Characterisation: a simple `X` with `X ⊗ Xᘁ ∈ K` lies in `K^co`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem commutator_simple {K : ObjectProperty C} {X : C} (hX : Simple X) (hK : K (X ⊗ Xᘁ)) :
    K.commutator X :=
  le_tensorSerreClosure _ _ ⟨hX, hK⟩

/-- Characterisation: `K^co` is a tensor Serre subcategory.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem commutator_isTensorSerreClass (K : ObjectProperty C) : K.commutator.IsTensorSerreClass :=
  tensorSerreClosure_isTensorSerreClass _

/-- Characterisation: `K ↦ K^co` is monotone.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem commutator_mono {K K' : ObjectProperty C} (h : K ≤ K') : K.commutator ≤ K'.commutator :=
  tensorSerreClosure_le (commutator_isTensorSerreClass K') fun X ⟨hs, hk⟩ =>
    le_tensorSerreClosure _ X ⟨hs, h _ hk⟩

end Tensor

section Witness

open ObjectProperty ZeroObject

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k] [CharZero k] {G : Type} [Group G]

/-- `(1 + u)ⁿ = 1 + n • u` when `u² = 0`. -/
theorem one_add_pow_of_mul_self_eq_zero {R : Type*} [Ring R] {u : R} (hu : u * u = 0) (n : ℕ) :
    (1 + u) ^ n = 1 + n • u := by
  induction n with
  | zero => simp only [pow_zero, zero_nsmul, add_zero]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hu, smul_zero,
      add_zero, succ_nsmul]
    abel

/-- `aⁿ = 1 + n • (a - 1)` when `(a - 1)² = 0`. -/
theorem pow_eq_one_add_nsmul {R : Type*} [Ring R] {a : R} (h : (a - 1) * (a - 1) = 0) (n : ℕ) :
    a ^ n = 1 + n • (a - 1) := by
  simpa only [nsmul_eq_mul, add_sub_cancel] using one_add_pow_of_mul_self_eq_zero h n

/-- The representations on which every element of `N` acts trivially; for `N` normal
this is `Rep(G/N) ⊆ Rep(G)`. -/
def trivialOn (N : Subgroup G) : ObjectProperty (Action (FGModuleCat k) G) :=
  fun X => ∀ n ∈ N, X.ρ n = 𝟙 X.V

/-- For a finite group `G` in characteristic `0`, the representations on which `N` acts
trivially form a tensor Serre subcategory of `Rep(G)`. -/
theorem trivialOn_isTensorSerreClass [Finite G] (N : Subgroup G) :
    (trivialOn (k := k) N).IsTensorSerreClass where
  exists_zero := ⟨0, isZero_zero _, fun _ _ =>
    ((Action.forget (FGModuleCat k) G).map_isZero (isZero_zero _)).eq_of_src _ _⟩
  prop_of_mono := by
    intro X Y f _ hY n hn
    have : Mono f.hom := (Action.forget (FGModuleCat k) G).map_mono f
    rw [← cancel_mono f.hom, f.comm, hY n hn, Category.comp_id, Category.id_comp]
  prop_of_epi := by
    intro X Y f _ hX n hn
    have : Epi f.hom := (Action.forget (FGModuleCat k) G).map_epi f
    rw [← cancel_epi f.hom, ← f.comm, hX n hn, Category.comp_id, Category.id_comp]
  prop_X₂_of_shortExact := by
    intro S hS h₁ h₃ n hn
    have := hS.mono_f
    have := hS.epi_g
    have : Mono ((Action.forget (FGModuleCat k) G).map S.f) :=
      (Action.forget (FGModuleCat k) G).map_mono S.f
    have : Epi ((Action.forget (FGModuleCat k) G).map S.g) :=
      (Action.forget (FGModuleCat k) G).map_epi S.g
    have hS' := hS.map (Action.forget (FGModuleCat k) G)
    let u : S.X₂.V ⟶ S.X₂.V := S.X₂.ρ n - 𝟙 _
    have hug : u ≫ S.g.hom = 0 := by
      rw [Preadditive.sub_comp, S.g.comm, h₃ n hn, Category.comp_id, Category.id_comp, sub_self]
    have hfu : S.f.hom ≫ u = 0 := by
      rw [Preadditive.comp_sub, ← S.f.comm, h₁ n hn, Category.comp_id, Category.id_comp,
        sub_self]
    have huu : u ≫ u = 0 := by
      have := hS'.mono_f
      obtain ⟨l, hl⟩ : ∃ l : S.X₂.V ⟶ S.X₁.V, l ≫ S.f.hom = u :=
        ⟨hS'.exact.lift u hug, hS'.exact.lift_f u hug⟩
      calc u ≫ u = (l ≫ S.f.hom) ≫ u := by rw [hl]
        _ = 0 := by rw [Category.assoc, hfu, Limits.comp_zero]
    have h := pow_eq_one_add_nsmul (R := End S.X₂.V) (a := S.X₂.ρ n) huu (Nat.card G)
    rw [← map_pow, pow_card_eq_one', map_one, left_eq_add] at h
    have hc : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    have hu : u = 0 := by
      change S.X₂.ρ n - 1 = 0
      rw [← one_smul k (S.X₂.ρ n - 1), ← inv_mul_cancel₀ hc, mul_smul, Nat.cast_smul_eq_nsmul, h,
        smul_zero]
    exact sub_eq_zero.1 hu
  prop_unit := fun _ _ => rfl
  prop_tensor := by
    intro X Y hX hY n hn
    rw [Action.tensor_ρ, hX n hn, hY n hn, id_tensorHom_id]
    rfl
  prop_rightDual := by
    intro X hX n hn
    rw [Action.rightDual_ρ, hX _ (inv_mem hn), rightAdjointMate_id]
    rfl
  prop_leftDual := by
    intro X hX n hn
    rw [Action.leftDual_ρ, hX _ (inv_mem hn), leftAdjointMate_id]
    rfl

/--
Instance (EGNO Exercise 4.11.2(ii)): `Rep_ℚ(S₃/A₃) ⊆ Rep_ℚ(S₃)`, the representations of `S₃`
over `ℚ` on which `A₃ = ⟨(0 1 2)⟩` acts trivially, is a tensor Serre subcategory (the
subcategory `Rep(G/N)` of `Rep(G)` for `N ◁ G`). It contains `𝟙` and misses the permutation
representation (`permRep_not_mem_repS3A3`).
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem repS3A3_tensorSerre :
    (trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3))).IsTensorSerreClass :=
  trivialOn_isTensorSerreClass _

/-- The permutation representation `ℚ[Fin 3]` of `S₃`. -/
noncomputable abbrev permRep : FDRep ℚ (Equiv.Perm (Fin 3)) :=
  FDRep.of (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3))

/-- Non-instance: `A₃` acts non-trivially on `ℚ[Fin 3]`, so `Rep_ℚ(S₃/A₃) ≠ Rep_ℚ(S₃)`.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem permRep_not_mem_repS3A3 :
    ¬ trivialOn (k := ℚ) (Subgroup.zpowers (finRotate 3)) permRep := fun h => by
  have h1 : Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3) =
      LinearMap.id := by
    have := congrArg (fun f => f.hom.hom) (h _ (Subgroup.mem_zpowers _))
    exact this
  have h2 := LinearMap.congr_fun h1 (MonoidAlgebra.single (0 : Fin 3) (1 : ℚ))
  rw [Representation.ofMulAction_single, LinearMap.id_apply] at h2
  have h3 := MonoidAlgebra.single_left_injective (one_ne_zero (α := ℚ)) h2
  exact absurd h3 (by decide)

/-- Non-instance: closure under duals is not a consequence of the other conditions. The
representations of `ℤ` over `ℚ` on which the generator acts by a root of a monic polynomial with
integer coefficients form a Serre class that contains `𝟙` and is closed under `⊗`
(`IntegralRep.isSerreClass_integralOn`, `IntegralRep.isMonoidal_integralOn`), but they are not a
tensor Serre subcategory: the generator acts by `2` on the representation `n ↦ 2ⁿ`, which is
among them, and by `1/2` on its dual, which is not.
Catalogue: qt-def-commutator-of-a-tensor-subcategory. -/
theorem not_isTensorSerreClass_integralOn :
    ¬ IntegralRep.integralOn.IsTensorSerreClass := fun h =>
  IntegralRep.not_integralOn_rightDual_twoPow (h.prop_rightDual IntegralRep.integralOn_twoPow)

omit [CharZero k] in
/-- A finite coproduct of representations on which `N` acts trivially is one. -/
theorem trivialOn_sigma (N : Subgroup G) {ι : Type} [Finite ι] (F : ι → Action (FGModuleCat k) G)
    (hF : ∀ j, trivialOn N (F j)) : trivialOn N (∐ F) := by
  intro n hn
  refine (isColimitOfPreserves (Action.forget (FGModuleCat k) G)
    (colimit.isColimit (Discrete.functor F))).hom_ext fun ⟨j⟩ => ?_
  have h := (Sigma.ι F j).comm n
  rw [hF j n hn, Category.id_comp] at h
  change (Sigma.ι F j).hom ≫ _ = (Sigma.ι F j).hom ≫ _
  rw [Category.comp_id]
  exact h.symm

/-- The only word in the empty alphabet is the empty word. -/
theorem list_pempty_eq_nil (l : List PEmpty.{1}) : l = [] := by
  cases l with
  | nil => rfl
  | cons a _ => exact a.elim

/-- Non-instance: the empty family does not tensor-generate `Rep_ℚ(S₃)`. Its subquotients of the
`𝟙ⁿ` are representations on which `S₃` acts trivially, and `permRep` is not one.
Catalogue: qt-def-tensor-generation. -/
theorem not_isTensorGeneratedBy_empty :
    ¬ IsTensorGeneratedBy (PEmpty.elim : PEmpty.{1} → FDRep ℚ (Equiv.Perm (Fin 3))) := by
  intro h
  obtain ⟨n, w, W, i, p, hi, hp⟩ := h permRep
  have hT := trivialOn_isTensorSerreClass (k := ℚ) (⊤ : Subgroup (Equiv.Perm (Fin 3)))
  have hsum : trivialOn (k := ℚ) ⊤
      (∐ fun j => ((w j).map PEmpty.elim).foldr (· ⊗ ·) (𝟙_ (FDRep ℚ (Equiv.Perm (Fin 3))))) :=
    trivialOn_sigma _ _ fun j => by
      rw [list_pempty_eq_nil (w j)]
      exact fun _ _ => rfl
  have hY := (trivialOn ⊤).prop_of_epi p ((trivialOn ⊤).prop_of_mono i hsum)
  exact permRep_not_mem_repS3A3 fun g _ => hY g trivial

/-- The sum of the coefficients, `ℚ[Fin 3] → ℚ`. -/
noncomputable def sumCoeff : MonoidAlgebra ℚ (Fin 3) →ₗ[ℚ] ℚ where
  toFun v := ∑ x : Fin 3, v.coeff x
  map_add' v w := by
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]

/-- The standard representation of `S₃`, the vectors of `ℚ[Fin 3]` with coefficient sum
`0`. -/
noncomputable def stdSub :
    Subrepresentation (Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3)) where
  toSubmodule := LinearMap.ker sumCoeff
  apply_mem_toSubmodule g v hv := by
    rw [LinearMap.mem_ker] at hv ⊢
    change ∑ x : Fin 3, _ = 0
    simp only [Representation.coeff_ofMulAction]
    rw [← hv]
    exact Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => v.coeff x)

/-- The standard representation of `S₃` as an object of `FDRep ℚ S₃`. -/
noncomputable abbrev stdRep : FDRep ℚ (Equiv.Perm (Fin 3)) :=
  FDRep.of stdSub.toRepresentation

/-- The standard representation has dimension `2`. -/
theorem finrank_stdRep : Module.finrank ℚ stdRep.V = 2 := by
  have hs : Function.Surjective sumCoeff := fun c => ⟨MonoidAlgebra.single 0 c, by
    change ∑ x : Fin 3, _ = c
    simp only [Fin.isValue, MonoidAlgebra.coeff_single, Finsupp.univ_sum_single_apply]⟩
  have h := LinearMap.finrank_range_add_finrank_ker sumCoeff
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_self,
    (MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq, Module.finrank_finsupp_self, Fintype.card_fin]
    at h
  change Module.finrank ℚ (LinearMap.ker sumCoeff) = 2
  omega

/-- No line of `ℚ[Fin 3]` with coefficient sum `0` is stable under the 3-cycle. -/
theorem eq_zero_of_rotate_eq_smul {v : MonoidAlgebra ℚ (Fin 3)} (hv : sumCoeff v = 0) {t : ℚ}
    (ht : Representation.ofMulAction ℚ (Equiv.Perm (Fin 3)) (Fin 3) (finRotate 3) v = t • v) :
    v = 0 := by
  have hc : ∀ x, v.coeff ((finRotate 3)⁻¹ • x) = t * v.coeff x := fun x => by
    have := congrArg (fun w : MonoidAlgebra ℚ (Fin 3) => w.coeff x) ht
    simpa only [Equiv.Perm.smul_def, Equiv.Perm.coe_inv, finRotate_symm_apply, Fin.isValue,
      Representation.coeff_ofMulAction, MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] using this
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.isValue, Equiv.Perm.smul_def, Equiv.Perm.coe_inv, finRotate_symm_apply, zero_sub,
    sub_self, Fin.reduceSub] at h0 h1 h2
  change ∑ x : Fin 3, _ = 0 at hv
  simp only [Fin.sum_univ_three, Fin.isValue] at hv
  rw [show (-1 : Fin 3) = 2 from rfl] at h0
  have hq : 1 + t + t ^ 2 ≠ 0 := by nlinarith [sq_nonneg (2 * t + 1)]
  have hb : v.coeff 1 = 0 := by
    have h : v.coeff 1 * (1 + t + t ^ 2) = 0 := by linear_combination hv - (1 + t) * h1 - h0
    exact (mul_eq_zero.1 h).resolve_right hq
  have ha : v.coeff 0 = 0 := by rw [h1, hb, mul_zero]
  have hd : v.coeff 2 = 0 := by rw [h0, ha, mul_zero]
  refine MonoidAlgebra.ext (Finsupp.ext fun x => ?_)
  fin_cases x
  exacts [ha, hb, hd]

/-- A bijective morphism of `FGModuleCat ℚ` is an isomorphism. -/
theorem isIso_of_bijective_fg {Y X : FGModuleCat ℚ} (f : Y ⟶ X)
    (h : Function.Bijective f.hom.hom) : IsIso f := by
  have e : f = (LinearEquiv.ofBijective f.hom.hom h).toFGModuleCatIso.hom := rfl
  rw [e]
  infer_instance

/-- A monomorphism of `FGModuleCat ℚ` is injective. -/
theorem injective_of_mono_fg {Y X : FGModuleCat ℚ} (f : Y ⟶ X) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat ℚ) (ModuleCat ℚ)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- The standard representation of `S₃` over `ℚ` is simple. -/
theorem simple_stdRep : Simple stdRep where
  mono_isIso_iff_nonzero {Y} f _ := by
    have h2 := finrank_stdRep
    constructor
    · intro _ h0
      have h1 : 𝟙 stdRep = 0 := by
        subst h0
        rw [← IsIso.inv_hom_id (0 : Y ⟶ stdRep), Limits.comp_zero]
      have : Subsingleton stdRep.V := ⟨fun v w => by
        have hv := congrArg (fun g : stdRep ⟶ stdRep => g.hom.hom.hom v) h1
        have hw := congrArg (fun g : stdRep ⟶ stdRep => g.hom.hom.hom w) h1
        exact hv.trans hw.symm⟩
      rw [Module.finrank_zero_of_subsingleton] at h2
      omega
    · intro hf
      have : Mono f.hom := (Action.forget (FGModuleCat ℚ) (Equiv.Perm (Fin 3))).map_mono f
      set L := f.hom.hom.hom with hL
      have hinj : Function.Injective L := injective_of_mono_fg f.hom
      obtain ⟨y, hy⟩ : ∃ y, L y ≠ 0 := by
        by_contra! h
        refine hf ?_
        ext1
        ext1
        ext1
        exact (h _).trans rfl
      have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).2 ⟨y, hy0⟩
      change _ ≤ Module.finrank ℚ stdSub.toSubmodule at hle
      change Module.finrank ℚ stdSub.toSubmodule = 2 at h2
      rcases (show Module.finrank ℚ Y.V.obj = 1 ∨ Module.finrank ℚ Y.V.obj = 2 by omega) with
        hd | hd
      · obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' y hy0).1 hd
          (Y.ρ (finRotate 3) y)
        have hc :
            L (Y.ρ (finRotate 3) y) = stdSub.toRepresentation (finRotate 3) (L y) :=
          congrArg (fun g => g.hom.hom y) (f.comm (finRotate 3))
        rw [← hs, map_smul] at hc
        have hv := eq_zero_of_rotate_eq_smul
          (v := ((L y : stdSub.toSubmodule) : MonoidAlgebra ℚ (Fin 3))) (L y).2 (t := s)
          (congrArg Subtype.val hc.symm)
        exact absurd (Subtype.ext hv) hy
      · have hbij : Function.Bijective L :=
          ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hd.trans h2.symm)).1
            hinj⟩
        have : IsIso f.hom := isIso_of_bijective_fg f.hom hbij
        exact Action.isIso_of_hom_isIso f

/-- Non-instance: `Rep_ℚ(S₃)` is not pointed. The standard representation `X` is simple of
dimension `2`, while `X ⊗ Y ≅ 𝟙` would force `2 · dim Y = 1`.
Catalogue: qt-def-pointed-tensor-category-2. -/
theorem not_isPointed_permThree : ¬ IsPointed (FDRep ℚ (Equiv.Perm (Fin 3))) := fun h => by
  obtain ⟨Y, ⟨e⟩, -⟩ := h stdRep simple_stdRep
  have h1 := (FDRep.isoToLinearEquiv e).finrank_eq
  change Module.finrank ℚ (TensorProduct ℚ stdRep.V Y.V) = Module.finrank ℚ ℚ at h1
  rw [Module.finrank_tensorProduct, finrank_stdRep, Module.finrank_self] at h1
  omega

end Witness

section Agreement

open ObjectProperty ZeroObject

variable {C : Type u} [Category.{v} C]

/-- Agreement: the upstream `MonoidalCategory.IsPointed` matches EGNO Definition 5.11.1, which
calls `C` pointed when every simple object `X` is invertible. Here `X` is invertible when it has
a two-sided tensor inverse `X ⊗ Y ≅ 𝟙 ≅ Y ⊗ X` (EGNO Definition 2.11.1 and Exercise 2.11.2).
The proof is definitional.
Catalogue: qt-def-pointed-tensor-category-2. -/
theorem isPointed_iff_forall_simple_invertible [Preadditive C] [MonoidalCategory C] :
    IsPointed C ↔ ∀ X : C, Simple X →
      ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C) :=
  Iff.rfl

/-- Agreement, EGNO Definition 2.11.1 form: if the evaluation and coevaluation of every simple
`X` are isomorphisms, then `C` is pointed (with inverse `Xᘁ`).
Catalogue: qt-def-pointed-tensor-category-2. -/
theorem isPointed_of_isIso_ev_coev [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
    (h : ∀ X : C, Simple X → IsIso (ε_ X Xᘁ) ∧ IsIso (η_ X Xᘁ)) : IsPointed C := fun X hX =>
  have := (h X hX).1
  have := (h X hX).2
  ⟨Xᘁ, ⟨(asIso (η_ X Xᘁ)).symm⟩, ⟨asIso (ε_ X Xᘁ)⟩⟩

variable [Abelian C] [MonoidalCategory C] [RightRigidCategory C] [LeftRigidCategory C]

/-- Agreement, one inclusion (no semisimplicity needed): the upstream `adjointSubcategory C` lies
in the smallest tensor Serre subcategory containing every `X ⊗ Xᘁ`, `X` simple, which is
`(⊤ : ObjectProperty C).adjoint`.
Catalogue: qt-def-adjoint-subcategory. -/
theorem adjointSubcategory_le_adjoint_top :
    adjointSubcategory C ≤ (⊤ : ObjectProperty C).adjoint := by
  intro X hX Q hQ hS
  have := hQ
  exact hX Q Q.prop_unit (fun hY hZ => ObjectProperty.prop_tensor hY hZ)
    (fun hY => hQ.prop_rightDual hY) (fun f _ hZ => Q.prop_of_mono f hZ)
    (fun f _ hY => Q.prop_of_epi f hY) (fun hY hZ => Q.prop_biprod hY hZ)
    (fun Y hY => hS _ ⟨Y, hY, trivial, rfl⟩)

/-- In a category whose short exact sequences split and with `ᘁX ≅ Xᘁ`, the upstream
`adjointSubcategory C` is a tensor Serre subcategory. -/
theorem adjointSubcategory_isTensorSerreClass
    (hsplit : ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting)
    (hdual : ∀ X : C, Nonempty ((ᘁX) ≅ Xᘁ)) : (adjointSubcategory C).IsTensorSerreClass where
  exists_zero := by
    refine ⟨0, isZero_zero C, ?_⟩
    intro P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have : Mono (0 : (0 : C) ⟶ 𝟙_ C) := mono_of_source_iso_zero _ (Iso.refl _)
    exact h₄ (0 : (0 : C) ⟶ 𝟙_ C) h₁
  prop_of_mono := by
    intro X Y f _ hY P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact h₄ f (hY P h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  prop_of_epi := by
    intro X Y f _ hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact h₅ f (hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  prop_X₂_of_shortExact := by
    intro S hS hA hB P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    obtain ⟨s⟩ := hsplit S hS
    exact h₄ s.isoBinaryBiproduct.hom
      (h₆ (hA P h₁ h₂ h₃ h₄ h₅ h₆ h₇) (hB P h₁ h₂ h₃ h₄ h₅ h₆ h₇))
  prop_unit := fun _ h₁ _ _ _ _ _ _ => h₁
  prop_tensor := by
    intro X₁ X₂ hA hB P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact h₂ (hA P h₁ h₂ h₃ h₄ h₅ h₆ h₇) (hB P h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  prop_rightDual := by
    intro X hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact h₃ (hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇)
  prop_leftDual := by
    intro X hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇
    obtain ⟨e⟩ := hdual X
    exact h₄ e.hom (h₃ (hX P h₁ h₂ h₃ h₄ h₅ h₆ h₇))

/-- Agreement (EGNO Definition 4.14.5, equivalent form): suppose every short exact sequence
splits (`C` semisimple) and `ᘁX ≅ Xᘁ` for all `X` (e.g. `C` pivotal). Then the upstream
`adjointSubcategory C` coincides with `(⊤ : ObjectProperty C).adjoint`, the subcategory of `C`
built from the objects `X ⊗ Xᘁ` for simple `X`.
Catalogue: qt-def-adjoint-subcategory. -/
theorem adjointSubcategory_eq_adjoint_top
    (hsplit : ∀ S : ShortComplex C, S.ShortExact → Nonempty S.Splitting)
    (hdual : ∀ X : C, Nonempty ((ᘁX) ≅ Xᘁ)) :
    adjointSubcategory C = (⊤ : ObjectProperty C).adjoint :=
  le_antisymm adjointSubcategory_le_adjoint_top
    (tensorSerreClosure_le (adjointSubcategory_isTensorSerreClass hsplit hdual)
      fun _ ⟨X, hX, _, hY⟩ => hY ▸ fun _ _ _ _ _ _ _ h₇ => h₇ X hX)

end Agreement

section UnitExtension

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [LeftRigidCategory C]

/-- A tensor Serre subcategory `P` of a rigid abelian monoidal `C` contains every extension
`0 → 𝟙 → X → 𝟙 → 0` of the unit by itself, split or not; so `P` is more than the finite sums of
`𝟙` when some such `X` is no finite sum of `𝟙`. -/
theorem prop_of_unit_selfExtension (P : ObjectProperty C) [P.IsTensorSerreClass]
    (S : ShortComplex C) (hS : S.ShortExact) (e₁ : S.X₁ ≅ 𝟙_ C) (e₃ : S.X₃ ≅ 𝟙_ C) :
    P S.X₂ :=
  P.prop_X₂_of_shortExact hS (P.prop_of_iso e₁.symm P.prop_unit)
    (P.prop_of_iso e₃.symm P.prop_unit)

end UnitExtension

/-- Instance and non-instance: `ModuleCat ℚ` is pointed (a simple `ℚ`-module is a line, so it is
`≅ 𝟙`), while its zero object has no tensor inverse (`0 ⊗ Y` is zero and `𝟙 = ℚ` is not). Only the
simple objects are asked to be invertible, not every object.
Catalogue: qt-def-pointed-tensor-category-2. -/
theorem isPointed_moduleCat_rat_and_exists_not_invertible :
    IsPointed (ModuleCat.{0} ℚ) ∧
      ∃ X : ModuleCat.{0} ℚ, ∀ Y : ModuleCat.{0} ℚ, IsEmpty (X ⊗ Y ≅ 𝟙_ (ModuleCat.{0} ℚ)) := by
  refine ⟨fun X hX => ?_, ⟨ModuleCat.of ℚ PUnit, fun Y => ⟨fun e => ?_⟩⟩⟩
  · have := hX
    obtain ⟨v, hv⟩ : ∃ v : X, v ≠ 0 := by
      by_contra! h
      have : Subsingleton X := ⟨fun a b => (h a).trans (h b).symm⟩
      exact Simple.not_isZero X (ModuleCat.isZero_of_subsingleton X)
    let f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ X v)
    have : Mono f := (ModuleCat.mono_iff_injective f).2 fun a b hab => by
      change a • v = b • v at hab
      exact smul_left_injective ℚ hv hab
    have hf : f ≠ 0 := fun h => hv (by
      have h3 := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℚ) ⟶ X => g.hom (1 : ℚ)) h
      change (1 : ℚ) • v = 0 at h3
      rwa [one_smul] at h3)
    have : IsIso f := (Simple.mono_isIso_iff_nonzero f).2 hf
    let i : X ≅ 𝟙_ (ModuleCat.{0} ℚ) := (asIso f).symm
    exact ⟨𝟙_ _, ⟨(ρ_ X) ≪≫ i⟩, ⟨(λ_ X) ≪≫ i⟩⟩
  · have hz : IsZero (ModuleCat.of ℚ PUnit ⊗ Y) :=
      isZero_tensor_left (ModuleCat.isZero_of_subsingleton _) Y
    have : Subsingleton ℚ := ModuleCat.subsingleton_of_isZero (hz.of_iso e.symm)
    exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The generator of `ℤ/2`, written multiplicatively. -/
def ztGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The generator squares to `1`. -/
theorem ztGen_mul_self : ztGen * ztGen = 1 := rfl

/-- The generator is not `1`. -/
theorem ztGen_ne_one : ztGen ≠ 1 := by decide

/-- `ℤ/2` has the two elements `1` and the generator. -/
theorem zt_cases (g : Multiplicative (ZMod 2)) : g = 1 ∨ g = ztGen := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = g := ⟨Multiplicative.toAdd g, rfl⟩
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `ℤ/2` acting on the line `ℚ`, the generator by a scalar `ε` with `ε² = 1`. -/
def ztLineRep (ε : ℚ) (hε : ε * ε = 1) : Representation ℚ (Multiplicative (ZMod 2)) ℚ where
  toFun g := if g = 1 then LinearMap.id else ε • LinearMap.id
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases zt_cases g with rfl | rfl <;> rcases zt_cases h with rfl | rfl
    · rw [mul_one, if_pos rfl]
      rfl
    · rw [one_mul, if_pos rfl, if_neg ztGen_ne_one]
      rfl
    · rw [mul_one, if_pos rfl, if_neg ztGen_ne_one]
      rfl
    · rw [ztGen_mul_self, if_pos rfl, if_neg ztGen_ne_one, smul_mul_smul_comm, hε, one_smul]
      rfl

/-- The one-dimensional representation of `ℤ/2` over `ℚ` with the generator acting by
`ε`. -/
noncomputable def ztLine (ε : ℚ) (hε : ε * ε = 1) : FDRep ℚ (Multiplicative (ZMod 2)) :=
  FDRep.of (ztLineRep ε hε)

/-- The coordinate of a vector of `ztLine`. -/
noncomputable def ztToQ (ε : ℚ) (hε : ε * ε = 1) : ztLine ε hε →ₗ[ℚ] ℚ := LinearMap.id

/-- A scalar as a vector of `ztLine`. -/
noncomputable def ztOfQ (ε : ℚ) (hε : ε * ε = 1) : ℚ →ₗ[ℚ] ztLine ε hε := LinearMap.id

/-- The generator acts on `ztLine ε` by `ε`. -/
theorem ztLine_ρ_gen (ε : ℚ) (hε : ε * ε = 1) (s : ztLine ε hε) :
    ztToQ ε hε ((ztLine ε hε).ρ ztGen s) = ε * ztToQ ε hε s := by
  change ztToQ ε hε (ztLineRep ε hε ztGen s) = _
  rw [ztLineRep]
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [if_neg ztGen_ne_one]
  rfl

/-- A vector of `ztLine` is its coordinate times the vector `1`. -/
theorem ztEq_smul_ofQ_one (ε : ℚ) (hε : ε * ε = 1) (s : ztLine ε hε) :
    s = ztToQ ε hε s • ztOfQ ε hε 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]
  rfl

/-- A linear map commuting with the generator is a morphism of representations. -/
def ztMkHom {S X : FDRep ℚ (Multiplicative (ZMod 2))} (φ : S →ₗ[ℚ] X)
    (h : ∀ s, φ (S.ρ ztGen s) = X.ρ ztGen (φ s)) : S ⟶ X where
  hom := FGModuleCat.ofHom φ
  comm g := by
    rcases zt_cases g with rfl | rfl
    · rw [map_one, map_one]
      rfl
    · ext s
      exact h s

/-- Morphisms of representations agree when their linear maps do. -/
theorem ztHom_ext {X Y : FDRep ℚ (Multiplicative (ZMod 2))} {f g : X ⟶ Y}
    (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g := by
  ext : 2
  exact LinearMap.ext h

open scoped TensorProduct in
/-- Morphisms out of a tensor product agree when they agree on pure tensors. -/
theorem ztTensor_ext {X Y W : FDRep ℚ (Multiplicative (ZMod 2))} {f g : X ⊗ Y ⟶ W}
    (h : ∀ (x : X) (y : Y), f.hom.hom.hom (x ⊗ₜ y) = g.hom.hom.hom (x ⊗ₜ y)) : f = g := by
  ext : 2
  exact TensorProduct.ext' h

/-- The generator acts by an involution. -/
theorem zt_ρ_gen_gen (X : FDRep ℚ (Multiplicative (ZMod 2))) (x : X) :
    X.ρ ztGen (X.ρ ztGen x) = x := by
  rw [← Module.End.mul_apply, ← map_mul, ztGen_mul_self, map_one, Module.End.one_apply]

/-- The inclusion of the line spanned by an eigenvector `v` of eigenvalue `ε`. -/
noncomputable def ztEigIncl (X : FDRep ℚ (Multiplicative (ZMod 2))) (ε : ℚ) (hε : ε * ε = 1)
    (v : X) (hv : X.ρ ztGen v = ε • v) : ztLine ε hε ⟶ X :=
  ztMkHom (LinearMap.toSpanSingleton ℚ X v ∘ₗ ztToQ ε hε) (fun s => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ztLine_ρ_gen, LinearMap.toSpanSingleton_apply,
      LinearMap.toSpanSingleton_apply, map_smul, hv, smul_smul, _root_.mul_comm])

/-- `ztLine ε` is simple: it has dimension `1`. -/
theorem ztLine_simple (ε : ℚ) (hε : ε * ε = 1) : Simple (ztLine ε hε) where
  mono_isIso_iff_nonzero {Y} f _ := by
    have h2 : Module.finrank ℚ (ztLine ε hε) = 1 := Module.finrank_self ℚ
    constructor
    · intro _ h0
      have h1 : 𝟙 (ztLine ε hε) = 0 := by
        subst h0
        rw [← IsIso.inv_hom_id (0 : Y ⟶ ztLine ε hε), Limits.comp_zero]
      have h3 := congrArg (fun g : ztLine ε hε ⟶ ztLine ε hε => g.hom.hom.hom (ztOfQ ε hε 1)) h1
      exact one_ne_zero (α := ℚ) h3
    · intro hf
      have : Mono f.hom := (Action.forget (FGModuleCat ℚ) (Multiplicative (ZMod 2))).map_mono f
      have hinj : Function.Injective f.hom.hom.hom := injective_of_mono_fg f.hom
      obtain ⟨y, hy⟩ : ∃ y, f.hom.hom.hom y ≠ 0 := by
        by_contra! h
        exact hf (ztHom_ext fun y => (h y).trans rfl)
      have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      have hpos := (Module.finrank_pos_iff_exists_ne_zero (R := ℚ)).2 ⟨y, hy0⟩
      have hd : Module.finrank ℚ Y = Module.finrank ℚ (ztLine ε hε) := by
        refine le_antisymm hle ?_
        rw [h2]
        exact hpos
      have hbij : Function.Bijective f.hom.hom.hom :=
        ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1 hinj⟩
      have : IsIso f.hom := isIso_of_bijective_fg f.hom hbij
      exact Action.isIso_of_hom_isIso f

/-- Every simple representation of `ℤ/2` over `ℚ` is a line `ztLine ε`, `ε = ±1`. -/
theorem zt_simple_iso (X : FDRep ℚ (Multiplicative (ZMod 2))) [Simple X] :
    ∃ (ε : ℚ) (hε : ε * ε = 1), Nonempty (X ≅ ztLine ε hε) := by
  have hm : (-1 : ℚ) * -1 = 1 := by norm_num
  have hm1 : (1 : ℚ) * 1 = 1 := by norm_num
  obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
    by_contra! h
    exact id_nonzero X (ztHom_ext fun y => h y)
  by_cases hP : x + X.ρ ztGen x = 0
  · have hQ : x - X.ρ ztGen x ≠ 0 := fun hQ => hx (by
      have h2 : (2 : ℚ) • x = (x + X.ρ ztGen x) + (x - X.ρ ztGen x) := by module
      rw [hP, hQ, add_zero] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)
    have hv : X.ρ ztGen (x - X.ρ ztGen x) = (-1 : ℚ) • (x - X.ρ ztGen x) := by
      rw [map_sub, zt_ρ_gen_gen, neg_one_smul, neg_sub]
    have := ztLine_simple (-1) hm
    let f := ztEigIncl X (-1) hm _ hv
    have hf : f ≠ 0 := fun h => hQ (by
      have h3 := congrArg (fun g => g.hom.hom.hom (ztOfQ (-1) hm 1)) h
      change ztToQ (-1) hm (ztOfQ (-1) hm 1) • (x - X.ρ ztGen x) = 0 at h3
      rwa [show ztToQ (-1) hm (ztOfQ (-1) hm 1) = 1 from rfl, one_smul] at h3)
    have := isIso_of_hom_simple hf
    exact ⟨-1, hm, ⟨(asIso f).symm⟩⟩
  · have hv : X.ρ ztGen (x + X.ρ ztGen x) = (1 : ℚ) • (x + X.ρ ztGen x) := by
      rw [map_add, zt_ρ_gen_gen, one_smul, add_comm]
    have := ztLine_simple 1 hm1
    let f := ztEigIncl X 1 hm1 _ hv
    have hf : f ≠ 0 := fun h => hP (by
      have h3 := congrArg (fun g => g.hom.hom.hom (ztOfQ 1 hm1 1)) h
      change ztToQ 1 hm1 (ztOfQ 1 hm1 1) • (x + X.ρ ztGen x) = 0 at h3
      rwa [show ztToQ 1 hm1 (ztOfQ 1 hm1 1) = 1 from rfl, one_smul] at h3)
    have := isIso_of_hom_simple hf
    exact ⟨1, hm1, ⟨(asIso f).symm⟩⟩

open scoped TensorProduct in
/-- The tensor square of a line `ztLine ε` is the unit, as `ε² = 1`. -/
noncomputable def ztLineSqIso (ε : ℚ) (hε : ε * ε = 1) :
    ztLine ε hε ⊗ ztLine ε hε ≅ 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) where
  hom := ztMkHom (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (ztToQ ε hε) (ztToQ ε hε)))
    (fun z => by
      refine LinearMap.congr_fun (f := (TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂
        (ztToQ ε hε) (ztToQ ε hε))) ∘ₗ (ztLine ε hε ⊗ ztLine ε hε).ρ ztGen)
        (g := TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (ztToQ ε hε) (ztToQ ε hε)))
        (TensorProduct.ext' fun s t => ?_) z
      change ztToQ ε hε ((ztLine ε hε).ρ ztGen s) * ztToQ ε hε ((ztLine ε hε).ρ ztGen t) =
        ztToQ ε hε s * ztToQ ε hε t
      rw [ztLine_ρ_gen, ztLine_ρ_gen, mul_mul_mul_comm, hε, one_mul])
  inv := ztMkHom (LinearMap.toSpanSingleton ℚ _ (ztOfQ ε hε 1 ⊗ₜ ztOfQ ε hε 1)) (fun c => by
    change c • (ztOfQ ε hε 1 ⊗ₜ ztOfQ ε hε 1) =
      (ztLine ε hε ⊗ ztLine ε hε).ρ ztGen (c • (ztOfQ ε hε 1 ⊗ₜ ztOfQ ε hε 1))
    rw [map_smul]
    change _ = c • ((ztLine ε hε).ρ ztGen (ztOfQ ε hε 1) ⊗ₜ (ztLine ε hε).ρ ztGen (ztOfQ ε hε 1))
    have hs : (ztLine ε hε).ρ ztGen (ztOfQ ε hε 1) = ε • ztOfQ ε hε 1 := by
      change ztOfQ ε hε (ztToQ ε hε ((ztLine ε hε).ρ ztGen (ztOfQ ε hε 1))) = _
      rw [ztLine_ρ_gen]
      rfl
    rw [hs, TensorProduct.smul_tmul_smul, hε, one_smul])
  hom_inv_id := by
    refine ztTensor_ext fun s t => ?_
    change (ztToQ ε hε s * ztToQ ε hε t) • (ztOfQ ε hε 1 ⊗ₜ[ℚ] ztOfQ ε hε 1) = s ⊗ₜ[ℚ] t
    conv_rhs => rw [ztEq_smul_ofQ_one ε hε s, ztEq_smul_ofQ_one ε hε t,
      TensorProduct.smul_tmul_smul]
  inv_hom_id := ztHom_ext fun (c : ℚ) => by
    change ztToQ ε hε (c • ztOfQ ε hε 1) * ztToQ ε hε (ztOfQ ε hε 1) = c
    rw [map_smul]
    change c • (1 : ℚ) * 1 = c
    rw [smul_eq_mul, mul_one, mul_one]

/-- Instance: `Rep_ℚ(ℤ/2)` is pointed (each simple `X` is a line with `X ⊗ X ≅ 𝟙`), and its sign
representation is a simple object not `≅ 𝟙`. So pointedness does not ask the simple objects to be
`≅ 𝟙`: it is not the condition `C = Vec` on simple objects.
Catalogue: qt-def-pointed-tensor-category-2. -/
theorem isPointed_fdRep_zmodTwo_and_exists_simple_not_iso_unit :
    IsPointed (FDRep ℚ (Multiplicative (ZMod 2))) ∧
      ∃ X : FDRep ℚ (Multiplicative (ZMod 2)), Simple X ∧
        IsEmpty (X ≅ 𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))) := by
  have hm : (-1 : ℚ) * -1 = 1 := by norm_num
  refine ⟨fun X hX => ?_, ⟨ztLine (-1) hm, ztLine_simple _ _, ⟨fun e => ?_⟩⟩⟩
  · obtain ⟨ε, hε, ⟨e⟩⟩ := @zt_simple_iso X hX
    exact ⟨X, ⟨(e ⊗ᵢ e) ≪≫ ztLineSqIso ε hε⟩, ⟨(e ⊗ᵢ e) ≪≫ ztLineSqIso ε hε⟩⟩
  · have hc := congrArg (fun φ => φ.hom.hom (ztOfQ (-1) hm 1)) (e.hom.comm ztGen)
    change e.hom.hom.hom ((ztLine (-1) hm).ρ ztGen (ztOfQ (-1) hm 1)) =
      (𝟙_ (FDRep ℚ (Multiplicative (ZMod 2)))).ρ ztGen (e.hom.hom.hom (ztOfQ (-1) hm 1)) at hc
    have hs : (ztLine (-1) hm).ρ ztGen (ztOfQ (-1) hm 1) = -ztOfQ (-1) hm 1 := by
      change ztOfQ (-1) hm (ztToQ (-1) hm ((ztLine (-1) hm).ρ ztGen (ztOfQ (-1) hm 1))) = _
      rw [ztLine_ρ_gen, neg_one_mul, map_neg]
      rfl
    rw [hs, map_neg] at hc
    change -e.hom.hom.hom (ztOfQ (-1) hm 1) = e.hom.hom.hom (ztOfQ (-1) hm 1) at hc
    have h2 : (2 : ℚ) • e.hom.hom.hom (ztOfQ (-1) hm 1) = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.1 hc
    have h0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h1 := congrArg (fun g => g.hom.hom.hom (ztOfQ (-1) hm 1)) e.hom_inv_id
    change e.inv.hom.hom.hom (e.hom.hom.hom (ztOfQ (-1) hm 1)) = ztOfQ (-1) hm 1 at h1
    rw [h0, map_zero] at h1
    exact one_ne_zero (α := ℚ) h1.symm

section SignExtension

open SignGradingExample

/-- Example: graded by the sign through which `-1` acts, the rational representations of `{±1}`
are an extension, by the group `{±1}`, of the full subcategory of the representations on which
`-1` acts trivially. -/
theorem isGradedExtension_units_invariants :
    IsGradedExtension ℤˣ (fun X : Rep ℚ ℤˣ => ∀ x : X.V, X.ρ (-1) x = x) :=
  isGradedExtension_invariants

/-- In that example the base is a proper subcategory: it contains the trivial representation on
`ℚ` and not the sign representation. -/
theorem trivRep_mem_and_signRep_not_mem_invariants :
    (∀ x : trivRep.V, trivRep.ρ (-1) x = x) ∧ ¬ ∀ x : signRep.V, signRep.ρ (-1) x = x := by
  rw [← congrFun trivialComponent_signGrading trivRep,
    ← congrFun trivialComponent_signGrading signRep]
  exact ⟨trivRep_mem_trivialComponent, signRep_not_mem_trivialComponent⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasFiniteBiproducts C]

/-- Property: a subcategory of which `C` is an extension is closed under tensor products. -/
theorem isGradedExtension_tensor {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X Y : C} (hX : D X) (hY : D Y) : D (X ⊗ Y) := by
  obtain ⟨γ, rfl⟩ := h
  exact trivialComponent_tensor γ hX hY

/-- Property: a subcategory of which `C` is an extension contains the zero objects. -/
theorem isGradedExtension_of_isZero {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X : C} (hX : IsZero X) : D X := by
  obtain ⟨γ, rfl⟩ := h
  have := γ.containsZero 1
  have := γ.isClosedUnderIsomorphisms 1
  exact ObjectProperty.prop_of_isZero (γ.component 1) hX

/-- Property: a subcategory of which `C` is an extension is closed under isomorphisms. -/
theorem isGradedExtension_of_iso {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X Y : C} (e : X ≅ Y) (hX : D X) : D Y := by
  obtain ⟨γ, rfl⟩ := h
  have := γ.isClosedUnderIsomorphisms 1
  exact ObjectProperty.prop_of_iso (γ.component 1) e hX

/-- Property: a subcategory of which `C` is an extension contains the unit object. -/
theorem isGradedExtension_unit {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) : D (𝟙_ C) := by
  obtain ⟨γ, rfl⟩ := h
  exact γ.component_one_unit

/-- Property: a subcategory of which `C` is an extension is a monoidal subcategory. -/
theorem isGradedExtension_isMonoidal {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) : D.IsMonoidal where
  prop_unit := isGradedExtension_unit h
  prop_tensor _ _ hX hY := isGradedExtension_tensor h hX hY

/-- Property: a subcategory of which `C` is an extension is closed under right duals. -/
theorem isGradedExtension_rightDual {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X : C} [HasRightDual X] (hX : D X) : D Xᘁ := by
  obtain ⟨γ, rfl⟩ := h
  exact γ.toGrading.rightDual_mem hX

/-- Property: a subcategory of which `C` is an extension is closed under left duals. -/
theorem isGradedExtension_leftDual {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X : C} [HasLeftDual X] (hX : D X) : D (ᘁX) := by
  obtain ⟨γ, rfl⟩ := h
  exact γ.toGrading.leftDual_mem hX

/-- Property: a subcategory of which `C` is an extension is closed under finite direct sums. -/
theorem isGradedExtension_biproduct {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {n : ℕ} {Y : Fin n → C} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, D (Y i)) : D b.pt := by
  obtain ⟨γ, rfl⟩ := h
  exact γ.biproduct_mem 1 b hb hY

/-- Property: a subcategory of which `C` is an extension is closed under subobjects and under
quotients. -/
theorem isGradedExtension_of_mono_of_epi {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) {X Y : C} (f : X ⟶ Y) :
    (Mono f → D Y → D X) ∧ (Epi f → D X → D Y) := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨fun _ hY => γ.toGrading.of_mono f hY, fun _ hX => γ.toGrading.of_epi f hX⟩

/-- Link: a category that is an extension of `D` by `G` has a grading by `G`, in the sense of
`TensorCat.Grading`, whose component of degree `1` is tensor equivalent to the full monoidal
subcategory on `D`. -/
theorem exists_grading_of_isGradedExtension (k : Type w) [Field k] [Linear k C] {G : Type w}
    [Group G] {D : ObjectProperty C} (h : IsGradedExtension G D) :
    haveI := isGradedExtension_isMonoidal h
    ∃ γ : TensorCat.Grading G C,
      TensorCat.IsTensorEquivalent k D.FullSubcategory (γ.component 1).FullSubcategory := by
  obtain ⟨γ, rfl⟩ := h
  exact ⟨γ.toGrading,
    TensorCat.IsTensorEquivalent.refl k (γ.toGrading.component 1).FullSubcategory⟩

/-- In the setting of the source, a rigid abelian monoidal category with additive tensor
product, a subcategory of which `C` is an extension is a tensor subcategory: it contains the
unit object and is closed under tensor products, under right and left duals, and under
subobjects, quotients and extensions. -/
theorem isGradedExtension_isTensorSerreClass {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [HasFiniteBiproducts C] [RightRigidCategory C]
    [LeftRigidCategory C] {G : Type w} [Group G] {D : ObjectProperty C}
    (h : IsGradedExtension G D) : D.IsTensorSerreClass := by
  obtain ⟨γ, rfl⟩ := h
  exact γ.isTensorSerreClass_component_one

/-- Non-example: the rational representations of `{±1}` are not an extension, by any group, of the
subcategory of the representations on which `-1` acts by `-1`: the tensor square of the sign
representation, a nonzero object, does not lie in it. -/
theorem not_isGradedExtension_signComp_neg_one (G : Type w) [Group G] :
    ¬ IsGradedExtension G (signGrading.component (-1)) := by
  intro h
  have h1 : signGrading.component (-1) (signRep ⊗ signRep) :=
    isGradedExtension_tensor h signRep_mem_component_neg_one signRep_mem_component_neg_one
  have h2 : signGrading.component ((-1) * (-1)) (signRep ⊗ signRep) :=
    signGrading.tensor_mem signRep_mem_component_neg_one signRep_mem_component_neg_one
  have h3 : 𝟙 (signRep ⊗ signRep) = 0 :=
    signGrading.hom_eq_zero (by decide) h1 h2 (𝟙 _)
  have h4 : IsZero (signRep ⊗ signRep) := (IsZero.iff_id_eq_zero _).2 h3
  have h5 : Subsingleton (signRep ⊗ signRep).V := (Rep.isZero_iff (M := _)).1 h4
  have h6 : ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) : TensorProduct ℚ ℚ ℚ) = 0 := h5.elim _ _
  have h7 := congrArg (TensorProduct.lid ℚ ℚ) h6
  simp at h7

end SignExtension

section FaithfulExample

open SignGradingExample

/-- Example: the grading of the rational representations of the group `{±1}` by the eigenvalue of
`-1` is faithful, a grading by a group of two elements with both components nonzero. -/
theorem isFaithful_signGrading : Nontrivial ℤˣ ∧ signGrading.IsFaithful :=
  ⟨⟨⟨1, -1, by decide⟩⟩, signGrading_isFaithful⟩

/-- Non-example on the same category and the same group: the grading with `C_{-1} = 0` is not
faithful, although each of its components is nonempty. -/
theorem not_isFaithful_unitGrading :
    ¬ unitGrading.IsFaithful ∧ ∀ u, ∃ X : Rep ℚ ℤˣ, unitGrading.component u X :=
  ⟨not_unitGrading_isFaithful, fun u =>
    let ⟨X, _, hX⟩ := (unitGrading.containsZero u).exists_zero; ⟨X, hX⟩⟩

end FaithfulExample

section GreatestSubcategory

open ObjectProperty

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

variable {k : Type} [Field k] {G : Type} [Group G]

/-- The source's second description, one half: in a category of finite-dimensional
representations, `K^co` contains every tensor Serre subcategory `R` with `R_ad ⊆ K`. -/
theorem le_commutator_of_adjoint_le {K R : ObjectProperty (Action (FGModuleCat k) G)}
    (hR : R.IsTensorSerreClass) (h : R.adjoint ≤ K) : R ≤ K.commutator := by
  have := hR
  have := commutator_isTensorSerreClass K
  exact RepSeries.le_of_forall_simple fun X hX hRX =>
    commutator_simple hX (h _ (adjoint_tensor_rightDual hX hRX))

/-- Every tensor Serre subcategory of finite-dimensional representations contains those on
which the whole group acts trivially: these are built from copies of the unit object. -/
theorem trivialOn_top_le [CharZero k] [Finite G]
    {Q : ObjectProperty (Action (FGModuleCat k) G)} (hQ : Q.IsTensorSerreClass) :
    RepSeries.trivialOn (⊤ : Subgroup G) ≤ Q := by
  have := hQ
  have := RepSeries.trivialOn_isSerreClass (k := k) (⊤ : Subgroup G)
  refine RepSeries.le_of_forall_simple fun X hX hP => ?_
  obtain ⟨m, ⟨e⟩⟩ :=
    RepSeries.exists_iso_biproduct_unit_of_forall_ρ_eq_id X fun g => hP g trivial
  obtain ⟨e'⟩ := RepSeries.nonempty_iso_unit_of_simple_of_iso_biproduct e
  exact Q.prop_of_iso e'.symm Q.prop_unit

/-- The representations on which a subgroup acts trivially form a tensor Serre subcategory. -/
theorem repSeries_trivialOn_isTensorSerreClass [CharZero k] [Finite G] (N : Subgroup G) :
    (RepSeries.trivialOn (k := k) N).IsTensorSerreClass :=
  { RepSeries.trivialOn_isSerreClass N, RepSeries.trivialOn_isMonoidal N with
    prop_rightDual := RepSeries.trivialOn_rightDual
    prop_leftDual := RepSeries.trivialOn_leftDual }

end GreatestSubcategory

section CyclicFour

open ObjectProperty

attribute [local instance] BraidedCategory.rigidCategoryOfRightRigidCategory

/-- The rational representations of the cyclic group of order four. -/
abbrev RepC4 : Type 1 := Action (FGModuleCat ℚ) (Multiplicative (ZMod 4))

/-- The subgroup generated by the square of a generator. -/
abbrev squares : Subgroup (Multiplicative (ZMod 4)) :=
  Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4))

/-- On a simple representation on which the squares act trivially, every element acts
trivially on `X ⊗ Xᘁ`. -/
theorem trivialOn_top_tensor_rightDual (X : RepC4) [Simple X]
    (hX : RepSeries.trivialOn squares X) : RepSeries.trivialOn ⊤ (X ⊗ Xᘁ) := fun g _ =>
  RepSeries.tensor_rightDual_ρ_eq_id_of_simple X g (fun u => mul_comm u g)
    (hX _ (RepSeries.mul_self_mem_zpowers_ofAdd_two g))

/-- If the whole group acts trivially on `X ⊗ Xᘁ`, the squares act trivially on `X`: each
element then acts on `X` by a rational scalar, whose fourth power is `1`. -/
theorem trivialOn_squares_of_tensor_rightDual (X : RepC4)
    (hX : RepSeries.trivialOn ⊤ (X ⊗ Xᘁ)) : RepSeries.trivialOn squares X := by
  intro n hn
  have hsq : ∀ n : Multiplicative (ZMod 4),
      n * n = 1 → ∃ g : Multiplicative (ZMod 4), g * g = n := by decide
  obtain ⟨g, rfl⟩ := hsq n (RepSeries.mul_self_eq_one_of_mem_zpowers_ofAdd_two hn)
  obtain ⟨c, hc⟩ := RepSeries.exists_smul_ρ_eq_of_tensor_rightDual_ρ_eq_id X g (hX g trivial)
  apply FGModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  have h2 : ∀ y, (c * c) • (X.ρ (g * g)).hom.hom y = y := fun y => by
    rw [map_mul]
    change (c * c) • (X.ρ g).hom.hom ((X.ρ g).hom.hom y) = y
    rw [mul_smul, hc, hc]
  have h4 : (c * c) • x = (X.ρ (g * g)).hom.hom x := by
    conv_lhs => rw [← h2 x]
    have h := h2 ((X.ρ (g * g)).hom.hom x)
    have hinv : (X.ρ (g * g)).hom.hom ((X.ρ (g * g)).hom.hom x) = x := by
      have h1 : g * g * (g * g) = 1 :=
        (by decide : ∀ g : Multiplicative (ZMod 4), g * g * (g * g) = 1) g
      have h3 := congrArg (fun φ : X.V ⟶ X.V => φ.hom.hom x)
        (((map_mul X.ρ _ _).symm.trans (congrArg X.ρ h1)).trans (map_one X.ρ))
      exact h3
    rw [hinv] at h
    rw [h2, h]
  change (X.ρ (g * g)).hom.hom x = x
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have h5 : (c * c * (c * c)) • x = x := by rw [mul_smul, h4, h2]
  have h6 : c * c * (c * c) = 1 := smul_left_injective ℚ hx (h5.trans (one_smul ℚ x).symm)
  have h7 : c * c = 1 := by nlinarith [mul_self_nonneg c]
  rw [← h4, h7, one_smul]

/-- A computed commutator: in the rational representations of the cyclic group of order four,
the commutator of the representations with trivial action consists of those on which the square
of a generator acts trivially. -/
theorem commutator_trivialOn_top :
    (RepSeries.trivialOn ⊤ : ObjectProperty RepC4).commutator = RepSeries.trivialOn squares := by
  refine le_antisymm (tensorSerreClosure_le (repSeries_trivialOn_isTensorSerreClass _)
    fun X hX => trivialOn_squares_of_tensor_rightDual X hX.2) ?_
  have := commutator_isTensorSerreClass (RepSeries.trivialOn ⊤ : ObjectProperty RepC4)
  have := RepSeries.trivialOn_isSerreClass (k := ℚ) squares
  exact RepSeries.le_of_forall_simple fun X hX hP =>
    commutator_simple hX (trivialOn_top_tensor_rightDual X hP)

/-- In this example `(K^co)_ad ⊆ K`; with `le_commutator_of_adjoint_le`, `K^co` is the greatest
tensor Serre subcategory whose adjoint subcategory lies in `K`. -/
theorem adjoint_commutator_trivialOn_top_le :
    (RepSeries.trivialOn ⊤ : ObjectProperty RepC4).commutator.adjoint ≤ RepSeries.trivialOn ⊤ :=
  adjoint_le_of (repSeries_trivialOn_isTensorSerreClass _) fun X hX hP => by
    have := hX
    rw [commutator_trivialOn_top] at hP
    exact trivialOn_top_tensor_rightDual X hP

/-- That commutator is a proper subcategory: it misses the plane of quarter turns. -/
theorem quarterTurnRep_not_mem_commutator :
    ¬ (RepSeries.trivialOn ⊤ : ObjectProperty RepC4).commutator RepSeries.quarterTurnRep := by
  rw [commutator_trivialOn_top]
  exact RepSeries.not_trivialOn_zpowers_quarterTurnRep

/-- The adjoint subcategory of these representations: the squares act trivially on it. -/
theorem adjoint_top_le :
    (⊤ : ObjectProperty RepC4).adjoint ≤ RepSeries.trivialOn squares :=
  adjoint_le_of (repSeries_trivialOn_isTensorSerreClass _) fun X hX _ n hn => by
    have := hX
    exact RepSeries.tensor_rightDual_ρ_eq_id_of_simple X n (fun u => mul_comm u n)
      (by rw [RepSeries.mul_self_eq_one_of_mem_zpowers_ofAdd_two hn, map_one]; rfl)

/-- The adjoint subcategory lies strictly between: it contains a representation with nontrivial
action, the tensor product of the plane of quarter turns with its dual, and not the plane
itself. -/
theorem adjoint_top_proper :
    ¬ (⊤ : ObjectProperty RepC4).adjoint ≤ RepSeries.trivialOn ⊤ ∧
      ¬ (⊤ : ObjectProperty RepC4).adjoint RepSeries.quarterTurnRep :=
  ⟨fun h => RepSeries.quarterTurnRep_tensor_rightDual_ρ_ne_id
      (h _ (adjoint_tensor_rightDual RepSeries.simple_quarterTurnRep trivial)
        (Multiplicative.ofAdd 1) trivial),
    fun h => RepSeries.not_trivialOn_zpowers_quarterTurnRep (adjoint_top_le _ h)⟩

/-- The adjoint subcategory of the adjoint subcategory consists of the representations with
trivial action, the trivial tensor subcategory. -/
theorem adjoint_adjoint_top :
    (⊤ : ObjectProperty RepC4).adjoint.adjoint = RepSeries.trivialOn ⊤ :=
  le_antisymm
    (adjoint_le_of (repSeries_trivialOn_isTensorSerreClass _) fun X hX hX1 => by
      have := hX
      exact trivialOn_top_tensor_rightDual X (adjoint_top_le X hX1))
    (trivialOn_top_le (adjoint_isTensorSerreClass _))

end CyclicFour

end CategoryTheory.GradingSanity
