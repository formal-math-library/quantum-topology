import Canon.Algebra.Homology.DerivedCategory.Perfect
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.TorsionFree

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace PerfectSanity

/-- `M` in every degree, with zero differentials. -/
noncomputable def constZero {R : Type u} [Ring R] (M : ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := M
  d _ _ := 0

/-- `ℤ/2` is not a flat `ℤ`-module: multiplication by `2` kills `1`. -/
private lemma zmod_two_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro h
  have hr : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.2 two_ne_zero)
  have h2 : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by
    decide
  exact absurd (hr h2) (by decide)

/-- Multiplication by the ideal `𝟙 + 𝟙 : 𝟙_ C ⟶ 𝟙_ C` is a monomorphism iff `𝟙 + 𝟙` is. -/
private lemma mono_idealMul_two_iff {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] [MonoidalPreadditive C] (K : CochainComplex C ℤ) (n : ℤ) :
    Mono (CochainComplex.idealMul (𝟙 (𝟙_ C) + 𝟙 (𝟙_ C)) K n) ↔ Mono (𝟙 (K.X n) + 𝟙 (K.X n)) := by
  have e : CochainComplex.idealMul (𝟙 (𝟙_ C) + 𝟙 (𝟙_ C)) K n =
      (λ_ (K.X n)).hom ≫ (𝟙 _ + 𝟙 _) := by
    rw [CochainComplex.idealMul, MonoidalPreadditive.add_whiskerRight, id_whiskerRight,
      Preadditive.add_comp, Category.id_comp, Preadditive.comp_add, Category.comp_id]
  rw [e]
  constructor
  · intro hg
    have hm := mono_comp (λ_ (K.X n)).inv ((λ_ (K.X n)).hom ≫ (𝟙 (K.X n) + 𝟙 (K.X n)))
    rwa [Iso.inv_hom_id_assoc] at hm
  · intro _
    exact mono_comp _ _

/-- `a ≫ -(b ≫ c) = (-(a ≫ b)) ≫ c` in a preadditive category. -/
private lemma comp_neg_comp {D : Type*} [Category D] [Preadditive D] {W X Y Z : D} (a : W ⟶ X)
    (b : X ⟶ Y) (c : Y ⟶ Z) : a ≫ (-(b ≫ c)) = (-(a ≫ b)) ≫ c := by
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc]

/-- `ℤ/4` in every degree, with differential `x ↦ 2x`: acyclic, since the kernel and the image
of multiplication by `2` on `ℤ/4` are both `{0, 2}`. -/
noncomputable def zmodFourTwo : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ZMod 4)
  d i j := if i + 1 = j then 𝟙 _ + 𝟙 _ else 0
  shape i j h := if_neg h
  d_comp_d' i j k hij hjk := by
    rw [if_pos (show i + 1 = j from hij), if_pos (show j + 1 = k from hjk)]
    ext x
    change (x + x) + (x + x) = 0
    revert x
    decide

/-- The identity of `ℤ/4`, as a morphism between two terms of `zmodFourTwo`. -/
noncomputable def zmodFourTwoId (i j : ℤ) : zmodFourTwo.X i ⟶ zmodFourTwo.X j :=
  𝟙 (ModuleCat.of ℤ (ZMod 4))

private lemma zmodFourTwo_d {i j : ℤ} (h : i + 1 = j) :
    zmodFourTwo.d i j = (𝟙 (zmodFourTwo.X i) + 𝟙 (zmodFourTwo.X i)) ≫ zmodFourTwoId i j := by
  have e : zmodFourTwo.d i j = 𝟙 (ModuleCat.of ℤ (ZMod 4)) + 𝟙 (ModuleCat.of ℤ (ZMod 4)) :=
    if_pos h
  ext x
  change (zmodFourTwo.d i j).hom x = x + x
  rw [e]
  rfl

private lemma zmodFourTwo_acyclic : zmodFourTwo.Acyclic := by
  intro n
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro (x : ZMod 4) hx
  change (zmodFourTwo.d n (n + 1)).hom x = 0 at hx
  rw [zmodFourTwo_d rfl] at hx
  change x + x = 0 at hx
  refine ⟨(if x = 0 then 0 else 1 : ZMod 4), ?_⟩
  change (zmodFourTwo.d (n - 1) n).hom _ = x
  rw [zmodFourTwo_d (by omega)]
  change (if x = 0 then 0 else 1 : ZMod 4) + (if x = 0 then 0 else 1) = x
  revert x hx
  decide

/-- `ℤ/2` in degree `0` over `ℤ`. -/
noncomputable abbrev singleZModTwo : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ) 0).obj
    (ModuleCat.of ℤ (ZMod 2))

/-- `𝟙 + 𝟙` vanishes on every term of `ℤ/2` in degree `0`. -/
private lemma singleZModTwo_two (p : ℤ) :
    𝟙 (singleZModTwo.X p) + 𝟙 (singleZModTwo.X p) = 0 := by
  by_cases hp : p = 0
  · subst hp
    rw [HomologicalComplex.single_obj_X_self]
    ext x
    change x + x = 0
    revert x
    decide
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp).eq_of_src _ _

instance : HomologicalComplex.HasTensor singleZModTwo zmodFourTwo := fun _ => inferInstance

/-- `a ⊗ b ↦ a · (b mod 2)`, from `ℤ/2 ⊗ ℤ/4` to `ℤ/2`. -/
noncomputable def zmodTensorLift : TensorProduct ℤ (ZMod 2) (ZMod 4) →ₗ[ℤ] ZMod 2 :=
  TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₂
    (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap)

section Triangle

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {S : ShortComplex (CochainComplex C ℤ)} (hS : S.ShortExact)

/-- The triangle `C[-1] ⟶ A ⟶ B ⟶ C` of a short exact sequence is distinguished. -/
theorem invRotateTriangleOfSES_distinguished :
    DerivedCategory.invRotateTriangleOfSES hS ∈ distTriang (DerivedCategory C) :=
  inv_rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hS)

/-- Its second map is `u : A ⟶ B` and its third is `v : B ⟶ C` (followed by `C ≅ C[-1][1]`). -/
theorem invRotateTriangleOfSES_mor₂_mor₃ :
    (DerivedCategory.invRotateTriangleOfSES hS).mor₂ = DerivedCategory.Q.map S.f ∧
      (DerivedCategory.invRotateTriangleOfSES hS).mor₃ = DerivedCategory.Q.map S.g ≫
        (shiftEquiv (DerivedCategory C) (1 : ℤ)).counitIso.inv.app _ :=
  ⟨rfl, rfl⟩

/-- Its first map `w` satisfies `w ∘ q[-1] = p[-1]`, with `q : C(u) ⟶ C` the quasi-isomorphism and
`p = -(mappingCone.triangle u).mor₃ : C(u) ⟶ A[1]` the plain projection `(a, b) ↦ a`. -/
theorem shift_q_comp_invRotateTriangleOfSES_mor₁ :
    (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex S))⟦(-1 : ℤ)⟧' ≫
        (DerivedCategory.invRotateTriangleOfSES hS).mor₁ =
      (DerivedCategory.Q.map (-(CochainComplex.mappingCone.triangle S.f).mor₃) ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦(-1 : ℤ)⟧' ≫
        (shiftEquiv (DerivedCategory C) (1 : ℤ)).unitIso.inv.app _ := by
  have h := DerivedCategory.descShortComplex_triangleOfSESδ hS
  have e : (DerivedCategory.invRotateTriangleOfSES hS).mor₁ =
      -((DerivedCategory.triangleOfSESδ hS)⟦(-1 : ℤ)⟧' ≫
        (shiftEquiv (DerivedCategory C) (1 : ℤ)).unitIso.inv.app _) := rfl
  have h1 : (DerivedCategory.Q.map (CochainComplex.mappingCone.descShortComplex S))⟦(-1 : ℤ)⟧' ≫
      (DerivedCategory.triangleOfSESδ hS)⟦(-1 : ℤ)⟧' =
        (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle S.f).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦(-1 : ℤ)⟧' := by
    rw [← Functor.map_comp]
    exact congrArg (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map h
  have h2 : (DerivedCategory.Q.map (-(CochainComplex.mappingCone.triangle S.f).mor₃) ≫
      (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦(-1 : ℤ)⟧' =
        -((DerivedCategory.Q.map (CochainComplex.mappingCone.triangle S.f).mor₃ ≫
          (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app S.X₁)⟦(-1 : ℤ)⟧') := by
    rw [Functor.map_neg]
    exact (congrArg (shiftFunctor (DerivedCategory C) (-1 : ℤ)).map
      (Preadditive.neg_comp _ _)).trans (Functor.map_neg _)
  rw [e, h2, ← h1]
  exact comp_neg_comp _ _ _

end Triangle

section KFlat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [MonoidalCategory C]
  [MonoidalPreadditive C]
  [∀ X₂ : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X₂)]

/-- The unit complex (`𝟙_ C` in degree `0`) is K-flat: `Tot(𝟙 ⊗ L) ≅ L`. -/
theorem tensorUnit_isKFlat :
    CochainComplex.IsKFlat (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) := by
  intro L _ hL n
  exact (hL n).of_iso (HomologicalComplex.leftUnitor L).symm

/-- The unit complex is strongly K-flat: its terms `𝟙_ C` and `0` are flat. -/
theorem tensorUnit_isStronglyKFlat :
    CochainComplex.IsStronglyKFlat (HomologicalComplex.tensorUnit C (ComplexShape.up ℤ)) := by
  refine ⟨tensorUnit_isKFlat, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    rw [HomologicalComplex.tensorUnit, HomologicalComplex.single_obj_X_self]
    refine ⟨fun {X Y} f _ => ?_⟩
    change Mono (𝟙_ C ◁ f)
    rw [id_whiskerLeft]
    infer_instance
  · have hZ := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙_ C) n hn
    refine ⟨fun {X Y} f _ => ⟨fun g h _ => ?_⟩⟩
    have hT :
        IsZero (((HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj (𝟙_ C)).X n ⊗ X) := by
      rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hZ.eq_of_src (𝟙 _) 0,
        MonoidalPreadditive.zero_whiskerRight]
    exact hT.eq_of_tgt g h

/-- In `ModuleCat R`, tensoring with `M` preserves monomorphisms iff `M` is a flat `R`-module
(the flatness of `IsStronglyKFlat` agrees with Mathlib's `Module.Flat`). -/
theorem tensorLeft_preservesMonomorphisms_iff_flat {R : Type u} [CommRing R]
    (M : ModuleCat.{u} R) : (tensorLeft M).PreservesMonomorphisms ↔ Module.Flat R M := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  constructor
  · intro _ N N' _ _ _ _ f hf
    have : Mono (ModuleCat.ofHom f : ModuleCat.of R N ⟶ ModuleCat.of R N') :=
      (ModuleCat.mono_iff_injective _).2 hf
    exact (ModuleCat.mono_iff_injective _).1 ((tensorLeft M).map_mono (ModuleCat.ofHom f))
  · intro h
    refine ⟨fun {X Y} f hf => ?_⟩
    rw [ModuleCat.mono_iff_injective] at hf ⊢
    exact h f.hom hf

/-- `ℤ/2` in degree `0` is not strongly K-flat over `ℤ`: its degree-`0` term is not flat. -/
theorem single_zmod_two_not_isStronglyKFlat :
    ¬ CochainComplex.IsStronglyKFlat ((HomologicalComplex.single (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rintro ⟨-, h⟩
  have h0 := h 0
  rw [HomologicalComplex.single_obj_X_self] at h0
  exact zmod_two_not_flat ((tensorLeft_preservesMonomorphisms_iff_flat _).1 h0)

/-- `ℤ/2` in degree `0` is not K-flat over `ℤ`: tensoring it with the acyclic complex
`⋯ --2--> ℤ/4 --2--> ℤ/4 --2--> ⋯` gives `ℤ/2 ⊗ ℤ/4 ≅ ℤ/2` in every degree with zero
differentials, which is not acyclic. -/
theorem single_zmod_two_not_isKFlat :
    ¬ CochainComplex.IsKFlat ((HomologicalComplex.single (ModuleCat.{0} ℤ)
      (ComplexShape.up ℤ) 0).obj (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  have hT := h zmodFourTwo zmodFourTwo_acyclic
  set T := HomologicalComplex.tensorObj singleZModTwo zmodFourTwo
  have hd : ∀ i j, T.d i j = 0 := by
    intro i j
    refine HomologicalComplex.mapBifunctor.hom_ext (fun p q hpq => ?_)
    rw [comp_zero, HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
      HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂]
    have h₁ : HomologicalComplex.mapBifunctor.d₁ singleZModTwo zmodFourTwo (curriedTensor _)
        (ComplexShape.up ℤ) p q j = 0 := by
      by_cases h₁ : (ComplexShape.up ℤ).Rel p ((ComplexShape.up ℤ).next p)
      · by_cases h₂ : ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
            ((ComplexShape.up ℤ).next p, q) = j
        · rw [HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ h₁ _ _ h₂,
            HomologicalComplex.single_obj_d, Functor.map_zero, NatTrans.app_zero, zero_comp,
            smul_zero]
        · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero' _ _ _ _ h₁ _ _ h₂]
      · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ h₁]
    have h₂ : HomologicalComplex.mapBifunctor.d₂ singleZModTwo zmodFourTwo (curriedTensor _)
        (ComplexShape.up ℤ) p q j = 0 := by
      by_cases h₁ : (ComplexShape.up ℤ).Rel q ((ComplexShape.up ℤ).next q)
      · have h₀ : ((curriedTensor (ModuleCat ℤ)).obj (singleZModTwo.X p)).map
            (𝟙 (zmodFourTwo.X q) + 𝟙 (zmodFourTwo.X q)) = 0 := by
          change singleZModTwo.X p ◁ (𝟙 (zmodFourTwo.X q) + 𝟙 (zmodFourTwo.X q)) = 0
          rw [MonoidalPreadditive.whiskerLeft_add, whiskerLeft_id, ← id_whiskerRight,
            ← MonoidalPreadditive.add_whiskerRight, singleZModTwo_two,
            MonoidalPreadditive.zero_whiskerRight]
        rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ h₁, zmodFourTwo_d h₁,
          Functor.map_comp, h₀, zero_comp, zero_comp, smul_zero]
      · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ h₁]
    rw [h₁, h₂, add_zero]
  have hZ : IsZero (T.X 0) :=
    ((HomologicalComplex.exactAt_iff' T (-1) 0 1 (by simp) (by simp)).1 (hT 0)).isZero_X₂
      (hd _ _) (hd _ _)
  have e := HomologicalComplex.ι_mapBifunctorDesc (K₁ := singleZModTwo) (K₂ := zmodFourTwo)
    (F := curriedTensor _) (c := ComplexShape.up ℤ) (j := 0) (A := ModuleCat.of ℤ (ZMod 2))
    (fun p _ _ => if hp : p = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ZMod 2)) p
        hp).hom ▷ _ ≫ (ModuleCat.ofHom zmodTensorLift :
          MonoidalCategory.tensorObj (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 4)) ⟶ _)
      else 0) 0 0 (by simp)
  rw [dif_pos rfl, hZ.eq_of_src (HomologicalComplex.mapBifunctorDesc _) 0, comp_zero] at e
  have e' := congrArg (fun f => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    (ModuleCat.of ℤ (ZMod 2)) 0 rfl).inv ▷ zmodFourTwo.X 0 ≫ f) e
  have e'' := congrArg (fun f => f.hom (TensorProduct.tmul ℤ (1 : ZMod 2) (1 : ZMod 4))) e'
  change 0 = zmodTensorLift (TensorProduct.tmul ℤ (1 : ZMod 2) (1 : ZMod 4)) at e''
  have hv : zmodTensorLift (TensorProduct.tmul ℤ (1 : ZMod 2) (1 : ZMod 4)) = 1 := by
    unfold zmodTensorLift
    erw [TensorProduct.lift.tmul]
    simp only [RingHom.toAddMonoidHom_eq_coe, LinearMap.compl₂_apply,
      AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.coe_coe, ZMod.castHom_apply, Nat.reduceDvd,
      ZMod.cast_one, LinearMap.mul_apply_apply, mul_one]
  exact zero_ne_one (e''.trans hv)

end KFlat

section Perfect

/-- `R` in degree `0` is a perfect complex of `R`-modules. -/
theorem single_self_isPerfect (R : Type u) [Ring R] :
    CochainComplex.IsPerfect
      ((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R)) := by
  refine ⟨⟨0, 0, inferInstance, inferInstance⟩, fun r => ?_⟩
  by_cases hr : r = 0
  · subst hr
    rw [HomologicalComplex.single_obj_X_self]
    exact ⟨inferInstance, inferInstance⟩
  · have : Subsingleton (((HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.up ℤ) 0).obj
        (ModuleCat.of R R)).X r) :=
      ModuleCat.subsingleton_of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hr)
    exact ⟨inferInstance, inferInstance⟩

/-- The zero complex is perfect: it is bounded (in `[0, 0]`) and its terms, being zero, are
finitely generated and projective. -/
theorem zero_isPerfect (R : Type u) [Ring R] :
    CochainComplex.IsPerfect (HomologicalComplex.zero : CochainComplex (ModuleCat.{u} R) ℤ) := by
  refine ⟨⟨0, 0, ⟨fun _ _ => isZero_zero _⟩, ⟨fun _ _ => isZero_zero _⟩⟩, fun r => ?_⟩
  have : Subsingleton ((HomologicalComplex.zero : CochainComplex (ModuleCat.{u} R) ℤ).X r) :=
    ModuleCat.subsingleton_of_isZero (isZero_zero _)
  exact ⟨inferInstance, inferInstance⟩

/-- `ℤ/2` in degree `0` is not a perfect complex of `ℤ`-modules (`ℤ/2` is not projective). -/
theorem single_zmod_two_not_isPerfect :
    ¬ CochainComplex.IsPerfect ((HomologicalComplex.single (ModuleCat.{0} ℤ) (ComplexShape.up ℤ)
      0).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rintro ⟨-, h⟩
  obtain ⟨-, hp⟩ := h 0
  rw [HomologicalComplex.single_obj_X_self] at hp
  exact zmod_two_not_flat (@Module.Flat.of_projective ℤ (ZMod 2) _ _ _ hp)

/-- `ℤ` in every degree (zero differentials) is not perfect: it is not bounded. -/
theorem constZero_int_not_isPerfect :
    ¬ CochainComplex.IsPerfect (constZero (ModuleCat.of ℤ ℤ)) := by
  rintro ⟨⟨a, b, -, hb⟩, -⟩
  have hz := (constZero (ModuleCat.of ℤ ℤ)).isZero_of_isStrictlyLE b (b + 1)
  have h01 : (0 : ℤ) = 1 := @Subsingleton.elim ℤ (ModuleCat.subsingleton_of_isZero hz) 0 1
  exact absurd h01 (by decide)

end Perfect

section TorsionFree

/-- For the unit ideal `𝟙 : 𝟙_ C ⟶ 𝟙_ C` (`I = O_T`) every complex is `I`-torsion-free. -/
theorem isIdealTorsionFree_id {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasZeroMorphisms C] (K : CochainComplex C ℤ) : K.IsIdealTorsionFree (𝟙 (𝟙_ C)) := by
  intro n
  rw [CochainComplex.idealMul, id_whiskerRight, Category.id_comp]
  infer_instance

/-- `ℤ` in every degree is `2ℤ`-torsion-free (`x ↦ 2x` is injective on `ℤ`). -/
theorem constZero_int_isIdealTorsionFree :
    CochainComplex.IsIdealTorsionFree (𝟙 (𝟙_ _) + 𝟙 (𝟙_ _)) (constZero (ModuleCat.of ℤ ℤ)) := by
  intro n
  rw [mono_idealMul_two_iff, ModuleCat.mono_iff_injective]
  intro (x : ℤ) (y : ℤ) hxy
  have h : x + x = y + y := hxy
  show x = y
  omega

/-- `ℤ/2` in every degree is not `2ℤ`-torsion-free (`x ↦ 2x` is zero on `ℤ/2`). -/
theorem constZero_zmod_two_not_isIdealTorsionFree :
    ¬ CochainComplex.IsIdealTorsionFree (𝟙 (𝟙_ _) + 𝟙 (𝟙_ _))
      (constZero (ModuleCat.of ℤ (ZMod 2))) := by
  intro h
  have h0 := (mono_idealMul_two_iff _ 0).1 (h 0)
  rw [ModuleCat.mono_iff_injective] at h0
  have h10 : (1 : ZMod 2) = 0 :=
    @h0 (1 : ZMod 2) (0 : ZMod 2) (show (1 : ZMod 2) + 1 = 0 + 0 by decide)
  exact absurd h10 (by decide)

end TorsionFree

end PerfectSanity
