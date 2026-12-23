import Canon.AlgebraicGeometry.Perverse.Gluing
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Topology.Sheaves.SheafCondition.Sites

universe w v₁ v₂ u₁ u₂ u

open CategoryTheory Limits TopologicalSpace

namespace PerverseGluingSanity

section Zero

variable {A : Type*} [Category.{w} A] [HasZeroMorphisms A]

/-- Zero morphisms of sheaves, transported from presheaves along the fully faithful forgetful
functor. -/
noncomputable abbrev sheafHasZeroMorphisms [HasZeroObject A] (Y : TopCat.{w}) :
    HasZeroMorphisms (Y.Sheaf A) :=
  (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) A).hasZeroMorphisms

/-- On an empty space every sheaf has zero sections. -/
theorem isZero_sheaf_obj_of_isEmpty {Y : TopCat.{w}} [IsEmpty Y] (G : Y.Sheaf A)
    (V : (Opens Y)ᵒᵖ) : IsZero (G.obj.obj V) :=
  (G.isTerminalOfEqEmpty (U := V.unop) (Opens.ext
    ((Set.eq_empty_iff_forall_notMem.2 fun x => isEmptyElim x).trans Opens.coe_bot.symm))).isZero

/-- On an empty space every sheaf is zero. -/
theorem isZero_sheaf_of_isEmpty {Y : TopCat.{w}} [IsEmpty Y] (G : Y.Sheaf A) : IsZero G :=
  IsZero.of_full_of_faithful_of_isZero (TopCat.Sheaf.forget A Y) G
    (Functor.isZero _ fun V => isZero_sheaf_obj_of_isEmpty G V)

/-- A sheaf whose endomorphisms inject into a subsingleton is zero. -/
theorem isZero_of_equiv [HasZeroObject A] {Y : TopCat.{w}} (Z : Y.Sheaf A) {T : Type*}
    (e : (Z ⟶ Z) ≃ T) (h : ∀ a b : T, a = b) : IsZero Z := by
  let _inst := sheafHasZeroMorphisms (A := A) Y
  rw [IsZero.iff_id_eq_zero]
  exact e.injective (h _ _)

end Zero

/-- The complement of the whole space is empty. -/
theorem isEmpty_closedComplement_top (X : TopCat.{w}) : IsEmpty (⊤ : Opens X).closedComplement :=
  ⟨fun x => absurd (Opens.mem_top (x.1 : X)) x.2⟩

/-- The empty open subset is empty. -/
theorem isEmpty_bot (X : TopCat.{w}) : IsEmpty ((Opens.toTopCat X).obj (⊥ : Opens X)) :=
  ⟨fun x => Opens.mem_bot.1 x.2⟩

section Gluing

variable {A : Type*} [Category.{w} A] {FA : A → A → Type*} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] [HasColimits A]
  [HasLimits A] [PreservesLimits (CategoryTheory.forget A)]
  [PreservesFilteredColimits (CategoryTheory.forget A)]
  [(CategoryTheory.forget A).ReflectsIsomorphisms] [HasZeroMorphisms A] [HasZeroObject A]

omit [HasZeroObject A] in
/-- (BBD 1.4.1) `j^*i_* = 0`: restricting to `U` a sheaf pushed forward from `F = X ∖ U` gives
zero. -/
theorem isZero_jUpperStar_iLowerStar {X : TopCat.{w}} (U : Opens X)
    (G : U.closedComplement.Sheaf A) :
    IsZero ((TopCat.Sheaf.pullback A U.inclusion').obj
      ((TopCat.Sheaf.pushforward A U.closedComplementι).obj G)) := by
  refine IsZero.of_iso ?_ ((U.isOpenEmbedding.sheafPullbackIso A).app _)
  refine IsZero.of_full_of_faithful_of_isZero (TopCat.Sheaf.forget A _) _
    (Functor.isZero _ fun V => ?_)
  have h : (Opens.map U.closedComplementι).obj (U.isOpenEmbedding.functor.obj V.unop) = ⊥ := by
    ext x
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨y, hyU⟩, -, hy⟩
    exact x.2 ((show y = x.1 from hy) ▸ hyU)
  exact (G.isTerminalOfEqEmpty h).isZero

/-- (BBD 1.4.1) `i^*j_! = 0`, by adjunction from `j^*i_* = 0`. -/
theorem isZero_iUpperStar_jLowerShriek {X : TopCat.{w}} (U : Opens X)
    [(TopCat.Sheaf.pullback A U.inclusion').IsRightAdjoint]
    (K : ((Opens.toTopCat X).obj U).Sheaf A) :
    IsZero ((TopCat.Sheaf.pullback A U.closedComplementι).obj ((U.jLowerShriek A).obj K)) :=
  isZero_of_equiv _
    (((TopCat.Sheaf.pullbackPushforwardAdjunction A U.closedComplementι).homEquiv _ _).trans
      ((Adjunction.ofIsRightAdjoint (TopCat.Sheaf.pullback A U.inclusion')).homEquiv _ _))
    fun a b => (isZero_jUpperStar_iLowerStar U _).eq_of_tgt a b

include FA CA in
/-- (BBD 1.4.1) `i^!j_* = 0`, by adjunction from `j^*i_* = 0`. -/
theorem isZero_iUpperShriek_jLowerStar {X : TopCat.{w}} (U : Opens X)
    [(TopCat.Sheaf.pushforward A U.closedComplementι).IsLeftAdjoint]
    (K : ((Opens.toTopCat X).obj U).Sheaf A) :
    IsZero ((U.iUpperShriek A).obj ((TopCat.Sheaf.pushforward A U.inclusion').obj K)) :=
  isZero_of_equiv _
    (((Adjunction.ofIsLeftAdjoint (TopCat.Sheaf.pushforward A U.closedComplementι)).homEquiv
      _ _).symm.trans ((TopCat.Sheaf.pullbackPushforwardAdjunction A U.inclusion').homEquiv
        _ _).symm)
    fun a b => (isZero_jUpperStar_iLowerStar U _).eq_of_src a b

omit [HasZeroObject A] in
/-- Test (BBD 1.4.1), `F = ∅`: for `U = ⊤`, `i^*`, `i_*` and `i^!` are zero. -/
theorem test_top (X : TopCat.{w})
    [(TopCat.Sheaf.pushforward A (⊤ : Opens X).closedComplementι).IsLeftAdjoint]
    (K : X.Sheaf A) (G : (⊤ : Opens X).closedComplement.Sheaf A) :
    IsZero ((TopCat.Sheaf.pullback A (⊤ : Opens X).closedComplementι).obj K) ∧
      IsZero ((TopCat.Sheaf.pushforward A (⊤ : Opens X).closedComplementι).obj G) ∧
      IsZero (((⊤ : Opens X).iUpperShriek A).obj K) := by
  have := isEmpty_closedComplement_top X
  refine ⟨isZero_sheaf_of_isEmpty _, ?_, isZero_sheaf_of_isEmpty _⟩
  exact IsZero.of_full_of_faithful_of_isZero (TopCat.Sheaf.forget A X) _ (Functor.isZero _
    fun V => isZero_sheaf_obj_of_isEmpty G
      (Opposite.op ((Opens.map (⊤ : Opens X).closedComplementι).obj V.unop)))

/-- Test (BBD 1.4.1), `U = ∅`: for `U = ⊥`, `j^*`, `j_*` and `j_!` are zero. -/
theorem test_bot (X : TopCat.{w})
    [(TopCat.Sheaf.pullback A (⊥ : Opens X).inclusion').IsRightAdjoint] (K : X.Sheaf A)
    (L : ((Opens.toTopCat X).obj ⊥).Sheaf A) :
    IsZero ((TopCat.Sheaf.pullback A (⊥ : Opens X).inclusion').obj K) ∧
      IsZero ((TopCat.Sheaf.pushforward A (⊥ : Opens X).inclusion').obj L) ∧
      IsZero (((⊥ : Opens X).jLowerShriek A).obj L) := by
  have := isEmpty_bot X
  refine ⟨isZero_sheaf_of_isEmpty _, ?_, ?_⟩
  · exact IsZero.of_full_of_faithful_of_isZero (TopCat.Sheaf.forget A X) _ (Functor.isZero _
      fun V => isZero_sheaf_obj_of_isEmpty L
        (Opposite.op ((Opens.map (⊥ : Opens X).inclusion').obj V.unop)))
  · exact isZero_of_equiv _
      ((Adjunction.ofIsRightAdjoint (TopCat.Sheaf.pullback A (⊥ : Opens X).inclusion')).homEquiv
        L _) fun a b => (isZero_sheaf_of_isEmpty L).eq_of_src a b

end Gluing

/-- Test (BBD 1.4.1), `U = ∅`: then `F = X` and `i : F ⟶ X` is an isomorphism. -/
theorem isIso_closedComplementι_bot (X : TopCat.{w}) : IsIso (⊥ : Opens X).closedComplementι := by
  refine (TopCat.isIso_iff_isHomeomorph _).2 ?_
  have hU : IsOpen ((⊥ : Opens X) : Set X)ᶜ := by simp
  exact ⟨continuous_subtype_val, hU.isOpenEmbedding_subtypeVal.isOpenMap,
    Subtype.val_injective, fun x => ⟨⟨x, by simp⟩, rfl⟩⟩

/-- Test (BBD 1.4.1), `F = ∅`: then `U = X` and `j : U ⟶ X` is an isomorphism. -/
theorem isIso_inclusion'_top (X : TopCat.{w}) : IsIso (⊤ : Opens X).inclusion' := by
  refine (TopCat.isIso_iff_isHomeomorph _).2 ?_
  exact ⟨continuous_subtype_val, (⊤ : Opens X).isOpenEmbedding.isOpenMap,
    Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩

/-- Existence of `j_!` for `A = ModuleCat R`: the instance argument of `jLowerShriek` holds for
every `X` and `U`. `j^*` is isomorphic to the naive restriction (`sheafPullbackIso`), which is
right adjoint to the sheafified left Kan extension along the open map. -/
instance isRightAdjoint_pullback_inclusion'_moduleCat (R : Type w) [CommRing R] (X : TopCat.{w})
    (U : Opens X) : (TopCat.Sheaf.pullback (ModuleCat.{w} R) U.inclusion').IsRightAdjoint := by
  have hf := U.isOpenEmbedding
  have := hf.functor_isContinuous
  have : (hf.sheafPullback (ModuleCat.{w} R)).IsRightAdjoint :=
    (hf.isOpenMap.functor.sheafAdjunctionContinuous (ModuleCat.{w} R) _ _).isRightAdjoint
  exact Functor.isRightAdjoint_of_iso (hf.sheafPullbackIso (ModuleCat.{w} R)).symm

section Modules

open TopCat.Sheaf

/-- A sheaf of modules whose module of sections is a subsingleton on every open is zero. -/
theorem isZero_sheafOfModules_of_subsingleton {Y : TopCat.{w}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{w}} (M : SheafOfModules.{w} R)
    (h : ∀ V, Subsingleton (M.val.obj V)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero]
  ext V x
  exact Subsingleton.elim _ _

/-- A sheaf of modules has zero sections over the empty open. -/
theorem subsingleton_sheafOfModules_obj_of_eq_bot {Y : TopCat.{w}}
    {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{w}} (M : SheafOfModules.{w} R)
    {V : Opens Y} (hV : V = ⊥) : Subsingleton (M.val.obj (Opposite.op V)) :=
  AddCommGrpCat.subsingleton_of_isZero
    (TopCat.Sheaf.isTerminalOfEqEmpty ⟨M.val.presheaf, M.isSheaf⟩ hV).isZero

variable {X : TopCat.{w}} (U : Opens X)
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{w})

/-- (BBD 1.4.1) `O|_U` is the restriction of `O` to the open `U`: the ring pullback along `j` is
isomorphic to the naive restriction `V ↦ O(V)` for `V ⊆ U`. -/
theorem nonempty_ringPullback_inclusion'_iso :
    Nonempty (ringPullback U.inclusion' O ≅ (U.isOpenEmbedding.sheafPullback RingCat.{w}).obj O) :=
  ⟨(U.isOpenEmbedding.sheafPullbackIso RingCat.{w}).app O⟩

/-- Degenerate case `f = 𝟙`: the unit `O ⟶ 𝟙_* O|_X` is an isomorphism (pushforward along the
identity is an equivalence). -/
theorem isIso_ringPullbackUnit_id (X : TopCat.{w})
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{w}) :
    IsIso (ringPullbackUnit (𝟙 X) O) := by
  have : (TopCat.Sheaf.pushforward RingCat.{w} (𝟙 X)).IsEquivalence :=
    @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.sheafPushforwardContinuousId' (Opens.mapId X) RingCat.{w} _).symm
      Functor.isEquivalence_refl
  have : IsIso (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{w} (𝟙 X)).unit :=
    inferInstance
  exact NatIso.isIso_app_of_isIso
    (TopCat.Sheaf.pullbackPushforwardAdjunction RingCat.{w} (𝟙 X)).unit O

/-- (BBD 1.4.1) Every morphism of `O`-modules `i_*G ⟶ j_*M` is zero: over `V`, it factors
through the sections of `G` over `F ∩ V ∩ U = ∅`. -/
theorem hom_iLowerStar_jLowerStar_eq_zero
    (G : SheafOfModules.{w} (ringPullback U.closedComplementι O))
    (M : SheafOfModules.{w} (ringPullback U.inclusion' O))
    (α : (SheafOfModules.pushforward (ringPullbackUnit U.closedComplementι O)).obj G ⟶
      (SheafOfModules.pushforward (ringPullbackUnit U.inclusion' O)).obj M) : α = 0 := by
  ext V x
  have hle : V.unop ⊓ U ≤ V.unop := inf_le_left
  have h0 : Subsingleton (((SheafOfModules.pushforward
      (ringPullbackUnit U.closedComplementι O)).obj G).val.obj (Opposite.op (V.unop ⊓ U))) := by
    refine subsingleton_sheafOfModules_obj_of_eq_bot G ?_
    ext x
    simp only [Opens.map_coe, Opens.coe_inf, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    exact fun h => x.2 h.2
  have heq : (Opens.map U.inclusion').obj V.unop ≤ (Opens.map U.inclusion').obj (V.unop ⊓ U) :=
    fun x hx => ⟨hx, x.2⟩
  have key := PresheafOfModules.naturality_apply α.val (homOfLE hle).op x
  have hz : ((SheafOfModules.pushforward (ringPullbackUnit U.closedComplementι O)).obj
      G).val.map (homOfLE hle).op x = 0 := h0.elim _ _
  rw [hz] at key
  have key2 : ((SheafOfModules.pushforward (ringPullbackUnit U.inclusion' O)).obj M).val.map
      (homOfLE hle).op (α.val.app V x) = 0 := by
    rw [← key]
    exact (α.val.app _).hom.map_zero
  have back : ∀ y, M.val.map (homOfLE heq).op
      (((SheafOfModules.pushforward (ringPullbackUnit U.inclusion' O)).obj M).val.map
        (homOfLE hle).op y) = y := by
    intro y
    change M.val.map (homOfLE heq).op
      (M.val.map ((Opens.map U.inclusion').map (homOfLE hle)).op y) = y
    refine (M.val.map_comp_apply _ _ y).symm.trans ?_
    refine (M.val.congr_map_apply (Subsingleton.elim _ (𝟙 _)) y).trans ?_
    simp only [PresheafOfModules.map_id]
    rfl
  rw [← back (α.val.app V x), key2]
  exact (map_zero _).trans rfl

/-- (BBD 1.4.1) `j^*i_* = 0` for sheaves of `O`-modules. -/
theorem isZero_jUpperStar_iLowerStar_module
    (G : SheafOfModules.{w} (ringPullback U.closedComplementι O)) :
    IsZero ((SheafOfModules.pullback (ringPullbackUnit U.inclusion' O)).obj
      ((SheafOfModules.pushforward (ringPullbackUnit U.closedComplementι O)).obj G)) := by
  rw [IsZero.iff_id_eq_zero]
  exact ((SheafOfModules.pullbackPushforwardAdjunction _).homEquiv _ _).injective
    ((hom_iLowerStar_jLowerStar_eq_zero U O _ _ _).trans
      (hom_iLowerStar_jLowerStar_eq_zero U O _ _ _).symm)

/-- (BBD 1.4.1) `i^*j_! = 0` for sheaves of `O`-modules, by adjunction from `j^*i_* = 0`. -/
theorem isZero_iUpperStar_jLowerShriekModule
    [(SheafOfModules.pullback.{w} (ringPullbackUnit U.inclusion' O)).IsRightAdjoint]
    (K : SheafOfModules.{w} (ringPullback U.inclusion' O)) :
    IsZero ((SheafOfModules.pullback (ringPullbackUnit U.closedComplementι O)).obj
      ((U.jLowerShriekModule O).obj K)) := by
  rw [IsZero.iff_id_eq_zero]
  exact (((SheafOfModules.pullbackPushforwardAdjunction _).homEquiv _ _).trans
    ((Adjunction.ofIsRightAdjoint (SheafOfModules.pullback.{w}
      (ringPullbackUnit U.inclusion' O))).homEquiv _ _)).injective
    ((isZero_jUpperStar_iLowerStar_module U O _).eq_of_tgt _ _)

/-- (BBD 1.4.1) `i^!j_* = 0` for sheaves of `O`-modules, by adjunction from `j^*i_* = 0`. -/
theorem isZero_iUpperShriekModule_jLowerStar
    [(SheafOfModules.pushforward.{w} (ringPullbackUnit U.closedComplementι O)).IsLeftAdjoint]
    (K : SheafOfModules.{w} (ringPullback U.inclusion' O)) :
    IsZero ((U.iUpperShriekModule O).obj
      ((SheafOfModules.pushforward (ringPullbackUnit U.inclusion' O)).obj K)) := by
  rw [IsZero.iff_id_eq_zero]
  exact ((Adjunction.ofIsLeftAdjoint (SheafOfModules.pushforward.{w}
    (ringPullbackUnit U.closedComplementι O))).homEquiv _ _).symm.injective
    ((hom_iLowerStar_jLowerStar_eq_zero U O _ _ _).trans
      (hom_iLowerStar_jLowerStar_eq_zero U O _ _ _).symm)

end Modules

section Perverse

open Triangulated

variable {E : Type*} [Category* E] [Preadditive E] [HasZeroObject E] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E] [IsTriangulated E]

/-- For `Z` in the heart of `t`, `H^0 Z ≅ Z`. -/
noncomputable def homologyZeroIsoOfHeart (t : TStructure E) (Z : E) (hZ : t.heart Z) :
    ((t.homology 0).obj Z).obj ≅ Z :=
  haveI : t.IsLE Z 0 := ((t.mem_heart_iff Z).1 hZ).1
  haveI : t.IsGE Z 0 := ((t.mem_heart_iff Z).1 hZ).2
  (t.truncGELE 0 0).mapIso ((shiftFunctorZero E ℤ).app Z) ≪≫
    (t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app Z)) ≪≫ (asIso ((t.truncGEπ 0).app Z)).symm

variable {C : Type u₁} [Category.{v₁} C] {D : C → Type u₂} [∀ X, Category.{v₂} (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]
  [∀ X, IsTriangulated (D X)] (P : PerverseFourFunctorFormalism C D)
  (u : C ⥤ AlgebraicGeometry.Scheme.{u})

/-- `ᵖf_*A ≅ Rf_*A` whenever `Rf_*A` is perverse: `ᵖf_*` is perverse `H^0` of `Rf_*`. -/
theorem perversePushforward_obj_of_mem_heart {X Y : C} (f : X ⟶ Y)
    [AlgebraicGeometry.IsAffineHom (u.map f)] (A : (P.perverse X).heart.FullSubcategory)
    (h : (P.perverse Y).heart ((P.pushforward f).obj A.obj)) :
    Nonempty (((P.perversePushforward u f).obj A).obj ≅ (P.pushforward f).obj A.obj) :=
  ⟨homologyZeroIsoOfHeart _ _ h⟩

/-- `ᵖf_!A ≅ Rf_!A` whenever `Rf_!A` is perverse: `ᵖf_!` is perverse `H^0` of `Rf_!`. -/
theorem perversePushforwardProper_obj_of_mem_heart {X Y : C} (f : X ⟶ Y)
    [AlgebraicGeometry.IsAffineHom (u.map f)] (A : (P.perverse X).heart.FullSubcategory)
    (h : (P.perverse Y).heart ((P.pushforwardProper f).obj A.obj)) :
    Nonempty (((P.perversePushforwardProper u f).obj A).obj ≅ (P.pushforwardProper f).obj A.obj) :=
  ⟨homologyZeroIsoOfHeart _ _ h⟩

/-- Degenerate case `f = 𝟙`: `ᵖ𝟙_*A ≅ A` for every perverse sheaf `A`. -/
theorem perversePushforward_id (X : C) [AlgebraicGeometry.IsAffineHom (u.map (𝟙 X))]
    (A : (P.perverse X).heart.FullSubcategory) :
    Nonempty ((P.perversePushforward u (𝟙 X)).obj A ≅ A) :=
  ⟨(P.perverse X).heart.fullyFaithfulι.preimageIso (homologyZeroIsoOfHeart _ _
    ((P.perverse X).heart.prop_of_iso ((P.pushforwardId X).app A.obj).symm A.property) ≪≫
      (P.pushforwardId X).app A.obj)⟩

/-- Degenerate case `f = 𝟙`: `ᵖ𝟙_!A ≅ A` for every perverse sheaf `A`. -/
theorem perversePushforwardProper_id (X : C) [AlgebraicGeometry.IsAffineHom (u.map (𝟙 X))]
    (A : (P.perverse X).heart.FullSubcategory) :
    Nonempty ((P.perversePushforwardProper u (𝟙 X)).obj A ≅ A) :=
  ⟨(P.perverse X).heart.fullyFaithfulι.preimageIso (homologyZeroIsoOfHeart _ _
    ((P.perverse X).heart.prop_of_iso ((P.pushforwardProperId X).app A.obj).symm A.property) ≪≫
      (P.pushforwardProperId X).app A.obj)⟩

end Perverse

end PerverseGluingSanity
