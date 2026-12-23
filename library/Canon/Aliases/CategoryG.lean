import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.Logic.Small.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.CategoryTheory.Abelian.Ext
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Abelian

universe w v u

open CategoryTheory Limits MonoidalCategory Simplicial

namespace Aliases.CategoryG

theorem simple_agreement {C : Type u} [Category.{v} C] [Abelian C] (X : C) :
    Simple X ↔ ¬IsZero X ∧ ∀ A : Subobject X, A = ⊥ ∨ A = ⊤ := by
  rw [simple_iff_subobject_isSimpleOrder]
  constructor
  · intro _
    refine ⟨fun hX => ?_, fun A => IsSimpleOrder.eq_bot_or_eq_top A⟩
    have := Subobject.subsingleton_of_isZero hX
    exact (bot_ne_top : (⊥ : Subobject X) ≠ ⊤) (Subsingleton.elim _ _)
  · rintro ⟨hX, h⟩
    exact { toNontrivial := Subobject.nontrivial_of_not_isZero hX, eq_bot_or_eq_top := h }

theorem simplicialSpace_value :
    let N : SimplicialObject TopCat.{0} := nerve (Fin 3) ⋙ TopCat.discrete
    (∀ n : ℕ, DiscreteTopology (N _⦋n⦌)) ∧
    (∀ (n : ℕ) (i : Fin (n + 2)) (x : ComposableArrows (Fin 3) (n + 1)) (j : Fin (n + 1)),
      ((N.δ i).hom x : ComposableArrows (Fin 3) n).obj j = x.obj (i.succAbove j)) ∧
    (∀ (n : ℕ) (i : Fin (n + 1)) (x : ComposableArrows (Fin 3) n) (j : Fin (n + 2)),
      ((N.σ i).hom x : ComposableArrows (Fin 3) (n + 1)).obj j = x.obj (i.predAbove j)) ∧
    (N.δ 0).hom (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 2))) =
      ComposableArrows.mk₀ 2 ∧
    (N.δ 1).hom (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 2))) =
      ComposableArrows.mk₀ 0 ∧
    (N.δ 1).hom (ComposableArrows.mk₂ (homOfLE (by decide : (0 : Fin 3) ≤ 1))
        (homOfLE (by decide : (1 : Fin 3) ≤ 2))) =
      ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 3) ≤ 2)) ∧
    (N.σ 0).hom (ComposableArrows.mk₀ 1) = ComposableArrows.mk₁ (𝟙 (1 : Fin 3)) := by
  intro N
  refine ⟨fun n => inferInstanceAs (DiscreteTopology (TopCat.discrete.obj _)),
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl
  · exact nerve.ext_of_isThin (by funext j; fin_cases j <;> rfl)
  · exact nerve.ext_of_isThin (by funext j; fin_cases j <;> rfl)

theorem singleObj_action_agreement (G : Type u) [Group G] (M : Type w) [Category.{v} M] :
    Nonempty (G ≃* End (SingleObj.star G)) ∧
    Nonempty (Action M G ≌ (SingleObj G ⥤ M)) ∧
    (∀ F : SingleObj G ⥤ M,
      ((Action.functorCategoryEquivalence M G).inverse.obj F).V = F.obj (SingleObj.star G) ∧
      ∀ g : G, ((Action.functorCategoryEquivalence M G).inverse.obj F).ρ g =
        F.map (SingleObj.toEnd G g)) ∧
    (∀ (A : Action M G) (g : G),
      ((Action.functorCategoryEquivalence M G).functor.obj A).map (SingleObj.toEnd G g) =
        A.ρ g) :=
  ⟨⟨SingleObj.toEnd G⟩, ⟨Action.functorCategoryEquivalence M G⟩,
    fun _ => ⟨rfl, fun _ => rfl⟩, fun _ _ => rfl⟩

theorem smallCategory_agreement (C : Type w) [Category.{v} C] :
    Small.{v} C ↔ ∃ (D : Type v) (_ : SmallCategory D) (F : D ⥤ C),
      F.Full ∧ F.Faithful ∧ Function.Bijective F.obj := by
  constructor
  · intro _
    refine ⟨InducedCategory C (equivShrink C).symm, inferInstance,
      inducedFunctor (equivShrink C).symm, inferInstance, inferInstance,
      (equivShrink C).symm.bijective⟩
  · rintro ⟨D, _, F, -, -, hF⟩
    exact small_of_surjective hF.2

theorem smallCategory_value : ¬Small.{u} (Type u) :=
  not_small_type.{u, u}

theorem symmetricCategory_agreement (C : Type u) [Category.{v} C] [MonoidalCategory C]
    (B : BraidedCategory C) :
    (∃ S : SymmetricCategory C, S.toBraidedCategory = B) ↔
      ∀ V W : C, (β_ W V).hom ≫ (β_ V W).hom = 𝟙 (W ⊗ V) := by
  constructor
  · rintro ⟨S, rfl⟩ V W
    exact S.symmetry W V
  · intro h
    exact ⟨{ toBraidedCategory := B, symmetry := fun X Y => h Y X }, rfl⟩

theorem types_grp_agreement (X Y Z : Type u) (G H : GrpCat.{u}) (A B : CommGrpCat.{u})
    (A' B' : AddCommGrpCat.{u}) :
    Function.Bijective (TypeCat.homEquiv : @Quiver.Hom (Type u) types.toQuiver X Y → (X → Y)) ∧
    (∀ (f : X ⟶ Y) (g : Y ⟶ Z), TypeCat.homEquiv
      (@CategoryStruct.comp (Type u) types.toCategoryStruct X Y Z f g) =
        TypeCat.homEquiv g ∘ TypeCat.homEquiv f) ∧
    Function.Bijective (fun f : G ⟶ H => (f.hom : G →* H)) ∧
    Function.Bijective (fun f : A ⟶ B => (f.hom : A →* B)) ∧
    Function.Bijective (fun f : A' ⟶ B' => (f.hom : A' →+ B')) ∧
    Function.Bijective ((forget₂ CommGrpCat GrpCat).map : (A ⟶ B) → _) :=
  ⟨TypeCat.homEquiv.bijective, fun _ _ => rfl,
    ⟨fun _ _ h => GrpCat.hom_ext h, fun φ => ⟨GrpCat.ofHom φ, rfl⟩⟩,
    ⟨fun _ _ h => CommGrpCat.hom_ext h, fun φ => ⟨CommGrpCat.ofHom φ, rfl⟩⟩,
    ⟨fun _ _ h => AddCommGrpCat.hom_ext h, fun φ => ⟨AddCommGrpCat.ofHom φ, rfl⟩⟩,
    CommGrpCat.fullyFaithfulForget₂ToGrp.map_bijective A B⟩

theorem walkingIso_agreement :
    (WalkingIso.zero : WalkingIso.{0}) ≠ WalkingIso.one ∧
    (∀ a : WalkingIso.{0}, a = WalkingIso.zero ∨ a = WalkingIso.one) ∧
    (∀ a b : WalkingIso.{0}, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b)) ∧
    ∀ {a b : WalkingIso.{0}} (f : a ⟶ b), IsIso f := by
  refine ⟨fun h => Bool.false_ne_true (congrArg (fun x : WalkingIso.{0} => x.as.down) h),
    fun a => ?_, fun _ _ => ⟨⟨default⟩, inferInstance⟩,
    fun _ => ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  rcases a with ⟨⟨_ | _⟩⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem chainComplex_agreement (R : Type u) [CommRing R] :
    (∀ (X : ℤ → ModuleCat.{u} R) (d : ∀ n, X (n + 1) ⟶ X n)
      (sq : ∀ n, d (n + 1) ≫ d n = 0) (n : ℤ),
      (ChainComplex.of X d sq).X n = X n ∧ (ChainComplex.of X d sq).d (n + 1) n = d n) ∧
    ∀ K : HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℤ),
      (∀ i : ℤ, K.d (i + 1) i ≫ K.d i (i - 1) = 0) ∧
      ∀ i j : ℤ, j + 1 ≠ i → K.d i j = 0 :=
  ⟨fun X d _ n => ⟨rfl, ChainComplex.of_d X d n⟩,
    fun K => ⟨fun _ => K.d_comp_d _ _ _, fun i j h => K.shape i j h⟩⟩

section ConeAgreement

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]

theorem mappingCone_agreement {F G : CochainComplex C ℤ} (φ : F ⟶ G) (i j : ℤ)
    (hij : i + 1 = j) :
    (CochainComplex.mappingCone.inl φ).v j i (by omega) ≫
      (CochainComplex.mappingCone.fst φ).1.v i j hij = 𝟙 _ ∧
    (CochainComplex.mappingCone.inr φ).f i ≫
      (CochainComplex.mappingCone.snd φ).v i i (add_zero i) = 𝟙 _ ∧
    (CochainComplex.mappingCone.inl φ).v j i (by omega) ≫
      (CochainComplex.mappingCone.snd φ).v i i (add_zero i) = 0 ∧
    (CochainComplex.mappingCone.inr φ).f i ≫
      (CochainComplex.mappingCone.fst φ).1.v i j hij = 0 ∧
    (CochainComplex.mappingCone.fst φ).1.v i j hij ≫
        (CochainComplex.mappingCone.inl φ).v j i (by omega) +
      (CochainComplex.mappingCone.snd φ).v i i (add_zero i) ≫
        (CochainComplex.mappingCone.inr φ).f i = 𝟙 _ ∧
    (CochainComplex.mappingCone φ).d i j ≫
        (CochainComplex.mappingCone.fst φ).1.v j (j + 1) rfl =
      -(CochainComplex.mappingCone.fst φ).1.v i j hij ≫ F.d j (j + 1) ∧
    (CochainComplex.mappingCone φ).d i j ≫
        (CochainComplex.mappingCone.snd φ).v j j (add_zero j) =
      (CochainComplex.mappingCone.fst φ).1.v i j hij ≫ φ.f j +
        (CochainComplex.mappingCone.snd φ).v i i (add_zero i) ≫ G.d i j :=
  ⟨CochainComplex.mappingCone.inl_v_fst_v φ j i hij,
    CochainComplex.mappingCone.inr_f_snd_v φ i,
    CochainComplex.mappingCone.inl_v_snd_v φ j i (by omega),
    CochainComplex.mappingCone.inr_f_fst_v φ i j hij,
    CochainComplex.mappingCone.id_X φ i j hij,
    CochainComplex.mappingCone.d_fst_v φ i j (j + 1) hij rfl,
    CochainComplex.mappingCone.d_snd_v φ i j hij⟩

end ConeAgreement

theorem ext_agreement {R : Type u} [CommRing R] (M N : ModuleCat.{u} R)
    (P : ProjectiveResolution M) (n : ℕ) :
    Nonempty (((Ext R (ModuleCat.{u} R) n).obj (Opposite.op M)).obj N ≅
      (P.complex.linearYonedaObj R N).homology n) :=
  ⟨P.isoExt n N⟩

theorem ext_value {R : Type u} [CommRing R] (M N : ModuleCat.{u} R) :
    Nonempty (((Ext R (ModuleCat.{u} R) 0).obj (Opposite.op M)).obj N ≅
      ModuleCat.of R (M ⟶ N)) := by
  let P := ProjectiveResolution.of M
  let K := P.complex.linearYonedaObj R N
  let S := K.sc' 0 0 1
  have hf : S.f = 0 :=
    K.shape _ _ (by simp only [ComplexShape.up_Rel, zero_add, one_ne_zero, not_false_eq_true])
  let π₀ : P.complex.X 0 ⟶ M := P.π.f 0
  have hπ : P.complex.d 1 0 ≫ π₀ = 0 := P.complex_d_comp_π_f_zero
  have : Epi π₀ := inferInstanceAs (Epi (P.π.f 0))
  let ι : ModuleCat.of R (M ⟶ N) ⟶ S.X₂ := ModuleCat.ofHom (Linear.leftComp R N π₀)
  have hι : ι ≫ S.g = 0 := by
    ext (φ : M ⟶ N)
    change P.complex.d 1 0 ≫ π₀ ≫ φ = 0
    rw [← Category.assoc, hπ, zero_comp]
  have desc_fac : ∀ (ψ : P.complex.X 0 ⟶ N) (hψ : P.complex.d 1 0 ≫ ψ = 0),
      π₀ ≫ P.isColimitCokernelCofork.desc (CokernelCofork.ofπ ψ hψ) = ψ := fun ψ hψ =>
    P.isColimitCokernelCofork.fac (CokernelCofork.ofπ ψ hψ) WalkingParallelPair.one
  have hc : IsLimit (KernelFork.ofι ι hι) := by
    refine KernelFork.IsLimit.ofι _ _ (fun {W} w hw =>
      let w' : W →ₗ[R] (P.complex.X 0 ⟶ N) := w.hom
      have hw' : ∀ x, P.complex.d 1 0 ≫ w' x = 0 := fun x => congr($hw x)
      ModuleCat.ofHom
      { toFun := fun x => P.isColimitCokernelCofork.desc (CokernelCofork.ofπ (w' x) (hw' x))
        map_add' := fun x y => (cancel_epi π₀).1 (by
          simp only [desc_fac]
          erw [Preadditive.comp_add, desc_fac, desc_fac]
          exact map_add w' x y)
        map_smul' := fun r x => (cancel_epi π₀).1 (by
          simp only [desc_fac, RingHom.id_apply]
          erw [Linear.comp_smul, desc_fac]
          exact map_smul w' r x) }) ?_ ?_
    · intro W w hw
      ext x
      exact desc_fac _ _
    · intro W w hw m hm
      refine ModuleCat.hom_ext (LinearMap.ext fun x => (cancel_epi π₀).1 ?_)
      refine Eq.trans ?_ (desc_fac (w.hom x) _).symm
      exact congr($hm x)
  exact ⟨P.isoExt 0 N ≪≫ K.homologyIsoSc' 0 0 1 CochainComplex.prev_nat_zero
      (ComplexShape.next_eq' _ rfl) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork S hf _ hc).homologyIso⟩

end Aliases.CategoryG
