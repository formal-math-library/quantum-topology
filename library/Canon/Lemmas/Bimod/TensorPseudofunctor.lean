/-
The pseudofunctor from the idempotent completion of a delooping to the module categories.
-/
import Canon.CategoryTheory.Monoidal.Module.LeftModules
import Canon.Lemmas.Bicategory.DeloopBimod
import Canon.Lemmas.Bimod.LeftModSemisimple
import Canon.Lemmas.Bimod.TensorFunctorComp
import Canon.Lemmas.Bimod.TensorFunctorExists
import Canon.Lemmas.Bimod.TensorFunctorHom
import Canon.Lemmas.TensorCat.SemisimpleExact

/-!
# Tensoring with bimodules as a pseudofunctor to `Mod(A)`

Let `A` be a multifusion category over a field `k`. A separable algebra `R` of `A` gives the
finite semisimple right module category of left `R`-modules and an `S`-`R`-bimodule `M` the
module functor `M ⊗_R -`. This is a pseudofunctor on the idempotent completion of the delooping
of `A`: the composition constraints are the unique transformations under the projections.

* `CategoryTheory.Bicategory.SeparableMonad.leftModPseudofunctor k A`: the pseudofunctor.
* `CategoryTheory.Bicategory.SeparableMonad.leftModPseudofunctor_mapFunctor_isEquivalence`: it
  is an equivalence on the categories of 1-morphisms.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped MonObj

namespace CategoryTheory.Bicategory.SeparableMonad

variable (k : Type w) [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A]

/-- The left modules over the algebra of `P`, an object of `Mod(A)`. -/
@[reducible]
noncomputable def leftModObj (P : SeparableMonad (MonoidalDelooping A)) :
    SemisimpleModuleCat.{v, max u v} k A :=
  SemisimpleModuleCat.leftModules k P.algebra (isSeparableAlgebra_algebra P)

variable [IsIdempotentComplete A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {P Q R S : SeparableMonad (MonoidalDelooping A)}

/-- Tensoring with the bimodule of a 1-morphism commutes with the right actions. -/
noncomputable instance tensorRightLinear (M : P ⟶ Q) :
    (Bimod.leftModTensor (bimod M)).RightLinear A :=
  Bimod.leftModTensorRightLinear (bimod M)

/-- The projections of tensoring with the bimodule of a 1-morphism. -/
noncomputable def tensorData (M : P ⟶ Q) :
    Bimod.TensorFunctorData (bimod M) (Bimod.leftModTensor (bimod M)) :=
  Bimod.leftModTensorData (bimod M)

/-- Tensoring with the bimodule of a 1-morphism, as a linear module functor. -/
@[reducible]
noncomputable def leftModMap (M : P ⟶ Q) : leftModObj k P ⟶ leftModObj k Q where
  functor := Bimod.leftModTensor (bimod M)
  isRightExactLinear :=
    have := (tensorData M).additive
    have := (Bimod.isFiniteAbelian_leftMod k (isSeparableAlgebra_algebra P)).toIsLocallyFinite
    have := (Bimod.isFiniteAbelian_leftMod k (isSeparableAlgebra_algebra Q)).toIsLocallyFinite
    have := Bimod.isSemisimple_leftMod k (isSeparableAlgebra_algebra P)
    ⟨(tensorData M).additive, (tensorData M).linear k,
      TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k
        (Bimod.leftModTensor (bimod M))⟩

/-- The transformation induced by a 2-morphism. -/
noncomputable def leftModMap₂ {M N : P ⟶ Q} (φ : M ⟶ N) : leftModMap k M ⟶ leftModMap k N :=
  ⟨(tensorData M).map (tensorData N) (bimodHom φ),
    (tensorData M).isRightLinear_map (tensorData N) (bimodHom φ)⟩

/-- Under the projections a 2-morphism acts on the first factor. -/
theorem π_leftModMap₂ {M N : P ⟶ Q} (φ : M ⟶ N) (X : Mod A P.algebra.X) :
    (tensorData M).π X ≫ ((leftModMap₂ k φ).1.app X).hom =
      (bimodHom φ).hom ▷ X.X ≫ (tensorData N).π X :=
  (tensorData M).π_map_app (tensorData N) (bimodHom φ) X

/-- Two transformations out of a tensor functor that agree after the projections are equal. -/
theorem leftModMap_hom_ext {M : P ⟶ Q} {F : leftModObj k P ⟶ leftModObj k Q}
    {α β : leftModMap k M ⟶ F}
    (h : ∀ X, (tensorData M).π X ≫ (α.1.app X).hom = (tensorData M).π X ≫ (β.1.app X).hom) :
    α = β :=
  Subtype.ext ((tensorData M).natTrans_ext h)

/-- The projections of a composite of tensor functors. -/
noncomputable def tensorCompData (M : P ⟶ Q) (N : Q ⟶ R) :
    Bimod.TensorFunctorData (bimod (M ≫ N))
      (Bimod.leftModTensor (bimod M) ⋙ Bimod.leftModTensor (bimod N)) :=
  (tensorData M).comp (tensorData N) (bimodCompIsColimit M N)
    (whiskerLeft_bimodCompπ_actLeft M N) (bimodCompπ_whiskerRight_actRight M N)

/-- The constraint at a composite. -/
noncomputable def leftModMapComp (M : P ⟶ Q) (N : Q ⟶ R) :
    leftModMap k (M ≫ N) ≅ leftModMap k M ≫ leftModMap k N :=
  RightModuleFunctor.isoMk ((tensorData (M ≫ N)).mapIso (tensorCompData M N) (Iso.refl _))
    ((tensorData (M ≫ N)).isRightLinear_map (tensorCompData M N) _)

/-- Under the projections the constraint at a composite is the associator. -/
@[reassoc]
theorem π_leftModMapComp (M : P ⟶ Q) (N : Q ⟶ R) (X : Mod A P.algebra.X) :
    bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫
        ((leftModMapComp k M N).hom.1.app X).hom =
      (α_ (bimod N).X (bimod M).X X.X).hom ≫ (bimod N).X ◁ (tensorData M).π X ≫
        (tensorData N).π ((Bimod.leftModTensor (bimod M)).obj X) := by
  have h : (tensorData (M ≫ N)).π X ≫ ((leftModMapComp k M N).hom.1.app X).hom =
      (tensorCompData M N).π X :=
    ((tensorData (M ≫ N)).π_map_app (tensorCompData M N) (𝟙 _) X).trans (by
      change 𝟙 (bimod (M ≫ N)).X ▷ X.X ≫ _ = _
      rw [MonoidalCategory.id_whiskerRight, Category.id_comp])
  rw [h]
  exact Bimod.TensorFunctorData.whiskerRight_compπ (tensorData M) (tensorData N)
    (bimodCompIsColimit M N) X

/-- Two transformations out of the tensor functor of a composite that agree after both
projections are equal. -/
theorem leftModMap_comp_hom_ext {M : P ⟶ Q} {N : Q ⟶ R}
    {F : leftModObj k P ⟶ leftModObj k R} {α β : leftModMap k (M ≫ N) ⟶ F}
    (h : ∀ X, bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫ (α.1.app X).hom =
      bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫ (β.1.app X).hom) :
    α = β := by
  refine leftModMap_hom_ext k fun X => ?_
  have := Bimod.TensorFunctorData.epi_whiskerRight_proj (bimodCompIsColimit M N) X.X
  exact (cancel_epi (bimodCompπ M N ▷ X.X)).1 (h X)

omit [Preadditive A] [MonoidalPreadditive A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projection of the composite is natural in the second 1-morphism. -/
theorem bimodCompπ_whiskerLeft (M : P ⟶ Q) {N N' : Q ⟶ R} (φ : N ⟶ N') :
    bimodCompπ M N ≫ (bimodHom (M ◁ φ)).hom =
      (bimodHom φ).hom ▷ (bimod M).X ≫ bimodCompπ M N' :=
  congrArg Quiver.Hom.unmop (IdempotentCompletion.π_whiskerLeftHom M φ)

omit [Preadditive A] [MonoidalPreadditive A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projection of the composite is natural in the first 1-morphism. -/
theorem bimodCompπ_whiskerRight {M M' : P ⟶ Q} (φ : M ⟶ M') (N : Q ⟶ R) :
    bimodCompπ M N ≫ (bimodHom (φ ▷ N)).hom =
      (bimod N).X ◁ (bimodHom φ).hom ≫ bimodCompπ M' N :=
  congrArg Quiver.Hom.unmop (IdempotentCompletion.π_whiskerRightHom φ N)

omit [Preadditive A] [MonoidalPreadditive A] [HasCoequalizers A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projections intertwine the associators. -/
theorem bimodCompπ_associator (M : P ⟶ Q) (N : Q ⟶ R) (O : R ⟶ S) :
    (bimod O).X ◁ bimodCompπ M N ≫ bimodCompπ (M ≫ N) O ≫ (bimodHom (α_ M N O).hom).hom =
      (α_ (bimod O).X (bimod N).X (bimod M).X).inv ≫ bimodCompπ N O ▷ (bimod M).X ≫
        bimodCompπ M (N ≫ O) :=
  congrArg Quiver.Hom.unmop (IdempotentCompletion.π_assocHom M N O)

theorem leftModMap₂_whiskerLeft (M : P ⟶ Q) {N N' : Q ⟶ R} (φ : N ⟶ N') :
    leftModMap₂ k (M ◁ φ) ≫ (leftModMapComp k M N').hom =
      (leftModMapComp k M N).hom ≫ leftModMap k M ◁ leftModMap₂ k φ := by
  refine leftModMap_comp_hom_ext k fun X => ?_
  change bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫
      ((leftModMap₂ k (M ◁ φ)).1.app X).hom ≫ ((leftModMapComp k M N').hom.1.app X).hom =
    bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫
      ((leftModMapComp k M N).hom.1.app X).hom ≫
        ((leftModMap₂ k φ).1.app ((Bimod.leftModTensor (bimod M)).obj X)).hom
  rw [reassoc_of% π_leftModMap₂ k (M ◁ φ) X, π_leftModMapComp_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, bimodCompπ_whiskerLeft, MonoidalCategory.comp_whiskerRight_assoc,
    π_leftModMapComp, π_leftModMap₂, MonoidalCategory.whisker_exchange_assoc, MonoidalCategory.associator_naturality_left_assoc]

theorem leftModMap₂_whiskerRight {M M' : P ⟶ Q} (φ : M ⟶ M') (N : Q ⟶ R) :
    leftModMap₂ k (φ ▷ N) ≫ (leftModMapComp k M' N).hom =
      (leftModMapComp k M N).hom ≫ leftModMap₂ k φ ▷ leftModMap k N := by
  refine leftModMap_comp_hom_ext k fun X => ?_
  change bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫
      ((leftModMap₂ k (φ ▷ N)).1.app X).hom ≫ ((leftModMapComp k M' N).hom.1.app X).hom =
    bimodCompπ M N ▷ X.X ≫ (tensorData (M ≫ N)).π X ≫
      ((leftModMapComp k M N).hom.1.app X).hom ≫
        ((Bimod.leftModTensor (bimod N)).map ((leftModMap₂ k φ).1.app X)).hom
  rw [reassoc_of% π_leftModMap₂ k (φ ▷ N) X, π_leftModMapComp_assoc]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, bimodCompπ_whiskerRight, MonoidalCategory.comp_whiskerRight_assoc,
    π_leftModMapComp, ← (tensorData N).naturality, ← MonoidalCategory.whiskerLeft_comp_assoc, π_leftModMap₂,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.associator_naturality_middle_assoc]

theorem leftModMap₂_associator (M : P ⟶ Q) (N : Q ⟶ R) (O : R ⟶ S) :
    leftModMap₂ k (α_ M N O).hom ≫ (leftModMapComp k M (N ≫ O)).hom ≫
        leftModMap k M ◁ (leftModMapComp k N O).hom =
      (leftModMapComp k (M ≫ N) O).hom ≫ (leftModMapComp k M N).hom ▷ leftModMap k O ≫
        (α_ (leftModMap k M) (leftModMap k N) (leftModMap k O)).hom := by
  refine leftModMap_comp_hom_ext k fun X => ?_
  have : Epi (((bimod O).X ◁ bimodCompπ M N) ▷ X.X) := by
    have : Epi (bimodCompπ M N) :=
      ⟨fun _ _ h => Cofork.IsColimit.hom_ext (bimodCompIsColimit M N) h⟩
    have : Epi ((bimod O).X ◁ bimodCompπ M N) := (tensorLeft _).map_epi _
    exact (tensorRight X.X).map_epi ((bimod O).X ◁ bimodCompπ M N)
  rw [← cancel_epi (((bimod O).X ◁ bimodCompπ M N) ▷ X.X)]
  change ((bimod O).X ◁ bimodCompπ M N) ▷ X.X ≫ bimodCompπ (M ≫ N) O ▷ X.X ≫
      (tensorData ((M ≫ N) ≫ O)).π X ≫ ((leftModMap₂ k (α_ M N O).hom).1.app X).hom ≫
        ((leftModMapComp k M (N ≫ O)).hom.1.app X).hom ≫
          ((leftModMapComp k N O).hom.1.app ((Bimod.leftModTensor (bimod M)).obj X)).hom =
    ((bimod O).X ◁ bimodCompπ M N) ▷ X.X ≫ bimodCompπ (M ≫ N) O ▷ X.X ≫
      (tensorData ((M ≫ N) ≫ O)).π X ≫ ((leftModMapComp k (M ≫ N) O).hom.1.app X).hom ≫
        ((Bimod.leftModTensor (bimod O)).map ((leftModMapComp k M N).hom.1.app X)).hom ≫ 𝟙 _
  rw [reassoc_of% π_leftModMap₂ k (α_ M N O).hom X, π_leftModMapComp_assoc, Category.comp_id]
  erw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, Category.assoc,
    bimodCompπ_associator, MonoidalCategory.comp_whiskerRight_assoc, MonoidalCategory.comp_whiskerRight_assoc,
    π_leftModMapComp_assoc, ← (tensorData O).naturality]
  calc _ = (α_ (bimod O).X (bimod N).X (bimod M).X).inv ▷ X.X ≫
        (α_ ((bimod O).X ⊗ (bimod N).X) (bimod M).X X.X).hom ≫
          (bimodCompπ N O ▷ ((bimod M).X ⊗ X.X) ≫ (bimod (N ≫ O)).X ◁ (tensorData M).π X) ≫
          (tensorData (N ≫ O)).π ((Bimod.leftModTensor (bimod M)).obj X) ≫
            ((leftModMapComp k N O).hom.1.app ((Bimod.leftModTensor (bimod M)).obj X)).hom := by
        monoidal
    _ = (α_ (bimod O).X (bimod N).X (bimod M).X).inv ▷ X.X ≫
        (α_ ((bimod O).X ⊗ (bimod N).X) (bimod M).X X.X).hom ≫
          ((bimod O).X ⊗ (bimod N).X) ◁ (tensorData M).π X ≫
          (α_ (bimod O).X (bimod N).X ((Bimod.leftModTensor (bimod M)).obj X).X).hom ≫
            (bimod O).X ◁ (tensorData N).π ((Bimod.leftModTensor (bimod M)).obj X) ≫
              (tensorData O).π _ := by
        rw [← MonoidalCategory.whisker_exchange, Category.assoc, π_leftModMapComp]
    _ = (α_ (bimod O).X ((bimod N).X ⊗ (bimod M).X) X.X).hom ≫
          (bimod O).X ◁ ((α_ (bimod N).X (bimod M).X X.X).hom ≫
            (bimod N).X ◁ (tensorData M).π X ≫
              (tensorData N).π ((Bimod.leftModTensor (bimod M)).obj X)) ≫
            (tensorData O).π _ := by monoidal
    _ = _ := by rw [← π_leftModMapComp k M N X]; monoidal

/-- The constraint at an identity. -/
noncomputable def leftModMapId (P : SeparableMonad (MonoidalDelooping A)) :
    leftModMap k (𝟙 P) ≅ 𝟙 (leftModObj k P) :=
  RightModuleFunctor.isoMk
    ((tensorData (𝟙 P)).mapIso (Bimod.tensorFunctorDataId P.algebra) (Iso.refl _))
    ((tensorData (𝟙 P)).isRightLinear_map (Bimod.tensorFunctorDataId P.algebra) _)

/-- Under the projections the constraint at an identity is the action. -/
@[reassoc]
theorem π_leftModMapId (P : SeparableMonad (MonoidalDelooping A)) (X : Mod A P.algebra.X) :
    (tensorData (𝟙 P)).π X ≫ ((leftModMapId k P).hom.1.app X).hom =
      ModObj.smul (M := P.algebra.X) (X := X.X) :=
  ((tensorData (𝟙 P)).π_map_app (Bimod.tensorFunctorDataId P.algebra) (𝟙 _) X).trans (by
    erw [MonoidalCategory.id_whiskerRight, Category.id_comp]
    rfl)

theorem leftModMap₂_leftUnitor (M : P ⟶ Q) :
    leftModMap₂ k (Bicategory.leftUnitor M).hom =
      (leftModMapComp k (𝟙 P) M).hom ≫ (leftModMapId k P).hom ▷ leftModMap k M ≫
        (Bicategory.leftUnitor (leftModMap k M)).hom := by
  refine leftModMap_comp_hom_ext k fun X => ?_
  have hu : bimodCompπ (𝟙 P) M ≫ (bimodHom (Bicategory.leftUnitor M).hom).hom = (bimod M).actRight :=
    congrArg Quiver.Hom.unmop (IdempotentCompletion.π_leftUnitorHom M)
  change bimodCompπ (𝟙 P) M ▷ X.X ≫ (tensorData (𝟙 P ≫ M)).π X ≫
      ((leftModMap₂ k (Bicategory.leftUnitor M).hom).1.app X).hom =
    bimodCompπ (𝟙 P) M ▷ X.X ≫ (tensorData (𝟙 P ≫ M)).π X ≫
      ((leftModMapComp k (𝟙 P) M).hom.1.app X).hom ≫
        ((Bimod.leftModTensor (bimod M)).map ((leftModMapId k P).hom.1.app X)).hom ≫ 𝟙 _
  rw [π_leftModMap₂, ← MonoidalCategory.comp_whiskerRight_assoc, hu, π_leftModMapComp_assoc,
    Category.comp_id]
  rw [← (tensorData M).naturality, ← MonoidalCategory.whiskerLeft_comp_assoc, π_leftModMapId]
  exact ((tensorData M).balanced X).trans (Category.assoc _ _ _)

theorem leftModMap₂_rightUnitor (M : P ⟶ Q) :
    leftModMap₂ k (Bicategory.rightUnitor M).hom =
      (leftModMapComp k M (𝟙 Q)).hom ≫ leftModMap k M ◁ (leftModMapId k Q).hom ≫
        (Bicategory.rightUnitor (leftModMap k M)).hom := by
  refine leftModMap_comp_hom_ext k fun X => ?_
  have hu : bimodCompπ M (𝟙 Q) ≫ (bimodHom (Bicategory.rightUnitor M).hom).hom = (bimod M).actLeft :=
    congrArg Quiver.Hom.unmop (IdempotentCompletion.π_rightUnitorHom M)
  change bimodCompπ M (𝟙 Q) ▷ X.X ≫ (tensorData (M ≫ 𝟙 Q)).π X ≫
      ((leftModMap₂ k (Bicategory.rightUnitor M).hom).1.app X).hom =
    bimodCompπ M (𝟙 Q) ▷ X.X ≫ (tensorData (M ≫ 𝟙 Q)).π X ≫
      ((leftModMapComp k M (𝟙 Q)).hom.1.app X).hom ≫
        ((leftModMapId k Q).hom.1.app ((Bimod.leftModTensor (bimod M)).obj X)).hom ≫ 𝟙 _
  rw [π_leftModMap₂, ← MonoidalCategory.comp_whiskerRight_assoc, hu, π_leftModMapComp_assoc, Category.comp_id,
    π_leftModMapId]
  erw [(tensorData M).π_smul X]
  exact (Iso.hom_inv_id_assoc (α_ Q.algebra.X (bimod M).X X.X) _).symm

variable (A) in
/-- Left modules and tensoring with bimodules: the pseudofunctor from the idempotent completion
of the delooping of `A` to `Mod(A)`. -/
noncomputable def leftModPseudofunctor :
    SeparableMonad (MonoidalDelooping A) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k A where
  obj P := leftModObj k P
  map M := leftModMap k M
  map₂ φ := leftModMap₂ k φ
  map₂_id M := Subtype.ext ((congrArg ((tensorData M).map (tensorData M))
    ((bimodFunctor _ _).map_id M)).trans (tensorData M).map_id)
  map₂_comp φ ψ := Subtype.ext ((congrArg ((tensorData _).map (tensorData _))
    ((bimodFunctor _ _).map_comp φ ψ)).trans
      ((tensorData _).map_comp (tensorData _) (tensorData _) _ _))
  mapId P := leftModMapId k P
  mapComp M N := leftModMapComp k M N
  map₂_whisker_left M N N' φ := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact leftModMap₂_whiskerLeft k M φ
  map₂_whisker_right φ N := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact leftModMap₂_whiskerRight k φ N
  map₂_associator M N O := by
    simp only [← Category.assoc]
    rw [Iso.eq_comp_inv, ← whiskerLeftIso_inv, Iso.eq_comp_inv]
    simp only [whiskerLeftIso_hom, Category.assoc]
    exact leftModMap₂_associator k M N O
  map₂_left_unitor M := leftModMap₂_leftUnitor k M
  map₂_right_unitor M := leftModMap₂_rightUnitor k M

/-- The pseudofunctor is an equivalence on every category of 1-morphisms. -/
theorem leftModPseudofunctor_mapFunctor_isEquivalence
    (P Q : SeparableMonad (MonoidalDelooping A)) :
    ((leftModPseudofunctor k A).mapFunctor P Q).IsEquivalence where
  faithful := ⟨fun {M N φ φ'} h =>
    (bimodFunctor_isEquivalence (P := P) (Q := Q)).faithful.map_injective
      ((tensorData M).map_injective (tensorData N) (congrArg Subtype.val h))⟩
  full := ⟨fun {M N} α => by
    obtain ⟨f, hf⟩ := (tensorData M).exists_map_eq (tensorData N) α.1 α.2
    obtain ⟨φ, rfl⟩ := (bimodFunctor_isEquivalence (P := P) (Q := Q)).full.map_surjective
      (X := M) (Y := N) f
    exact ⟨φ, Subtype.ext hf⟩⟩
  essSurj := ⟨fun F => by
    have := bimodFunctor_isEquivalence (P := P) (Q := Q)
    let G : RightModuleFunctor k A (Mod A P.algebra.X) (Mod A Q.algebra.X) := F
    let M : P ⟶ Q := (bimodFunctor P Q).objPreimage (Bimod.ofRightLinear G.functor)
    let i : bimod M ≅ Bimod.ofRightLinear G.functor :=
      (bimodFunctor P Q).objObjPreimageIso (Bimod.ofRightLinear G.functor)
    let T := Bimod.tensorFunctorDataOfRightLinear G.functor (isSeparableAlgebra_algebra P)
    let j : leftModMap k M ≅ G :=
      RightModuleFunctor.isoMk ((tensorData M).mapIso T i) ((tensorData M).isRightLinear_map T _)
    exact ⟨M, ⟨j⟩⟩⟩

end CategoryTheory.Bicategory.SeparableMonad
