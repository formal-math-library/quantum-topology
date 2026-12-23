/-
Tests for the monoidal product of Alg₁(Cat_k).
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Cells.Sanity
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.Checks.TensorCat.ConstraintClauses
import Canon.Lemmas.Checks.TensorCat.TwoVectorSpaces
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyPrecomp
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Product
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteModulesDeligneKelly
import Canon.Lemmas.HigherFusion.GappedBoundary.VectTensoringKelly
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.TensorCat.DeligneKelly.Sanity
import Canon.TensorCat.TC.Product.Sanity

/-!
# Tests for the monoidal product of `Alg₁(Cat_k)`

* The tensor product presents `vect k` as `vect k ⊠ vect k`, associatively and as a unit
  presentation on either side; every tensor category `A` has a right unit presentation
  `A ⊠ vect k`.
* A product takes tensor products to tensor products and every bilinear functor factors
  through it; the first projection presents no product.
* A product of tensor categories is a product of their identity 1-morphisms; every bilinear
  functor factors through an external product, so two identities of `vect k` have no zero one.
* The middle associator of an external product is determined at the products of objects.
* An external product of 1-morphisms between copies of `vect k` is determined by its functor. In
  general the comparison isomorphisms at a tensor product are determined by those at its factors.
* The product of the modules over two algebras is the modules over their tensor product.
* A semisimple product of finite tensor categories is a product here, by the same functor.
* A presentation is that of a constraint as soon as the functors that the constraint compares are
  isomorphic compatibly with tensor products. Natural isomorphisms do not suffice, by a 2-cocycle of
  the Klein four-group that is not symmetric, nor do isomorphisms compatible with tensor products
  and units that are not natural, by the conjugation of complex matrices.
* Precomposed with inversion of degrees, a right unit presentation of the vector spaces graded by
  a group of order three is still a product but is no right unit presentation.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

variable {k : Type w} [Field k]

namespace TensorCatC

section Vect

variable (k)

/-- The braiding of vector spaces, on the carrier of the unit object. -/
noncomputable abbrev vectBraided : BraidedCategory (vect k).carrier :=
  inferInstanceAs (BraidedCategory (FGModuleCat.{w} k))

attribute [local instance] vectBraided

/-- The tensor product presents `vect k` as `vect k ⊠ vect k`. -/
noncomputable def vectProduct : Product (vect k) (vect k) (vect k) where
  functor := tensor (vect k).carrier
  isDeligneKellyProduct := isDeligneKellyProduct_tensor k

/-- The associator identifies the two triple products of `vect k`. -/
theorem vectProduct_isAssociative :
    Product.IsAssociative (vectProduct k) (vectProduct k) (vectProduct k) (vectProduct k) :=
  ⟨fun c₁ c₂ c₃ => (α_ c₁ c₂ c₃).symm,
    fun f₁ f₂ f₃ => associator_inv_naturality f₁ f₂ f₃,
    fun c₁ c₁' c₂ c₂' c₃ c₃' => associator_inv_monoidal c₁ c₂ c₃ c₁' c₂' c₃',
    associator_inv_unit⟩

/-- `vect k ⊠ vect k ≅ vect k` is a right unit presentation. -/
theorem vectProduct_isRightUnit : Product.IsRightUnit (vectProduct k) :=
  ⟨fun c => ρ_ c, fun f => rightUnitor_naturality f,
    fun c c' => rightUnitor_hom_monoidal c c', by
      change (λ_ (𝟙_ (vect k).carrier)).inv ≫ (ρ_ (𝟙_ (vect k).carrier)).hom = 𝟙 _
      rw [← unitors_equal]
      exact Iso.inv_hom_id _⟩

/-- `vect k ⊠ vect k ≅ vect k` is a left unit presentation. -/
theorem vectProduct_isLeftUnit : Product.IsLeftUnit (vectProduct k) :=
  ⟨fun c => λ_ c, fun f => leftUnitor_naturality f,
    fun c c' => leftUnitor_hom_monoidal c c', Iso.inv_hom_id _⟩

/-- Non-example: the first projection is a monoidal functor `vect k × vect k ⥤ vect k` that
presents no product. -/
theorem Product.functor_ne_fst (T : Product (vect k) (vect k) (vect k)) :
    T.functor ≠ CategoryTheory.Prod.fst (vect k).carrier (vect k).carrier := by
  intro h
  have h' := T.isDeligneKellyProduct.rexBifunctor
  rw [h] at h'
  have := (h'.1 (𝟙_ (vect k).carrier)).1
  have h0 := ((Functor.curry.obj (CategoryTheory.Prod.fst (vect k).carrier
    (vect k).carrier)).obj (𝟙_ (vect k).carrier)).map_zero (𝟙_ (vect k).carrier)
      (𝟙_ (vect k).carrier)
  exact not_isZero_unit_vect k ((IsZero.iff_id_eq_zero _).2 h0)

end Vect

/-- Every tensor category `A` has a right unit presentation as `A ⊠ vect k`. -/
theorem exists_product_isRightUnit (A : TensorCatC k) :
    ∃ U : Product A (vect k) A, U.IsRightUnit := by
  obtain ⟨T, hT, ⟨u⟩⟩ := exists_vectTensoring_of_hasFiniteColimits k A.carrier
  have hp : ∀ {c c' : A.carrier} (f : c ⟶ c'),
      (T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫ (u.app c').hom = (u.app c).hom ≫ f :=
    fun f => u.hom.naturality f
  have hK : IsDeligneKellyProduct k (Functor.curry.obj (Functor.uncurry.obj T)) := by
    rw [Functor.curry_obj_uncurry_obj]
    exact isDeligneKellyProduct_of_unitIso u hT
  refine ⟨{ functor := Functor.uncurry.obj T
            monoidal := (vectTensoringCoreMonoidal hT A.tensor_bilinear u.app hp).toMonoidal
            isDeligneKellyProduct := hK }, u.app, fun {c c'} f => ?_, fun c c' => ?_, ?_⟩
  · change ((T.map f).app (𝟙_ (FGModuleCat.{w} k)) ≫
        (T.obj c').map (𝟙 (𝟙_ (FGModuleCat.{w} k)))) ≫ (u.app c').hom = (u.app c).hom ≫ f
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact hp f
  · change vectTensorator hT A.tensor_bilinear u.app c c' (𝟙_ (FGModuleCat.{w} k))
          (𝟙_ (FGModuleCat.{w} k)) ≫
        ((T.map (𝟙 (c ⊗ c'))).app (𝟙_ (FGModuleCat.{w} k) ⊗ 𝟙_ (FGModuleCat.{w} k)) ≫
          (T.obj (c ⊗ c')).map (λ_ (𝟙_ (FGModuleCat.{w} k))).hom) ≫ (u.app (c ⊗ c')).hom =
      (u.app c).hom ⊗ₘ (u.app c').hom
    rw [vectTensorator_unit, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
  · exact (u.app (𝟙_ A.carrier)).inv_hom_id

variable {C D E : TensorCatC k}

/-- A product takes the componentwise tensor product to the tensor product and the units to
the unit. -/
theorem Product.nonempty_iso_tensor (T : Product C D E) (c c' : C.carrier) (d d' : D.carrier) :
    Nonempty (T.functor.obj (c ⊗ c', d ⊗ d') ≅ T.functor.obj (c, d) ⊗ T.functor.obj (c', d')) ∧
      Nonempty (T.functor.obj (𝟙_ C.carrier, 𝟙_ D.carrier) ≅ 𝟙_ E.carrier) :=
  ⟨⟨(Functor.Monoidal.μIso T.functor (c, d) (c', d')).symm⟩,
    ⟨(Functor.Monoidal.εIso T.functor).symm⟩⟩

/-- Every right exact bilinear functor factors through a product. -/
theorem Product.exists_factorization (T : Product C D E) (L : Type (w + 1)) [Category.{w} L]
    [Preadditive L] [Linear k L] [HasFiniteColimits L] (B : C.carrier ⥤ D.carrier ⥤ L)
    (hB : rexBifunctors k C.carrier D.carrier L B) :
    ∃ G : E.carrier ⥤ L, rexFunctors k E.carrier L G ∧
      Nonempty (Functor.curry.obj T.functor ⋙
        (Functor.whiskeringRight D.carrier E.carrier L).obj G ≅ B) :=
  DeligneKellySanity.exists_factorization T.isDeligneKellyProduct B hB

end TensorCatC

variable {A₁ A₂ A : TensorCatC k}

/-- A product of tensor categories presents its identity 1-morphism as the product of the two
identity 1-morphisms. -/
def BimodCatC.ExternalProduct.regular (TA : TensorCatC.Product A₁ A₂ A) :
    BimodCatC.ExternalProduct (BimodCatC.regular A₁) (BimodCatC.regular A₂) TA TA
      (BimodCatC.regular A) where
  functor := Functor.curry.obj TA.functor
  isDeligneKellyProduct := TA.isDeligneKellyProduct
  leftIso a₁ a₂ m n := (Functor.Monoidal.μIso TA.functor (a₁, a₂) (m, n)).symm
  rightIso m n b₁ b₂ := (Functor.Monoidal.μIso TA.functor (m, n) (b₁, b₂)).symm
  leftIso_naturality f₁ f₂ g h := curry_δ_naturality_left TA.functor f₁ f₂ g h
  rightIso_naturality g h f₁ f₂ := curry_δ_naturality_right TA.functor g h f₁ f₂
  leftIso_associativity a₁ a₁' a₂ a₂' m n := curry_δ_associativity TA.functor a₁ a₁' m a₂ a₂' n
  leftIso_unitality m n := curry_δ_left_unitality TA.functor m n
  rightIso_associativity m n b₁ b₁' b₂ b₂' :=
    curry_δ_associativity_inv TA.functor m b₁ b₁' n b₂ b₂'
  rightIso_unitality m n := curry_δ_right_unitality TA.functor m n
  middle a₁ a₂ m n b₁ b₂ := curry_δ_associativity TA.functor a₁ m b₁ a₂ n b₂

/-- Every right exact bilinear functor factors through an external product. -/
theorem BimodCatC.ExternalProduct.exists_factorization {B₁ B₂ B : TensorCatC k}
    {M : BimodCatC k A₁ B₁} {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A}
    {TB : TensorCatC.Product B₁ B₂ B} {P : BimodCatC k A B} (E : ExternalProduct M N TA TB P)
    (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L] [HasFiniteColimits L]
    (F : M.carrier ⥤ N.carrier ⥤ L) (hF : rexBifunctors k M.carrier N.carrier L F) :
    ∃ G : P.carrier ⥤ L, rexFunctors k P.carrier L G ∧
      Nonempty (E.functor ⋙ (Functor.whiskeringRight N.carrier P.carrier L).obj G ≅ F) :=
  DeligneKellySanity.exists_factorization E.isDeligneKellyProduct F hF

/-- In a product of two identity 1-morphisms the product of the units generates from both
sides: either action of `a₁ ⊠ a₂` on it gives the product of `a₁` and `a₂`. A left action
twisted by the functor that forgets degrees fails this. -/
theorem BimodCatC.ExternalProduct.regular_generator {A₁ A₂ A : TensorCatC k}
    (TA : TensorCatC.Product A₁ A₂ A) (P : BimodCatC k A A)
    (E : ExternalProduct (BimodCatC.regular A₁) (BimodCatC.regular A₂) TA TA P)
    (a₁ : A₁.carrier) (a₂ : A₂.carrier) :
    Nonempty (TA.functor.obj (a₁, a₂) ⊙ₗ (E.functor.obj (𝟙_ A₁.carrier)).obj (𝟙_ A₂.carrier) ≅
        (E.functor.obj a₁).obj a₂) ∧
      Nonempty ((E.functor.obj (𝟙_ A₁.carrier)).obj (𝟙_ A₂.carrier) ⊙ᵣ TA.functor.obj (a₁, a₂) ≅
        (E.functor.obj a₁).obj a₂) := by
  let l₁ : (a₁ ⊙ₗ (𝟙_ A₁.carrier : (BimodCatC.regular A₁).carrier)) ≅
      (a₁ : (BimodCatC.regular A₁).carrier) := ρ_ a₁
  let l₂ : (a₂ ⊙ₗ (𝟙_ A₂.carrier : (BimodCatC.regular A₂).carrier)) ≅
      (a₂ : (BimodCatC.regular A₂).carrier) := ρ_ a₂
  let r₁ : ((𝟙_ A₁.carrier : (BimodCatC.regular A₁).carrier) ⊙ᵣ a₁) ≅
      (a₁ : (BimodCatC.regular A₁).carrier) := λ_ a₁
  let r₂ : ((𝟙_ A₂.carrier : (BimodCatC.regular A₂).carrier) ⊙ᵣ a₂) ≅
      (a₂ : (BimodCatC.regular A₂).carrier) := λ_ a₂
  exact ⟨⟨(E.leftIso a₁ a₂ (𝟙_ A₁.carrier) (𝟙_ A₂.carrier)).symm ≪≫
      (E.functor.mapIso l₁).app _ ≪≫ (E.functor.obj _).mapIso l₂⟩,
    ⟨(E.rightIso (𝟙_ A₁.carrier) (𝟙_ A₂.carrier) a₁ a₂).symm ≪≫
      (E.functor.mapIso r₁).app _ ≪≫ (E.functor.obj _).mapIso r₂⟩⟩

/-- The middle associator of an external product is no further choice: two middle associators for
the same two actions, both with an external product given by the same functor and the same
comparison isomorphisms, agree at the products of objects. -/
theorem BimodCatC.ExternalProduct.middleAssocIso_eq {B₁ B₂ B : TensorCatC k}
    {M : BimodCatC k A₁ B₁} {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A}
    {TB : TensorCatC.Product B₁ B₂ B} {P : BimodCatC k A B}
    (c : BimoduleCategory B.carrier A.carrier P.carrier) (E : ExternalProduct M N TA TB P)
    (E' : ExternalProduct M N TA TB { P with bimodule := c }) (hF : E'.functor = E.functor)
    (hL : HEq E'.leftIso E.leftIso) (hR : HEq E'.rightIso E.rightIso) (b₁ : B₁.carrier)
    (b₂ : B₂.carrier) (m : M.carrier) (n : N.carrier) (a₁ : A₁.carrier) (a₂ : A₂.carrier) :
    c.middleAssocIso (TB.functor.obj (b₁, b₂)) ((E.functor.obj m).obj n)
        (TA.functor.obj (a₁, a₂)) =
      P.bimodule.middleAssocIso (TB.functor.obj (b₁, b₂)) ((E.functor.obj m).obj n)
        (TA.functor.obj (a₁, a₂)) := by
  obtain ⟨F, hD, L, R, hL', hR', hLa, hLu, hRa, hRu, hm⟩ := E
  obtain ⟨F', hD', L', R', hL'', hR'', hLa', hLu', hRa', hRu', hm'⟩ := E'
  dsimp only at hF
  subst hF
  have hL := eq_of_heq hL
  have hR := eq_of_heq hR
  dsimp only at hL hR
  subst hL hR
  exact Iso.ext ((cancel_epi _).1 ((cancel_epi _).1
    ((hm' b₁ b₂ m n a₁ a₂).symm.trans (hm b₁ b₂ m n a₁ a₂))))

/-- Over vector spaces the comparison isomorphisms are no further choice: an external product of
1-morphisms between copies of `vect k` is determined by its functor. -/
theorem BimodCatC.ExternalProduct.eq_of_functor_eq {A B : TensorCatC k}
    {M N : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)}
    {TA : TensorCatC.Product (TensorCatC.vect k) (TensorCatC.vect k) A}
    {TB : TensorCatC.Product (TensorCatC.vect k) (TensorCatC.vect k) B} {P : BimodCatC k A B}
    {E E' : ExternalProduct M N TA TB P} (h : E.functor = E'.functor) : E = E' := by
  obtain ⟨F, hD, L, R, hL, hR, hLa, hLu, hRa, hRu, hm⟩ := E
  obtain ⟨F', hD', L', R', hL', hR', hLa', hLu', hRa', hRu', hm'⟩ := E'
  obtain rfl : F = F' := h
  have hF : IsRightExactBilinear k F := hD.rexBifunctor
  obtain rfl : L = L' := by
    funext b₁ b₂ m n
    have nat {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :
        (TB.functor.map (Prod.mkHom f g) ⊙ₗₘ ((F.map (𝟙 m)).app n ≫ (F.obj m).map (𝟙 n))) =
          (TB.functor.map (Prod.mkHom f (𝟙 W)) ⊵ₗ (F.obj m).obj n) ≫
            (TB.functor.map (Prod.mkHom (𝟙 V') g) ⊵ₗ (F.obj m).obj n) := by
      simp [← MonoidalLeftAction.comp_actionHomLeft, ← Functor.map_comp]
    have e {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :=
      hL f g (𝟙 m) (𝟙 n)
    have e' {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :=
      hL' f g (𝟙 m) (𝟙 n)
    simp only [nat, MonoidalLeftAction.actionHom_id] at e e'
    exact Iso.ext (congrFun (congrFun (Checks.eq_of_naturality_of_unit₂
      (G := (MonoidalLeftAction.curriedAction (TensorCatC.vect k).carrier M.carrier).flip.obj m ⋙
        F ⋙ (Functor.whiskeringLeft _ _ _).obj
          ((MonoidalLeftAction.curriedAction (TensorCatC.vect k).carrier N.carrier).flip.obj n))
      (G' := Functor.curry.obj TB.functor ⋙ (Functor.whiskeringRight _ _ _).obj
        ((MonoidalLeftAction.curriedAction B.carrier P.carrier).flip.obj ((F.obj m).obj n)))
      (hF.precomp (M.leftAction_bilinear.2 m) (N.leftAction_bilinear.2 n))
      (a := fun b₁ b₂ => (L b₁ b₂ m n).hom) (b := fun b₁ b₂ => (L' b₁ b₂ m n).hom) e e'
      ((cancel_mono ((η TB.functor ⊵ₗ (F.obj m).obj n) ≫ (λₗ ((F.obj m).obj n)).hom)).1
        ((hLu m n).trans (hLu' m n).symm))) b₁) b₂)
  obtain rfl : R = R' := by
    funext m n a₁ a₂
    have nat {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :
        (((F.map (𝟙 m)).app n ≫ (F.obj m).map (𝟙 n)) ⊙ᵣₘ TA.functor.map (Prod.mkHom f g)) =
          ((F.obj m).obj n ⊴ᵣ TA.functor.map (Prod.mkHom f (𝟙 W))) ≫
            ((F.obj m).obj n ⊴ᵣ TA.functor.map (Prod.mkHom (𝟙 V') g)) := by
      simp [← MonoidalRightAction.actionHomRight_comp, ← Functor.map_comp]
    have e {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :=
      hR (𝟙 m) (𝟙 n) f g
    have e' {V V' W W' : (TensorCatC.vect k).carrier} (f : V ⟶ V') (g : W ⟶ W') :=
      hR' (𝟙 m) (𝟙 n) f g
    simp only [nat, MonoidalRightAction.id_actionHom] at e e'
    exact Iso.ext (congrFun (congrFun (Checks.eq_of_naturality_of_unit₂
      (G := (MonoidalRightAction.curriedAction (TensorCatC.vect k).carrier M.carrier).flip.obj m ⋙
        F ⋙ (Functor.whiskeringLeft _ _ _).obj
          ((MonoidalRightAction.curriedAction (TensorCatC.vect k).carrier N.carrier).flip.obj n))
      (G' := Functor.curry.obj TA.functor ⋙ (Functor.whiskeringRight _ _ _).obj
        ((MonoidalRightAction.curriedAction A.carrier P.carrier).flip.obj ((F.obj m).obj n)))
      (hF.precomp (M.rightAction_bilinear.2 m) (N.rightAction_bilinear.2 n))
      (a := fun a₁ a₂ => (R m n a₁ a₂).hom) (b := fun a₁ a₂ => (R' m n a₁ a₂).hom) e e'
      ((cancel_mono (((F.obj m).obj n ⊴ᵣ η TA.functor) ≫ (ρᵣ ((F.obj m).obj n)).hom)).1
        ((hRu m n).trans (hRu' m n).symm))) a₁) a₂)
  rfl

section TensorProducts

variable {B₁ B₂ B : TensorCatC k} {M : BimodCatC k A₁ B₁} {N : BimodCatC k A₂ B₂}
  {TA : TensorCatC.Product A₁ A₂ A} {TB : TensorCatC.Product B₁ B₂ B} {P : BimodCatC k A B}
  {E E' : BimodCatC.ExternalProduct M N TA TB P}

/-- The comparison isomorphisms for the left action of a tensor product are determined by those
for the actions of its factors. -/
theorem BimodCatC.ExternalProduct.leftIso_tensor_eq (hF : E.functor = E'.functor)
    {b₁ b₁' : B₁.carrier} {b₂ b₂' : B₂.carrier}
    (h : ∀ m n, HEq (E.leftIso b₁ b₂ m n) (E'.leftIso b₁ b₂ m n))
    (h' : ∀ m n, HEq (E.leftIso b₁' b₂' m n) (E'.leftIso b₁' b₂' m n)) (m : M.carrier)
    (n : N.carrier) :
    HEq (E.leftIso (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n) (E'.leftIso (b₁ ⊗ b₁') (b₂ ⊗ b₂') m n) := by
  obtain ⟨F, _, L, _, _, _, hL, _⟩ := E
  obtain ⟨F', _, L', _, _, _, hL', _⟩ := E'
  obtain rfl : F = F' := hF
  refine heq_of_eq (Iso.ext ((cancel_mono ((δ TB.functor (b₁, b₂) (b₁', b₂') ⊵ₗ (F.obj m).obj n) ≫
    (αₗ (TB.functor.obj (b₁, b₂)) (TB.functor.obj (b₁', b₂')) ((F.obj m).obj n)).hom)).1 ?_))
  have e m n : L b₁ b₂ m n = L' b₁ b₂ m n := eq_of_heq (h m n)
  have e' m n : L b₁' b₂' m n = L' b₁' b₂' m n := eq_of_heq (h' m n)
  rw [← hL, ← hL', e, e']

/-- The comparison isomorphisms for the right action of a tensor product are determined by those
for the actions of its factors. -/
theorem BimodCatC.ExternalProduct.rightIso_tensor_eq (hF : E.functor = E'.functor)
    {a₁ a₁' : A₁.carrier} {a₂ a₂' : A₂.carrier}
    (h : ∀ m n, HEq (E.rightIso m n a₁ a₂) (E'.rightIso m n a₁ a₂))
    (h' : ∀ m n, HEq (E.rightIso m n a₁' a₂') (E'.rightIso m n a₁' a₂')) (m : M.carrier)
    (n : N.carrier) :
    HEq (E.rightIso m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')) (E'.rightIso m n (a₁ ⊗ a₁') (a₂ ⊗ a₂')) := by
  obtain ⟨F, _, _, R, _, _, _, _, hR, _⟩ := E
  obtain ⟨F', _, _, R', _, _, _, _, hR', _⟩ := E'
  obtain rfl : F = F' := hF
  refine heq_of_eq (Iso.ext ((cancel_mono (((F.obj m).obj n ⊴ᵣ δ TA.functor (a₁, a₂) (a₁', a₂')) ≫
    (αᵣ ((F.obj m).obj n) (TA.functor.obj (a₁, a₂)) (TA.functor.obj (a₁', a₂'))).hom)).1 ?_))
  have e m n : R m n a₁ a₂ = R' m n a₁ a₂ := eq_of_heq (h m n)
  have e' m n : R m n a₁' a₂' = R' m n a₁' a₂' := eq_of_heq (h' m n)
  rw [← hR, ← hR', e, e']

end TensorProducts

/-- Non-example: the identities of vector spaces have no zero category as product. -/
theorem BimodCatC.ExternalProduct.isEmpty_regular_vect_punit (k : Type w) [Field k] :
    IsEmpty (ExternalProduct (BimodCatC.regular (TensorCatC.vect k))
      (BimodCatC.regular (TensorCatC.vect k)) (TensorCatC.vectProduct k)
      (TensorCatC.vectProduct k) (BimodCatC.modules k PUnit.{w + 1})) := by
  refine ⟨fun e => TensorCatC.not_isZero_unit_vect k ?_⟩
  obtain ⟨G, hG, ⟨φ⟩⟩ := e.exists_factorization (TensorCatC.vect k).carrier _
    (TensorCatC.vectProduct k).isDeligneKellyProduct.rexBifunctor
  have := hG.1
  exact (((G.map_isZero (isZero_fgModuleCat_punit _))).of_iso
    ((φ.app (𝟙_ (TensorCatC.vect k).carrier)).app (𝟙_ (TensorCatC.vect k).carrier)).symm).of_iso
      (λ_ (𝟙_ (TensorCatC.vect k).carrier)).symm

section Modules

open scoped TensorProduct

variable (k : Type w) [Field k] (R S : Type w) [Ring R] [Ring S] [Algebra k R] [Algebra k S]
  [Module.Finite k R] [Module.Finite k S]

/-- Example: over vector spaces the product of the modules over `R` and those over `S` is the
modules over `R ⊗ S`, semisimple or not, through the tensor product of modules. -/
noncomputable def BimodCatC.ExternalProduct.modules :
    BimodCatC.ExternalProduct (BimodCatC.modules k R) (BimodCatC.modules k S)
      (TensorCatC.vectProduct k) (TensorCatC.vectProduct k) (BimodCatC.modules k (R ⊗[k] S)) where
  functor := FiniteModules.tensorFunctor k
  isDeligneKellyProduct := isDeligneKellyProduct_tensorFunctor k R S
  leftIso := (FinBimodCat.ExternalProduct.fgModuleCat k R S).leftIso
  rightIso := (FinBimodCat.ExternalProduct.fgModuleCat k R S).rightIso
  leftIso_naturality := (FinBimodCat.ExternalProduct.fgModuleCat k R S).leftIso_naturality
  rightIso_naturality := (FinBimodCat.ExternalProduct.fgModuleCat k R S).rightIso_naturality
  leftIso_associativity := (FinBimodCat.ExternalProduct.fgModuleCat k R S).leftIso_associativity
  leftIso_unitality := (FinBimodCat.ExternalProduct.fgModuleCat k R S).leftIso_unitality
  rightIso_associativity := (FinBimodCat.ExternalProduct.fgModuleCat k R S).rightIso_associativity
  rightIso_unitality := (FinBimodCat.ExternalProduct.fgModuleCat k R S).rightIso_unitality
  middle := (FinBimodCat.ExternalProduct.fgModuleCat k R S).middle

end Modules

/-- A semisimple product in the 3-category of finite tensor categories is a product here,
through the same functor. -/
theorem TensorCatC.Product.exists_of_finTensorCat [PerfectField k]
    {C D E : FinTensorCat.{w, w, w + 1} k} [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    [IsSemisimple E.carrier] (T : FinTensorCat.Product C D E) :
    ∃ U : TensorCatC.Product (finToCatC C) (finToCatC D) (finToCatC E),
      U.functor = T.functor :=
  ⟨finProductToCatC T, rfl⟩

namespace TensorCatC

section Constraints

open Checks Checks.ProductConstraints

attribute [local instance] sectLMonoidal sectRMonoidal inverseAssociatorMonoidal

/-- A presentation of `C` as `C ⊠ Vect` is a right unit presentation as soon as the functor
`c ↦ c ⊠ k` is isomorphic to the identity compatibly with tensor products: the condition on the
unit objects follows. -/
theorem Product.isRightUnit_of_tensor {C : TensorCatC k} {T : Product C (vect k) C}
    (e : Prod.sectL C.carrier (𝟙_ (vect k).carrier) ⋙ T.functor ≅ 𝟭 C.carrier)
    (he : ∀ X Y, μ (Prod.sectL C.carrier (𝟙_ (vect k).carrier) ⋙ T.functor) X Y ≫
      e.hom.app (X ⊗ Y) = (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ (𝟭 C.carrier) X Y) :
    T.IsRightUnit :=
  ⟨fun c => e.app c, fun f => e.hom.naturality f,
    fun c c' => (Category.assoc _ _ _).symm.trans ((he c c').trans (Category.comp_id _)),
    (congrArg (· ≫ _) ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _)).symm).trans
      (unitCompatible_of_tensor _ _ e he)⟩

/-- A presentation of `C` as `Vect ⊠ C` is a left unit presentation as soon as the functor
`c ↦ k ⊠ c` is isomorphic to the identity compatibly with tensor products. -/
theorem Product.isLeftUnit_of_tensor {C : TensorCatC k} {T : Product (vect k) C C}
    (e : Prod.sectR (𝟙_ (vect k).carrier) C.carrier ⋙ T.functor ≅ 𝟭 C.carrier)
    (he : ∀ X Y, μ (Prod.sectR (𝟙_ (vect k).carrier) C.carrier ⋙ T.functor) X Y ≫
      e.hom.app (X ⊗ Y) = (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ (𝟭 C.carrier) X Y) :
    T.IsLeftUnit :=
  ⟨fun c => e.app c, fun f => e.hom.naturality f,
    fun c c' => (Category.assoc _ _ _).symm.trans ((he c c').trans (Category.comp_id _)),
    (congrArg (· ≫ _) ((congrArg _ (T.functor.map_id _)).trans (Category.comp_id _)).symm).trans
      (unitCompatible_of_tensor _ _ e he)⟩

/-- Two presentations are identified by the associativity constraint as soon as the functors
`(c₁, c₂, c₃) ↦ c₁ ⊠ (c₂ ⊠ c₃)` and `(c₁, c₂, c₃) ↦ (c₁ ⊠ c₂) ⊠ c₃` are isomorphic compatibly with
tensor products. -/
theorem Product.isAssociative_of_tensor {C₁ C₂ C₃ E₁₂ E₂₃ W : TensorCatC k}
    {T₁₂ : Product C₁ C₂ E₁₂} {T₂₃ : Product C₂ C₃ E₂₃} {T : Product C₁ E₂₃ W}
    {T' : Product E₁₂ C₃ W}
    (e : (𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor ≅
      prod.inverseAssociator C₁.carrier C₂.carrier C₃.carrier ⋙
        T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor)
    (he : ∀ X Y, μ ((𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor) X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ (prod.inverseAssociator C₁.carrier C₂.carrier C₃.carrier ⋙
        T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor) X Y) :
    T₁₂.IsAssociative T₂₃ T T' := by
  let G := T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor
  refine ⟨fun c₁ c₂ c₃ => e.app (c₁, c₂, c₃),
    fun f₁ f₂ f₃ => e.hom.naturality (Prod.mkHom f₁ (Prod.mkHom f₂ f₃)),
    fun c₁ c₁' c₂ c₂' c₃ c₃' => ?_, ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((he (c₁, c₂, c₃) (c₁', c₂', c₃')).trans ?_)
    exact congrArg _ ((congrArg _ (G.map_id _)).trans (Category.comp_id _))
  · refine (Category.assoc _ _ _).symm.trans ((unitCompatible_of_tensor _ _ e he).trans ?_)
    exact (congrArg _ (G.map_id _)).trans (Category.comp_id _)

section Examples

variable (k) in
theorem isSemisimple_vect : IsSemisimple (FinTensorCat.vect k).carrier :=
  fgModuleCat_isSemisimple

attribute [local instance] isSemisimple_vect

/-- Natural isomorphisms `c ⊠ k ≅ c` do not make a right unit presentation. -/
theorem Product.exists_iso_not_isRightUnit :
    ∃ (C : TensorCatC ℚ) (T : Product C (vect ℚ) C),
      Nonempty (Prod.sectL C.carrier (𝟙_ (vect ℚ).carrier) ⋙ T.functor ≅ 𝟭 C.carrier) ∧
        ¬ T.IsRightUnit :=
  let ⟨C, _, T, h⟩ := ConstraintClauses.exists_iso_not_isRightUnit
  ⟨finToCatC C, finProductToCatC T, h⟩

/-- Isomorphisms `c ⊠ k ≅ c` that are compatible with tensor products and units, but not natural,
do not make a right unit presentation. -/
theorem Product.exists_tensor_isos_not_isRightUnit :
    ∃ (C : TensorCatC ℝ) (T : Product C (vect ℝ) C),
      (∃ ψ : ∀ c, T.functor.obj (c, 𝟙_ (vect ℝ).carrier) ≅ c,
        (∀ c c', μ T.functor (c, 𝟙_ (vect ℝ).carrier) (c', 𝟙_ (vect ℝ).carrier) ≫
            T.functor.map (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ (𝟙_ (vect ℝ).carrier)).hom) ≫
              (ψ (c ⊗ c')).hom = (ψ c).hom ⊗ₘ (ψ c').hom) ∧
        ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧ ¬ T.IsRightUnit :=
  let ⟨C, _, T, h⟩ := ConstraintClauses.exists_tensor_isos_not_isRightUnit
  ⟨finToCatC C, finProductToCatC T, h⟩

/-- Natural isomorphisms `k ⊠ c ≅ c` do not make a left unit presentation. -/
theorem Product.exists_iso_not_isLeftUnit :
    ∃ (C : TensorCatC ℚ) (T : Product (vect ℚ) C C),
      Nonempty (Prod.sectR (𝟙_ (vect ℚ).carrier) C.carrier ⋙ T.functor ≅ 𝟭 C.carrier) ∧
        ¬ T.IsLeftUnit :=
  let ⟨C, _, T, h⟩ := ConstraintClauses.exists_iso_not_isLeftUnit
  ⟨finToCatC C, finProductToCatC T, h⟩

/-- Isomorphisms `k ⊠ c ≅ c` that are compatible with tensor products and units, but not natural,
do not make a left unit presentation. -/
theorem Product.exists_tensor_isos_not_isLeftUnit :
    ∃ (C : TensorCatC ℝ) (T : Product (vect ℝ) C C),
      (∃ ψ : ∀ c, T.functor.obj (𝟙_ (vect ℝ).carrier, c) ≅ c,
        (∀ c c', μ T.functor (𝟙_ (vect ℝ).carrier, c) (𝟙_ (vect ℝ).carrier, c') ≫
            T.functor.map (Prod.mkHom (λ_ (𝟙_ (vect ℝ).carrier)).hom (𝟙 (c ⊗ c'))) ≫
              (ψ (c ⊗ c')).hom = (ψ c).hom ⊗ₘ (ψ c').hom) ∧
        ε T.functor ≫ (ψ (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧ ¬ T.IsLeftUnit :=
  let ⟨C, _, T, h⟩ := ConstraintClauses.exists_tensor_isos_not_isLeftUnit
  ⟨finToCatC C, finProductToCatC T, h⟩

/-- A natural isomorphism of the functors `(c₁, c₂, c₃) ↦ c₁ ⊠ (c₂ ⊠ c₃)` and
`(c₁, c₂, c₃) ↦ (c₁ ⊠ c₂) ⊠ c₃` does not identify two presentations by the associativity
constraint. -/
theorem Product.exists_iso_not_isAssociative :
    ∃ (C₁ C₂ C₃ E₁₂ E₂₃ W : TensorCatC ℚ) (T₁₂ : Product C₁ C₂ E₁₂)
      (T₂₃ : Product C₂ C₃ E₂₃) (T : Product C₁ E₂₃ W) (T' : Product E₁₂ C₃ W),
      Nonempty ((𝟭 C₁.carrier).prod T₂₃.functor ⋙ T.functor ≅
        prod.inverseAssociator C₁.carrier C₂.carrier C₃.carrier ⋙
          T₁₂.functor.prod (𝟭 C₃.carrier) ⋙ T'.functor) ∧ ¬ T₁₂.IsAssociative T₂₃ T T' :=
  let ⟨C, _, T₁₂, T₂₃, T, T', h⟩ := ConstraintClauses.exists_iso_not_isAssociative
  ⟨finToCatC C, vect ℚ, vect ℚ, finToCatC C, vect ℚ, finToCatC C, finProductToCatC T₁₂,
    finProductToCatC T₂₃, finProductToCatC T, finProductToCatC T', h⟩

/-- Isomorphisms `c₁ ⊠ (c₂ ⊠ c₃) ≅ (c₁ ⊠ c₂) ⊠ c₃` that are compatible with tensor products and
units, but not natural, do not identify two presentations by the associativity constraint. -/
theorem Product.exists_tensor_isos_not_isAssociative :
    ∃ (C₁ C₂ C₃ E₁₂ E₂₃ W : TensorCatC ℝ) (T₁₂ : Product C₁ C₂ E₁₂)
      (T₂₃ : Product C₂ C₃ E₂₃) (T : Product C₁ E₂₃ W) (T' : Product E₁₂ C₃ W),
      (∃ φ : ∀ c₁ c₂ c₃, T.functor.obj (c₁, T₂₃.functor.obj (c₂, c₃)) ≅
          T'.functor.obj (T₁₂.functor.obj (c₁, c₂), c₃),
        (∀ c₁ c₁' c₂ c₂' c₃ c₃',
          μ T.functor (c₁, T₂₃.functor.obj (c₂, c₃)) (c₁', T₂₃.functor.obj (c₂', c₃')) ≫
              T.functor.map (Prod.mkHom (𝟙 (c₁ ⊗ c₁')) (μ T₂₃.functor (c₂, c₃) (c₂', c₃'))) ≫
                (φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')).hom =
            ((φ c₁ c₂ c₃).hom ⊗ₘ (φ c₁' c₂' c₃').hom) ≫
              μ T'.functor (T₁₂.functor.obj (c₁, c₂), c₃) (T₁₂.functor.obj (c₁', c₂'), c₃') ≫
                T'.functor.map (Prod.mkHom (μ T₁₂.functor (c₁, c₂) (c₁', c₂')) (𝟙 (c₃ ⊗ c₃')))) ∧
        ε T.functor ≫ T.functor.map (Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) (ε T₂₃.functor)) ≫
            (φ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).hom =
          ε T'.functor ≫ T'.functor.map (Prod.mkHom (ε T₁₂.functor) (𝟙 (𝟙_ C₃.carrier)))) ∧
      ¬ T₁₂.IsAssociative T₂₃ T T' :=
  let ⟨C, _, T₁₂, T₂₃, T, T', h⟩ := ConstraintClauses.exists_tensor_isos_not_isAssociative
  ⟨finToCatC C, vect ℝ, vect ℝ, finToCatC C, vect ℝ, finToCatC C, finProductToCatC T₁₂,
    finProductToCatC T₂₃, finProductToCatC T, finProductToCatC T', h⟩

end Examples

end Constraints

end TensorCatC

section RightUnit

namespace TensorCatC

/-- The trivial 3-cocycle of the group of order three. -/
abbrev trivialCocycleThree : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) ℚˣ := 1

/-- The vector spaces over `ℚ` graded by the group of order three, as a tensor category. -/
noncomputable def gradedThree : TensorCatC ℚ :=
  haveI : EssentiallySmall.{0} (FinTensorCat.vecG ℚ trivialCocycleThree).carrier :=
    (essentiallySmall_iff _).2 ⟨VecG.small_skeleton _, inferInstance⟩
  TensorCatC.ofFinTensorCat (FinTensorCat.vecG ℚ trivialCocycleThree)

/-- Inversion of the group of order three, compatible with the trivial cocycle. -/
def inversionThree : VecG.CocycleHom trivialCocycleThree trivialCocycleThree where
  toMonoidHom := (MulEquiv.inv (Multiplicative (ZMod 3))).toMonoidHom
  map_cocycle _ _ _ := rfl

/-- Non-example: inverting degrees in the first variable of a right unit presentation gives a
product `gradedThree ⊠ vect ℚ ≅ gradedThree` that is not the unit constraint. -/
theorem exists_product_not_isRightUnit :
    ∃ U : Product gradedThree (vect ℚ) gradedThree, ¬ U.IsRightUnit := by
  obtain ⟨U, ψ, -⟩ := exists_product_isRightUnit gradedThree
  let σ : gradedThree.carrier ⥤ gradedThree.carrier := VecG.pushforward (k := ℚ) inversionThree
  have : σ.IsEquivalence :=
    { faithful := VecG.pushforward_faithful (k := ℚ) inversionThree
      full := VecG.pushforward_full (k := ℚ) inversionThree fun _ _ h => inv_injective h
      essSurj := ⟨fun X => (VecG.essImage_pushforward_iff inversionThree X).2 fun i =>
        ⟨(X.deg i)⁻¹, inv_inv _⟩⟩ }
  have : σ.Additive := VecG.pushforward_additive (k := ℚ) inversionThree
  have : σ.Linear ℚ := VecG.pushforward_linear (k := ℚ) inversionThree
  let : σ.Monoidal := VecG.pushforward_monoidal (k := ℚ) inversionThree
  have : σ.asEquivalence.functor.Additive := inferInstanceAs σ.Additive
  have : σ.asEquivalence.functor.Linear ℚ := inferInstanceAs (σ.Linear ℚ)
  let r : (vect ℚ).carrier ≌ (vect ℚ).carrier := CategoryTheory.Equivalence.refl
  have : r.functor.Additive := inferInstanceAs (𝟭 (vect ℚ).carrier).Additive
  have : r.functor.Linear ℚ := inferInstanceAs ((𝟭 (vect ℚ).carrier).Linear ℚ)
  refine ⟨{ functor := σ.prod (𝟭 (vect ℚ).carrier) ⋙ U.functor
            isDeligneKellyProduct :=
              isDeligneKellyProduct_precomp U.isDeligneKellyProduct σ.asEquivalence r }, ?_⟩
  rintro ⟨ψ', -⟩
  let c : gradedThree.carrier :=
    VecG.Obj.of ℚ trivialCocycleThree PUnit fun _ => Multiplicative.ofAdd (1 : ZMod 3)
  let e : (VecG.pushforward (k := ℚ) inversionThree).obj c ≅ c := (ψ (σ.obj c)).symm ≪≫ ψ' c
  obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  change (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ = Multiplicative.ofAdd (1 : ZMod 3) at hi
  exact absurd hi (by decide)

end TensorCatC

end RightUnit

end HigherFusion
