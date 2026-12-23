/-
Tests for dualizable objects of Alg₁(Cat_k).
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction.Sanity
import Canon.HigherFusion.GappedBoundary.AlgCatC.Dualizable
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product.Sanity
import Canon.Lemmas.SharedLemmasB.FiniteDuality
import Canon.Lemmas.HigherFusion.GappedBoundary.CoevaluationNotTwoDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.FullDualizability
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.TwoDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.MultifusionDualizable
import Canon.Lemmas.TensorCat.Dual.FullyDualizableSemisimple
import Canon.Lemmas.DrinfeldCenter.CharZeroSeparable

/-!
# Tests for dualizable tensor categories

* `vect k` is self-dual, with identities as evaluation and coevaluation, and fully dualizable.
* Both zigzags are conditions: a tensor category with a zero dual is zero and the dual of a
  zero one is zero, so `vect k` and the zero tensor category are not dual in either order.
* The evaluation annihilates no object. This rests on the associativity constraint in the zigzag,
  which identifies the two presentations of `A ⊠ A' ⊠ A`. The evaluation and the coevaluation belong
  together: neither can be changed by an automorphism without the other. This rests on the unit
  constraints.
* The graded vector spaces of `{1, -1}` over `ℚ` are fully dualizable; their regular left
  module is 2-dualizable, with adjoints on both sides going back to `vect ℚ`.
* Over `ℂ` the graded vector spaces of `{1, -1}` are fully dualizable with 2-dualizable regular
  left module, and some other tensor category is not fully dualizable.
* In a full dualizability the evaluation and the coevaluation are 2-dualizable. A duality need
  not have this: over the field with two elements the vector spaces graded by the group of
  order two have a duality whose coevaluation is not 2-dualizable.
* Non-example: the vector spaces over an infinite extension of the field are not fully
  dualizable.
* Chains of adjunctions through the evaluation and the coevaluation do not suffice: the graded
  vector spaces just named have a duality with both chains that is no full dualizability, the
  units and counits failing to have adjoints.
* Over an algebraically closed field of characteristic zero some regular left module is
  2-dualizable exactly when some lies in an infinite chain of adjunctions whose units and
  counits lie in infinite chains.
* A duality of finite tensor categories is one here, and full dualizability of a finite tensor
  category in the 3-category of finite tensor categories gives it here.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace TensorCatC

/-- A tensor category with zero unit is zero. -/
theorem isZero_of_isZero_unit {A : TensorCatC k} (h : IsZero (𝟙_ A.carrier)) (X : A.carrier) :
    IsZero X :=
  (A.isZero_tensor h X).1.of_iso (λ_ X).symm

/-- A product with a zero factor is zero. -/
theorem Product.isZero_of_isZero_factor {C D E : TensorCatC k} (T : Product C D E)
    (h : (∀ c : C.carrier, IsZero c) ∨ ∀ d : D.carrier, IsZero d) (X : E.carrier) : IsZero X := by
  refine isZero_of_isZero_unit ?_ X
  refine IsZero.of_iso ?_ (Functor.Monoidal.εIso T.functor)
  rcases h with h | h
  · have := (T.isDeligneKellyProduct.rexBifunctor.2 (𝟙_ D.carrier)).1
    exact ((Functor.curry.obj T.functor).flip.obj (𝟙_ D.carrier)).map_isZero (h _)
  · have := (T.isDeligneKellyProduct.rexBifunctor.1 (𝟙_ C.carrier)).1
    exact ((Functor.curry.obj T.functor).obj (𝟙_ C.carrier)).map_isZero (h _)

/-- A 1-morphism out of or into a zero tensor category is zero. -/
theorem isZero_bimod {A B : TensorCatC k} (M : BimodCatC k A B)
    (h : (∀ a : A.carrier, IsZero a) ∨ ∀ b : B.carrier, IsZero b) (m : M.carrier) : IsZero m := by
  rcases h with h | h
  · have := (M.rightAction_bilinear.2 m).1
    exact (((MonoidalRightAction.curriedAction A.carrier M.carrier).flip.obj m).map_isZero
      (h (𝟙_ A.carrier))).of_iso (ρᵣ m).symm
  · have := (M.leftAction_bilinear.2 m).1
    exact (((MonoidalLeftAction.curriedAction B.carrier M.carrier).flip.obj m).map_isZero
      (h (𝟙_ B.carrier))).of_iso (λₗ m).symm

/-- A tensor category with a zero dual is zero. -/
theorem Duality.isZero_of_isZero_dual {A A' : TensorCatC k} (d : Duality A A')
    (h : ∀ x : A'.carrier, IsZero x) (X : A.carrier) : IsZero X := by
  obtain ⟨W, T, -, -, -, I, J, Z, -, -, -, -, -, ⟨c⟩, ⟨e⟩⟩ := d.zigzag
  have hW : ∀ x : W.carrier, IsZero x :=
    T.isZero_of_isZero_factor (Or.inr (d.prodPresentation'.isZero_of_isZero_factor (Or.inl h)))
  have hZ : ∀ z : Z.carrier, IsZero z :=
    BimodCatC.Composite.isZero_of_isZero_factor c (Or.inl (isZero_bimod I (Or.inr hW)))
  have := e.hom.isRightExactLinear.1
  exact (e.hom.toFunctor.map_isZero (hZ (e.inv.toFunctor.obj X))).of_iso
    { hom := e.counit.inv.1.app X
      inv := e.counit.hom.1.app X
      hom_inv_id := congrArg (fun t => t.1.app X) e.counit.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app X) e.counit.hom_inv_id }

/-- The dual of a zero tensor category is zero. -/
theorem Duality.isZero_dual_of_isZero {A A' : TensorCatC k} (d : Duality A A')
    (h : ∀ x : A.carrier, IsZero x) (X : A'.carrier) : IsZero X := by
  obtain ⟨W, T, -, -, -, I, J, Z, -, -, -, -, -, ⟨c⟩, ⟨e⟩⟩ := d.zigzag'
  have hW : ∀ x : W.carrier, IsZero x :=
    T.isZero_of_isZero_factor (Or.inr (d.prodPresentation.isZero_of_isZero_factor (Or.inl h)))
  have hZ : ∀ z : Z.carrier, IsZero z :=
    BimodCatC.Composite.isZero_of_isZero_factor c (Or.inl (isZero_bimod I (Or.inr hW)))
  have := e.hom.isRightExactLinear.1
  exact (e.hom.toFunctor.map_isZero (hZ (e.inv.toFunctor.obj X))).of_iso
    { hom := e.counit.inv.1.app X
      inv := e.counit.hom.1.app X
      hom_inv_id := congrArg (fun t => t.1.app X) e.counit.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app X) e.counit.hom_inv_id }

/-- A right exact linear functor out of a product of 1-morphisms vanishes as soon as it vanishes
on products of objects. -/
private theorem isZero_obj_of_externalProduct {A₁ A₂ A B₁ B₂ B : TensorCatC k}
    {M : BimodCatC k A₁ B₁} {N : BimodCatC k A₂ B₂} {TA : TensorCatC.Product A₁ A₂ A}
    {TB : TensorCatC.Product B₁ B₂ B} {P : BimodCatC k A B}
    (e : BimodCatC.ExternalProduct M N TA TB P) {L : Type (w + 1)} [Category.{w} L]
    [Preadditive L] [Linear k L] [HasFiniteColimits L] {G : P.carrier ⥤ L}
    (hG : IsRightExactLinear k G)
    (h : ∀ m n, IsZero (G.obj ((e.functor.obj m).obj n))) (p : P.carrier) :
    IsZero (G.obj p) := by
  have : HasFiniteBiproducts L := HasFiniteBiproducts.of_hasFiniteCoproducts
  have := hasBinaryBiproducts_of_finite_biproducts L
  have h0 := natTrans_ext_of_isDeligneKellyProduct e.isDeligneKellyProduct hG hG
    (η := 𝟙 G) (η' := 0) fun m n => (h m n).eq_of_src _ _
  exact (IsZero.iff_id_eq_zero _).2 (congrArg (fun t => t.app p) h0)

/-- The evaluation and the coevaluation of a duality belong together. Let the identity of the unit
object of the dual be the sum of a morphism through `a'` and a morphism through `a''`. If `a ⊠ a''`
annihilates the evaluation and `a' ⊠ b` the coevaluation, then `b ⊗ a` is zero. -/
theorem Duality.isZero_tensor {A A' : TensorCatC k} (d : Duality A A') {a b : A.carrier}
    {a' a'' : A'.carrier} {p : 𝟙_ A'.carrier ⟶ a'} {i : a' ⟶ 𝟙_ A'.carrier}
    {q : 𝟙_ A'.carrier ⟶ a''} {j : a'' ⟶ 𝟙_ A'.carrier} (h : p ≫ i + q ≫ j = 𝟙 (𝟙_ A'.carrier))
    (hev : ∀ m : d.ev.carrier, IsZero (m ⊙ᵣ d.prodPresentation.functor.obj (a, a'')))
    (hcoev : ∀ n : d.coev.carrier, IsZero (d.prodPresentation'.functor.obj (a', b) ⊙ₗ n)) :
    IsZero (b ⊗ a) := by
  obtain ⟨W, T, T', U, U', I, J, Z, ⟨φ, -⟩, ⟨ψ, -⟩, ⟨ψ', -⟩, ⟨eI⟩, ⟨eJ⟩, ⟨c⟩, ⟨e⟩⟩ := d.zigzag
  let P := d.prodPresentation.functor
  let P' := d.prodPresentation'.functor
  have key (m : d.ev.carrier) (y x : A.carrier) (n : d.coev.carrier) :
      IsZero ((c.functor.functor.obj (b ⊙ₗ (eJ.functor.obj m).obj y)).obj
        ((eI.functor.obj x).obj n ⊙ᵣ a)) := by
    let n' := n ⊙ᵣ 𝟙_ (vect k).carrier
    let m' : d.ev.carrier := 𝟙_ (vect k).carrier ⊙ₗ m
    let w : A.carrier := b ⊗ y
    let xa : A.carrier := x ⊗ a
    let i₀ : I.carrier := (eI.functor.obj (𝟙_ A.carrier)).obj n'
    let t := T.functor.obj (xa, 𝟙_ d.prod'.carrier)
    let e₁ : (eI.functor.obj x).obj n ⊙ᵣ a ≅ t ⊙ₗ i₀ :=
      ((MonoidalRightAction.curriedAction _ _).flip.obj _).mapIso (ψ a).symm ≪≫
        (eI.rightIso x n a (𝟙_ (vect k).carrier)).symm ≪≫
          (eI.functor.mapIso (ρ_ xa).symm).app n' ≪≫
            (eI.functor.obj _).mapIso (λₗ n').symm ≪≫
              eI.leftIso xa (𝟙_ d.prod'.carrier) (𝟙_ A.carrier) n'
    let f₁ : b ⊙ₗ (eJ.functor.obj m).obj y ≅ (eJ.functor.obj m').obj w :=
      ((MonoidalLeftAction.curriedAction _ _).mapIso (ψ' b).symm).app _ ≪≫
        (eJ.leftIso (𝟙_ (vect k).carrier) b m y).symm
    -- the object in question as the value at `𝟙` of an additive functor on the dual
    let F : A'.carrier ⥤ Z.carrier := (Functor.curry.obj P).obj xa ⋙
      (MonoidalRightAction.curriedAction _ _).flip.obj m' ⋙
        eJ.functor.flip.obj (w ⊙ᵣ 𝟙_ A.carrier) ⋙ c.functor.functor.flip.obj i₀
    have hG := rexFunctors_comp k _ (eJ.isDeligneKellyProduct.rexBifunctor.2 (w ⊙ᵣ 𝟙_ A.carrier))
      (c.functor.isRightExactBilinear.2 i₀)
    have hF := rexFunctors_comp k _ (d.prodPresentation.isDeligneKellyProduct.rexBifunctor.1 xa)
      (rexFunctors_comp k _ (d.ev.rightAction_bilinear.2 m') hG)
    have h'' : IsZero (F.obj a'') := by
      have := hG.1
      refine Functor.map_isZero (eJ.functor.flip.obj (w ⊙ᵣ 𝟙_ A.carrier) ⋙
        c.functor.functor.flip.obj i₀) ((hev (m' ⊙ᵣ P.obj (x, 𝟙_ A'.carrier))).of_iso ?_)
      exact ((MonoidalRightAction.curriedAction _ _).flip.obj m').mapIso
        (P.mapIso (Iso.prod (Iso.refl xa) (λ_ a'').symm) ≪≫
          (Functor.Monoidal.μIso P (x, 𝟙_ A'.carrier) (a, a'')).symm) ≪≫ αᵣ m' _ _
    have h' : IsZero (F.obj a') := by
      let m₁ := m' ⊙ᵣ P.obj (xa, 𝟙_ A'.carrier)
      let t' := T.functor.obj (𝟙_ A.carrier, P'.obj (a', w))
      have h0 : IsZero (t' ⊙ₗ i₀) := by
        let u : A.carrier := 𝟙_ A.carrier ⊗ 𝟙_ A.carrier
        have := (eI.isDeligneKellyProduct.rexBifunctor.1 u).1
        have hn : IsZero (P'.obj (a', w) ⊙ₗ n') := (hcoev _).of_iso
          (((MonoidalLeftAction.curriedAction _ _).mapIso
            (P'.mapIso (Iso.prod (ρ_ a').symm (Iso.refl w)) ≪≫
              (Functor.Monoidal.μIso P' (a', b) (𝟙_ A'.carrier, y)).symm)).app n' ≪≫ αₗ _ _ n')
        exact ((eI.functor.obj u).map_isZero hn).of_iso
          (eI.leftIso (𝟙_ A.carrier) (P'.obj (a', w)) (𝟙_ A.carrier) n').symm
      let r : m' ⊙ᵣ P.obj (xa, a') ≅ m₁ ⊙ᵣ P.obj (𝟙_ A.carrier, a') :=
        ((MonoidalRightAction.curriedAction _ _).flip.obj m').mapIso
          (P.mapIso (Iso.prod (ρ_ xa).symm (λ_ a').symm) ≪≫
            (Functor.Monoidal.μIso P (xa, 𝟙_ A'.carrier) (𝟙_ A.carrier, a')).symm) ≪≫ αᵣ m' _ _
      let s : w ⊗ 𝟙_ A.carrier ≅ 𝟙_ A.carrier ⊗ w := ρ_ w ≪≫ (λ_ w).symm
      have := (c.functor.isRightExactBilinear.1 ((eJ.functor.obj m₁).obj (𝟙_ A.carrier))).1
      exact ((c.functor.functor.obj _).map_isZero h0).of_iso
        ((c.functor.functor.mapIso ((eJ.functor.mapIso r).app _ ≪≫ (eJ.functor.obj _).mapIso s ≪≫
          eJ.rightIso m₁ (𝟙_ A.carrier) _ w ≪≫
            ((MonoidalRightAction.curriedAction _ _).flip.obj _).mapIso (φ _ _ _).symm)).app i₀ ≪≫
          c.functor.balancing _ t' i₀)
    have h1 : IsZero (F.obj (𝟙_ A'.carrier)) := by
      have := hF.1
      rw [IsZero.iff_id_eq_zero, ← F.map_id, ← h, F.map_add, F.map_comp, F.map_comp,
        h'.eq_of_tgt (F.map p) 0, h''.eq_of_tgt (F.map q) 0, zero_comp, zero_comp, add_zero]
    exact h1.of_iso ((c.functor.functor.mapIso f₁).app _ ≪≫ (c.functor.functor.obj _).mapIso e₁ ≪≫
      (c.functor.balancing _ t i₀).symm ≪≫ (c.functor.functor.mapIso
        (((MonoidalRightAction.curriedAction _ _).flip.obj _).mapIso (T.functor.mapIso
          (Iso.prod (Iso.refl xa) (Functor.Monoidal.εIso d.prodPresentation'.functor)) ≪≫
            φ _ _ _) ≪≫ (eJ.rightIso m' w _ _).symm)).app i₀)
  have hc (j : J.carrier) (i : I.carrier) :
      IsZero ((c.functor.functor.obj (b ⊙ₗ j)).obj (i ⊙ᵣ a)) := by
    refine isZero_obj_of_externalProduct eI
      (G := (MonoidalRightAction.curriedAction _ _).obj a ⋙ c.functor.functor.obj (b ⊙ₗ j))
      (rexFunctors_comp k _ (I.rightAction_bilinear.1 a) (c.functor.isRightExactBilinear.1 _))
      (fun x n => ?_) i
    exact isZero_obj_of_externalProduct eJ
      (G := (MonoidalLeftAction.curriedAction _ _).obj b ⋙
        c.functor.functor.flip.obj ((eI.functor.obj x).obj n ⊙ᵣ a))
      (rexFunctors_comp k _ (J.leftAction_bilinear.1 b) (c.functor.isRightExactBilinear.2 _))
      (fun m y => key m y x n) j
  have hZ (z : Z.carrier) : IsZero (b ⊙ₗ (z ⊙ᵣ a)) :=
    c.isZero_obj_of_forall_isZero (G := (MonoidalRightAction.curriedAction _ _).obj a ⋙
        (MonoidalLeftAction.curriedAction _ _).obj b)
      (rexFunctors_comp k _ (Z.rightAction_bilinear.1 a) (Z.leftAction_bilinear.1 b))
      (fun j i => (hc j i).of_iso (((MonoidalLeftAction.curriedAction _ _).obj b).mapIso
        (Functor.RightLinear.μᵣIso (c.functor.functor.obj j) i a) ≪≫
        Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj (i ⊙ᵣ a)) b j)) z
  have := e.hom.isRightExactLinear.1
  let e₁ : 𝟙_ A.carrier ≅ e.hom.toFunctor.obj (e.inv.toFunctor.obj (𝟙_ A.carrier)) :=
    { hom := e.counit.inv.1.app (𝟙_ A.carrier)
      inv := e.counit.hom.1.app (𝟙_ A.carrier)
      hom_inv_id := congrArg (fun t => t.1.app (𝟙_ A.carrier)) e.counit.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app (𝟙_ A.carrier)) e.counit.hom_inv_id }
  exact (e.hom.toFunctor.map_isZero (hZ (e.inv.toFunctor.obj (𝟙_ A.carrier)))).of_iso
    (whiskerLeftIso b ((λ_ a).symm ≪≫ whiskerRightIso e₁ a ≪≫
      Functor.RightLinear.μᵣIso e.hom.toFunctor _ a) ≪≫
      Functor.LeftLinear.μₗIso e.hom.toFunctor b _)

/-- The evaluation of a duality annihilates no object: if `a ⊠ 𝟙` acts by zero on it, then `a` is
zero. -/
theorem Duality.isZero_of_forall_isZero_ev {A A' : TensorCatC k} (d : Duality A A')
    {a : A.carrier} (h : ∀ m : d.ev.carrier,
      IsZero (m ⊙ᵣ d.prodPresentation.functor.obj (a, 𝟙_ A'.carrier))) : IsZero a := by
  have : HasZeroObject A'.carrier := hasZeroObject_of_hasInitial_object
  obtain ⟨o, ho⟩ : ∃ o : A'.carrier, IsZero o := HasZeroObject.zero
  refine (d.isZero_tensor (b := 𝟙_ A.carrier) (a' := o) (p := 0) (i := 0) (q := 𝟙 _) (j := 𝟙 _)
    (by simp) h fun n => ?_).of_iso (λ_ a).symm
  have h1 := (d.prodPresentation'.isDeligneKellyProduct.rexBifunctor.2 (𝟙_ A.carrier)).1
  have h2 := (d.coev.leftAction_bilinear.2 n).1
  exact ((MonoidalLeftAction.curriedAction _ _).flip.obj n).map_isZero
    (((Functor.curry.obj d.prodPresentation'.functor).flip.obj (𝟙_ A.carrier)).map_isZero ho)

/-- Non-examples: `vect k` and the zero tensor category are not dual, in either order. -/
theorem Duality.isEmpty_vect_zero (k : Type w) [Field k] :
    IsEmpty (Duality (vect k) (zero k)) ∧ IsEmpty (Duality (zero k) (vect k)) :=
  ⟨⟨fun d => not_isZero_unit_vect k (d.isZero_of_isZero_dual (isZero_obj_zero k) _)⟩,
    ⟨fun d => not_isZero_unit_vect k (d.isZero_dual_of_isZero (isZero_obj_zero k) _)⟩⟩

variable (k)

/-- `vect k` is dual to itself, with identities as evaluation and coevaluation. -/
noncomputable def vectDuality : Duality (vect k) (vect k) where
  prod := vect k
  prodPresentation := vectProduct k
  prod' := vect k
  prodPresentation' := vectProduct k
  ev := BimodCatC.regular (vect k)
  coev := BimodCatC.regular (vect k)
  zigzag :=
    ⟨vect k, vectProduct k, vectProduct k, vectProduct k, vectProduct k,
      BimodCatC.regular (vect k), BimodCatC.regular (vect k), BimodCatC.regular (vect k),
      vectProduct_isAssociative k, vectProduct_isRightUnit k, vectProduct_isLeftUnit k,
      ⟨BimodCatC.ExternalProduct.regular (vectProduct k)⟩,
      ⟨BimodCatC.ExternalProduct.regular (vectProduct k)⟩,
      ⟨BimodCatC.Composite.leftUnit (BimodCatC.regular (vect k))⟩,
      ⟨Bicategory.Equivalence.id _⟩⟩
  zigzag' :=
    ⟨vect k, vectProduct k, vectProduct k, vectProduct k, vectProduct k,
      BimodCatC.regular (vect k), BimodCatC.regular (vect k), BimodCatC.regular (vect k),
      vectProduct_isAssociative k, vectProduct_isRightUnit k, vectProduct_isLeftUnit k,
      ⟨BimodCatC.ExternalProduct.regular (vectProduct k)⟩,
      ⟨BimodCatC.ExternalProduct.regular (vectProduct k)⟩,
      ⟨BimodCatC.Composite.leftUnit (BimodCatC.regular (vect k))⟩,
      ⟨Bicategory.Equivalence.id _⟩⟩

/-- `vect k` is fully dualizable, and its dual is `vect k`. -/
noncomputable def vectFullDualizability : (vect k).FullDualizability where
  dual := vect k
  duality := vectDuality k
  chains := ⟨⟨_, BimodCatC.AdjunctionChain.refl_hasAdjointChains (vect k)⟩,
    ⟨_, BimodCatC.AdjunctionChain.refl_hasAdjointChains (vect k)⟩⟩

variable {k}

/-- In a full dualizability the evaluation and the coevaluation are 2-dualizable. -/
theorem FullDualizability.isTwoDualizable {A : TensorCatC k} (d : A.FullDualizability) :
    d.duality.ev.IsTwoDualizable ∧ d.duality.coev.IsTwoDualizable :=
  have ⟨⟨e, he⟩, c, hc⟩ := d.chains
  ⟨e.isTwoDualizable he, c.isTwoDualizable hc⟩

/-- The dual in a full dualizability of `vect k` is not zero. -/
theorem FullDualizability.exists_not_isZero_dual (d : (vect k).FullDualizability) :
    ∃ X : d.dual.carrier, ¬ IsZero X := by
  by_contra! h
  exact not_isZero_unit_vect k (d.duality.isZero_of_isZero_dual h _)

end TensorCatC

namespace TensorCatC

/-- Non-example: the vector spaces over an infinite extension of `k` are not fully dualizable. -/
theorem isEmpty_fullDualizability_extensionModules {K : Type w} [Field K] [Algebra k K]
    (hK : ¬ Module.Finite k K) : IsEmpty (extensionModules k K).FullDualizability :=
  ⟨fun d => by
    obtain ⟨⟨G, a, -, -⟩, -⟩ := d.isTwoDualizable.1
    exact not_isZero_unit_extensionModules k K
      (d.duality.isZero_of_infinite_extension a hK (extensionScalars k K) _)⟩

/-- Over every field some tensor category is not fully dualizable. -/
theorem exists_isEmpty_fullDualizability (k : Type w) [Field k] :
    ∃ A : TensorCatC k, IsEmpty A.FullDualizability :=
  ⟨_, isEmpty_fullDualizability_extensionModules (not_finite_ratFunc k)⟩

/-- A duality alone does not make the coevaluation 2-dualizable: over the field with two
elements the vector spaces graded by the group of order two have a duality without this. -/
theorem Duality.exists_not_isTwoDualizable_coev :
    ∃ (A A' : TensorCatC (ZMod 2)) (d : Duality A A'), ¬ d.coev.IsTwoDualizable := by
  let C := FinTensorCat.vecG (ZMod 2)
    (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)
  have hC : IsSemisimple C.carrier := (VecG.isFusion (k := ZMod 2) (ω := 1)).toIsSemisimple
  have hD : IsSemisimple C.mop.carrier := C.isSemisimple_mop
  obtain ⟨E, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C C.mop
  obtain ⟨E', ⟨P'⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.mop C
  have : IsSemisimple E.carrier := P.isSemisimple
  have : IsSemisimple P.evaluation.carrier := hC
  exact ⟨_, _, dualityFinToCatC C P P', not_isTwoDualizable_evaluation_vecG
    Multiplicative.toAdd (fun _ _ => rfl) (g := Multiplicative.ofAdd 1) one_ne_zero P⟩

/-- A duality need not underlie a full dualizability: that of the graded vector spaces of the
group of order two over the field with two elements does not. -/
theorem Duality.exists_not_fullDualizability :
    ∃ (A A' : TensorCatC (ZMod 2)) (d : Duality A A'),
      ∀ F : A.FullDualizability, (⟨F.dual, F.duality⟩ : Σ B, Duality A B) ≠ ⟨A', d⟩ := by
  obtain ⟨A, A', d, hd⟩ := Duality.exists_not_isTwoDualizable_coev
  refine ⟨A, A', d, fun F h => hd ?_⟩
  obtain ⟨B, dB, hF⟩ := F
  cases h
  exact hF.2.elim fun c hc => c.isTwoDualizable hc

/-- Non-example, 2-dualizable but not 3-dualizable: the vector spaces over the field with two
elements graded by the group of order two, finite and not separable, have a duality whose
evaluation and coevaluation lie in chains of adjunctions and which is no full dualizability. -/
theorem Duality.exists_adjunctionChains_not_fullDualizability :
    ∃ (A A' : TensorCatC (ZMod 2)) (d : Duality A A'),
      Nonempty (BimodCatC.AdjunctionChain d.ev) ∧ Nonempty (BimodCatC.AdjunctionChain d.coev) ∧
        ∀ F : A.FullDualizability, (⟨F.dual, F.duality⟩ : Σ B, Duality A B) ≠ ⟨A', d⟩ := by
  obtain ⟨A, A', d, hev, hcoev, hd⟩ := exists_duality_adjunctionChains_not_isTwoDualizable
  refine ⟨A, A', d, hev, hcoev, fun F h => hd ?_⟩
  obtain ⟨B, dB, hF⟩ := F
  cases h
  exact hF.2.elim fun c hc => c.isTwoDualizable hc

end TensorCatC

namespace BimodCatC
/-- For regular left modules one level of adjoints amounts to infinite chains: some regular left
module is 2-dualizable exactly when some lies in an infinite chain of adjunctions with units and
counits in infinite chains again, as fully dualizable 1-morphisms do. -/
theorem exists_isTwoDualizable_iff_exists_adjunctionChain [IsAlgClosed k] [CharZero k]
    (Ψ : TensorCatC k) :
    (∃ M : BimodCatC k (TensorCatC.vect k) Ψ, M.IsLeftRegular ∧ M.IsTwoDualizable) ↔
      ∃ M : BimodCatC k (TensorCatC.vect k) Ψ, M.IsLeftRegular ∧
        ∃ c : AdjunctionChain M, c.HasAdjointChains :=
  ⟨fun ⟨_, hM, h⟩ =>
    have hm := isMultifusion_of_isTwoDualizable hM h
    let C : FinTensorCat.{w, w, w + 1} k :=
      { carrier := Ψ.carrier
        isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
        tensor_bilinear := Ψ.tensor_bilinear
        rigid := hm.rigid }
    exists_isLeftRegular_adjunctionChain C (IsMultifusion.isSeparable_of_charZero k Ψ.carrier),
    fun ⟨M, hM, c, hc⟩ => ⟨M, hM, c.isTwoDualizable hc⟩⟩

end BimodCatC

/-- Example: the graded vector spaces of `{1, -1}` over `ℚ` are fully dualizable, and their
regular left module is 2-dualizable, with a right and a left adjoint back to `vect ℚ`. -/
theorem TensorCatC.gradedTwo_fullDualizability_and_isTwoDualizable :
    Nonempty TensorCatC.gradedTwo.FullDualizability ∧
      ∃ M : BimodCatC ℚ (TensorCatC.vect ℚ) TensorCatC.gradedTwo,
        M.IsLeftRegular ∧ M.IsTwoDualizable ∧
          (∃ G, Nonempty (BimodCatC.Adjunction M G)) ∧
            ∃ G, Nonempty (BimodCatC.Adjunction G M) := by
  have : IsMultifusion ℚ TensorCatC.gradedTwo.carrier :=
    (VecG.isFusion (k := ℚ) (ω := (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ))).toIsMultifusion
  obtain ⟨d, M, hM, hM'⟩ :=
    fullDualizability_and_isTwoDualizable_of_isMultifusion TensorCatC.gradedTwo
  obtain ⟨⟨G', a', -⟩, G, a, -⟩ := And.symm hM'
  exact ⟨d, M, hM, hM', ⟨G, ⟨a⟩⟩, G', ⟨a'⟩⟩

/-- The field of the source: over `ℂ` the graded vector spaces of `{1, -1}` are a fully
dualizable object with nonzero unit and 2-dualizable regular left module, and some tensor
category is not fully dualizable. -/
theorem TensorCatC.exists_fullDualizability_complex :
    (∃ A : TensorCatC ℂ, ¬ IsZero (𝟙_ A.carrier) ∧ Nonempty A.FullDualizability ∧
      ∃ M : BimodCatC ℂ (TensorCatC.vect ℂ) A, M.IsLeftRegular ∧ M.IsTwoDualizable) ∧
    ∃ A : TensorCatC ℂ, IsEmpty A.FullDualizability := by
  let C := FinTensorCat.vecG ℂ (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ)
  have : EssentiallySmall.{0} C.carrier :=
    (essentiallySmall_iff _).2 ⟨VecG.small_skeleton _, inferInstance⟩
  let A := TensorCatC.ofFinTensorCat C
  have hA : IsFusion ℂ A.carrier :=
    VecG.isFusion (k := ℂ) (ω := (1 : groupCohomology.mulCocycles₃ ℤˣ ℂˣ))
  have : IsMultifusion ℂ A.carrier := hA.toIsMultifusion
  exact ⟨⟨A, hA.simple_unit.not_isZero,
    fullDualizability_and_isTwoDualizable_of_isMultifusion A⟩,
    TensorCatC.exists_isEmpty_fullDualizability ℂ⟩

/-- The link with the 3-category of finite tensor categories: dual finite tensor categories are dual
here. Source and target of 1-morphisms are exchanged, and with them the two products. -/
theorem TensorCatC.Duality.exists_of_finTensorCat {k : Type w} [Field k]
    {C D : FinTensorCat.{w, w, w + 1} k} (d : FinTensorCat.Duality C D) :
    ∃ e : TensorCatC.Duality (finToCatC C) (finToCatC D),
      e.prod = finToCatC d.prod' ∧ e.prod' = finToCatC d.prod :=
  ⟨SharedLemmasB.FiniteDuality.duality d, rfl, rfl⟩

/-- A finite tensor category that is fully dualizable in the 3-category of finite tensor categories
is fully dualizable here. -/
theorem TensorCatC.FullDualizability.nonempty_of_finTensorCat {k : Type w} [Field k]
    (C : FinTensorCat.{w, w, w + 1} k) (h : Nonempty C.FullDualizability) :
    Nonempty (finToCatC C).FullDualizability :=
  h.map SharedLemmasB.FiniteDuality.fullDualizability

end HigherFusion
