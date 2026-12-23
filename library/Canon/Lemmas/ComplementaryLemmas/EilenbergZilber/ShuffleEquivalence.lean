import Canon.Lemmas.ComplementaryLemmas.EilenbergZilber.Models
import Canon.Lemmas.StatementNotions.ChainPairing.ShuffleMap

/-!
# The theorem of Eilenberg and Zilber

The shuffle map from the tensor product of the chains on two simplicial sets to the chains on their
product is a homotopy equivalence.

## Main results

* `ComplementaryLemmas.EilenbergZilber.exists_homotopyEquiv_shuffleMap`: the theorem.
-/

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open StatementNotions StatementNotions.ChainPairing ChainFactorization FieldTheoryResults.BlobAction
open ChainFactorization.EilenbergZilber (ezHom)

universe u

noncomputable section

namespace ComplementaryLemmas.EilenbergZilber

variable {R : Type u} [CommRing R]

/-! ### Contractible complexes are exact -/

section Exact

variable {X : ChainComplex (ModuleCat.{u} R) ℕ} {ε : X ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)}
  {η : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ X}

/-- An augmented complex that contracts to the unit complex is exact in degree zero. -/
theorem exists_d_eq_zero (h : Homotopy (ε ≫ η) (𝟙 X)) (y : X.X 0) (hy : ε.f 0 y = 0) :
    ∃ x, X.d 1 0 x = y := by
  have e := h.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at e
  have e' : η.f 0 (ε.f 0 y) = X.d 1 0 (h.hom 0 1 y) + y := congr(ModuleCat.Hom.hom $e y)
  refine ⟨-h.hom 0 1 y, ?_⟩
  rw [map_neg]
  rw [hy, map_zero] at e'
  exact neg_eq_of_add_eq_zero_right e'.symm

/-- A complex that contracts to the unit complex is exact in positive degrees. -/
theorem exists_d_eq_succ (h : Homotopy (ε ≫ η) (𝟙 X)) {m : ℕ} (y : X.X (m + 1))
    (hy : X.d (m + 1) m y = 0) : ∃ x, X.d (m + 2) (m + 1) x = y := by
  have e := h.comm (m + 1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
  have e' : η.f (m + 1) (ε.f (m + 1) y) = h.hom m (m + 1) (X.d (m + 1) m y) +
    X.d (m + 2) (m + 1) (h.hom (m + 1) (m + 2) y) + y := congr(ModuleCat.Hom.hom $e y)
  have h0 : ε.f (m + 1) = 0 := (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
    (𝟙_ (ModuleCat.{u} R)) (m + 1) m.succ_ne_zero).eq_of_tgt _ _
  refine ⟨-h.hom (m + 1) (m + 2) y, ?_⟩
  rw [map_neg]
  rw [hy, map_zero, h0, zero_add] at e'
  exact neg_eq_of_add_eq_zero_right (e'.symm.trans (map_zero (η.f (m + 1)).hom))

end Exact

/-! ### Lifts on models -/

section Lifts

variable {K L : SSet.{u} × SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ}

/-- The degree zero part of a natural augmentation. -/
def augmentationZero (ε : L ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))) :
    (functorComplex L).X 0 ⟶
      (Functor.const _).obj ((𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)).X 0) :=
  Functor.whiskerRight ε (HomologicalComplex.eval _ _ 0)

/-- Natural maps from complexes that are free on models lift along complexes that are contractible
on models. -/
theorem hasLifts_functorComplex (hK : ∀ n, IsFreeOnModels (K ⋙ HomologicalComplex.eval _ _ n))
    (ε : L ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)))
    (hε : ∀ p q : ℕ, ∃ η : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ L.obj (Δ[p], Δ[q]),
      η ≫ ε.app _ = 𝟙 _ ∧ Nonempty (Homotopy (ε.app _ ≫ η) (𝟙 _))) :
    HasLifts (functorComplex K) (functorComplex L) (augmentationZero ε) where
  lift_aug f := hK 0 (augmentationZero ε) (0 : _ ⟶ (functorComplex L).X 0) (fun p q y _ => by
    obtain ⟨η, hη, -⟩ := hε p q
    exact ⟨η.f 0 y, congr(ModuleCat.Hom.hom (HomologicalComplex.Hom.f $hη 0) y)⟩) f comp_zero
  lift_zero {n} f hf := hK n ((functorComplex L).d 1 0) (augmentationZero ε) (fun p q y hy => by
    obtain ⟨η, -, ⟨h⟩⟩ := hε p q
    exact exists_d_eq_zero h y hy) f hf
  lift_succ {n m} f hf := hK n ((functorComplex L).d (m + 2) (m + 1))
    ((functorComplex L).d (m + 1) m) (fun p q y hy => by
      obtain ⟨η, -, ⟨h⟩⟩ := hε p q
      exact exists_d_eq_succ h y hy) f hf

end Lifts

/-! ### The theorem -/

variable (R) in
/-- The augmentation of the chains on products. -/
def prodAugmentation : prodChains R ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))
    where
  app T := augmentation R (T.1 ⊗ T.2)
  naturality _ _ φ := (chainComplexMap_augmentation R (φ.1 ⊗ₘ φ.2)).trans (Category.comp_id _).symm

variable (R) in
/-- The augmentation of the tensor products of chains. -/
def tensorAugmentation :
    tensorChains R ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)) where
  app T := (augmentation R T.1 ⊗ₘ augmentation R T.2) ≫ (λ_ _).hom
  naturality _ _ φ := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
    exact (tensorHom_comp_tensorHom _ _ _ _).trans (congrArg₂ (· ⊗ₘ ·)
      (chainComplexMap_augmentation R φ.1) (chainComplexMap_augmentation R φ.2))

/-- The chains on a product of simplices contract to the unit complex. -/
theorem exists_contraction_prodChains (p q : ℕ) :
    ∃ η : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ (prodChains R).obj (Δ[p], Δ[q]),
      η ≫ (prodAugmentation R).app _ = 𝟙 _ ∧
        Nonempty (Homotopy ((prodAugmentation R).app _ ≫ η) (𝟙 _)) :=
  ⟨_, unitHom_augmentation R _, ⟨augmentationHomotopy R
    (prodContraction (simplexContraction p) (simplexContraction q))⟩⟩

/-- The tensor product of two contractions. -/
theorem exists_contraction_tensorHom {X Y : ChainComplex (ModuleCat.{u} R) ℕ}
    {ε : X ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)} {η : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ X}
    {ε' : Y ⟶ 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ)}
    {η' : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ Y} (hη : η ≫ ε = 𝟙 _) (hη' : η' ≫ ε' = 𝟙 _)
    (h : Homotopy (ε ≫ η) (𝟙 X)) (h' : Homotopy (ε' ≫ η') (𝟙 Y)) :
    ((λ_ _).inv ≫ (η ⊗ₘ η')) ≫ (ε ⊗ₘ ε') ≫ (λ_ _).hom = 𝟙 _ ∧
      Nonempty (Homotopy (((ε ⊗ₘ ε') ≫ (λ_ _).hom) ≫ (λ_ _).inv ≫ (η ⊗ₘ η')) (𝟙 (X ⊗ Y))) := by
  constructor
  · rw [Category.assoc, tensorHom_comp_tensorHom_assoc, hη, hη', id_tensorHom_id, Category.id_comp,
      Iso.inv_hom_id]
  · have h1 : Homotopy ((ε ≫ η) ▷ Y) (𝟙 X ▷ Y) := whiskerRightHomotopy h Y
    have h2 : Homotopy (X ◁ (ε' ≫ η')) (X ◁ 𝟙 Y) :=
      HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 X) h' (curriedTensor (ModuleCat.{u} R))
        (.down ℕ)
    refine ⟨(Homotopy.ofEq ?_).trans ((h1.comp h2).trans (Homotopy.ofEq ?_))⟩
    · rw [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, tensorHom_def]
    · rw [id_whiskerRight, whiskerLeft_id, Category.comp_id]

/-- The tensor product of the chains on two simplices contracts to the unit complex. -/
theorem exists_contraction_tensorChains (p q : ℕ) :
    ∃ η : 𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ) ⟶ (tensorChains R).obj (Δ[p], Δ[q]),
      η ≫ (tensorAugmentation R).app _ = 𝟙 _ ∧
        Nonempty (Homotopy ((tensorAugmentation R).app _ ≫ η) (𝟙 _)) :=
  ⟨_, exists_contraction_tensorHom (unitHom_augmentation R _) (unitHom_augmentation R _)
    (augmentationHomotopy R (simplexContraction p)) (augmentationHomotopy R (simplexContraction q))⟩

variable (R) in
/-- The shuffle map is the pairing of chains of the product of simplices. -/
theorem shuffleMap_eq (K L : SSet.{u}) :
    shuffleMap R K L = ezHom R (fun _ => prodSimplex) map_prodSimplex :=
  pairing_ext fun h x y => by rw [shuffleMap, pairing_pairingHom, chainLift_shuffleChain R h]

variable (R) in
/-- The shuffle map is natural. -/
def shuffle : tensorChains R ⟶ prodChains R where
  app T := shuffleMap R T.1 T.2
  naturality T T' φ := by
    rw [shuffleMap_eq, shuffleMap_eq]
    exact (ezHom_natural R _ map_prodSimplex _ map_prodSimplex φ.1 φ.2 (φ.1 ⊗ₘ φ.2)
      fun _ _ _ => rfl).symm

/-- A natural chain map as a chain map of functors. -/
def functorComplexMap {T V : Type*} [Category T] [Category V] [Preadditive V]
    {K L : T ⥤ ChainComplex V ℕ} (φ : K ⟶ L) : functorComplex K ⟶ functorComplex L where
  f n := Functor.whiskerRight φ (HomologicalComplex.eval V _ n)
  comm' i j _ := by
    ext t
    exact (φ.app t).comm i j

/-- The augmentation vanishes on boundaries. -/
theorem d_augmentationZero {L : SSet.{u} × SSet.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ}
    (ε : L ⟶ (Functor.const _).obj (𝟙_ (ChainComplex (ModuleCat.{u} R) ℕ))) :
    (functorComplex L).d 1 0 ≫ augmentationZero ε = 0 := by
  refine NatTrans.ext (funext fun T => ?_)
  refine ((ε.app T).comm 1 0).symm.trans ?_
  exact (congrArg ((ε.app T).f 1 ≫ ·) ((HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
    (𝟙_ (ModuleCat.{u} R)) 1 one_ne_zero).eq_of_src _ 0)).trans comp_zero

variable (R) in
/-- **The theorem of Eilenberg and Zilber.**  The shuffle map is a homotopy equivalence. -/
theorem exists_homotopyEquiv_shuffleMap (K L : SSet.{u}) :
    ∃ e : HomotopyEquiv (K.chainComplex (ModuleCat.of R R) ⊗ L.chainComplex (ModuleCat.of R R))
      ((K ⊗ L).chainComplex (ModuleCat.of R R)), e.hom = shuffleMap R K L := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv
    (hasLifts_functorComplex (R := R) isFreeOnModels_tensorChains (tensorAugmentation R)
      exists_contraction_tensorChains)
    (hasLifts_functorComplex (R := R) isFreeOnModels_prodChains (prodAugmentation R)
      exists_contraction_prodChains)
    (hasLifts_functorComplex (R := R) isFreeOnModels_prodChains (tensorAugmentation R)
      exists_contraction_tensorChains)
    (d_augmentationZero _) (functorComplexMap (shuffle R)) (by
      refine NatTrans.ext (funext fun T => ?_)
      refine Eq.trans ?_ (congrArg (HomologicalComplex.Hom.f · 0)
        (ezHom_augmentation R (fun _ => prodSimplex (K := T.1) (L := T.2)) map_prodSimplex))
      rw [← shuffleMap_eq]
      rfl)
  exact ⟨((evaluation _ _).obj (K, L)).mapHomotopyEquiv e, by
    have := congr(((evaluation _ _).obj (K, L)).mapHomologicalComplex _ |>.map $he)
    exact this⟩

end ComplementaryLemmas.EilenbergZilber
