import Canon.CategoryTheory.Bicategory.Linear.DeligneMonoidal.Sanity
import Canon.CategoryTheory.Bicategory.Monoidal.Presentation
import Canon.HandleCalculus.CompletedTensor
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.EndValues
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Structure
import Canon.Lemmas.HandleCalculus.CompletedTensor.AlgebraModel
import Canon.Lemmas.TensorCat.RetractExtension
import Canon.CategoryTheory.Bicategory.Linear.TwoVect.Sanity
import Canon.Lemmas.TensorCat.ZeroCat
import Canon.TensorCat.DeligneIdempotent.Sanity

/-!
# Tests of the completed tensor product on Cauchy complete linear categories

For pure tensors: `Hom ⊗ₖ Hom ≃ Hom`, vanishing of a pure tensor and of a product of 2-cells,
bilinearity; the products with an equivalence and with its inverse compose to the identity; the
projection to the first factor has no pure tensors.  For a symmetric monoidal structure: the
endomorphisms of the generator of the unit are a line and `1 ⊠ 1` is not zero; the maps from the
generator see the unit category as finite-dimensional vector spaces and `x ↦ 1 ⊠ x` is fully
faithful; there is such a structure over every field, in which the braiding exchanges the factors;
the completed product has its universal property and is unique up to equivalence, and so are the
braiding and the syllepsis; the completed product of two algebras is their tensor product;
`Vect ^ ℕ`, with its infinitely many blocks, is one of the categories multiplied.
-/

namespace HandleCalculus.CompletedTensor

universe u

noncomputable section

open CategoryTheory Limits CategoryTheory.Bicategory TensorProduct
open scoped CategoryTheory.Prod

variable {k : Type u} [Field k] {S : TensorAssociator (TwoVect.{u, u, u + 1} k)}
  (B : CompletedBox S) {C D : TwoVect.{u, u, u + 1} k}

/-- The dimension of `Hom(x ⊠ y, x' ⊠ y')` is the product of the dimensions of `Hom(x, x')` and
`Hom(y, y')`. -/
theorem CompletedBox.finrank_hom (x x' : Ob C) (y y' : Ob D) :
    Module.finrank k (B.pure x y ⟶ B.pure x' y') =
      Module.finrank k (x ⟶ x') * Module.finrank k (y ⟶ y') :=
  (B.isCompletedProduct C D).finrank_hom x x' y y'

/-- A pure tensor of morphisms vanishes exactly when one of its factors does. -/
theorem CompletedBox.pureHom_eq_zero_iff {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    B.pureHom f g = 0 ↔ f = 0 ∨ g = 0 :=
  (B.isCompletedProduct C D).map_eq_zero_iff f g

/-- A pure tensor of objects is zero exactly when one of its factors is. -/
theorem CompletedBox.isZero_pure_iff (x : Ob C) (y : Ob D) :
    IsZero (B.pure x y) ↔ IsZero x ∨ IsZero y := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero,
    ← B.pureHom_eq_zero_iff (𝟙 x) (𝟙 y)]
  exact ⟨fun h => ((B.box C D).map_id (x, y)).trans h,
    fun h => ((B.box C D).map_id (x, y)).symm.trans h⟩

/-- Pure tensors are linear in the first variable. -/
theorem CompletedBox.pureHom_smul_left (a : k) {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x')
    (g : y ⟶ y') : B.pureHom (a • f) g = a • B.pureHom f g :=
  (B.isCompletedProduct C D).map_smul_left a f g

/-- Pure tensors are additive in the second variable. -/
theorem CompletedBox.pureHom_add_right {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x')
    (g g' : y ⟶ y') : B.pureHom f (g + g') = B.pureHom f g + B.pureHom f g' :=
  (B.isCompletedProduct C D).map_add_right f g g'

/-- Every object of the tensor product is a direct summand of a finite sum of pure tensors, and
idempotents of the tensor product split. -/
theorem CompletedBox.exists_retract_pure (Z : Ob (S.tensorObj C D)) :
    ∃ (n : ℕ) (x : Fin n → Ob C) (y : Fin n → Ob D) (into : ∀ i, Z ⟶ B.pure (x i) (y i))
      (back : ∀ i, B.pure (x i) (y i) ⟶ Z), ∑ i, into i ≫ back i = 𝟙 Z :=
  (B.isCompletedProduct C D).exists_retract Z

/-- A 2-cell out of `C ⊗ D` is determined by its components at the pure tensors. -/
theorem CompletedBox.cell_ext_pure {E : TwoVect.{u, u, u + 1} k} {F G : S.tensorObj C D ⟶ E}
    {η θ : F ⟶ G} (h : ∀ (x : Ob C) (y : Ob D),
      cellApp η (B.pure x y) = cellApp θ (B.pure x y)) : η = θ :=
  cell_eq (((B.isCompletedProduct C D).bijective_whiskerLeft (linFunctor F) (linFunctor G)).1
    (NatTrans.ext (funext fun p => h p.1 p.2)))

include B in
/-- Property. The product with a zero category is a zero category. -/
theorem CompletedBox.isZero_of_forall_isZero (hC : ∀ x : Ob C, IsZero x)
    (z : Ob (S.tensorObj C D)) : IsZero z := by
  obtain ⟨n, x, y, into, back, h⟩ := B.exists_retract_pure z
  rw [IsZero.iff_id_eq_zero, ← h]
  exact Finset.sum_eq_zero fun i _ => by
    rw [((B.isZero_pure_iff _ _).2 (Or.inl (hC (x i)))).eq_of_tgt (into i) 0, zero_comp]

include B in
/-- Property. A product of 2-cells is zero exactly when one of the factors is: the product of
2-cells is fixed by its values at pure tensors. -/
theorem CompletedBox.map₂_eq_zero_iff {C' D' : TwoVect.{u, u, u + 1} k} {F F' : C ⟶ C'}
    {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G') :
    (∀ z : Ob (S.tensorObj C D), (cellApp (S.tensor.map₂ (η ×ₘ θ)) z :
        (linFunctor (S.tensorHom F G)).obj z ⟶ (linFunctor (S.tensorHom F' G')).obj z) = 0) ↔
      (∀ x, cellApp η x = 0) ∨ ∀ y, cellApp θ y = 0 := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hc
    have e := B.boxMap_map₂ η θ x y
    rw [h, zero_comp] at e
    have h0 : B.pureHom (cellApp η x) (cellApp θ y) = 0 :=
      (cancel_epi ((B.boxMap F G).hom.app (x, y))).1 (e.symm.trans comp_zero.symm)
    exact ((B.pureHom_eq_zero_iff _ _).1 h0).elim hx hy
  · intro h z
    obtain ⟨n, x, y, into, back, hz⟩ := B.exists_retract_pure z
    have : (linFunctor (S.tensorHom F G)).Additive := inferInstance
    let T : S.tensorHom F G ⟶ S.tensorHom F' G' := S.tensor.map₂ (η ×ₘ θ)
    have nat := T.hom.toNatTrans.naturality
    have h0 : ∀ i, cellApp T (B.pure (x i) (y i)) = 0 := fun i => by
      have h1 : B.pureHom (cellApp η (x i)) (cellApp θ (y i)) = 0 :=
        (B.pureHom_eq_zero_iff _ _).2 (h.imp (fun h => h _) (fun h => h _))
      have e := (B.boxMap_map₂ η θ (x i) (y i)).trans
        ((congrArg _ h1).trans comp_zero)
      exact (cancel_mono ((B.boxMap F' G').hom.app (x i, y i))).1 (e.trans zero_comp.symm)
    have : ∀ i, (linFunctor (S.tensorHom F G)).map (into i ≫ back i) ≫
        cellApp T z = 0 := fun i => by
      rw [Functor.map_comp, Category.assoc]
      refine (congrArg (_ ≫ ·) (nat (back i))).trans ?_
      refine (congrArg (_ ≫ ·) (congrArg (· ≫ _) (h0 i))).trans ?_
      exact (congrArg (_ ≫ ·) zero_comp).trans comp_zero
    calc cellApp T z
        = (linFunctor (S.tensorHom F G)).map (𝟙 z) ≫ cellApp T z := by
          rw [CategoryTheory.Functor.map_id]; exact (Category.id_comp _).symm
      _ = 0 := by
          rw [← hz, Functor.map_sum, Preadditive.sum_comp]
          exact Finset.sum_eq_zero fun i _ => this i

/-- Property. For an equivalence `e` the identifications of `e ⊗ 1` and `e⁻¹ ⊗ 1` on pure tensors
compose to the one that the unit `1 ≅ e ≫ e⁻¹` induces. -/
theorem CompletedBox.mapPure_equivalence {C' : TwoVect.{u, u, u + 1} k} (e : C ≌ C') (x : Ob C)
    (y : Ob D) :
    (linFunctor (S.tensorHom e.inv (𝟙 D))).map (B.mapPure e.hom (𝟙 D) x y).hom ≫
        (B.mapPure e.inv (𝟙 D) ((linFunctor e.hom).obj x) y).hom =
      cellApp ((tensorator S.tensor e.hom e.inv (𝟙 D) (𝟙 D)).hom ≫
          S.tensor.map₂ (e.unit.inv ×ₘ (λ_ (𝟙 D)).hom) ≫ (S.tensorIdIso C D).hom) (B.pure x y) ≫
        B.pureHom (cellApp e.unit.hom x) (𝟙 y) := by
  have h1 := B.boxMap_comp e.hom e.inv (𝟙 D) (𝟙 D) x y
  have h2 := B.boxMap_map₂ e.unit.inv (λ_ (𝟙 D)).hom x y
  have h3 := B.boxMap_id C D x y
  have h4 : cellApp e.unit.inv x ≫ cellApp e.unit.hom x = 𝟙 _ :=
    congrArg (fun t : e.hom ≫ e.inv ⟶ e.hom ≫ e.inv => cellApp t x) e.unit.inv_hom_id
  refine h1.symm.trans ?_
  show _ = (_ ≫ _ ≫ cellApp (S.tensorIdIso C D).hom (B.pure x y)) ≫ _
  have h6 : (B.box C D).map (cellApp e.unit.inv x ×ₘ cellApp (λ_ (𝟙 D)).hom y) ≫
      B.pureHom (cellApp e.unit.hom x) (𝟙 y) = 𝟙 _ :=
    ((B.box C D).map_comp _ _).symm.trans ((congrArg (B.box C D).map
      (Prod.ext h4 (Category.comp_id (𝟙 y)))).trans ((B.box C D).map_id _))
  rw [h3]
  refine Eq.trans ?_ (congrArg (fun t => (_ ≫ t) ≫ _) h2.symm)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h6.symm)).trans
    (Category.assoc _ _ _).symm

/-- A 1-cell out of `C ⊗ D` is determined, up to isomorphism, by its restriction to pure
tensors. -/
theorem CompletedBox.nonempty_iso_of_box_iso {E : TwoVect.{u, u, u + 1} k}
    {F G : S.tensorObj C D ⟶ E} (i : B.box C D ⋙ linFunctor F ≅ B.box C D ⋙ linFunctor G) :
    Nonempty (F ≅ G) := by
  obtain ⟨e⟩ := (B.isCompletedProduct C D).nonempty_iso_of_comp_iso i
  exact ⟨homIsoMk e⟩

/-- The universal property of the completion: a functor on pairs that is bilinear on morphisms
extends to a 1-cell out of `C ⊗ D`. -/
theorem CompletedBox.exists_extension {E : TwoVect.{u, u, u + 1} k} (T : Ob C × Ob D ⥤ Ob E)
    (hT : ∀ (x x' : Ob C) (y y' : Ob D),
      ∃ b : ((x ⟶ x') ⊗[k] (y ⟶ y')) →ₗ[k] (T.obj (x, y) ⟶ T.obj (x', y')),
        ∀ (f : x ⟶ x') (g : y ⟶ y'), b (f ⊗ₜ[k] g) = T.map (f ×ₘ g)) :
    ∃ F : S.tensorObj C D ⟶ E, Nonempty (B.box C D ⋙ linFunctor F ≅ T) := by
  have : HasFiniteBiproducts (Ob E) := (toLinCat E).isCauchyComplete.toHasFiniteBiproducts
  have : IsIdempotentComplete (Ob E) := (toLinCat E).isCauchyComplete.toIsIdempotentComplete
  obtain ⟨F, _, _, i⟩ := (B.isCompletedProduct C D).exists_lift T hT
  exact ⟨homMk F, i⟩

/-- The completed product is unique: two of them are linearly equivalent, pure tensors to pure
tensors. -/
theorem CompletedBox.exists_equivalence {S' : TensorAssociator (TwoVect.{u, u, u + 1} k)}
    (B' : CompletedBox S') (C D : TwoVect.{u, u, u + 1} k) :
    ∃ (F : Ob (S.tensorObj C D) ≌ Ob (S'.tensorObj C D)) (_ : F.functor.Additive)
      (_ : F.functor.Linear k), Nonempty (B.box C D ⋙ F.functor ≅ B'.box C D) :=
  (B.isCompletedProduct C D).exists_equivalence (B'.isCompletedProduct C D)

variable (V : CompletedSymMonBicat k)

/-- The braiding is the only 1-cell, up to isomorphism, that exchanges the factors of pure
tensors. -/
theorem CompletedSymMonBicat.toSymMonBicat_braiding_unique
    (T : V.monoidal.tensorObj C D ⟶ V.monoidal.tensorObj D C)
    (i : V.box.box C D ⋙ linFunctor T ≅ CategoryTheory.Prod.swap (Ob C) (Ob D) ⋙ V.box.box D C) :
    Nonempty (T ≅ (id (V.toSymMonBicat.sylleptic.braiding.bApp C D) :
      V.monoidal.tensorObj C D ⟶ V.monoidal.tensorObj D C)) :=
  V.box.nonempty_iso_of_box_iso (i ≪≫ (NatIso.ofComponents
    (fun p : Ob C × Ob D => V.braidPure p.1 p.2) (fun f => V.braidPure_natural f.1 f.2) :
      V.box.box C D ⋙ linFunctor (V.symmetric.braiding.bApp C D) ≅
        CategoryTheory.Prod.swap (Ob C) (Ob D) ⋙ V.box.box D C).symm)

/-- The syllepsis is the only 2-cell with the stated components at pure tensors. -/
theorem CompletedSymMonBicat.syllepsis_unique (A A' : TwoVect.{u, u, u + 1} k)
    (t : V.symmetric.braiding.bApp A A' ⟶ V.symmetric.braiding.bInvApp A' A)
    (h : ∀ (x : Ob A) (y : Ob A'), cellApp t (V.box.pure x y) ≫
        (transpose (braidUnitIso V.symmetric.braiding _ _) (V.braidPure y x)).hom =
      (V.braidPure x y).hom) :
    t = (V.symmetric.syllepsis.app A A').hom :=
  V.box.cell_ext_pure fun x y =>
    (cancel_mono (transpose (braidUnitIso V.symmetric.braiding _ _) (V.braidPure y x)).hom).1
      ((h x y).trans (V.syllepsis_pure x y).symm)

/-- In the symmetric monoidal bicategory, exchanging the factors twice is the identity up to
isomorphism. -/
theorem CompletedSymMonBicat.toSymMonBicat_braiding_twice (C D : V.toSymMonBicat.carrier) :
    Nonempty (V.toSymMonBicat.sylleptic.braiding.bApp C D ≫
        V.toSymMonBicat.sylleptic.braiding.bApp D C ≅
      𝟙 (V.toSymMonBicat.monoidal.tensorObj C D)) :=
  ⟨V.toSymMonBicat.sylleptic.syllepsis.fullTwistIso C D⟩

/-- An equivalence of `2Vect_k` as an equivalence of categories. -/
def equivalenceOfCell {C D : TwoVect.{u, u, u + 1} k} (e : C ≌ D) :
    Ob C ≌ Ob D :=
  CategoryTheory.Equivalence.mk (linFunctor e.hom) (linFunctor e.inv)
    (NatIso.ofComponents (fun x => appIso e.unit x) fun f => e.unit.hom.hom.toNatTrans.naturality f)
    (NatIso.ofComponents (fun x => appIso e.counit x) fun f =>
      e.counit.hom.hom.toNatTrans.naturality f)

/-- The endomorphisms of the generator of the unit category are the scalars. -/
theorem CompletedSymMonBicat.unitObj_scalar :
    Function.Bijective fun a : k => a • 𝟙 V.unitObj := by
  let X : TwoVect.{u, u, u + 1} k := TwoVectSanity.obj (TwoVectSanity.vect k)
  let x : Ob X := ModuleCat.of k k
  let U := V.monoidal.tensorUnit.unit
  let e := equivalenceOfCell (Equivalence.appEquivalence V.monoidal.tensorUnit.leftUnitor X)
  let F : Ob (V.monoidal.tensorObj U X) ⥤ Ob X := linFunctor (V.monoidal.tensorUnit.lApp X)
  have : F.Full := inferInstanceAs e.functor.Full
  have : F.Faithful := inferInstanceAs e.functor.Faithful
  let p := V.leftPure x
  have hbij : Function.Bijective fun f : x ⟶ x => V.box.pureHom (𝟙 V.unitObj) f := by
    constructor
    · intro f g h
      have := congrArg (fun m => F.map m ≫ p.hom) h
      simp only [F, p, V.leftPure_natural] at this
      exact (cancel_epi _).1 this
    · intro m
      refine ⟨p.inv ≫ F.map m ≫ p.hom, F.map_injective ((cancel_mono p.hom).1 ?_)⟩
      exact (V.leftPure_natural _).trans (by simp [p])
  have hline : ∀ f : x ⟶ x, f = (f.hom (1 : k)) • 𝟙 x := fun f =>
    ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)
  obtain ⟨t, ht⟩ := (V.box.isCompletedProduct U X).exists_homEquiv V.unitObj V.unitObj x x
  have hk : (𝟙 x : x ⟶ x) ≠ 0 := fun h =>
    one_ne_zero (α := k) (congrArg (fun f : x ⟶ x => f.hom (1 : k)) h)
  constructor
  · intro a b h
    have h' : a • (𝟙 V.unitObj ⊗ₜ[k] 𝟙 x) = b • (𝟙 V.unitObj ⊗ₜ[k] 𝟙 x) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[k] 𝟙 x) h
    have ne : 𝟙 V.unitObj ⊗ₜ[k] 𝟙 x ≠ 0 := fun h0 => hk (hbij.1 ?_)
    · exact smul_left_injective k ne h'
    · change V.box.pureHom (𝟙 V.unitObj) (𝟙 x) = V.box.pureHom (𝟙 V.unitObj) 0
      exact (ht _ _).symm.trans (((congrArg t h0).trans (map_zero t)).trans
        (((V.box.pureHom_eq_zero_iff _ _).2 (Or.inr rfl)).symm))
  · intro g
    obtain ⟨f, hf⟩ := hbij.2 (V.box.pureHom g (𝟙 x))
    refine ⟨f.hom (1 : k), sub_eq_zero.1 ?_⟩
    have key : t ((f.hom (1 : k) • 𝟙 V.unitObj - g) ⊗ₜ[k] 𝟙 x) = 0 := by
      rw [sub_tmul, map_sub, smul_tmul, ← hline f, ht, ht]
      exact sub_eq_zero.2 hf
    rw [ht] at key
    exact ((V.box.pureHom_eq_zero_iff _ _).1 key).resolve_right hk

/-- The endomorphisms of the generator of the unit category form a line. -/
theorem CompletedSymMonBicat.finrank_unitObj_end :
    Module.finrank k (V.unitObj ⟶ V.unitObj) = 1 := by
  have e : k ≃ₗ[k] (V.unitObj ⟶ V.unitObj) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 V.unitObj)) V.unitObj_scalar
  rw [← e.finrank_eq, Module.finrank_self]

/-- The generator of the unit category is not zero. -/
theorem CompletedSymMonBicat.not_isZero_unitObj : ¬ IsZero V.unitObj := fun h =>
  one_ne_zero (V.unitObj_scalar.1 (show (1 : k) • 𝟙 V.unitObj = (0 : k) • 𝟙 V.unitObj from
    h.eq_of_src _ _))

/-- `1 ⊠ 1` is not zero, and its endomorphisms form a line. -/
theorem CompletedSymMonBicat.finrank_pure_unit :
    ¬ IsZero (V.box.pure V.unitObj V.unitObj) ∧
      Module.finrank k (V.box.pure V.unitObj V.unitObj ⟶ V.box.pure V.unitObj V.unitObj) = 1 :=
  ⟨fun h => ((V.box.isZero_pure_iff _ _).1 h).elim V.not_isZero_unitObj V.not_isZero_unitObj,
    by rw [V.box.finrank_hom, V.finrank_unitObj_end]⟩

/-- The braiding exchanges pure tensors also in the symmetric monoidal bicategory. -/
theorem CompletedSymMonBicat.nonempty_braid_pure (x : Ob C) (y : Ob D) :
    Nonempty ((linFunctor (V.toSymMonBicat.sylleptic.braiding.bApp C D)).obj (V.box.pure x y) ≅
      V.box.pure y x) :=
  ⟨V.braidPure x y⟩

/-- An object of the unit category is seen by the maps from the generator, which form a
finite-dimensional space, zero only for a zero object. -/
theorem CompletedSymMonBicat.finite_hom_unitObj (z : Ob V.monoidal.tensorUnit.unit) :
    Module.Finite k (V.unitObj ⟶ z) ∧ (IsZero z ↔ ∀ f : V.unitObj ⟶ z, f = 0) := by
  obtain ⟨n, into, back, hsum⟩ := V.unitObj_generates z
  classical
  refine ⟨⟨⟨Finset.univ.image back, eq_top_iff.2 fun f _ => ?_⟩⟩,
    fun hz f => hz.eq_of_tgt f 0, fun h => ?_⟩
  · rw [← Category.comp_id f, ← hsum, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨a, ha⟩ := V.unitObj_scalar.2 (f ≫ into i)
    rw [← Category.assoc, ← ha, Linear.smul_comp, Category.id_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [IsZero.iff_id_eq_zero, ← hsum]
    exact Finset.sum_eq_zero fun i _ => by rw [h (back i), comp_zero]

/-- The unit category is that of finite-dimensional vector spaces: the maps from the generator
read it fully faithfully. -/
theorem CompletedSymMonBicat.bijective_rightComp_unitObj (z z' : Ob V.monoidal.tensorUnit.unit) :
    Function.Bijective fun f : z ⟶ z' => Linear.rightComp k V.unitObj f := by
  obtain ⟨n, into, back, hz⟩ := V.unitObj_generates z
  constructor
  · intro f g h
    rw [← Category.id_comp f, ← Category.id_comp g, ← hz]
    simp only [Preadditive.sum_comp, Category.assoc]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (into i ≫ ·) (DFunLike.congr_fun h (back i))
  · intro φ
    refine ⟨∑ i, into i ≫ φ (back i), LinearMap.ext fun v => ?_⟩
    show v ≫ ∑ i, into i ≫ φ (back i) = φ v
    calc v ≫ ∑ i, into i ≫ φ (back i) = φ (v ≫ ∑ i, into i ≫ back i) := by
          simp only [Preadditive.comp_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          obtain ⟨a, ha⟩ := V.unitObj_scalar.2 (v ≫ into i)
          simp only [← Category.assoc, ← ha, Linear.smul_comp, Category.id_comp, map_smul]
      _ = φ v := by rw [hz, Category.comp_id]

/-- Every finite dimension occurs among the spaces of maps from the generator. -/
theorem CompletedSymMonBicat.exists_finrank_unitObj_hom (n : ℕ) :
    ∃ z : Ob V.monoidal.tensorUnit.unit, Module.finrank k (V.unitObj ⟶ z) = n := by
  have : HasFiniteBiproducts (Ob V.monoidal.tensorUnit.unit) :=
    (toLinCat V.monoidal.tensorUnit.unit).isCauchyComplete.toHasFiniteBiproducts
  let P : Fin n → Ob V.monoidal.tensorUnit.unit := fun _ => V.unitObj
  refine ⟨⨁ P, ?_⟩
  let e : (V.unitObj ⟶ ⨁ P) ≃ₗ[k] (Fin n → (V.unitObj ⟶ V.unitObj)) :=
    { toFun := fun f i => f ≫ biproduct.π P i
      invFun := fun f => biproduct.lift f
      map_add' := fun f g => funext fun i => Preadditive.add_comp _ _ _ f g _
      map_smul' := fun a f => funext fun i => Linear.smul_comp _ _ _ a f _
      left_inv := fun f => biproduct.hom_ext _ _ fun i => by simp
      right_inv := fun f => funext fun i => by simp }
  have : Module.Free k (V.unitObj ⟶ V.unitObj) := Module.Free.of_divisionRing k _
  have : ∀ _ : Fin n, Module.Finite k (V.unitObj ⟶ V.unitObj) := fun _ =>
    Module.finite_of_finrank_eq_succ V.finrank_unitObj_end
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp [V.finrank_unitObj_end]

/-- The units act as units on morphisms: `l` turns `1 ⊠ f` into `f`, so `x ↦ 1 ⊠ x` is fully
faithful. -/
theorem CompletedSymMonBicat.bijective_unit_pureHom {C : TwoVect.{u, u, u + 1} k} (x x' : Ob C) :
    Function.Bijective fun f : x ⟶ x' => V.box.pureHom (𝟙 V.unitObj) f := by
  let U := V.monoidal.tensorUnit.unit
  let e := equivalenceOfCell (Equivalence.appEquivalence V.monoidal.tensorUnit.leftUnitor C)
  let F : Ob (V.monoidal.tensorObj U C) ⥤ Ob C := linFunctor (V.monoidal.tensorUnit.lApp C)
  have : F.Faithful := inferInstanceAs e.functor.Faithful
  constructor
  · intro f g h
    have := congrArg (fun m => F.map m ≫ (V.leftPure x').hom) h
    simp only [F, V.leftPure_natural] at this
    exact (cancel_epi _).1 this
  · intro m
    refine ⟨(V.leftPure x).inv ≫ F.map m ≫ (V.leftPure x').hom,
      F.map_injective ((cancel_mono (V.leftPure x').hom).1 ?_)⟩
    exact (V.leftPure_natural _).trans (by simp)

/-- The endomorphisms of the unit are read fully faithfully and monoidally as vector spaces. -/
theorem CompletedSymMonBicat.exists_endValues_unit :
    ∃ (Φ : EndMonoidal V.toSymMonBicat.monoidal.tensorUnit.unit ⥤ ModuleCat.{u} k)
      (_ : Φ.Monoidal), Φ.Full ∧ Φ.Faithful :=
  V.exists_endValues V.unitObj_scalar

/-- Example: over every field the completed tensor product is such a structure, and in it `1 ⊠ 1`
is not zero. -/
theorem exists_completedSymMonBicat (k : Type u) [Field k] :
    ∃ V : CompletedSymMonBicat k, ¬ IsZero (V.box.pure V.unitObj V.unitObj) :=
  (nonempty_completedSymMonBicat k).elim fun V => ⟨V, V.finrank_pure_unit.1⟩

/-- The zero category. -/
abbrev zeroObj (k : Type u) [Field k] : TwoVect.{u, u, u + 1} k :=
  TwoVectSanity.obj
    { carrier := TensorCat.ZeroCat.{u, u + 1}
      isCauchyComplete :=
        { toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
          toIsIdempotentComplete := ⟨fun X _ _ =>
            ⟨X, 𝟙 X, 𝟙 X, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩ } }

/-- Non-example: the projection to the first factor has no pure tensors, since the product with
the zero category would have to be zero. -/
theorem isEmpty_completedBox_of_tensor_eq_fst (k : Type u) [Field k]
    (S : TensorAssociator (TwoVect.{u, u, u + 1} k))
    (hS : S.tensor = (Bicategory.Prod.fst (TwoVect.{u, u, u + 1} k)
      (TwoVect.{u, u, u + 1} k)).toPseudofunctor) :
    IsEmpty (CompletedBox S) := by
  obtain ⟨T, a⟩ := S
  change T = _ at hS
  subst hS
  refine ⟨fun B => ?_⟩
  let W : ModuleCat.{u} k := ModuleCat.of k k
  obtain ⟨n, X, Y, into, back, hsum⟩ :=
    (B.isCompletedProduct (TwoVectSanity.obj (TwoVectSanity.vect k)) (zeroObj k)).exists_retract W
  have hz : ∀ i, IsZero (B.pure (X i) (Y i)) := fun i =>
    (B.isZero_pure_iff _ _).2 (Or.inr (TensorCat.ZeroCat.isZero _))
  have h : ∀ (M : Fin n → ModuleCat.{u} k) (p : ∀ i, W ⟶ M i) (q : ∀ i, M i ⟶ W),
      (∀ i, IsZero (M i)) → ∑ i, p i ≫ q i = 𝟙 W → False := fun M p q hM e => by
    rw [Finset.sum_eq_zero fun i _ => by rw [(hM i).eq_of_tgt (p i) 0, zero_comp]] at e
    exact zero_ne_one (α := k) (congrArg (fun f : W ⟶ W => f.hom (1 : k)) e)
  exact h _ into back hz hsum

/-- Non-example, with nothing assumed: some tensor of `TwoVect k` has no pure tensors, the
projection to the first factor. -/
theorem exists_isEmpty_completedBox (k : Type u) [Field k] :
    ∃ S : TensorAssociator (TwoVect.{u, u, u + 1} k), IsEmpty (CompletedBox S) :=
  ⟨_, isEmpty_completedBox_of_tensor_eq_fst k
    (FinSemisimpleLinCat.fstAssociator (TwoVect.{u, u, u + 1} k)) rfl⟩

/-- Over every field some tensor of `TwoVect k` has pure tensors. -/
theorem exists_completedBox (k : Type u) [Field k] :
    ∃ S : TensorAssociator (TwoVect.{u, u, u + 1} k), Nonempty (CompletedBox S) :=
  ⟨_, ⟨(Completed.completedStructure k).box⟩⟩

/-- In the example the product of two identity 1-cells carries a pure tensor to itself by the
canonical 2-cell `1 ⊗ 1 ≅ 1`, with no scalar. -/
theorem exists_mapHom_id (k : Type u) [Field k] :
    ∃ (S : TensorAssociator (TwoVect.{u, u, u + 1} k)) (X : CompletedBox S),
      ∀ (C D : TwoVect.{u, u, u + 1} k) (x : Ob C) (y : Ob D),
        X.mapHom (𝟙 C) (𝟙 D) (x := x) (y := y) (𝟙 x) (𝟙 y) =
          cellApp (S.tensorIdIso C D).hom (X.pure x y) :=
  ⟨_, (Completed.completedStructure k).box, fun C D x y =>
    (congrArg (((Completed.completedStructure k).box.mapPure (𝟙 C) (𝟙 D) x y).hom ≫ ·)
      (((Completed.completedStructure k).box.box C D).map_id (x, y))).trans
      ((Category.comp_id _).trans ((Completed.completedStructure k).box.boxMap_id C D x y).symm)⟩

/-- In the symmetric monoidal bicategory of the example the unit has an endomorphism that is not
isomorphic to the identity, the zero functor: unlike for bare categories and their product. -/
theorem exists_toSymMonBicat_unit_endo (k : Type u) [Field k] :
    ∃ V : CompletedSymMonBicat k, ∃ f : V.toSymMonBicat.monoidal.tensorUnit.unit ⟶
        V.toSymMonBicat.monoidal.tensorUnit.unit, IsEmpty (f ≅ 𝟙 _) := by
  let V := Completed.completedStructure k
  let U := V.monoidal.tensorUnit.unit
  have : HasFiniteBiproducts (Ob U) := (toLinCat U).isCauchyComplete.toHasFiniteBiproducts
  obtain ⟨o, ho⟩ := (inferInstance : HasZeroObject (Ob U))
  let Z : Ob U ⥤ Ob U := (Functor.const (Ob U)).obj o
  have : Z.Additive := ⟨fun {_ _ _ _} => ho.eq_of_src _ _⟩
  have : Z.Linear k := ⟨fun _ _ => ho.eq_of_src _ _⟩
  let f : U ⟶ U := homMk Z
  exact ⟨V, f, ⟨fun e =>
    V.not_isZero_unitObj (ho.of_iso (appIso (F := f) (G := 𝟙 U) e V.unitObj).symm)⟩⟩

/-- The families of vector spaces indexed by the natural numbers, `Vect ^ ℕ`. -/
abbrev blocks (k : Type u) [Field k] : TwoVect.{u, u, u + 1} k :=
  TwoVectSanity.obj
    { carrier := Discrete ℕ ⥤ ModuleCat.{u} k
      isCauchyComplete :=
        { toHasFiniteBiproducts := HasFiniteBiproducts.of_hasFiniteProducts
          toIsIdempotentComplete := inferInstance } }

/-- The projection of the identity of `Vect ^ ℕ` to the block `n`. -/
def blockProj (k : Type u) [Field k] (n : ℕ) : 𝟙 (blocks k) ⟶ 𝟙 (blocks k) :=
  (TwoVectSanity.hom₂Equiv _ _).symm
    { app := fun F => Discrete.natTrans fun m => if m.as = n then 𝟙 (F.obj m) else 0
      naturality := fun F G f => by
        apply NatTrans.ext; funext m
        show f.app m ≫ (if m.as = n then 𝟙 (G.obj m) else 0) =
          (if m.as = n then 𝟙 (F.obj m) else 0) ≫ f.app m
        by_cases h : m.as = n
        · rw [if_pos h, if_pos h]; exact (Category.comp_id _).trans (Category.id_comp _).symm
        · rw [if_neg h, if_neg h]; exact comp_zero.trans zero_comp.symm }

/-- A projection to a block is idempotent. -/
theorem blockProj_idem (k : Type u) [Field k] (n : ℕ) :
    blockProj k n ≫ blockProj k n = blockProj k n := by
  apply (TwoVectSanity.hom₂Equiv _ _).injective
  apply NatTrans.ext; funext F
  apply NatTrans.ext; funext m
  show (if m.as = n then 𝟙 _ else 0) ≫ (if m.as = n then 𝟙 _ else 0) = if m.as = n then 𝟙 _ else 0
  by_cases h : m.as = n
  · rw [if_pos h]; exact Category.comp_id _
  · rw [if_neg h]; exact comp_zero

/-- Different blocks have different projections. -/
theorem blockProj_injective (k : Type u) [Field k] : Function.Injective (blockProj k) := by
  intro a b h
  by_contra hne
  have h1 := congrArg (TwoVectSanity.hom₂Equiv (𝟙 (blocks k)) (𝟙 (blocks k))) h
  simp only [blockProj, Equiv.apply_symm_apply] at h1
  have h2 := congrArg (fun α => NatTrans.app (α.app ((Functor.const (Discrete ℕ)).obj (ModuleCat.of k k))) ⟨a⟩) h1
  replace h2 : (if a = a then 𝟙 (ModuleCat.of k k) else 0) =
      if a = b then 𝟙 (ModuleCat.of k k) else 0 := h2
  rw [if_pos rfl, if_neg hne] at h2
  exact one_ne_zero (α := k) (congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k => f.hom (1:k)) h2)

/-- Example: the underlying symmetric monoidal bicategory contains `Vect ^ ℕ`, whose identity
functor has infinitely many idempotent endomorphisms, one for each block: its objects are not
only the finite semisimple categories. -/
theorem exists_toSymMonBicat_infinite_blocks :
    ∀ (k : Type u) [Field k], ∃ V : CompletedSymMonBicat k,
      ∃ C : V.toSymMonBicat.carrier, Infinite {η : 𝟙 C ⟶ 𝟙 C // η ≫ η = η} := fun k _ =>
  (nonempty_completedSymMonBicat k).elim fun V =>
    ⟨V, blocks k, Infinite.of_injective (fun n => ⟨blockProj k n, blockProj_idem k n⟩)
      fun _ _ h => blockProj_injective k (congrArg Subtype.val h)⟩

/-- In the example the braiding exchanges the factors of pure tensors of objects and morphisms. -/
theorem completedStructure_braiding_pure {x x' : Ob C} {y y' : Ob D} (f : x ⟶ x') (g : y ⟶ y') :
    (linFunctor ((Completed.completedStructure k).symmetric.braiding.bApp C D)).obj
        ((Completed.completedStructure k).box.pure x y) =
      (Completed.completedStructure k).box.pure y x ∧
    (linFunctor ((Completed.completedStructure k).symmetric.braiding.bApp C D)).map
        ((Completed.completedStructure k).box.pureHom f g) =
      (Completed.completedStructure k).box.pureHom g f :=
  ⟨rfl, Completed.braidHom_map_box f g⟩

/-- For the category of vector spaces the endomorphisms of `k² ⊠ k³` have dimension `36`. -/
theorem CompletedSymMonBicat.finrank_pure_vect (V : CompletedSymMonBicat k) :
    Module.finrank k
      (V.box.pure (C := TwoVectSanity.obj (TwoVectSanity.vect k))
          (D := TwoVectSanity.obj (TwoVectSanity.vect k))
          (ModuleCat.of k (Fin 2 → k)) (ModuleCat.of k (Fin 3 → k)) ⟶
        V.box.pure (C := TwoVectSanity.obj (TwoVectSanity.vect k))
          (D := TwoVectSanity.obj (TwoVectSanity.vect k))
          (ModuleCat.of k (Fin 2 → k)) (ModuleCat.of k (Fin 3 → k))) = 36 := by
  refine (V.box.finrank_hom (C := TwoVectSanity.obj (TwoVectSanity.vect k))
    (D := TwoVectSanity.obj (TwoVectSanity.vect k)) _ _ _ _).trans ?_
  change Module.finrank k (ModuleCat.of k (Fin 2 → k) ⟶ ModuleCat.of k (Fin 2 → k)) *
    Module.finrank k (ModuleCat.of k (Fin 3 → k) ⟶ ModuleCat.of k (Fin 3 → k)) = 36
  simp [LinearEquiv.finrank_eq (ModuleCat.homLinearEquiv (S := k)), Module.finrank_linearMap]

/-- Non-example: the generator of the unit is no sum of two nonzero objects. -/
theorem CompletedSymMonBicat.not_iso_biprod_unitObj
    [HasBinaryBiproducts (Ob V.monoidal.tensorUnit.unit)]
    {a b : Ob V.monoidal.tensorUnit.unit} (e : V.unitObj ≅ a ⊞ b) : IsZero a ∨ IsZero b := by
  obtain ⟨s, hs⟩ := V.unitObj_scalar.2 (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv)
  change s • 𝟙 V.unitObj = _ at hs
  have h1 := congrArg (fun t => biprod.inr ≫ e.inv ≫ t ≫ e.hom ≫ biprod.snd) hs
  have h2 := congrArg (fun t => biprod.inl ≫ e.inv ≫ t ≫ e.hom ≫ biprod.fst) hs
  simp at h1 h2
  rcases eq_or_ne s 0 with rfl | h0
  · exact Or.inl ((IsZero.iff_id_eq_zero _).2 (by simpa using h2.symm))
  · exact Or.inr ((IsZero.iff_id_eq_zero _).2 (by simpa [h0] using h1))

/-- The finitely generated projective modules of an algebra, as an object. -/
abbrev algebraModules (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := ObjectProperty.FullSubcategory fun M : ModuleCat.{u} A =>
      Module.Finite A M ∧ Module.Projective A M }⟩

/-- The free module of rank one of an algebra. -/
abbrev freeModule (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] :
    Ob (algebraModules k A) :=
  (⟨ModuleCat.of A A, inferInstanceAs (Module.Finite A A), inferInstanceAs (Module.Projective A A)⟩ :
    ObjectProperty.FullSubcategory fun M : ModuleCat.{u} A =>
      Module.Finite A M ∧ Module.Projective A M)

/-- Example (the algebra case): in a completed tensor product over any field the product of the
categories of finitely generated projective modules of two algebras is that of their tensor
product, the pure tensor of the free modules going to the free module. -/
theorem exists_completedBox_algebra (k : Type u) [Field k] :
    ∃ (S : TensorAssociator (TwoVect.{u, u, u + 1} k)) (X : CompletedBox S),
      ∀ (A A' : Type u) [Ring A] [Algebra k A] [Ring A'] [Algebra k A'],
        ∃ (Φ : Ob (S.tensorObj (algebraModules k A) (algebraModules k A')) ≌
            Ob (algebraModules k (A ⊗[k] A')))
          (_ : Φ.functor.Additive) (_ : Φ.functor.Linear k),
          Nonempty (Φ.functor.obj (X.pure (freeModule k A) (freeModule k A')) ≅
            freeModule k (A ⊗[k] A')) :=
  ⟨_, (Completed.completedStructure k).box, fun _ _ _ _ _ _ =>
    (Completed.completedStructure k).box.exists_equivalence_tensor_projCat⟩

end

end HandleCalculus.CompletedTensor
