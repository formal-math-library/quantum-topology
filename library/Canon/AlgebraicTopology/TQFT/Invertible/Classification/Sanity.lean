import Canon.AlgebraicTopology.TQFT.Frobenius
import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Canon.CategoryTheory.Linear.TwoVectorSpace.KVTensor
import Canon.Lemmas.TwoVectorSpace.Classification
import Canon.Lemmas.TwoVectorSpace.MatrixCalculus
import Canon.Lemmas.TwoVectorSpace.RegularModule
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory MonoidalCategory Limits

universe u v

namespace KV2Vect.Sanity

variable {k : Type u} [Field k]

theorem subsingleton_of_isZero {R : Type u} [Ring R] {M : FGModuleCat.{u} R} (h : IsZero M) :
    Subsingleton M :=
  ModuleCat.isZero_iff_subsingleton.1 ((forget₂ (FGModuleCat.{u} R) (ModuleCat.{u} R)).map_isZero h)

theorem isZero_carrier_zero (M : (⟨0⟩ : KV2Vect k).Carrier) : IsZero M := by
  have : Subsingleton M := Module.subsingleton (Fin 0 → k) M
  refine ⟨fun N => ⟨⟨0⟩, fun f => ?_⟩, fun N => ⟨⟨0⟩, fun f => ?_⟩⟩
  · ext x; simp [Subsingleton.elim x 0]
  · ext x; exact Subsingleton.elim (α := M) _ _

theorem not_exists_hom_const :
    ¬ ∃ F : KV2Vect.Hom (⟨1⟩ : KV2Vect k) ⟨1⟩,
      F.functor = (Functor.const _).obj (KV2Vect.regular ⟨1⟩) := by
  rintro ⟨⟨G, _, _⟩, rfl⟩
  have h0 : 𝟙 (KV2Vect.regular (⟨1⟩ : KV2Vect k)) = 0 :=
    ((Functor.const _).obj (KV2Vect.regular ⟨1⟩)).map_zero (KV2Vect.regular ⟨1⟩)
      (KV2Vect.regular (⟨1⟩ : KV2Vect k))
  exact not_subsingleton (Fin 1 → k) (subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 h0))

def powHom (d : ℕ) : KV2Vect.Hom (⟨1⟩ : KV2Vect k) ⟨1⟩ where
  functor :=
    { obj := fun M => FGModuleCat.of (Fin 1 → k) (Fin d → M)
      map := fun f => FGModuleCat.ofHom (LinearMap.compLeft f.hom.hom (Fin d)) }
  additive := ⟨by intros; ext; rfl⟩
  linear := ⟨by intros; ext; rfl⟩

theorem exists_endo_finrank (d : ℕ) :
    ∃ F : (⟨1⟩ : KV2Vect k) ⟶ ⟨1⟩,
      Module.finrank (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj F) = d :=
  ⟨powHom d, Module.finrank_fin_fun (Fin 1 → k)⟩

/-- The endomorphisms of the object `1` are the vector spaces: evaluation at the regular module
is an equivalence from the category of 1-morphisms `1 ⟶ 1` and their 2-morphisms to the
finite-dimensional modules over `k¹`. -/
theorem endEval_one_isEquivalence : (KV2Vect.endEval (⟨1⟩ : KV2Vect k)).IsEquivalence := by
  refine ⟨⟨fun {F G} _ _ h => ?_⟩, ⟨fun {F G} f => ?_⟩, ⟨fun M => ?_⟩⟩
  · have := KV2Vect.Hom.additive F
    exact FGModuleCat.natTrans_ext_of_app_regular (fun N => FGModuleCat.free_of_fin_one_fun N) h
  · have := KV2Vect.Hom.additive F
    have := KV2Vect.Hom.linear F
    have := KV2Vect.Hom.additive G
    have := KV2Vect.Hom.linear G
    exact FGModuleCat.exists_natTrans_app_fin_one_fun f
  · have := FGModuleCat.free_of_fin_one_fun (k := k) M
    exact ⟨powHom _, ⟨(Module.finBasis (Fin 1 → k) M).equivFun.symm.toFGModuleCatIso⟩⟩

/-- A 1-morphism `1 ⟶ 1` is a `1 × 1` matrix of vector spaces: it is isomorphic to the functor
`M ↦ Mᵈ`, where `d` is the dimension of its value at the regular module. -/
theorem nonempty_iso_powHom (F : (⟨1⟩ : KV2Vect k) ⟶ ⟨1⟩) :
    Nonempty (F ≅ powHom (Module.finrank (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj F))) := by
  have := endEval_one_isEquivalence (k := k)
  have := FGModuleCat.free_of_fin_one_fun (k := k) ((KV2Vect.endEval ⟨1⟩).obj F)
  exact ⟨(KV2Vect.endEval ⟨1⟩).preimageIso
    (Module.finBasis (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj F)).equivFun.toFGModuleCatIso⟩

/-- Composition of 1-morphisms `1 ⟶ 1` is the product of `1 × 1` matrices: the dimensions of the
values at the regular module multiply. -/
theorem finrank_endEval_comp (F G : (⟨1⟩ : KV2Vect k) ⟶ ⟨1⟩) :
    Module.finrank (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj (F ≫ G)) =
      Module.finrank (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj F) *
        Module.finrank (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj G) := by
  obtain ⟨i⟩ := nonempty_iso_powHom G
  have := FGModuleCat.free_of_fin_one_fun (k := k) ((KV2Vect.endEval ⟨1⟩).obj F)
  let e₁ := (Module.finBasis (Fin 1 → k) ((KV2Vect.endEval ⟨1⟩).obj F)).equivFun.toFGModuleCatIso
  let e₂ := ((KV2Vect.Hom.functor G).mapIso e₁).trans
    ⟨NatTrans.app (F := KV2Vect.Hom.functor G) i.hom _, NatTrans.app i.inv _,
      congrArg (fun η => NatTrans.app η _) i.hom_inv_id,
      congrArg (fun η => NatTrans.app η _) i.inv_hom_id⟩
  refine (FGModuleCat.isoToLinearEquiv e₂).finrank_eq.trans ?_
  have h : ∀ a b : ℕ, Module.finrank (Fin 1 → k) (Fin b → Fin a → Fin 1 → k) = a * b :=
    fun a b => by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Module.finrank_fin_fun, smul_eq_mul, mul_comm]
  exact h _ _

/-- There is a zero 2-vector space: an object all of whose modules are zero. -/
theorem exists_forall_isZero : ∃ X : KV2Vect k, ∀ M : X.Carrier, IsZero M :=
  ⟨⟨0⟩, isZero_carrier_zero⟩

/-- The identity of some object has no 2-endomorphism other than itself: that of the object `0`,
the zero 2-vector space. -/
theorem exists_end_id_unique : ∃ X : KV2Vect k, ∀ η θ : (𝟙 X ⟶ 𝟙 X), η = θ :=
  ⟨⟨0⟩, fun _ _ => NatTrans.ext (funext fun M => (isZero_carrier_zero M).eq_of_src _ _)⟩

/-- The regular module of the object `n` has the `n`-dimensional algebra `kⁿ` of
endomorphisms. -/
theorem finrank_end_regular (X : KV2Vect k) :
    Module.finrank k (X.regular ⟶ X.regular) = X.rank := by
  let e : (X.regular ⟶ X.regular) →ₗ[k] (Fin X.rank → k) :=
    { toFun := fun f => f.hom.hom (1 : Fin X.rank → k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective e := fun f g h => by
    ext x
    exact congrFun h x
  have hsurj : Function.Surjective e := fun r =>
    ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton (Fin X.rank → k) (Fin X.rank → k) r),
      one_smul (Fin X.rank → k) r⟩
  rw [(LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fin_fun]

/-- The 2-endomorphisms of the identity 1-morphism of the object `n` form the multiplicative
monoid of the algebra `kⁿ`: a natural endomorphism of the identity functor of the modules over
`kⁿ` is the multiplication by an element of `kⁿ`. -/
theorem nonempty_end_id_mulEquiv (X : KV2Vect k) :
    Nonempty (End (𝟙 X) ≃* (Fin X.rank → k)) := by
  let ev : End (𝟙 X) → (Fin X.rank → k) := fun η =>
    (NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η X.regular).hom.hom
      (1 : Fin X.rank → k)
  have key : ∀ (η : End (𝟙 X)) (N : X.Carrier) (x : N),
      (NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η N).hom.hom x = ev η • x :=
    fun η N x => by
    have h := congrArg (fun f => f.hom.hom (1 : Fin X.rank → k))
      (NatTrans.naturality (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η
        (FGModuleCat.ofHom (LinearMap.toSpanSingleton (Fin X.rank → k) N x) : X.regular ⟶ N))
    have h1 : (NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η N).hom.hom
        ((1 : Fin X.rank → k) • x) = ev η • x := h
    rwa [one_smul] at h1
  let scal : (Fin X.rank → k) → End (𝟙 X) := fun r =>
    (show NatTrans (𝟭 X.Carrier) (𝟭 X.Carrier) from
      { app := fun N => FGModuleCat.ofHom (LinearMap.lsmul (Fin X.rank → k) N r)
        naturality := fun N N' f => by
          ext x
          exact (map_smul f.hom.hom r x).symm })
  refine ⟨⟨⟨ev, scal, fun η => ?_, fun r => ?_⟩, fun η θ => ?_⟩⟩
  · apply NatTrans.ext
    funext N
    ext x
    exact (key η N x).symm
  · exact mul_one r
  · show (NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) η X.regular).hom.hom
      ((NatTrans.app (F := 𝟭 X.Carrier) (G := 𝟭 X.Carrier) θ X.regular).hom.hom
        (1 : Fin X.rank → k)) = ev η * ev θ
    exact key η X.regular _

end KV2Vect.Sanity

namespace KVVect.Sanity

variable (k : Type u) [Field k]

theorem two_one_cells (m m' : ℕ) :
    ((KVVect k 2).hom ⟨m⟩ ⟨m'⟩).Obj = (Fin m × Fin m' → FGModuleCat.{u} k) :=
  rfl

theorem three_one_cells (m m' : ℕ) :
    ((KVVect k 3).hom ⟨m⟩ ⟨m'⟩).Obj = (Fin m × Fin m' → ULift.{u + 1} ℕ) :=
  rfl

theorem unique_hom_zero (n : ℕ) (m : ULift ℕ) :
    Nonempty (Unique ((KVVect k (n + 2)).hom ⟨0⟩ m).Obj) :=
  ⟨{ default := fun i => i.1.elim0, uniq := fun _ => funext fun i => i.1.elim0 }⟩

theorem finrank_foldr_prod : ∀ (n : ℕ) (f : Fin n → FGModuleCat.{u} k),
    Module.finrank k (Fin.foldr n (fun j acc => FGModuleCat.of k (f j × acc))
      (FGModuleCat.of k PUnit) : FGModuleCat.{u} k) = ∑ j, Module.finrank k (f j)
  | 0, _ => by
    rw [Fin.foldr_zero]
    exact Module.finrank_zero_of_subsingleton
  | n + 1, f => by
    rw [Fin.foldr_succ, Fin.sum_univ_succ, ← finrank_foldr_prod n (fun j => f j.succ)]
    exact Module.finrank_prod

theorem two_comp_finrank {m m' m'' : ℕ} (a : Fin m × Fin m' → FGModuleCat.{u} k)
    (b : Fin m' × Fin m'' → FGModuleCat.{u} k) :
    (Matrix.of fun i l => Module.finrank k (show FGModuleCat.{u} k from
        (KVVect k 2).comp (x := ⟨m⟩) (y := ⟨m'⟩) (z := ⟨m''⟩) a b (i, l))) =
      Matrix.of (fun i j => Module.finrank k (a (i, j))) *
        Matrix.of fun j l => Module.finrank k (b (j, l)) := by
  ext i l
  rw [Matrix.of_apply, Matrix.mul_apply]
  refine (finrank_foldr_prod k m' fun j => a (i, j) ⊗ b (j, l)).trans (Finset.sum_congr rfl
    fun j _ => ?_)
  exact Module.finrank_tensorProduct (R := k) (S := k) (M := a (i, j)) (M' := b (j, l))

end KVVect.Sanity

namespace CategoryTheory.Pseudofunctor.endRestriction.Sanity

variable {B : Type u} [Bicategory.{u, u} B] {k : Type u} [Field k]
  (Z : Pseudofunctor B (KV2Vect k)) (x : B)

theorem id_iso : Nonempty ((Z.endRestriction x).obj (𝟙 x) ≅ (Z.obj x).regular) :=
  ⟨(KV2Vect.endEval (Z.obj x)).mapIso (Z.mapId x)⟩

theorem comp_iso (f g : x ⟶ x) : Nonempty ((Z.endRestriction x).obj (f ≫ g) ≅
    (KV2Vect.Hom.functor (Z.map g)).obj ((KV2Vect.Hom.functor (Z.map f)).obj (Z.obj x).regular)) :=
  ⟨(KV2Vect.endEval (Z.obj x)).mapIso (Z.mapComp f g)⟩

end CategoryTheory.Pseudofunctor.endRestriction.Sanity

namespace KV2Vect.Sanity

variable {k : Type u} [Field k]

def two : KV2Vect ℂ := ⟨2⟩

theorem two_carrier : two.Carrier = FGModuleCat.{0} (Fin 2 → ℂ) := rfl

def powHomRank (n d : ℕ) : KV2Vect.Hom (⟨n⟩ : KV2Vect k) ⟨n⟩ where
  functor :=
    { obj := fun M => FGModuleCat.of (Fin n → k) (Fin d → M)
      map := fun f => FGModuleCat.ofHom (LinearMap.compLeft f.hom.hom (Fin d)) }
  additive := ⟨by intros; ext; rfl⟩
  linear := ⟨by intros; ext; rfl⟩

noncomputable def doubleTwo : KV2Vect.Hom (⟨2⟩ : KV2Vect ℂ) ⟨2⟩ := powHomRank 2 2

theorem doubleTwo_finrank :
    Module.finrank (Fin 2 → ℂ) ((KV2Vect.endEval (⟨2⟩ : KV2Vect ℂ)).obj doubleTwo) = 2 :=
  Module.finrank_fin_fun (Fin 2 → ℂ)

theorem id_two_finrank :
    Module.finrank (Fin 2 → ℂ)
      ((KV2Vect.endEval (⟨2⟩ : KV2Vect ℂ)).obj (𝟙 (⟨2⟩ : KV2Vect ℂ))) = 1 :=
  Module.finrank_self (Fin 2 → ℂ)

theorem doubleTwo_finrank_ne_id :
    Module.finrank (Fin 2 → ℂ) ((KV2Vect.endEval (⟨2⟩ : KV2Vect ℂ)).obj doubleTwo) ≠
      Module.finrank (Fin 2 → ℂ)
        ((KV2Vect.endEval (⟨2⟩ : KV2Vect ℂ)).obj (𝟙 (⟨2⟩ : KV2Vect ℂ))) := by
  rw [doubleTwo_finrank, id_two_finrank]; omega

end KV2Vect.Sanity

namespace KVVect.Sanity

noncomputable def vectTwoLayer :
    GlobularTower.Layer (GlobularTower.{0} 1) GlobularTower.Obj (KVVect ℂ 2).Obj :=
  (KVVect ℂ 2).layer

theorem vectTwoLayer_hom (m m' : ℕ) :
    (vectTwoLayer.hom ⟨m⟩ ⟨m'⟩).Obj = (Fin m × Fin m' → FGModuleCat.{0} ℂ) :=
  rfl

theorem vectTwoLayer_id_diag :
    (show FGModuleCat.{0} ℂ from vectTwoLayer.id ⟨2⟩ (0, 0)) = 𝟙_ (FGModuleCat.{0} ℂ) :=
  rfl

theorem vectTwoLayer_id_off :
    (show FGModuleCat.{0} ℂ from vectTwoLayer.id ⟨2⟩ (0, 1)) = FGModuleCat.of ℂ PUnit :=
  rfl

theorem vectTwoLayer_comp {m m' m'' : ℕ} (a : Fin m × Fin m' → FGModuleCat.{0} ℂ)
    (b : Fin m' × Fin m'' → FGModuleCat.{0} ℂ) :
    vectTwoLayer.comp (x := ⟨m⟩) (y := ⟨m'⟩) (z := ⟨m''⟩) a b =
      (KVVect ℂ 2).comp (x := ⟨m⟩) (y := ⟨m'⟩) (z := ⟨m''⟩) a b :=
  rfl

noncomputable def vectOneSumTensor : (KVVect ℂ 1).SumTensor := (KVVect.withSumTensor ℂ 1).2

theorem vectOneSumTensor_unit : vectOneSumTensor.unit = 𝟙_ (FGModuleCat.{0} ℂ) := rfl

theorem vectOneSumTensor_sum_finrank (V W : FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (show FGModuleCat.{0} ℂ from vectOneSumTensor.sum V W) =
      Module.finrank ℂ V + Module.finrank ℂ W :=
  Module.finrank_prod

theorem vectOneSumTensor_tensor_finrank (V W : FGModuleCat.{0} ℂ) :
    Module.finrank ℂ (show FGModuleCat.{0} ℂ from vectOneSumTensor.tensor V W) =
      Module.finrank ℂ V * Module.finrank ℂ W :=
  Module.finrank_tensorProduct (R := ℂ) (S := ℂ) (M := V) (M' := W)

noncomputable def vectTwoSumTensor : (KVVect ℂ 2).SumTensor := (KVVect.withSumTensor ℂ 2).2

theorem vectTwoSumTensor_sum : vectTwoSumTensor.sum ⟨1⟩ ⟨1⟩ = ⟨2⟩ := rfl

theorem vectTwoSumTensor_tensor : vectTwoSumTensor.tensor ⟨2⟩ ⟨3⟩ = ⟨6⟩ := rfl

end KVVect.Sanity

namespace KV2Vect.Sanity

variable {k : Type u} [Field k]

theorem regular_eq_of (X : KV2Vect k) :
    X.regular = FGModuleCat.of (Fin X.rank → k) (Fin X.rank → k) :=
  rfl

end KV2Vect.Sanity

/-! ### Matrices of vector spaces, the product, its unit and the symmetry -/

namespace KV2Vect.Sanity

variable {k : Type u} [Field k]

/-- The matrix of the identity maps gives the identity 2-morphism. -/
theorem ofMatrixMap_id_eq {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) :
    ofMatrixMap (fun i j => 𝟙 (M i j)) = 𝟙 (ofMatrix M) := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_id _ _) (x j i)

/-- Matrices of linear maps compose vertically entry by entry. -/
theorem ofMatrixMap_comp_eq {X Y : KV2Vect k}
    {M N P : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k} (φ : ∀ i j, M i j ⟶ N i j)
    (ψ : ∀ i j, N i j ⟶ P i j) :
    ofMatrixMap (fun i j => φ i j ≫ ψ i j) = ofMatrixMap φ ≫ ofMatrixMap ψ := by
  apply NatTrans.ext
  funext V
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j i
  exact LinearMap.congr_fun (LinearMap.lTensor_comp _ _ _) (x j i)

/-- A matrix of isomorphisms gives an isomorphism of the 1-morphisms of two matrices. -/
theorem nonempty_iso_ofMatrix_of_entries {X Y : KV2Vect k}
    {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k} (e : ∀ i j, M i j ≅ N i j) :
    Nonempty (ofMatrix M ≅ ofMatrix N) :=
  ⟨⟨ofMatrixMap fun i j => (e i j).hom, ofMatrixMap fun i j => (e i j).inv,
    (ofMatrixMap_comp_eq _ _).symm.trans
      ((congrArg ofMatrixMap (funext₂ fun i j => (e i j).hom_inv_id)).trans (ofMatrixMap_id_eq M)),
    (ofMatrixMap_comp_eq _ _).symm.trans
      ((congrArg ofMatrixMap (funext₂ fun i j => (e i j).inv_hom_id)).trans
        (ofMatrixMap_id_eq N))⟩⟩

/-- A 1-morphism `m ⟶ n` is an `m × n` matrix of vector spaces: two of them are isomorphic
exactly when their entries have the same dimensions. -/
theorem nonempty_iso_iff_finrank_matrix {X Y : KV2Vect k} (F G : X ⟶ Y) :
    Nonempty (F ≅ G) ↔
      ∀ i j, Module.finrank k (Hom.matrix F i j) = Module.finrank k (Hom.matrix G i j) := by
  constructor
  · rintro ⟨e⟩ i j
    let e' : (KV2Vect.Hom.functor F) ≅ (KV2Vect.Hom.functor G) :=
      ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
    exact (FGModuleCat.isoToLinearEquiv
      ((component Y j).mapIso (e'.app (simple X i)))).finrank_eq
  · intro h
    obtain ⟨a⟩ := nonempty_iso_ofMatrix F
    obtain ⟨b⟩ := nonempty_iso_ofMatrix G
    obtain ⟨c⟩ := nonempty_iso_ofMatrix_of_entries
      (M := Hom.matrix F) (N := Hom.matrix G) fun i j =>
        (LinearEquiv.ofFinrankEq (Hom.matrix F i j) (Hom.matrix G i j) (h i j)).toFGModuleCatIso
    exact ⟨a ≪≫ c ≪≫ b.symm⟩

/-- Every `m × n` matrix of natural numbers is the matrix of dimensions of a 1-morphism. -/
theorem exists_hom_finrank_matrix (X Y : KV2Vect k) (a : Fin X.rank → Fin Y.rank → ℕ) :
    ∃ F : X ⟶ Y, ∀ i j, Module.finrank k (Hom.matrix F i j) = a i j :=
  ⟨ofMatrix fun i j => FGModuleCat.of k (Fin (a i j) → k), fun i j =>
    (finrank_matrix_ofMatrix _ i j).trans (Module.finrank_fin_fun k)⟩

/-- The `(i, l)` entry of a composite is `⊕ⱼ Vᵢⱼ ⊗ Wⱼₗ`: dimensions multiply as matrices,
for all ranks. -/
theorem finrank_matrix_comp {X Y Z : KV2Vect k} (F : X ⟶ Y) (G : Y ⟶ Z) (i : Fin X.rank)
    (l : Fin Z.rank) : Module.finrank k (Hom.matrix (F ≫ G) i l) =
      ∑ j, Module.finrank k (Hom.matrix F i j) * Module.finrank k (Hom.matrix G j l) := by
  obtain ⟨a⟩ := nonempty_iso_ofMatrix F
  obtain ⟨b⟩ := nonempty_iso_ofMatrix G
  rw [(nonempty_iso_iff_finrank_matrix _ _).1
    ⟨Bicategory.whiskerRightIso a G ≪≫ Bicategory.whiskerLeftIso _ b⟩ i l,
    finrank_matrix_comp_ofMatrix]

/-- Objects of different ranks are not equivalent: the objects are the natural numbers. -/
theorem rank_eq_of_inverse {X Y : KV2Vect k} (F : X ⟶ Y) (G : Y ⟶ X) (e : F ≫ G ≅ 𝟙 X)
    (e' : G ≫ F ≅ 𝟙 Y) : X.rank = Y.rank := by
  let A : Matrix (Fin X.rank) (Fin Y.rank) ℚ :=
    Matrix.of fun i j => (Module.finrank k (Hom.matrix F i j) : ℚ)
  let B : Matrix (Fin Y.rank) (Fin X.rank) ℚ :=
    Matrix.of fun i j => (Module.finrank k (Hom.matrix G i j) : ℚ)
  have hAB : A * B = 1 := by
    ext i l
    have h := (nonempty_iso_iff_finrank_matrix _ _).1 ⟨e⟩ i l
    rw [finrank_matrix_comp, finrank_matrix_id] at h
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact_mod_cast h
  have hBA : B * A = 1 := by
    ext i l
    have h := (nonempty_iso_iff_finrank_matrix _ _).1 ⟨e'⟩ i l
    rw [finrank_matrix_comp, finrank_matrix_id] at h
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact_mod_cast h
  have h := (LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' B)
    (by rw [← Matrix.toLin'_mul, hAB, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, hBA, Matrix.toLin'_one])).finrank_eq
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact h.symm

/-- The product takes `m`, `m'` to `mm'` and has the unit `1` on both sides. -/
theorem tensorObj_mul_and_unit (X : KV2Vect k) (m m' : ℕ) :
    tensorObj (⟨m⟩ : KV2Vect k) ⟨m'⟩ = ⟨m * m'⟩ ∧ tensorObj X (tensorUnit k) = X ∧
      tensorObj (tensorUnit k) X = X :=
  ⟨rfl, congrArg KV2Vect.mk (Nat.mul_one _), congrArg KV2Vect.mk (Nat.one_mul _)⟩

/-- The product of two 1-morphisms has the Kronecker product as matrix, the pairs in
lexicographic order. -/
theorem finrank_matrix_tensorHom {X X' Y Y' : KV2Vect k} (F : X ⟶ X') (G : Y ⟶ Y')
    (i : Fin X.rank) (i' : Fin Y.rank) (j : Fin X'.rank) (j' : Fin Y'.rank) :
    Module.finrank k (Hom.matrix (tensorHom F G) (finProdFinEquiv (i, i'))
        (finProdFinEquiv (j, j'))) =
      Module.finrank k (Hom.matrix F i j) * Module.finrank k (Hom.matrix G i' j') := by
  refine (finrank_matrix_ofMatrix (X := tensorObj X Y) (Y := tensorObj X' Y')
    (kronecker (Hom.matrix F) (Hom.matrix G)) _ _).trans ?_
  unfold kronecker
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Module.finrank_tensorProduct (R := k) (S := k) (M := Hom.matrix F i j)
    (M' := Hom.matrix G i' j')

/-- The product respects composition of 1-morphisms, up to isomorphism. -/
theorem nonempty_iso_tensorHom_comp {X X' X'' Y Y' Y'' : KV2Vect k} (F : X ⟶ X') (F' : X' ⟶ X'')
    (G : Y ⟶ Y') (G' : Y' ⟶ Y'') :
    Nonempty (tensorHom (F ≫ F') (G ≫ G') ≅ tensorHom F G ≫ tensorHom F' G') := by
  refine (nonempty_iso_iff_finrank_matrix _ _).2 fun p q => ?_
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [finrank_matrix_tensorHom, finrank_matrix_comp, finrank_matrix_comp, finrank_matrix_comp,
    Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [finrank_matrix_tensorHom, finrank_matrix_tensorHom]
  ring

/-- The product of identities is the identity, up to isomorphism. -/
theorem nonempty_iso_tensorHom_id (X Y : KV2Vect k) :
    Nonempty (tensorHom (𝟙 X) (𝟙 Y) ≅ 𝟙 (tensorObj X Y)) := by
  refine (nonempty_iso_iff_finrank_matrix _ _).2 fun p q => ?_
  obtain ⟨⟨i, i'⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, j'⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [finrank_matrix_tensorHom, finrank_matrix_id, finrank_matrix_id, finrank_matrix_id]
  by_cases h : i = j <;> by_cases h' : i' = j' <;> simp [h, h']

/-- The symmetry `m ⊗ m' ⟶ m' ⊗ m`: the permutation matrix of `(i, i') ↦ (i', i)`, entries of
dimension `1` or `0`; the symmetry in the other order is inverse to it. -/
theorem exists_symmetry (X Y : KV2Vect k) :
    ∃ (s : tensorObj X Y ⟶ tensorObj Y X) (t : tensorObj Y X ⟶ tensorObj X Y),
      (∀ i i' j j', Module.finrank k (Hom.matrix s (finProdFinEquiv (i, i'))
          (finProdFinEquiv (j', j))) = if i = j ∧ i' = j' then 1 else 0) ∧
        Nonempty (s ≫ t ≅ 𝟙 (tensorObj X Y)) ∧ Nonempty (t ≫ s ≅ 𝟙 (tensorObj Y X)) := by
  let swap : ∀ a b : ℕ, Fin (a * b) → Fin (b * a) := fun _ _ p =>
    finProdFinEquiv (finProdFinEquiv.symm p).swap
  have hswap : ∀ (a b : ℕ) (p : Fin (a * b)), swap b a (swap a b p) = p := fun a b p => by
    simp only [swap, Equiv.symm_apply_apply, Prod.swap_swap, Equiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := exists_hom_finrank_matrix (tensorObj X Y) (tensorObj Y X)
    fun p q => if swap X.rank Y.rank p = q then 1 else 0
  obtain ⟨t, ht⟩ := exists_hom_finrank_matrix (tensorObj Y X) (tensorObj X Y)
    fun p q => if swap Y.rank X.rank p = q then 1 else 0
  refine ⟨s, t, fun i i' j j' => ?_, (nonempty_iso_iff_finrank_matrix _ _).2 fun p r => ?_,
    (nonempty_iso_iff_finrank_matrix _ _).2 fun p r => ?_⟩
  · rw [hs]
    simp only [swap, Equiv.symm_apply_apply, Prod.swap_prod_mk, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, and_comm]
  · rw [finrank_matrix_comp, finrank_matrix_id,
      Finset.sum_eq_single (swap X.rank Y.rank p)
        (fun q _ hq => by rw [hs, if_neg (Ne.symm hq), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      hs, ht, if_pos rfl, one_mul, hswap X.rank Y.rank p]
  · rw [finrank_matrix_comp, finrank_matrix_id,
      Finset.sum_eq_single (swap Y.rank X.rank p)
        (fun q _ hq => by rw [ht, if_neg (Ne.symm hq), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h),
      hs, ht, if_pos rfl, one_mul, hswap Y.rank X.rank p]

end KV2Vect.Sanity
