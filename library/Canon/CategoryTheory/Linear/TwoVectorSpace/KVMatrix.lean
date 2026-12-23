import Canon.AlgebraicTopology.TQFT.Invertible.Classification
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Finite

open CategoryTheory

universe u

namespace KV2Vect

variable {k : Type u} [Field k]

/-- A `k`-vector space `V` regarded as a module over `kⁿ` through the `i`-th coordinate:
`a • v = aᵢ • v`. (A type synonym, so that the action of `kⁿ` is not confused with any other.)
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def CoordModule (n : ℕ) (_i : Fin n) (V : Type u) : Type u := V

namespace CoordModule

variable {n : ℕ} {i : Fin n} {V : Type u} [AddCommGroup V] [Module k V]

instance instAddCommGroup : AddCommGroup (CoordModule n i V) := inferInstanceAs (AddCommGroup V)

instance instModuleField : Module k (CoordModule n i V) := inferInstanceAs (Module k V)

/-- `kⁿ` acts on the `i`-th coordinate module through the `i`-th coordinate. -/
instance instModulePi : Module (Fin n → k) (CoordModule n i V) :=
  Module.compHom V (Pi.evalRingHom (fun _ : Fin n => k) i)

theorem smul_def (a : Fin n → k) (v : CoordModule n i V) :
    a • v = (show V from a i • (show V from v)) := rfl

instance instIsScalarTower : IsScalarTower k (Fin n → k) (CoordModule n i V) :=
  ⟨fun c a v => mul_smul c (a i) (show V from v)⟩

instance instFiniteField [Module.Finite k V] : Module.Finite k (CoordModule n i V) :=
  inferInstanceAs (Module.Finite k V)

instance instFinitePi [Module.Finite k V] : Module.Finite (Fin n → k) (CoordModule n i V) :=
  Module.Finite.of_restrictScalars_finite k (Fin n → k) (CoordModule n i V)

end CoordModule

/-- The `i`-th coordinate inclusion `Vect ⥤ Mod_fd(kⁿ)` of the object `n`: a finite-dimensional
vector space `V` goes to `V` with `kⁿ` acting through its `i`-th coordinate (the `i`-th copy of
`Vect` in `Vectⁿ`).
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def inclusion (X : KV2Vect k) (i : Fin X.rank) : FGModuleCat.{u} k ⥤ X.Carrier where
  obj V := FGModuleCat.of (Fin X.rank → k) (CoordModule X.rank i V)
  map f := FGModuleCat.ofHom
    { toFun := fun v => f.hom.hom v
      map_add' := fun v w => map_add f.hom.hom v w
      map_smul' := fun a v => map_smul f.hom.hom (a i) v }
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_additive (X : KV2Vect k) (i : Fin X.rank) : (inclusion X i).Additive :=
  ⟨by intros; rfl⟩

instance inclusion_linear (X : KV2Vect k) (i : Fin X.rank) : (inclusion X i).Linear k :=
  ⟨by intros; rfl⟩

/-- The `i`-th simple module `Sᵢ` of the object `n`: the field `k`, with `kⁿ` acting through its
`i`-th coordinate. The regular module `kⁿ` (`KV2Vect.regular`) is the sum of the `Sᵢ`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def simple (X : KV2Vect k) (i : Fin X.rank) : X.Carrier :=
  (inclusion X i).obj (FGModuleCat.of k k)

open ModuleCat in
/-- A finitely generated module over `kⁿ` is finite-dimensional over `k` (acting through the
diagonal `k → kⁿ`). -/
theorem finite_carrier (X : KV2Vect k) (W : X.Carrier) : Module.Finite k W :=
  Module.Finite.trans (Fin X.rank → k) W

open ModuleCat in
/-- Multiplication by the `j`-th coordinate idempotent `eⱼ ∈ kⁿ` on a module over `kⁿ`, as a
`k`-linear endomorphism. -/
def coordIdem (X : KV2Vect k) (j : Fin X.rank) (W : X.Carrier) : W →ₗ[k] W where
  toFun w := (Pi.single j (1 : k) : Fin X.rank → k) • w
  map_add' v w := smul_add _ v w
  map_smul' c w := smul_comm _ c w

open ModuleCat in
/-- The `j`-th component `W ↦ eⱼ W` of a module over `kⁿ`, where `eⱼ ∈ kⁿ` is the `j`-th
coordinate idempotent: a functor `Mod_fd(kⁿ) ⥤ Vect` (the `j`-th projection `Vectⁿ ⥤ Vect`).
The vector space `eⱼ W` is the image of multiplication by `eⱼ`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def component (X : KV2Vect k) (j : Fin X.rank) : X.Carrier ⥤ FGModuleCat.{u} k where
  obj W :=
    haveI := finite_carrier X W
    FGModuleCat.of k (LinearMap.range (coordIdem X j W))
  map {W W'} f :=
    haveI := finite_carrier X W
    haveI := finite_carrier X W'
    FGModuleCat.ofHom
      ((f.hom.hom.restrictScalars k).restrict (p := LinearMap.range (coordIdem X j W))
        (q := LinearMap.range (coordIdem X j W'))
        (by
          rintro _ ⟨w, rfl⟩
          exact ⟨f.hom.hom w, (map_smul f.hom.hom _ w).symm⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

instance component_additive (X : KV2Vect k) (j : Fin X.rank) : (component X j).Additive :=
  ⟨by intros; rfl⟩

instance component_linear (X : KV2Vect k) (j : Fin X.rank) : (component X j).Linear k :=
  ⟨by intros; rfl⟩

/-- **The matrix of a 1-morphism** `F : m → n` of `Vect₂`: the `m × n` matrix of
finite-dimensional vector spaces whose `(i, j)` entry is `eⱼ F(Sᵢ)`, the `j`-th component of the
value of `F` on the `i`-th simple module.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, where 1-morphisms
  of this category are described by matrices of finite-dimensional vector spaces.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def Hom.matrix {X Y : KV2Vect k} (F : Hom X Y) (i : Fin X.rank) (j : Fin Y.rank) :
    FGModuleCat.{u} k :=
  (component Y j).obj (F.functor.obj (simple X i))

/-- **The matrix of a 2-morphism** `η : F ⟶ G` of `Vect₂`: the matrix of linear maps whose
`(i, j)` entry is the `j`-th component of `η` at the `i`-th simple module.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, where 2-morphisms
  are described by matrices of linear maps.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def Hom.matrixMap {X Y : KV2Vect k} {F G : Hom X Y} (η : F.functor ⟶ G.functor)
    (i : Fin X.rank) (j : Fin Y.rank) : F.matrix i j ⟶ G.matrix i j :=
  (component Y j).map (η.app (simple X i))

/-- The underlying type of the value at `V` of the 1-morphism of a matrix `M`: the family, over
the target index `j`, of the direct sums `⊕ᵢ eᵢV ⊗ Mᵢⱼ` (finite products over the source index
`i`). (A type synonym, so that the action of `kⁿ` on the index `j` is not confused with an action
on the index `i` when the two ranks are equal.)
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
def OfMatrixObj {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k)
    (V : X.Carrier) : Type u :=
  ∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)

namespace OfMatrixObj

variable {X Y : KV2Vect k} {M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k} {V : X.Carrier}

instance instAddCommGroup : AddCommGroup (OfMatrixObj M V) :=
  inferInstanceAs (AddCommGroup
    (∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)))

instance instModuleField : Module k (OfMatrixObj M V) :=
  inferInstanceAs (Module k
    (∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)))

/-- `kⁿ` acts on the target index: `(a • x) j = aⱼ • x j`. -/
instance instModulePi : Module (Fin Y.rank → k) (OfMatrixObj M V) :=
  Pi.module' (f := fun _ : Fin Y.rank => k)
    (g := fun j : Fin Y.rank =>
      ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j))

theorem smul_apply (a : Fin Y.rank → k) (x : OfMatrixObj M V) (j : Fin Y.rank) :
    (a • x) j = a j • x j := rfl

instance instIsScalarTower : IsScalarTower k (Fin Y.rank → k) (OfMatrixObj M V) :=
  ⟨fun c a x => funext fun j => mul_smul c (a j) (x j)⟩

instance instFiniteField : Module.Finite k (OfMatrixObj M V) :=
  inferInstanceAs (Module.Finite k
    (∀ j : Fin Y.rank, ∀ i : Fin X.rank, TensorProduct k ((component X i).obj V) (M i j)))

instance instFinitePi : Module.Finite (Fin Y.rank → k) (OfMatrixObj M V) :=
  Module.Finite.of_restrictScalars_finite k (Fin Y.rank → k) (OfMatrixObj M V)

end OfMatrixObj

/-- The functor `Mod_fd(kᵐ) ⥤ Mod_fd(kⁿ)` of an `m × n` matrix `M` of finite-dimensional vector
spaces: `V ↦ (⊕ᵢ eᵢV ⊗ Mᵢⱼ)ⱼ`, with `kⁿ` acting on the index `j`; on morphisms, `eᵢ f ⊗ 1`
entrywise.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, prose.
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def ofMatrixFunctor {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) : X.Carrier ⥤ Y.Carrier where
  obj V := FGModuleCat.of (Fin Y.rank → k) (OfMatrixObj M V)
  map {V W} f := FGModuleCat.ofHom
    { toFun := fun x j i => LinearMap.rTensor (M i j) ((component X i).map f).hom.hom (x j i)
      map_add' := fun x y => funext fun j => funext fun i => map_add _ (x j i) (y j i)
      map_smul' := fun a x => funext fun j => funext fun i => map_smul _ (a j) (x j i) }
  map_id V := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    show LinearMap.rTensor (M i j) ((component X i).map (𝟙 V)).hom.hom (x j i) = x j i
    rw [CategoryTheory.Functor.map_id]
    exact LinearMap.congr_fun (LinearMap.rTensor_id _ _) (x j i)
  map_comp f g := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    show LinearMap.rTensor (M i j) ((component X i).map (f ≫ g)).hom.hom (x j i) =
      LinearMap.rTensor (M i j) ((component X i).map g).hom.hom
        (LinearMap.rTensor (M i j) ((component X i).map f).hom.hom (x j i))
    rw [CategoryTheory.Functor.map_comp]
    exact LinearMap.congr_fun (LinearMap.rTensor_comp _ _ _) (x j i)

instance ofMatrixFunctor_additive {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) : (ofMatrixFunctor M).Additive :=
  ⟨by
    intro V W f g
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    show LinearMap.rTensor (M i j) ((component X i).map (f + g)).hom.hom (x j i) =
      LinearMap.rTensor (M i j) ((component X i).map f).hom.hom (x j i) +
        LinearMap.rTensor (M i j) ((component X i).map g).hom.hom (x j i)
    rw [Functor.map_add]
    exact LinearMap.congr_fun (LinearMap.rTensor_add _ _ _) (x j i)⟩

instance ofMatrixFunctor_linear {X Y : KV2Vect k}
    (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) : (ofMatrixFunctor M).Linear k :=
  ⟨by
    intro V W f r
    apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext j i
    show LinearMap.rTensor (M i j) ((component X i).map (r • f)).hom.hom (x j i) =
      r • LinearMap.rTensor (M i j) ((component X i).map f).hom.hom (x j i)
    rw [Functor.map_smul]
    exact LinearMap.congr_fun (LinearMap.rTensor_smul _ _ _) (x j i)⟩

/-- **The 1-morphism of a matrix**: the 1-morphism `m → n` of `Vect₂` given by an `m × n` matrix
`M` of finite-dimensional vector spaces, the additive `k`-linear functor `V ↦ (⊕ᵢ eᵢV ⊗ Mᵢⱼ)ⱼ`.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9, on 1-morphisms of the
  2-category of 2-vector spaces as matrices of vector spaces.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (1-morphisms as matrices of vector spaces).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def ofMatrix {X Y : KV2Vect k} (M : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k) :
    X ⟶ Y :=
  (Hom.mk (ofMatrixFunctor M) : Hom X Y)

/-- Tensoring on the left with a linear map commutes with tensoring on the right with another
(both composites are `f ⊗ g`). -/
theorem lTensor_rTensor_comm {A B C D : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] (f : A →ₗ[k] B)
    (g : C →ₗ[k] D) (t : TensorProduct k A C) :
    LinearMap.lTensor B g (LinearMap.rTensor C f t) =
      LinearMap.rTensor D f (LinearMap.lTensor A g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a c => simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The 2-morphism of a matrix of linear maps**: for two `m × n` matrices `M`, `N` of
finite-dimensional vector spaces and a matrix `φ` of linear maps `M i j → N i j`, the natural
transformation `ofMatrix M ⟶ ofMatrix N` with components `1 ⊗ φ i j` entrywise.
See more: Schommer-Pries, Invertible topological field theories, §1.1, p. 9 (2-morphisms as
  matrices of linear maps).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
  3-dimensional bordism 2-category, Definition A.2 (2-morphisms as matrices of linear maps).
Catalogue: qt-con-kapranov-voevodsky-2-category-of-2-vector-spaces. -/
noncomputable def ofMatrixMap {X Y : KV2Vect k}
    {M N : Fin X.rank → Fin Y.rank → FGModuleCat.{u} k} (φ : ∀ i j, M i j ⟶ N i j) :
    ofMatrix M ⟶ ofMatrix N :=
  ({ app := fun V => FGModuleCat.ofHom
        { toFun := fun x j i =>
            LinearMap.lTensor ((component X i).obj V) (φ i j).hom.hom (x j i)
          map_add' := fun x y => funext fun j => funext fun i => map_add _ (x j i) (y j i)
          map_smul' := fun a x => funext fun j => funext fun i => map_smul _ (a j) (x j i) }
     naturality := fun V W f => by
        apply FGModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext j i
        exact lTensor_rTensor_comm ((component X i).map f).hom.hom (φ i j).hom.hom (x j i) } :
    ofMatrixFunctor M ⟶ ofMatrixFunctor N)

end KV2Vect
