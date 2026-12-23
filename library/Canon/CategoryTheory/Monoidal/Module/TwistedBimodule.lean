import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.CategoryTheory.Monoidal.Module.Twisted
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

universe v u

open CategoryTheory MonoidalCategory Limits Opposite

namespace TensorProduct

variable (K : Type u) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Linear maps out of `Π_i M_i ⊗ N_i` agree if they agree on the generators `(a ⊗ b)_i`. -/
theorem pi_tensor_ext {M N : ι → Type u} {P : Type u}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] [AddCommGroup P] [Module K P] {φ ψ : (∀ i, M i ⊗[K] N i) →ₗ[K] P}
    (h : ∀ i a b, φ (Pi.single i (a ⊗ₜ b)) = ψ (Pi.single i (a ⊗ₜ b))) : φ = ψ :=
  LinearMap.pi_ext' fun i => TensorProduct.ext' fun a b => h i a b

/-- Linear maps out of `Π_i (Π_p M_p ⊗ N_{pi}) ⊗ P_i` agree if they agree on the generators
`((a ⊗ b)_p ⊗ c)_i`. -/
theorem pi_tensor_ext₂ {M : ι → Type u}
    {N : ι → ι → Type u} {P : ι → Type u} {R : Type u} [∀ p, AddCommGroup (M p)]
    [∀ p, Module K (M p)] [∀ p i, AddCommGroup (N p i)] [∀ p i, Module K (N p i)]
    [∀ i, AddCommGroup (P i)] [∀ i, Module K (P i)] [AddCommGroup R] [Module K R]
    {φ ψ : (∀ i, (∀ p, M p ⊗[K] N p i) ⊗[K] P i) →ₗ[K] R}
    (h : ∀ i p a b c, φ (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) =
      ψ (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c))) : φ = ψ :=
  pi_tensor_ext K fun i x c => by
    have : φ ∘ₗ LinearMap.single K _ i ∘ₗ (mk K _ _).flip c =
        ψ ∘ₗ LinearMap.single K _ i ∘ₗ (mk K _ _).flip c :=
      pi_tensor_ext K fun p a b => h i p a b c
    exact LinearMap.congr_fun this x

/-- Linear maps out of `Π_i (Π_q (Π_p M_p ⊗ N_{pq}) ⊗ P_{qi}) ⊗ Q_i` agree if they agree on
the generators `(((a ⊗ b)_p ⊗ c)_q ⊗ d)_i`. -/
theorem pi_tensor_ext₃ {M : ι → Type u}
    {N : ι → ι → Type u} {P : ι → ι → Type u} {Q : ι → Type u} {R : Type u}
    [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)] [∀ p q, AddCommGroup (N p q)]
    [∀ p q, Module K (N p q)] [∀ q i, AddCommGroup (P q i)] [∀ q i, Module K (P q i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] [AddCommGroup R] [Module K R]
    {φ ψ : (∀ i, (∀ q, (∀ p, M p ⊗[K] N p q) ⊗[K] P q i) ⊗[K] Q i) →ₗ[K] R}
    (h : ∀ i q p a b c d, φ (Pi.single i (Pi.single q (Pi.single p (a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d)) =
      ψ (Pi.single i (Pi.single q (Pi.single p (a ⊗ₜ b) ⊗ₜ c) ⊗ₜ d))) : φ = ψ :=
  pi_tensor_ext K fun i x d => by
    have : φ ∘ₗ LinearMap.single K _ i ∘ₗ (mk K _ _).flip d =
        ψ ∘ₗ LinearMap.single K _ i ∘ₗ (mk K _ _).flip d :=
      pi_tensor_ext₂ K fun q p a b c => h i q p a b c d
    exact LinearMap.congr_fun this x

end TensorProduct

namespace CategoryTheory

section AdjointBimodule

/-- `N : b ⟶ a` is a *left adjoint* of the 1-morphism `M : a ⟶ b` in the DSPS convention:
`ev : N ≫ M ⟶ 𝟙 b`, `coev : 𝟙 a ⟶ M ≫ N` with the zig-zag identities. For bimodules (an
`A`-`B`-bimodule is a 1-cell `A ⟶ B`, composed by `⊗_B`) these are `ev : N ⊗_A M → B` and
`coev : A → M ⊗_B N`. This is Mathlib's `Bicategory.Adjunction M N` (unit `coev`, counit `ev`),
which Mathlib writes `M ⊣ N`.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Remark 2.17, p. 24.
Catalogue: qt-def-bimodules-as-1-morphisms-and-adjoint-bimodules-dsps-conventi. -/
abbrev Bicategory.LeftAdjointDSPS {B : Type*} [Bicategory B] {a b : B} (N : b ⟶ a)
    (M : a ⟶ b) :=
  Bicategory.Adjunction M N

end AdjointBimodule

section DualBimodule

variable (R S M : Type*) [Ring R] [Ring S] [AddCommGroup M] [Module S M] [Module Rᵐᵒᵖ M]

/-- The *left dual* `N = Hom_R(M_R, R_R)` of an `S`-`R`-bimodule `M`: right `R`-linear maps
`M → R`, a left `R`-module by `(r • f) m = r * f m`, and a right `S`-module through Mathlib's
`Module Sᵈᵐᵃ` action, `(DomMulAct.mk s • f) m = f (s • m)`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.1, p. 234.
Catalogue: qt-def-dual-bimodule. -/
abbrev Bimodule.leftDual := M →ₗ[Rᵐᵒᵖ] R

variable {R S M} in
/-- The left `R`-action and the right `S`-action on the left dual `Hom_R(M_R, R_R)` commute,
`(r • f) · s = r • (f · s)`: its `R`-`S`-bimodule structure.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.1, p. 234.
Catalogue: qt-def-dual-bimodule. -/
instance Bimodule.leftDual.smulCommClass [SMulCommClass Rᵐᵒᵖ S M] :
    SMulCommClass R Sᵈᵐᵃ (Bimodule.leftDual R M) :=
  ⟨fun _ _ _ => LinearMap.ext fun _ => rfl⟩

variable {R S M} in
/-- The right `S`-action and the left `R`-action on the left dual `Hom_R(M_R, R_R)` commute,
`(r • f) · s = r • (f · s)`: its `R`-`S`-bimodule structure.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, §3.8.1, p. 234.
Catalogue: qt-def-dual-bimodule. -/
instance Bimodule.leftDual.smulCommClass' [SMulCommClass Rᵐᵒᵖ S M] :
    SMulCommClass Sᵈᵐᵃ R (Bimodule.leftDual R M) :=
  ⟨fun _ _ _ => LinearMap.ext fun _ => rfl⟩

end DualBimodule

section ClosedDuals

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The duality functor `X ↦ *X`, `*X` representing `W ↦ Hom(X ⊗ W, 𝟙)` (the internal hom
`[X, 𝟙]`): the source's `(Hom(X, -) ⊠ id)(T^R 𝟙)` computed by its chain of isomorphisms.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Proof of
Definition-Proposition 4.1 (3 ⇒ 1), p. 47.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
def MonoidalClosed.leftDualOfClosed [MonoidalClosed C] : Cᵒᵖ ⥤ C :=
  MonoidalClosed.internalHom.flip.obj (𝟙_ C)

/-- The duality functor `X ↦ X*` in its representing-object form: `X*` represents
`W ↦ Hom(W ⊗ X, 𝟙)` (the internal hom of `Cᴹᵒᵖ`). This form is ours, not the source's literal
formula `X* = (id ⊠ Hom(X, -))(T^R 𝟙)`, which needs `C ⊠ C`. The source's printed chain ends in
`Hom(𝟙, Y ⊗ X*) ≅ Hom(X, Y)`; that holds here, naturally in `Y`, when `X` has a right dual.
Not claimed: `X* ≅ (id ⊠ Hom(X, -))(T^R 𝟙)` for `C` in `Pr` and `X` compact projective.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Proof of
Definition-Proposition 4.1 (3 ⇒ 1), p. 47.
Catalogue: qt-con-construction-of-the-duality-functors-x-and-x-from-the-right. -/
def MonoidalClosed.rightDualOfClosed [MonoidalClosed Cᴹᵒᵖ] : Cᵒᵖ ⥤ C :=
  (mopFunctor C).op ⋙ MonoidalClosed.internalHom.flip.obj (𝟙_ Cᴹᵒᵖ) ⋙ unmopFunctor C

end ClosedDuals

section MatrixCategory

variable (K : Type u) [Field K] (m : ℕ)

/-- The matrix category `Mat_{m,m}`: `m × m` matrices of finite-dimensional `K`-spaces
(`K = ℂ` in the source), entrywise linear maps as morphisms; its tensor structure is
`MatrixCategory.monoidalCategory`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def MatrixCategory : Type (u + 1) := Fin m → Fin m → FGModuleCat.{u} K

/-- The category structure of `Mat_{m,m}`: entrywise linear maps. `MatrixCategory` is a type
synonym carrying only this structure, so Mathlib's pointwise monoidal structure on `Pi` types
does not apply to it.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
instance MatrixCategory.category : Category.{u} (MatrixCategory K m) :=
  inferInstanceAs (Category (Fin m → Fin m → FGModuleCat.{u} K))

/-- The product `(A ✷ B)_{jl} = ⊕_i A_{ji} ⊗ B_{il}` of `Mat_{m,m}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
abbrev MatrixCategory.tensorObj (A B : MatrixCategory K m) : Fin m → Fin m → FGModuleCat.{u} K :=
  fun j l => FGModuleCat.of K (∀ i : Fin m, TensorProduct K (A j i) (B i l))

/-- The unit `1_{jl} = K` if `j = l`, `0` otherwise, of `Mat_{m,m}`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
abbrev MatrixCategory.tensorUnit : Fin m → Fin m → FGModuleCat.{u} K :=
  fun j l => FGModuleCat.of K (Fin (if j = l then 1 else 0) → K)

/-- The product `✷ : Mat_{m,m} × Mat_{m,m} → Mat_{m,m}` as a bifunctor: `(A, B) ↦ A ✷ B` on
objects and `(f ✷ g)_{jl} = Π_i (f_{ji} ⊗ g_{il})` on morphisms.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def MatrixCategory.tensor : MatrixCategory K m × MatrixCategory K m ⥤ MatrixCategory K m where
  obj X := tensorObj K m X.1 X.2
  map {X Y} f j l := FGModuleCat.ofHom
    (LinearMap.piMap fun i => TensorProduct.map (f.1 j i).hom.hom (f.2 i l).hom.hom)
  map_id X := by
    funext j l
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    change TensorProduct.map LinearMap.id LinearMap.id (x i) = x i
    rw [TensorProduct.map_id, LinearMap.id_apply]
  map_comp {X Y Z} f g := by
    funext j l
    refine FGModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => ?_)
    change TensorProduct.map ((g.1 j i).hom.hom ∘ₗ (f.1 j i).hom.hom)
        ((g.2 i l).hom.hom ∘ₗ (f.2 i l).hom.hom) (x i) =
      TensorProduct.map (g.1 j i).hom.hom (g.2 i l).hom.hom
        (TensorProduct.map (f.1 j i).hom.hom (f.2 i l).hom.hom (x i))
    rw [TensorProduct.map_comp, LinearMap.comp_apply]

namespace MatrixCategory

variable {K m}

open TensorProduct

/-- An isomorphism of `m × m` matrices of spaces from isomorphisms of their entries.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
@[simps]
def isoMk {A B : MatrixCategory K m} (e : ∀ j l, A j l ≅ B j l) : A ≅ B where
  hom j l := (e j l).hom
  inv j l := (e j l).inv
  hom_inv_id := by funext j l; exact (e j l).hom_inv_id
  inv_hom_id := by funext j l; exact (e j l).inv_hom_id

section Generic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ι → Type u} {N : ι → ι → Type u}
  {P : ι → Type u} [∀ p, AddCommGroup (M p)] [∀ p, Module K (M p)]
  [∀ p i, AddCommGroup (N p i)] [∀ p i, Module K (N p i)] [∀ i, AddCommGroup (P i)]
  [∀ i, Module K (P i)]

variable (K M N P) in
/-- The entry `(A ✷ B) ✷ C ≅ A ✷ (B ✷ C)` of the associator of `Mat_{m,m}`:
`Π_i (Π_p A_p ⊗ B_{pi}) ⊗ C_i ≅ Π_p A_p ⊗ (Π_i B_{pi} ⊗ C_i)`, by distributivity of `⊗` over
finite products, exchange of the two products and `TensorProduct.assoc`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def piAssoc : (∀ i, (∀ p, M p ⊗[K] N p i) ⊗[K] P i) ≃ₗ[K] ∀ p, M p ⊗[K] ∀ i, N p i ⊗[K] P i :=
  LinearEquiv.piCongrRight (fun i => piLeft K (P i) fun p => M p ⊗[K] N p i) ≪≫ₗ
    { toFun := fun x p i => x i p
      invFun := fun y i p => y p i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } ≪≫ₗ
    LinearEquiv.piCongrRight fun p =>
      LinearEquiv.piCongrRight (fun i => TensorProduct.assoc K (M p) (N p i) (P i)) ≪≫ₗ
        (piRight K K (M p) fun i => N p i ⊗[K] P i).symm

end Generic

section Unit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ι → Type u} [∀ i, AddCommGroup (N i)]
  [∀ i, Module K (N i)]

variable (K N) in
/-- The entry `1 ✷ A ≅ A` of the left unitor of `Mat_{m,m}`: `Π_i 1_{ji} ⊗ A_i ≅ A_j`,
`(u ⊗ a)_j ↦ (Σ_t u_t) • a`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def piLeftUnitor (j : ι) : (∀ i, (Fin (if j = i then 1 else 0) → K) ⊗[K] N i) ≃ₗ[K] N j :=
  LinearEquiv.ofLinearMap
    (lift (LinearMap.lsmul K (N j) ∘ₗ ∑ t, LinearMap.proj t) ∘ₗ LinearMap.proj j)
    (LinearMap.single K (fun i => (Fin (if j = i then 1 else 0) → K) ⊗[K] N i) j ∘ₗ
      mk K _ _ fun _ => 1)
    (by
      ext a
      simp only [LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.coe_single,
        Function.comp_apply, mk_apply, Function.eval, Pi.single_eq_same, lift.tmul,
        LinearMap.coe_sum, Finset.sum_apply, Finset.sum_const, Finset.card_univ, ↓reduceIte,
        Fintype.card_unique, one_smul, LinearMap.lsmul_apply, LinearMap.id_coe, id_eq])
    (by
      have unitEntry_self (u : Fin (if j = j then 1 else 0) → K) :
          (∑ t, u t) • (fun _ => 1 : Fin (if j = j then 1 else 0) → K) = u := by
        have : Subsingleton (Fin (if j = j then 1 else 0)) := by rw [if_pos rfl]; infer_instance
        funext t
        simp only [Fintype.sum_subsingleton u t, Pi.smul_apply, smul_eq_mul, mul_one]
      refine pi_tensor_ext K fun i u a => ?_
      rcases eq_or_ne j i with rfl | h
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply,
          Pi.single_eq_same, lift.tmul, LinearMap.sum_apply,
          LinearMap.lsmul_apply, mk_apply, LinearMap.coe_single]
        rw [← smul_tmul, unitEntry_self]
      ·
        have : IsEmpty (Fin (if j = i then 1 else 0)) := by rw [if_neg h]; infer_instance
        obtain rfl := Subsingleton.elim u 0
        simp only [zero_tmul, Pi.single_zero,
          map_zero])

variable (K N) in
/-- The entry `A ✷ 1 ≅ A` of the right unitor of `Mat_{m,m}`: `Π_i A_i ⊗ 1_{il} ≅ A_l`,
`(a ⊗ u)_l ↦ (Σ_t u_t) • a`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def piRightUnitor (l : ι) : (∀ i, N i ⊗[K] (Fin (if i = l then 1 else 0) → K)) ≃ₗ[K] N l :=
  LinearEquiv.ofLinearMap
    (lift ((LinearMap.lsmul K (N l)).flip.compl₂ (∑ t, LinearMap.proj t)) ∘ₗ LinearMap.proj l)
    (LinearMap.single K (fun i => N i ⊗[K] (Fin (if i = l then 1 else 0) → K)) l ∘ₗ
      (mk K _ _).flip fun _ => 1)
    (by
      ext a
      simp only [LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.coe_single,
        Function.comp_apply, LinearMap.flip_apply, mk_apply, Function.eval, Pi.single_eq_same,
        lift.tmul, LinearMap.compl₂_apply, LinearMap.coe_sum, Finset.sum_apply,
        Finset.sum_const, Finset.card_univ, ↓reduceIte, Fintype.card_unique, one_smul,
        LinearMap.lsmul_apply, LinearMap.id_coe, id_eq])
    (by
      have unitEntry_self (u : Fin (if l = l then 1 else 0) → K) :
          (∑ t, u t) • (fun _ => 1 : Fin (if l = l then 1 else 0) → K) = u := by
        have : Subsingleton (Fin (if l = l then 1 else 0)) := by rw [if_pos rfl]; infer_instance
        funext t
        simp only [Fintype.sum_subsingleton u t, Pi.smul_apply, smul_eq_mul, mul_one]
      refine pi_tensor_ext K fun i a u => ?_
      rcases eq_or_ne i l with rfl | h
      · simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.proj_apply,
          Pi.single_eq_same, lift.tmul, LinearMap.sum_apply,
          LinearMap.compl₂_apply, LinearMap.lsmul_apply, LinearMap.flip_apply, mk_apply,
          LinearMap.coe_single]
        rw [smul_tmul, unitEntry_self]
      ·
        have : IsEmpty (Fin (if i = l then 1 else 0)) := by rw [if_neg h]; infer_instance
        obtain rfl := Subsingleton.elim u 0
        simp only [tmul_zero, Pi.single_zero,
          map_zero])

end Unit

section Entries

variable (A B C : Fin m → Fin m → FGModuleCat.{u} K) (j l : Fin m)

/-- The associator of `Mat_{m,m}` at the entry `(j, l)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def associatorEntry :
    FGModuleCat.of K (∀ i, (∀ p, A j p ⊗[K] B p i) ⊗[K] C i l) ≅
      FGModuleCat.of K (∀ p, A j p ⊗[K] ∀ i, B p i ⊗[K] C i l) :=
  (piAssoc K (fun p => A j p) (fun p i => B p i) (fun i => C i l)).toFGModuleCatIso

/-- The left unitor of `Mat_{m,m}` at the entry `(j, l)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def leftUnitorEntry :
    FGModuleCat.of K (∀ i, (Fin (if j = i then 1 else 0) → K) ⊗[K] A i l) ≅ A j l :=
  (piLeftUnitor K (fun i => A i l) j).toFGModuleCatIso

/-- The right unitor of `Mat_{m,m}` at the entry `(j, l)`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
def rightUnitorEntry :
    FGModuleCat.of K (∀ i, A j i ⊗[K] (Fin (if i = l then 1 else 0) → K)) ≅ A j l :=
  (piRightUnitor K (fun i => A j i) l).toFGModuleCatIso

end Entries

section Monoidal

/-- The monoidal data of `Mat_{m,m}`: `✷` (`MatrixCategory.tensor`), the unit
`MatrixCategory.tensorUnit`, the associator from `TensorProduct.assoc` and distributivity of `⊗`
over `Π_i`, the unitors from `K ⊗ V ≅ V` on the diagonal. Stated on the underlying matrices of
spaces, and installed on `MatrixCategory` by `MatrixCategory.monoidalCategory`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
abbrev monoidalStruct : MonoidalCategoryStruct (Fin m → Fin m → FGModuleCat.{u} K) where
  tensorObj := tensorObj K m
  whiskerLeft X _ _ g := (tensor K m).map ((𝟙 X, g) : (X, _) ⟶ (X, _))
  whiskerRight f Y := (tensor K m).map ((f, 𝟙 Y) : (_, Y) ⟶ (_, Y))
  tensorHom f g := (tensor K m).map ((f, g) : (_, _) ⟶ (_, _))
  tensorUnit := tensorUnit K m
  associator A B C := isoMk (associatorEntry A B C)
  leftUnitor A := isoMk (leftUnitorEntry A)
  rightUnitor A := isoMk (rightUnitorEntry A)

/-- The monoidal structure of `Mat_{m,m}` on the underlying matrices of spaces: pentagon and
triangle are checked on generators. Strictness holds only up to the structure isomorphisms.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
@[instance_reducible]
def monoidal : @MonoidalCategory (Fin m → Fin m → FGModuleCat.{u} K) _ :=
  @MonoidalCategory.ofTensorHom _ _ (monoidalStruct (K := K) (m := m))
    (id_tensorHom_id := fun A B => (tensor K m).map_id (A, B))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := @fun X₁ Y₁ Z₁ X₂ Y₂ Z₂ f₁ f₂ g₁ g₂ =>
      ((tensor K m).map_comp (X := ((X₁ : MatrixCategory K m), (X₂ : MatrixCategory K m)))
        (Y := ((Y₁ : MatrixCategory K m), (Y₂ : MatrixCategory K m)))
        (Z := ((Z₁ : MatrixCategory K m), (Z₂ : MatrixCategory K m))) (f₁, f₂) (g₁, g₂)).symm)
    (associator_naturality := @fun X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃ => by
      have tensorHom_single {A A' B B' : Fin m → Fin m → FGModuleCat.{u} K} (f : A ⟶ A')
          (g : B ⟶ B') (j l i : Fin m) (a : A j i) (b : B i l) :
          ((@MonoidalCategoryStruct.tensorHom _ _ monoidalStruct _ _ _ _ f g) j l).hom.hom
            (Pi.single i (a ⊗ₜ b)) = Pi.single i ((f j i).hom.hom a ⊗ₜ (g i l).hom.hom b) := by
        funext i'
        exact Pi.apply_single (fun i' t => TensorProduct.map (f j i').hom.hom (g i' l).hom.hom t)
          (fun _ => map_zero _) i _ i'
      have associator_single (A B C : Fin m → Fin m → FGModuleCat.{u} K) (j l i p : Fin m)
          (a : A j p) (b : B p i) (c : C i l) :
          ((@MonoidalCategoryStruct.associator _ _ monoidalStruct A B C).hom j l).hom.hom
            (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) =
              Pi.single p (a ⊗ₜ Pi.single i (b ⊗ₜ c)) := by
        change piAssoc K (fun p => A j p) (fun p i => B p i) (fun i => C i l)
          (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) = _
        funext p'
        simp only [piAssoc, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : (fun i' => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i')
            (Pi.single (M := fun i' => (∀ p, A j p ⊗[K] B p i') ⊗[K] C i' l) i
              (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) ⊗ₜ c) i') p') =
            Pi.single i (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) p' ⊗ₜ c) := by
          funext i'
          refine (Pi.apply_single (fun i' y => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i') y p')
            (fun _ => by simp only [piLeft, map_zero, Pi.zero_apply]) i _ i').trans ?_
          simp only [piLeft, LinearEquiv.trans_apply, comm_tmul, piRight_apply, piRightHom_tmul,
            LinearEquiv.piCongrRight_apply]
        rw [h1]
        have h2 : ∀ x : A j p' ⊗[K] B p' i,
            (LinearEquiv.piCongrRight fun i => TensorProduct.assoc K (A j p') (B p' i) (C i l))
              (Pi.single i (x ⊗ₜ c)) = Pi.single i (TensorProduct.assoc K _ _ _ (x ⊗ₜ c)) := by
          intro x
          funext i'
          exact Pi.apply_single (fun i' y => TensorProduct.assoc K (A j p') (B p' i') (C i' l) y)
            (fun _ => map_zero _) i _ i'
        rw [h2]
        by_cases h : p' = p
        · subst h
          simp only [Pi.single_eq_same, assoc_tmul, piRight_symm_single]
        · simp only [Pi.single_eq_of_ne h, zero_tmul, map_zero, Pi.single_zero]
      funext j l
      refine FGModuleCat.hom_ext (pi_tensor_ext₂ K (M := fun p => X₁ j p)
        (N := fun p i => X₂ p i) (P := fun i => X₃ i l) fun i p a b c => ?_)
      simp only [Pi.comp_apply, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      repeat (first | rw [tensorHom_single] | rw [associator_single])
      )
    (leftUnitor_naturality := @fun X Y f => by
      have tensorHom_single {A A' B B' : Fin m → Fin m → FGModuleCat.{u} K} (f : A ⟶ A')
          (g : B ⟶ B') (j l i : Fin m) (a : A j i) (b : B i l) :
          ((@MonoidalCategoryStruct.tensorHom _ _ monoidalStruct _ _ _ _ f g) j l).hom.hom
            (Pi.single i (a ⊗ₜ b)) = Pi.single i ((f j i).hom.hom a ⊗ₜ (g i l).hom.hom b) := by
        funext i'
        exact Pi.apply_single (fun i' t => TensorProduct.map (f j i').hom.hom (g i' l).hom.hom t)
          (fun _ => map_zero _) i _ i'
      have leftUnitor_single (A : Fin m → Fin m → FGModuleCat.{u} K) (j l : Fin m)
          (u : Fin (if j = j then 1 else 0) → K) (a : A j l) :
          ((@MonoidalCategoryStruct.leftUnitor _ _ monoidalStruct A).hom j l).hom.hom
            (Pi.single j (u ⊗ₜ a)) = (∑ t, u t) • a := by
        change piLeftUnitor K (fun i => A i l) j (Pi.single j (u ⊗ₜ a)) = _
        simp only [piLeftUnitor, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.single_eq_same, lift.tmul, LinearMap.sum_apply,
          LinearMap.lsmul_apply]
      funext j l
      refine FGModuleCat.hom_ext (pi_tensor_ext K (M := fun i => tensorUnit K m j i)
        (N := fun i => X i l) fun i u a => ?_)
      rcases eq_or_ne j i with rfl | h
      · simp only [Pi.comp_apply, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
        repeat (first | rw [tensorHom_single] | rw [leftUnitor_single])
        exact (map_smul (f j l).hom.hom _ a).symm
      ·
        have : IsEmpty (Fin (if j = i then 1 else 0)) := by rw [if_neg h]; infer_instance
        obtain rfl := Subsingleton.elim u 0
        simp only [zero_tmul, Pi.single_zero, map_zero])
    (rightUnitor_naturality := @fun X Y f => by
      have tensorHom_single {A A' B B' : Fin m → Fin m → FGModuleCat.{u} K} (f : A ⟶ A')
          (g : B ⟶ B') (j l i : Fin m) (a : A j i) (b : B i l) :
          ((@MonoidalCategoryStruct.tensorHom _ _ monoidalStruct _ _ _ _ f g) j l).hom.hom
            (Pi.single i (a ⊗ₜ b)) = Pi.single i ((f j i).hom.hom a ⊗ₜ (g i l).hom.hom b) := by
        funext i'
        exact Pi.apply_single (fun i' t => TensorProduct.map (f j i').hom.hom (g i' l).hom.hom t)
          (fun _ => map_zero _) i _ i'
      have rightUnitor_single (A : Fin m → Fin m → FGModuleCat.{u} K) (j l : Fin m) (a : A j l)
          (u : Fin (if l = l then 1 else 0) → K) :
          ((@MonoidalCategoryStruct.rightUnitor _ _ monoidalStruct A).hom j l).hom.hom
            (Pi.single l (a ⊗ₜ u)) = (∑ t, u t) • a := by
        change piRightUnitor K (fun i => A j i) l (Pi.single l (a ⊗ₜ u)) = _
        simp only [piRightUnitor, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.single_eq_same, lift.tmul, LinearMap.compl₂_apply,
          LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.lsmul_apply]
      funext j l
      refine FGModuleCat.hom_ext (pi_tensor_ext K (M := fun i => X j i)
        (N := fun i => tensorUnit K m i l) fun i a u => ?_)
      rcases eq_or_ne i l with rfl | h
      · simp only [Pi.comp_apply, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
        repeat (first | rw [tensorHom_single] | rw [rightUnitor_single])
        exact (map_smul (f j i).hom.hom _ a).symm
      ·
        have : IsEmpty (Fin (if i = l then 1 else 0)) := by rw [if_neg h]; infer_instance
        obtain rfl := Subsingleton.elim u 0
        simp only [tmul_zero, Pi.single_zero, map_zero])
    (pentagon := fun A B C D => by
      have tensorHom_single {A A' B B' : Fin m → Fin m → FGModuleCat.{u} K} (f : A ⟶ A')
          (g : B ⟶ B') (j l i : Fin m) (a : A j i) (b : B i l) :
          ((@MonoidalCategoryStruct.tensorHom _ _ monoidalStruct _ _ _ _ f g) j l).hom.hom
            (Pi.single i (a ⊗ₜ b)) = Pi.single i ((f j i).hom.hom a ⊗ₜ (g i l).hom.hom b) := by
        funext i'
        exact Pi.apply_single (fun i' t => TensorProduct.map (f j i').hom.hom (g i' l).hom.hom t)
          (fun _ => map_zero _) i _ i'
      have associator_single (A B C : Fin m → Fin m → FGModuleCat.{u} K) (j l i p : Fin m)
          (a : A j p) (b : B p i) (c : C i l) :
          ((@MonoidalCategoryStruct.associator _ _ monoidalStruct A B C).hom j l).hom.hom
            (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) =
              Pi.single p (a ⊗ₜ Pi.single i (b ⊗ₜ c)) := by
        change piAssoc K (fun p => A j p) (fun p i => B p i) (fun i => C i l)
          (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) = _
        funext p'
        simp only [piAssoc, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : (fun i' => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i')
            (Pi.single (M := fun i' => (∀ p, A j p ⊗[K] B p i') ⊗[K] C i' l) i
              (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) ⊗ₜ c) i') p') =
            Pi.single i (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) p' ⊗ₜ c) := by
          funext i'
          refine (Pi.apply_single (fun i' y => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i') y p')
            (fun _ => by simp only [piLeft, map_zero, Pi.zero_apply]) i _ i').trans ?_
          simp only [piLeft, LinearEquiv.trans_apply, comm_tmul, piRight_apply, piRightHom_tmul,
            LinearEquiv.piCongrRight_apply]
        rw [h1]
        have h2 : ∀ x : A j p' ⊗[K] B p' i,
            (LinearEquiv.piCongrRight fun i => TensorProduct.assoc K (A j p') (B p' i) (C i l))
              (Pi.single i (x ⊗ₜ c)) = Pi.single i (TensorProduct.assoc K _ _ _ (x ⊗ₜ c)) := by
          intro x
          funext i'
          exact Pi.apply_single (fun i' y => TensorProduct.assoc K (A j p') (B p' i') (C i' l) y)
            (fun _ => map_zero _) i _ i'
        rw [h2]
        by_cases h : p' = p
        · subst h
          simp only [Pi.single_eq_same, assoc_tmul, piRight_symm_single]
        · simp only [Pi.single_eq_of_ne h, zero_tmul, map_zero, Pi.single_zero]
      funext j l
      refine FGModuleCat.hom_ext (pi_tensor_ext₃ K (M := fun p => A j p) (N := fun p q => B p q)
        (P := fun q i => C q i) (Q := fun i => D i l) fun i q p a b c d => ?_)
      simp only [Pi.comp_apply, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
      repeat (first | rw [tensorHom_single] | rw [associator_single])
      all_goals rfl)
    (triangle := fun X Y => by
      have tensorHom_single {A A' B B' : Fin m → Fin m → FGModuleCat.{u} K} (f : A ⟶ A')
          (g : B ⟶ B') (j l i : Fin m) (a : A j i) (b : B i l) :
          ((@MonoidalCategoryStruct.tensorHom _ _ monoidalStruct _ _ _ _ f g) j l).hom.hom
            (Pi.single i (a ⊗ₜ b)) = Pi.single i ((f j i).hom.hom a ⊗ₜ (g i l).hom.hom b) := by
        funext i'
        exact Pi.apply_single (fun i' t => TensorProduct.map (f j i').hom.hom (g i' l).hom.hom t)
          (fun _ => map_zero _) i _ i'
      have associator_single (A B C : Fin m → Fin m → FGModuleCat.{u} K) (j l i p : Fin m)
          (a : A j p) (b : B p i) (c : C i l) :
          ((@MonoidalCategoryStruct.associator _ _ monoidalStruct A B C).hom j l).hom.hom
            (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) =
              Pi.single p (a ⊗ₜ Pi.single i (b ⊗ₜ c)) := by
        change piAssoc K (fun p => A j p) (fun p i => B p i) (fun i => C i l)
          (Pi.single i (Pi.single p (a ⊗ₜ b) ⊗ₜ c)) = _
        funext p'
        simp only [piAssoc, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        have h1 : (fun i' => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i')
            (Pi.single (M := fun i' => (∀ p, A j p ⊗[K] B p i') ⊗[K] C i' l) i
              (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) ⊗ₜ c) i') p') =
            Pi.single i (Pi.single (M := fun p => A j p ⊗[K] B p i) p (a ⊗ₜ b) p' ⊗ₜ c) := by
          funext i'
          refine (Pi.apply_single (fun i' y => (piLeft K (C i' l) fun p => A j p ⊗[K] B p i') y p')
            (fun _ => by simp only [piLeft, map_zero, Pi.zero_apply]) i _ i').trans ?_
          simp only [piLeft, LinearEquiv.trans_apply, comm_tmul, piRight_apply, piRightHom_tmul,
            LinearEquiv.piCongrRight_apply]
        rw [h1]
        have h2 : ∀ x : A j p' ⊗[K] B p' i,
            (LinearEquiv.piCongrRight fun i => TensorProduct.assoc K (A j p') (B p' i) (C i l))
              (Pi.single i (x ⊗ₜ c)) = Pi.single i (TensorProduct.assoc K _ _ _ (x ⊗ₜ c)) := by
          intro x
          funext i'
          exact Pi.apply_single (fun i' y => TensorProduct.assoc K (A j p') (B p' i') (C i' l) y)
            (fun _ => map_zero _) i _ i'
        rw [h2]
        by_cases h : p' = p
        · subst h
          simp only [Pi.single_eq_same, assoc_tmul, piRight_symm_single]
        · simp only [Pi.single_eq_of_ne h, zero_tmul, map_zero, Pi.single_zero]
      have leftUnitor_single (A : Fin m → Fin m → FGModuleCat.{u} K) (j l : Fin m)
          (u : Fin (if j = j then 1 else 0) → K) (a : A j l) :
          ((@MonoidalCategoryStruct.leftUnitor _ _ monoidalStruct A).hom j l).hom.hom
            (Pi.single j (u ⊗ₜ a)) = (∑ t, u t) • a := by
        change piLeftUnitor K (fun i => A i l) j (Pi.single j (u ⊗ₜ a)) = _
        simp only [piLeftUnitor, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.single_eq_same, lift.tmul, LinearMap.sum_apply,
          LinearMap.lsmul_apply]
      have rightUnitor_single (A : Fin m → Fin m → FGModuleCat.{u} K) (j l : Fin m) (a : A j l)
          (u : Fin (if l = l then 1 else 0) → K) :
          ((@MonoidalCategoryStruct.rightUnitor _ _ monoidalStruct A).hom j l).hom.hom
            (Pi.single l (a ⊗ₜ u)) = (∑ t, u t) • a := by
        change piRightUnitor K (fun i => A j i) l (Pi.single l (a ⊗ₜ u)) = _
        simp only [piRightUnitor, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.single_eq_same, lift.tmul, LinearMap.compl₂_apply,
          LinearMap.flip_apply, LinearMap.sum_apply, LinearMap.lsmul_apply]
      funext j l
      refine FGModuleCat.hom_ext (pi_tensor_ext₂ K (M := fun p => X j p)
        (N := fun p i => tensorUnit K m p i) (P := fun i => Y i l) fun i p a u b => ?_)
      rcases eq_or_ne p i with rfl | h
      · simp only [Pi.comp_apply, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
        repeat (first | rw [tensorHom_single] | rw [associator_single] |
          rw [leftUnitor_single] | rw [rightUnitor_single])
        exact congrArg (Pi.single p) (smul_tmul (∑ t, u t) a b).symm
      ·
        have : IsEmpty (Fin (if p = i then 1 else 0)) := by rw [if_neg h]; infer_instance
        obtain rfl := Subsingleton.elim u 0
        simp only [tmul_zero, zero_tmul, Pi.single_zero, map_zero])

end Monoidal

/-- The tensor category `(Mat_{m,m}, ✷, 1)`; `𝟙_` is `MatrixCategory.tensorUnit` and `A ⊗ B` is
`MatrixCategory.tensorObj K m A B`.
See more: Kitaev, Anyons in an exactly solved model and beyond, §E.7, unnumbered (Eq. 256).
Catalogue: qt-con-the-matrix-category-mat-m-m-and-mat-m-m. -/
instance monoidalCategory : MonoidalCategory (MatrixCategory K m) := monoidal

end MatrixCategory

end MatrixCategory

namespace Aut

variable {C : Type*} [Category C] {X : C}

/-- The underlying morphism of the unit of `Aut X` is `𝟙 X`. -/
lemma one_hom : (1 : Aut X).hom = 𝟙 X := rfl

/-- The underlying morphism of a product in `Aut X` is the composite, `g` first. -/
lemma mul_hom (f g : Aut X) : (f * g).hom = g.hom ≫ f.hom := rfl

/-- The underlying morphism of an inverse in `Aut X` is the inverse morphism. -/
lemma inv_hom (f : Aut X) : (f⁻¹).hom = f.inv := rfl

/-- `f.inv ≫ f.hom = 𝟙 X` for `f : Aut X`. -/
@[reassoc] lemma inv_hom_id (f : Aut X) : f.inv ≫ f.hom = 𝟙 X := Iso.inv_hom_id f

/-- `f.hom ≫ f.inv = 𝟙 X` for `f : Aut X`. -/
@[reassoc] lemma hom_inv_id (f : Aut X) : f.hom ≫ f.inv = 𝟙 X := Iso.hom_inv_id f

end Aut

namespace BraidedCategory

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

/-- The double braiding `σ_{Y,X} σ_{X,Y}` as an automorphism of `X ⊗ Y`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 33, prose.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
def monodromyAut (X Y : A) : Aut (X ⊗ Y) := β_ X Y ≪≫ β_ Y X

/-- The twisted identity tensor functor `I^(k)`, `k ∈ ℤ`: the identity functor with tensor
structure `(σ_{Y,X} σ_{X,Y})^k` on `X ⊗ Y` and trivial unit constraint; `I^(0)` is the identity.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 33, prose.
Catalogue: qt-con-the-twisted-identity-tensor-functor-i-k. -/
def twistedIdentity (k : ℤ) : (𝟭 A).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := monodromyAut A X Y ^ k
  μIso_hom_natural_left f X' := by
    have zpow_hom_comp {P Q : A} (a : Aut P) (b : Aut Q) (h : P ⟶ Q)
        (e : a.hom ≫ h = h ≫ b.hom) (n : ℤ) : (a ^ n).hom ≫ h = h ≫ (b ^ n).hom := by
      have e' : a.inv ≫ h = h ≫ b.inv := by
        simpa only [Category.assoc, Aut.hom_inv_id, Aut.inv_hom_id_assoc, Category.comp_id]
          using congrArg (fun t => a.inv ≫ t ≫ b.inv) e.symm
      induction n using Int.induction_on with
      | zero => exact (Category.id_comp h).trans (Category.comp_id h).symm
      | succ n ih =>
        simp only [zpow_add_one, Aut.mul_hom, Category.assoc, ih]
        rw [reassoc_of% e]
      | pred n ih =>
        simp only [zpow_sub_one, Aut.mul_hom, Aut.inv_hom, Category.assoc, ih]
        rw [reassoc_of% e']
    exact (zpow_hom_comp _ _ _ (by simp only [Functor.id_obj, monodromyAut, Iso.trans_hom,
      Functor.id_map, Category.assoc, braiding_naturality_left_assoc,
      braiding_naturality_right]) k).symm
  μIso_hom_natural_right X' f := by
    have zpow_hom_comp {P Q : A} (a : Aut P) (b : Aut Q) (h : P ⟶ Q)
        (e : a.hom ≫ h = h ≫ b.hom) (n : ℤ) : (a ^ n).hom ≫ h = h ≫ (b ^ n).hom := by
      have e' : a.inv ≫ h = h ≫ b.inv := by
        simpa only [Category.assoc, Aut.hom_inv_id, Aut.inv_hom_id_assoc, Category.comp_id]
          using congrArg (fun t => a.inv ≫ t ≫ b.inv) e.symm
      induction n using Int.induction_on with
      | zero => exact (Category.id_comp h).trans (Category.comp_id h).symm
      | succ n ih =>
        simp only [zpow_add_one, Aut.mul_hom, Category.assoc, ih]
        rw [reassoc_of% e]
      | pred n ih =>
        simp only [zpow_sub_one, Aut.mul_hom, Aut.inv_hom, Category.assoc, ih]
        rw [reassoc_of% e']
    exact (zpow_hom_comp _ _ _ (by simp only [Functor.id_obj, monodromyAut, Iso.trans_hom,
      Functor.id_map, Category.assoc, braiding_naturality_right_assoc,
      braiding_naturality_left]) k).symm
  associativity X Y Z := by
    have monodromyAut_assoc :
        (monodromyAut A X Y).hom ▷ Z ≫ (monodromyAut A (X ⊗ Y) Z).hom ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ (monodromyAut A Y Z).hom ≫ (monodromyAut A X (Y ⊗ Z)).hom := by
      calc _ = (β_ X Y).hom ▷ Z ⊗≫ ((β_ Y X).hom ▷ Z ⊗≫ X ◁ (β_ Y Z).hom ⊗≫
              (β_ X Z).hom ▷ Y) ⊗≫ (β_ Z X).hom ▷ Y ⊗≫ X ◁ (β_ Z Y).hom ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
            simp only [monodromyAut, braiding_tensor_left_hom, braiding_tensor_right_hom,
              Iso.trans_hom, comp_whiskerRight]
            monoidal
        _ = ((β_ X Y).hom ▷ Z ⊗≫ Y ◁ (β_ X Z).hom ⊗≫ (β_ Y Z).hom ▷ X) ⊗≫
              (𝟙 ((Z ⊗ Y) ⊗ X) ⊗≫ (Z ◁ (β_ Y X).hom ⊗≫ (β_ Z X).hom ▷ Y ⊗≫
                X ◁ (β_ Z Y).hom) ⊗≫ 𝟙 ((X ⊗ Y) ⊗ Z)) ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
            rw [yang_baxter' Y X Z]; monoidal
        _ = 𝟙 ((X ⊗ Y) ⊗ Z) ⊗≫ X ◁ (β_ Y Z).hom ⊗≫ ((β_ X Z).hom ▷ Y ⊗≫
              Z ◁ (β_ X Y).hom ⊗≫ (β_ Z Y).hom ▷ X) ⊗≫ Y ◁ (β_ Z X).hom ⊗≫
                (β_ Y X).hom ▷ Z ⊗≫ 𝟙 (X ⊗ Y ⊗ Z) := by
            rw [yang_baxter' X Y Z, ← yang_baxter' Z Y X]; monoidal
        _ = _ := by
            rw [yang_baxter' X Z Y]
            simp only [monodromyAut, braiding_tensor_left_hom, braiding_tensor_right_hom,
              Iso.trans_hom, whiskerLeft_comp]
            monoidal
    have hp : Commute (monodromyAut A (X ⊗ Y) Z)
        (@id (Aut ((X ⊗ Y) ⊗ Z)) ((tensorRight Z).mapAut _ (monodromyAut A X Y))) :=
      Aut.ext (by
        change (monodromyAut A X Y).hom ▷ Z ≫ (monodromyAut A (X ⊗ Y) Z).hom =
          (monodromyAut A (X ⊗ Y) Z).hom ≫ (monodromyAut A X Y).hom ▷ Z
        generalize (monodromyAut A X Y).hom = f
        simp only [monodromyAut, Iso.trans_hom, Category.assoc, braiding_naturality_left_assoc,
          braiding_naturality_right])
    have hq : Commute (monodromyAut A X (Y ⊗ Z))
        (@id (Aut (X ⊗ Y ⊗ Z)) ((tensorLeft X).mapAut _ (monodromyAut A Y Z))) :=
      Aut.ext (by
        change X ◁ (monodromyAut A Y Z).hom ≫ (monodromyAut A X (Y ⊗ Z)).hom =
          (monodromyAut A X (Y ⊗ Z)).hom ≫ X ◁ (monodromyAut A Y Z).hom
        generalize (monodromyAut A Y Z).hom = f
        simp only [monodromyAut, Iso.trans_hom, Category.assoc, braiding_naturality_right_assoc,
          braiding_naturality_left])
    have h1 : Aut.autMulEquivOfIso (α_ X Y Z) (monodromyAut A (X ⊗ Y) Z *
        @id (Aut ((X ⊗ Y) ⊗ Z)) ((tensorRight Z).mapAut _ (monodromyAut A X Y))) =
          monodromyAut A X (Y ⊗ Z) *
            @id (Aut (X ⊗ Y ⊗ Z)) ((tensorLeft X).mapAut _ (monodromyAut A Y Z)) := Aut.ext (by
      change (α_ X Y Z).inv ≫ ((monodromyAut A X Y).hom ▷ Z ≫ (monodromyAut A (X ⊗ Y) Z).hom) ≫
        (α_ X Y Z).hom = X ◁ (monodromyAut A Y Z).hom ≫ (monodromyAut A X (Y ⊗ Z)).hom
      rw [Category.assoc, monodromyAut_assoc, Iso.inv_hom_id_assoc])
    have h2 : (Aut.autMulEquivOfIso (α_ X Y Z) ((monodromyAut A (X ⊗ Y) Z *
        @id (Aut ((X ⊗ Y) ⊗ Z)) ((tensorRight Z).mapAut _ (monodromyAut A X Y))) ^ k)).hom =
          ((monodromyAut A X (Y ⊗ Z) *
            @id (Aut (X ⊗ Y ⊗ Z)) ((tensorLeft X).mapAut _ (monodromyAut A Y Z))) ^ k).hom := by
      rw [map_zpow, h1]
    rw [hp.mul_zpow, hq.mul_zpow, id_eq, id_eq, ← map_zpow, ← map_zpow] at h2
    change (α_ X Y Z).inv ≫ ((monodromyAut A X Y ^ k).hom ▷ Z ≫
      (monodromyAut A (X ⊗ Y) Z ^ k).hom) ≫ (α_ X Y Z).hom =
        X ◁ (monodromyAut A Y Z ^ k).hom ≫ (monodromyAut A X (Y ⊗ Z) ^ k).hom at h2
    change (monodromyAut A X Y ^ k).hom ▷ Z ≫ (monodromyAut A (X ⊗ Y) Z ^ k).hom ≫
      (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ (monodromyAut A Y Z ^ k).hom ≫
        (monodromyAut A X (Y ⊗ Z) ^ k).hom
    rw [← h2]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  left_unitality X := by
    have h : (monodromyAut A (𝟙_ A) X ^ k).hom = 𝟙 _ := by
      rw [show monodromyAut A (𝟙_ A) X = 1 from Aut.ext (show _ = 𝟙 _ by
        simp only [monodromyAut, Iso.trans_hom, braiding_tensorUnit_left,
          braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]),
        one_zpow, Aut.one_hom]
    simp only [Functor.id_obj, Iso.refl_hom, id_whiskerRight, h, Functor.id_map,
      Category.id_comp]
  right_unitality X := by
    have h : (monodromyAut A X (𝟙_ A) ^ k).hom = 𝟙 _ := by
      rw [show monodromyAut A X (𝟙_ A) = 1 from Aut.ext (show _ = 𝟙 _ by
        simp only [monodromyAut, Iso.trans_hom, braiding_tensorUnit_left,
          braiding_tensorUnit_right, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]),
        one_zpow, Aut.one_hom]
    simp only [Functor.id_obj, Iso.refl_hom, whiskerLeft_id, h, Functor.id_map,
      Category.id_comp]

/-- The action functor `T ∘ (id ⊠ I^(k))` of (4.3) restricted to pure tensors: its domain is the
product `Fin 2 → A`, not the source's `A ⊠ A` in `Pr_c`; `(X, Y) ↦ X ⊗ Y` (underlying functor). A
definition indexed by `k`, so that its one tensor structure is the instance
`twistedActionMonoidal A k`, not the untwisted one of the composite `Functor.pi ⋙ regularMul`.
Not claimed: the extension of this functor to `A ⊠ A`, nor the right adjoint of (4.3).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Equation (4.3).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
def twistedAction (_k : ℤ) : (Fin 2 → A) ⥤ A := Functor.pi (fun _ : Fin 2 => 𝟭 A) ⋙ regularMul A 2

/-- The tensor structure of `T ∘ (id ⊠ I^(k))`: that of `T` (braiding) after `id × I^(k)`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Equation (4.3).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
instance twistedActionMonoidal (k : ℤ) : (twistedAction A k).Monoidal :=
  letI : ∀ i : Fin 2, ((fun _ : Fin 2 => 𝟭 A) i).Monoidal := fun i =>
    if i = 0 then inferInstance else (twistedIdentity A k).toMonoidal
  inferInstanceAs (Functor.pi (fun _ : Fin 2 => 𝟭 A) ⋙ regularMul A 2).Monoidal

/-- The twisted regular bimodule `A^(k)`: the category `A` as a right module over the product
`Fin 2 → A` through `T ∘ (id ⊠ I^(k))`, `m ⊙ᵣ (X, Y) = m ⊗ (X ⊗ Y)`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Equation (4.3).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
def TwistedRegularBimodule (_k : ℤ) : Type u := A

/-- The category `A^(k)` is `A`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Equation (4.3).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
instance (k : ℤ) : Category.{v} (TwistedRegularBimodule A k) := inferInstanceAs (Category A)

/-- The right action of `Fin 2 → A` on `A^(k)`: `A` twisted by the monoidal functor
`T ∘ (id ⊠ I^(k))`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Equation (4.3).
Catalogue: qt-con-the-twisted-regular-bimodule-a-k. -/
instance (k : ℤ) : MonoidalRightAction (Fin 2 → A) (TwistedRegularBimodule A k) :=
  inferInstanceAs
    (MonoidalRightAction (Fin 2 → A) (MonoidalCategory.RightTwist A (twistedAction A k)))

/-- The object `F_{A^(k)} = T_k^R(𝟙) ∈ A ⊠ A` by its points on `A × A`:
`(X, Y) ↦ Hom(X ⊠ Y, F) = Hom(X ⊗ Y, 𝟙)`; the same for every `k` (`F_{A^(k)} ≅ F_A`).
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 33, prose.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
def twistedAlgebraPoints (k : ℤ) : (Fin 2 → A)ᵒᵖ ⥤ Type v :=
  (twistedAction A k).op ⋙ yoneda.obj (𝟙_ A)

/-- The multiplication of `F_{A^(k)}` on points: `f, g ↦ T_k(x ⊗ y) ≅ T_k x ⊗ T_k y → 𝟙`,
through the tensor structure of `T ∘ (id ⊠ I^(k))` (twisted by double braidings), the instance
`twistedActionMonoidal A k`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 33, prose.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
def twistedAlgebraMul (k : ℤ) {x y : Fin 2 → A} (f : (twistedAction A k).obj x ⟶ 𝟙_ A)
    (g : (twistedAction A k).obj y ⟶ 𝟙_ A) : (twistedAction A k).obj (x ⊗ y) ⟶ 𝟙_ A :=
  Functor.OplaxMonoidal.δ (twistedAction A k) x y ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ A)).hom

/-- The unit point `T_k(𝟙) ≅ 𝟙` of `F_{A^(k)}`, from the tensor structure of `T ∘ (id ⊠ I^(k))`.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, p. 33, prose.
Catalogue: qt-con-the-twisted-algebra-f-a-k. -/
def twistedAlgebraUnit (k : ℤ) : (twistedAction A k).obj (𝟙_ (Fin 2 → A)) ⟶ 𝟙_ A :=
  Functor.OplaxMonoidal.η (twistedAction A k)

end BraidedCategory

end CategoryTheory
