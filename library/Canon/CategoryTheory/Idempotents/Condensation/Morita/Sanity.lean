import Canon.CategoryTheory.Idempotents.Condensation.Morita
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Idempotents.Karoubi
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Data.Complex.Basic
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite

universe w v u v₁ u₁

namespace CategoryTheory

open Limits MonoidalCategory

section KarCat

variable {k : Type w} [CommRing k]

/-- Every idempotent of an object of `KarCat k` splits (Karoubi completeness). -/
theorem KarCat.Obj.idempotents_split (X : KarCat.Obj.{w, v, u} k) (a : X.carrier) (p : a ⟶ a)
    (hp : p ≫ p = p) : ∃ (b : X.carrier) (i : b ⟶ a) (e : a ⟶ b), i ≫ e = 𝟙 b ∧ e ≫ i = p :=
  IsIdempotentComplete.idempotents_split a p hp

/-- Every object of `KarCat k` has a zero object (additivity). -/
theorem KarCat.Obj.hasZeroObject (X : KarCat.Obj.{w, v, u} k) : HasZeroObject X.carrier :=
  inferInstance

/-- A 1-morphism of `KarCat k` is an additive functor. -/
theorem KarCat.map_add {X Y : KarCat.{w, v, u} k} (F : X ⟶ Y)
    {a b : (KarCat.Obj.toLinearCat X).carrier} (f g : a ⟶ b) :
    F.hom.functor.map (f + g) = F.hom.functor.map f + F.hom.functor.map g :=
  Functor.map_add _

/-- `Vec_k`, the category of all `k`-modules, is an object of `KarCat k`. -/
theorem KarCat.Obj.exists_carrier_eq_moduleCat (k : Type w) [CommRing k] :
    ∃ X : KarCat.Obj.{w, w, w + 1} k, X.carrier = ModuleCat.{w} k :=
  ⟨KarCat.Obj.mk (LinearCat.mk (ModuleCat.{w} k)), rfl⟩

/-- In a Karoubi-completed tensor product, `0 ⊠ b` is a zero object: the hom-spaces are tensor
products, not products. -/
theorem KarCat.BoxTensor.isZero_of_isZero_left {A B : KarCat.Obj.{w, v, u} k}
    (t : KarCat.BoxTensor A B) {a : A.carrier} (ha : IsZero a) (b : B.carrier) :
    IsZero ((t.T.obj a).obj b) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 ((t.T.obj a).obj b) = t.homEquiv a a b b (TensorProduct.tmul k (𝟙 a) (𝟙 b)) := by
    rw [t.homEquiv_tmul, Functor.map_id, NatTrans.id_app, Functor.map_id, Category.comp_id]
  rw [h1, ha.eq_of_src (𝟙 a) 0, TensorProduct.zero_tmul, map_zero]

/-- The bifunctor of a Karoubi-completed tensor product is `k`-linear in the first variable:
`(r f) ⊠ b = r (f ⊠ b)`. -/
theorem KarCat.BoxTensor.map_smul_app {A B : KarCat.Obj.{w, v, u} k} (t : KarCat.BoxTensor A B)
    {a a' : A.carrier} (r : k) (f : a ⟶ a') (b : B.carrier) :
    (t.T.map (r • f)).app b = r • (t.T.map f).app b := by
  have h (g : a ⟶ a') : t.homEquiv a a' b b (TensorProduct.tmul k g (𝟙 b)) = (t.T.map g).app b := by
    rw [t.homEquiv_tmul, Functor.map_id, Category.comp_id]
  rw [← h, ← h, ← TensorProduct.smul_tmul', map_smul]

/-- Degenerate case: if every object of `A` is zero, then so is every object of `A ⊠ B`. -/
theorem KarCat.BoxTensor.isZero_of_forall_isZero {A B : KarCat.Obj.{w, v, u} k}
    (t : KarCat.BoxTensor A B) (hA : ∀ a : A.carrier, IsZero a) (p : t.P.carrier) : IsZero p := by
  obtain ⟨a, b, ⟨e⟩⟩ := t.retract p
  rw [IsZero.iff_id_eq_zero, ← e.retract, (t.isZero_of_isZero_left (hA a) b).eq_of_src e.r 0,
    comp_zero]

end KarCat

/-- The trivial monoidal category `Discrete PUnit` is Karoubi complete. -/
instance isIdempotentComplete_discrete_punit : IsIdempotentComplete (Discrete PUnit.{u₁ + 1}) :=
  ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _, Subsingleton.elim _ _⟩⟩

section Bestiary

variable {k : Type w} [Field k]

/-- Under the Bestiary Hypothesis the unit object is not a zero object (`End(𝟙) = k ≠ 0`). -/
theorem MonoidalCategory.BestiaryHypothesis.not_isZero_unit {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (h : MonoidalCategory.BestiaryHypothesis k D) : ¬ IsZero (𝟙_ D) := fun hz =>
  one_ne_zero (h.2.2.1.1 (show (1 : k) • 𝟙 (𝟙_ D) = (0 : k) • 𝟙 (𝟙_ D) from hz.eq_of_src _ _))

/-- Under the Bestiary Hypothesis the only idempotents of `End(𝟙)` are `0` and `𝟙`. -/
theorem MonoidalCategory.BestiaryHypothesis.eq_zero_or_eq_id {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    (h : MonoidalCategory.BestiaryHypothesis k D) (e : 𝟙_ D ⟶ 𝟙_ D) (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 (𝟙_ D) := by
  obtain ⟨r, rfl⟩ := h.2.2.1.2 e
  dsimp only at he ⊢
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul] at he
  have hr : r * r = r := h.2.2.1.1 he
  have h0 : r * (r - 1) = 0 := by rw [mul_sub, hr, mul_one, sub_self]
  rcases mul_eq_zero.1 h0 with h0 | h1
  · left; rw [h0, zero_smul]
  · right; rw [sub_eq_zero.1 h1, one_smul]

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] (M : Bicategory.GrayMonoid B)
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

/-- Under the Bestiary Hypothesis for a monoidal 2-category, the identity of the unit is not a
zero object of `ΩC`. -/
theorem Bicategory.GrayMonoid.BestiaryHypothesis.not_isZero_loop_unit
    [Bicategory.IsLinear k B] [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Additive]
    [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Linear k]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Additive]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Linear k]
    (h : Bicategory.GrayMonoid.BestiaryHypothesis k M) : ¬ IsZero (𝟙_ M.Loop) := by
  let : Preadditive M.Loop := inferInstanceAs (Preadditive (M.tensorUnit ⟶ M.tensorUnit))
  let : Linear k M.Loop := inferInstanceAs (Linear k (M.tensorUnit ⟶ M.tensorUnit))
  exact fun hz => one_ne_zero (h.2.2.1.2.2.1.1
    (show (1 : k) • 𝟙 (𝟙_ M.Loop) = (0 : k) • 𝟙 (𝟙_ M.Loop) from hz.eq_of_src _ _))

/-- Under the Bestiary Hypothesis every fully dualizable object receives a 1-morphism from the
unit (it is a condensate of the unit). -/
theorem Bicategory.GrayMonoid.BestiaryHypothesis.nonempty_hom_of_isFullyDualizable
    [Bicategory.IsLinear k B] [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Additive]
    [∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Linear k]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Additive]
    [∀ b x y : B, (M.rightTensor b (x := x) (y := y)).Linear k]
    (h : Bicategory.GrayMonoid.BestiaryHypothesis k M) {x : B} (hx : M.IsFullyDualizable x) :
    Nonempty (M.tensorUnit ⟶ x) :=
  let ⟨c⟩ := h.2.2.2 x hx
  ⟨c.f⟩

end Bestiary

section Condensable

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable [BraidedCategory C]

/-- A 2d condensable algebra is commutative for the inverse braiding too. -/
theorem IsCondensableCommAlgebra.braiding_inv_mul {A : C} [MonObj A]
    (h : IsCondensableCommAlgebra k A) : (β_ A A).inv ≫ MonObj.mul = MonObj.mul := by
  have := h.comm
  calc (β_ A A).inv ≫ MonObj.mul = (β_ A A).inv ≫ (β_ A A).hom ≫ MonObj.mul := by
        rw [IsCommMonObj.mul_comm A]
    _ = MonObj.mul := by rw [Iso.inv_hom_id_assoc]

/-- The multiplication of a 2d condensable algebra is a split epimorphism (separability). -/
theorem IsCondensableCommAlgebra.isSplitEpi_mul {A : C} [MonObj A]
    (h : IsCondensableCommAlgebra k A) : IsSplitEpi (MonObj.mul : A ⊗ A ⟶ A) :=
  let ⟨s, hs, _⟩ := h.separable
  IsSplitEpi.mk' ⟨s, hs⟩

/-- Degenerate case: a zero object is not connected, hence not a 2d condensable algebra. -/
theorem IsCondensableCommAlgebra.not_of_isZero {A : C} [MonObj A] (hA : IsZero A) :
    ¬ IsCondensableCommAlgebra k A := fun h => by
  have h1 := h.connected
  have : Subsingleton (𝟙_ C ⟶ A) := ⟨hA.eq_of_tgt⟩
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

/-- The unit algebra `𝟙` is a 2d condensable algebra when `End(𝟙)` is one-dimensional. -/
theorem IsCondensableCommAlgebra.unit (h1 : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1) :
    IsCondensableCommAlgebra k (𝟙_ C) :=
  { comm := inferInstance
    separable := by
      refine ⟨(λ_ _).inv, ?_, ?_, ?_⟩
      · change (λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 _
        exact Iso.inv_hom_id _
      · change 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
            (λ_ (𝟙_ C)).hom ▷ 𝟙_ C = (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
        monoidal_coherence
      · change (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
            𝟙_ C ◁ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv
        monoidal_coherence
    connected := h1 }

end Condensable

section Inhabitants

/-- Model: `Vec_ℚ^fd`, finite-dimensional rational vector spaces, as an object of `KarCat ℚ`:
`ℚ`-linear, additive (abelian) and Karoubi complete (abelian). -/
def KarCat.Obj.vecFd : KarCat.Obj.{0, 0, 1} ℚ where
  carrier := FGModuleCat.{0} ℚ
  hasFiniteBiproducts := Abelian.hasFiniteBiproducts

/-- Model: `Vec_ℚ`, all rational vector spaces, as an object of `KarCat ℚ` (the Sanity theorem
`KarCat.Obj.exists_carrier_eq_moduleCat` above, closed at `k = ℚ`). -/
def KarCat.Obj.vecAll : KarCat.Obj.{0, 0, 1} ℚ where
  carrier := ModuleCat.{0} ℚ

/-- The two models have the carriers claimed. -/
theorem KarCat.Obj.vecFd_carrier_vecAll_carrier :
    KarCat.Obj.vecFd.carrier = FGModuleCat.{0} ℚ ∧ KarCat.Obj.vecAll.carrier = ModuleCat.{0} ℚ :=
  ⟨rfl, rfl⟩

end Inhabitants

end CategoryTheory

open CategoryTheory MonoidalCategory Limits CategoryTheory.Idempotents

noncomputable section

namespace QT.Witnesses.CategoryTheory.Idempotents.Condensation.Morita

section FdPlumbing

variable (K : Type) [Field K]

/-- A hom-space of `FGModuleCat K` is the space of `K`-linear maps. -/
def fdHomEquiv (V W : FGModuleCat.{0} K) : (V ⟶ W) ≃ₗ[K] (V →ₗ[K] W) :=
  InducedCategory.homLinearEquiv ≪≫ₗ ModuleCat.homLinearEquiv

end FdPlumbing

section Box

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable (K : Type) [Field K]

/-- `Vec_K^fd`, finite-dimensional vector spaces over the field `K`, as an object of `KarCat K`:
`K`-linear, additive and Karoubi complete (it is abelian). -/
abbrev fdKar : KarCat.Obj.{0, 0, 1} K where
  carrier := FGModuleCat.{0} K

/-- `Vec_K^fd ⊠ Vec_K^fd = Vec_K^fd` for a field `K`: the bifunctor is the tensor product of
vector spaces, `hom(a, a') ⊗ hom(b, b') ≅ hom(a ⊗ b, a' ⊗ b')` holds because the spaces are
finite-dimensional (`homTensorHomEquiv`), and every `p` is a retract of `p ⊗ K`. -/
def boxFd : KarCat.BoxTensor (fdKar K) (fdKar K) where
  P := fdKar K
  T := curriedTensor (FGModuleCat.{0} K)
  homEquiv a a' b b' := TensorProduct.congr (fdHomEquiv K a a') (fdHomEquiv K b b') ≪≫ₗ
    homTensorHomEquiv K a.obj b.obj a'.obj b'.obj ≪≫ₗ (fdHomEquiv K (a ⊗ b) (a' ⊗ b')).symm
  homEquiv_tmul f g := by
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    refine TensorProduct.ext' fun x y => ?_
    simp only [homTensorHomEquiv_apply, TensorProduct.congr_tmul,
      TensorProduct.homTensorHomMap_apply, TensorProduct.map_tmul]
    rfl
  retract p := ⟨p, 𝟙_ _, ⟨⟨(ρ_ p).inv, (ρ_ p).hom, (ρ_ p).inv_hom_id⟩⟩⟩

/-- Value row (no theorem of the source): the line `K` is a two-sided unit for the bifunctor of
`boxFd K`, `K ⊠ - ≅ id` and `- ⊠ K ≅ id`. These are the unitors of `Vec_K^fd`; the source's
sentence on the unit of `⊠` concerns the object `Vec^fd` of `KarCat`, not the line `K`. -/
theorem boxFd_unit :
    Nonempty ((boxFd K).T.obj (𝟙_ _) ≅ 𝟭 _) ∧ Nonempty ((boxFd K).T.flip.obj (𝟙_ _) ≅ 𝟭 _) :=
  ⟨⟨leftUnitorNatIso _⟩, ⟨rightUnitorNatIso _⟩⟩

end Box

/-- `Vec_ℚ^fd ⊠ Vec_ℚ^fd = Vec_ℚ^fd` on `KarCat.Obj.vecFd`: the bifunctor is the tensor product
of vector spaces. The source describes the unit object of `⊠` (§II.B, p. 7). Reading this as
`unit ⊠ unit = unit` at `n = 1` is our interpretation. The following choices are also ours:
* scalars `ℚ` in place of the source's `ℂ` (see `vecFdBoxVecFdComplex`);
* presenting `Kar(A ⊗ B)` by its universal data (`homEquiv`, `retract`).

`retract` holds through the isomorphism `p ≅ p ⊗ ℚ`. -/
def vecFdBoxVecFd : KarCat.BoxTensor KarCat.Obj.vecFd KarCat.Obj.vecFd := boxFd ℚ

/-- `Vec_ℂ^fd ⊠ Vec_ℂ^fd = Vec_ℂ^fd` over the source's scalars `ℂ`, the construction `boxFd` of
`vecFdBoxVecFd`. The source describes the unit object of `⊠` (§II.B, p. 7). Reading this as
`unit ⊠ unit = unit` at `n = 1` is our interpretation. Presenting `Kar(A ⊗ B)` by its universal
data is also our choice. `retract` holds through the isomorphism `p ≅ p ⊗ ℂ`. -/
def vecFdBoxVecFdComplex : KarCat.BoxTensor (fdKar ℂ) (fdKar ℂ) := boxFd ℂ

section BoxPlumbing

variable (K : Type) [Field K]

/-- In `FGModuleCat K`, the identity of `𝟙_ ⊗ 𝟙_` (the line `K ⊗ K`) is not zero. -/
theorem id_unitTensorUnit_ne_zero :
    (𝟙 (𝟙_ (FGModuleCat.{0} K) ⊗ 𝟙_ (FGModuleCat.{0} K))) ≠ 0 := fun h0 => by
  have h1 := LinearMap.congr_fun (congrArg (fdHomEquiv K _ _) h0) ((1 : K) ⊗ₜ[K] (1 : K))
  have h2 := congrArg (TensorProduct.lid K K) h1
  rw [map_zero] at h2
  exact one_ne_zero ((one_mul (1 : K)).symm.trans h2)

/-- The hom-equivalences of `boxFd K` followed by negation. -/
def negHomEquiv (a a' b b' : FGModuleCat.{0} K) :
    TensorProduct K (a ⟶ a') (b ⟶ b') ≃ₗ[K] (a ⊗ b ⟶ a' ⊗ b') :=
  (boxFd K).homEquiv a a' b b' ≪≫ₗ LinearEquiv.neg K

def tensorIntoAll : FGModuleCat.{0} K ⥤ FGModuleCat.{0} K ⥤ ModuleCat.{0} K :=
  curriedTensor _ ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.isFG K).ι

open ZeroObject in
/-- The constant bifunctor at the zero space. -/
def constZero : FGModuleCat.{0} K ⥤ FGModuleCat.{0} K ⥤ FGModuleCat.{0} K :=
  (Functor.const _).obj ((Functor.const _).obj 0)

end BoxPlumbing

section BoxSeparation

variable (K : Type) [Field K]

/-- Failing competitor for `homEquiv_tmul`: `boxFd K` (`vecFdBoxVecFd` at `ℚ`,
`vecFdBoxVecFdComplex` at `ℂ`) with `homEquiv` replaced by its negative `negHomEquiv`, still a
linear isomorphism, sends `𝟙 ⊗ 𝟙` to `-𝟙 ≠ 𝟙` on `K ⊗ K` when `2 ≠ 0` in `K`. -/
theorem not_homEquiv_tmul_neg [CharZero K] :
    ¬ ∀ {a a' b b' : FGModuleCat.{0} K} (f : a ⟶ a') (g : b ⟶ b'),
      negHomEquiv K a a' b b' (f ⊗ₜ[K] g) =
        ((boxFd K).T.map f).app b ≫ ((boxFd K).T.obj a').map g := fun h => by
  have h1 : -((boxFd K).homEquiv _ _ _ _ (𝟙 (𝟙_ (FGModuleCat.{0} K)) ⊗ₜ[K] 𝟙 _)) = _ :=
    h (𝟙 (𝟙_ (FGModuleCat.{0} K))) (𝟙 (𝟙_ (FGModuleCat.{0} K)))
  rw [(boxFd K).homEquiv_tmul, CategoryTheory.Functor.map_id, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.comp_id] at h1
  change -𝟙 (𝟙_ (FGModuleCat.{0} K) ⊗ 𝟙_ (FGModuleCat.{0} K)) = 𝟙 _ at h1
  have h2 : (2 : K) • 𝟙 (𝟙_ (FGModuleCat.{0} K) ⊗ 𝟙_ (FGModuleCat.{0} K)) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    exact neg_add_cancel _
  exact id_unitTensorUnit_ne_zero K ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- Failing competitor for `retract`: `boxFd K` with `P` enlarged to `Vec_K` (at `ℚ`,
`KarCat.Obj.vecAll`) and `T` to `tensorIntoAll`. The infinite-dimensional space `ℕ →₀ K` is
no retract of a finite-dimensional `a ⊗ b`. -/
theorem not_retract_tensorIntoAll :
    ¬ ∀ p : ModuleCat.{0} K, ∃ (a b : FGModuleCat.{0} K),
      Nonempty (Retract p (((tensorIntoAll K).obj a).obj b)) := fun h => by
  obtain ⟨a, b, ⟨e⟩⟩ := h (ModuleCat.of K (ℕ →₀ K))
  have : FiniteDimensional K (((tensorIntoAll K).obj a).obj b) := (a ⊗ b).property
  have hfin := FiniteDimensional.of_injective e.i.hom
    ((ModuleCat.mono_iff_injective e.i).1 inferInstance)
  rcases Module.finite_finsupp_self_iff.1 hfin with h0 | h0
  · exact zero_ne_one (Subsingleton.elim (0 : K) 1)
  · exact not_finite ℕ

/-- Failing competitor for `homEquiv`: `boxFd K` with `T` replaced by `constZero`. No linear
isomorphism `hom(𝟙, 𝟙) ⊗ hom(𝟙, 𝟙) ≅ hom(0, 0)` exists: the source is the line `K ⊗ K` (its
element `𝟙 ⊗ 𝟙` is not zero), the target is zero. -/
theorem isEmpty_homEquiv_constZero :
    IsEmpty (TensorProduct K (𝟙_ (FGModuleCat.{0} K) ⟶ 𝟙_ _) (𝟙_ (FGModuleCat.{0} K) ⟶ 𝟙_ _) ≃ₗ[K]
      (((constZero K).obj (𝟙_ _)).obj (𝟙_ _) ⟶ ((constZero K).obj (𝟙_ _)).obj (𝟙_ _))) :=
  ⟨fun e => by
  have h0 : e (𝟙 _ ⊗ₜ[K] 𝟙 _) = e 0 := (isZero_zero _).eq_of_src _ _
  have h1 := congrArg ((boxFd K).homEquiv (𝟙_ _) (𝟙_ _) (𝟙_ _) (𝟙_ _)) (e.injective h0)
  rw [(boxFd K).homEquiv_tmul, map_zero, CategoryTheory.Functor.map_id, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.comp_id] at h1
  exact id_unitTensorUnit_ne_zero K h1⟩

end BoxSeparation

section LocDisc

variable {D : Type} [Category.{0} D]

/-- A discrete category is idempotent complete: its only idempotents are identities. -/
theorem idemComplete_discrete (α : Type) : IsIdempotentComplete (Discrete α) :=
  ⟨fun X _ _ => ⟨X, 𝟙 X, 𝟙 X, Category.id_comp _, Subsingleton.elim _ _⟩⟩

/-- A retraction `i ≫ r = 𝟙 Y` of `D` is a condensation `X ↪ Y` of `LocallyDiscrete D`. -/
def locDiscCondensation {X Y : D} (i : Y ⟶ X) (r : X ⟶ Y) (h : i ≫ r = 𝟙 Y) :
    Bicategory.Condensation (LocallyDiscrete.mk X) (LocallyDiscrete.mk Y) where
  f := r.toLoc
  g := i.toLoc
  retract := ⟨eqToHom (Discrete.ext h.symm), eqToHom (Discrete.ext h), Subsingleton.elim _ _⟩

/-- If every idempotent of `D` splits, `LocallyDiscrete D` is Karoubi complete: a condensation
monad on `e` makes `e` idempotent (through its multiplication), and a splitting of `e` is a
condensation factoring it; its hom categories are discrete, so every idempotent 2-morphism is an
identity. -/
theorem isKaroubiComplete_locallyDiscrete [IsIdempotentComplete D] :
    Bicategory.IsKaroubiComplete (LocallyDiscrete D) :=
  ⟨fun {X} {e} P => by
    obtain ⟨Y, i, r, h1, h2⟩ :=
      IsIdempotentComplete.idempotents_split X.as e.as (Discrete.eq_of_hom P.mul)
    exact ⟨LocallyDiscrete.mk Y, locDiscCondensation i r h1, eqToIso (Discrete.ext h2),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => ⟨fun f _ _ => ⟨f, 𝟙 f, 𝟙 f, Category.id_comp _, Subsingleton.elim _ _⟩⟩⟩

/-- In `LocallyDiscrete D`, a condensation `X ↪ Y` is a retraction `g ≫ f = 𝟙 Y` of `D`. -/
theorem locDisc_retract {X Y : LocallyDiscrete D} (c : Bicategory.Condensation X Y) :
    c.g.as ≫ c.f.as = 𝟙 Y.as :=
  (Discrete.eq_of_hom c.retract.i).symm

end LocDisc

section FunPlumbing

variable {K : Type} [Field K] {G : Type} [Group G]

/-- Two morphisms out of a tensor product in `Rep K G` agree if they agree on pure tensors. -/
theorem rep_ext_tmul {X Y Z : Rep K G} {f g : X ⊗ Y ⟶ Z}
    (h : ∀ x y, f.hom (x ⊗ₜ[K] y) = g.hom (x ⊗ₜ[K] y)) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext' h))

/-- Two morphisms out of a triple tensor product in `Rep K G` agree if they agree on pure
tensors. -/
theorem rep_ext_tmul₃ {X Y Z W : Rep K G} {f g : (X ⊗ Y) ⊗ Z ⟶ W}
    (h : ∀ x y z, f.hom ((x ⊗ₜ[K] y) ⊗ₜ[K] z) = g.hom ((x ⊗ₜ[K] y) ⊗ₜ[K] z)) : f = g :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (TensorProduct.ext_threefold h))

end FunPlumbing

section FunAlg

variable (K : Type) [Field K] (G : Type) [Group G] (X : Type) [MulAction G X]

/-- The representation of `G` on the functions `X → K` on a `G`-set `X`:
`(g • f)(x) = f(g⁻¹ • x)`. -/
def funRep : Representation K G (X → K) where
  toFun g := LinearMap.funLeft K K (fun x => g⁻¹ • x)
  map_one' := by
    ext f x
    simp only [inv_one, one_smul, LinearMap.funLeft_apply, Module.End.one_apply]
  map_mul' g h := by
    ext f x
    simp only [mul_inv_rev, mul_smul, LinearMap.funLeft_apply, Module.End.mul_apply]

/-- `Fun(X)` as an object of `Rep K G`. -/
abbrev funObj : Rep K G := Rep.of (funRep K G X)

variable {K G X}

/-- The translation action, pointwise. -/
theorem funRep_apply (g : G) (f : X → K) (x : X) : funRep K G X g f x = f (g⁻¹ • x) := rfl

variable (K G X)

/-- The unit `K → Fun(X)`, `c ↦ c · 1`. -/
def funOne : 𝟙_ (Rep K G) ⟶ funObj K G X :=
  Rep.ofHom ⟨Algebra.linearMap K (X → K), fun g => by
    ext c
    simp only [Representation.isTrivial_def, LinearMap.comp_id, Algebra.linearMap_apply,
        Pi.algebraMap_apply, Algebra.algebraMap_self, LinearMap.coe_comp,
        Function.comp_apply, map_one, funRep_apply, Pi.one_apply]⟩

/-- The pointwise multiplication `Fun(X) ⊗ Fun(X) → Fun(X)`. -/
def funMul : funObj K G X ⊗ funObj K G X ⟶ funObj K G X :=
  Rep.ofHom ⟨LinearMap.mul' K (X → K), fun g => TensorProduct.ext' fun a b => by
    ext x
    simp only [Representation.tprod_apply, LinearMap.coe_comp, Function.comp_apply,
        TensorProduct.map_tmul, LinearMap.mul'_apply, Pi.mul_apply, funRep_apply]⟩

/-- `Fun(X)` with the pointwise product and the constant functions: a monoid object of
`Rep K G`. -/
@[instance_reducible]
def funMonObj : MonObj (funObj K G X) where
  one := funOne K G X
  mul := funMul K G X
  one_mul := rep_ext_tmul fun c f => by
    ext x
    simp only [Rep.tensor_V, Rep.tensorUnit_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, funOne, funMul,
        Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight,
        Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.rTensor_apply,
        Representation.IntertwiningMap.coe_mk, Algebra.linearMap_apply, LinearMap.mul'_apply,
        Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        Rep.hom_hom_leftUnitor, Representation.Equiv.coe_toIntertwiningMap,
        Representation.TensorProduct.lid_apply, Pi.smul_apply, smul_eq_mul]
  mul_one := rep_ext_tmul fun f c => by
    ext x
    simp only [Rep.tensor_V, Rep.tensorUnit_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, funOne, funMul,
        Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerLeft,
        Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.lTensor_apply,
        Representation.IntertwiningMap.coe_mk, Algebra.linearMap_apply, LinearMap.mul'_apply,
        Pi.mul_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_comm,
        Rep.hom_hom_rightUnitor, Representation.Equiv.coe_toIntertwiningMap,
        Representation.TensorProduct.rid_apply, Pi.smul_apply, smul_eq_mul]
  mul_assoc := rep_ext_tmul₃ fun a b c => by
    ext x
    simp only [Rep.tensor_V, Rep.tensor_ρ, funMul, Rep.hom_comp, ConcreteCategory.hom_ofHom,
        Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.rTensor_apply, Representation.IntertwiningMap.coe_mk,
        LinearMap.mul'_apply, Pi.mul_apply, mul_assoc, Rep.hom_whiskerLeft, Rep.hom_hom_associator,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.assoc_apply,
        Representation.IntertwiningMap.lTensor_apply]

attribute [local instance] funMonObj

/-- The multiplication of the monoid object `Fun(X)` is `funMul`. -/
theorem funMonObj_mul : (MonObj.mul : funObj K G X ⊗ funObj K G X ⟶ _) = funMul K G X := rfl

/-- `funMul` multiplies pointwise. -/
theorem funMul_tmul (a b : X → K) : (funMul K G X).hom (a ⊗ₜ[K] b) = a * b := rfl

/-- `funOne` sends `c` to the constant function `c`. -/
theorem funOne_apply (c : K) : (funOne K G X).hom c = algebraMap K (X → K) c := rfl

/-- `Fun(X)` is commutative: the symmetric braiding of `Rep K G` followed by the pointwise
product is the pointwise product. -/
theorem funIsComm : IsCommMonObj (funObj K G X) :=
  ⟨rep_ext_tmul fun a b => by
    rw [funMonObj_mul]
    simp only [Rep.tensor_V, Rep.tensor_ρ, funMul, Rep.hom_comp, ConcreteCategory.hom_ofHom,
        Rep.hom_braiding, Representation.IntertwiningMap.comp_apply,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply,
        Representation.IntertwiningMap.coe_mk, LinearMap.mul'_apply, mul_comm]⟩

variable {K G X}

/-- Translating `δ_x` gives `δ_{g • x}`. -/
theorem funRep_single [DecidableEq X] (g : G) (x : X) (c : K) :
    funRep K G X g (Pi.single x c) = Pi.single (g • x) c := by
  ext y
  simp only [funRep_apply, Pi.single_apply, inv_smul_eq_iff]

/-- `δ_x · δ_y = 0` for `x ≠ y`. -/
theorem single_mul_single_ne [DecidableEq X] {x y : X} (h : x ≠ y) :
    (Pi.single x (1 : K) : X → K) * Pi.single y 1 = 0 := by
  ext z
  by_cases hz : z = x
  · subst hz; simp only [Pi.mul_apply, Pi.single_eq_same, ne_eq, h, not_false_eq_true,
      Pi.single_eq_of_ne, mul_zero, Pi.zero_apply]
  · simp only [Pi.mul_apply, ne_eq, hz, not_false_eq_true, Pi.single_eq_of_ne, zero_mul,
      Pi.zero_apply]

variable (K G X) [Fintype X] [DecidableEq X]

/-- The linear map `δ_x ↦ δ_x ⊗ δ_x`. -/
def funSecLin : (X → K) →ₗ[K] TensorProduct K (X → K) (X → K) :=
  (Pi.basisFun K X).constr K fun x => Pi.single x 1 ⊗ₜ[K] Pi.single x 1

/-- `funSecLin` on `δ_x`. -/
theorem funSecLin_single (x : X) :
    funSecLin K X (Pi.single x 1) = Pi.single x 1 ⊗ₜ[K] Pi.single x 1 := by
  conv_lhs => rw [← Pi.basisFun_apply]
  rw [funSecLin, Module.Basis.constr_basis]

/-- The section `δ_x ↦ δ_x ⊗ δ_x` of the product of `Fun(X)`, a map of representations. -/
def funSec : funObj K G X ⟶ funObj K G X ⊗ funObj K G X :=
  Rep.ofHom ⟨funSecLin K X, fun g => (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funRep_single,
        funSecLin_single, Representation.tprod_apply, TensorProduct.map_tmul]⟩

/-- `funSec` on `δ_x`. -/
theorem funSec_single (x : X) :
    (funSec K G X).hom (Pi.single x 1) = Pi.single x 1 ⊗ₜ[K] Pi.single x 1 :=
  funSecLin_single K X x

/-- Linear maps out of `Fun(X) ⊗ Fun(X)` agree if they agree on the `δ_x ⊗ δ_y`. -/
theorem fun_ext_single₂ {M : Type} [AddCommGroup M] [Module K M]
    {f g : TensorProduct K (X → K) (X → K) →ₗ[K] M}
    (h : ∀ x y, f (Pi.single x 1 ⊗ₜ[K] Pi.single y 1) = g (Pi.single x 1 ⊗ₜ[K] Pi.single y 1)) :
    f = g :=
  TensorProduct.ext ((Pi.basisFun K X).ext fun x => (Pi.basisFun K X).ext fun y => by
    simpa only [Pi.basisFun_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply] using h x y)

/-- `δ_x ↦ δ_x ⊗ δ_x` is a section of the pointwise product. -/
theorem funSecLin_mul : LinearMap.mul' K (X → K) ∘ₗ funSecLin K X = LinearMap.id :=
  (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funSecLin_single,
        LinearMap.mul'_apply, ← Pi.single_mul, mul_one, LinearMap.id_coe, id_eq]

/-- `δ_x ↦ δ_x ⊗ δ_x` is a map of left `Fun(X)`-modules. -/
theorem funSecLin_left :
    TensorProduct.map (LinearMap.mul' K (X → K)) LinearMap.id ∘ₗ
      (TensorProduct.assoc K (X → K) (X → K) (X → K)).symm.toLinearMap ∘ₗ
        LinearMap.lTensor (X → K) (funSecLin K X) =
      funSecLin K X ∘ₗ LinearMap.mul' K (X → K) :=
  fun_ext_single₂ K X fun x y => by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, funSecLin_single, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, ← Pi.single_mul, mul_one, LinearMap.id_coe,
        id_eq]
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.lTensor_tmul, funSecLin_single, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, single_mul_single_ne hxy, LinearMap.id_coe,
        id_eq, TensorProduct.zero_tmul, map_zero]

/-- `δ_x ↦ δ_x ⊗ δ_x` is a map of right `Fun(X)`-modules. -/
theorem funSecLin_right :
    LinearMap.lTensor (X → K) (LinearMap.mul' K (X → K)) ∘ₗ
      (TensorProduct.assoc K (X → K) (X → K) (X → K)).toLinearMap ∘ₗ
        LinearMap.rTensor (X → K) (funSecLin K X) =
      funSecLin K X ∘ₗ LinearMap.mul' K (X → K) :=
  fun_ext_single₂ K X fun x y => by
    rcases eq_or_ne x y with rfl | hxy
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.rTensor_tmul, funSecLin_single, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, ← Pi.single_mul, mul_one]
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.rTensor_tmul, funSecLin_single, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
        LinearMap.mul'_apply, single_mul_single_ne hxy, TensorProduct.tmul_zero, map_zero]

/-- `δ_x ↦ δ_x ⊗ δ_x` is a section of the product of `Fun(X)`. -/
theorem funSec_mul : funSec K G X ≫ MonObj.mul = 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (funSecLin_mul K X))

/-- `δ_x ↦ δ_x ⊗ δ_x` is a map of left `Fun(X)`-modules. -/
theorem funSec_left : funObj K G X ◁ funSec K G X ≫ (α_ _ _ _).inv ≫
    MonObj.mul ▷ funObj K G X = MonObj.mul ≫ funSec K G X :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (funSecLin_left K X))

/-- `δ_x ↦ δ_x ⊗ δ_x` is a map of right `Fun(X)`-modules. -/
theorem funSec_right : funSec K G X ▷ funObj K G X ≫ (α_ _ _ _).hom ≫
    funObj K G X ◁ MonObj.mul = MonObj.mul ≫ funSec K G X :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (funSecLin_right K X))

/-- `Fun(X)` is separable: `δ_x ↦ δ_x ⊗ δ_x` is an `Fun(X)`-bimodule section of the product. -/
theorem funSeparable : ∃ s : funObj K G X ⟶ funObj K G X ⊗ funObj K G X,
    s ≫ MonObj.mul = 𝟙 _ ∧
    funObj K G X ◁ s ≫ (α_ _ _ _).inv ≫ MonObj.mul ▷ funObj K G X = MonObj.mul ≫ s ∧
    s ▷ funObj K G X ≫ (α_ _ _ _).hom ≫ funObj K G X ◁ MonObj.mul = MonObj.mul ≫ s :=
  ⟨funSec K G X, funSec_mul K G X, funSec_left K G X, funSec_right K G X⟩

/-- The linear map `δ_x ↦ 1`, `f ↦ ∑ₓ f(x)`. -/
def funCounitLin : (X → K) →ₗ[K] K :=
  (Pi.basisFun K X).constr K fun _ => 1

/-- `funCounitLin` on `δ_x`. -/
theorem funCounitLin_single (x : X) : funCounitLin K X (Pi.single x 1) = 1 := by
  conv_lhs => rw [← Pi.basisFun_apply]
  rw [funCounitLin, Module.Basis.constr_basis]

/-- The counit `Fun(X) → K`, `δ_x ↦ 1`, a map of representations. -/
def funCounit : funObj K G X ⟶ 𝟙_ (Rep K G) :=
  Rep.ofHom ⟨funCounitLin K X, fun g => (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funRep_single,
        funCounitLin_single, Representation.isTrivial_def, LinearMap.id_comp]⟩

/-- Left counit law of `δ_x ↦ δ_x ⊗ δ_x`, `δ_x ↦ 1`, on linear maps. -/
theorem funCounit_comul_lin :
    LinearMap.rTensor (X → K) (funCounitLin K X) ∘ₗ funSecLin K X =
      (TensorProduct.lid K (X → K)).symm.toLinearMap :=
  (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funSecLin_single,
        LinearMap.rTensor_tmul, funCounitLin_single, LinearEquiv.coe_coe,
        TensorProduct.lid_symm_apply]

/-- Right counit law of `δ_x ↦ δ_x ⊗ δ_x`, `δ_x ↦ 1`, on linear maps. -/
theorem funComul_counit_lin :
    LinearMap.lTensor (X → K) (funCounitLin K X) ∘ₗ funSecLin K X =
      (TensorProduct.rid K (X → K)).symm.toLinearMap :=
  (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funSecLin_single,
        LinearMap.lTensor_tmul, funCounitLin_single, LinearEquiv.coe_coe,
        TensorProduct.rid_symm_apply]

/-- Coassociativity of `δ_x ↦ δ_x ⊗ δ_x`, on linear maps. -/
theorem funComul_assoc_lin :
    LinearMap.lTensor (X → K) (funSecLin K X) ∘ₗ funSecLin K X =
      (TensorProduct.assoc K (X → K) (X → K) (X → K)).toLinearMap ∘ₗ
        LinearMap.rTensor (X → K) (funSecLin K X) ∘ₗ funSecLin K X :=
  (Pi.basisFun K X).ext fun x => by
    simp only [Pi.basisFun_apply, LinearMap.coe_comp, Function.comp_apply, funSecLin_single,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
        TensorProduct.assoc_tmul]

/-- The comonoid structure on `Fun(X)`: `Δ(δ_x) = δ_x ⊗ δ_x`, `ε(δ_x) = 1`. -/
@[instance_reducible]
def funComonObj : ComonObj (funObj K G X) where
  counit := funCounit K G X
  comul := funSec K G X
  counit_comul := Rep.hom_ext (Representation.IntertwiningMap.ext (funCounit_comul_lin K X))
  comul_counit := Rep.hom_ext (Representation.IntertwiningMap.ext (funComul_counit_lin K X))
  comul_assoc := Rep.hom_ext (Representation.IntertwiningMap.ext (funComul_assoc_lin K X))

attribute [local instance] funComonObj

/-- `η ≫ ε` on `Fun(X)` is multiplication by the number of points of `X`. -/
theorem funOne_counit :
    MonObj.one (X := funObj K G X) ≫ ComonObj.counit = (Fintype.card X : K) • 𝟙 _ :=
  Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext_ring (by
    change funCounitLin K X (fun _ => (1 : K)) = (Fintype.card X : K) * 1
    rw [show (fun _ => (1 : K)) = ∑ x : X, Pi.single x (1 : K) from (Finset.univ_sum_single _).symm,
      map_sum]
    simp only [funCounitLin_single, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one])))

end FunAlg

attribute [local instance] funMonObj funIsComm funComonObj

section FunConnected

variable (K : Type) [Field K] (G : Type) [Group G]

/-- A map from the trivial line to `Fun(G)` has a translation-invariant, hence constant, value
at `1`. -/
theorem funHom_const (φ : 𝟙_ (Rep K G) ⟶ funObj K G G) (y : G) :
    φ.hom (1 : K) y = φ.hom (1 : K) 1 := by
  have h : φ.hom (1 : K) y = φ.hom (1 : K) (y⁻¹ • y) := congrFun (Rep.hom_comm_apply φ y 1) y
  rw [h, smul_eq_mul, inv_mul_cancel]

/-- `Hom(𝟙, Fun(G)) ≅ K`, `φ ↦ φ(1)(1)`: the invariant functions on `G` are the constants. -/
def funHomUnitEquiv : (𝟙_ (Rep K G) ⟶ funObj K G G) ≃ₗ[K] K where
  toFun φ := φ.hom (1 : K) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • funOne K G G
  left_inv φ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    ext y
    have hv : φ.hom v = v • φ.hom (1 : K) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    change φ.hom (1 : K) 1 * v = φ.hom v y
    rw [hv]
    change _ = v * φ.hom (1 : K) y
    rw [funHom_const K G φ y, mul_comm]))
  right_inv c := by
    change c * (1 : K) = c
    exact mul_one c

/-- `Fun(G)` is connected: `dim Hom(𝟙, Fun(G)) = 1`. -/
theorem funConnected : Module.finrank K (𝟙_ (Rep K G) ⟶ funObj K G G) = 1 :=
  (funHomUnitEquiv K G).finrank_eq.trans (Module.finrank_self K)

end FunConnected

section FunCondensable

variable (K : Type) [Field K] (G : Type) [Group G] [Fintype G] [DecidableEq G]

/-- `Fun(G)` for a finite group `G` is a 2d condensable algebra in `Rep K G`. -/
theorem funAlg_condensable : IsCondensableCommAlgebra K (funObj K G G) :=
  { comm := inferInstance
    separable := funSeparable K G G
    connected := funConnected K G }

/-- Remark II.4 (p. 5) has separability enhance `A` to a special Frobenius algebra object. Here at
`Fun(G)`, for a finite group `G` whose order is invertible in `K`: with `Δ(δ_x) = δ_x ⊗ δ_x` and
`ε(δ_x) = 1`, the Frobenius laws hold, `μ ∘ Δ = 1`, and `ε ∘ η = |G|` is invertible. -/
theorem funAlg_specialFrobenius (hG : (Fintype.card G : K) ≠ 0) :
    let A := funObj K G G
    (ComonObj.comul ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul = MonObj.mul ≫ ComonObj.comul) ∧
    (A ◁ ComonObj.comul ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A = MonObj.mul ≫ ComonObj.comul) ∧
    ComonObj.comul ≫ MonObj.mul = 𝟙 A ∧
    MonObj.one ≫ ComonObj.counit (X := A) = (Fintype.card G : K) • 𝟙 _ ∧
    IsIso (MonObj.one ≫ ComonObj.counit (X := A)) := by
  intro A
  refine ⟨funSec_right K _ _, funSec_left K _ _, funSec_mul K _ _, funOne_counit K G G, ?_⟩
  rw [funOne_counit]
  exact ⟨⟨(Fintype.card G : K)⁻¹ • 𝟙 _, by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hG,
      one_smul], by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hG,
      one_smul]⟩⟩

end FunCondensable

/-- `Fun(pt) = ℚ` in `Rep_ℚ(1)`, the function algebra of the trivial group: the unit algebra, a
2d condensable algebra. Degenerate: `Fun(pt)` is the unit `𝟙`, and `Rep_ℚ(1)` is `Vec_ℚ`.
Witness: uncited. -/
theorem funAlgTrivial_condensable : IsCondensableCommAlgebra ℚ (funObj ℚ Unit Unit) :=
  funAlg_condensable ℚ Unit

/-- `Fun(ℤ/2) = ℂ × ℂ` in `Rep_ℂ(ℤ/2)`, over the source's scalars `ℂ`: the same construction
`funAlg_condensable` as `funAlgZMod2_condensable`. The source prints no example of the notion;
it asks for a connected commutative separable unital algebra object `A` in `B` (Remark II.4,
p. 5). Ours: the model and the symmetric ambient category `Rep_ℂ(ℤ/2)`. Separability is
witnessed by `δ_x ↦ δ_x ⊗ δ_x`, connectedness by `Hom(𝟙, Fun(G)) = ℂ`, and `ε ∘ η = 2`
(`funAlg_specialFrobenius`). Witness: uncited. -/
theorem funAlgZMod2_condensable_complex :
    IsCondensableCommAlgebra ℂ (funObj ℂ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  funAlg_condensable ℂ (Multiplicative (ZMod 2))

/-- `Fun(ℤ/2) = ℚ × ℚ` in `Rep_ℚ(ℤ/2)`, pointwise product, constant functions as unit: a 2d
condensable algebra. The source prints no example of the notion; it asks for a connected
commutative separable unital algebra object `A` in `B` (Remark II.4, p. 5), `B` the unitary modular
tensor category of line operators. Ours: the model, the scalars `ℚ`, and the ambient category
`Rep_ℚ(ℤ/2)`, symmetric rather than modular. Separability is witnessed by `δ_x ↦ δ_x ⊗ δ_x`,
connectedness by `Hom(𝟙, Fun(G)) = ℚ` (the constants), and `ε ∘ η = 2`
(`funAlgZMod2_specialFrobenius`) separates it from the unit algebra. Witness: uncited. -/
theorem funAlgZMod2_condensable :
    IsCondensableCommAlgebra ℚ (funObj ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))) :=
  funAlg_condensable ℚ (Multiplicative (ZMod 2))

/-- `funAlg_specialFrobenius` at `Fun(ℤ/2)` over `ℚ`: the Frobenius laws, `μ ∘ Δ = 1`, and
`ε ∘ η = 2`, invertible. On the unit algebra `ε ∘ η = 1`. -/
theorem funAlgZMod2_specialFrobenius :
    let A := funObj ℚ (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
    (ComonObj.comul ▷ A ≫ (α_ A A A).hom ≫ A ◁ MonObj.mul = MonObj.mul ≫ ComonObj.comul) ∧
    (A ◁ ComonObj.comul ≫ (α_ A A A).inv ≫ MonObj.mul ▷ A = MonObj.mul ≫ ComonObj.comul) ∧
    ComonObj.comul ≫ MonObj.mul = 𝟙 A ∧
    MonObj.one ≫ ComonObj.counit (X := A) = (2 : ℚ) • 𝟙 _ ∧
    IsIso (MonObj.one ≫ ComonObj.counit (X := A)) := by
  have hc : (Fintype.card (Multiplicative (ZMod 2)) : ℚ) = 2 := by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_ofNat]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    funAlg_specialFrobenius ℚ (Multiplicative (ZMod 2)) (hc.symm ▸ two_ne_zero)
  exact ⟨h1, h2, h3, h4.trans (by rw [hc]), h5⟩

/-- `Fun(ℤ/2 × ℤ/2) = ℚ⁴` in `Rep_ℚ(ℤ/2 × ℤ/2)`, pointwise product, constant functions as unit:
a 2d condensable algebra, of dimension `4`, where a unital algebra is no longer commutative by
dimension alone. The source prints no example of the notion; it asks for a connected
commutative separable unital algebra object `A` in `B` (Remark II.4, p. 5). Ours: the model, the
scalars `ℚ`, and the symmetric ambient category `Rep_ℚ(ℤ/2 × ℤ/2)`. Separability is witnessed by
`δ_x ↦ δ_x ⊗ δ_x`, connectedness by `Hom(𝟙, Fun(G)) = ℚ`, and `ε ∘ η = 4`
(`funAlg_specialFrobenius`). Witness: uncited. -/
theorem funAlgKlein_condensable :
    IsCondensableCommAlgebra ℚ (funObj ℚ (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) :=
  funAlg_condensable ℚ _

section Triv

/-- The trivial action of a group `G` on `Bool`. -/
@[instance_reducible]
def trivBool (G : Type) [Group G] : MulAction G Bool where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivBool

variable (K : Type) [Field K] (G : Type) [Group G]

/-- For the trivial action on `Bool`, `Hom(𝟙, Fun(Bool)) ≅ Fun(Bool)`, `φ ↦ φ(1)`. -/
def funTrivHomEquiv : (𝟙_ (Rep K G) ⟶ funObj K G Bool) ≃ₗ[K] (Bool → K) where
  toFun φ := φ.hom (1 : K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := Rep.ofHom ⟨LinearMap.toSpanSingleton K (Bool → K) f, fun _ => rfl⟩
  left_inv φ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun v => by
    have hv : φ.hom v = v • φ.hom (1 : K) := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simp only [Rep.tensorUnit_V, Rep.tensorUnit_ρ, ConcreteCategory.hom_ofHom,
        LinearMap.toSpanSingleton_apply, Representation.IntertwiningMap.coe_toLinearMap, hv]))
  right_inv f := by
    change (1 : K) • f = f
    exact one_smul K f

/-- Failing competitor for `connected`: `Fun` of the two-point set `Bool` with the trivial action
of `G` has `dim Hom(𝟙, Fun(Bool)) = 2`. It is commutative (`funIsComm`) and separable
(`funSeparable`) as every `Fun(X)`. -/
theorem funTriv_finrank : Module.finrank K (𝟙_ (Rep K G) ⟶ funObj K G Bool) = 2 := by
  rw [(funTrivHomEquiv K G).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_bool]

/-- `Fun(Bool)` with the trivial action of `G` is not a 2d condensable algebra: it is not
connected (`funTriv_finrank`). -/
theorem not_condensable_funTriv : ¬ IsCondensableCommAlgebra K (funObj K G Bool) := fun h => by
  have h1 := h.connected
  rw [funTriv_finrank] at h1
  exact absurd h1 (by norm_num)

end Triv

section Dual

variable {G : Type} [Group G] (χ : G →* ℚ)

/-- The representation of `G` on `ℚ ⊕ ℚε = ℚ × ℚ`, acting on `ε` through a character `χ`. -/
def dualRep : Representation ℚ G (ℚ × ℚ) where
  toFun g := LinearMap.prodMap LinearMap.id (χ g • LinearMap.id)
  map_one' := by
    ext <;> simp only [map_one, one_smul, LinearMap.prodMap_id, LinearMap.id_comp,
        LinearMap.coe_inl, LinearMap.coe_comp, Function.comp_apply, Module.End.one_apply,
        LinearMap.coe_inr]
  map_mul' g h := by
    ext <;> simp only [map_mul, LinearMap.coe_comp, LinearMap.coe_inl, Function.comp_apply,
        LinearMap.prodMap_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply, smul_eq_mul,
        mul_zero, Module.End.mul_apply, LinearMap.coe_inr, mul_one]

/-- `ℚ ⊕ ℚε` as an object of `Rep ℚ G`. -/
abbrev dualObj : Rep ℚ G := Rep.of (dualRep χ)

/-- The action on `ℚ ⊕ ℚε`, pointwise. -/
theorem dualRep_apply (g : G) (x : ℚ × ℚ) : dualRep χ g x = (x.1, χ g * x.2) := rfl

/-- The dual-number product `(a, b)(c, d) = (ac, ad + bc)` as a bilinear map. -/
def dualMulBil : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => (x.1 * y.1, x.1 * y.2 + x.2 * y.1))
    (fun x x' y => by ext <;> simp only [Prod.fst_add, Prod.mk_add_mk, Prod.snd_add] <;> ring)
    (fun c x y => by ext <;> simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_mk,
        Prod.smul_snd] <;> ring)
    (fun x y y' => by ext <;> simp only [Prod.fst_add, Prod.mk_add_mk, Prod.snd_add] <;> ring)
    (fun c x y => by ext <;> simp only [Prod.smul_fst, smul_eq_mul, Prod.smul_mk,
        Prod.smul_snd] <;> ring)

/-- The unit `c ↦ (c, 0)` of the dual numbers. -/
def dualOne : 𝟙_ (Rep ℚ G) ⟶ dualObj χ :=
  Rep.ofHom ⟨LinearMap.inl ℚ ℚ ℚ, fun g => by
    ext <;> simp only [Representation.isTrivial_def, LinearMap.comp_id, LinearMap.coe_inl,
        LinearMap.coe_comp, Function.comp_apply, dualRep_apply, mul_zero]⟩

/-- The dual-number product `(a, b)(c, d) = (ac, ad + bc)`, a map of representations. -/
def dualMul : dualObj χ ⊗ dualObj χ ⟶ dualObj χ :=
  Rep.ofHom ⟨TensorProduct.lift (dualMulBil), fun g => TensorProduct.ext' fun x y => by
    ext
    · simp only [dualMulBil, Representation.tprod_apply, LinearMap.coe_comp,
          Function.comp_apply, TensorProduct.map_tmul, dualRep_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply]
    · simp only [dualMulBil, Representation.tprod_apply, LinearMap.coe_comp,
          Function.comp_apply, TensorProduct.map_tmul, dualRep_apply, TensorProduct.lift.tmul,
          LinearMap.mk₂_apply]
      ring⟩

/-- `dualMul` on pure tensors. -/
theorem dualMul_tmul (x y : ℚ × ℚ) :
    (dualMul χ).hom (x ⊗ₜ[ℚ] y) = (x.1 * y.1, x.1 * y.2 + x.2 * y.1) := rfl

/-- The dual numbers `ℚ ⊕ ℚε`, `ε² = 0`, a monoid object of `Rep ℚ G`. -/
@[instance_reducible]
def dualMonObj : MonObj (dualObj χ) where
  one := dualOne χ
  mul := dualMul χ
  one_mul := rep_ext_tmul fun c x => by
    ext <;> simp only [Rep.tensor_V, Rep.tensorUnit_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, dualOne,
        dualMul, dualMulBil, Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight,
        Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.rTensor_apply,
        Representation.IntertwiningMap.coe_mk, LinearMap.coe_inl, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, zero_mul, add_zero, Rep.hom_hom_leftUnitor,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.lid_apply,
        Prod.smul_fst, smul_eq_mul, Prod.smul_snd]
  mul_one := rep_ext_tmul fun x c => by
    ext <;> simp only [Rep.tensor_V, Rep.tensorUnit_V, Rep.tensor_ρ, Rep.tensorUnit_ρ, dualOne,
        dualMul, dualMulBil, Rep.hom_comp, ConcreteCategory.hom_ofHom, Rep.hom_whiskerLeft,
        Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.lTensor_apply,
        Representation.IntertwiningMap.coe_mk, LinearMap.coe_inl, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, mul_zero, zero_add, Rep.hom_hom_rightUnitor,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.rid_apply,
        Prod.smul_fst, smul_eq_mul, Prod.smul_snd] <;> ring
  mul_assoc := rep_ext_tmul₃ fun a b c => by
    ext <;> simp only [Rep.tensor_V, Rep.tensor_ρ, dualMul, dualMulBil, Rep.hom_comp,
        ConcreteCategory.hom_ofHom, Rep.hom_whiskerRight, Representation.IntertwiningMap.comp_apply,
        Representation.IntertwiningMap.rTensor_apply, Representation.IntertwiningMap.coe_mk,
        TensorProduct.lift.tmul, LinearMap.mk₂_apply, Rep.hom_whiskerLeft, Rep.hom_hom_associator,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.assoc_apply,
        Representation.IntertwiningMap.lTensor_apply] <;> ring

attribute [local instance] dualMonObj

/-- `Φ(x ⊗ y) = x₂ y₁`. -/
def dualPhi : TensorProduct ℚ (ℚ × ℚ) (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ => x.2 * y.1)
    (fun x x' y => by simp only [Prod.snd_add, add_mul])
    (fun c x y => by simp only [Prod.smul_snd, smul_eq_mul, mul_assoc])
    (fun x y y' => by simp only [Prod.fst_add, mul_add])
    (fun c x y => by
      simp only [Prod.smul_fst, smul_eq_mul]
      ring))

/-- `Ψ(x ⊗ y) = x₁ y₁`. -/
def dualPsi : TensorProduct ℚ (ℚ × ℚ) (ℚ × ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun x y : ℚ × ℚ => x.1 * y.1)
    (fun x x' y => by simp only [Prod.fst_add, add_mul])
    (fun c x y => by simp only [Prod.smul_fst, smul_eq_mul, mul_assoc])
    (fun x y y' => by simp only [Prod.fst_add, mul_add])
    (fun c x y => by
      simp only [Prod.smul_fst, smul_eq_mul]
      ring))

/-- `ℚ ⊕ ℚε` is not separable: a bimodule section `s` of `μ` would give, with `w = s(1)`,
`Ψ(w) = 1` (from `μ(w) = 1`) and `Ψ(w) = Φ(ε·w) = Φ(w·ε) = 0` (bimodule laws at `ε`). -/
theorem dual_not_separable : ¬ ∃ s : dualObj χ ⟶ dualObj χ ⊗ dualObj χ,
    s ≫ MonObj.mul = 𝟙 _ ∧
    dualObj χ ◁ s ≫ (α_ _ _ _).inv ≫ MonObj.mul ▷ dualObj χ = MonObj.mul ≫ s ∧
    s ▷ dualObj χ ≫ (α_ _ _ _).hom ≫ dualObj χ ◁ MonObj.mul = MonObj.mul ≫ s := by
  rintro ⟨s, h1, h2, h3⟩
  have e2 := congrArg (fun f => dualPhi (f.hom ((0, 1) ⊗ₜ[ℚ] (1, 0)))) h2
  have e3 := congrArg (fun f => dualPhi (f.hom ((1, 0) ⊗ₜ[ℚ] (0, 1)))) h3
  have e1 := congrArg (fun f => (f.hom ((1, 0) : ℚ × ℚ)).1) h1
  have kL : ∀ t, dualPhi ((TensorProduct.map (TensorProduct.lift dualMulBil) LinearMap.id)
      ((TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)).symm ((0, 1) ⊗ₜ[ℚ] t))) = dualPsi t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | tmul x y => simp only [dualPhi, dualMulBil, TensorProduct.assoc_symm_tmul,
        TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply, zero_mul, one_mul,
        zero_add, LinearMap.id_coe, id_eq, dualPsi]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  have kR : ∀ t, dualPhi ((TensorProduct.map LinearMap.id (TensorProduct.lift dualMulBil))
      ((TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)) (t ⊗ₜ[ℚ] (0, 1)))) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | tmul x y => simp only [dualPhi, dualMulBil, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
        LinearMap.id_coe, id_eq, TensorProduct.lift.tmul, LinearMap.mk₂_apply, mul_zero, mul_one,
        add_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_zero]
  have kM : ∀ t, ((TensorProduct.lift dualMulBil) t).1 = dualPsi t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, Prod.fst_zero]
    | tmul x y => simp only [dualMulBil, TensorProduct.lift.tmul, LinearMap.mk₂_apply, dualPsi]
    | add x y hx hy => simp only [map_add, Prod.fst_add, hx, hy]
  have a2 : dualPsi (s.hom (1, 0)) = dualPhi (s.hom (dualMul χ |>.hom ((0, 1) ⊗ₜ[ℚ] (1, 0)))) :=
    (kL _).symm.trans e2
  have a3 : 0 = dualPhi (s.hom (dualMul χ |>.hom ((1, 0) ⊗ₜ[ℚ] (0, 1)))) :=
    (kR _).symm.trans e3
  have a1 : dualPsi (s.hom (1, 0)) = 1 := (kM _).symm.trans e1
  rw [dualMul_tmul] at a2 a3
  norm_num at a2 a3
  rw [a1, ← a3] at a2
  exact one_ne_zero a2

/-- Dual numbers are commutative. -/
theorem dualIsComm : IsCommMonObj (dualObj χ) :=
  ⟨rep_ext_tmul fun x y => by
    ext <;> simp only [Rep.tensor_V, Rep.tensor_ρ, MonObj.mul, dualMul, dualMulBil, Rep.hom_comp,
        ConcreteCategory.hom_ofHom, Rep.hom_braiding, Representation.IntertwiningMap.comp_apply,
        Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.comm_apply,
        Representation.IntertwiningMap.coe_mk, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply] <;> ring⟩

/-- `Hom(𝟙, ℚ ⊕ ℚε) ≅ ℚ` when `χ` takes the value `-1`: an invariant vector has no `ε` part. -/
def dualHomUnitEquiv (g₀ : G) (hg : χ g₀ = -1) : (𝟙_ (Rep ℚ G) ⟶ dualObj χ) ≃ₗ[ℚ] ℚ where
  toFun φ := (φ.hom (1 : ℚ)).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • dualOne χ
  left_inv φ := Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun (v : ℚ) => by
    have hv : φ.hom v = v • φ.hom (1 : ℚ) := by
      rw [← map_smul]
      exact congrArg φ.hom (mul_one v).symm
    have h2 : (φ.hom (1 : ℚ)).2 = 0 := by
      have h := congrArg Prod.snd (Rep.hom_comm_apply φ g₀ (1 : ℚ))
      change (φ.hom (1 : ℚ)).2 = χ g₀ * (φ.hom (1 : ℚ)).2 at h
      rw [hg] at h
      linarith
    change ((φ.hom (1 : ℚ)).1 * v, (φ.hom (1 : ℚ)).1 * 0) = φ.hom v
    rw [hv]
    ext
    · change (φ.hom (1 : ℚ)).1 * v = v * (φ.hom (1 : ℚ)).1
      ring
    · change (φ.hom (1 : ℚ)).1 * 0 = v * (φ.hom (1 : ℚ)).2
      rw [h2]
      ring))
  right_inv c := by
    change c * (1 : ℚ) = c
    exact mul_one c

/-- Dual numbers are connected when `χ` takes the value `-1`. -/
theorem dualConnected (g₀ : G) (hg : χ g₀ = -1) :
    Module.finrank ℚ (𝟙_ (Rep ℚ G) ⟶ dualObj χ) = 1 :=
  (dualHomUnitEquiv χ g₀ hg).finrank_eq.trans (Module.finrank_self ℚ)

end Dual

attribute [local instance] dualMonObj

/-- The sign character of `ℤ/2`. -/
def signZ2 : Multiplicative (ZMod 2) →* ℚ where
  toFun g := (-1) ^ (Multiplicative.toAdd g).val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-- The sign character takes the value `-1` at the generator. -/
theorem signZ2_gen : signZ2 (Multiplicative.ofAdd 1) = -1 := by
  change (-1 : ℚ) ^ (1 : ZMod 2).val = -1
  rw [ZMod.val_one, pow_one]

/-- Failing competitor for `separable`: the dual numbers `ℚ ⊕ ℚε` (`ε² = 0`) in `Rep_ℚ(ℤ/2)`,
the generator acting on `ε` by `-1`. They are commutative and connected, and not separable. -/
theorem not_separable_dualZ2 :
    IsCommMonObj (dualObj signZ2) ∧
    Module.finrank ℚ (𝟙_ (Rep ℚ (Multiplicative (ZMod 2))) ⟶ dualObj signZ2) = 1 ∧
    ¬ ∃ s : dualObj signZ2 ⟶ dualObj signZ2 ⊗ dualObj signZ2,
      s ≫ MonObj.mul = 𝟙 _ ∧
      dualObj signZ2 ◁ s ≫ (α_ _ _ _).inv ≫ MonObj.mul ▷ dualObj signZ2 = MonObj.mul ≫ s ∧
      s ▷ dualObj signZ2 ≫ (α_ _ _ _).hom ≫ dualObj signZ2 ◁ MonObj.mul = MonObj.mul ≫ s :=
  ⟨dualIsComm signZ2, dualConnected signZ2 _ signZ2_gen, dual_not_separable signZ2⟩

/-- The dual numbers `ℚ ⊕ ℚε` in `Rep_ℚ(ℤ/2)` (`not_separable_dualZ2`) are not a 2d condensable
algebra: they are not separable. -/
theorem not_condensable_dualZ2 : ¬ IsCondensableCommAlgebra ℚ (dualObj signZ2) :=
  fun h => dual_not_separable signZ2 h.separable

end QT.Witnesses.CategoryTheory.Idempotents.Condensation.Morita

