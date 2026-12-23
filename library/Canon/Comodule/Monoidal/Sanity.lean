/-
Tests for the monoidal category of finite-dimensional comodules over a bialgebra.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.Comodule.TensorExact
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Tests for the tensor product of comodules

The tests compute the monoidal structure on vectors: the coaction on `m ⊗ n` from
expansions of the coactions on `m` and `n`, the unit comodule, tensor products of maps, and
the associativity and unit isomorphisms. The example is the line `line k g` on which a
bialgebra coacts through a group-like element `g`: the unit comodule is the line of `1`,
and the tensor product of the lines of `g` and `h` is isomorphic to the line of `x` exactly
when `x = g * h`. In particular, over the monoid algebra of a monoid in which `g` and `h` do
not commute, there is no nonzero map from the product of their lines to the product in the
other order, while for a commutative bialgebra exchanging the factors is always a map of
comodules. The tensor product is exact in each variable, dimensions multiply, and the unit
comodule is a simple object.
-/

namespace FDComod

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

section Fixtures

variable (k : Type u) [Field k] {A : Type v} [Semiring A] [Bialgebra k A]

/-- The line on which the bialgebra coacts through a group-like element `g`: the coaction
sends `c` to `c ⊗ g`. -/
def line (g : A) (hg : IsGroupLikeElem k g) : FDComod k A where
  carrier := k
  coact := (TensorProduct.mk k k A).flip g
  coassoc := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, hg.comul_eq_tmul_self]
  counit := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, hg.counit_eq_one]

end Fixtures

section Tests

variable {k : Type u} [Field k] {A : Type v} [Semiring A] [Bialgebra k A]

/-- The coaction on a tensor product, from expansions of the coactions on the two factors:
if `m ↦ ∑ xᵢ ⊗ aᵢ` and `n ↦ ∑ yⱼ ⊗ bⱼ` then `m ⊗ n ↦ ∑ (xᵢ ⊗ yⱼ) ⊗ (aᵢ * bⱼ)`. -/
theorem tensor_coact_tmul : ∀ (M N : FDComod k A) (m : M) (n : N) (ι κ : Type)
    (s : Finset ι) (t : Finset κ) (x : ι → M) (a : ι → A) (y : κ → N) (b : κ → A),
    M.coact m = ∑ i ∈ s, x i ⊗ₜ[k] a i → N.coact n = ∑ j ∈ t, y j ⊗ₜ[k] b j →
      (M ⊗ N).coact (m ⊗ₜ[k] n) = ∑ i ∈ s, ∑ j ∈ t, (x i ⊗ₜ[k] y j) ⊗ₜ[k] (a i * b j) := by
  intro M N m n ι κ s t x a y b hm hn
  change tensorCoact M N (m ⊗ₜ[k] n) = _
  rw [tensorCoact_tmul, hm, hn, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mulTensor_tmul]

/-- The unit comodule is the ground field with coaction `c ↦ c ⊗ 1`. -/
theorem tensorUnit_coact : ∀ c : k, (𝟙_ (FDComod k A)).coact c = c ⊗ₜ[k] (1 : A) :=
  fun _ => rfl

/-- The unit comodule is the line of the group-like element `1`. -/
theorem tensorUnit_eq_line_one : 𝟙_ (FDComod k A) = line k (1 : A) IsGroupLikeElem.one :=
  rfl

/-- Maps of comodules are tensored as linear maps. -/
theorem tensorHom_tmul : ∀ (M M' N N' : FDComod k A) (f : M ⟶ M') (g : N ⟶ N') (m : M) (n : N),
    Hom.toLinearMap (f ⊗ₘ g) (m ⊗ₜ[k] n) = Hom.toLinearMap f m ⊗ₜ[k] Hom.toLinearMap g n :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Tensoring a map with an object on the left. -/
theorem whiskerLeft_tmul : ∀ (M N N' : FDComod k A) (g : N ⟶ N') (m : M) (n : N),
    Hom.toLinearMap (M ◁ g) (m ⊗ₜ[k] n) = m ⊗ₜ[k] Hom.toLinearMap g n :=
  fun _ _ _ _ _ _ => rfl

/-- Tensoring a map with an object on the right. -/
theorem whiskerRight_tmul : ∀ (M M' N : FDComod k A) (f : M ⟶ M') (m : M) (n : N),
    Hom.toLinearMap (f ▷ N) (m ⊗ₜ[k] n) = Hom.toLinearMap f m ⊗ₜ[k] n :=
  fun _ _ _ _ _ _ => rfl

/-- The associativity isomorphism rebrackets pure tensors. -/
theorem associator_hom_tmul : ∀ (M N P : FDComod k A) (m : M) (n : N) (p : P),
    Hom.toLinearMap (α_ M N P).hom ((m ⊗ₜ[k] n) ⊗ₜ[k] p) = m ⊗ₜ[k] (n ⊗ₜ[k] p) :=
  fun _ _ _ _ _ _ => rfl

/-- The left unit isomorphism is scalar multiplication. -/
theorem leftUnitor_hom_tmul : ∀ (M : FDComod k A) (c : k) (m : M),
    Hom.toLinearMap (λ_ M).hom (c ⊗ₜ[k] m) = c • m :=
  fun _ _ _ => rfl

/-- The right unit isomorphism is scalar multiplication. -/
theorem rightUnitor_hom_tmul : ∀ (M : FDComod k A) (m : M) (c : k),
    Hom.toLinearMap (ρ_ M).hom (m ⊗ₜ[k] c) = c • m :=
  fun _ _ _ => rfl

/-- The inverse of the left unit isomorphism sends `m` to `1 ⊗ m`. -/
theorem leftUnitor_inv_apply : ∀ (M : FDComod k A) (m : M),
    Hom.toLinearMap (λ_ M).inv m = (1 : k) ⊗ₜ[k] m :=
  fun _ _ => rfl

/-- The tensor product of maps is additive in the first variable. -/
theorem add_tensorHom : ∀ (M M' N N' : FDComod k A) (f f' : M ⟶ M') (g : N ⟶ N'),
    (f + f') ⊗ₘ g = f ⊗ₘ g + f' ⊗ₘ g :=
  fun _ _ _ _ _ _ _ => hom_ext (TensorProduct.map_add_left _ _ _)

/-- The tensor product of maps is linear in the second variable. -/
theorem tensorHom_smul : ∀ (M M' N N' : FDComod k A) (c : k) (f : M ⟶ M') (g : N ⟶ N'),
    f ⊗ₘ (c • g) = c • (f ⊗ₘ g) :=
  fun _ _ _ _ _ _ _ => hom_ext (TensorProduct.map_smul_right _ _ _)

/-- The line of a group-like element `g` coacts by `c ↦ c ⊗ g`. -/
theorem line_coact : ∀ (g : A) (hg : IsGroupLikeElem k g) (c : k),
    (line k g hg).coact c = c ⊗ₜ[k] g :=
  fun _ _ _ => rfl

/-- On the tensor product of the lines of `g` and `h` the coaction multiplies by `g * h`. -/
theorem line_tensor_line_coact : ∀ (g h : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h) (c d : k),
    (line k g hg ⊗ line k h hh).coact (c ⊗ₜ[k] d) = (c ⊗ₜ[k] d) ⊗ₜ[k] (g * h) := by
  intro g h hg hh c d
  exact mulTensor_tmul k k k A c g d h

/-- There is no nonzero comodule map between the lines of two different group-like
elements. -/
theorem hom_line_eq_zero : ∀ (g h : A) (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h),
    g ≠ h → ∀ f : line k g hg ⟶ line k h hh, f = 0 := by
  intro g h hg hh hne f
  let F : k →ₗ[k] k := Hom.toLinearMap f
  have h1 : (TensorProduct.mk k k A).flip h (F 1) =
      F.rTensor A ((TensorProduct.mk k k A).flip g 1) := Hom.comm_apply f (1 : k)
  have h2 : F 1 ⊗ₜ[k] h = F 1 ⊗ₜ[k] g := h1
  have h3 := congrArg (TensorProduct.lid k A) h2
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h3
  have hF : F = 0 := by
    apply LinearMap.ext_ring
    by_contra h5
    exact hne (smul_right_injective A h5 h3).symm
  exact hom_ext hF

/-- The tensor product of the lines of `g` and `h` is isomorphic to the line of `g * h`. -/
theorem nonempty_line_tensor_line_iso_mul : ∀ (g h : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h),
    Nonempty (line k g hg ⊗ line k h hh ≅ line k (g * h) (hg.mul hh)) := by
  intro g h hg hh
  exact ⟨isoOfLinearEquiv (TensorProduct.lid k k) (by
    apply TensorProduct.ext'
    intro c d
    refine Eq.trans ?_ (congrArg ((TensorProduct.lid k k).toLinearMap.rTensor A)
      (line_tensor_line_coact g h hg hh c d)).symm
    rfl)⟩

/-- The tensor product of the lines of `g` and `h` is isomorphic to the line of `x` exactly
when `x = g * h`, the product taken in this order. -/
theorem nonempty_line_tensor_line_iso_iff : ∀ (g h x : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h) (hx : IsGroupLikeElem k x),
    Nonempty (line k g hg ⊗ line k h hh ≅ line k x hx) ↔ x = g * h := by
  intro g h x hg hh hx
  obtain ⟨e⟩ := nonempty_line_tensor_line_iso_mul g h hg hh
  constructor
  · rintro ⟨e'⟩
    by_contra hne
    have h0 : (e.symm ≪≫ e').hom = 0 :=
      hom_line_eq_zero (g * h) x (hg.mul hh) hx (fun h' => hne h'.symm) _
    have h1 : 𝟙 (line k (g * h) (hg.mul hh)) = 0 := by
      rw [← (e.symm ≪≫ e').hom_inv_id, h0, Limits.zero_comp]
    have h2 : (LinearMap.id : k →ₗ[k] k) = 0 := congrArg Hom.toLinearMap h1
    exact one_ne_zero (α := k) (LinearMap.congr_fun h2 1)
  · rintro rfl
    exact ⟨e⟩

/-- When `g` and `h` do not commute, there is no nonzero comodule map from the product of
their lines to the product in the other order: the tensor product is not symmetric. -/
theorem hom_line_tensor_line_swap_eq_zero : ∀ (g h : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h), g * h ≠ h * g →
      ∀ f : line k g hg ⊗ line k h hh ⟶ line k h hh ⊗ line k g hg, f = 0 := by
  intro g h hg hh hne f
  obtain ⟨e₁⟩ := nonempty_line_tensor_line_iso_mul g h hg hh
  obtain ⟨e₂⟩ := nonempty_line_tensor_line_iso_mul h g hh hg
  have h0 : e₁.inv ≫ f ≫ e₂.hom = 0 :=
    hom_line_eq_zero (g * h) (h * g) (hg.mul hh) (hh.mul hg) hne _
  have h1 : f = e₁.hom ≫ (e₁.inv ≫ f ≫ e₂.hom) ≫ e₂.inv := by
    rw [Category.assoc, Category.assoc, e₂.hom_inv_id, Category.comp_id, e₁.hom_inv_id_assoc]
  rw [h1, h0, Limits.zero_comp, Limits.comp_zero]

/-- Over the monoid algebra of a monoid `G`, the lines of the elements of `G` are tensored
by multiplying in `G`. -/
theorem nonempty_line_single_tensor_iso_iff : ∀ (G : Type) [Monoid G] (g h x : G),
    Nonempty (line k (MonoidAlgebra.single g (1 : k)) (MonoidAlgebra.isGroupLikeElem_single_one g) ⊗
        line k (MonoidAlgebra.single h (1 : k)) (MonoidAlgebra.isGroupLikeElem_single_one h) ≅
      line k (MonoidAlgebra.single x (1 : k)) (MonoidAlgebra.isGroupLikeElem_single_one x)) ↔
      x = g * h := by
  intro G _ g h x
  rw [nonempty_line_tensor_line_iso_iff, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.single_left_inj one_ne_zero]

/-- Over a commutative bialgebra, exchanging the two factors of a tensor product is a map of
comodules. -/
theorem exists_hom_swap_of_comm : ∀ (B : Type v) [CommSemiring B] [Bialgebra k B]
    (M N : FDComod k B), ∃ f : M ⊗ N ⟶ N ⊗ M, ∀ (m : M) (n : N),
      Hom.toLinearMap f (m ⊗ₜ[k] n) = n ⊗ₜ[k] m := by
  intro B _ _ M N
  have key : ∀ (x : M ⊗[k] B) (y : N ⊗[k] B), mulTensor k N M B (y ⊗ₜ[k] x) =
      (TensorProduct.comm k M N).toLinearMap.rTensor B (mulTensor k M N B (x ⊗ₜ[k] y)) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul n b =>
        rw [mulTensor_tmul, mulTensor_tmul, LinearMap.rTensor_tmul, mul_comm]
        rfl
      | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
    | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
  refine ⟨ofHom (TensorProduct.comm k M N).toLinearMap ?_, fun _ _ => rfl⟩
  apply TensorProduct.ext'
  intro m n
  exact key (M.coact m) (N.coact n)

/-- The tensor product is exact in its second variable: tensoring on the left with a comodule
`U` carries a short exact sequence of comodules to a short exact sequence. -/
theorem tensorLeft_map_shortExact : ∀ (U : FDComod k A) (S : ShortComplex (FDComod k A)),
    S.ShortExact → (S.map (tensorLeft U)).ShortExact :=
  fun U _ hS => shortExact_map_tensorLeft U hS

/-- The tensor product is exact in its first variable: tensoring on the right with a comodule
`U` carries a short exact sequence of comodules to a short exact sequence. -/
theorem tensorRight_map_shortExact : ∀ (U : FDComod k A) (S : ShortComplex (FDComod k A)),
    S.ShortExact → (S.map (tensorRight U)).ShortExact :=
  fun U _ hS => shortExact_map_tensorRight U hS

/-- The dimension of a tensor product of comodules is the product of the dimensions. -/
theorem finrank_tensor_eq_mul : ∀ M N : FDComod k A,
    Module.finrank k (M ⊗ N : FDComod k A) = Module.finrank k M * Module.finrank k N :=
  fun _ _ => Module.finrank_tensorProduct

/-- The unit comodule has dimension one, and it is a simple object. -/
theorem simple_tensorUnit :
    Module.finrank k (𝟙_ (FDComod k A)) = 1 ∧ Simple (𝟙_ (FDComod k A)) :=
  ⟨Module.finrank_self k, inferInstance⟩

end Tests

end FDComod
