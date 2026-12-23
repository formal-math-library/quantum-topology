/-
Tests for the monoidal category of comodules over a bialgebra.
-/
import Canon.Comodule.Basic.Sanity
import Canon.Comodule.Category
import Canon.Comodule.Monoidal
import Mathlib.RingTheory.Bialgebra.GroupLike
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-!
# Tests for the tensor product of comodules

The tests compute the monoidal structure on vectors: the coaction on `m ⊗ n` from expansions
of the coactions on `m` and `n`, the unit comodule, tensor products of maps, and the
associativity and unit isomorphisms.

* The line `line k g` on which a bialgebra coacts through a group-like element `g`: the unit
  comodule is the line of `1`, and the tensor product of the lines of `g` and `h` is isomorphic
  to the line of `x` exactly when `x = g * h`.  Over the monoid algebra of a monoid in which
  `g` and `h` do not commute, there is no nonzero map from the product of their lines to the
  product in the other order; in particular the flip of the two lines is not a map of
  comodules, as for two transpositions in the group algebra of the permutations of three
  points.
* The regular comodule `regular k A`, the bialgebra coacting on itself by its
  comultiplication: the line of a group-like element `g` maps to it by `c ↦ c • g`, and for
  the Hopf algebra of the multiplicative group it is not finite-dimensional.
* The linear functionals on the bialgebra act on a tensor product of comodules as elements of
  the dual bialgebra act on a tensor product of modules.
* For a commutative bialgebra the braiding exchanges the two factors of a tensor product; it
  is natural, satisfies the two hexagon identities, turns the right unit isomorphism into the
  left one, and is its own inverse.
* The finite-dimensional comodules (`FDComod`) sit in the category of all comodules with the
  same morphisms, tensor products and unit.
-/

namespace Comod.CategorySanity

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

section Fixtures

variable (k : Type u) [Field k] {A : Type v} [Semiring A] [Bialgebra k A]

/-- The line on which the bialgebra coacts through a group-like element `g`: the coaction
sends `c` to `c ⊗ g`. -/
def line (g : A) (hg : IsGroupLikeElem k g) : Comod.{u, v, u} k A where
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

/-- The regular comodule: the bialgebra itself, coacting by its comultiplication. -/
def regular (B : Type u) [Ring B] [Bialgebra k B] : Comod.{u, u, u} k B where
  carrier := B
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit := by
    ext b
    simp

end Fixtures

section Tests

variable {k : Type u} [Field k] {A : Type v} [Semiring A] [Bialgebra k A]

/-- The coaction on a tensor product, from expansions of the coactions on the two factors:
if `m ↦ ∑ xᵢ ⊗ aᵢ` and `n ↦ ∑ yⱼ ⊗ bⱼ` then `m ⊗ n ↦ ∑ (xᵢ ⊗ yⱼ) ⊗ (aᵢ * bⱼ)`. -/
theorem tensor_coact_tmul : ∀ (M N : Comod.{u, v, u} k A) (m : M) (n : N) (ι κ : Type)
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
theorem tensorUnit_coact : ∀ c : k, (𝟙_ (Comod.{u, v, u} k A)).coact c = c ⊗ₜ[k] (1 : A) :=
  fun _ => rfl

/-- The unit comodule is the line of the group-like element `1`. -/
theorem tensorUnit_eq_line_one :
    𝟙_ (Comod.{u, v, u} k A) = line k (1 : A) IsGroupLikeElem.one :=
  rfl

/-- Maps of comodules are tensored as linear maps. -/
theorem tensorHom_tmul : ∀ (M M' N N' : Comod.{u, v, u} k A) (f : M ⟶ M') (g : N ⟶ N') (m : M)
    (n : N), Hom.toLinearMap (f ⊗ₘ g) (m ⊗ₜ[k] n) = Hom.toLinearMap f m ⊗ₜ[k] Hom.toLinearMap g n :=
  fun _ _ _ _ _ _ _ _ => rfl

/-- Tensoring a map with an object on the left. -/
theorem whiskerLeft_tmul : ∀ (M N N' : Comod.{u, v, u} k A) (g : N ⟶ N') (m : M) (n : N),
    Hom.toLinearMap (M ◁ g) (m ⊗ₜ[k] n) = m ⊗ₜ[k] Hom.toLinearMap g n :=
  fun _ _ _ _ _ _ => rfl

/-- Tensoring a map with an object on the right. -/
theorem whiskerRight_tmul : ∀ (M M' N : Comod.{u, v, u} k A) (f : M ⟶ M') (m : M) (n : N),
    Hom.toLinearMap (f ▷ N) (m ⊗ₜ[k] n) = Hom.toLinearMap f m ⊗ₜ[k] n :=
  fun _ _ _ _ _ _ => rfl

/-- The associativity isomorphism rebrackets pure tensors. -/
theorem associator_hom_tmul : ∀ (M N P : Comod.{u, v, u} k A) (m : M) (n : N) (p : P),
    Hom.toLinearMap (α_ M N P).hom ((m ⊗ₜ[k] n) ⊗ₜ[k] p) = m ⊗ₜ[k] (n ⊗ₜ[k] p) :=
  fun _ _ _ _ _ _ => rfl

/-- The left unit isomorphism is scalar multiplication. -/
theorem leftUnitor_hom_tmul : ∀ (M : Comod.{u, v, u} k A) (c : k) (m : M),
    Hom.toLinearMap (λ_ M).hom (c ⊗ₜ[k] m) = c • m :=
  fun _ _ _ => rfl

/-- The right unit isomorphism is scalar multiplication. -/
theorem rightUnitor_hom_tmul : ∀ (M : Comod.{u, v, u} k A) (m : M) (c : k),
    Hom.toLinearMap (ρ_ M).hom (m ⊗ₜ[k] c) = c • m :=
  fun _ _ _ => rfl

/-- A functional on the bialgebra acts on a tensor product of comodules as an element of the dual
bialgebra acts on a tensor product of modules: if `φ (a * b) = ∑ χᵢ a * ψᵢ b`, then `φ` acts on
`M ⊗ N` as `∑ χᵢ ⊗ ψᵢ`. -/
theorem dualAction_tensor : ∀ (M N : Comod.{u, v, u} k A) (ι : Type) (s : Finset ι)
    (φ : WithConv (A →ₗ[k] k)) (χ ψ : ι → WithConv (A →ₗ[k] k)),
    (∀ a b : A, φ.ofConv (a * b) = ∑ i ∈ s, (χ i).ofConv a * (ψ i).ofConv b) →
      dualAction (M ⊗ N) φ =
        ∑ i ∈ s, TensorProduct.map (dualAction M (χ i)) (dualAction N (ψ i)) := by
  intro M N ι s φ χ ψ h
  have key : ∀ (x : M ⊗[k] A) (y : N ⊗[k] A),
      TensorProduct.rid k (M ⊗[k] N)
          (φ.ofConv.lTensor (M ⊗[k] N) (mulTensor k M N A (x ⊗ₜ[k] y))) =
        ∑ i ∈ s, TensorProduct.rid k M ((χ i).ofConv.lTensor M x) ⊗ₜ[k]
          TensorProduct.rid k N ((ψ i).ofConv.lTensor N y) := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' =>
      simp only [TensorProduct.add_tmul, map_add, hx, hx', Finset.sum_add_distrib]
    | tmul m a =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' =>
        simp only [TensorProduct.tmul_add, map_add, hy, hy', Finset.sum_add_distrib]
      | tmul n b =>
        simp only [mulTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, h,
          TensorProduct.smul_tmul_smul, Finset.sum_smul]
  refine TensorProduct.ext' fun m n => ?_
  rw [LinearMap.sum_apply]
  exact key (M.coact m) (N.coact n)

/-- Over a finite-dimensional bialgebra with basis `e` every functional `φ` has such an expansion:
it acts on `M ⊗ N` as the sum of the products of the coordinate functions and the functionals
`b ↦ φ (e i * b)`. So comodules are multiplied like modules over the dual bialgebra. -/
theorem dualAction_tensor_basis : ∀ (M N : Comod.{u, v, u} k A) (ι : Type) [Fintype ι]
    (e : Module.Basis ι k A) (φ : A →ₗ[k] k),
    dualAction (M ⊗ N) (.toConv φ) = ∑ i, TensorProduct.map
      (dualAction M (.toConv (e.coord i)))
      (dualAction N (.toConv (φ ∘ₗ LinearMap.mulLeft k (e i)))) := by
  intro M N ι _ e φ
  refine dualAction_tensor M N ι Finset.univ _ _ _ fun a b => ?_
  change φ (a * b) = ∑ i, e.repr a i * φ (e i * b)
  conv_lhs => rw [← e.sum_repr a, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul, smul_eq_mul]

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
  have h2 : F 1 ⊗ₜ[k] h = F 1 ⊗ₜ[k] g := Hom.comm_apply f (1 : k)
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

/-- When `g` and `h` do not commute, the flip `c ⊗ d ↦ d ⊗ c` of the lines of `g` and `h` is
not a map of comodules: over a bialgebra whose multiplication is not commutative, the flip of
the tensor factors is not a braiding. -/
theorem comm_notMem_homSubmodule_line : ∀ (g h : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h), g * h ≠ h * g →
      (TensorProduct.comm k k k).toLinearMap ∉
        homSubmodule (line k g hg ⊗ line k h hh) (line k h hh ⊗ line k g hg) := by
  intro g h hg hh hne hmem
  have h0 := hom_line_tensor_line_swap_eq_zero g h hg hh hne ⟨_, hmem⟩
  have h1 : (TensorProduct.comm k k k).toLinearMap = 0 := congrArg Hom.toLinearMap h0
  have h2 := congrArg (TensorProduct.lid k k)
    (LinearMap.congr_fun h1 ((1 : k) ⊗ₜ[k] (1 : k)))
  simp at h2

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

/-- Over the group algebra of the permutations of three points, the flip of the lines of two
transpositions that do not commute is not a map of comodules. -/
theorem comm_notMem_homSubmodule_line_swap :
    (TensorProduct.comm ℚ ℚ ℚ).toLinearMap ∉
      homSubmodule
        (line ℚ (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ))
            (MonoidAlgebra.isGroupLikeElem_single_one _) ⊗
          line ℚ (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ))
            (MonoidAlgebra.isGroupLikeElem_single_one _))
        (line ℚ (MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ))
            (MonoidAlgebra.isGroupLikeElem_single_one _) ⊗
          line ℚ (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ))
            (MonoidAlgebra.isGroupLikeElem_single_one _)) := by
  refine comm_notMem_homSubmodule_line _ _ _ _ ?_
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, Ne,
    MonoidAlgebra.single_left_inj one_ne_zero]
  decide

end Tests

section Regular

variable {k : Type u} [Field k] {B : Type u} [Ring B] [Bialgebra k B]

/-- The regular comodule coacts by the comultiplication. -/
theorem regular_coact : ∀ b : B, (regular k B).coact b = Coalgebra.comul (R := k) b :=
  fun _ => rfl

/-- The line of a group-like element `g` maps to the regular comodule by `c ↦ c • g`. -/
theorem exists_hom_line_regular : ∀ (g : B) (hg : IsGroupLikeElem k g),
    ∃ f : line k g hg ⟶ regular k B, ∀ c : k, Hom.toLinearMap f c = c • g := by
  intro g hg
  refine ⟨ofHom ((LinearMap.id : k →ₗ[k] k).smulRight g) ?_, fun _ => rfl⟩
  apply LinearMap.ext_ring
  change Coalgebra.comul (R := k) ((1 : k) • g) =
    ((LinearMap.id : k →ₗ[k] k).smulRight g).rTensor B ((1 : k) ⊗ₜ[k] g)
  rw [one_smul, hg.comul_eq_tmul_self, LinearMap.rTensor_tmul]
  simp

/-- The regular comodule of the Hopf algebra of the multiplicative group, the group algebra
of the integers, is not finite-dimensional. -/
theorem not_finite_regular :
    ¬ Module.Finite k (regular k (MonoidAlgebra k (Multiplicative ℤ))) := by
  intro h
  have h1 : Module.Finite k (MonoidAlgebra k (Multiplicative ℤ)) := h
  have h2 : Finite (Multiplicative ℤ) :=
    Module.Finite.finite_basis (MonoidAlgebra.basis (Multiplicative ℤ) k)
  exact (Infinite.of_injective (Multiplicative.ofAdd : ℤ → Multiplicative ℤ)
    Multiplicative.ofAdd.injective).not_finite h2

end Regular

section Braiding

variable {k : Type u} [Field k] {B : Type v} [CommSemiring B] [Bialgebra k B]

/-- Over a commutative bialgebra the braiding exchanges the two factors. -/
theorem braiding_hom_tmul : ∀ (M N : Comod.{u, v, u} k B) (m : M) (n : N),
    Hom.toLinearMap (braiding M N).hom (m ⊗ₜ[k] n) = n ⊗ₜ[k] m :=
  fun _ _ _ _ => rfl

/-- The braiding is its own inverse: it is symmetric. -/
theorem braiding_hom_comp_braiding_hom : ∀ M N : Comod.{u, v, u} k B,
    (braiding M N).hom ≫ (braiding N M).hom = 𝟙 (M ⊗ N) :=
  fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The braiding is natural in the two comodules. -/
theorem tensorHom_comp_braiding_hom : ∀ {M M' N N' : Comod.{u, v, u} k B} (f : M ⟶ M')
    (g : N ⟶ N'), (f ⊗ₘ g) ≫ (braiding M' N').hom = (braiding M N).hom ≫ (g ⊗ₘ f) :=
  fun _ _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The first hexagon identity: the braiding of `M` past the tensor product `N ⊗ P` is the
braiding of `M` past `N` followed by the braiding of `M` past `P`. -/
theorem braiding_hexagon_forward : ∀ M N P : Comod.{u, v, u} k B,
    (α_ M N P).hom ≫ (braiding M (N ⊗ P)).hom ≫ (α_ N P M).hom =
      (braiding M N).hom ▷ P ≫ (α_ N M P).hom ≫ N ◁ (braiding M P).hom :=
  fun _ _ _ => hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)

/-- The second hexagon identity: the braiding of the tensor product `M ⊗ N` past `P` is the
braiding of `N` past `P` followed by the braiding of `M` past `P`. -/
theorem braiding_hexagon_reverse : ∀ M N P : Comod.{u, v, u} k B,
    (α_ M N P).inv ≫ (braiding (M ⊗ N) P).hom ≫ (α_ P M N).inv =
      M ◁ (braiding N P).hom ≫ (α_ M P N).inv ≫ (braiding M P).hom ▷ N := by
  intro M N P
  apply hom_ext
  refine TensorProduct.ext' fun x yz => ?_
  induction yz using TensorProduct.induction_on with
  | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
  | tmul y z => rfl
  | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]

/-- The braiding of the unit comodule past `M` turns the right unit isomorphism into the left
one. -/
theorem braiding_tensorUnit_comp_rightUnitor : ∀ M : Comod.{u, v, u} k B,
    (braiding (𝟙_ (Comod.{u, v, u} k B)) M).hom ≫ (ρ_ M).hom = (λ_ M).hom :=
  fun _ => hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- The braiding of the lines of two group-like elements exchanges the scalars. -/
theorem braiding_line_line : ∀ (g h : B) (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h)
    (c d : k),
    Hom.toLinearMap (braiding (line k g hg) (line k h hh)).hom (c ⊗ₜ[k] d) = d ⊗ₜ[k] c :=
  fun _ _ _ _ _ _ => rfl

end Braiding

section FiniteDimensional

variable {k : Type u} [Field k] {A : Type v} [Semiring A] [Bialgebra k A]

/-- The maps of finite-dimensional comodules are the maps of the comodules beneath them. -/
theorem homSubmodule_toComod : ∀ M N : FDComod k A,
    homSubmodule M.toComod N.toComod = FDComod.homSubmodule M N :=
  fun _ _ => rfl

/-- The comodule beneath the tensor product of two finite-dimensional comodules is the
tensor product of the comodules beneath them. -/
theorem toComod_tensorObj : ∀ M N : FDComod k A,
    (M ⊗ N : FDComod k A).toComod = M.toComod ⊗ N.toComod :=
  fun _ _ => rfl

/-- The comodule beneath the unit of the finite-dimensional comodules is the unit
comodule. -/
theorem toComod_tensorUnit : (𝟙_ (FDComod k A)).toComod = 𝟙_ (Comod.{u, v, u} k A) :=
  rfl

end FiniteDimensional

end Comod.CategorySanity
