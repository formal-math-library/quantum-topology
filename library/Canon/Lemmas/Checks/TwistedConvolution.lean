/-
The twisted group category as the category of vector bundles over the group with the twisted
convolution product.
-/
import Canon.Lemmas.TensorCat.VecG.Lines
import Canon.TensorCat.TwistedGroupCategory
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# The twisted group category and the twisted convolution of vector bundles

Let `τ` be a 2-cocycle on a finite group `G` with values in hermitian lines `K x x'`. The twisted
convolution of two complex vector bundles `V` and `V'` over `G` has as fibre at `y` the direct sum
of the spaces `K x x' ⊗ V_x ⊗ V'_{x'}` over the pairs with `x * x' = y`
(`Checks.TwistedConvolution.Convolution`).

The category `TensorCat.twistedGroupCategory τ`, which is built from graded bases and matrices, is
the category of complex vector bundles over `G` with this product
(`Checks.TwistedConvolution.exists_equivalence_bundles`): there are a linear equivalence `F` of
categories to the vector bundles over `G`, the families of finite-dimensional vector spaces, and
isomorphisms, natural in `W` and `W'`, from the twisted convolution of `F W` and `F W'` to
`F (W ⊗ W')`, in which the associativity constraint is the one that `θ` gives.

The fibre of `F W` at `x` is the space of morphisms from the one-dimensional object `δ_x` to `W`,
and the product of `v` in `K x x'` with `w` in `W_x` and `w'` in `W'_{x'}` is the morphism from
`δ_{x * x'}` to `δ_x ⊗ δ_{x'}` that `v` is, followed by the tensor product of `w` and `w'`.
-/

open CategoryTheory MonoidalCategory groupCohomology Module TensorCat
open scoped TensorProduct DirectSum

namespace Checks.TwistedConvolution

open VecG

universe u v

section Bundle

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

local instance (X Y : VecG k ω) : Module.Finite k (X ⟶ Y) := finite_hom X Y

/-- The vector bundle over `G` of an object `W` of `Vec_G^ω`: the fibre at `x` is the space of
morphisms from the one-dimensional object `δ_x` to `W`. -/
noncomputable def bundle (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ) :
    VecG k ω ⥤ (G → FGModuleCat.{u} k) where
  obj W x := FGModuleCat.of k (single k ω x ⟶ W)
  map f x := FGModuleCat.ofHom (Linear.rightComp k (single k ω x) f)
  map_id W := by
    funext x
    apply FGModuleCat.hom_ext
    ext w
    exact Category.comp_id w
  map_comp f g := by
    funext x
    apply FGModuleCat.hom_ext
    ext w
    exact (Category.assoc w f g).symm

/-- A morphism of `Vec_G^ω` acts on the fibres by composition. -/
theorem bundle_map_apply {W W' : VecG k ω} (f : W ⟶ W') (x : G) (w : single k ω x ⟶ W) :
    (bundle k ω).map f x w = w ≫ f := rfl

/-- The functor to vector bundles is linear on morphisms. -/
theorem bundle_map_smul_add {W W' : VecG k ω} (a : k) (f f' : W ⟶ W') (x : G)
    (w : single k ω x ⟶ W) :
    (bundle k ω).map (a • f + f') x w = a • (w ≫ f) + w ≫ f' := by
  rw [bundle_map_apply, Preadditive.comp_add, Linear.comp_smul]

instance : (bundle k ω).Faithful where
  map_injective {W W'} f f' h := by
    have h1 : ∀ i, incl W i ≫ f = incl W i ≫ f' := fun i => by
      rw [← bundle_map_apply, ← bundle_map_apply, h]
    rw [← Category.id_comp f, ← Category.id_comp f', ← proj_incl_total W, Preadditive.sum_comp,
      Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h1 i]

/-- A family of linear maps on the fibres is the sum over the basis vectors of its values on them
times the coordinates. -/
theorem sum_comp_proj {W W' : VecG k ω} (φ : ∀ x, (single k ω x ⟶ W) →ₗ[k] (single k ω x ⟶ W'))
    {x : G} (w : single k ω x ⟶ W) :
    ∑ i, w ≫ proj W i ≫ φ (W.deg i) (incl W i) = φ x w := by
  have h : ∀ i, w ≫ proj W i ≫ φ (W.deg i) (incl W i) = φ x (w ≫ proj W i ≫ incl W i) := by
    intro i
    by_cases hx : x = W.deg i
    · subst hx
      have h1 := single_hom_eq_smul_id (w ≫ proj W i)
      rw [← Category.assoc, ← Category.assoc, h1, Linear.smul_comp, Linear.smul_comp,
        Category.id_comp, Category.id_comp, map_smul]
    · rw [← Category.assoc, ← Category.assoc, single_hom_eq_zero hx (w ≫ proj W i),
        Limits.zero_comp, Limits.zero_comp, map_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, ← map_sum, ← Preadditive.comp_sum, proj_incl_total,
    Category.comp_id]

instance : (bundle k ω).Full where
  map_surjective {W W'} φ := by
    refine ⟨∑ i, proj W i ≫ (φ (W.deg i)).hom.hom (incl W i), ?_⟩
    funext x
    apply FGModuleCat.hom_ext
    ext w
    exact (Preadditive.comp_sum _ _ _).trans (sum_comp_proj (fun x => (φ x).hom.hom) w)

/-- The coordinates of a vector of the fibre at `x`, one for each basis vector of degree `x`. -/
noncomputable def coord (W : VecG k ω) (x : G) :
    (single k ω x ⟶ W) ≃ₗ[k] ({i : W.ι // W.deg i = x} → k) where
  toFun w i := mat w PUnit.unit i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ofMat (Matrix.of fun _ i =>
    open Classical in if h : W.deg i = x then c ⟨i, h⟩ else 0) fun _ _ h => dif_neg (Ne.symm h)
  left_inv w := by
    apply hom_ext
    rintro ⟨⟩ i
    by_cases h : W.deg i = x
    · exact dif_pos h
    · exact (dif_neg h).trans (mat_eq_zero w (Ne.symm h)).symm
  right_inv c := funext fun i => dif_pos i.2

/-- The dimension of the fibre at `x` is the number of basis vectors of degree `x`. -/
theorem finrank_fibre (W : VecG k ω) (x : G) :
    finrank k (single k ω x ⟶ W) = Nat.card {i : W.ι // W.deg i = x} := by
  classical
  rw [(coord W x).finrank_eq, finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end Bundle

section Equivalence

variable {k : Type u} [Field k] {G : Type} [Group G] [Finite G] {ω : mulCocycles₃ G kˣ}

instance : (bundle k ω).EssSurj where
  mem_essImage V := by
    classical
    have := Fintype.ofFinite G
    have := fun X Y : VecG k ω => finite_hom X Y
    refine ⟨Obj.of k ω (Σ x : G, Fin (finrank k (V x))) Sigma.fst,
      ⟨Pi.isoMk fun x => (LinearEquiv.ofFinrankEq _ (V x) ?_).toFGModuleCatIso⟩⟩
    rw [finrank_fibre, Nat.card_congr (Equiv.sigmaSubtype (β := fun x => Fin (finrank k (V x))) x),
      Nat.card_fin]

/-- For a finite group, `Vec_G^ω` is as a category the category of vector bundles over `G`. -/
theorem isEquivalence_bundle : (bundle k ω).IsEquivalence where

end Equivalence

section Product

variable {G : Type v} [Group G] (τ : HermitianLineCocycle G) (κ : τ.Frame)

/-- The tensor product of morphisms of `Vec_G^ω`, as a bilinear map. -/
noncomputable def tensorBilin {k : Type u} [Field k] {ω : mulCocycles₃ G kˣ}
    (X X' W W' : VecG k ω) : (X ⟶ W) →ₗ[k] (X' ⟶ W') →ₗ[k] (X ⊗ X' ⟶ W ⊗ W') :=
  LinearMap.mk₂ k (fun w w' => w ⊗ₘ w') (fun _ _ _ => MonoidalPreadditive.add_tensor _ _ _)
    (fun a w w' => by
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
        ← MonoidalCategory.tensorHom_def])
    (fun _ _ _ => MonoidalPreadditive.tensor_add _ _ _)
    (fun a w w' => by
      rw [MonoidalCategory.tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
        ← MonoidalCategory.tensorHom_def])

/-- The product of a vector of the line `K x x'` with vectors of the fibres at `x` and `x'`, for
`x * x' = y`. -/
noncomputable def mul (W W' : VecG ℂ (frameInv τ κ)) {x x' y : G} (h : x * x' = y) :
    τ.K x x' →ₗ[ℂ] (single ℂ (frameInv τ κ) x ⟶ W) →ₗ[ℂ] (single ℂ (frameInv τ κ) x' ⟶ W') →ₗ[ℂ]
      (single ℂ (frameInv τ κ) y ⟶ W ⊗ W') :=
  LinearMap.mk₂ ℂ (fun v w => Linear.leftComp ℂ (W ⊗ W')
      (eqToHom (congrArg (single ℂ (frameInv τ κ)) h.symm) ≫ frameLineHom τ κ x x' v) ∘ₗ
        tensorBilin _ _ W W' w)
    (fun v₁ v₂ w => by
      ext1 w'
      simp only [map_add, Preadditive.comp_add, Preadditive.add_comp, LinearMap.comp_apply,
        Linear.leftComp_apply, LinearMap.add_apply])
    (fun a v w => by
      ext1 w'
      simp only [map_smul, Linear.comp_smul, Linear.smul_comp, LinearMap.comp_apply,
        Linear.leftComp_apply, LinearMap.smul_apply])
    (fun v w₁ w₂ => by rw [map_add, LinearMap.comp_add])
    (fun a v w => by rw [map_smul, LinearMap.comp_smul])

variable {τ κ} in
/-- The product of `v`, `w` and `w'` is the morphism to `δ_x ⊗ δ_{x'}` that `v` is, followed by the
tensor product of `w` and `w'`. -/
theorem mul_apply {W W' : VecG ℂ (frameInv τ κ)} {x x' y : G} (h : x * x' = y) (v : τ.K x x')
    (w : single ℂ (frameInv τ κ) x ⟶ W) (w' : single ℂ (frameInv τ κ) x' ⟶ W') :
    mul τ κ W W' h v w w' = (eqToHom (congrArg (single ℂ (frameInv τ κ)) h.symm) ≫
      frameLineHom τ κ x x' v) ≫ (w ⊗ₘ w') := rfl

/-- The product is natural in the two objects. -/
theorem mul_comp {W W' V V' : VecG ℂ (frameInv τ κ)} (f : W ⟶ V) (f' : W' ⟶ V') {x x' y : G}
    (h : x * x' = y) (v : τ.K x x') (w : single ℂ (frameInv τ κ) x ⟶ W)
    (w' : single ℂ (frameInv τ κ) x' ⟶ W') :
    mul τ κ W W' h v w w' ≫ (f ⊗ₘ f') = mul τ κ V V' h v (w ≫ f) (w' ≫ f') := by
  rw [mul_apply, mul_apply, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- On vectors of norm one of the lines, the two ways to multiply vectors of three fibres differ by
the associator and the number `θ`. -/
theorem smul_mul_mul_comp_associator (W W' W'' : VecG ℂ (frameInv τ κ)) (x y z : G)
    (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y) (hb : ‖b‖ = 1)
    (hd : ‖d‖ = 1) (w : single ℂ (frameInv τ κ) x ⟶ W) (w' : single ℂ (frameInv τ κ) y ⟶ W')
    (w'' : single ℂ (frameInv τ κ) z ⟶ W'') :
    τ.θ x y z a b c d • (mul τ κ (W ⊗ W') W'' rfl b (mul τ κ W W' rfl d w w') w'' ≫
        (α_ W W' W'').hom) =
      mul τ κ W (W' ⊗ W'') (mul_assoc x y z).symm c w (mul τ κ W' W'' rfl a w' w'') := by
  have h1 : mul τ κ (W ⊗ W') W'' rfl b (mul τ κ W W' rfl d w w') w'' ≫ (α_ W W' W'').hom =
      (frameLineHom τ κ (x * y) z b ≫ frameLineHom τ κ x y d ▷ single ℂ (frameInv τ κ) z ≫
        (α_ (single ℂ (frameInv τ κ) x) (single ℂ (frameInv τ κ) y)
          (single ℂ (frameInv τ κ) z)).hom) ≫ (w ⊗ₘ (w' ⊗ₘ w'')) := by
    rw [mul_apply, mul_apply, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp]
    simp only [Category.assoc]
    rw [← MonoidalCategory.associator_naturality, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [h1, ← Linear.smul_comp, frameLineHom_assoc τ κ x y z a b c d hb hd, mul_apply, mul_apply,
    eqToHom_refl, Category.id_comp]
  simp only [Category.assoc]
  congr 2
  rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
    Category.id_comp]

/-- The map from the direct sum of the spaces `K x x' ⊗ W_x ⊗ W'_{x'}` over the pairs with
`x * x' = y` to the fibre of `W ⊗ W'` at `y`. -/
noncomputable def sumMul (W W' : VecG ℂ (frameInv τ κ)) (y : G) :
    (⨁ p : {p : G × G // p.1 * p.2 = y}, τ.K p.1.1 p.1.2 ⊗[ℂ]
      (single ℂ (frameInv τ κ) p.1.1 ⟶ W) ⊗[ℂ] (single ℂ (frameInv τ κ) p.1.2 ⟶ W')) →ₗ[ℂ]
        (single ℂ (frameInv τ κ) y ⟶ W ⊗ W') :=
  open Classical in DirectSum.toModule ℂ _ _ fun p =>
    TensorProduct.lift (TensorProduct.lift (mul τ κ W W' p.2))

/-- The product of a vector of the frame with the basis vectors `i` and `i'` is the basis vector
`(i, i')`. -/
theorem mat_mul_incl (W W' : VecG ℂ (frameInv τ κ)) (i : W.ι) (i' : W'.ι) {y : G}
    (h : W.deg i * W'.deg i' = y) (u : PUnit) (q : W.ι × W'.ι) :
    mat (mul τ κ W W' h (κ.1 _ _) (incl W i) (incl W' i')) u q = if (i, i') = q then 1 else 0 := by
  have h1 : frameLineHom τ κ _ _ (κ.1 (W.deg i) (W'.deg i')) = fusionHom _ _ := by
    rw [frameLineHom_apply, (LinearEquiv.symm_apply_eq _).2
      ((frameLine_apply τ κ _ _ 1).trans (one_smul _ _)).symm, one_smul]
  have h2 : Subsingleton (single ℂ (frameInv τ κ) (W.deg i) ⊗
      single ℂ (frameInv τ κ) (W'.deg i')).ι := inferInstanceAs (Subsingleton (PUnit × PUnit))
  rw [mul_apply, h1, mat_comp_apply_of_subsingleton h2 _ _ _ (PUnit.unit, PUnit.unit),
    mat_eqToHom_single_comp h.symm, mat_fusionHom, one_mul, mat_tensorHom, mat_incl, mat_incl]
  simp only [Prod.ext_iff, ite_and, mul_ite, mul_one, mul_zero]
  split_ifs <;> rfl

/-- Every vector of the fibre of `W ⊗ W'` at `y` is a sum of products. -/
theorem sumMul_surjective (W W' : VecG ℂ (frameInv τ κ)) (y : G) :
    Function.Surjective (sumMul τ κ W W' y) := by
  classical
  intro f
  rw [← LinearMap.mem_range]
  have h1 : f = ∑ q : {q : W.ι × W'.ι // W.deg q.1 * W'.deg q.2 = y},
      mat f PUnit.unit q.1 •
        mul τ κ W W' q.2 (κ.1 _ _) (incl W q.1.1) (incl W' q.1.2) := by
    apply hom_ext
    rintro ⟨⟩ q
    rw [mat_sum_apply]
    simp only [mat_smul_apply, mat_mul_incl]
    by_cases hq : W.deg q.1 * W'.deg q.2 = y
    · rw [Fintype.sum_eq_single ⟨q, hq⟩ fun q' hq' => by
        rw [if_neg fun h => hq' (Subtype.ext h), mul_zero]]
      exact (mul_one _).symm.trans (congrArg _ (if_pos rfl).symm)
    · rw [Finset.sum_eq_zero fun q' _ => by
        rw [if_neg fun h : q'.1 = q => hq (h ▸ q'.2), mul_zero]]
      exact mat_eq_zero f (Ne.symm hq)
  rw [h1]
  refine Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ ?_
  refine ⟨DirectSum.lof ℂ _ _ ⟨(W.deg q.1.1, W'.deg q.1.2), q.2⟩
    (κ.1 _ _ ⊗ₜ incl W q.1.1 ⊗ₜ incl W' q.1.2), ?_⟩
  rw [sumMul, DirectSum.toModule_lof]
  rfl

/-- The pairs of basis vectors whose degrees have the product `y`, sorted by their degrees. -/
def pairEquiv {ι ι' : Type} (d : ι → G) (d' : ι' → G) (y : G) :
    {q : ι × ι' // d q.1 * d' q.2 = y} ≃
      Σ p : {p : G × G // p.1 * p.2 = y}, {i // d i = p.1.1} × {i // d' i = p.1.2} where
  toFun q := ⟨⟨(d q.1.1, d' q.1.2), q.2⟩, ⟨q.1.1, rfl⟩, ⟨q.1.2, rfl⟩⟩
  invFun r := ⟨(r.2.1.1, r.2.2.1), by rw [r.2.1.2, r.2.2.2, r.1.2]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨x, x'⟩, h⟩, ⟨i, hi⟩, ⟨i', hi'⟩⟩
    obtain rfl : d i = x := hi
    obtain rfl : d' i' = x' := hi'
    rfl

/-- The fibre of `W ⊗ W'` at `y` is the direct sum of the spaces `K x x' ⊗ W_x ⊗ W'_{x'}` over
the pairs with `x * x' = y`. -/
theorem sumMul_bijective [Finite G] (W W' : VecG ℂ (frameInv τ κ)) (y : G) :
    Function.Bijective (sumMul τ κ W W' y) := by
  classical
  have := Fintype.ofFinite G
  have := fun X Y : VecG ℂ (frameInv τ κ) => finite_hom X Y
  have := fun x x' => Module.finite_of_finrank_eq_succ (τ.finrank_eq_one x x')
  have h : finrank ℂ (⨁ p : {p : G × G // p.1 * p.2 = y}, τ.K p.1.1 p.1.2 ⊗[ℂ]
      (single ℂ (frameInv τ κ) p.1.1 ⟶ W) ⊗[ℂ] (single ℂ (frameInv τ κ) p.1.2 ⟶ W')) =
        finrank ℂ (single ℂ (frameInv τ κ) y ⟶ W ⊗ W') := by
    rw [Module.finrank_directSum, finrank_fibre]
    simp only [Module.finrank_tensorProduct, τ.finrank_eq_one, one_mul, finrank_fibre]
    refine Eq.trans ?_ (Nat.card_congr (pairEquiv W.deg W'.deg y)).symm
    rw [Nat.card_sigma]
    exact Finset.sum_congr rfl fun p _ => (Nat.card_prod _ _).symm
  exact OrzechProperty.bijective_of_surjective_of_finrank_le _ (sumMul_surjective τ κ W W' y) h.le

end Product

section Main

variable {G : Type} [Group G] (τ : HermitianLineCocycle G)

/-- The fibre at `y` of the twisted convolution of two complex vector bundles over `G`: the direct
sum of the spaces `K x x' ⊗ V_x ⊗ V'_{x'}` over the pairs with `x * x' = y`. -/
abbrev Convolution (V V' : G → FGModuleCat.{0} ℂ) (y : G) : Type :=
  ⨁ p : {p : G × G // p.1 * p.2 = y}, τ.K p.1.1 p.1.2 ⊗[ℂ] V p.1.1 ⊗[ℂ] V' p.1.2

variable {τ} in
/-- The vector `v ⊗ w ⊗ w'` of the summand `K x x' ⊗ V_x ⊗ V'_{x'}` of the twisted convolution. -/
noncomputable def Convolution.of {V V' : G → FGModuleCat.{0} ℂ} {x x' y : G} (h : x * x' = y)
    (v : τ.K x x') (w : V x) (w' : V' x') : Convolution τ V V' y :=
  open Classical in
  DirectSum.lof ℂ _ (fun p : {p : G × G // p.1 * p.2 = y} =>
    τ.K p.1.1 p.1.2 ⊗[ℂ] V p.1.1 ⊗[ℂ] V' p.1.2) ⟨(x, x'), h⟩ (v ⊗ₜ w ⊗ₜ w')

variable [Finite G]

/-- The fibre of `W ⊗ W'` at `y` is the one of the twisted convolution of the bundles of `W` and
`W'`. -/
noncomputable def convolutionEquiv (κ : τ.Frame) (W W' : VecG ℂ (frameInv τ κ)) (y : G) :
    Convolution τ ((bundle ℂ (frameInv τ κ)).obj W) ((bundle ℂ (frameInv τ κ)).obj W') y ≃ₗ[ℂ]
      (bundle ℂ (frameInv τ κ)).obj (W ⊗ W') y :=
  LinearEquiv.ofBijective (sumMul τ κ W W' y) (sumMul_bijective τ κ W W' y)

/-- On the vector `v ⊗ w ⊗ w'` the map `convolutionEquiv` is the product. -/
theorem convolutionEquiv_of (κ : τ.Frame) (W W' : VecG ℂ (frameInv τ κ)) {x x' y : G}
    (h : x * x' = y) (v : τ.K x x') (w : (bundle ℂ (frameInv τ κ)).obj W x)
    (w' : (bundle ℂ (frameInv τ κ)).obj W' x') :
    convolutionEquiv τ κ W W' y (Convolution.of h v w w') = mul τ κ W W' h v w w' := by
  classical
  exact DirectSum.toModule_lof _ _ _

/-- The isomorphisms from the twisted convolution are natural in the two objects. -/
theorem map_convolutionEquiv (κ : τ.Frame) {W W' V V' : VecG ℂ (frameInv τ κ)} (f : W ⟶ V)
    (f' : W' ⟶ V') {x x' y : G} (h : x * x' = y) (v : τ.K x x')
    (w : (bundle ℂ (frameInv τ κ)).obj W x) (w' : (bundle ℂ (frameInv τ κ)).obj W' x') :
    (bundle ℂ (frameInv τ κ)).map (f ⊗ₘ f') y (convolutionEquiv τ κ W W' y (.of h v w w')) =
      convolutionEquiv τ κ V V' y (.of h v ((bundle ℂ (frameInv τ κ)).map f x w)
        ((bundle ℂ (frameInv τ κ)).map f' x' w')) := by
  rw [convolutionEquiv_of, convolutionEquiv_of]
  exact mul_comp τ κ f f' h v w w'

/-- On vectors of norm one of the lines, the associativity constraint of the twisted convolution is
the one that `θ` gives. -/
theorem smul_map_associator (κ : τ.Frame) (W W' W'' : VecG ℂ (frameInv τ κ)) (x y z : G)
    (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y)
    (w : (bundle ℂ (frameInv τ κ)).obj W x) (w' : (bundle ℂ (frameInv τ κ)).obj W' y)
    (w'' : (bundle ℂ (frameInv τ κ)).obj W'' z) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    τ.θ x y z a b c d • (bundle ℂ (frameInv τ κ)).map (α_ W W' W'').hom (x * y * z)
        (convolutionEquiv τ κ (W ⊗ W') W'' _
          (.of rfl b (convolutionEquiv τ κ W W' _ (.of rfl d w w')) w'')) =
      convolutionEquiv τ κ W (W' ⊗ W'') _
        (.of (mul_assoc x y z).symm c w (convolutionEquiv τ κ W' W'' _ (.of rfl a w' w''))) := by
  rw [convolutionEquiv_of, convolutionEquiv_of, convolutionEquiv_of, convolutionEquiv_of]
  exact smul_mul_mul_comp_associator τ κ W W' W'' x y z a b c d hb hd w w' w''

/-- The twisted group category is the category of complex vector bundles over `G` with the twisted
convolution product. There are an equivalence `F` from the twisted group category to the families
of finite-dimensional complex vector spaces indexed by `G`, linear on morphisms, and linear
isomorphisms `e` from the twisted convolution of `F W` and `F W'` to `F (W ⊗ W')`, natural in `W`
and `W'`; and for vectors `a`, `b`, `c`, `d` of norm one of the lines, the two ways to multiply
vectors `w`, `w'`, `w''` of three fibres, through `b` and `d` and through `c` and `a`, differ by
the associativity constraint and the number `θ x y z a b c d`. -/
theorem exists_equivalence_bundles :
    ∃ (F : (twistedGroupCategory τ).carrier ⥤ (G → FGModuleCat.{0} ℂ))
      (e : ∀ (W W' : (twistedGroupCategory τ).carrier) (y : G),
        Convolution τ (F.obj W) (F.obj W') y ≃ₗ[ℂ] F.obj (W ⊗ W') y),
      F.IsEquivalence ∧
      (∀ (W W' : (twistedGroupCategory τ).carrier) (f f' : W ⟶ W') (a : ℂ) (x : G) (w : F.obj W x),
        F.map (a • f + f') x w = a • F.map f x w + F.map f' x w) ∧
      (∀ (W W' V V' : (twistedGroupCategory τ).carrier) (f : W ⟶ V) (f' : W' ⟶ V') (x x' y : G)
        (h : x * x' = y) (v : τ.K x x') (w : F.obj W x) (w' : F.obj W' x'),
        F.map (f ⊗ₘ f') y (e W W' y (.of h v w w')) =
          e V V' y (.of h v (F.map f x w) (F.map f' x' w'))) ∧
      ∀ (W W' W'' : (twistedGroupCategory τ).carrier) (x y z : G) (a : τ.K y z) (b : τ.K (x * y) z)
        (c : τ.K x (y * z)) (d : τ.K x y) (w : F.obj W x) (w' : F.obj W' y) (w'' : F.obj W'' z),
        ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ = 1 →
        τ.θ x y z a b c d • F.map (α_ W W' W'').hom (x * y * z)
            (e (W ⊗ W') W'' _ (.of rfl b (e W W' _ (.of rfl d w w')) w'')) =
          e W (W' ⊗ W'') _ (.of (mul_assoc x y z).symm c w (e W' W'' _ (.of rfl a w' w''))) := by
  let κ : τ.Frame := Classical.choice τ.nonempty_frame
  exact ⟨bundle ℂ (frameInv τ κ), convolutionEquiv τ κ, isEquivalence_bundle,
    fun W W' f f' a x w => bundle_map_smul_add a f f' x w,
    fun W W' V V' f f' x x' y h v w w' => map_convolutionEquiv τ κ f f' h v w w',
    fun W W' W'' x y z a b c d w w' w'' _ hb _ hd =>
      smul_map_associator τ κ W W' W'' x y z a b c d w w' w'' hb hd⟩

end Main

end Checks.TwistedConvolution
