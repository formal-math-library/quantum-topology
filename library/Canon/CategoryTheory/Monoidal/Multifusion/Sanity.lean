import Canon.CategoryTheory.Monoidal.Multifusion
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Matrix.Basis
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Unramified.Finite

namespace Multifusion.Sanity

open Algebra TensorProduct Polynomial

variable (k : Type) [Field k]

/-- The ground field is multifusion (separability idempotent `1 ⊗ 1`). -/
theorem isMultifusion_self : IsMultifusion k k := by
  refine ⟨1, fun w => ?_, by rw [Algebra.TensorProduct.one_def, LinearMap.mul'_apply, mul_one]⟩
  rw [mul_one, one_mul, show w = w • (1 : k) by rw [smul_eq_mul, mul_one],
    TensorProduct.smul_tmul]

/-- `k × k` is multifusion, with separability idempotent `(1,0) ⊗ (1,0) + (0,1) ⊗ (0,1)`. -/
theorem isMultifusion_prod : IsMultifusion k (k × k) := by
  refine ⟨((1, 0) : k × k) ⊗ₜ ((1, 0) : k × k) + ((0, 1) : k × k) ⊗ₜ ((0, 1) : k × k),
    ?_, ?_⟩
  · rintro ⟨a, b⟩
    have h1 : ((a, 0) : k × k) = a • (1, 0) := by ext <;> simp
    have h2 : ((0, b) : k × k) = b • (0, 1) := by ext <;> simp
    simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      Prod.mk_mul_mk, mul_zero, zero_mul]
    rw [h1, h2, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  · simp only [map_add, LinearMap.mul'_apply, Prod.mk_mul_mk, mul_one, mul_zero,
      Prod.mk_add_mk, add_zero, zero_add]
    rfl

/-- Degenerate case: the zero algebra is multifusion (`e = 0 = 1`; the zero object is fully
dualizable). -/
theorem isMultifusion_punit : IsMultifusion k PUnit :=
  ⟨0, fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩

open Matrix in
/-- The matrix algebra `M₂(k)` is multifusion over every field, with separability idempotent
`Σ_j E_j0 ⊗ E_0j`. This pins the side of the centrality condition: the elements
`Σ_j E_aj ⊗ E_jb`, central for the other side (`e (w ⊗ 1) = (1 ⊗ w) e`), have product `2 E_ab`,
so for that variant `M₂(k)` is not separable in characteristic 2. -/
theorem isMultifusion_matrix : IsMultifusion k (Matrix (Fin 2) (Fin 2) k) := by
  refine ⟨∑ j : Fin 2, single j 0 (1 : k) ⊗ₜ[k] single 0 j (1 : k), fun a => ?_, ?_⟩
  · have hl : ∀ j : Fin 2, a * single j (0 : Fin 2) (1 : k) =
        ∑ p : Fin 2, a p j • single p (0 : Fin 2) (1 : k) := by
      intro j
      refine Matrix.ext fun i l => ?_
      fin_cases i <;> fin_cases l <;> fin_cases j <;>
        simp [single, Matrix.mul_apply, Fin.sum_univ_two]
    have hr : ∀ j : Fin 2, single (0 : Fin 2) j (1 : k) * a =
        ∑ q : Fin 2, a j q • single (0 : Fin 2) q (1 : k) := by
      intro j
      refine Matrix.ext fun i l => ?_
      fin_cases i <;> fin_cases l <;> fin_cases j <;>
        simp [single, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, hl, hr]
    simp only [add_tmul, tmul_add, smul_tmul', tmul_smul]
    abel
  · rw [Fin.sum_univ_two, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply,
      single_mul_single_same, single_mul_single_same, mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [single]

/-- The polynomial algebra `k[X]` is not multifusion (not separable). -/
theorem not_isMultifusion_polynomial : ¬ IsMultifusion k k[X] := by
  rintro ⟨e, he, he1⟩
  let L : k[X] ⊗[k] k[X] →ₗ[k] k[X] :=
    TensorProduct.lift ((LinearMap.lsmul k k[X]).compl₁₂ (Polynomial.leval (0 : k))
      LinearMap.id)
  have hL : ∀ x y : k[X], L (x ⊗ₜ y) = x.eval 0 • y := fun _ _ => rfl
  have key1 : ∀ t, L ((X ⊗ₜ[k] (1 : k[X])) * t) = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hL, Algebra.TensorProduct.tmul_mul_tmul]
    | add s t hs ht => rw [mul_add, map_add, hs, ht, add_zero]
  have key2 : ∀ t, L (t * ((1 : k[X]) ⊗ₜ[k] X)) = L t * X := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hL, Algebra.TensorProduct.tmul_mul_tmul]
    | add s t hs ht => rw [add_mul, map_add, map_add, hs, ht, add_mul]
  have key3 : ∀ t, (L t).eval 0 = (LinearMap.mul' k k[X] t).eval 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [hL, Polynomial.eval_smul]
    | add s t hs ht => rw [map_add, map_add, eval_add, eval_add, hs, ht]
  have h := congrArg L (he X)
  rw [key1, key2] at h
  have hLe : L e = 0 := by
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact h'
    · exact absurd h' X_ne_zero
  have h3 := key3 e
  rw [hLe, he1] at h3
  simp at h3

/-- The ground field is fusion. -/
theorem isFusion_self : IsFusion k k :=
  ⟨isMultifusion_self k, fun _ _ h => h, fun r => ⟨r, rfl⟩⟩

/-- A fusion algebra has no local ground-state degeneracy, its only idempotents
(projections in `Ω⁰A = A`) being `0` and `1`. -/
theorem IsFusion.eq_zero_or_one {A : Type} [Ring A] [Algebra k A] (h : IsFusion k A) {p : A}
    (hp : IsIdempotentElem p) : p = 0 ∨ p = 1 := by
  obtain ⟨r, rfl⟩ := h.2.2 p
  have hr : r * r = r := h.2.1 (by rw [map_mul]; exact hp)
  have : r * (r - 1) = 0 := by rw [mul_sub, hr, mul_one, sub_self]
  rcases mul_eq_zero.mp this with h0 | h1
  · left; rw [h0, map_zero]
  · right; rw [sub_eq_zero.mp h1, map_one]

/-- `k × k` is multifusion but not fusion (it has two local ground states). -/
theorem not_isFusion_prod : ¬ IsFusion k (k × k) := by
  rintro ⟨-, -, hs⟩
  obtain ⟨r, hr⟩ := hs (1, 0)
  have h1 := congrArg Prod.fst hr
  have h2 := congrArg Prod.snd hr
  simp at h1 h2
  simp [h1] at h2

/-- Degenerate case: the zero algebra is not fusion (`Ω⁰0 = 0 ≠ k`). -/
theorem not_isFusion_punit : ¬ IsFusion k PUnit := fun h =>
  zero_ne_one (h.2.1 (Subsingleton.elim _ _ : algebraMap k PUnit 0 = algebraMap k PUnit 1))

/-- Agreement with Mathlib: trivial centre is `Algebra.IsCentral` together with `A ≠ 0`. -/
theorem hasTrivialCenter_iff (A : Type) [Ring A] [Algebra k A] :
    HasTrivialCenter k A ↔ Algebra.IsCentral k A ∧ Nontrivial A := by
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨⟨fun z hz => ?_⟩, ⟨0, 1, fun h => zero_ne_one (hi ?_)⟩⟩
    · obtain ⟨r, hr⟩ := hs ⟨z, hz⟩
      exact Algebra.mem_bot.mpr ⟨r, congrArg Subtype.val hr⟩
    · rw [map_zero, map_one]
      exact Subtype.ext h
  · rintro ⟨hc, hn⟩
    refine ⟨fun r s h => (algebraMap k A).injective (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp (hc.out z.2)
    exact ⟨r, Subtype.ext hr⟩

/-- The matrix algebra `M₂(k)` has trivial centre (it is not fusion: trivial centre ≠ fusion). -/
theorem hasTrivialCenter_matrix : HasTrivialCenter k (Matrix (Fin 2) (Fin 2) k) :=
  (hasTrivialCenter_iff k _).mpr ⟨inferInstance, inferInstance⟩

/-- `k × k` does not have trivial centre: `(1, 0)` is central. -/
theorem not_hasTrivialCenter_prod : ¬ HasTrivialCenter k (k × k) := by
  rintro ⟨-, hs⟩
  obtain ⟨r, hr⟩ := hs ⟨(1, 0), Subalgebra.mem_center_iff.mpr fun b => mul_comm b _⟩
  have h := congrArg Subtype.val hr
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp at h1 h2
  simp [h1] at h2

/-- Degenerate case: the zero algebra does not have trivial centre. -/
theorem not_hasTrivialCenter_punit : ¬ HasTrivialCenter k PUnit := fun h =>
  zero_ne_one (h.1 (Subtype.ext (Subsingleton.elim _ _)))

/-- `k × k` is braided multifusion (and not fusion). -/
theorem isBraidedMultifusion_prod : IsBraidedMultifusion k (k × k) :=
  isMultifusion_prod k

/-- `k[X]` is not braided multifusion. -/
theorem not_isBraidedMultifusion_polynomial : ¬ IsBraidedMultifusion k k[X] :=
  not_isMultifusion_polynomial k

/-- Degenerate case: the zero algebra is braided multifusion. -/
theorem isBraidedMultifusion_punit : IsBraidedMultifusion k PUnit :=
  isMultifusion_punit k

/-- Agreement with Mathlib (one direction): a finite formally unramified (finite étale)
commutative `k`-algebra is braided multifusion. The separability idempotent is Mathlib's
`t ∈ B ⊗ B` of `Algebra.FormallyUnramified.iff_exists_tensorProduct`. -/
theorem isBraidedMultifusion_of_formallyUnramified (B : Type) [CommRing B] [Algebra k B]
    [Module.Finite k B] [Algebra.FormallyUnramified k B] : IsBraidedMultifusion k B := by
  obtain ⟨t, ht, ht1⟩ :=
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := k) (S := B)).mp inferInstance
  refine ⟨t, fun a => ?_, ht1⟩
  have h := ht a
  rw [sub_mul, sub_eq_zero] at h
  rw [← h, mul_comm]

/-- The ground field is nondegenerate: `Z⁽²⁾(k) = End_k(k) = k`. -/
theorem isNondegenerate_self : IsNondegenerate k k := by
  refine ⟨fun r s h => ?_, fun f => ⟨f 1, ?_⟩⟩
  · simpa [Module.algebraMap_end_apply] using LinearMap.congr_fun h 1
  · apply LinearMap.ext_ring
    simp [Module.algebraMap_end_apply]

/-- `k × k` is not nondegenerate: multiplication by `(1, 0)` is a braided-module endomorphism. -/
theorem not_isNondegenerate_prod : ¬ IsNondegenerate k (k × k) := by
  rintro ⟨-, hs⟩
  obtain ⟨r, hr⟩ := hs (LinearMap.mulLeft (k × k) ((1, 0) : k × k))
  have h := LinearMap.congr_fun hr 1
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp [Module.algebraMap_end_apply] at h1 h2
  simp [h1] at h2

/-- Degenerate case: the zero algebra is not nondegenerate. -/
theorem not_isNondegenerate_punit : ¬ IsNondegenerate k PUnit := fun h =>
  zero_ne_one (h.1 (LinearMap.ext fun _ => Subsingleton.elim _ _))

section Center

open CategoryTheory MonoidalCategory

/-- Test (`ΣB` has trivial centre ⇒ `B` is nondegenerate), at `n - 1 = 0`: there `ΣB` is
`ModuleCat B`, and its Drinfeld centre is Mathlib's `Center (ModuleCat B)`. If every endomorphism
of the unit of `Z(ΣB)` is a scalar from `k`, then `Z⁽²⁾(B) = k`. A `B`-linear endomorphism `φ` of
`B` reaches the centre through the monoidal functor `Center.ofBraided`. -/
theorem isNondegenerate_of_forall_center_tensorUnit (B : Type) [CommRing B] [Algebra k B]
    [Nontrivial B]
    (h : ∀ f : 𝟙_ (Center (ModuleCat.{0} B)) ⟶ 𝟙_ (Center (ModuleCat.{0} B)),
      ∃ r : k, ∀ x, f.f.hom x = algebraMap k B r • x) :
    IsNondegenerate k B := by
  refine ⟨fun r s hrs => ?_, fun φ => ?_⟩
  · have := LinearMap.congr_fun hrs 1
    simp only [Module.algebraMap_end_apply] at this
    exact (algebraMap k B).injective (by simpa [Algebra.algebraMap_eq_smul_one] using this)
  · obtain ⟨r, hr⟩ := h (Functor.LaxMonoidal.ε (Center.ofBraided (ModuleCat.{0} B)) ≫
      (Center.ofBraided (ModuleCat.{0} B)).map (ModuleCat.ofHom φ) ≫
      Functor.OplaxMonoidal.η (Center.ofBraided (ModuleCat.{0} B)))
    refine ⟨r, LinearMap.ext fun x => ?_⟩
    have hx : φ x = algebraMap k B r • x := hr x
    rw [Module.algebraMap_end_apply, hx, algebraMap_smul]

end Center

section Mueger

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit object is transparent. -/
theorem tensorUnit_mem_muegerCenter : muegerCenter C (𝟙_ C) := fun Y => by
  rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
  simp

/-- In a symmetric monoidal category every object is transparent. -/
theorem mem_muegerCenter_of_symmetric {D : Type} [Category D] [MonoidalCategory D]
    [SymmetricCategory D] (X : D) : muegerCenter D X :=
  fun Y => SymmetricCategory.symmetry X Y

/-- A transparent object `X` also satisfies `β_{X,Y} ∘ β_{Y,X} = 𝟙` for every `Y`. -/
theorem braiding_comp_of_mem_muegerCenter {X : C} (hX : muegerCenter C X) (Y : C) :
    (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := by
  rw [(Iso.hom_comp_eq_id _).mp (hX Y), Iso.inv_hom_id]

end Mueger

section EndTensorUnit

open CategoryTheory MonoidalCategory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Eckmann–Hilton: the endomorphisms of the unit object commute, so `End (𝟙_ C)` is
commutative (a braided monoidal 0-category). -/
theorem tensorUnit_comp_comm {C : Type*} [Category C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h1 : f ≫ g = (ρ_ (𝟙_ C)).inv ≫ (f ▷ 𝟙_ C) ≫ (𝟙_ C ◁ g) ≫ (λ_ (𝟙_ C)).hom := by
    rw [leftUnitor_naturality, unitors_equal, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc]
  rw [h1, ← whisker_exchange_assoc, ← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc,
    unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- In a multifusion category `End (𝟙_ C)` has no square-zero elements: cut down along
`𝟙 ≅ ⨁ Sᵢ`, a square-zero `f` gives square-zero endomorphisms of the simples `Sᵢ` (the
idempotents of the decomposition commute with `f`), which vanish by Schur's lemma. -/
theorem eq_zero_of_comp_self_tensorUnit {C : Type*} [Category C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [IsMultifusionCategory k C] (f : 𝟙_ C ⟶ 𝟙_ C) (hf : f ≫ f = 0) : f = 0 := by
  obtain ⟨n, S, hS, ⟨e⟩⟩ := IsMultifusionCategory.exists_iso_biproduct_simple (k := k) (𝟙_ C)
  let ι : ∀ i, S i ⟶ 𝟙_ C := fun i => biproduct.ι S i ≫ e.inv
  let π : ∀ i, 𝟙_ C ⟶ S i := fun i => e.hom ≫ biproduct.π S i
  have hιπ : ∀ i, ι i ≫ π i = 𝟙 _ := fun i => by simp [ι, π]
  have htot : ∑ i, π i ≫ ι i = 𝟙 _ := by
    have : ∑ i, π i ≫ ι i = e.hom ≫ (∑ i, biproduct.π S i ≫ biproduct.ι S i) ≫ e.inv := by
      simp only [ι, π, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    rw [this, biproduct.total, Category.id_comp, Iso.hom_inv_id]
  have hcomm : ∀ i, f ≫ π i ≫ ι i = π i ≫ ι i ≫ f := fun i => by
    simpa only [Category.assoc] using tensorUnit_comp_comm f (π i ≫ ι i)
  have hi : ∀ i, ι i ≫ f ≫ π i = 0 := fun i => by
    have := hS i
    by_contra h
    have := isIso_of_hom_simple h
    apply h
    have : (ι i ≫ f ≫ π i) ≫ (ι i ≫ f ≫ π i) = 0 := by
      calc _ = ι i ≫ (f ≫ π i ≫ ι i) ≫ f ≫ π i := by simp only [Category.assoc]
        _ = (ι i ≫ π i) ≫ ι i ≫ (f ≫ f) ≫ π i := by rw [hcomm]; simp only [Category.assoc]
        _ = 0 := by rw [hιπ, hf, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero]
    rw [← cancel_mono (ι i ≫ f ≫ π i), this, Limits.zero_comp]
  have hι : ∀ i, ι i ≫ f = 0 := fun i => by
    calc ι i ≫ f = ι i ≫ π i ≫ ι i ≫ f := by rw [← Category.assoc, hιπ, Category.id_comp]
      _ = (ι i ≫ f ≫ π i) ≫ ι i := by rw [← hcomm]; simp only [Category.assoc]
      _ = 0 := by rw [hi, Limits.zero_comp]
  rw [← Category.id_comp f, ← htot, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hι, Limits.comp_zero]

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal in
/-- Test (`ΩA` is braided multifusion, `n = 1`): for a multifusion category `C` over a field of
characteristic 0 (Canon's `IsMultifusionCategory`), `ΩC = End (𝟙_ C)` is multifusion. It is a
commutative `k`-algebra (`tensorUnit_comp_comm`), and for a commutative algebra
`IsBraidedMultifusion` unfolds to `IsMultifusion`, so this says `ΩC` is braided multifusion.
Proof: `End (𝟙_ C)` is finite-dimensional and reduced (`eq_zero_of_comp_self_tensorUnit`), hence
a finite product of finite field extensions of `k`, which are separable in characteristic 0, so
it is finite étale (`isBraidedMultifusion_of_formallyUnramified`). The hypothesis `CharZero k` is
the source's setting and is needed: over an imperfect `k`, `Vec_K` for an inseparable finite
extension `K / k` is multifusion over `k` with `End 𝟙 = K` not separable. -/
theorem isMultifusion_end_tensorUnit [CharZero k] {C : Type*} [Category.{0} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [IsMultifusionCategory k C] : IsMultifusion k (End (𝟙_ C)) := by
  let _ : CommRing (End (𝟙_ C)) :=
    { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := fun f g => tensorUnit_comp_comm g f }
  have : Module.Finite k (End (𝟙_ C)) :=
    IsMultifusionCategory.finiteDimensional_hom (𝟙_ C) (𝟙_ C)
  have : IsReduced (End (𝟙_ C)) := (isReduced_iff_pow_one_lt 2 one_lt_two).mpr <| by
    intro f hf
    rw [pow_two] at hf
    exact eq_zero_of_comp_self_tensorUnit k (C := C) (f : 𝟙_ C ⟶ 𝟙_ C) hf
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite k _
  have : Algebra.FormallyEtale k (End (𝟙_ C)) :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod k _).mpr ⟨_, inferInstance, _, _, _,
      (IsArtinianRing.equivPi (End (𝟙_ C))).restrictScalars k, fun _ => inferInstance⟩
  exact isBraidedMultifusion_of_formallyUnramified k (End (𝟙_ C))

end EndTensorUnit

section MuegerExclusion

open CategoryTheory MonoidalCategory

/-- A pointed braided category: objects are integers, `End(m) = ℚˣ` and there are no other
morphisms, `⊗` is addition on objects and multiplication on scalars, the associator and unitors
are trivial, and the braiding is `β_{m,n} = 2^{mn}`. It is not symmetric. -/
structure PointedInt where
  /-- The degree. -/
  deg : ℤ

namespace PointedInt

/-- A morphism `m ⟶ n` is a unit of `ℚ`, and exists only when `m = n`. -/
structure Hom (m n : PointedInt) where
  /-- Morphisms exist only between equal objects. -/
  eq : m = n
  /-- The scalar. -/
  u : ℚˣ

instance : Category PointedInt where
  Hom := Hom
  id m := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.u * g.u⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by simp [mul_assoc]

@[ext] lemma hom_ext {m n : PointedInt} {f g : m ⟶ n} (h : f.u = g.u) : f = g := by
  cases f; cases g; cases h; rfl

@[simp] lemma id_u (m : PointedInt) : (𝟙 m : m ⟶ m).u = 1 := rfl
@[simp] lemma comp_u {l m n : PointedInt} (f : l ⟶ m) (g : m ⟶ n) : (f ≫ g).u = f.u * g.u := rfl

/-- The isomorphism with scalar `1` between equal objects. -/
def isoOfEq {m n : PointedInt} (h : m = n) : m ≅ n where
  hom := ⟨h, 1⟩
  inv := ⟨h.symm, 1⟩
  hom_inv_id := hom_ext (mul_one _)
  inv_hom_id := hom_ext (mul_one _)

@[simp] lemma isoOfEq_hom_u {m n : PointedInt} (h : m = n) : (isoOfEq h).hom.u = 1 := rfl
@[simp] lemma isoOfEq_inv_u {m n : PointedInt} (h : m = n) : (isoOfEq h).inv.u = 1 := rfl

instance : MonoidalCategoryStruct PointedInt where
  tensorObj m n := ⟨m.deg + n.deg⟩
  whiskerLeft m _ _ f := ⟨by rw [f.eq], f.u⟩
  whiskerRight f n := ⟨by rw [f.eq], f.u⟩
  tensorHom f g := ⟨by rw [f.eq, g.eq], f.u * g.u⟩
  tensorUnit := ⟨0⟩
  associator l m n := isoOfEq (congrArg mk (add_assoc l.deg m.deg n.deg))
  leftUnitor m := isoOfEq (congrArg mk (zero_add m.deg))
  rightUnitor m := isoOfEq (congrArg mk (add_zero m.deg))

@[simp] lemma whiskerLeft_u (l : PointedInt) {m n : PointedInt} (f : m ⟶ n) :
    (l ◁ f).u = f.u := rfl
@[simp] lemma whiskerRight_u {m n : PointedInt} (f : m ⟶ n) (l : PointedInt) :
    (f ▷ l).u = f.u := rfl
@[simp] lemma tensorHom_u {m n m' n' : PointedInt} (f : m ⟶ n) (g : m' ⟶ n') :
    (f ⊗ₘ g).u = f.u * g.u := rfl
@[simp] lemma associator_hom_u (l m n : PointedInt) : (α_ l m n).hom.u = 1 := rfl
@[simp] lemma associator_inv_u (l m n : PointedInt) : (α_ l m n).inv.u = 1 := rfl
@[simp] lemma leftUnitor_hom_u (m : PointedInt) : (λ_ m).hom.u = 1 := rfl
@[simp] lemma leftUnitor_inv_u (m : PointedInt) : (λ_ m).inv.u = 1 := rfl
@[simp] lemma rightUnitor_hom_u (m : PointedInt) : (ρ_ m).hom.u = 1 := rfl
@[simp] lemma rightUnitor_inv_u (m : PointedInt) : (ρ_ m).inv.u = 1 := rfl
@[simp] lemma tensorObj_deg (m n : PointedInt) : (m ⊗ n).deg = m.deg + n.deg := rfl

instance : MonoidalCategory PointedInt where
  tensorHom_def _ _ := hom_ext (by simp)
  id_tensorHom_id _ _ := hom_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id _ _ := hom_ext rfl
  id_whiskerRight _ _ := hom_ext rfl
  associator_naturality _ _ _ := hom_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := hom_ext (by simp)
  rightUnitor_naturality _ := hom_ext (by simp)
  pentagon _ _ _ _ := hom_ext (by simp)
  triangle _ _ := hom_ext (by simp)

/-- The scalar `2 ∈ ℚˣ`. -/
def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- The braiding `β_{m,n} = 2^{mn}`. -/
def braiding (m n : PointedInt) : m ⊗ n ≅ n ⊗ m where
  hom := ⟨congrArg mk (add_comm m.deg n.deg), two ^ (m.deg * n.deg)⟩
  inv := ⟨congrArg mk (add_comm n.deg m.deg), (two ^ (m.deg * n.deg))⁻¹⟩
  hom_inv_id := hom_ext (mul_inv_cancel _)
  inv_hom_id := hom_ext (inv_mul_cancel _)

instance : BraidedCategory PointedInt where
  braiding := braiding
  braiding_naturality_right _ _ _ f := hom_ext (by
    obtain ⟨rfl, u⟩ := f; simp [braiding, mul_comm])
  braiding_naturality_left f _ := hom_ext (by
    obtain ⟨rfl, u⟩ := f; simp [braiding, mul_comm])
  hexagon_forward _ _ _ := hom_ext (by simp [braiding, mul_add, zpow_add])
  hexagon_reverse _ _ _ := hom_ext (by
    simp only [comp_u, whiskerLeft_u, whiskerRight_u, associator_inv_u, braiding, one_mul, mul_one,
      tensorObj_deg, ← zpow_add]
    ring_nf)

end PointedInt

/-- Test (the Müger centre can be proper): in the pointed braided category `PointedInt`,
`β_{1,1} ≫ β_{1,1} = 4 ≠ 1`, so the object `1` is not transparent. -/
theorem exists_not_mem_muegerCenter :
    ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : BraidedCategory C) (X : C),
      ¬ BraidedCategory.muegerCenter C X := by
  refine ⟨PointedInt, inferInstance, inferInstance, inferInstance, ⟨1⟩, fun h => ?_⟩
  have h1 := congrArg (fun f => ((f.u : ℚˣ) : ℚ)) (h ⟨1⟩)
  simp [BraidedCategory.braiding, PointedInt.braiding, PointedInt.two] at h1
  norm_num at h1

/-- Test (`Z⁽²⁾(B)` can be trivial): in `PointedInt` the Müger centre is exactly the unit, since
`β_{m,1} ≫ β_{1,m} = 4^m ≠ 1` for `m ≠ 0`. -/
theorem mem_muegerCenter_pointedInt_iff (X : PointedInt) :
    BraidedCategory.muegerCenter _ X ↔ X = 𝟙_ PointedInt := by
  constructor
  · intro h
    obtain ⟨m⟩ := X
    have h1 := congrArg (fun f => ((f.u : ℚˣ) : ℚ)) (h ⟨1⟩)
    simp [BraidedCategory.braiding, PointedInt.braiding, PointedInt.two] at h1
    have hm : m = 0 := by
      rcases lt_trichotomy m 0 with hm | hm | hm
      · have : (1 : ℚ) < 2 ^ (-m) * 2 ^ (-m) :=
          one_lt_mul_of_lt_of_le (one_lt_zpow₀ one_lt_two (by omega))
            (one_le_zpow₀ one_le_two (by omega))
        rw [zpow_neg, ← mul_inv, h1, inv_one] at this; exact absurd this (lt_irrefl _)
      · exact hm
      · have : (1 : ℚ) < 2 ^ m * 2 ^ m :=
          one_lt_mul_of_lt_of_le (one_lt_zpow₀ one_lt_two hm) (one_le_zpow₀ one_le_two hm.le)
        rw [h1] at this; exact absurd this (lt_irrefl _)
    subst hm; rfl
  · rintro rfl
    exact tensorUnit_mem_muegerCenter

end MuegerExclusion

section BraidedModule

/-- Agreement with Mathlib (`Module`, `IsCentralScalar`, `ModuleCat`), at
`n - 1 = 0`: an endomorphism of `id_B` in `Mor₂(Vec_k)` is a `B`-`B`-bimodule `M` on which the
actions through the left and through the right copy of `B` agree, `b • m = m • b`. For
`[Module B M] [Module Bᵐᵒᵖ M]` this condition is exactly Mathlib's `IsCentralScalar B M`.
Catalogue: qt-def-braided-b-module. -/
theorem isCentralScalar_iff_braidedModule (B M : Type) [CommRing B] [AddCommGroup M]
    [Module B M] [Module Bᵐᵒᵖ M] :
    IsCentralScalar B M ↔ ∀ (b : B) (m : M), MulOpposite.op b • m = b • m :=
  ⟨fun h => h.op_smul_eq_smul, fun h => ⟨h⟩⟩

/-- Agreement with Mathlib, the identification of braided `B`-modules with `ModuleCat B`: every
object of `ModuleCat B` carries a braided `B`-module structure (its right action is the left one
through `B ≃+* Bᵐᵒᵖ`), and this structure is unique. The unit `B` of `ModuleCat B` is `B` as a
braided `B`-module.
Catalogue: qt-def-braided-b-module. -/
theorem braidedModule_moduleCat (B : Type) [CommRing B] (M : ModuleCat.{0} B) :
    (∃ i : Module Bᵐᵒᵖ M, letI := i; IsCentralScalar B M) ∧
      ∀ i j : Module Bᵐᵒᵖ M, (letI := i; IsCentralScalar B M) →
        (letI := j; IsCentralScalar B M) → i = j := by
  refine ⟨⟨Module.compHom M (RingEquiv.toOpposite B).symm.toRingHom, ?_⟩, ?_⟩
  · let _ : Module Bᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite B).symm.toRingHom
    exact ⟨fun _ _ => rfl⟩
  intro i j hi hj
  exact Module.ext' i j fun r m =>
    (hi.1 (MulOpposite.unop r) m).trans (hj.1 (MulOpposite.unop r) m).symm

end BraidedModule

end Multifusion.Sanity
