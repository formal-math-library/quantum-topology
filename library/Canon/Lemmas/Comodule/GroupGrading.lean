/-
Comodules graded through a map of the coalgebra to a group algebra.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.FunctionalAction
import Canon.Lemmas.Comodule.Retract
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# Degrees of comodules with respect to a map to a group algebra

Let `p : A → k[Γ]` be a linear map from a coalgebra to the group algebra of a finite group. A
comodule `M` over `A` is homogeneous of degree `a : Γ` when `(id ⊗ p) (coact m) = m ⊗ a` for all
`m`. Composing `p` with the coefficient of `a` gives a functional `degreeFunctional p a` on `A`,
which acts on every comodule (`FDComod.act`); when `p` is a map of coalgebras these actions are
orthogonal idempotents with sum the identity, and when `p` is cocentral they are comodule maps.
Their images decompose every comodule into homogeneous ones.
-/

open scoped TensorProduct

open CategoryTheory

universe u v w

namespace FDComod

variable {k : Type u} [Field k] {Γ : Type w}

section Coefficient

/-- The coefficient of `a`, as a linear functional on the group algebra. -/
noncomputable def coeffFunctional (k : Type u) [Field k] {Γ : Type w} (a : Γ) :
    MonoidAlgebra k Γ →ₗ[k] k :=
  Finsupp.lapply a ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

theorem coeffFunctional_apply (a : Γ) (x : MonoidAlgebra k Γ) :
    coeffFunctional k a x = x.coeff a := rfl

theorem coeffFunctional_single [DecidableEq Γ] (a b : Γ) (c : k) :
    coeffFunctional k a (MonoidAlgebra.single b c) = if b = a then c else 0 := by
  rw [coeffFunctional_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem sum_single_coeff [Fintype Γ] (x : MonoidAlgebra k Γ) :
    ∑ a, MonoidAlgebra.single a (x.coeff a) = x := by
  classical
  apply MonoidAlgebra.ext
  ext b
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Every element of `M ⊗ k[Γ]` is the sum over `a : Γ` of its coefficient at `a` tensored
with `a`. -/
theorem sum_coeff_tmul_single [Fintype Γ] {M : Type*} [AddCommGroup M] [Module k M]
    (t : M ⊗[k] MonoidAlgebra k Γ) :
    ∑ a, TensorProduct.rid k M ((coeffFunctional k a).lTensor M t) ⊗ₜ[k]
      MonoidAlgebra.single a (1 : k) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m x =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, coeffFunctional_apply,
      TensorProduct.smul_tmul, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [← TensorProduct.tmul_sum, sum_single_coeff]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

end Coefficient

section Degree

variable {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  (p : A →ₗ[k] MonoidAlgebra k Γ)

/-- The functional on `A` that takes the coefficient of `a` after the map `p : A → k[Γ]`. -/
noncomputable def degreeFunctional (a : Γ) : A →ₗ[k] k :=
  coeffFunctional k a ∘ₗ p

/-- A comodule `M` over `A` is homogeneous of degree `a : Γ` with respect to `p : A → k[Γ]`
when the coaction followed by `p` on the second factor is `m ↦ m ⊗ a`. -/
def HasDegree (a : Γ) (M : FDComod k A) : Prop :=
  ∀ m : M, p.lTensor M (M.coact m) = m ⊗ₜ[k] MonoidAlgebra.single a (1 : k)

variable {p}

theorem lTensor_coact_eq_sum [Fintype Γ] (M : FDComod k A) (m : M) :
    p.lTensor M (M.coact m) =
      ∑ a, act (degreeFunctional p a) M m ⊗ₜ[k] MonoidAlgebra.single a (1 : k) := by
  rw [← sum_coeff_tmul_single (p.lTensor M (M.coact m))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [act_apply, degreeFunctional, LinearMap.lTensor_comp_apply]

theorem HasDegree.act_eq [DecidableEq Γ] {a : Γ} {M : FDComod k A} (h : HasDegree p a M)
    (b : Γ) (m : M) : act (degreeFunctional p b) M m = if a = b then m else 0 := by
  rw [act_apply, degreeFunctional, LinearMap.lTensor_comp_apply, h m, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul, coeffFunctional_single]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

theorem hasDegree_of_act_eq [Fintype Γ] [DecidableEq Γ] {a : Γ} {M : FDComod k A}
    (h : ∀ (b : Γ) (m : M), act (degreeFunctional p b) M m = if a = b then m else 0) :
    HasDegree p a M := by
  intro m
  rw [lTensor_coact_eq_sum, Finset.sum_eq_single a]
  · rw [h a m, if_pos rfl]
  · intro b _ hb
    rw [h b m, if_neg (Ne.symm hb), TensorProduct.zero_tmul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- A comodule map out of a homogeneous comodule of degree `a` takes values in vectors on which
the coaction followed by `p` is `m ↦ m ⊗ a`. -/
theorem HasDegree.lTensor_coact_hom {a : Γ} {N M : FDComod k A} (h : HasDegree p a N)
    (f : N ⟶ M) (y : N) :
    p.lTensor M (M.coact (Hom.toLinearMap f y)) =
      Hom.toLinearMap f y ⊗ₜ[k] MonoidAlgebra.single a (1 : k) := by
  rw [Hom.comm_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h y, LinearMap.rTensor_tmul]

/-- There is no non-zero comodule map between homogeneous comodules of different degrees. -/
theorem HasDegree.hom_eq_zero [DecidableEq Γ] {a b : Γ} (hab : a ≠ b) {M N : FDComod k A}
    (hM : HasDegree p a M) (hN : HasDegree p b N) (f : M ⟶ N) : f = 0 := by
  apply hom_ext
  ext m
  have h1 := hM.lTensor_coact_hom f m
  rw [hN (Hom.toLinearMap f m)] at h1
  have h2 := congrArg (fun t => TensorProduct.rid k N ((coeffFunctional k b).lTensor N t)) h1
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, coeffFunctional_single, if_true,
    if_neg hab, one_smul, zero_smul] at h2
  rw [h2]
  rfl

/-- A retract of a comodule, through comodule maps, is homogeneous of degree `a` when the
coaction followed by `p` is `m ↦ m ⊗ a` on the image of the retract. -/
theorem hasDegree_of_retract {a : Γ} {Y M : FDComod k A} (i : Y ⟶ M) (r : M ⟶ Y)
    (hir : i ≫ r = 𝟙 Y)
    (h : ∀ y : Y, p.lTensor M (M.coact (Hom.toLinearMap i y)) =
      Hom.toLinearMap i y ⊗ₜ[k] MonoidAlgebra.single a (1 : k)) :
    HasDegree p a Y := by
  intro y
  have hy : Hom.toLinearMap r (Hom.toLinearMap i y) = y :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap hir) y
  conv_lhs => rw [← hy, Hom.comm_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, h y, LinearMap.rTensor_tmul, hy]

variable (p)

/-- Convolution of the functionals of degrees `a` and `b` on the group algebra. -/
theorem mul_map_coeffFunctional_comul [DecidableEq Γ] (a b : Γ) :
    LinearMap.mul' k k ∘ₗ TensorProduct.map (coeffFunctional k a) (coeffFunctional k b) ∘ₗ
        Coalgebra.comul =
      if a = b then coeffFunctional k a else 0 := by
  apply MonoidAlgebra.lhom_ext'
  intro x
  ext
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, MonoidAlgebra.comul_single,
    CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
    coeffFunctional_single]
  by_cases hab : a = b
  · subst hab
    simp only [if_true, coeffFunctional_single]
    split_ifs <;> simp
  · simp only [if_neg hab, LinearMap.zero_apply]
    by_cases hxa : x = a
    · subst hxa
      simp [hab]
    · simp [hxa]

/-- The coefficient functionals on the group algebra add up to the counit. -/
theorem sum_coeffFunctional [Fintype Γ] :
    ∑ a, coeffFunctional k a = (Coalgebra.counit : MonoidAlgebra k Γ →ₗ[k] k) := by
  classical
  apply MonoidAlgebra.lhom_ext'
  intro x
  ext
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, LinearMap.sum_apply,
    coeffFunctional_single, MonoidAlgebra.counit_single, CommSemiring.counit_apply,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {p}

theorem mul_map_degreeFunctional_comul [DecidableEq Γ]
    (hΔ : TensorProduct.map p p ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ p) (a b : Γ) :
    LinearMap.mul' k k ∘ₗ TensorProduct.map (degreeFunctional p a) (degreeFunctional p b) ∘ₗ
        Coalgebra.comul =
      if a = b then degreeFunctional p a else 0 := by
  have h := mul_map_coeffFunctional_comul (k := k) a b
  calc LinearMap.mul' k k ∘ₗ TensorProduct.map (degreeFunctional p a) (degreeFunctional p b) ∘ₗ
        Coalgebra.comul
      = LinearMap.mul' k k ∘ₗ TensorProduct.map (coeffFunctional k a) (coeffFunctional k b) ∘ₗ
          (TensorProduct.map p p ∘ₗ Coalgebra.comul) := by
        rw [degreeFunctional, degreeFunctional, TensorProduct.map_comp]
        rfl
    _ = (LinearMap.mul' k k ∘ₗ TensorProduct.map (coeffFunctional k a) (coeffFunctional k b) ∘ₗ
          Coalgebra.comul) ∘ₗ p := by
        rw [hΔ]
        rfl
    _ = if a = b then degreeFunctional p a else 0 := by
        rw [h]
        split_ifs
        · rfl
        · rw [LinearMap.zero_comp]

theorem sum_degreeFunctional [Fintype Γ] (hε : Coalgebra.counit ∘ₗ p = Coalgebra.counit) :
    ∑ a, degreeFunctional p a = Coalgebra.counit := by
  ext x
  simp only [degreeFunctional, LinearMap.sum_apply, LinearMap.comp_apply]
  rw [← LinearMap.sum_apply, sum_coeffFunctional, ← LinearMap.comp_apply, hε]

theorem degreeFunctional_cocentral
    (hc : p.rTensor A ∘ₗ Coalgebra.comul =
      p.rTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul) (a : Γ) :
    (TensorProduct.rid k A).toLinearMap ∘ₗ (degreeFunctional p a).lTensor A ∘ₗ Coalgebra.comul =
      (TensorProduct.lid k A).toLinearMap ∘ₗ (degreeFunctional p a).rTensor A ∘ₗ
        Coalgebra.comul := by
  have h1 : ∀ φ : A →ₗ[k] k, (TensorProduct.lid k A).toLinearMap ∘ₗ φ.rTensor A ∘ₗ
      (TensorProduct.comm k A A).toLinearMap =
      (TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A := by
    intro φ
    apply TensorProduct.ext'
    intro x y
    simp
  calc (TensorProduct.rid k A).toLinearMap ∘ₗ (degreeFunctional p a).lTensor A ∘ₗ Coalgebra.comul
      = ((TensorProduct.lid k A).toLinearMap ∘ₗ (degreeFunctional p a).rTensor A ∘ₗ
          (TensorProduct.comm k A A).toLinearMap) ∘ₗ Coalgebra.comul := by
        rw [h1]
        rfl
    _ = (TensorProduct.lid k A).toLinearMap ∘ₗ (coeffFunctional k a).rTensor A ∘ₗ
          (p.rTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul) := by
        rw [degreeFunctional, LinearMap.rTensor_comp]
        rfl
    _ = (TensorProduct.lid k A).toLinearMap ∘ₗ (degreeFunctional p a).rTensor A ∘ₗ
          Coalgebra.comul := by
        rw [← hc, degreeFunctional, LinearMap.rTensor_comp]
        rfl

end Degree

section Projection

variable {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A] [DecidableEq Γ]
  {p : A →ₗ[k] MonoidAlgebra k Γ}
  (hΔ : TensorProduct.map p p ∘ₗ Coalgebra.comul = Coalgebra.comul ∘ₗ p)
  (hε : Coalgebra.counit ∘ₗ p = Coalgebra.counit)
  (hc : p.rTensor A ∘ₗ Coalgebra.comul =
    p.rTensor A ∘ₗ (TensorProduct.comm k A A).toLinearMap ∘ₗ Coalgebra.comul)

/-- The projection of a comodule onto its part of degree `a`, for a cocentral map `p` from the
coalgebra to a group algebra: the action of the functional `degreeFunctional p a`. -/
noncomputable def degreeProj (a : Γ) (M : FDComod k A) : M ⟶ M :=
  ⟨act (degreeFunctional p a) M, act_mem_homSubmodule _ (degreeFunctional_cocentral hc a) M⟩

omit [DecidableEq Γ] in
theorem toLinearMap_degreeProj (a : Γ) (M : FDComod k A) :
    Hom.toLinearMap (degreeProj hc a M) = act (degreeFunctional p a) M := rfl

include hΔ in
theorem degreeProj_comp_degreeProj (a b : Γ) (M : FDComod k A) :
    degreeProj hc a M ≫ degreeProj hc b M = if a = b then degreeProj hc a M else 0 := by
  apply hom_ext
  rw [toLinearMap_comp, toLinearMap_degreeProj, toLinearMap_degreeProj, act_comp_act,
    mul_map_degreeFunctional_comul hΔ b a]
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, toLinearMap_degreeProj]
  · rw [if_neg hab, if_neg (Ne.symm hab), act_zero]
    rfl

omit [DecidableEq Γ] in
include hε in
theorem sum_degreeProj [Fintype Γ] (M : FDComod k A) : ∑ a, degreeProj hc a M = 𝟙 M := by
  apply hom_ext
  rw [toLinearMap_sum]
  simp only [toLinearMap_degreeProj]
  rw [← act_sum, sum_degreeFunctional hε, act_counit]
  rfl

include hΔ in
/-- The image of the projection onto the part of degree `a` is homogeneous of degree `a`. -/
theorem hasDegree_image [Fintype Γ] (a : Γ) (M : FDComod k A)
    (he : degreeProj hc a M ≫ degreeProj hc a M = degreeProj hc a M) :
    HasDegree p a (image (degreeProj hc a M) he) := by
  have key : ∀ b, imageι (degreeProj hc a M) he ≫ degreeProj hc b M =
      if a = b then imageι (degreeProj hc a M) he else 0 := by
    intro b
    calc imageι (degreeProj hc a M) he ≫ degreeProj hc b M
        = imageι (degreeProj hc a M) he ≫ degreeProj hc a M ≫ degreeProj hc b M := by
          rw [← Category.assoc, imageι_comp]
      _ = if a = b then imageι (degreeProj hc a M) he else 0 := by
          rw [degreeProj_comp_degreeProj hΔ]
          split_ifs
          · rw [imageι_comp]
          · rw [Limits.comp_zero]
  refine hasDegree_of_retract (imageι (degreeProj hc a M) he) (imageπ (degreeProj hc a M) he)
    (imageι_π _ _) fun y => ?_
  rw [lTensor_coact_eq_sum, Finset.sum_eq_single a]
  · have h := congrArg (fun f => Hom.toLinearMap f y) (key a)
    simp only [if_true, toLinearMap_comp, toLinearMap_degreeProj, LinearMap.comp_apply] at h
    rw [h]
  · intro b _ hb
    have h := congrArg (fun f => Hom.toLinearMap f y) (key b)
    simp only [if_neg (Ne.symm hb), toLinearMap_comp, toLinearMap_degreeProj,
      LinearMap.comp_apply, toLinearMap_zero, LinearMap.zero_apply] at h
    rw [h, TensorProduct.zero_tmul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

include hΔ hε hc in
/-- Every comodule is a direct sum of homogeneous comodules, one for each degree. -/
theorem exists_decomposition_of_cocentral [Fintype Γ] (M : FDComod k A) :
    ∃ (n : ℕ) (g : Fin n → Γ) (Y : Fin n → FDComod k A) (b : Limits.Bicone Y),
      (∀ i, HasDegree p (g i) (Y i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  have he : ∀ a, degreeProj hc a M ≫ degreeProj hc a M = degreeProj hc a M := fun a => by
    rw [degreeProj_comp_degreeProj hΔ, if_pos rfl]
  let e : Fin (Fintype.card Γ) ≃ Γ := (Fintype.equivFin Γ).symm
  let b : Limits.Bicone fun i => image (degreeProj hc (e i) M) (he (e i)) :=
    { pt := M
      π := fun i => imageπ (degreeProj hc (e i) M) (he (e i))
      ι := fun i => imageι (degreeProj hc (e i) M) (he (e i))
      ι_π := by
        intro i j
        by_cases hij : i = j
        · subst hij
          rw [dif_pos rfl, imageι_π]
          rfl
        · rw [dif_neg hij]
          calc imageι (degreeProj hc (e i) M) (he (e i)) ≫
                imageπ (degreeProj hc (e j) M) (he (e j))
              = imageι (degreeProj hc (e i) M) (he (e i)) ≫
                  (degreeProj hc (e i) M ≫ degreeProj hc (e j) M) ≫
                    imageπ (degreeProj hc (e j) M) (he (e j)) := by
                rw [Category.assoc, comp_imageπ, ← Category.assoc, imageι_comp]
            _ = 0 := by
                rw [degreeProj_comp_degreeProj hΔ, if_neg fun h => hij (e.injective h),
                  Limits.zero_comp, Limits.comp_zero] }
  refine ⟨_, e, _, b, fun i => hasDegree_image hΔ hc (e i) M (he (e i)), ⟨?_⟩, ⟨Iso.refl M⟩⟩
  refine Limits.isBilimitOfTotal b ?_
  calc ∑ j, b.π j ≫ b.ι j = ∑ j, degreeProj hc (e j) M :=
        Finset.sum_congr rfl fun j _ => imageπ_ι _ _
    _ = ∑ a, degreeProj hc a M := Equiv.sum_comp e fun a => degreeProj hc a M
    _ = 𝟙 M := sum_degreeProj hε hc M

omit [DecidableEq Γ] in
/-- A direct sum of homogeneous comodules of degree `a` is homogeneous of degree `a`. -/
theorem HasDegree.of_isBilimit {a : Γ} {n : ℕ} {Y : Fin n → FDComod k A} (b : Limits.Bicone Y)
    (hb : b.IsBilimit) (h : ∀ i, HasDegree p a (Y i)) : HasDegree p a b.pt := by
  intro m
  have hm : m = ∑ i, Hom.toLinearMap (b.ι i) (Hom.toLinearMap (b.π i) m) := by
    have h1 := congrArg (fun f => Hom.toLinearMap f m) (Limits.IsBilimit.total hb)
    simp only [toLinearMap_sum, LinearMap.sum_apply, toLinearMap_comp, LinearMap.comp_apply,
      toLinearMap_id, LinearMap.id_apply] at h1
    exact h1.symm
  conv_lhs => rw [hm, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun i _ => (h i).lTensor_coact_hom (b.ι i) (Hom.toLinearMap (b.π i) m),
    ← TensorProduct.sum_tmul, ← hm]

end Projection

section Bialgebra

open MonoidalCategory

variable {A : Type v} [Semiring A] [Bialgebra k A] [Monoid Γ] (π : A →ₐ[k] MonoidAlgebra k Γ)

/-- The tensor product of homogeneous comodules of degrees `a` and `b` is homogeneous of degree
`a * b`, for an algebra map to the group algebra. -/
theorem HasDegree.tensor {a b : Γ} {M N : FDComod k A} (hM : HasDegree π.toLinearMap a M)
    (hN : HasDegree π.toLinearMap b N) : HasDegree π.toLinearMap (a * b) (M ⊗ N) := by
  intro t
  change π.toLinearMap.lTensor (M ⊗[k] N) (tensorCoact M N t) =
    t ⊗ₜ[k] MonoidAlgebra.single (a * b) (1 : k)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    have h := LinearMap.congr_fun (lTensor_comp_mulTensor (M := M) (N := N) π)
      (M.coact m ⊗ₜ[k] N.coact n)
    rw [tensorCoact_tmul]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul] at h
    rw [h, hM m, hN n, mulTensor_tmul, MonoidAlgebra.single_mul_single, mul_one]
  | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]

/-- The unit comodule is homogeneous of degree `1`. -/
theorem hasDegree_unit : HasDegree π.toLinearMap 1 (𝟙_ (FDComod k A)) := by
  intro c
  change π.toLinearMap.lTensor k ((unitObj k A).coact c) = c ⊗ₜ[k] MonoidAlgebra.single 1 (1 : k)
  rw [unitObj_coact_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, map_one,
    MonoidAlgebra.one_def]

end Bialgebra

end FDComod
