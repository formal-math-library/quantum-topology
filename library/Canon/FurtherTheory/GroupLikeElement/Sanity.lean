import Canon.FurtherTheory.GroupLikeElement
import Canon.Lemmas.Associator.GroupLike
import Canon.Lemmas.FurtherTheory.GroupLikeElement
import Canon.Lemmas.StatementNotions.CompleteHopf.FreeGroup
import Canon.StatementNotions.CompleteHopfAlgebra.Sanity
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# Tests for group-like elements of complete Hopf algebras

* An element `x` with comultiplication `x ⊗ x` is group-like exactly if it is invertible, and over a
  field exactly if it is not zero.
* For the discrete filtration of a Hopf algebra these are Mathlib's group-like elements.  Among the
  polynomials in a primitive variable only `1` is group-like.
* The group-like elements form a group, in which the antipode gives the inverses, and isomorphisms
  preserve them.
* The elements of a group are group-like in the completed group algebra.  Sums of two group-like
  elements are not, and neither are primitive elements.
* For a free group the group-like elements are the exponentials of the Lie series.
-/

noncomputable section

open Group StatementNotions
open scoped TensorProduct

namespace FurtherTheory.GroupLikeElementSanity

section General

variable {k A A₂ : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A₂] [Algebra k A₂]
  {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}

/-- **Invertible elements.**  An element `x` is group-like exactly if it is invertible and its
comultiplication is `x ⊗ x`. -/
theorem isGroupLike_iff_isUnit (H : CompleteHopfAlgebra F F₂ l r Δ) (x : A) :
    IsGroupLike H x ↔ IsUnit x ∧ Δ x = l x * r x := by
  refine ⟨fun ⟨hε, hx⟩ => ⟨?_, hx⟩, fun ⟨hu, hx⟩ => ⟨?_, hx⟩⟩
  · obtain ⟨h1, h2⟩ := H.antipode_mul_self hx hε
    exact ⟨⟨x, H.antipode x, h2, h1⟩, rfl⟩
  · obtain ⟨u, rfl⟩ := hu
    have h := congrArg (· * (↑u⁻¹ : A)) (counit_smul_of_comul_eq H hx)
    simpa using congrArg H.counit h

/-- The element `1` is group-like. -/
theorem isGroupLike_one (H : CompleteHopfAlgebra F F₂ l r Δ) : IsGroupLike H 1 :=
  ⟨map_one _, by rw [map_one, map_one, map_one, mul_one]⟩

/-- Products of group-like elements are group-like. -/
theorem isGroupLike_mul {H : CompleteHopfAlgebra F F₂ l r Δ} {x y : A} (hx : IsGroupLike H x)
    (hy : IsGroupLike H y) : IsGroupLike H (x * y) := by
  refine ⟨by rw [map_mul, hx.1, hy.1, mul_one], ?_⟩
  rw [map_mul, hx.2, hy.2, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (r x),
    ← H.commute y x, mul_assoc]

/-- The antipode of a group-like element is group-like and inverse to it. -/
theorem isGroupLike_antipode {H : CompleteHopfAlgebra F F₂ l r Δ} {x : A} (hx : IsGroupLike H x) :
    IsGroupLike H (H.antipode x) ∧ H.antipode x * x = 1 ∧ x * H.antipode x = 1 := by
  obtain ⟨h1, h2⟩ := H.antipode_mul_self hx.2 hx.1
  refine ⟨⟨?_, ?_⟩, h1, h2⟩
  · simpa [hx.1] using congrArg H.counit h1
  · refine left_inv_eq_right_inv (a := Δ x) (by rw [← map_mul, h1, map_one]) ?_
    rw [hx.2, mul_assoc, ← mul_assoc (r x), ← H.commute, mul_assoc, ← map_mul r, h2, map_one,
      mul_one, ← map_mul, h2, map_one]

/-- **The group of group-like elements.** -/
theorem exists_subgroup (H : CompleteHopfAlgebra F F₂ l r Δ) :
    ∃ S : Subgroup Aˣ, ∀ u, u ∈ S ↔ IsGroupLike H (u : A) :=
  ⟨{ carrier := {u | IsGroupLike H (u : A)}
     mul_mem' := isGroupLike_mul
     one_mem' := isGroupLike_one H
     inv_mem' := fun {u} hu => by
       obtain ⟨h, -, h'⟩ := isGroupLike_antipode hu
       rwa [Units.eq_inv_of_mul_eq_one_left h'] at h },
    fun _ => Iff.rfl⟩

/-- A primitive element is not group-like. -/
theorem not_isGroupLike_of_primitive [Nontrivial k] {H : CompleteHopfAlgebra F F₂ l r Δ} {x : A}
    (hx : Δ x = l x + r x) : ¬ IsGroupLike H x := fun h =>
  zero_ne_one ((H.antipode_of_primitive hx).1.symm.trans h.1)

/-- The sum of two group-like elements is not group-like. -/
theorem not_isGroupLike_add [Nontrivial k] {H : CompleteHopfAlgebra F F₂ l r Δ} {x y : A}
    (hx : IsGroupLike H x) (hy : IsGroupLike H y) : ¬ IsGroupLike H (x + y) := fun h => by
  have h1 := h.1
  rw [map_add, hx.1, hy.1, add_eq_left] at h1
  exact one_ne_zero h1

/-- Isomorphisms of complete Hopf algebras preserve group-like elements and reflect them. -/
theorem isIso_isGroupLike_iff {B B₂ : Type*} [Ring B] [Algebra k B] [Ring B₂] [Algebra k B₂]
    {G : ℕ → Submodule k B} {G₂ : ℕ → Submodule k B₂} {l' r' Δ' : B →ₐ[k] B₂}
    {H : CompleteHopfAlgebra F F₂ l r Δ} {H' : CompleteHopfAlgebra G G₂ l' r' Δ'} {φ : A →ₐ[k] B}
    (hφ : H.IsIso H' φ) (x : A) : IsGroupLike H' (φ x) ↔ IsGroupLike H x :=
  isGroupLike_apply_iff hφ

end General

/-- **Non-zero elements.**  Over a field an element `x` is group-like exactly if it is not zero and
its comultiplication is `x ⊗ x`. -/
theorem isGroupLike_iff_ne_zero {k A A₂ : Type*} [Field k] [Ring A] [Algebra k A] [Ring A₂]
    [Algebra k A₂] {F : ℕ → Submodule k A} {F₂ : ℕ → Submodule k A₂} {l r Δ : A →ₐ[k] A₂}
    (H : CompleteHopfAlgebra F F₂ l r Δ) (x : A) :
    IsGroupLike H x ↔ Δ x = l x * r x ∧ x ≠ 0 := by
  refine ⟨fun ⟨hε, hx⟩ => ⟨hx, ?_⟩, fun ⟨hx, h0⟩ => ⟨?_, hx⟩⟩
  · rintro rfl
    exact zero_ne_one ((map_zero _).symm.trans hε)
  · have h : (H.counit x - 1) • x = 0 := by
      rw [sub_smul, one_smul, counit_smul_of_comul_eq H hx, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_right h0)

/-- **Hopf algebras.**  For the discrete filtration of a Hopf algebra the group-like elements are
those of Mathlib. -/
theorem hopfAlgebra_iff (k A : Type*) [CommRing k] [Ring A] [HopfAlgebra k A] :
    ∃ H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
        Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (Bialgebra.comulAlgHom k A), ∀ x, IsGroupLike H x ↔ IsGroupLikeElem k x := by
  obtain ⟨H, hε, -⟩ := (CompleteHopfAlgebraSanity.discrete_iff (Bialgebra.comulAlgHom k A)
    (Bialgebra.counitAlgHom k A) (HopfAlgebra.antipode k)).2
      ⟨Coalgebra.coassoc_apply, Coalgebra.rTensor_counit_comul, Coalgebra.lTensor_counit_comul,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, HopfAlgebra.mul_antipode_lTensor_comul_apply⟩
  refine ⟨H, fun x => ?_⟩
  rw [isGroupLikeElem_iff, IsGroupLike, hε]
  simp

open Polynomial in
/-- **Polynomials** in a primitive variable: only the element `1` is group-like. -/
theorem exists_polynomial_iff (k : Type*) [Field k] :
    ∃ H : CompleteHopfAlgebra (fun m => if m = 0 then ⊤ else ⊥) (fun m => if m = 0 then ⊤ else ⊥)
        Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (aeval (X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] X) : k[X] →ₐ[k] k[X] ⊗[k] k[X]),
      ∀ p, IsGroupLike H p ↔ p = 1 := by
  set Δ : k[X] →ₐ[k] k[X] ⊗[k] k[X] := aeval (X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] X) with hΔ
  have hX : Δ X = X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] X := aeval_X _
  obtain ⟨H, hε, -⟩ := (CompleteHopfAlgebraSanity.discrete_iff Δ (aeval 0)
    (aeval (-X)).toLinearMap).2 ⟨
      DFunLike.congr_fun (f := ((Algebra.TensorProduct.assoc k k k k[X] k[X] k[X]).toAlgHom.comp
        (Algebra.TensorProduct.map Δ (.id k k[X]))).comp Δ)
        (g := (Algebra.TensorProduct.map (.id k k[X]) Δ).comp Δ)
        (algHom_ext (by simp [hX, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc,
          Algebra.TensorProduct.one_def])),
      DFunLike.congr_fun (f := (Algebra.TensorProduct.map (aeval (0 : k)) (.id k k[X])).comp Δ)
        (g := Algebra.TensorProduct.includeRight) (algHom_ext (by simp [hX])),
      DFunLike.congr_fun (f := (Algebra.TensorProduct.map (.id k k[X]) (aeval (0 : k))).comp Δ)
        (g := Algebra.TensorProduct.includeLeft) (algHom_ext (by simp [hX])),
      DFunLike.congr_fun (f := ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (aeval (-X)) (.id k k[X]))).comp Δ)
        (g := (Algebra.ofId k k[X]).comp (aeval 0)) (algHom_ext (by simp [hX])),
      DFunLike.congr_fun (f := ((Algebra.TensorProduct.lmul' k).comp
        (Algebra.TensorProduct.map (.id k k[X]) (aeval (-X)))).comp Δ)
        (g := (Algebra.ofId k k[X]).comp (aeval 0)) (algHom_ext (by simp [hX]))⟩
  refine ⟨H, fun p => ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩⟩
  · have h3 : p.comp (X + X) = p * p := by
      have h := congrArg (Algebra.TensorProduct.lmul' k) h2
      rw [map_mul] at h
      have h4 : (Algebra.TensorProduct.lmul' k).comp Δ = aeval (X + X) := algHom_ext (by simp [hX])
      simpa [comp_eq_aeval] using (DFunLike.congr_fun h4 p).symm.trans h
    have h4 := congrArg natDegree h3
    rw [natDegree_comp, ← sq, natDegree_pow, mul_comm 2] at h4
    have h5 : (X + X : k[X]).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le natDegree_X_le natDegree_X_le
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (by nlinarith : p.natDegree = 0)
    rw [hε, aeval_C] at h1
    exact (congrArg C h1).trans C_1
  · rintro rfl
    exact isGroupLike_one H

section GroupAlgebra

open GroupAlgebraCompletion

variable {k G : Type*} [Field k] [Group G]

variable (k G) in
/-- **Group elements** are group-like in the completed group algebra. -/
theorem exists_isGroupLike_of :
    ∃ H : CompleteHopfAlgebra (filtration k G) (filtration k (G × G)) (includeLeft k G)
        (includeRight k G) (comul k G), ∀ g, IsGroupLike H (of k G (MonoidAlgebra.single g 1)) := by
  obtain ⟨H, h⟩ := CompleteHopfAlgebraSanity.exists_groupAlgebra k G
  exact ⟨H, fun g => ⟨(h g).2.1, (h g).1⟩⟩

end GroupAlgebra

section FreeGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open GradedCompletion

variable {k X : Type*} [Field k]

/-- **Series in non-commuting variables.**  For the complete Hopf algebra of these series, in which
the variables are primitive, the group-like elements are the group-like series. -/
theorem isGroupLike_iff_series (H : CompleteHopfAlgebra (A₂ := GradedCompletion (tensorFiltration
      (FreeAlgebra.gradedPart k X) (FreeAlgebra.gradedPart k X)))
    (degreeGE (FreeAlgebra.gradedPart k X)) (degreeGE _) (gradedLeft _) (gradedRight _)
    (map (Associator.freeComul k X) freeComul_mem))
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k X)) :
    IsGroupLike H Φ ↔ Associator.IsGroupLike Φ := by
  have hε : algebraMap k (FreeAlgebra k X) (H.counit Φ) = component _ 0 Φ := by
    have h0 := component_mem (𝒜 := FreeAlgebra.gradedPart k X) 0 Φ
    rw [FreeAlgebra.gradedPart, pow_zero, Submodule.mem_one] at h0
    obtain ⟨c, hc⟩ := h0
    have h1 := H.counit_eq_zero (x := Φ - algebraMap k _ c) (mem_degreeGE.2 fun d hd => by
      obtain rfl := Nat.lt_one_iff.1 hd
      rw [map_sub, ← hc, sub_eq_zero, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, map_smul, component_zero_one])
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at h1
    rw [h1, ← hc]
    rfl
  have hd : ∀ d, component _ d (gradedLeft (FreeAlgebra.gradedPart k X) Φ * gradedRight _ Φ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        component (FreeAlgebra.gradedPart k X) p.1 Φ ⊗ₜ[k]
          component (FreeAlgebra.gradedPart k X) p.2 Φ := fun d => by
    rw [component_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [component_gradedLeft, component_gradedRight, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  refine ⟨fun h => ⟨by rw [← hε, h.1, map_one], fun d => ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · rw [← hd, ← h.2, component_map]
  · exact FreeAlgebra.algebraMap_leftInverse.injective
      (hε.trans (h.component_zero.trans (map_one _).symm))
  · exact GradedCompletion.ext fun d => by rw [hd, ← h.comul_component, component_map]

variable (k X) in
open GroupAlgebraCompletion in
/-- **Free groups.**  In characteristic zero the completed group algebra of the free group on `X` is
the algebra of series in non-commuting variables `X_x`, by `x ↦ exp X_x`, and its group-like
elements are the exponentials of the Lie series. -/
theorem exists_isGroupLike_iff_exp [CharZero k] :
    ∃ (H : CompleteHopfAlgebra (filtration k (FreeGroup X))
          (filtration k (FreeGroup X × FreeGroup X)) (includeLeft k (FreeGroup X))
          (includeRight k (FreeGroup X)) (comul k (FreeGroup X)))
        (φ : GroupAlgebraCompletion k (FreeGroup X) ≃ₐ[k]
          GradedCompletion (FreeAlgebra.gradedPart k X)),
      (∀ x, φ (of k _ (MonoidAlgebra.single (.of x) 1)) = exp (FreeGroup.magnusVar k X x)) ∧
        ∀ z, IsGroupLike H z ↔ ∃ f ∈ KV.lie k X, φ z = exp f := by
  obtain ⟨H, -⟩ := CompleteHopfAlgebraSanity.exists_groupAlgebra k (FreeGroup X)
  obtain ⟨H', φ, hφ, hx⟩ := exists_isIso_freeGroup H
  refine ⟨H, AlgEquiv.ofBijective φ hφ.1, hx, fun z => ?_⟩
  rw [← isGroupLike_apply_iff hφ, isGroupLike_iff_series, KV.Ass.isGroupLike_iff_log_mem_lie]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨_, h, (exp_log h0).symm⟩
  · rintro ⟨f, hf, h⟩
    rw [AlgEquiv.coe_ofBijective] at h
    have h0 : component _ 0 f = 0 :=
      KV.Ass.component_zero_eq_zero_iff.mpr (KV.coeff_nil_of_mem_lie hf)
    rw [h, log_exp h0]
    exact ⟨component_zero_exp f, hf⟩

open GroupAlgebraCompletion in
/-- **Roots.**  In characteristic zero a group-like element of the completed group algebra of a free
group has exactly one group-like `n`-th root, for every `n > 0`. -/
theorem existsUnique_pow_eq [CharZero k]
    (H : CompleteHopfAlgebra (filtration k (FreeGroup X)) (filtration k (FreeGroup X × FreeGroup X))
      (includeLeft k (FreeGroup X)) (includeRight k (FreeGroup X)) (comul k (FreeGroup X)))
    {z : GroupAlgebraCompletion k (FreeGroup X)} (hz : IsGroupLike H z) {n : ℕ} (hn : n ≠ 0) :
    ∃! y, IsGroupLike H y ∧ y ^ n = z := by
  obtain ⟨H', φ, -, hφ⟩ := exists_isGroupLike_iff_exp k X
  obtain rfl := H'.eq H
  have h0 : ∀ {f}, f ∈ KV.lie k X → component _ 0 f = 0 := fun hf =>
    KV.Ass.component_zero_eq_zero_iff.mpr (KV.coeff_nil_of_mem_lie hf)
  obtain ⟨f, hf, hzf⟩ := (hφ z).1 hz
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hg : (n : k)⁻¹ • f ∈ KV.lie k X := (KV.lie k X).smul_mem _ hf
  have hng : n • (n : k)⁻¹ • f = f := by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hn', one_smul]
  refine ⟨φ.symm (exp ((n : k)⁻¹ • f)), ⟨(hφ _).2 ⟨_, hg, φ.apply_symm_apply _⟩, ?_⟩, ?_⟩
  · rw [← map_pow, ← exp_nsmul (h0 hg), hng, ← hzf, φ.symm_apply_apply]
  · rintro y ⟨hy, hyz⟩
    obtain ⟨g, hg', hyg⟩ := (hφ y).1 hy
    have h1 : exp (n • g) = exp f := by rw [exp_nsmul (h0 hg'), ← hyg, ← map_pow, hyz, hzf]
    have h2 : n • g = f := by
      rw [← log_exp (h0 ((KV.lie k X).toSubmodule.smul_of_tower_mem n hg')), h1, log_exp (h0 hf)]
    rw [← φ.symm_apply_apply y, hyg, ← h2, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hn', one_smul]

end FreeGroup

end FurtherTheory.GroupLikeElementSanity

end
