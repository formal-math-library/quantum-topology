/-
The homology of an h-split functor at the empty sequence of intervals.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.IntervalKunneth
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex
import Mathlib.Tactic.LinearCombination

/-!
# The value of an h-split functor at the empty sequence of intervals

The definition asks nothing of this value.  Over a field its homology `H` satisfies
`H ⊗ H ≅ H` by a product that is commutative in the graded sense, so `H` is zero or a line in
degree zero; in the first case all homology of the functor vanishes.

* `ChainFactorization.IntervalFunctor.exists_generator_or_acyclic`: the alternative.
* `ChainFactorization.UnitalExtendedCalabiYau.exists_generator`: the same for extended categories.
-/

universe w u v

noncomputable section

namespace ChainFactorization.IntervalFunctor

open CategoryTheory DerivedExtension
open scoped TensorProduct

variable {K : Type w} [Field K] {Λ : Type u} {F : IntervalFunctor.{w, u, v} K Λ}

/-- At the empty sequence the product is commutative in the graded sense. -/
theorem comparison_nil_symm {p q : ℤ} {x y : F.obj []} (hx : x ∈ F.deg [] p)
    (hy : y ∈ F.deg [] q) :
    F.comparison [] [] (x ⊗ₜ y) =
      GComplex.koszul K (p * q) • (F.comparison [] [] (y ⊗ₜ x) : F.obj ([] ++ [])) := by
  have h := F.comparison_symm hx hy
  rw [show IntervalPerm.swap ([] : List (Λ × Λ)) [] = IntervalPerm.refl _ from
    IntervalPerm.ext (Equiv.ext fun i => i.elim0), F.perm_refl] at h
  exact h.trans (GComplex.negOnePow_smul (R := K) _ _)

/-- Functionals that vanish on boundaries detect whether a product of cycles is a boundary. -/
theorem mul_map_eq_zero {α β : List (Λ × Λ)} {t : F.obj α ⊗[K] F.obj β}
    (ht : tensorD F.toComplexFamily F.toComplexFamily α β t = 0)
    (h : F.comparison α β t ∈ LinearMap.range (F.d (α ++ β))) {φ : F.obj α →ₗ[K] K}
    {ψ : F.obj β →ₗ[K] K} (hφ : LinearMap.range (F.d α) ≤ LinearMap.ker φ)
    (hψ : LinearMap.range (F.d β) ≤ LinearMap.ker ψ) :
    LinearMap.mul' K K (TensorProduct.map φ ψ t) = 0 := by
  obtain ⟨w, rfl⟩ := (F.isHomologyIso_comparison α β).2.1 t ht h
  have hF : LinearMap.mul' K K ∘ₗ TensorProduct.map φ ψ ∘ₗ
      tensorD F.toComplexFamily F.toComplexFamily α β = 0 := TensorProduct.ext' fun a b => by
    have ha : φ (F.d α a) = 0 := hφ ⟨a, rfl⟩
    have hb : ψ (F.d β b) = 0 := hψ ⟨b, rfl⟩
    simp [tensorD, ha, hb]
  exact LinearMap.congr_fun hF w

/-- A cycle at the empty sequence that commutes with the cycle `x` up to a scalar is a multiple of
`x` modulo boundaries, unless `x` is a boundary. -/
theorem exists_sub_smul_mem_range {x z : F.obj []} (hx : F.d [] x = 0) (hz : F.d [] z = 0)
    (hne : x ∉ LinearMap.range (F.d [])) {s : K}
    (h : F.comparison [] [] (x ⊗ₜ z) = s • (F.comparison [] [] (z ⊗ₜ x) : F.obj ([] ++ []))) :
    ∃ c : K, z - c • x ∈ LinearMap.range (F.d []) := by
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hne
  refine ⟨s * φ z / φ x, ?_⟩
  by_contra hbd
  obtain ⟨ψ, hψ, hψd⟩ := Submodule.exists_le_ker_of_notMem hbd
  have := mul_map_eq_zero (t := x ⊗ₜ z - s • (z ⊗ₜ x))
    (by simp [tensorD, hx, hz]) (by rw [map_sub, map_smul, h, sub_self]; exact zero_mem _) hφ hψd
  refine hψ ?_
  simp only [map_sub, map_smul, TensorProduct.map_tmul, LinearMap.mul'_apply, smul_eq_mul] at this ⊢
  field_simp
  linear_combination this

/-- The differential lowers the degree of each part. -/
theorem d_parts (C : GComplex.{w, v} K) (n : ℤ) (x : C.carrier) :
    C.d (C.parts x (n + 1)) = C.parts (C.d x) n := by
  revert x
  refine C.induction (by simp) (fun {m x} hx => ?_) (fun x y hx hy => by simp [hx, hy])
  rw [C.parts_of_mem hx, C.parts_of_mem (C.d_mem hx)]
  by_cases h : m = n + 1
  · subst h
    simp [DirectSum.lof_eq_of, DirectSum.coe_of_apply]
  · simp [DirectSum.lof_eq_of, DirectSum.coe_of_apply, h, sub_eq_iff_eq_add]

variable (F)

/-- **The value at the empty sequence.**  Over a field a functor that is split on homology has the
homology of the ground field at the empty sequence, or no homology at all. -/
theorem exists_generator_or_acyclic :
    (∃ x ∈ F.deg [] 0, IsHomologyIso (0 : K →ₗ[K] K) (F.d [])
        (LinearMap.toSpanSingleton K (F.obj []) x)) ∨
      ∀ (α : List (Λ × Λ)) (z : F.obj α), F.d α z = 0 → z ∈ LinearMap.range (F.d α) := by
  classical
  let C := GComplex.ofFamily F.toComplexFamily []
  by_cases h : ∀ (n : ℤ), ∀ z ∈ F.deg [] n, F.d [] z = 0 → z ∈ LinearMap.range (F.d [])
  · right
    have h₀ : ∀ z, F.d [] z = 0 → z ∈ LinearMap.range (F.d []) := fun z hz => by
      rw [← C.coe_parts z, DirectSum.coeLinearMap_eq_dfinsuppSum]
      refine Submodule.sum_mem _ fun n _ => h n _ (C.parts z n).2 ?_
      have := d_parts C (n - 1) z
      rw [sub_add_cancel] at this
      rw [this, hz, map_zero]
      rfl
    intro α z hz
    obtain ⟨f, -, hf⟩ := F.exists_bijective_homologyProduct [] α
    have : Subsingleton (totalHomology (F.d [])) :=
      subsingleton_of_forall_eq 0 fun q => by
        obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.mkQ_surjective _ q
        exact (Submodule.Quotient.mk_eq_zero _).2 (h₀ y hy)
    obtain ⟨t, ht⟩ := hf.2 (Submodule.Quotient.mk ⟨z, hz⟩)
    rw [Subsingleton.elim t 0, map_zero] at ht
    exact ((Submodule.Quotient.mk_eq_zero _).1 ht.symm :
      (⟨z, hz⟩ : LinearMap.ker (F.d α)) ∈ (LinearMap.range (F.d α)).comap _)
  left
  push Not at h
  obtain ⟨p, x, hp, hx, hne⟩ := h
  obtain ⟨φ, hφx, hφ⟩ := Submodule.exists_le_ker_of_notMem hne
  -- the square of `x` has degree `2 p` and is no boundary, but it is a multiple of `x`
  have hp0 : p = 0 := by
    have hxx : F.d [] (F.comparison [] [] (x ⊗ₜ x)) = 0 := by
      have := F.d_comparison x hp
      rw [hx] at this
      simpa using this
    obtain ⟨c, w, hw⟩ := exists_sub_smul_mem_range hx hxx hne
      (comparison_nil_symm hp (F.comparison_mem hp hp))
    by_contra hp0
    have hd := (d_parts C (p + p) w).trans (congrArg (fun z => (C.parts z (p + p) : F.obj [])) hw)
    rw [map_sub, map_smul, C.parts_of_mem (F.comparison_mem hp hp), C.parts_of_mem hp] at hd
    have := mul_map_eq_zero (t := x ⊗ₜ x) (by simp [tensorD, hx]) ⟨_, hd.trans ?_⟩ hφ hφ
    · simp [hφx] at this
    · simp [DirectSum.lof_eq_of, DirectSum.smul_apply, DirectSum.of_eq_of_ne p (p + p) _ (by omega)]
  subst hp0
  refine ⟨x, hp, LinearMap.ext_ring (by simp [hx]), fun r _ hr => ?_, fun z hz => ?_⟩
  · have h : r * φ x = 0 := by simpa using hφ hr
    exact ⟨0, by simp [(mul_eq_zero.1 h).resolve_right hφx]⟩
  · have hxz : F.comparison [] [] (x ⊗ₜ z) = F.comparison [] [] (z ⊗ₜ x) := by
      clear hz
      revert z
      refine C.induction (by simp) (fun hz => ?_) (fun a b ha hb => ?_)
      · exact (comparison_nil_symm hp hz).trans (by simp [GComplex.koszul])
      · rw [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, map_add, ha, hb]
    obtain ⟨c, hc⟩ := exists_sub_smul_mem_range hx hz hne (hxz.trans (one_smul K _).symm)
    exact ⟨c, rfl, hc⟩

end ChainFactorization.IntervalFunctor

/-- **The unit of an extended Calabi–Yau category.**  Over a field the value at the empty sequence
has the homology of the ground field, as soon as some value has a cycle that is no boundary. -/
theorem ChainFactorization.UnitalExtendedCalabiYau.exists_generator {K : Type w} [Field K]
    {Λ : Type u} {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) {α : List (Λ × Λ)}
    {z : Φ.obj α} (hz : Φ.d α z = 0) (h : z ∉ LinearMap.range (Φ.d α)) :
    ∃ x ∈ Φ.deg [] 0, IsHomologyIso (0 : K →ₗ[K] K) (Φ.d [])
      (LinearMap.toSpanSingleton K (Φ.obj []) x) :=
  Φ.toIntervalFunctor.exists_generator_or_acyclic.resolve_right fun h' => h (h' α z hz)

end
