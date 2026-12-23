import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Maps between a simple module and a finite direct sum of simple modules

Let `R` be an algebra over a field `K`, let `T` be a simple `R`-module whose endomorphisms are
the scalars of `K`, and let `W` be isomorphic to a finite direct sum of simple modules
`S i`. Then the spaces of `R`-linear maps `W → T` and `T → W` both have dimension the number
of indices `i` with `S i` isomorphic to `T`
(`Canon.finrank_linearMap_of_simple_decomposition` and its primed companion).  If the
endomorphisms of every `S i` are scalars, the endomorphisms of `W` form a finite-dimensional
space (`Canon.finite_end_of_simple_decomposition`), and over an algebraically closed field an
endomorphism of a nonzero module with finite-dimensional endomorphisms has an eigenvalue
(`Canon.exists_not_bijective_sub_smul`).
-/

namespace Canon

open Module

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {W : Type*} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower K R W]
variable {T : Type*} [AddCommGroup T] [Module R T] [Module K T] [IsScalarTower K R T]

section Simple

variable {S : Type*} [AddCommGroup S] [Module R S]

/-- A linear map between simple modules that are not isomorphic is zero. -/
theorem linearMap_eq_zero_of_not_nonempty_linearEquiv [IsSimpleModule R S] [IsSimpleModule R T]
    (h : ¬ Nonempty (S ≃ₗ[R] T)) (f : S →ₗ[R] T) : f = 0 := by
  rcases LinearMap.bijective_or_eq_zero f with hf | hf
  · exact (h ⟨LinearEquiv.ofBijective f hf⟩).elim
  · exact hf

/-- A linear map between simple modules that are not isomorphic is zero, in the other
direction. -/
theorem linearMap_eq_zero_of_not_nonempty_linearEquiv' [IsSimpleModule R S] [IsSimpleModule R T]
    (h : ¬ Nonempty (S ≃ₗ[R] T)) (f : T →ₗ[R] S) : f = 0 := by
  rcases LinearMap.bijective_or_eq_zero f with hf | hf
  · exact (h ⟨(LinearEquiv.ofBijective f hf).symm⟩).elim
  · exact hf

/-- If `T` is simple and its endomorphisms are scalars of `K`, the maps into `T` from a module
isomorphic to `T` form a line. -/
theorem finrank_linearMap_to_simple_of_linearEquiv [IsSimpleModule R T] (g : S ≃ₗ[R] T)
    (hT : ∀ f : T →ₗ[R] T, ∃ c : K, f = c • LinearMap.id) :
    finrank K (S →ₗ[R] T) = 1 := by
  have hg : (g : S →ₗ[R] T) ≠ 0 := by
    intro h0
    have := IsSimpleModule.nontrivial R T
    obtain ⟨x, hx⟩ := exists_ne (0 : T)
    apply hx
    have h1 : (g : S →ₗ[R] T) (g.symm x) = 0 := by rw [h0, LinearMap.zero_apply]
    simpa using h1
  rw [finrank_eq_one_iff_of_nonzero' (g : S →ₗ[R] T) hg]
  intro w
  obtain ⟨c, hc⟩ := hT (w.comp g.symm.toLinearMap)
  refine ⟨c, ?_⟩
  ext x
  have h1 := congrArg (fun f : T →ₗ[R] T => f (g x)) hc
  simpa using h1.symm

variable [Module K S] [IsScalarTower K R S]

/-- If `T` is simple and its endomorphisms are scalars of `K`, the maps from `T` into a module
isomorphic to `T` form a line. -/
theorem finrank_linearMap_from_simple_of_linearEquiv [IsSimpleModule R T] (g : S ≃ₗ[R] T)
    (hT : ∀ f : T →ₗ[R] T, ∃ c : K, f = c • LinearMap.id) :
    finrank K (T →ₗ[R] S) = 1 := by
  have hg : (g.symm : T →ₗ[R] S) ≠ 0 := by
    intro h0
    have := IsSimpleModule.nontrivial R T
    obtain ⟨x, hx⟩ := exists_ne (0 : T)
    apply hx
    have h1 : (g.symm : T →ₗ[R] S) x = 0 := by rw [h0, LinearMap.zero_apply]
    have h2 : g (g.symm x) = 0 := by
      rw [show g.symm x = 0 from h1, map_zero]
    simpa using h2
  rw [finrank_eq_one_iff_of_nonzero' (g.symm : T →ₗ[R] S) hg]
  intro w
  obtain ⟨c, hc⟩ := hT (g.toLinearMap.comp w)
  refine ⟨c, ?_⟩
  ext x
  have h1 : g (w x) = c • x := by
    have h2 := congrArg (fun f : T →ₗ[R] T => f x) hc
    simpa using h2
  have h3 : w x = g.symm (c • x) := by rw [← h1, LinearEquiv.symm_apply_apply]
  rw [h3, ← algebraMap_smul R c x, map_smul, algebraMap_smul]
  rfl

end Simple

/-- The maps from `V` into a module isomorphic to a product are the families of maps from `V`
into the factors. -/
noncomputable def linearMapPiEquiv (V : Type*) [AddCommGroup V] [Module R V] {ι : Type*}
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module K (M i)]
    [∀ i, IsScalarTower K R (M i)] (e : W ≃ₗ[R] Π i, M i) :
    (V →ₗ[R] W) ≃ₗ[K] (Π i, (V →ₗ[R] M i)) where
  toFun f i := (LinearMap.proj i).comp (e.toLinearMap.comp f)
  map_add' f g := by
    funext i
    ext x
    simp
  map_smul' c f := by
    funext i
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe,
      LinearMap.proj_apply, RingHom.id_apply, Pi.smul_apply]
    rw [← algebraMap_smul R c (f x), map_smul, Pi.smul_apply, algebraMap_smul]
  invFun g := e.symm.toLinearMap.comp (LinearMap.pi g)
  left_inv f := by
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [LinearEquiv.symm_apply_eq]
    funext i
    simp
  right_inv g := by
    funext i
    ext x
    simp

omit [Module K W] [IsScalarTower K R W] in
/-- `W ≅ ⨁ S i` with simple `S i`, `T` simple with `End T = K`:
`dim Hom (W, T) = #{i | S i ≅ T}`. -/
theorem finrank_linearMap_of_simple_decomposition {n : ℕ} {S : Fin n → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)]
    (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i)) [IsSimpleModule R T]
    (hT : ∀ f : T →ₗ[R] T, ∃ c : K, f = c • LinearMap.id) :
    Module.finrank K (W →ₗ[R] T) = Nat.card {i // Nonempty (S i ≃ₗ[R] T)} := by
  classical
  have e1 : (W →ₗ[R] T) ≃ₗ[K] ((Π₀ i, S i) →ₗ[R] T) := LinearEquiv.congrLeft T K e
  have e2 : (Π i, (S i →ₗ[R] T)) ≃ₗ[K] ((Π₀ i, S i) →ₗ[R] T) := DFinsupp.lsum K
  have hsub : ∀ i, ¬ Nonempty (S i ≃ₗ[R] T) → Subsingleton (S i →ₗ[R] T) := by
    intro i h
    have := hS i
    exact ⟨fun f g => by
      rw [linearMap_eq_zero_of_not_nonempty_linearEquiv h f,
        linearMap_eq_zero_of_not_nonempty_linearEquiv h g]⟩
  have hrank : ∀ i,
      finrank K (S i →ₗ[R] T) = if Nonempty (S i ≃ₗ[R] T) then 1 else 0 := by
    intro i
    split_ifs with h
    · exact finrank_linearMap_to_simple_of_linearEquiv h.some hT
    · have := hsub i h
      exact finrank_zero_of_subsingleton
  have hfin : ∀ i, Module.Finite K (S i →ₗ[R] T) := by
    intro i
    by_cases h : Nonempty (S i ≃ₗ[R] T)
    · exact Module.finite_of_finrank_pos (by rw [hrank i, if_pos h]; exact Nat.one_pos)
    · have := hsub i h
      infer_instance
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_pi_fintype K]
  simp_rw [hrank]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- `dim Hom (T, W) = #{i | S i ≅ T}`. -/
theorem finrank_linearMap_of_simple_decomposition' {n : ℕ} {S : Fin n → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module K (S i)]
    [∀ i, IsScalarTower K R (S i)]
    (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i)) [IsSimpleModule R T]
    (hT : ∀ f : T →ₗ[R] T, ∃ c : K, f = c • LinearMap.id) :
    Module.finrank K (T →ₗ[R] W) = Nat.card {i // Nonempty (S i ≃ₗ[R] T)} := by
  classical
  have e1 : (T →ₗ[R] W) ≃ₗ[K] (Π i, (T →ₗ[R] S i)) :=
    linearMapPiEquiv T (e.trans DFinsupp.linearEquivFunOnFintype)
  have hsub : ∀ i, ¬ Nonempty (S i ≃ₗ[R] T) → Subsingleton (T →ₗ[R] S i) := by
    intro i h
    have := hS i
    exact ⟨fun f g => by
      rw [linearMap_eq_zero_of_not_nonempty_linearEquiv' h f,
        linearMap_eq_zero_of_not_nonempty_linearEquiv' h g]⟩
  have hrank : ∀ i,
      finrank K (T →ₗ[R] S i) = if Nonempty (S i ≃ₗ[R] T) then 1 else 0 := by
    intro i
    split_ifs with h
    · exact finrank_linearMap_from_simple_of_linearEquiv h.some hT
    · have := hsub i h
      exact finrank_zero_of_subsingleton
  have hfin : ∀ i, Module.Finite K (T →ₗ[R] S i) := by
    intro i
    by_cases h : Nonempty (S i ≃ₗ[R] T)
    · exact Module.finite_of_finrank_pos (by rw [hrank i, if_pos h]; exact Nat.one_pos)
    · have := hsub i h
      infer_instance
  rw [e1.finrank_eq, Module.finrank_pi_fintype K]
  simp_rw [hrank]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp

/-- The endomorphisms of a finite direct sum of simple modules whose endomorphisms are scalars
form a finite-dimensional space. -/
theorem finite_end_of_simple_decomposition {n : ℕ} {S : Fin n → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module K (S i)]
    [∀ i, IsScalarTower K R (S i)]
    (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i))
    (hT : ∀ i, ∀ f : S i →ₗ[R] S i, ∃ c : K, f = c • LinearMap.id) :
    Module.Finite K (W →ₗ[R] W) := by
  classical
  have e1 : (W →ₗ[R] W) ≃ₗ[K] (Π j, (W →ₗ[R] S j)) :=
    linearMapPiEquiv W (e.trans DFinsupp.linearEquivFunOnFintype)
  have e2 : ∀ j, (W →ₗ[R] S j) ≃ₗ[K] (Π i, (S i →ₗ[R] S j)) := fun j =>
    (LinearEquiv.congrLeft (S j) K e).trans (DFinsupp.lsum K).symm
  have hfin : ∀ j i, Module.Finite K (S i →ₗ[R] S j) := by
    intro j i
    have := hS i
    have := hS j
    by_cases h : Nonempty (S i ≃ₗ[R] S j)
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_linearMap_to_simple_of_linearEquiv h.some (hT j)]
        exact Nat.one_pos)
    · have : Subsingleton (S i →ₗ[R] S j) :=
        ⟨fun f g => by
          rw [linearMap_eq_zero_of_not_nonempty_linearEquiv h f,
            linearMap_eq_zero_of_not_nonempty_linearEquiv h g]⟩
      infer_instance
  have hfin2 : ∀ j, Module.Finite K (W →ₗ[R] S j) := fun j => Module.Finite.equiv (e2 j).symm
  exact Module.Finite.equiv e1.symm

/-- Over an algebraically closed field, an endomorphism of a nonzero module whose endomorphisms
form a finite-dimensional space has an eigenvalue: some `g - z • id` is not bijective. -/
theorem exists_not_bijective_sub_smul [IsAlgClosed K] [Nontrivial W]
    [Module.Finite K (W →ₗ[R] W)] (g : W →ₗ[R] W) :
    ∃ z : K, ¬ Function.Bijective (g - z • (LinearMap.id : W →ₗ[R] W)) := by
  have hfin : FiniteDimensional K (Module.End R W) := ‹Module.Finite K (W →ₗ[R] W)›
  obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K (g : Module.End R W)
  refine ⟨z, fun hb => hz ?_⟩
  have hu : IsUnit (g - z • (LinearMap.id : W →ₗ[R] W) : Module.End R W) :=
    (Module.End.isUnit_iff _).2 hb
  have e : (algebraMap K (Module.End R W) z - g) = -(g - z • (LinearMap.id : W →ₗ[R] W)) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
    rfl
  show IsUnit (algebraMap K (Module.End R W) z - g)
  rw [e]
  exact hu.neg

end Canon
