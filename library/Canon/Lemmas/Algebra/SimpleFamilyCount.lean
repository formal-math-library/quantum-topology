import Canon.Lemmas.Algebra.SimpleDecomposition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Counting maps between finite direct sums of simple modules

Let `R` be an algebra over a field `K` and let `L j` be finitely many simple `R`-modules, no
two of them isomorphic, whose endomorphisms are the scalars of `K`. If `W` and `W'` are finite
direct sums of simple modules and every summand of `W` is isomorphic to some `L j`, then

`dim Hom (W, W') = ∑ j, dim Hom (L j, W) * dim Hom (L j, W')`

(`Canon.finrank_linearMap_eq_sum_of_simple_decomposition`; all the modules are taken in one
universe). The same count for objects of the
category of modules over `R` is `Canon.finrank_hom_eq_sum_of_simple_decomposition`.
-/

namespace Canon

open Module

universe uM

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
variable {W : Type uM} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower K R W]
variable {T : Type*} [AddCommGroup T] [Module R T] [Module K T] [IsScalarTower K R T]

/-- The maps from a simple module `T` with scalar endomorphisms into a finite direct sum of
simple modules form a finite-dimensional space. -/
theorem finite_linearMap_of_simple_decomposition' {n : ℕ} {S : Fin n → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module K (S i)]
    [∀ i, IsScalarTower K R (S i)]
    (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i)) [IsSimpleModule R T]
    (hT : ∀ f : T →ₗ[R] T, ∃ c : K, f = c • LinearMap.id) :
    Module.Finite K (T →ₗ[R] W) := by
  classical
  have e1 : (T →ₗ[R] W) ≃ₗ[K] (Π i, (T →ₗ[R] S i)) :=
    linearMapPiEquiv T (e.trans DFinsupp.linearEquivFunOnFintype)
  have hfin : ∀ i, Module.Finite K (T →ₗ[R] S i) := by
    intro i
    have := hS i
    by_cases h : Nonempty (S i ≃ₗ[R] T)
    · exact Module.finite_of_finrank_pos (by
        rw [finrank_linearMap_from_simple_of_linearEquiv h.some hT]
        exact Nat.one_pos)
    · have : Subsingleton (T →ₗ[R] S i) :=
        ⟨fun f g => by
          rw [linearMap_eq_zero_of_not_nonempty_linearEquiv' h f,
            linearMap_eq_zero_of_not_nonempty_linearEquiv' h g]⟩
      infer_instance
  exact Module.Finite.equiv e1.symm

variable {W' : Type uM} [AddCommGroup W'] [Module R W'] [Module K W'] [IsScalarTower K R W']

/-- **Counting maps between finite direct sums of simple modules.** Let `L j` be finitely many
simple modules, pairwise non-isomorphic, with scalar endomorphisms. If `W` and `W'` are finite
direct sums of simple modules and every summand of `W` is isomorphic to some `L j`, then the
dimension of the space of maps from `W` to `W'` is the sum over `j` of the products of the
multiplicities `dim Hom (L j, W)` and `dim Hom (L j, W')`. -/
theorem finrank_linearMap_eq_sum_of_simple_decomposition {n : ℕ} {S : Fin n → Type uM}
    [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module K (S i)]
    [∀ i, IsScalarTower K R (S i)] (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i))
    {n' : ℕ} {S' : Fin n' → Type uM} [∀ i, AddCommGroup (S' i)] [∀ i, Module R (S' i)]
    [∀ i, Module K (S' i)] [∀ i, IsScalarTower K R (S' i)] (e' : W' ≃ₗ[R] Π₀ i, S' i)
    (hS' : ∀ i, IsSimpleModule R (S' i))
    {J : Type*} [Fintype J] (L : J → Type uM) [∀ j, AddCommGroup (L j)] [∀ j, Module R (L j)]
    [∀ j, Module K (L j)] [∀ j, IsScalarTower K R (L j)] (hL : ∀ j, IsSimpleModule R (L j))
    (hschur : ∀ j, ∀ f : L j →ₗ[R] L j, ∃ c : K, f = c • LinearMap.id)
    (hinj : ∀ j j', Nonempty (L j ≃ₗ[R] L j') → j = j')
    (hcover : ∀ i, ∃ j, Nonempty (S i ≃ₗ[R] L j)) :
    finrank K (W →ₗ[R] W') = ∑ j, finrank K (L j →ₗ[R] W) * finrank K (L j →ₗ[R] W') := by
  classical
  choose c hc using hcover
  have g : ∀ i, S i ≃ₗ[R] L (c i) := fun i => (hc i).some
  have hfinL : ∀ j, Module.Finite K (L j →ₗ[R] W') := fun j =>
    haveI := hL j
    finite_linearMap_of_simple_decomposition' e' hS' (hschur j)
  have e1 : (W →ₗ[R] W') ≃ₗ[K] ((Π₀ i, S i) →ₗ[R] W') := LinearEquiv.congrLeft W' K e
  have e2 : (Π i, (S i →ₗ[R] W')) ≃ₗ[K] ((Π₀ i, S i) →ₗ[R] W') := DFinsupp.lsum K
  have e3 : ∀ i, (S i →ₗ[R] W') ≃ₗ[K] (L (c i) →ₗ[R] W') := fun i =>
    LinearEquiv.congrLeft W' K (g i)
  have hfinS : ∀ i, Module.Finite K (S i →ₗ[R] W') := fun i =>
    haveI := hfinL (c i)
    Module.Finite.equiv (e3 i).symm
  have hcount : ∀ j, finrank K (L j →ₗ[R] W) = (Finset.univ.filter fun i => c i = j).card := by
    intro j
    have := hL j
    rw [finrank_linearMap_of_simple_decomposition' e hS (hschur j), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h⟩
      exact hinj _ _ ⟨(g i).symm.trans h⟩
    · rintro rfl
      exact ⟨g i⟩
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_pi_fintype K]
  have h1 : ∀ i, finrank K (S i →ₗ[R] W') = finrank K (L (c i) →ₗ[R] W') := fun i =>
    (e3 i).finrank_eq
  simp_rw [h1, hcount]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := c)
    (fun i _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [one_mul, (Finset.mem_filter.1 hi).2]

section ModuleCat

open CategoryTheory ModuleCat.Algebra

universe u

variable {K : Type*} [Field K] {R : Type u} [Ring R] [Algebra K R]

/-- **Counting morphisms between finite direct sums of simple modules**, for modules as objects
of the category of modules over an algebra `R` over a field `K`. Let `L j` be finitely many
simple modules, pairwise non-isomorphic, whose endomorphisms are the scalars. If `W` and `W'`
are finite direct sums of simple modules and every summand of `W` is isomorphic to some `L j`,
then the dimension of the space of morphisms from `W` to `W'` is the sum over `j` of the products
of the multiplicities `dim Hom (L j, W)` and `dim Hom (L j, W')`. -/
theorem finrank_hom_eq_sum_of_simple_decomposition {W W' : ModuleCat.{u} R} {n : ℕ}
    {S : Fin n → ModuleCat.{u} R} (e : W ≃ₗ[R] Π₀ i, S i) (hS : ∀ i, IsSimpleModule R (S i))
    {n' : ℕ} {S' : Fin n' → ModuleCat.{u} R} (e' : W' ≃ₗ[R] Π₀ i, S' i)
    (hS' : ∀ i, IsSimpleModule R (S' i)) {J : Type*} [Fintype J] (L : J → ModuleCat.{u} R)
    (hL : ∀ j, IsSimpleModule R (L j)) (hschur : ∀ j (f : L j ⟶ L j), ∃ c : K, f = c • 𝟙 (L j))
    (hinj : ∀ j j', Nonempty (L j ≅ L j') → j = j') (hcover : ∀ i, ∃ j, Nonempty (S i ≅ L j)) :
    Module.finrank K (W ⟶ W') =
      ∑ j, Module.finrank K (L j ⟶ W) * Module.finrank K (L j ⟶ W') := by
  have h1 : ∀ X Y : ModuleCat.{u} R, Module.finrank K (X ⟶ Y) = Module.finrank K (X →ₗ[R] Y) :=
    fun X Y => (ModuleCat.homLinearEquiv (S := K)).finrank_eq
  simp_rw [h1]
  refine finrank_linearMap_eq_sum_of_simple_decomposition e hS e' hS' (fun j => L j) hL
    (fun j f => ?_) (fun j j' ⟨g⟩ => hinj j j' ⟨g.toModuleIso⟩)
    (fun i => (hcover i).imp fun j ⟨g⟩ => ⟨g.toLinearEquiv⟩)
  obtain ⟨c, hc⟩ := hschur j (ModuleCat.ofHom f)
  exact ⟨c, congrArg ModuleCat.Hom.hom hc⟩

end ModuleCat

end Canon
