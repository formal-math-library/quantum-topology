import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finitely generated modules and sums of injective modules

Over a noetherian ring sums of injective modules are injective, and a module is finitely generated
if every map from it to a countable sum of injective modules vanishes in some coordinate.

## Main results

* `Module.Injective.dfinsupp`
* `Module.Finite.of_forall_injective`
-/

universe u v w

open CategoryTheory

/-- A linear map to a product with finitely supported values. -/
theorem LinearMap.exists_dfinsupp {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] {ι : Type*} {I : ι → Type*} [∀ i, AddCommMonoid (I i)] [∀ i, Module R (I i)]
    (f : ∀ i, M →ₗ[R] I i) (hf : ∀ x, {i | f i x ≠ 0}.Finite) :
    ∃ g : M →ₗ[R] Π₀ i, I i, ∀ x i, g x i = f i x := by
  classical
  let g (x : M) : Π₀ i, I i := DFinsupp.mk (hf x).toFinset fun i => f i x
  have hg (x i) : g x i = f i x := by
    rw [DFinsupp.mk_apply]
    split_ifs with h
    · rfl
    · simpa [eq_comm] using h
  exact ⟨⟨⟨g, fun x y => DFinsupp.ext fun i => by simp [hg]⟩, fun r x => DFinsupp.ext fun i => by
    simp [hg]⟩, hg⟩

variable {A : Type u} [Ring A] [IsNoetherianRing A]

/-- **Sums of injective modules** over a noetherian ring are injective. -/
theorem Module.Injective.dfinsupp {ι : Type w} (I : ι → Type v) [∀ i, AddCommGroup (I i)]
    [∀ i, Module A (I i)] [Small.{v} A] (h : ∀ i, Module.Injective A (I i)) :
    Module.Injective A (Π₀ i, I i) := by
  classical
  refine Module.Baer.injective fun J g => ?_
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite A J)
  have h1 (i : ι) := Module.Baer.of_injective (h i) J (DFinsupp.lapply i ∘ₗ g)
  choose e he using h1
  let t : Finset ι := s.biUnion fun x => (g x).support
  obtain ⟨G, hG⟩ := LinearMap.exists_dfinsupp (fun i => if i ∈ t then e i else 0) fun x =>
    t.finite_toSet.subset fun i hi => by
      by_contra hit
      exact hi (by rw [if_neg (Finset.mem_coe.not.1 hit)]; rfl)
  refine ⟨G, fun x hx => DFinsupp.ext fun i => ?_⟩
  rw [hG]
  split_ifs with hit
  · exact he i x hx
  · have h2 : DFinsupp.lapply i ∘ₗ g = 0 := LinearMap.ext_on hs fun y hy => by
      by_contra h3
      exact hit (Finset.mem_biUnion.2 ⟨y, hy, DFinsupp.mem_support_iff.2 h3⟩)
    exact (LinearMap.congr_fun h2 ⟨x, hx⟩).symm

omit [IsNoetherianRing A] in
/-- Modules embed into injective ones. -/
theorem Module.exists_injective (M : Type u) [AddCommGroup M] [Module A M] :
    ∃ (I : ModuleCat.{u} A) (f : M →ₗ[A] I), Module.Injective A I ∧ Function.Injective f := by
  let I := CategoryTheory.Injective.under (ModuleCat.of A M)
  have : CategoryTheory.Injective (ModuleCat.of A I) :=
    CategoryTheory.Injective.injective_under (ModuleCat.of A M)
  exact ⟨I, (CategoryTheory.Injective.ι (ModuleCat.of A M)).hom,
    Module.injective_module_of_injective_object A I,
    (ModuleCat.mono_iff_injective _).1 inferInstance⟩

/-- **A module is finitely generated** if every map from it to a countable sum of injective modules
vanishes in some coordinate. -/
theorem Module.Finite.of_forall_injective {M : Type u} [AddCommGroup M] [Module A M]
    (h : ∀ (I : ℕ → Type u) [∀ n, AddCommGroup (I n)] [∀ n, Module A (I n)],
      (∀ n, Module.Injective A (I n)) → ∀ f : M →ₗ[A] Π₀ n, I n, ∃ n, ∀ x, f x n = 0) :
    Module.Finite A M := by
  by_contra hM
  have h1 (s : Finset M) : ∃ x, x ∉ Submodule.span A (s : Set M) := by
    by_contra! h1
    exact hM (Module.finite_def.2 ⟨s, (Submodule.eq_top_iff'.2 h1)⟩)
  -- A strictly increasing sequence of finitely generated submodules.
  choose x hx using h1
  classical
  let s (n : ℕ) : Finset M := n.rec ∅ fun _ t => insert (x t) t
  have hs (n : ℕ) : s (n + 1) = insert (x (s n)) (s n) := rfl
  let N (n : ℕ) : Submodule A M := Submodule.span A (SetLike.coe (s n))
  have hN : Monotone N := monotone_nat_of_le_succ fun n =>
    Submodule.span_mono (by rw [hs]; exact_mod_cast Finset.subset_insert _ _)
  choose I ι hI hι using fun n => Module.exists_injective (A := A) (M ⧸ N n)
  obtain ⟨f, hf⟩ := LinearMap.exists_dfinsupp
    (fun n => (ι n ∘ₗ (N n).mkQ) ∘ₗ (⨆ n, N n).subtype) fun y => by
      obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed N hN.directed_le).1 y.2
      refine (Set.finite_Iio n).subset fun m hm => Set.mem_Iio.2 <| lt_of_not_ge fun hnm => hm ?_
      show ι m ((N m).mkQ y) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (hN hnm hn), map_zero]
  have := Module.Injective.dfinsupp (fun n => I n) hI
  obtain ⟨g, hg⟩ := Module.Injective.out (⨆ n, N n).subtype Subtype.val_injective f
  obtain ⟨n, hn⟩ := h (fun n => I n) hI g
  have h2 : x (s n) ∈ ⨆ n, N n := Submodule.mem_iSup_of_mem (n + 1)
    (Submodule.subset_span (by rw [hs]; exact_mod_cast Finset.mem_insert_self _ _))
  have h3 := (hf ⟨_, h2⟩ n).symm.trans ((DFunLike.congr_fun (hg ⟨_, h2⟩) n).symm.trans (hn _))
  exact hx (s n) ((Submodule.Quotient.mk_eq_zero _).1 (hι n (h3.trans (map_zero _).symm)))
