import Canon.GradedModule.Basic
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.KTheory.IdemK0
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Tests for graded modules

General consequences of the definition (homogeneous components are independent and span,
morphisms are exactly the degree-preserving linear maps, isomorphisms are the linear
equivalences that match the components, graded modules are the internally graded modules of
Mathlib, the finitely generated projective ones are the projective objects among the finitely
generated graded modules and the graded direct summands of graded free modules of finite
rank; graded modules form an abelian category, and over a Noetherian ring so do the finitely
generated ones), and examples: the regular module over the Laurent
polynomials graded by the exponent, modules placed in one degree over a ring with the trivial
grading, a free module of finite rank over the integers, a finitely generated module that is
not projective and a projective module that is not finitely generated.
-/

namespace GradedModuleCatB.Sanity

universe u w

open CategoryTheory GradedModule

section General

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- An element that is homogeneous of two different degrees is zero. -/
theorem eq_zero_of_mem_deg_of_ne (M : GradedModuleCatB 𝒜) {i j : ℤ} (h : i ≠ j) {x : M}
    (hi : x ∈ M.deg i) (hj : x ∈ M.deg j) : x = 0 :=
  eq_zero_of_mem_deg_of_mem_deg M h hi hj

/-- The homogeneous components generate the module. -/
theorem iSup_deg_eq_top (M : GradedModuleCatB 𝒜) : ⨆ n, M.deg n = ⊤ :=
  iSup_deg M

/-- The action of a homogeneous element of the ring adds the degrees. -/
theorem smul_mem_deg (M : GradedModuleCatB 𝒜) {i j : ℤ} {a : A} {m : M} (ha : a ∈ 𝒜 i)
    (hm : m ∈ M.deg j) : a • m ∈ M.deg (i + j) :=
  M.smul_mem ha hm

/-- A morphism preserves the degree. -/
theorem hom_val_mem_deg {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) {n : ℤ} {x : M}
    (hx : x ∈ M.deg n) : f.1 x ∈ N.deg n :=
  hom_mem_deg f hx

/-- Every degree-preserving linear map is a morphism, in exactly one way. -/
theorem existsUnique_hom_of_linearMap {M N : GradedModuleCatB 𝒜} (g : M →ₗ[A] N)
    (hg : ∀ (n : ℤ) (x : M), x ∈ M.deg n → g x ∈ N.deg n) : ∃! f : M ⟶ N, f.1 = g :=
  ⟨ofLinearMap g hg, rfl, fun _ hf => hom_ext hf⟩

/-- Morphisms compose as maps, and the identity is the identity map. -/
theorem comp_val_apply {M N P : GradedModuleCatB 𝒜} (f : M ⟶ N) (g : N ⟶ P) (x : M) :
    (f ≫ g).1 x = g.1 (f.1 x) ∧ (𝟙 M : M ⟶ M).1 x = x :=
  ⟨rfl, rfl⟩

/-- Morphisms are added pointwise. -/
theorem add_val_apply {M N : GradedModuleCatB 𝒜} (f g : M ⟶ N) (x : M) :
    (f + g).1 x = f.1 x + g.1 x :=
  rfl

/-- Isomorphisms are the linear equivalences that match the homogeneous components. -/
theorem nonempty_iso_iff_exists_linearEquiv {M N : GradedModuleCatB 𝒜} : Nonempty (M ≅ N) ↔
    ∃ e : M ≃ₗ[A] N, ∀ (n : ℤ) (x : M), x ∈ M.deg n ↔ e x ∈ N.deg n :=
  nonempty_iso_iff

/-- The regular module is a graded module with the components of the ring, and it is
finitely generated projective. -/
theorem regular_spec (n : ℤ) (x : A) :
    (x ∈ (regular 𝒜).deg n ↔ x ∈ 𝒜 n) ∧ isFGProjective 𝒜 (regular 𝒜) :=
  ⟨Iff.rfl, isFGProjective_regular⟩

/-- Finitely generated projective graded modules are closed under isomorphisms and
products. -/
theorem isFGProjective_prod_of_iso {M N P : GradedModuleCatB 𝒜} (e : M.prod N ≅ P)
    (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N) : isFGProjective 𝒜 P :=
  isFGProjective_of_iso e (isFGProjective_prod hM hN)

/-- Being finitely generated projective is a property of the isomorphism class of a graded
module. -/
theorem isFGProjective_iff_of_iso {M N : GradedModuleCatB 𝒜} (e : M ≅ N) :
    isFGProjective 𝒜 M ↔ isFGProjective 𝒜 N :=
  ⟨isFGProjective_of_iso e, isFGProjective_of_iso e.symm⟩

/-- The components of a graded module satisfy Mathlib's law `SetLike.GradedSMul` of graded
scalar multiplication and admit a decomposition in the sense of `DirectSum.Decomposition`:
a graded module is an internally graded module in the sense of Mathlib. -/
theorem gradedSMul_and_decomposition (M : GradedModuleCatB 𝒜) :
    SetLike.GradedSMul 𝒜 M.deg ∧ Nonempty (DirectSum.Decomposition M.deg) :=
  ⟨⟨fun _ _ _ _ ha hm => M.smul_mem ha hm⟩, ⟨M.isInternal.chooseDecomposition⟩⟩

/-- Conversely, a module with a family of additive subgroups that is internally graded in the
sense of Mathlib is a graded module with these components. -/
theorem exists_deg_eq_of_gradedSMul {M : Type u} [AddCommGroup M] [Module A M]
    (ℳ : ℤ → AddSubgroup M) [SetLike.GradedSMul 𝒜 ℳ] [DirectSum.Decomposition ℳ] :
    ∃ (N : GradedModuleCatB 𝒜) (e : N ≃ₗ[A] M), ∀ (n : ℤ) (x : N), x ∈ N.deg n ↔ e x ∈ ℳ n :=
  ⟨{ carrier := M
     deg := ℳ
     isInternal := DirectSum.Decomposition.isInternal ℳ
     smul_mem := fun ha hm => SetLike.GradedSMul.smul_mem ha hm },
    LinearEquiv.refl A M, fun _ _ => Iff.rfl⟩

/-- The finitely generated projective graded modules are the projective objects of the
category of finitely generated graded modules: the finitely generated graded modules out of
which every morphism lifts along every surjective morphism of finitely generated graded
modules. -/
theorem isFGProjective_iff_forall_exists_lift (P : GradedModuleCatB 𝒜) :
    isFGProjective 𝒜 P ↔ Module.Finite A P ∧
      ∀ M N : GradedModuleCatB 𝒜, Module.Finite A M → Module.Finite A N →
        ∀ (g : M ⟶ N) (f : P ⟶ N), Function.Surjective g.1 → ∃ h : P ⟶ M, h ≫ g = f := by
  refine ⟨fun hP => ⟨hP.1, fun M N _ _ g f hg => exists_lift_of_isFGProjective hP g f hg⟩, ?_⟩
  rintro ⟨hfin, h⟩
  exact isFGProjective_of_exists_section P fun M hM g hg => h M P hM hfin g (𝟙 P) hg

/-- A graded module is finitely generated projective exactly when it is isomorphic, as a
graded module, to the module of row vectors `v` with `v p = v` for an idempotent matrix `p`
whose entry `p i j` has degree `d i - d j`, where `v` has degree `m` when each `v i` has
degree `m - d i`: a graded direct summand of a graded free module of finite rank. -/
theorem isFGProjective_iff_exists_iso_gradedModule (M : GradedModuleCatB 𝒜) :
    isFGProjective 𝒜 M ↔ ∃ (n : ℕ) (d : Fin n → ℤ) (p : Matrix (Fin n) (Fin n) A)
      (_ : p * p = p) (hd : IdemModule.IsHomog 𝒜 d d p),
      Nonempty (M ≅ IdemModule.gradedModule 𝒜 d p hd) := by
  constructor
  · intro hM
    obtain ⟨n, P, ⟨e⟩⟩ := IdemModule.Datum.exists_iso_module ⟨M, hM⟩
    exact ⟨n, P.shift, P.matrix, P.idem, P.homog, ⟨e⟩⟩
  · rintro ⟨n, d, p, hp, hd, ⟨e⟩⟩
    exact isFGProjective_of_iso e.symm
      (IdemModule.Datum.isFGProjective_module ⟨d, p, hp, hd⟩)

/-- A morphism is a monomorphism exactly when it is injective and an epimorphism exactly when
it is surjective. -/
theorem mono_iff_injective_and_epi_iff_surjective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) :
    (Mono f ↔ Function.Injective f.1) ∧ (Epi f ↔ Function.Surjective f.1) := by
  refine ⟨⟨fun _ => injective_of_mono f, fun hf => ⟨fun g h hgh => hom_ext_apply fun x => hf ?_⟩⟩,
    ⟨fun _ => surjective_of_epi_hom f, fun hf => ⟨fun g h hgh => hom_ext_apply fun y => ?_⟩⟩⟩
  · exact congrArg (fun t : _ ⟶ N => t.1 x) hgh
  · obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun t : M ⟶ _ => t.1 x) hgh

/-- Graded modules and degree-preserving linear maps form an abelian category: a morphism that
is both a monomorphism and an epimorphism is an isomorphism, and matches the components. -/
theorem isIso_iff_bijective {M N : GradedModuleCatB 𝒜} (f : M ⟶ N) :
    IsIso f ↔ Function.Bijective f.1 := by
  have h := mono_iff_injective_and_epi_iff_surjective f
  refine ⟨fun _ => ⟨h.1.1 inferInstance, h.2.1 inferInstance⟩, fun hf => ?_⟩
  have := h.1.2 hf.1
  have := h.2.2 hf.2
  exact isIso_of_mono_of_epi f

/-- The finitely generated graded modules over a Noetherian ring are an abelian category of
their own: kernels and cokernels of their morphisms are finitely generated, the kernel being
the elements sent to `0`, graded by the degrees of the source. -/
theorem finite_kernel_cokernel [IsNoetherianRing A] {M N : GradedModuleCatB 𝒜}
    [Module.Finite A M] [Module.Finite A N] (f : M ⟶ N) :
    (∃ (K : GradedModuleCatB 𝒜) (i : K ⟶ M), Module.Finite A K ∧ Function.Injective i.1 ∧
      (∀ x : M, f.1 x = 0 ↔ ∃ y, i.1 y = x) ∧ ∀ (n : ℤ) (y : K), y ∈ K.deg n ↔ i.1 y ∈ M.deg n) ∧
    ∃ (C : GradedModuleCatB 𝒜) (p : N ⟶ C), Module.Finite A C ∧ Function.Surjective p.1 ∧
      ∀ y : N, p.1 y = 0 ↔ ∃ x, f.1 x = y :=
  ⟨⟨kernelObj f, kernelι f, finite_kernelObj f, Subtype.coe_injective,
      fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩, fun _ _ => Iff.rfl⟩,
    cokernelObj f, cokernelπ f, finite_cokernelObj f, Submodule.mkQ_surjective _,
      fun y => cokernelπ_apply_eq_zero_iff f y⟩

end General

section Algebra

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- Over a graded algebra the homogeneous components of a graded module are stable under the
scalars of the base ring: they are submodules over the base ring. -/
theorem algebraMap_smul_mem_deg (M : GradedModuleCatB 𝒜) (c : k) {n : ℤ} {m : M}
    (hm : m ∈ M.deg n) : algebraMap k A c • m ∈ M.deg n := by
  have := M.smul_mem (SetLike.algebraMap_mem_graded 𝒜 c) hm
  rwa [zero_add] at this

end Algebra

section Laurent

open AddMonoidAlgebra

/-- Over the Laurent polynomials with integer coefficients, graded by the exponent, the
variable is an element of degree `1` of the regular module and of no other degree. -/
theorem single_mem_regular_deg_iff (n : ℤ) :
    (single (1 : ℤ) (1 : ℤ) : AddMonoidAlgebra ℤ ℤ) ∈
      (regular (grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ))).deg n ↔ n = 1 := by
  rw [mem_regular_deg, mem_grade_iff, coeff_single,
    Finsupp.support_single _ one_ne_zero, Finset.singleton_subset_singleton]
  exact eq_comm

/-- Multiplication by the variable is a linear endomorphism of the regular module over the
Laurent polynomials, but no morphism of graded modules sends `1` to the variable. -/
theorem not_exists_hom_regular_one :
    (∃ g : AddMonoidAlgebra ℤ ℤ →ₗ[AddMonoidAlgebra ℤ ℤ] AddMonoidAlgebra ℤ ℤ,
      g 1 = single (1 : ℤ) (1 : ℤ)) ∧
    ¬ ∃ f : regular (grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ)) ⟶ regular (grade ℤ),
      f.1 (1 : AddMonoidAlgebra ℤ ℤ) = single (1 : ℤ) (1 : ℤ) := by
  refine ⟨⟨LinearMap.toSpanSingleton _ _ (single (1 : ℤ) (1 : ℤ)), one_smul _ _⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h1 : (1 : AddMonoidAlgebra ℤ ℤ) ∈ (regular (grade ℤ)).deg 0 :=
    mem_regular_deg.2 (SetLike.GradedOne.one_mem (A := grade ℤ))
  have h2 := hom_mem_deg f h1
  rw [hf] at h2
  exact zero_ne_one ((single_mem_regular_deg_iff 0).1 h2)

end Laurent

section Concentrated

/-- A module placed in degree `d` has everything in degree `d` and only zero elsewhere. -/
theorem mem_concentrated_deg_iff {K : Type u} [Ring K] (V : Type u) [AddCommGroup V]
    [Module K V] (d n : ℤ) (x : V) :
    x ∈ (concentrated (K := K) V d).deg n ↔ n = d ∨ x = 0 := by
  by_cases h : n = d
  · subst h
    simp [mem_concentrated_deg_self]
  · simp [mem_concentrated_deg_of_ne h, h]

/-- There is no nonzero morphism between modules placed in different degrees. -/
theorem hom_concentrated_eq_zero_of_ne {K : Type u} [Ring K] (V W : Type u) [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] {d e : ℤ} (h : d ≠ e)
    (f : concentrated (K := K) V d ⟶ concentrated W e) : f = 0 :=
  hom_concentrated_eq_zero h f

/-- The rational numbers placed in degree `0` and in degree `1` are not isomorphic: the
grading is part of the object. -/
theorem not_nonempty_iso_concentrated :
    ¬ Nonempty (concentrated (K := ℚ) ℚ 0 ≅ concentrated (K := ℚ) ℚ 1) := by
  rintro ⟨i⟩
  have h0 : i.hom = 0 := hom_concentrated_eq_zero zero_ne_one i.hom
  have h1 := congrArg (fun f : concentrated (K := ℚ) ℚ 0 ⟶ concentrated (K := ℚ) ℚ 0 =>
    f.1 (1 : ℚ)) i.hom_inv_id
  rw [h0, Limits.zero_comp] at h1
  exact zero_ne_one (α := ℚ) h1

/-- No graded module with more than one element has all components equal to the whole
module. -/
theorem not_exists_deg_eq_top :
    ¬ ∃ M : GradedModuleCatB (trivialGrading ℤ), Nontrivial M ∧ ∀ n, M.deg n = ⊤ := by
  rintro ⟨M, hM, h⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  refine hx (eq_zero_of_mem_deg_of_mem_deg M (i := 0) (j := 1) zero_ne_one (x := x) ?_ ?_)
  · rw [h]; exact AddSubgroup.mem_top x
  · rw [h]; exact AddSubgroup.mem_top x

/-- Over a field with the trivial grading, a vector space placed in one degree is finitely
generated projective exactly when it is finite-dimensional. -/
theorem isFGProjective_concentrated_iff {K : Type u} [Field K] (V : Type u) [AddCommGroup V]
    [Module K V] (d : ℤ) :
    isFGProjective (trivialGrading K) (concentrated V d) ↔ Module.Finite K V := by
  exact ⟨fun h => h.1, fun h => ⟨h, (inferInstance : Module.Projective K V)⟩⟩

/-- Over the integers with the trivial grading, the free module of rank two placed in any
degree is finitely generated projective. -/
theorem isFGProjective_concentrated_free (d : ℤ) :
    isFGProjective (trivialGrading ℤ) (concentrated (Fin 2 → ℤ) d) :=
  ⟨(inferInstance : Module.Finite ℤ (Fin 2 → ℤ)),
    (inferInstance : Module.Projective ℤ (Fin 2 → ℤ))⟩

/-- The integers modulo `2`, a finitely generated module over the integers that is not
projective, do not form a finitely generated projective graded module. -/
theorem not_isFGProjective_zmod :
    ¬ isFGProjective (trivialGrading ℤ) (concentrated (ZMod 2) 0) := by
  rintro ⟨-, hp⟩
  obtain ⟨s, hs⟩ := (Module.projective_def (R := ℤ) (P := ZMod 2)).1 hp
  have h2 : (2 : ℤ) • s 1 = 0 := by
    rw [← map_smul]
    have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [this, map_zero]
  have h3 : s 1 = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact absurd h (by norm_num)
    · exact h
  have h4 := hs 1
  rw [h3, map_zero] at h4
  exact absurd h4 (by decide)

/-- A vector space of infinite dimension is projective but does not form a finitely generated
projective graded module. -/
theorem not_isFGProjective_finsupp :
    ¬ isFGProjective (trivialGrading ℚ) (concentrated (ℕ →₀ ℚ) 0) := by
  rintro ⟨hf, -⟩
  have hf' : Module.Finite ℚ (ℕ →₀ ℚ) := hf
  have : Finite ℕ := Module.Finite.finite_basis (R := ℚ) (M := ℕ →₀ ℚ) Finsupp.basisSingleOne
  exact not_finite ℕ

end Concentrated

end GradedModuleCatB.Sanity
