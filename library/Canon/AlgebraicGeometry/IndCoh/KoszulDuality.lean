import Canon.AlgebraicGeometry.IndCoh.Singularities
import Canon.Lemmas.ComplementaryLemmas.ExteriorContraction
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.MvPolynomial.Homogeneous

universe u v w w' w''

open CategoryTheory TensorProduct

namespace SymmetricAlgebra

variable (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V]

/-- `Symᵏ V ⊆ Sym V`, the span of products of `k` elements of `V`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
abbrev sym (k : ℕ) : Submodule R (SymmetricAlgebra R V) := LinearMap.range (ι R V) ^ k

/-- A DG module over `Sym(V[-2])` (zero differential, `V` in degree `2`): a `Sym V`-module
`N = ⨁ grade n` (internal), with a `Sym V`-linear square-zero differential of degree `+1`, `V`
acting in degree `+2`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
structure DGModule (N : Type w) [AddCommGroup N] [Module (SymmetricAlgebra R V) N] [Module R N]
    [IsScalarTower R (SymmetricAlgebra R V) N] where
  /-- The degree-`n` part. -/
  grade : ℤ → Submodule R N
  isInternal : DirectSum.IsInternal grade
  /-- The differential. -/
  d : N →ₗ[SymmetricAlgebra R V] N
  d_comp_d : d ∘ₗ d = 0
  d_grade (n : ℤ) : (grade n).map (d.restrictScalars R) ≤ grade (n + 1)
  smul_grade (v : V) (n : ℤ) : ∀ x ∈ grade n, ι R V v • x ∈ grade (n + 2)

variable {R V} in
/-- A morphism of DG `Sym(V[-2])`-modules: a `Sym V`-linear chain map of degree `0`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
structure DGModule.Hom {N : Type w} {N' : Type w'} [AddCommGroup N]
    [Module (SymmetricAlgebra R V) N] [Module R N] [IsScalarTower R (SymmetricAlgebra R V) N]
    [AddCommGroup N'] [Module (SymmetricAlgebra R V) N'] [Module R N']
    [IsScalarTower R (SymmetricAlgebra R V) N'] (A : DGModule R V N) (A' : DGModule R V N') where
  /-- The underlying `Sym V`-linear map. -/
  toLinearMap : N →ₗ[SymmetricAlgebra R V] N'
  map_grade (n : ℤ) : (A.grade n).map (toLinearMap.restrictScalars R) ≤ A'.grade n
  comp_d : toLinearMap ∘ₗ A.d = A'.d ∘ₗ toLinearMap

variable {R V} in
/-- The cohomology `ker d / im d` of a DG `Sym(V[-2])`-module, a `Sym V`-module.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, Example 3.11, unnumbered.
Catalogue: rt-def-singular-support-5. -/
abbrev DGModule.cohomology {N : Type w} [AddCommGroup N] [Module (SymmetricAlgebra R V) N]
    [Module R N] [IsScalarTower R (SymmetricAlgebra R V) N] (A : DGModule R V N) :=
  LinearMap.ker A.d ⧸ (LinearMap.range A.d).comap (LinearMap.ker A.d).subtype

/-- `N ⊆ Spec Sym V = V` is conical Zariski-closed: the zero locus of homogeneous elements.
See more: Gaitsgory, *Recent progress in geometric Langlands theory*, §3.2.3, unnumbered.
Catalogue: rt-con-subcategories-mod-f-g-n-sym-indexed-conical-closed-n-v. -/
def IsConicalClosed (N : Set (PrimeSpectrum (SymmetricAlgebra R V))) : Prop :=
  ∃ s : Set (SymmetricAlgebra R V), (∀ p ∈ s, ∃ k, p ∈ sym R V k) ∧ N = PrimeSpectrum.zeroLocus s

end SymmetricAlgebra

namespace ExteriorAlgebra

variable (R : Type u) (W : Type v) [CommRing R] [AddCommGroup W] [Module R W]

/-- A DG module over `Sym(W[1]) = Λ(W)` (zero differential, `W` in degree `-1`): `M =
⨁ grade n`, a square-zero differential of degree `+1`, and `Λ(W)` acting with `W` of degree `-1`
anticommuting with `d` (the Leibniz rule for odd generators).
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
structure DGModule (M : Type w) [AddCommGroup M] [Module R M] where
  /-- The degree-`n` part. -/
  grade : ℤ → Submodule R M
  isInternal : DirectSum.IsInternal grade
  /-- The action of `Λ(W)`. -/
  act : ExteriorAlgebra R W →ₐ[R] Module.End R M
  /-- The differential. -/
  d : M →ₗ[R] M
  d_comp_d : d ∘ₗ d = 0
  d_grade (n : ℤ) : (grade n).map d ≤ grade (n + 1)
  act_grade (w : W) (n : ℤ) : (grade n).map (act (ι R w)) ≤ grade (n - 1)
  d_act (w : W) : d ∘ₗ act (ι R w) = -(act (ι R w) ∘ₗ d)

variable {R W}

/-- A morphism of DG `Sym(W[1])`-modules: a `Λ(W)`-linear chain map of degree `0`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
structure DGModule.Hom {M : Type w} {M' : Type w'} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] (A : DGModule R W M) (A' : DGModule R W M') where
  /-- The underlying linear map. -/
  toLinearMap : M →ₗ[R] M'
  map_grade (n : ℤ) : (A.grade n).map toLinearMap ≤ A'.grade n
  comp_d : toLinearMap ∘ₗ A.d = A'.d ∘ₗ toLinearMap
  comp_act (a : ExteriorAlgebra R W) : toLinearMap ∘ₗ A.act a = A'.act a ∘ₗ toLinearMap

/-- The identity morphism of a DG `Sym(W[1])`-module.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
def DGModule.Hom.id {M : Type w} [AddCommGroup M] [Module R M] (A : DGModule R W M) :
    A.Hom A where
  toLinearMap := LinearMap.id
  map_grade n := by rw [Submodule.map_id]
  comp_d := by rw [LinearMap.id_comp, LinearMap.comp_id]
  comp_act a := by rw [LinearMap.id_comp, LinearMap.comp_id]

/-- The composite of morphisms of DG `Sym(W[1])`-modules.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
def DGModule.Hom.comp {M : Type w} {M' : Type w'} {M'' : Type w''} [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M''] {A : DGModule R W M}
    {A' : DGModule R W M'} {A'' : DGModule R W M''} (g : A'.Hom A'') (f : A.Hom A') :
    A.Hom A'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_grade n := by
    rw [Submodule.map_comp]
    exact (Submodule.map_mono (f.map_grade n)).trans (g.map_grade n)
  comp_d := by
    rw [LinearMap.comp_assoc, f.comp_d, ← LinearMap.comp_assoc, g.comp_d, LinearMap.comp_assoc]
  comp_act a := by
    rw [LinearMap.comp_assoc, f.comp_act, ← LinearMap.comp_assoc, g.comp_act,
      LinearMap.comp_assoc]

/-- `M` is bounded below: `Mₙ = 0` for `n ≪ 0`.
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, Example 3.11, unnumbered.
Catalogue: rt-def-singular-support-5. -/
def DGModule.IsBoundedBelow {M : Type w} [AddCommGroup M] [Module R M] (A : DGModule R W M) :
    Prop :=
  ∃ n₀ : ℤ, ∀ n < n₀, A.grade n = ⊥

/-- The augmentation module `0 = R` of `Sym(W[1])`, in degree `0`, `W` acting by zero.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
def DGModule.augmentation : DGModule R W R where
  grade n := if n = 0 then ⊤ else ⊥
  isInternal := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨?_, ?_⟩
    · refine iSupIndep_def.2 fun i => ?_
      by_cases hi : i = 0
      · subst hi
        simp only [↓reduceIte, top_disjoint]
        exact iSup₂_eq_bot.2 fun j hj => if_neg hj
      · simp only [hi, ↓reduceIte, ne_eq, disjoint_bot_left]
    · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp only [↓reduceIte, le_refl]))
  act := (Algebra.ofId R (Module.End R R)).comp algebraMapInv
  d := 0
  d_comp_d := LinearMap.zero_comp _
  d_grade n := by simp only [Submodule.map_zero, bot_le]
  act_grade w n := by
    simp only [algebraMapInv, AlgHom.coe_comp, Function.comp_apply, lift_ι_apply,
      LinearMap.zero_apply, map_zero, Submodule.map_zero, bot_le]
  d_act w := by
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.ofId_apply, LinearMap.zero_comp,
      LinearMap.comp_zero, neg_zero]

variable {κ : Type*} [Fintype κ] (b : Module.Basis κ R W) {M : Type w} [AddCommGroup M]
  [Module R M]

/-- The Koszul duality functor `M ↦ Hom_{Sym(W[1])}(0, M)` on objects: `Sym(W^*) ⊗ M` with
differential `s ⊗ m ↦ s ⊗ dm + Σᵢ xᵢ s ⊗ bᵢ · m` and `Symᵏ(W^*) ⊗ M_j` in degree `j + 2k`, a DG
module over `Sym(W^*[-2])`; for `M = 0` it is `End(0) = Sym(W^*[-2])` with zero differential. On
morphisms it is `koszulDualMap`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def DGModule.koszulDual (A : DGModule R W M) :
    SymmetricAlgebra.DGModule R (Module.Dual R W)
      (SymmetricAlgebra R (Module.Dual R W) ⊗[R] M) where
  grade n := Submodule.span R {t | ∃ (k : ℕ) (s : SymmetricAlgebra R (Module.Dual R W)) (m : M),
    s ∈ SymmetricAlgebra.sym R _ k ∧ m ∈ A.grade (n - 2 * k) ∧ s ⊗ₜ m = t}
  isInternal := by
    classical
    have hS : DirectSum.IsInternal (SymmetricAlgebra.sym R (Module.Dual R W)) := by
      set e := SymmetricAlgebra.equivMvPolynomial b.dualBasis
      have h1 : (LinearMap.range (SymmetricAlgebra.ι R (Module.Dual R W))).map e.toLinearMap =
          MvPolynomial.homogeneousSubmodule κ R 1 := by
        rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, ← LinearMap.range_comp,
          LinearMap.range_eq_map, ← b.dualBasis.span_eq, Submodule.map_span, ← Set.range_comp]
        congr 1
        ext i
        simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, AlgEquiv.coe_toLinearEquiv,
          Set.mem_range, Function.comp_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply, e]
      have hk : (fun k => (SymmetricAlgebra.sym R (Module.Dual R W) k).map e.toLinearMap) =
          MvPolynomial.homogeneousSubmodule κ R := by
        ext1 k
        rw [← MvPolynomial.homogeneousSubmodule_one_pow, ← h1]
        exact Submodule.map_pow _ e.toAlgHom _
      have hM : DirectSum.IsInternal (MvPolynomial.homogeneousSubmodule κ R) :=
        haveI := MvPolynomial.decomposition (σ := κ) (R := R)
        DirectSum.Decomposition.isInternal _
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hM ⊢
      rw [← hk] at hM
      obtain ⟨hI, hS⟩ := hM
      refine ⟨(iSupIndep_map_orderIso_iff (Submodule.orderIsoMapComap e.toLinearEquiv)).1 hI, ?_⟩
      rw [← Submodule.map_iSup] at hS
      exact (Submodule.map_eq_top_iff (e := e.toLinearEquiv)).1 hS
    exact ComplementaryLemmas.isInternal_tmul 2 hS A.isInternal
  d := AlgebraTensorModule.map LinearMap.id A.d + ∑ i, AlgebraTensorModule.map
    (LinearMap.mul _ _ (SymmetricAlgebra.ι R _ (b.coord i))) (A.act (ι R (b i)))
  d_comp_d := by
    refine AlgebraTensorModule.ext fun s m => ?_
    have hdd (m : M) : A.d (A.d m) = 0 := by
      simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply] using
        LinearMap.congr_fun A.d_comp_d m
    have hda (w : W) (m : M) : A.d (A.act (ι R w) m) = -A.act (ι R w) (A.d m) := by
      simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.neg_apply] using
        LinearMap.congr_fun (A.d_act w) m
    have hee (w w' : W) (m : M) :
        A.act (ι R w) (A.act (ι R w') m) = -A.act (ι R w') (A.act (ι R w) m) := by
      have := congrArg (fun a => A.act a m) (ι_add_mul_swap (R := R) w w')
      simp only [map_add, map_mul, map_zero, LinearMap.add_apply, Module.End.mul_apply,
        LinearMap.zero_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    have hsq (w : W) (m : M) : A.act (ι R w) (A.act (ι R w) m) = 0 := by
      simpa only [map_mul, map_zero, Module.End.mul_apply, LinearMap.zero_apply] using
        congrArg (fun a => A.act a m) (ι_sq_zero (R := R) w)
    have key : ∑ i, ∑ j, (SymmetricAlgebra.ι R _ (b.coord j) *
        (SymmetricAlgebra.ι R _ (b.coord i) * s)) ⊗ₜ[R] A.act (ι R (b j)) (A.act (ι R (b i)) m) =
          0 := by
      rw [← Finset.sum_product']
      refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ h => ?_)
        (fun _ _ => by simp only [Finset.mem_product, Finset.mem_univ, Prod.fst_swap,
          Prod.snd_swap, and_self]) (fun _ _ => Prod.swap_swap _)
      · simp only [Prod.fst_swap, Prod.snd_swap]
        rw [mul_left_comm (SymmetricAlgebra.ι R _ (b.coord p.2)), hee (b p.1), tmul_neg,
          add_neg_cancel]
      · obtain ⟨i, j⟩ := p
        intro hp
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hp
        obtain ⟨rfl, -⟩ := hp
        exact h (by simp only [hsq, tmul_zero])
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      AlgebraTensorModule.map_tmul, LinearMap.id_apply, LinearMap.mul_apply', map_add, map_sum,
      hdd, hda, tmul_zero, tmul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, key,
      LinearMap.zero_apply]
    abel
  d_grade n := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨k, s, m, hs, hm, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      LinearMap.add_apply, LinearMap.sum_apply, AlgebraTensorModule.map_tmul,
      LinearMap.id_apply, LinearMap.mul_apply']
    refine add_mem (Submodule.subset_span ⟨k, s, _, hs, ?_, rfl⟩)
      (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨k + 1, _, _, ?_, ?_, rfl⟩)
    · convert A.d_grade _ (Submodule.mem_map_of_mem hm) using 2; ring
    · rw [SymmetricAlgebra.sym, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs
    · convert A.act_grade (b i) _ (Submodule.mem_map_of_mem hm) using 2; push_cast; ring
  smul_grade v n x hx := by
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨k, s, m, hs, hm, rfl⟩ := ht
      rw [smul_tmul', smul_eq_mul]
      refine Submodule.subset_span ⟨k + 1, _, m, ?_, ?_, rfl⟩
      · rw [SymmetricAlgebra.sym, pow_succ']
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs
      · convert hm using 2; push_cast; ring
    | zero => simp only [smul_zero, zero_mem]
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ r hx

/-- The Koszul duality functor on morphisms: a degree-`0` `Λ(W)`-linear chain map `f : M → M'`
goes to `1 ⊗ f : Sym(W^*) ⊗ M → Sym(W^*) ⊗ M'`, a chain map of DG `Sym(W^*[-2])`-modules.
See more: Ben-Zvi–Sakellaridis–Venkatesh, *Relative Langlands duality*, §13.3, unnumbered.
Catalogue: rt-con-koszul-duality-3. -/
noncomputable def DGModule.koszulDualMap {M' : Type w'} [AddCommGroup M'] [Module R M']
    {A : DGModule R W M} {A' : DGModule R W M'} (f : A.Hom A') :
    (A.koszulDual b).Hom (A'.koszulDual b) where
  toLinearMap := AlgebraTensorModule.map LinearMap.id f.toLinearMap
  map_grade n := by
    rw [Submodule.map_le_iff_le_comap, koszulDual, koszulDual, Submodule.span_le]
    rintro _ ⟨k, s, m, hs, hm, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.coe_restrictScalars,
      AlgebraTensorModule.map_tmul, LinearMap.id_apply]
    exact Submodule.subset_span ⟨k, s, _, hs, f.map_grade _ (Submodule.mem_map_of_mem hm), rfl⟩
  comp_d := by
    refine AlgebraTensorModule.ext fun s m => ?_
    have hd := LinearMap.congr_fun f.comp_d m
    have ha (a : ExteriorAlgebra R W) := LinearMap.congr_fun (f.comp_act a) m
    simp only [LinearMap.comp_apply] at hd ha
    simp only [koszulDual, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
      AlgebraTensorModule.map_tmul, LinearMap.id_apply, LinearMap.mul_apply', map_add, map_sum,
      hd, ha]

/-- The singular support `ss(M) ⊆ Spec Sym(W^*)` of a bounded-below DG `Sym(W[1])`-module `M`:
the support of the Koszul dual `Ext_{Λ}(0, M) = H^*(Hom(0, M))` as a module over
`Ext_Λ(0, 0) = Sym(W^*[-2])` (for bounded-below `M` the sum totalisation computes `RHom(0, M)`).
See more: Ben-Zvi–Nadler, *Betti geometric Langlands*, Example 3.11, unnumbered.
Catalogue: rt-def-singular-support-5. -/
def DGModule.singularSupport (A : DGModule R W M) (_hA : A.IsBoundedBelow) :
    Set (PrimeSpectrum (SymmetricAlgebra R (Module.Dual R W))) :=
  Module.support _ (A.koszulDual b).cohomology

/-- `A-mod^{f.g.}_N` for `A = Sym(W[1])` and `N ⊆ Spec Sym(W^*) = W` conical Zariski-closed: the
bounded-below DG modules with finitely generated (so bounded) cohomology and singular support
inside `N`.
See more: Gaitsgory, *Recent progress in geometric Langlands theory*, §3.2.3, unnumbered.
Catalogue: rt-con-subcategories-mod-f-g-n-sym-indexed-conical-closed-n-v. -/
def DGModule.IsFGWithSupport
    (N : {N // SymmetricAlgebra.IsConicalClosed R (Module.Dual R W) N}) (A : DGModule R W M)
    (hA : A.IsBoundedBelow) : Prop :=
  Module.Finite R (LinearMap.ker A.d ⧸ (LinearMap.range A.d).comap (LinearMap.ker A.d).subtype) ∧
    A.singularSupport b hA ⊆ N.1

end ExteriorAlgebra

namespace ComplementaryLemmas

section KoszulModule

variable {R : Type u} {W : Type v} [CommRing R] [AddCommGroup W] [Module R W]

/-- A DG module over the Koszul algebra of a linear form `φ` on `W`, that is over the exterior
algebra `Λ(W)` with `W` in degree `-1` and differential `φ : W → R`: a graded `R`-module with a
differential `d` of degree `1` and square zero and an action of `Λ(W)`, such that
`d (w m) + w (d m) = φ(w) m`. If `φ` sends the `j`-th basis vector of `R^τ` to `f_j`, the algebra is
that of the functions on the derived zero locus of the `f_j` in `Spec R`; for `φ = 0` these are the
DG modules over `Λ(W)` of `ExteriorAlgebra.DGModule`.

See more: arinkin-gaitsgory-singular-support, §6.3, p. 58, for the DG schemes `pt ×_V U` there. -/
structure KoszulModule (φ : Module.Dual R W) (M : Type w) [AddCommGroup M] [Module R M] where
  /-- The part of degree `n`. -/
  grade : ℤ → Submodule R M
  isInternal : DirectSum.IsInternal grade
  /-- The action of `Λ(W)`. -/
  act : ExteriorAlgebra R W →ₐ[R] Module.End R M
  /-- The differential. -/
  d : M →ₗ[R] M
  d_comp_d : d ∘ₗ d = 0
  d_grade (n : ℤ) : (grade n).map d ≤ grade (n + 1)
  act_grade (w : W) (n : ℤ) : (grade n).map (act (ExteriorAlgebra.ι R w)) ≤ grade (n - 1)
  d_act (w : W) : d ∘ₗ act (ExteriorAlgebra.ι R w) + act (ExteriorAlgebra.ι R w) ∘ₗ d =
    φ w • LinearMap.id

/-- A morphism of DG modules over a Koszul algebra: a linear map of degree `0` that commutes with
the differentials and with the action. -/
structure KoszulModule.Hom {φ : Module.Dual R W} {M : Type w} {M' : Type w'} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] (A : KoszulModule φ M)
    (A' : KoszulModule φ M') where
  /-- The underlying linear map. -/
  toLinearMap : M →ₗ[R] M'
  map_grade (n : ℤ) : (A.grade n).map toLinearMap ≤ A'.grade n
  comp_d : toLinearMap ∘ₗ A.d = A'.d ∘ₗ toLinearMap
  comp_act (a : ExteriorAlgebra R W) : toLinearMap ∘ₗ A.act a = A'.act a ∘ₗ toLinearMap

end KoszulModule

end ComplementaryLemmas

namespace AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]

/-- Let `Z = pt ×_V U` be the derived zero locus of the functions `f_j` on `U = 𝔸^σ`, `V = 𝔸^τ`. To
write down the restriction `i_{z,V}^! : IndCoh(Z) → IndCoh(G_{pt/V})`, `G_{pt/V} = pt ×_V pt`, one
needs the point `z` of `Z` and polynomials `g_ji` with `f_j = ∑ᵢ g_ji (x_i - z_i)`. The functor made
from them is `ComplementaryLemmas.KoszulModule.restrict`. It depends on `z` alone: two choices of the
`g_ji` give naturally isomorphic Koszul duals (`ComplementaryLemmas.KoszulDuality.nonempty_fiberIso`).

See more: arinkin-gaitsgory-singular-support, §6.3.2, p. 58. There `U` is any smooth scheme, and the
functor is the restriction along `i_{z,V} : G_{pt/V} → Z` on infinity-categories; here it is given
on DG modules, before equivalences are inverted, and `k` is any commutative ring. -/
structure RelativePointRestriction (f : τ → MvPolynomial σ k) where
  /-- The point `z`. -/
  point : σ → k
  /-- The polynomials `g_ji`. -/
  coeff : τ → σ → MvPolynomial σ k
  sum_coeff (j : τ) : ∑ i, coeff j i * (MvPolynomial.X i - MvPolynomial.C (point i)) = f j

end AlgebraicGeometry.QuasiSmooth

namespace ComplementaryLemmas.KoszulModule

open AlgebraicGeometry.QuasiSmooth

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]
  {f : τ → MvPolynomial σ k} {M : Type w} [AddCommGroup M] [Module k M]
  [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  (A : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)
  (P : RelativePointRestriction f)

/-- The differential `s ⊗ m ↦ ± s ⊗ dm + ∑ᵢ eᵢ s ⊗ (x_i - z_i) m` of `i_{z,V}^! M`, the sign being
the parity of `s`. -/
noncomputable def restrictD :
    ExteriorAlgebra k (σ → k) ⊗[k] M →ₗ[k] ExteriorAlgebra k (σ → k) ⊗[k] M :=
  TensorProduct.map CliffordAlgebra.involute.toLinearMap (A.d.restrictScalars k) +
    ∑ i, TensorProduct.map (LinearMap.mulLeft k (ExteriorAlgebra.ι k (Pi.basisFun k σ i)))
      (Algebra.lsmul k k M (MvPolynomial.X i - MvPolynomial.C (P.point i)))

/-- The differential of `i_{z,V}^! M` on a pure tensor. -/
theorem restrictD_tmul (s : ExteriorAlgebra k (σ → k)) (m : M) : A.restrictD P (s ⊗ₜ m) =
    CliffordAlgebra.involute s ⊗ₜ A.d m + ∑ i, (ExteriorAlgebra.ι k (Pi.basisFun k σ i) * s) ⊗ₜ
      ((MvPolynomial.X i - MvPolynomial.C (P.point i)) • m) := by
  simp only [restrictD, LinearMap.add_apply, map_tmul, AlgHom.toLinearMap_apply,
    LinearMap.restrictScalars_apply, LinearMap.sum_apply, LinearMap.mulLeft_apply,
    Algebra.lsmul_coe]

/-- The action `s ⊗ m ↦ ± s ⊗ w m - ∑ᵢ (eᵢ^* ⌋ s) ⊗ (∑ⱼ wⱼ g_ji) m` of `w ∈ k^τ` on
`i_{z,V}^! M`. -/
noncomputable def restrictAct :
    (τ → k) →ₗ[k] Module.End k (ExteriorAlgebra k (σ → k) ⊗[k] M) where
  toFun w := TensorProduct.map CliffordAlgebra.involute.toLinearMap
      ((A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j))).restrictScalars k) -
    ∑ i, TensorProduct.map (CliffordAlgebra.contractLeft (LinearMap.proj i))
      (Algebra.lsmul k k M (∑ j, MvPolynomial.C (w j) * P.coeff j i))
  map_add' w w' := by
    have h : A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C ((w + w') j)) =
        A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) +
          A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w' j)) := by
      rw [← map_add, ← map_add]
      exact congrArg (fun v => A.act (ExteriorAlgebra.ι _ v)) (funext fun j => map_add _ _ _)
    rw [h]
    refine TensorProduct.ext' fun s m => ?_
    simp only [map_add, LinearMap.sub_apply, LinearMap.add_apply, map_tmul, LinearMap.sum_apply,
      LinearMap.restrictScalars_apply, Algebra.lsmul_coe, Pi.add_apply, add_mul, tmul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' r w := by
    have h : A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C ((r • w) j)) =
        MvPolynomial.C (σ := σ) r • A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) := by
      rw [← map_smul, ← map_smul]
      exact congrArg (fun v => A.act (ExteriorAlgebra.ι _ v))
        (funext fun j => map_mul MvPolynomial.C _ _)
    have hg (i : σ) : ∑ j, MvPolynomial.C ((r • w) j) * P.coeff j i =
        MvPolynomial.C r * ∑ j, MvPolynomial.C (w j) * P.coeff j i := by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]
    refine TensorProduct.ext' fun s m => ?_
    simp only [h, hg, LinearMap.sub_apply, LinearMap.smul_apply, map_tmul, LinearMap.sum_apply,
      LinearMap.restrictScalars_apply, Algebra.lsmul_coe, mul_smul, RingHom.id_apply]
    simp only [← MvPolynomial.algebraMap_eq, algebraMap_smul, tmul_smul, ← Finset.smul_sum,
      smul_sub]

/-- The action of `w ∈ k^τ` on `i_{z,V}^! M` on a pure tensor. -/
theorem restrictAct_tmul (w : τ → k) (s : ExteriorAlgebra k (σ → k)) (m : M) :
    A.restrictAct P w (s ⊗ₜ m) =
      CliffordAlgebra.involute s ⊗ₜ A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j)) m -
        ∑ i, CliffordAlgebra.contractLeft (LinearMap.proj i) s ⊗ₜ
          ((∑ j, MvPolynomial.C (w j) * P.coeff j i) • m) := by
  simp only [restrictAct, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, map_tmul,
    AlgHom.toLinearMap_apply, LinearMap.restrictScalars_apply, LinearMap.sum_apply,
    Algebra.lsmul_coe]

/-- The action of `w ∈ k^τ` has square zero. -/
theorem restrictAct_sq (w : τ → k) : A.restrictAct P w * A.restrictAct P w = 0 := by
  refine TensorProduct.ext' fun s m => ?_
  have hsq (v : τ → MvPolynomial σ k) :
      A.act (ExteriorAlgebra.ι _ v) (A.act (ExteriorAlgebra.ι _ v) m) = 0 := by
    simpa only [map_mul, map_zero, Module.End.mul_apply, LinearMap.zero_apply] using
      congrArg (fun a => A.act a m) (ExteriorAlgebra.ι_sq_zero v)
  simp only [Module.End.mul_apply, restrictAct_tmul, map_sub, map_sum, hsq, tmul_zero, zero_sub,
    Finset.sum_sub_distrib, map_smul, contractLeft_involute, neg_tmul, Finset.sum_neg_distrib]
  rw [sum_sum_eq_zero_of_skew _ (fun i => ?_) (fun i j => ?_)]
  · simp only [sub_zero, neg_neg, sub_self, LinearMap.zero_apply]
  · rw [CliffordAlgebra.contractLeft_contractLeft, zero_tmul]
  · rw [CliffordAlgebra.contractLeft_comm, neg_tmul, smul_smul, smul_smul, mul_comm]

/-- The differential of `i_{z,V}^! M` has square zero. -/
theorem restrictD_comp_restrictD : A.restrictD P ∘ₗ A.restrictD P = 0 := by
  refine TensorProduct.ext' fun s m => ?_
  have hdd : A.d (A.d m) = 0 := LinearMap.congr_fun A.d_comp_d m
  simp only [LinearMap.comp_apply, restrictD_tmul, map_add, map_sum, hdd, tmul_zero, zero_add,
    map_mul, map_smul, Finset.sum_add_distrib, LinearMap.zero_apply]
  rw [sum_sum_eq_zero_of_skew _ (fun i => ?_) (fun i j => ?_), add_zero, ← Finset.sum_add_distrib]
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [ExteriorAlgebra.ι, CliffordAlgebra.involute_ι, neg_mul, neg_tmul, add_neg_cancel]
  · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_tmul]
  · rw [← mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _),
      neg_mul, neg_tmul, smul_smul, smul_smul, mul_comm (_ - _)]

/-- The differential of `i_{z,V}^! M` anticommutes with the action of `w ∈ k^τ`. -/
theorem restrictD_comp_restrictAct (w : τ → k) :
    A.restrictD P ∘ₗ A.restrictAct P w = -(A.restrictAct P w ∘ₗ A.restrictD P) := by
  classical
  refine TensorProduct.ext' fun s m => ?_
  set a := A.act (ExteriorAlgebra.ι _ fun j => MvPolynomial.C (w j))
  have hda : A.d (a m) + a (A.d m) = (∑ j, MvPolynomial.C (w j) * f j) • m := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, Fintype.linearCombination_apply, smul_eq_mul] using
      LinearMap.congr_fun (A.d_act fun j => MvPolynomial.C (w j)) m
  have hf : ∑ i, (∑ j, MvPolynomial.C (w j) * P.coeff j i) *
      (MvPolynomial.X i - MvPolynomial.C (P.point i)) = ∑ j, MvPolynomial.C (w j) * f j := by
    simp only [Finset.sum_mul, ← P.sum_coeff, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hcon (i l : σ) : CliffordAlgebra.contractLeft (LinearMap.proj i)
      (ExteriorAlgebra.ι k (Pi.basisFun k σ l) * s) = (if l = i then s else 0) -
        ExteriorAlgebra.ι k (Pi.basisFun k σ l) *
          CliffordAlgebra.contractLeft (LinearMap.proj i) s := by
    rw [ExteriorAlgebra.ι, CliffordAlgebra.contractLeft_ι_mul, LinearMap.proj_apply,
      Pi.basisFun_apply, Pi.single_apply]
    simp only [ite_smul, one_smul, zero_smul, eq_comm]
  have hinv (l : σ) : CliffordAlgebra.involute (ExteriorAlgebra.ι k (Pi.basisFun k σ l) * s) =
      -(ExteriorAlgebra.ι k (Pi.basisFun k σ l) * CliffordAlgebra.involute s) := by
    rw [map_mul, ExteriorAlgebra.ι, CliffordAlgebra.involute_ι, neg_mul]
  have h1 : ∑ i, ∑ l, (ExteriorAlgebra.ι k (Pi.basisFun k σ l) *
      CliffordAlgebra.contractLeft (LinearMap.proj i) s) ⊗ₜ[k]
        ((MvPolynomial.X l - MvPolynomial.C (P.point l)) •
          (∑ j, MvPolynomial.C (w j) * P.coeff j i) • m) =
      ∑ l, ∑ i, (ExteriorAlgebra.ι k (Pi.basisFun k σ l) *
        CliffordAlgebra.contractLeft (LinearMap.proj i) s) ⊗ₜ[k]
          ((∑ j, MvPolynomial.C (w j) * P.coeff j i) •
            (MvPolynomial.X l - MvPolynomial.C (P.point l)) • m) := by
    rw [Finset.sum_comm]
    simp only [smul_smul, mul_comm (MvPolynomial.X _ - _)]
  have h2 : ∑ l, ∑ i, (if l = i then s else 0) ⊗ₜ[k]
      ((∑ j, MvPolynomial.C (w j) * P.coeff j i) •
        (MvPolynomial.X l - MvPolynomial.C (P.point l)) • m) = s ⊗ₜ A.d (a m) +
        s ⊗ₜ a (A.d m) := by
    simp only [ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← tmul_add, hda, ← tmul_sum, ← hf, Finset.sum_smul]
    simp only [smul_smul]
  rw [LinearMap.neg_apply, eq_neg_iff_add_eq_zero]
  simp only [LinearMap.comp_apply, restrictD_tmul, restrictAct_tmul, map_sub,
    map_add, map_sum, map_smul, hcon, hinv, contractLeft_involute, sub_tmul, neg_tmul,
    CliffordAlgebra.involute_involute, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [h1, h2]
  abel

/-- The functor `i_{z,V}^! : IndCoh(Z) → IndCoh(G_{pt/V})` on objects, `Z = pt ×_V U` the derived
zero locus of `f` in `U = 𝔸^σ`, `V = 𝔸^τ`. A DG module `M` over the functions on `Z` goes to the
complex of maps to `M` from the Koszul resolution of `z`, which is `Λ(k^σ) ⊗ M` with `Λᵖ` in degree
`p`. The exterior algebra `Λ(k^τ)` of functions on `G_{pt/V}` acts on it through its map to the
functions on the resolution.

See more: arinkin-gaitsgory-singular-support, §6.3.2, p. 58. -/
noncomputable def restrict :
    ExteriorAlgebra.DGModule k (τ → k) (ExteriorAlgebra k (σ → k) ⊗[k] M) where
  grade n := Submodule.span k {t | ∃ (p : ℕ) (s : ExteriorAlgebra k (σ → k)) (m : M),
    s ∈ ⋀[k]^p (σ → k) ∧ m ∈ A.grade (n - p) ∧ s ⊗ₜ m = t}
  isInternal := by
    have h := isInternal_tmul 1 (DirectSum.Decomposition.isInternal fun p : ℕ => ⋀[k]^p (σ → k))
      (ℳ := fun n => (A.grade n).restrictScalars k) A.isInternal
    simp only [one_mul] at h
    exact h
  act := ExteriorAlgebra.lift k ⟨A.restrictAct P, A.restrictAct_sq P⟩
  d := A.restrictD P
  d_comp_d := A.restrictD_comp_restrictD P
  d_grade n := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, s, m, hs, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, restrictD_tmul]
    refine add_mem (Submodule.subset_span ⟨p, _, _, involute_mem hs, ?_, rfl⟩)
      (Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨p + 1, _, _, ?_, ?_, rfl⟩)
    · convert A.d_grade _ (Submodule.mem_map_of_mem hm) using 2
      ring
    · rw [ExteriorAlgebra.exteriorPower, pow_succ']
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hs
    · convert Submodule.smul_mem _ (MvPolynomial.X i - MvPolynomial.C (P.point i)) hm using 2
      push_cast
      ring
  act_grade w n := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨p, s, m, hs, hm, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ExteriorAlgebra.lift_ι_apply, restrictAct_tmul]
    refine sub_mem (Submodule.subset_span ⟨p, _, _, involute_mem hs, ?_, rfl⟩)
      (Submodule.sum_mem _ fun i _ => ?_)
    · convert A.act_grade _ _ (Submodule.mem_map_of_mem hm) using 2
      ring
    · obtain _ | p := p
      · rw [contractLeft_eq_zero _ hs, zero_tmul]
        exact zero_mem _
      · refine Submodule.subset_span ⟨p, _, _, contractLeft_mem _ hs, ?_, rfl⟩
        convert Submodule.smul_mem _ (∑ j, MvPolynomial.C (w j) * P.coeff j i) hm using 2
        push_cast
        ring
  d_act w := by
    rw [ExteriorAlgebra.lift_ι_apply]
    exact A.restrictD_comp_restrictAct P w

variable {A} {M' : Type w'} [AddCommGroup M'] [Module k M'] [Module (MvPolynomial σ k) M']
  [IsScalarTower k (MvPolynomial σ k) M']
  {A' : KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}

/-- The functor `i_{z,V}^! : IndCoh(Z) → IndCoh(G_{pt/V})` on morphisms: `φ : M → M'` goes to
`s ⊗ m ↦ s ⊗ φ(m)`.

See more: arinkin-gaitsgory-singular-support, §6.3.2, p. 58. -/
noncomputable def restrictMap (φ : A.Hom A') : (A.restrict P).Hom (A'.restrict P) where
  toLinearMap := (φ.toLinearMap.restrictScalars k).lTensor _
  map_grade n := by
    rw [Submodule.map_le_iff_le_comap, restrict, Submodule.span_le]
    rintro _ ⟨p, s, m, hs, hm, rfl⟩
    exact Submodule.subset_span ⟨p, s, _, hs, φ.map_grade _ (Submodule.mem_map_of_mem hm), rfl⟩
  comp_d := by
    refine TensorProduct.ext' fun s m => ?_
    have h := LinearMap.congr_fun φ.comp_d m
    simp only [LinearMap.comp_apply] at h
    simp only [restrict, LinearMap.comp_apply, restrictD_tmul, map_add, map_sum,
      LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, h, map_smul]
  comp_act a := by
    induction a using ExteriorAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.comp_smul,
        LinearMap.smul_comp, LinearMap.comp_id, LinearMap.id_comp]
    | ι w =>
      refine TensorProduct.ext' fun s m => ?_
      have h (v : τ → MvPolynomial σ k) :=
        LinearMap.congr_fun (φ.comp_act (ExteriorAlgebra.ι _ v)) m
      simp only [LinearMap.comp_apply] at h
      simp only [restrict, ExteriorAlgebra.lift_ι_apply, LinearMap.comp_apply, restrictAct_tmul,
        map_sub, map_sum, LinearMap.lTensor_tmul, LinearMap.restrictScalars_apply, h, map_smul]
    | mul a b ha hb =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
        ha, LinearMap.comp_assoc, hb, LinearMap.comp_assoc]
    | add a b ha hb =>
      rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

end ComplementaryLemmas.KoszulModule

namespace AlgebraicGeometry.QuasiSmooth

section KoszulFiber

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype σ] [Fintype τ]
  {f : τ → MvPolynomial σ k} (P : RelativePointRestriction f) {M : Type w} [AddCommGroup M]
  [Module k M] [Module (MvPolynomial σ k) M] [IsScalarTower k (MvPolynomial σ k) M]
  {M' : Type w'} [AddCommGroup M'] [Module k M'] [Module (MvPolynomial σ k) M']
  [IsScalarTower k (MvPolynomial σ k) M']
  (A : ComplementaryLemmas.KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M)
  {A' : ComplementaryLemmas.KoszulModule (Fintype.linearCombination (MvPolynomial σ k) f) M'}

/-- The functor `(6.6) : IndCoh(Z) → V[-2]-mod` on objects: `i_{z,V}^!` followed by Koszul
duality `IndCoh(G_{pt/V}) ≃ Sym(V[-2])-mod` (`V ≅ k^τ` by the standard basis).

See more: arinkin-gaitsgory-singular-support, §6.3.4, equation (6.6), p. 59. -/
noncomputable def RelativePointRestriction.koszulFiber :=
  (A.restrict P).koszulDual (Pi.basisFun k τ)

variable {A}

/-- The functor `(6.6) : IndCoh(Z) → V[-2]-mod` on morphisms: Koszul duality applied to
`i_{z,V}^! φ`.

See more: arinkin-gaitsgory-singular-support, §6.3.4, equation (6.6), p. 59. -/
noncomputable def RelativePointRestriction.koszulFiberMap (φ : A.Hom A') :
    (P.koszulFiber A).Hom (P.koszulFiber A') :=
  ExteriorAlgebra.DGModule.koszulDualMap _ (ComplementaryLemmas.KoszulModule.restrictMap P φ)

end KoszulFiber

variable {k : Type u} [CommRing k] {σ τ : Type v} [Fintype τ] {f : τ → MvPolynomial σ k}
  {E : Type w} [Category.{w'} E] [Preadditive E] [HasShift E ℤ]

/-- The functor `(6.4) : IndCoh(Z) → V[-2]-mod` in cohomology: for `F = H⁰ ∘ i_z^{enh,!}`, the
generator `y_j` of `V[-2]`, acting on `IndCoh(Z)` by the cohomological operator `Id → [2]` (the Lie
algebra map `V[-2] → T_z(Z)[-1]`), acts on `H^n(i_z^! M) = F(M[n])` in degree `+2`.
See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves*, §6.3.1, equation (6.4).
Catalogue: rt-con-functor-indcoh-v-2-mod-via-lie-algebra-map-v-2-t-z-1. -/
def CohomologicalOperators.enhancedFiberAction (d : CohomologicalOperators f E)
    (F : E ⥤ ModuleCat.{w''} k) (M : E) (j : τ) (n : ℤ) : F.obj (M⟦n⟧) ⟶ F.obj (M⟦n + 2⟧) :=
  F.map ((d.op j).app (M⟦n⟧) ≫ (shiftFunctorAdd' E n 2 (n + 2) rfl).inv.app M)

end AlgebraicGeometry.QuasiSmooth
