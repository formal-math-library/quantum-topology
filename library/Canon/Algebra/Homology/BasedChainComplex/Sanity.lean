import Canon.Algebra.Homology.BasedChainComplex
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

noncomputable section

namespace BasedChainComplex.Sanity

universe u

open CategoryTheory

variable {R : Type u} [Ring R]

/-- The based complex with `R^{r n}` in degree `n`, standard bases and zero differentials. -/
def ofRank (r : ℤ → ℕ) (hr : (Function.support r).Finite) : BasedChainComplex R where
  complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (r n) → Rᵐᵒᵖ)) (fun _ => 0)
    (fun _ => Limits.zero_comp)
  rank := r
  finite_support := hr
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (r n))

/-- The ranks of the two-term complex `R → R` in degrees `1` and `0`. -/
def twoTermRank (n : ℤ) : ℕ := if n = 0 ∨ n = 1 then 1 else 0

theorem twoTermRank_support : (Function.support twoTermRank).Finite :=
  (Set.toFinite {0, 1}).subset fun n hn => by
    by_contra h
    exact hn (if_neg h)

/-- The differential of the two-term complex: multiplication by `a` from degree `1` to degree
`0`, zero elsewhere. -/
def twoTermD (a : Rᵐᵒᵖ) (n : ℤ) :
    (Fin (twoTermRank (n + 1)) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (twoTermRank n) → Rᵐᵒᵖ) where
  toFun f := fun _ => if h : n = 0 then f ⟨0, by rw [h]; decide⟩ * a else 0
  map_add' f g := by
    funext i
    by_cases h : n = 0
    · simp [h, add_mul]
    · simp [h]
  map_smul' c f := by
    funext i
    by_cases h : n = 0
    · simp [h, mul_assoc]
    · simp [h]

/-- The two-term based complex `0 → R → R → 0` in degrees `1` and `0` whose differential is
multiplication by `a`, with the standard bases. For `R = ℤ[t, t⁻¹]` and `a = t - 1` it is the
cellular chain complex of the universal cover of the circle. -/
def twoTerm (a : Rᵐᵒᵖ) : BasedChainComplex R where
  complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (twoTermRank n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom (twoTermD a n)) (fun n => by
      refine ModuleCat.hom_ext (LinearMap.ext fun f => funext fun i => ?_)
      show twoTermD a n (twoTermD a (n + 1) f) i = 0
      by_cases h : n = 0
      · simp [twoTermD, h]
      · simp [twoTermD, h])
  rank := twoTermRank
  finite_support := twoTermRank_support
  basis n := Pi.basisFun Rᵐᵒᵖ (Fin (twoTermRank n))

/-- Property (free): each module of a based complex is free. -/
theorem free (C : BasedChainComplex R) (n : ℤ) : Module.Free Rᵐᵒᵖ (C.complex.X n) :=
  Module.Free.of_basis (C.basis n)

/-- Property (finite): each module of a based complex is finitely generated. -/
theorem finite (C : BasedChainComplex R) (n : ℤ) : Module.Finite Rᵐᵒᵖ (C.complex.X n) :=
  Module.Finite.of_basis (C.basis n)

/-- A module with a basis indexed by `Fin 0` is zero. -/
theorem subsingleton_of_rank_eq_zero (C : BasedChainComplex R) (n : ℤ) (h : C.rank n = 0) :
    Subsingleton (C.complex.X n) := by
  have : IsEmpty (Fin (C.rank n)) := by rw [h]; infer_instance
  exact (C.basis n).repr.toEquiv.subsingleton

/-- Property (bounded): only finitely many modules of a based complex are nonzero. -/
theorem finite_setOf_nontrivial (C : BasedChainComplex R) :
    {n : ℤ | Nontrivial (C.complex.X n)}.Finite :=
  C.finite_support.subset fun n (_ : Nontrivial (C.complex.X n)) h0 =>
    not_subsingleton _ (subsingleton_of_rank_eq_zero C n h0)

/-- Property (bounded, in the form of the definition): there is `N` with `C_n = 0` for all
`|n| ≥ N`. -/
theorem exists_forall_le_abs_subsingleton (C : BasedChainComplex R) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ |n| → Subsingleton (C.complex.X n) := by
  obtain ⟨N, hN⟩ := (C.finite_support.image fun n : ℤ => |n|).bddAbove
  refine ⟨N + 1, fun n hn => subsingleton_of_rank_eq_zero C n ?_⟩
  by_contra h
  have h1 : |n| ≤ N := hN ⟨n, h, rfl⟩
  omega

/-- Property: over a ring with invariant basis number the rank function of a based complex is
determined by its modules. -/
theorem rank_eq_of_linearEquiv [InvariantBasisNumber Rᵐᵒᵖ] (C D : BasedChainComplex R) (n : ℤ)
    (e : C.complex.X n ≃ₗ[Rᵐᵒᵖ] D.complex.X n) : C.rank n = D.rank n := by
  have h := mk_eq_mk_of_basis ((C.basis n).map e) (D.basis n)
  simpa using h

/-- The complex with `R` in every degree and zero differentials. -/
def unbounded (R : Type u) [Ring R] : ChainComplex (ModuleCat.{u} Rᵐᵒᵖ) ℤ :=
  ChainComplex.of (fun _ => ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) (fun _ => 0) (fun _ => Limits.zero_comp)

/-- Non-example: over a nonzero ring, the complex with `R` in every degree is the underlying
complex of no based complex. -/
theorem not_exists_complex_eq_unbounded [Nontrivial R] :
    ¬ ∃ C : BasedChainComplex R, C.complex = unbounded R := by
  rintro ⟨C, hC⟩
  have hfin := finite_setOf_nontrivial C
  have huniv : {n : ℤ | Nontrivial (C.complex.X n)} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hC]
    exact inferInstanceAs (Nontrivial Rᵐᵒᵖ)
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- Value: the ranks of the zero-differential complex are the prescribed ones. -/
theorem ofRank_rank (r : ℤ → ℕ) (hr : (Function.support r).Finite) :
    (ofRank (R := R) r hr).rank = r := rfl

/-- Example: every finitely supported rank function is that of a based complex. -/
theorem exists_rank_eq (r : ℤ → ℕ) (hr : (Function.support r).Finite) :
    ∃ C : BasedChainComplex R, C.rank = r := ⟨ofRank r hr, rfl⟩

/-- Value: the two-term complex has rank `1` in degrees `0` and `1` and rank `0` elsewhere. -/
theorem twoTerm_rank (a : Rᵐᵒᵖ) (n : ℤ) :
    (twoTerm a).rank n = if n = 0 ∨ n = 1 then 1 else 0 := rfl

/-- Value: the differential of the two-term complex from degree `1` to degree `0` multiplies
the coordinate by `a`. -/
theorem twoTerm_d_apply (a : Rᵐᵒᵖ) (f : Fin (twoTermRank 1) → Rᵐᵒᵖ) :
    ((twoTerm a).complex.d 1 0).hom f = fun _ => f ⟨0, by decide⟩ * a := by
  have h := ChainComplex.of_d (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (twoTermRank n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom (twoTermD a n)) 0
  have h2 : ((twoTerm a).complex.d 1 0).hom f = twoTermD a 0 f :=
    congrArg (fun φ => φ.hom f) h
  rw [h2]
  funext l
  simp [twoTermD]

/-- Value: the differentials of the two-term complex out of degrees other than `1` vanish. -/
theorem twoTerm_d_eq_zero (a : Rᵐᵒᵖ) (n : ℤ) (hn : n ≠ 0) :
    (twoTerm a).complex.d (n + 1) n = 0 := by
  have h := ChainComplex.of_d (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (twoTermRank n) → Rᵐᵒᵖ))
    (fun n => ModuleCat.ofHom (twoTermD a n)) n
  refine h.trans (ModuleCat.hom_ext (LinearMap.ext fun f => funext fun l => ?_))
  show twoTermD a n f l = 0
  simp [twoTermD, hn]

/-- Example: the based complex `ℤ → ℤ` with differential `2` is not acyclic: it is not exact in
degree `0`. So a based complex need not be acyclic. -/
theorem not_exactAt_twoTerm_two :
    ¬ (twoTerm (R := ℤ) (MulOpposite.op 2)).complex.ExactAt 0 := by
  intro h
  rw [HomologicalComplex.exactAt_iff' _ 1 0 (-1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at h
  obtain ⟨f, hf⟩ := h (fun _ => 1) (by
    have h0 := twoTerm_d_eq_zero (R := ℤ) (MulOpposite.op 2) (-1) (by decide)
    exact congrArg (fun φ => φ.hom (fun _ => (1 : ℤᵐᵒᵖ))) h0)
  have h1 := (twoTerm_d_apply (R := ℤ) (MulOpposite.op 2) f).symm.trans hf
  have h2 := congrArg MulOpposite.unop (congrFun h1 ⟨0, by decide⟩)
  simp only [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one] at h2
  omega

/-- The same complex with the basis of each `C_n` listed in another order. -/
def reorder (C : BasedChainComplex R) (σ : ∀ n, Equiv.Perm (Fin (C.rank n))) :
    BasedChainComplex R where
  complex := C.complex
  rank := C.rank
  finite_support := C.finite_support
  basis n := (C.basis n).reindex (σ n)

/-- Listing the bases in another order gives a based complex again, with the same modules and
differentials, the same ranks and the same set of basis elements in each degree: the indexing by
`Fin (rank n)` adds nothing to a chosen basis but the order in which it is listed. -/
theorem reorder_range (C : BasedChainComplex R) (σ : ∀ n, Equiv.Perm (Fin (C.rank n))) (n : ℤ) :
    (reorder C σ).complex = C.complex ∧ (reorder C σ).rank = C.rank ∧
      Set.range ((reorder C σ).basis n) = Set.range (C.basis n) :=
  ⟨rfl, rfl, (C.basis n).range_reindex (σ n)⟩

/-- Value: the `i`-th element of the reordered basis. Over a nonzero ring the two generators of
`R²` in the other order form a different based module. -/
theorem reorder_basis_apply (C : BasedChainComplex R) (σ : ∀ n, Equiv.Perm (Fin (C.rank n)))
    (n : ℤ) (i : Fin (C.rank n)) :
    (reorder C σ).basis n i = C.basis n ((σ n).symm i) :=
  (C.basis n).reindex_apply (σ n) i

/-- Non-example: over a nonzero ring, exchanging the two basis elements of `R²` in degree `0`
gives a based complex different from the one with the standard order. -/
theorem reorder_swap_ne [Nontrivial R] :
    ∃ (C : BasedChainComplex R) (σ : ∀ n, Equiv.Perm (Fin (C.rank n))) (n : ℤ)
      (i : Fin (C.rank n)), (reorder C σ).basis n i ≠ C.basis n i := by
  have hr : (Function.support fun n : ℤ => if n = 0 then 2 else 0).Finite :=
    (Set.finite_singleton 0).subset fun n hn => by
      by_contra h
      exact hn (if_neg h)
  refine ⟨ofRank (fun n => if n = 0 then 2 else 0) hr, fun n => finRotate _, 0, (0 : Fin 2), ?_⟩
  intro h
  have h2 : (finRotate 2).symm 0 = 0 :=
    ((ofRank (R := R) (fun n => if n = 0 then 2 else 0) hr).basis 0).injective
      ((reorder_basis_apply _ _ _ _).symm.trans h)
  exact absurd h2 (by decide)

end BasedChainComplex.Sanity

end
