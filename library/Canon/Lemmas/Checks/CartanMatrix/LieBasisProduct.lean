import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Products of semisimple Lie algebras and their bases

Mathlib's `LieAlgebra.Basis` is a system of Chevalley generators of a Lie algebra, with its Cartan
matrix.  The generators of two Lie algebras are together generators of their product, whose Cartan
matrix has two blocks.

## Main definitions and results

* `Checks.LieBasis.reindex`: other names for the indices of a basis.
* `Checks.LieBasis.prod`: the basis of a product.
* `Checks.LieBasis.hasTrivialRadical_prod`: a product of semisimple Lie algebras is semisimple.
-/

open LieAlgebra Set

noncomputable section

namespace Checks.LieBasis

variable {ι κ R L M : Type*} [Finite ι] [Finite κ] [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing M] [LieAlgebra R M] {H : LieSubalgebra R L} {N : LieSubalgebra R M}

/-- Other names for the indices of a basis. -/
def reindex (e : ι ≃ κ) (b : Basis ι H) : Basis κ H where
  A := b.A.submatrix e.symm e.symm
  h := b.h ∘ e.symm
  e := b.e ∘ e.symm
  f := b.f ∘ e.symm
  cartan_eq_lieSpan := by rw [e.symm.surjective.range_comp]; exact b.cartan_eq_lieSpan
  span_ef := by
    rw [e.symm.surjective.range_comp, e.symm.surjective.range_comp]
    exact b.span_ef
  linInd := b.linInd.comp _ e.symm.injective
  nondegen := by
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite κ
    classical
    rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.det_submatrix_equiv_self,
      ← Matrix.nondegenerate_iff_det_ne_zero]
    exact b.nondegen
  sl2 i := b.sl2 _
  lie_h_h i j := b.lie_h_h _ _
  lie_h_e i j := b.lie_h_e _ _
  lie_h_f i j := b.lie_h_f _ _
  lie_e_f_ne i j hij := b.lie_e_f_ne _ _ (e.symm.injective.ne hij)

/-- The generators of the first factor and those of the second, as elements of the product. -/
def gen (u : ι → L) (v : κ → M) : ι ⊕ κ → L × M :=
  Sum.elim (fun i => (u i, 0)) fun j => (0, v j)

/-- **The basis of a product** of Lie algebras: the generators of both factors. -/
def prod (b : Basis ι H) (c : Basis κ N) :
    Basis (ι ⊕ κ) (LieSubalgebra.lieSpan R (L × M) (range (gen b.h c.h))) where
  A := Matrix.fromBlocks b.A 0 0 c.A
  h := gen b.h c.h
  e := gen b.e c.e
  f := gen b.f c.f
  cartan_eq_lieSpan := rfl
  span_ef := by
    set S := LieSubalgebra.lieSpan R (L × M) (range (gen b.e c.e) ∪ range (gen b.f c.f))
    have h₁ : (⊤ : LieSubalgebra R L) ≤ S.comap (LieHom.inl R L M) := by
      rw [← b.span_ef, LieSubalgebra.lieSpan_le]
      rintro - (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨Sum.inl i, rfl⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨Sum.inl i, rfl⟩)
    have h₂ : (⊤ : LieSubalgebra R M) ≤ S.comap (LieHom.inr R L M) := by
      rw [← c.span_ef, LieSubalgebra.lieSpan_le]
      rintro - (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inl ⟨Sum.inr i, rfl⟩)
      · exact LieSubalgebra.subset_lieSpan (Or.inr ⟨Sum.inr i, rfl⟩)
    refine eq_top_iff.2 fun x _ => ?_
    have h := add_mem (S := LieSubalgebra R (L × M)) (s := S)
      (h₁ (LieSubalgebra.mem_top (R := R) x.1)) (h₂ (LieSubalgebra.mem_top (R := R) x.2))
    exact (Prod.ext (add_zero _).symm (zero_add _).symm : x = (x.1, 0) + (0, x.2)) ▸ h
  linInd := linearIndependent_inl_union_inr' b.linInd c.linInd
  nondegen := by
    have := Fintype.ofFinite ι
    have := Fintype.ofFinite κ
    classical
    have hb := b.nondegen
    have hc := c.nondegen
    rw [Matrix.nondegenerate_iff_det_ne_zero] at hb hc ⊢
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hb hc
  sl2 i := by
    obtain i | i := i
    · exact ⟨fun h => (b.sl2 i).h_ne_zero (congrArg Prod.fst h),
        Prod.ext (b.sl2 i).lie_e_f (lie_self _), Prod.ext (b.sl2 i).lie_h_e_nsmul (by simp [gen]),
        Prod.ext (b.sl2 i).lie_h_f_nsmul (by simp [gen])⟩
    · exact ⟨fun h => (c.sl2 i).h_ne_zero (congrArg Prod.snd h),
        Prod.ext (lie_self _) (c.sl2 i).lie_e_f, Prod.ext (by simp [gen]) (c.sl2 i).lie_h_e_nsmul,
        Prod.ext (by simp [gen]) (c.sl2 i).lie_h_f_nsmul⟩
  lie_h_h i j := by
    obtain i | i := i <;> obtain j | j := j
    · exact Prod.ext (b.lie_h_h i j) (lie_self _)
    · exact Prod.ext (lie_zero _) (zero_lie _)
    · exact Prod.ext (zero_lie _) (lie_zero _)
    · exact Prod.ext (lie_self _) (c.lie_h_h i j)
  lie_h_e i j := by
    obtain i | i := i <;> obtain j | j := j
    · exact Prod.ext (b.lie_h_e i j) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (c.lie_h_e i j)
  lie_h_f i j := by
    obtain i | i := i <;> obtain j | j := j
    · exact Prod.ext (b.lie_h_f i j) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (by simp [gen])
    · exact Prod.ext (by simp [gen]) (c.lie_h_f i j)
  lie_e_f_ne i j hij := by
    obtain i | i := i <;> obtain j | j := j
    · exact Prod.ext (b.lie_e_f_ne i j fun h => hij (congrArg _ h)) (lie_self _)
    · exact Prod.ext (lie_zero _) (zero_lie _)
    · exact Prod.ext (zero_lie _) (lie_zero _)
    · exact Prod.ext (lie_self _) (c.lie_e_f_ne i j fun h => hij (congrArg _ h))

/-- The image of an abelian ideal in a semisimple Lie algebra is zero. -/
theorem le_ker_of_isLieAbelian [HasTrivialRadical R M] {f : L →ₗ⁅R⁆ M}
    (hf : Function.Surjective f) {I : LieIdeal R L} (hI : IsLieAbelian I) : I ≤ f.ker := by
  refine LieIdeal.map_eq_bot_iff.1
    ((hasTrivialRadical_iff_no_abelian_ideals R M).1 inferInstance _ ⟨?_⟩)
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨x', rfl⟩ := LieIdeal.mem_map_of_surjective hf hx
  obtain ⟨y', rfl⟩ := LieIdeal.mem_map_of_surjective hf hy
  have h : ⁅(x' : L), (y' : L)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero I I x' y')
  exact Subtype.ext ((f.map_lie _ _).symm.trans ((congrArg f h).trans f.map_zero))

/-- **A product of semisimple Lie algebras is semisimple.** -/
theorem hasTrivialRadical_prod [HasTrivialRadical R L] [HasTrivialRadical R M] :
    HasTrivialRadical R (L × M) :=
  (hasTrivialRadical_iff_no_abelian_ideals R (L × M)).2 fun _ hI =>
    (LieSubmodule.eq_bot_iff _).2 fun _ hx =>
      Prod.ext (le_ker_of_isLieAbelian (LieHom.fst_surjective) hI hx)
        (le_ker_of_isLieAbelian (LieHom.snd_surjective) hI hx)

end Checks.LieBasis
