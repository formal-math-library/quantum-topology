/-
The line bundles of the negatives of the simple roots of a torsor with a reduction.
-/
import Canon.Lemmas.ComplementaryLemmas.LineBundleGenerator
import Canon.Lemmas.ComplementaryLemmas.SplitOper

/-!
# The line bundles of the simple roots are determined

On the trivial torsor of a split reductive group over a connected affine scheme, with its trivial
reduction to a Borel subgroup, the part of degree `-1` of the symmetries is a sum of line bundles
stable under the Borel subgroup in only one way, up to the names of the summands: the torus acts on
the lines of the negatives of the simple roots by different characters.

## Main results

* `ComplementaryLemmas.SplitOper.exists_equiv_rootKernel`: the line bundles are determined.
-/

noncomputable section

open TensorProduct HopfAlgebra RootPairing

universe u v w

namespace ComplementaryLemmas.SplitOper

open Coefficients RootFiltration TrivialTorsor
  AlgebraicGeometry.AffineGroupScheme.ConnectedExample

attribute [local instance] faithfullyFlat

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [CharZero k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {ι : Type v} [Finite ι]
  {Y : Type u} [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y}
  (F : RootDecomposition φ R) (b : R.Base) {A : Type w} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k H]

/-- The root vector of the negative of a simple root, as a symmetry. -/
def negVec (i : ι) : Derivation k (A ⊗[k] H) (A ⊗[k] H) :=
  field ((1 : A) ⊗ₜ F.rootVec (R.reflectionPerm i i), 0)

omit [CharZero k] [Module.Free ℤ X] [Finite ι] [Algebra.FiniteType k H] in
theorem smul_negVec (i : ι) (a : A) :
    a • negVec F (A := A) i = field (a ⊗ₜ F.rootVec (R.reflectionPerm i i), 0) := by
  rw [negVec, ← map_smul, Prod.smul_mk, smul_zero, smul_tmul', smul_eq_mul, mul_one]

/-- A symmetry of degree at least `-1`, without its part of degree `-1`. -/
theorem field_sub_sum_mem {x : A ⊗[k] PointDerivation k H} (hx : x ∈ (lower F b).baseChange A)
    (d : Derivation k A A) : field (x, d) - ∑ i : b.support, coefficient F A i x • negVec F i ∈
      reductionModule (torsor k A H) (reductionIdeal F b A) := by
  have h : ∑ i : b.support, coefficient F A i x • negVec F i =
      field (∑ i : b.support, coefficient F A i x ⊗ₜ F.rootVec (R.reflectionPerm i i), 0) := by
    simp only [smul_negVec, ← map_sum]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h, ← map_sub, Prod.mk_sub_mk, field_mem_reductionModule, mem_borelSubalgebra_baseChange_iff]
  refine ⟨sub_mem hx (sum_mem fun i _ ↦ tmul_rootVec_mem F b i.2 _), fun i hi ↦ ?_⟩
  rw [map_sub, map_sum, Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj ↦ ?_) (by simp),
    coefficient_tmul_rootVec, if_pos rfl, sub_self]
  rw [coefficient_tmul_rootVec, if_neg fun h ↦ hj (Subtype.ext h.symm)]

/-- The torus separates the lines of the negatives of the simple roots. -/
theorem smul_negVec_mem {K : Submodule A (Derivation k (A ⊗[k] H) (A ⊗[k] H))}
    (hK : ∀ y ∈ borelModule (torsor k A H) (reductionIdeal F b A), ∀ x ∈ K, ⁅y, x⁆ ∈ K) {i j : ι}
    (hij : i ≠ j) {a c : A} (h : a • negVec F i - c • negVec F j ∈ K) : a • negVec F i ∈ K := by
  obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) (R.root.injective.ne hij)
  have h0 : Lie.Derivation.ofDerivation (PointDerivation k H) (0 : Derivation k A A) = 0 :=
    map_zero _
  have ht (i : ι) (a : A) : ⁅(1 : A) ⊗ₜ[k] torusLie φ l, a ⊗ₜ[k] F.rootVec (R.reflectionPerm i i)⁆ =
      (-l (R.root i)) • (a ⊗ₜ[k] F.rootVec (R.reflectionPerm i i)) := by
    rw [LieAlgebra.ExtendScalars.bracket_tmul, F.lie_torus, root_reflectionPerm,
      reflection_apply_self, map_neg, one_mul, tmul_smul]
  rw [smul_negVec, smul_negVec, ← map_sub, Prod.mk_sub_mk, sub_zero] at h
  have h1 := hK _ ((mem_borelModule F b).2 ⟨(1 : A) ⊗ₜ[k] torusLie φ l,
    Submodule.tmul_mem_baseChange_of_mem _ (F.torusLie_mem_borelSubalgebra b l), rfl⟩) _ h
  have hsub (t x y : A ⊗[k] PointDerivation k H) : ⁅t, x - y⁆ = ⁅t, x⁆ - ⁅t, y⁆ :=
    map_sub (LieAlgebra.ad A (A ⊗[k] PointDerivation k H) t) x y
  rw [lie_field, h0, LieDerivation.zero_apply, LieDerivation.zero_apply, add_zero, sub_zero, lie_self,
    hsub, ht, ht] at h1
  have h2 := add_mem (K.smul_mem (algebraMap k A (l (R.root j))) h) h1
  rw [← map_smul, ← map_add] at h2
  rw [smul_negVec]
  have h3 := K.smul_mem (algebraMap k A (l (R.root j) - l (R.root i))⁻¹) h2
  rw [← map_smul] at h3
  convert h3 using 2
  refine Prod.ext ?_ (by simp)
  change _ = algebraMap k A _ • (algebraMap k A _ • (_ - _) + (_ - _))
  rw [algebraMap_smul, algebraMap_smul, eq_inv_smul_iff₀ (sub_ne_zero.2 hl.symm)]
  module

variable [ConnectedSpace (PrimeSpectrum A)]

/-- The line bundles of the negatives of the simple roots are determined. -/
theorem exists_eq_rootKernel {κ : Type*}
    (S : OperStructure (torsor k A H) (F.borelIdeal b) κ) (hS : S.ideal = reductionIdeal F b A)
    (i : κ) : ∃ j ∈ b.support, S.rootKernel i = rootKernel F b A j := by
  obtain ⟨h₁, h₂, h₃, J, h₄, K, h₅, h₆, h₇, h₈, h₉⟩ := S
  obtain rfl : J = _ := hS
  have hN : reductionModule (torsor k A H) (reductionIdeal F b A) ≤ K i := fun D hD ↦ by
    refine (h₈ D ?_).1 hD i
    obtain ⟨x, d, rfl⟩ := exists_field_eq hD.1
    exact (field_mem_minusOneModule F b).2 ((mem_borelSubalgebra_baseChange_iff F b).1
      ((field_mem_reductionModule F b).1 hD)).1
  have := LineBundleGenerator.exists_generator_quotient (h₇ i) (ι := b.support)
    (w := fun j ↦ negVec F j)
    (fun j ↦ (field_mem_minusOneModule F b).2 (tmul_rootVec_mem F b j.2 1))
    (fun D hD ↦ by
      obtain ⟨x, hx, d, rfl⟩ := exists_field_eq_of_mem_minusOneModule F b hD
      exact ⟨fun i ↦ coefficient F A i x, hN (field_sub_sum_mem F b hx d)⟩)
    fun j l hjl a c h ↦ smul_negVec_mem F b (h₆ i) (fun h ↦ hjl (Subtype.ext h)) h
  obtain ⟨j, hj, hj'⟩ := this
  refine ⟨j, j.2, ?_⟩
  have key {x : A ⊗[k] PointDerivation k H} (hx : x ∈ (lower F b).baseChange A)
      (d : Derivation k A A) : field (x, d) ∈ K i ↔ coefficient F A j x = 0 := by
    have h1 := hN (field_sub_sum_mem F b hx d)
    have h2 : field (x, d) ∈ K i ↔ ∑ l : b.support, coefficient F A l x • negVec F l ∈ K i :=
      ⟨fun h ↦ by simpa using sub_mem h h1, fun h ↦ by simpa using add_mem h1 h⟩
    classical
    rw [h2, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), (K i).add_mem_iff_left (sum_mem
      fun l hl ↦ (K i).smul_mem _ (hj l (Finset.ne_of_mem_erase hl)))]
    exact ⟨hj' _, fun h ↦ by rw [h, zero_smul]; exact zero_mem _⟩
  ext D
  constructor
  · intro hD
    obtain ⟨x, hx, d, rfl⟩ := exists_field_eq_of_mem_minusOneModule F b (h₅ i hD)
    rw [field_mem_rootKernel, mem_lowerWithout_baseChange_iff]
    exact ⟨hx, (key hx d).1 hD⟩
  · rintro ⟨⟨x, d⟩, hx, rfl⟩
    have hx := (mem_lowerWithout_baseChange_iff F b).1 hx.1
    exact (key hx.1 d).2 hx.2

theorem negVec_mem_rootKernel_iff {i j : ι} (hj : j ∈ b.support) :
    negVec F j ∈ rootKernel F b A i ↔ j ≠ i := by
  classical
  have := ((connectedSpace_primeSpectrum_iff A).1 ‹_›).1
  rw [negVec, field_mem_rootKernel, mem_lowerWithout_baseChange_iff,
    and_iff_right (tmul_rootVec_mem F b hj 1), coefficient_tmul_rootVec]
  rcases eq_or_ne i j with rfl | h <;> simp [*, Ne.symm]

/-- **The line bundles are determined** up to the names of the simple roots. -/
theorem exists_equiv_rootKernel {κ : Type*}
    (S : OperStructure (torsor k A H) (F.borelIdeal b) κ) (hS : S.ideal = reductionIdeal F b A) :
    ∃ e : κ ≃ b.support, ∀ i, S.rootKernel i = rootKernel F b A (e i) := by
  classical
  choose e he h using exists_eq_rootKernel F b S hS
  have hmem {j : ι} (hj : j ∈ b.support) : negVec F j ∈ minusOneModule (torsor k A H) S.ideal :=
    hS ▸ (field_mem_minusOneModule F b).2 (tmul_rootVec_mem F b hj 1)
  refine ⟨.ofBijective (fun i ↦ ⟨e i, he i⟩) ⟨fun i j hij ↦ ?_, fun j ↦ ?_⟩, h⟩
  · have hij : e i = e j := congrArg Subtype.val hij
    by_contra hne
    obtain ⟨y, -, hy⟩ := S.exists_sub_mem fun l ↦ if l = i then ⟨negVec F (e i), hmem (he i)⟩ else 0
    have h1 := hy i
    have h2 := hy j
    rw [if_pos rfl] at h1
    rw [if_neg (Ne.symm hne), h j, ← hij, ← h i] at h2
    have h3 := sub_mem h2 h1
    rw [Submodule.coe_zero, sub_zero, sub_sub_cancel, h, negVec_mem_rootKernel_iff F b (he i)] at h3
    exact h3 rfl
  · by_contra! hne
    have h1 : negVec F j ∈ reductionModule (torsor k A H) S.ideal :=
      (S.mem_iff _ (hmem j.2)).2 fun i ↦ by
        rw [h, negVec_mem_rootKernel_iff F b j.2]
        exact fun h ↦ hne i (Subtype.ext h.symm)
    have h2 : (1 : A) = 0 := by
      rw [hS, negVec, field_mem_reductionModule, mem_borelSubalgebra_baseChange_iff] at h1
      simpa only [coefficient_tmul_rootVec, if_true] using h1.2 j j.2
    have := ((connectedSpace_primeSpectrum_iff A).1 ‹_›).1
    exact one_ne_zero h2

end ComplementaryLemmas.SplitOper
