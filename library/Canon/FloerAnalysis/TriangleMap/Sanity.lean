/-
Tests for the triangle map and for filtered maps on tensor products.
-/
import Canon.FloerAnalysis.TriangleMap
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.FloerAnalysis.TensorComplex
import Canon.Lemmas.FloerAnalysis.Triangle.ConstantTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterPair
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.StraightTriangleCount
import Canon.Lemmas.FloerAnalysis.Triangle.TensorInterval
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# Tests for the triangle map

* The differential of a tensor product has its Leibniz values and squares to zero; for two
  intervals it is computed on the basis.  Chain maps and homotopies pass to tensor products, the
  field is a unit, and for graded complexes it is the signed differential of Mathlib.
* A map does not raise the level exactly when it respects the two filtrations.  Identities and
  composites are filtered chain maps; a map that raises a level or does not commute is not one.
  On sums of generators largest levels are compared, not the largest with the smallest.
* Filtered homotopy is an equivalence relation, is equality without differentials, and changes
  no cycle by more than a boundary.  The identity of an interval is homotopic to zero exactly
  when the homotopy may keep the level.
* For graded complexes a homotopy may be taken of degree one, and a filtered chain map that keeps
  the grading is one for levels that record the degree with both signs.  So the two notions give
  back filtered chain homotopy equivalence of `GridConcordance.FilteredComplex`s, whose tensor
  product has the differential and the levels of this file.
* On the quarter of the unit disc, with the complex structure, there is exactly one rigid triangle
  when the basepoints are outside, so that the map sends `0 ⊗ i` to `1`; one basepoint inside
  leaves none.  With two curves in each family the same holds on two disjoint copies of the quarter.
  The constant triangle at the common point of three lines, of index `-1`, is holomorphic and avoids
  the basepoint but is not rigid.
* For three straight circles on the torus two rigid triangles avoid one basepoint, so that the map
  is zero; a second basepoint leaves one of them.
-/

namespace FloerAnalysis
namespace TriangleMapSanity

open TensorInterval
open scoped TensorProduct Manifold ContDiff Real

noncomputable section

/-! ### The differential and the levels of a tensor product -/

section Tensor

variable {M N : Type*} [AddCommMonoid M] [Module (ZMod 2) M] [AddCommMonoid N] [Module (ZMod 2) N]
  (δ : M →ₗ[ZMod 2] M) (δ' : N →ₗ[ZMod 2] N)

/-- The values on pure tensors. -/
theorem tensorDifferential_tmul (m : M) (n : N) :
    tensorDifferential δ δ' (m ⊗ₜ n) = δ m ⊗ₜ n + m ⊗ₜ δ' n := by
  simp [tensorDifferential]

/-- The differential of a tensor product of complexes squares to zero. -/
theorem tensorDifferential_squared (h : δ ∘ₗ δ = 0) (h' : δ' ∘ₗ δ' = 0) :
    tensorDifferential δ δ' ∘ₗ tensorDifferential δ δ' = 0 := by
  refine TensorProduct.ext' fun m n => ?_
  have hm : δ (δ m) = 0 := LinearMap.congr_fun h m
  have hn : δ' (δ' n) = 0 := LinearMap.congr_fun h' n
  have hcast : ∀ a : M ⊗[ZMod 2] N, a + a = 0 := fun a => by
    rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rw [LinearMap.comp_apply, tensorDifferential_tmul, map_add, tensorDifferential_tmul,
    tensorDifferential_tmul, hm, hn, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  simpa using hcast _

variable {M' N' : Type*} [AddCommGroup M'] [Module (ZMod 2) M'] [AddCommMonoid N']
  [Module (ZMod 2) N'] {δ δ'} {ε : M' →ₗ[ZMod 2] M'} {ε' : N' →ₗ[ZMod 2] N'}
  {f f' h : M →ₗ[ZMod 2] M'} {g : N →ₗ[ZMod 2] N'}

/-- The tensor product of two chain maps is a chain map. -/
theorem tensorDifferential_map (hf : ε ∘ₗ f = f ∘ₗ δ) (hg : ε' ∘ₗ g = g ∘ₗ δ') :
    tensorDifferential ε ε' ∘ₗ TensorProduct.map f g =
      TensorProduct.map f g ∘ₗ tensorDifferential δ δ' := by
  refine TensorProduct.ext' fun m n => ?_
  have hm : ε (f m) = f (δ m) := LinearMap.congr_fun hf m
  have hn : ε' (g n) = g (δ' n) := LinearMap.congr_fun hg n
  simp [tensorDifferential_tmul, hm, hn]

/-- Homotopic chain maps of the first factor give homotopic chain maps of the products. -/
theorem tensorDifferential_homotopy (hf : f - f' = ε ∘ₗ h + h ∘ₗ δ) (hg : ε' ∘ₗ g = g ∘ₗ δ') :
    TensorProduct.map f g - TensorProduct.map f' g =
      tensorDifferential ε ε' ∘ₗ TensorProduct.map h g +
        TensorProduct.map h g ∘ₗ tensorDifferential δ δ' := by
  refine TensorProduct.ext' fun m n => ?_
  have hm : f m - f' m = ε (h m) + h (δ m) := LinearMap.congr_fun hf m
  have hn : ε' (g n) = g (δ' n) := LinearMap.congr_fun hg n
  have h2 : ∀ a : M' ⊗[ZMod 2] N', a + a = 0 := fun a => by
    rw [← two_smul (ZMod 2) a, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    tensorDifferential_tmul, map_add, hn, ← TensorProduct.sub_tmul, hm, TensorProduct.add_tmul]
  rw [add_add_add_comm, h2, add_zero]

/-- The field with zero differential is the unit of the tensor product. -/
theorem tensorDifferential_unit (z : M ⊗[ZMod 2] ZMod 2) :
    TensorProduct.rid (ZMod 2) M (tensorDifferential δ 0 z) = δ (TensorProduct.rid (ZMod 2) M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul m a => simp [tensorDifferential_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- For graded complexes it is the differential of their tensor product, whose signs
`d ⊗ 1 + (-1)^i 1 ⊗ d` disappear over the field with two elements. -/
theorem tensorDifferential_graded {I : Type} [AddMonoid I] [DecidableEq I] {c : ComplexShape I}
    [c.TensorSigns] (K L : HomologicalComplex (ModuleCat.{0} (ZMod 2)) c) (z) :
    tensorSumEquiv K L (tensorDifferential (sumDifferential K) (sumDifferential L) z) =
      sumDifferential (K.tensorObj L) (tensorSumEquiv K L z) :=
  tensorSumEquiv_differential K L z

end Tensor

/-- The square of two intervals: the corner `0 ⊗ 0` goes to both middle generators, each of these
to `1 ⊗ 1`. -/
theorem tensorDifferential_square :
    tensorDifferential interval interval ((gens.tensorProduct gens) (0, 0)) =
        (gens.tensorProduct gens) (1, 0) + (gens.tensorProduct gens) (0, 1) ∧
      tensorDifferential interval interval ((gens.tensorProduct gens) (1, 0)) =
        (gens.tensorProduct gens) (1, 1) ∧
      tensorDifferential interval interval ((gens.tensorProduct gens) (0, 1)) =
        (gens.tensorProduct gens) (1, 1) := by
  obtain ⟨h0, h1⟩ := interval_apply
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Module.Basis.tensorProduct_apply, tensorDifferential_tmul, h0, h1]

/-- The square has a boundary: the differential of two intervals is not zero. -/
theorem tensorDifferential_square_ne_zero :
    tensorDifferential interval interval ((gens.tensorProduct gens) (0, 0)) ≠ 0 := by
  rw [tensorDifferential_square.1]
  intro h
  have := congrArg (fun x => (gens.tensorProduct gens).repr x (1, 0)) h
  simp at this

/-- The level of a tensor, with unlike levels on the two factors. -/
theorem tensorLevel_values :
    tensorLevel (fun i : Fin 2 => if i = 0 then (1 / 3 : ℚ) else 5)
        (fun j : Fin 3 => (j : ℚ) * 7) (0, 2) = 43 / 3 ∧
      tensorLevel (fun i : Fin 2 => if i = 0 then (1 / 3 : ℚ) else 5)
        (fun j : Fin 3 => (j : ℚ) * 7) (1, 0) = 5 := by
  simp [tensorLevel]; norm_num

/-- The level does not depend on the order or the bracketing of the factors. -/
theorem tensorLevel_comm_assoc {ι κ ν : Type*} (A : ι → ℚ) (B : κ → ℚ) (C : ν → ℚ) (i : ι)
    (j : κ) (l : ν) :
    tensorLevel A B (i, j) = tensorLevel B A (j, i) ∧
      tensorLevel (tensorLevel A B) C ((i, j), l) =
        tensorLevel A (tensorLevel B C) (i, (j, l)) := by
  simp [tensorLevel, add_comm, add_left_comm]

/-! ### Filtered chain maps -/

section Filtered

variable {ι G G' Γ M : Type*} [Preorder Γ] [AddCommMonoid M] [Module (ZMod 2) M]
  {e : Module.Basis ι (ZMod 2) M} {A : ι → Γ} {A' : G → Γ} {A'' : G' → Γ}
  {δ : M →ₗ[ZMod 2] M} {δ' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {δ'' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- Not to raise the level means to map every step of the filtration into that step. -/
theorem doesNotRaiseLevel_iff_span {f : M →ₗ[ZMod 2] (G →₀ ZMod 2)} :
    DoesNotRaiseLevel e A A' f ↔
      ∀ c : Γ, Submodule.map f (Submodule.span (ZMod 2) (e '' {i | A i ≤ c})) ≤
        Finsupp.supported (ZMod 2) (ZMod 2) {y | A' y ≤ c} := by
  refine ⟨fun h c => ?_, fun h i y hy => ?_⟩
  · rw [Submodule.map_span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact fun y hy => (h i y hy).trans hi
  · have := h (A i) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i, le_rfl, rfl⟩))
    exact this hy

/-- On a single generator it is the comparison of all levels in the image with all levels in the
argument, and on sums that of the largest levels. -/
theorem doesNotRaiseLevel_iff_sums {f : M →ₗ[ZMod 2] (G →₀ ZMod 2)} :
    (DoesNotRaiseLevel e A A' f ↔
        ∀ i, ∀ y ∈ (f (e i)).support, ∀ j ∈ (e.repr (e i)).support, A' y ≤ A j) ∧
      (DoesNotRaiseLevel e A A' f ↔
        ∀ a, ∀ y ∈ (f a).support, ∃ j ∈ (e.repr a).support, A' y ≤ A j) := by
  classical
  have hi : ∀ i j, j ∈ (e.repr (e i)).support ↔ j = i := fun i j => by
    rw [e.repr_self, Finsupp.support_single i one_ne_zero, Finset.mem_singleton]
  refine ⟨by simp only [hi, forall_eq, DoesNotRaiseLevel], fun h a y hy => ?_, fun h i y hy => ?_⟩
  · have ha : f a = ∑ j ∈ (e.repr a).support, e.repr a j • f (e j) := by
      conv_lhs => rw [← e.linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum,
        map_sum]
      simp only [map_smul]
    rw [ha] at hy
    obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
    exact ⟨j, hj, h j y (Finsupp.support_smul hy)⟩
  · obtain ⟨j, hj, hle⟩ := h (e i) y hy
    exact (hi i j).1 hj ▸ hle

/-- A filtered chain map commutes with the differentials and keeps the filtration. -/
theorem isFilteredChainMap_iff {f : M →ₗ[ZMod 2] (G →₀ ZMod 2)} :
    IsFilteredChainMap e A A' δ δ' f ↔ (∀ m, δ' (f m) = f (δ m)) ∧
      ∀ c : Γ, Submodule.map f (Submodule.span (ZMod 2) (e '' {i | A i ≤ c})) ≤
        Finsupp.supported (ZMod 2) (ZMod 2) {y | A' y ≤ c} := by
  rw [IsFilteredChainMap, doesNotRaiseLevel_iff_span, LinearMap.ext_iff]
  rfl

/-- The composite of filtered chain maps is one. -/
theorem isFilteredChainMap_comp {f : M →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {g : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} (hf : IsFilteredChainMap e A A' δ δ' f)
    (hg : IsFilteredChainMap Finsupp.basisSingleOne A' A'' δ' δ'' g) :
    IsFilteredChainMap e A A'' δ δ'' (g ∘ₗ f) := by
  rw [isFilteredChainMap_iff] at *
  refine ⟨fun m => by simp [hg.1, hf.1], fun c => ?_⟩
  rw [Submodule.map_comp]
  refine (Submodule.map_mono (hf.2 c)).trans ?_
  rw [Finsupp.supported_eq_span_single]
  exact hg.2 c

/-- The zero map is a filtered chain map. -/
theorem isFilteredChainMap_zero : IsFilteredChainMap e A A' δ δ' 0 :=
  ⟨by ext; simp, fun i y hy => absurd hy (by simp)⟩

end Filtered

/-- The identity keeps a filtration, also one with all levels equal. -/
theorem isFilteredChainMap_id (A : Fin 2 → ℚ) :
    IsFilteredChainMap gens A A interval interval LinearMap.id := by
  refine ⟨rfl, fun i y hy => ?_⟩
  rw [LinearMap.id_apply, gens, Finsupp.coe_basisSingleOne, Finsupp.mem_support_single] at hy
  rw [hy.1]

/-- To compare every level in the image of a sum with every level in the sum would be too much: the
identity of the interval, whose generators have two levels, is filtered but fails it on their sum. -/
theorem isFilteredChainMap_id_not_all_levels :
    IsFilteredChainMap gens dropLevel dropLevel interval interval LinearMap.id ∧
      ¬ ∀ a : Fin 2 →₀ ZMod 2, ∀ y ∈ (LinearMap.id (R := ZMod 2) a).support,
        ∀ j ∈ (gens.repr a).support, dropLevel y ≤ dropLevel j := by
  refine ⟨isFilteredChainMap_id dropLevel, fun h => ?_⟩
  have := h (gens 0 + gens 1) 0 (by simp [gens]) 1 (by simp [gens])
  norm_num [dropLevel] at this

/-- The identity into higher levels is not filtered. -/
theorem not_isFilteredChainMap_raised :
    ¬ IsFilteredChainMap gens dropLevel (fun i => dropLevel i + 1) interval interval
      LinearMap.id := by
  intro h
  have := h.2 0 0 (by simp [gens])
  norm_num [dropLevel] at this

/-- A map that does not commute with the differentials is not a chain map. -/
theorem not_isFilteredChainMap_projection :
    ¬ IsFilteredChainMap gens (fun _ => (0 : ℚ)) (fun _ => (0 : ℚ)) interval interval
      projection := by
  intro h
  have := congrArg (fun x => x 1) (LinearMap.congr_fun h.1 (gens 0))
  simp [gens, interval, projection] at this

/-! ### Filtered homotopy -/

section Homotopy

variable {ι G Γ M : Type*} [Preorder Γ] [AddCommGroup M] [Module (ZMod 2) M]
  {e : Module.Basis ι (ZMod 2) M} {A : ι → Γ} {A' : G → Γ}
  {δ : M →ₗ[ZMod 2] M} {δ' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {f f' f'' : M →ₗ[ZMod 2] (G →₀ ZMod 2)}

/-- Every map is homotopic to itself. -/
theorem homotopic_refl : AreFilteredHomotopic e A A' δ δ' f f :=
  ⟨0, fun i y hy => absurd hy (by simp), LinearMap.ext fun m => by simp⟩

/-- The relation is symmetric. -/
theorem homotopic_symm (h : AreFilteredHomotopic e A A' δ δ' f f') :
    AreFilteredHomotopic e A A' δ δ' f' f := by
  obtain ⟨k, hk, he⟩ := h
  refine ⟨-k, fun i y hy => hk i y (by simpa using hy), ?_⟩
  refine LinearMap.ext fun m => ?_
  have hm := LinearMap.congr_fun he m
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at hm
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
    map_neg, ← neg_add, ← hm, neg_sub]

/-- The relation is transitive. -/
theorem homotopic_trans (h : AreFilteredHomotopic e A A' δ δ' f f')
    (h' : AreFilteredHomotopic e A A' δ δ' f' f'') :
    AreFilteredHomotopic e A A' δ δ' f f'' := by
  classical
  obtain ⟨k, hk, he⟩ := h
  obtain ⟨k', hk', he'⟩ := h'
  refine ⟨k + k', fun i y hy => ?_, ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hy) with h | h
    exacts [hk i y h, hk' i y h]
  · rw [LinearMap.comp_add, LinearMap.add_comp, ← sub_add_sub_cancel f f' f'', he, he']
    abel

/-- Without differentials homotopic maps are equal. -/
theorem homotopic_zero_iff : AreFilteredHomotopic e A A' 0 0 f f' ↔ f = f' := by
  refine ⟨?_, fun h => h ▸ homotopic_refl⟩
  rintro ⟨k, -, he⟩
  exact sub_eq_zero.1 (by simpa using he)

/-- On a cycle homotopic maps differ by a boundary. -/
theorem sub_mem_range_of_homotopic (h : AreFilteredHomotopic e A A' δ δ' f f') {m : M}
    (hm : δ m = 0) : f m - f' m ∈ LinearMap.range δ' := by
  obtain ⟨k, -, he⟩ := h
  refine ⟨k m, ?_⟩
  have := LinearMap.congr_fun he m
  simpa [hm] using this.symm

end Homotopy

/-- With all levels equal the interval is contractible. -/
theorem homotopic_id_zero :
    AreFilteredHomotopic gens (fun _ => (0 : ℚ)) (fun _ => (0 : ℚ)) interval interval
      LinearMap.id 0 := by
  refine ⟨contraction, fun _ _ _ => le_rfl, ?_⟩
  refine gens.ext fun i => ?_
  fin_cases i <;> simp [gens, interval, contraction]

/-- When the differential drops the level the identity is not filtered homotopic to zero. -/
theorem not_homotopic_id_zero :
    ¬ AreFilteredHomotopic gens dropLevel dropLevel interval interval LinearMap.id 0 := by
  rintro ⟨k, hk, he⟩
  have h1 := congrArg (fun x => x 1) (LinearMap.congr_fun he (gens 1))
  have h0 : k (gens 1) 0 = 0 := by
    by_contra hne
    have := hk 1 0 (Finsupp.mem_support_iff.2 hne)
    norm_num [dropLevel] at this
  simp [interval_apply.2, interval_apply_one, h0] at h1
  simp [gens] at h1

/-! ### Graded complexes -/

section Graded

open GridConcordance (FilteredComplex)

variable {G G' Γ : Type*} [Preorder Γ] {A : G → Γ} {A' : G' → Γ} {n : G → ℤ} {n' : G' → ℤ}
  {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {δ' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {f f' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- With the degree recorded in the levels with both signs, a filtered chain map is one that keeps
the degree of every generator. -/
theorem isFilteredChainMap_graded_iff :
    IsFilteredChainMap Finsupp.basisSingleOne (fun x => (A x, n x, -n x))
        (fun y => (A' y, n' y, -n' y)) δ δ' f ↔
      IsFilteredChainMap Finsupp.basisSingleOne A A' δ δ' f ∧
        ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, n' y = n x := by
  simp only [IsFilteredChainMap, DoesNotRaiseLevel, Finsupp.coe_basisSingleOne, Prod.mk_le_mk]
  refine ⟨fun ⟨hc, h⟩ => ⟨⟨hc, fun x y hy => (h x y hy).1⟩, fun x y hy => ?_⟩,
    fun ⟨⟨hc, h⟩, hn⟩ => ⟨hc, fun x y hy => ⟨h x y hy, by simp [hn x y hy]⟩⟩⟩
  have := (h x y hy).2
  omega

/-- For graded complexes and maps of degree zero, filtered homotopic means joined by a filtered
homotopy of degree one. -/
theorem homotopic_iff_graded
    (hδ : ∀ x, ∀ y ∈ (δ (Finsupp.single x 1)).support, n y = n x - 1)
    (hδ' : ∀ x, ∀ y ∈ (δ' (Finsupp.single x 1)).support, n' y = n' x - 1)
    (hf : ∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, n' y = n x)
    (hf' : ∀ x, ∀ y ∈ (f' (Finsupp.single x 1)).support, n' y = n x) :
    AreFilteredHomotopic Finsupp.basisSingleOne A A' δ δ' f f' ↔
      ∃ h : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2),
        (∀ x, ∀ y ∈ (h (Finsupp.single x 1)).support, A' y ≤ A x ∧ n' y = n x + 1) ∧
          f - f' = δ' ∘ₗ h + h ∘ₗ δ := by
  classical
  simp only [AreFilteredHomotopic, DoesNotRaiseLevel, Finsupp.coe_basisSingleOne]
  refine ⟨?_, fun ⟨h, hh, he⟩ => ⟨h, fun x y hy => (hh x y hy).1, he⟩⟩
  rintro ⟨h, hh, he⟩
  set h₁ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2) := Finsupp.linearCombination (ZMod 2)
    fun x => (h (Finsupp.single x 1)).filter fun y => n' y = n x + 1 with hh₁
  refine ⟨h₁, fun x y hy => ?_, Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_⟩
  · rw [hh₁, Finsupp.linearCombination_single, one_smul, Finsupp.support_filter,
      Finset.mem_filter] at hy
    exact ⟨hh x y hy.1, hy.2⟩
  -- the part of degree one of `h` on chains of degree `m`
  have hmap : ∀ (m : ℤ) (v : G →₀ ZMod 2), v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {z | n z = m} →
      h₁ v = (h v).filter fun y => n' y = m + 1 := by
    intro m v hv
    rw [Finsupp.supported_eq_span_single] at hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨z, hz, rfl⟩ := hv
      rw [hh₁, Finsupp.linearCombination_single, one_smul]
      simp only [Set.mem_ofPred_eq] at hz
      rw [hz]
    | zero => simp [Finsupp.filter_zero]
    | add v w _ _ ev ew => rw [map_add, map_add, ev, ew, Finsupp.filter_add]
    | smul a v _ ev => rw [map_smul, map_smul, ev, Finsupp.filter_smul]
  have hdiff : ∀ (m : ℤ) (v : G' →₀ ZMod 2),
      δ' (v.filter fun y => n' y = m + 1) = (δ' v).filter fun y => n' y = m := by
    intro m v
    induction v using Finsupp.induction_linear with
    | zero => simp [Finsupp.filter_zero]
    | add v w ev ew => rw [Finsupp.filter_add, map_add, map_add, ev, ew, Finsupp.filter_add]
    | single z a =>
      rw [show Finsupp.single z a = a • Finsupp.single z (1 : ZMod 2) by simp, Finsupp.filter_smul,
        map_smul, map_smul, Finsupp.filter_smul]
      congr 1
      by_cases hz : n' z = m + 1
      · rw [Finsupp.filter_single_of_pos (fun y => n' y = m + 1) hz, (Finsupp.filter_eq_self_iff _ _).2]
        intro y hy
        rw [hδ' z y (Finsupp.mem_support_iff.2 hy), hz, add_sub_cancel_right]
      · rw [Finsupp.filter_single_of_neg (fun y => n' y = m + 1) hz, map_zero,
          (Finsupp.filter_eq_zero_iff _ _).2]
        intro y hy
        by_contra hne
        exact hz (by have := hδ' z y (Finsupp.mem_support_iff.2 hne); omega)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have hx : h₁ (Finsupp.single x 1) =
      (h (Finsupp.single x 1)).filter fun y => n' y = n x + 1 := by
    rw [hh₁, Finsupp.linearCombination_single, one_smul]
  have hdx := hmap (n x - 1) (δ (Finsupp.single x 1)) fun y hy => hδ x y hy
  simp only [sub_add_cancel] at hdx
  have key := LinearMap.congr_fun he (Finsupp.single x 1)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] at key ⊢
  rw [hx, hdiff, hdx, ← Finsupp.filter_add, ← key, eq_comm, Finsupp.filter_eq_self_iff]
  intro y hy
  rcases Finset.mem_union.1 (Finsupp.support_sub (Finsupp.mem_support_iff.2 hy)) with h | h
  exacts [hf x y h, hf' x y h]

/-- A linear map respects two families of spans of generators when it does so on generators. -/
theorem forall_supported_iff {ν : Type*} (F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2))
    (P : ν → G → Prop) (Q : ν → G' → Prop) :
    (∀ i, ∀ v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | P i x},
        F v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {y | Q i y}) ↔
      ∀ x i, P i x → ∀ y ∈ (F (Finsupp.single x 1)).support, Q i y := by
  refine ⟨fun h x i hx y hy => h i _ (Finsupp.single_mem_supported _ _ hx) hy, fun h i v hv => ?_⟩
  have hle : Submodule.map F (Finsupp.supported (ZMod 2) (ZMod 2) {x | P i x}) ≤
      Finsupp.supported (ZMod 2) (ZMod 2) {y | Q i y} := by
    rw [Finsupp.supported_eq_span_single, Submodule.map_span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact fun y hy => h x i hx y hy
  exact hle (Submodule.mem_map_of_mem hv)

/-- The two notions give back filtered chain homotopy equivalence of graded filtered complexes. -/
theorem equivalent_iff_filtered (C C' : FilteredComplex) :
    C.Equivalent C' ↔ ∃ f g,
      IsFilteredChainMap Finsupp.basisSingleOne C.level C'.level C.d C'.d f ∧
      IsFilteredChainMap Finsupp.basisSingleOne C'.level C.level C'.d C.d g ∧
      (∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, C'.maslov y = C.maslov x) ∧
      (∀ x, ∀ y ∈ (g (Finsupp.single x 1)).support, C.maslov y = C'.maslov x) ∧
      AreFilteredHomotopic Finsupp.basisSingleOne C.level C.level C.d C.d (g ∘ₗ f) LinearMap.id ∧
      AreFilteredHomotopic Finsupp.basisSingleOne C'.level C'.level C'.d C'.d (f ∘ₗ g)
        LinearMap.id := by
  simp only [FilteredComplex.Equivalent, GridConcordance.FilteredHomotopyEquivalent,
    FilteredComplex.grading, FilteredComplex.filtration, forall_supported_iff]
  constructor
  · rintro ⟨-, -, f, g, h, h', fd, gd, -, -, fl, gl, hl, hl', cf, cg, e, e'⟩
    exact ⟨f, g, ⟨cf.symm, fun x y hy => fl x _ le_rfl y (by simpa using hy)⟩,
      ⟨cg.symm, fun x y hy => gl x _ le_rfl y (by simpa using hy)⟩,
      fun x y hy => fd x _ rfl y hy, fun x y hy => gd x _ rfl y hy,
      ⟨h, fun x y hy => hl x _ le_rfl y (by simpa using hy), e.symm⟩,
      ⟨h', fun x y hy => hl' x _ le_rfl y (by simpa using hy), e'.symm⟩⟩
  · rintro ⟨f, g, ⟨cf, fl⟩, ⟨cg, gl⟩, fd, gd, hh, hh'⟩
    have hd := fun (C : FilteredComplex) => C.maslov_of_mem_support
    have comp : ∀ (C C' : FilteredComplex)
        (f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2))
        (g : (C'.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)),
        (∀ x, ∀ y ∈ (f (Finsupp.single x 1)).support, C'.maslov y = C.maslov x) →
        (∀ x, ∀ y ∈ (g (Finsupp.single x 1)).support, C.maslov y = C'.maslov x) →
        ∀ x, ∀ y ∈ ((g ∘ₗ f) (Finsupp.single x 1)).support, C.maslov y = C.maslov x :=
      fun C C' f g fd gd x y hy =>
        (forall_supported_iff g (fun e z => C'.maslov z = e) (fun e z => C.maslov z = e)).2
          (fun z e hz y hy => (gd z y hy).trans hz) (C.maslov x) _ (fun z hz => fd x z hz) hy
    have one : ∀ (C : FilteredComplex) x,
        ∀ y ∈ ((LinearMap.id : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] _)
          (Finsupp.single x 1)).support, C.maslov y = C.maslov x := fun C x y hy => by
      rw [LinearMap.id_apply, Finsupp.mem_support_single] at hy
      rw [hy.1]
    obtain ⟨h, hl, e⟩ :=
      (homotopic_iff_graded (hd C) (hd C) (comp C C' f g fd gd) (one C)).1 hh
    obtain ⟨h', hl', e'⟩ :=
      (homotopic_iff_graded (hd C') (hd C') (comp C' C g f gd fd) (one C')).1 hh'
    exact ⟨C.isComplex, C'.isComplex, f, g, h, h', fun x _ hx y hy => (fd x y hy).trans hx,
      fun x _ hx y hy => (gd x y hy).trans hx,
      fun x _ hx y hy => (hl x y hy).2.trans (by rw [hx]),
      fun x _ hx y hy => (hl' x y hy).2.trans (by rw [hx]),
      fun x _ hx y hy => le_trans (fl x y (by simpa using hy)) hx,
      fun x _ hx y hy => le_trans (gl x y (by simpa using hy)) hx,
      fun x _ hx y hy => (hl x y hy).1.trans hx, fun x _ hx y hy => (hl' x y hy).1.trans hx,
      cf.symm, cg.symm, e.symm, e'.symm⟩

/-- The tensor product of two graded filtered complexes has this differential and these levels. -/
theorem tensor_filteredComplex (C C' : FilteredComplex) :
    (C.tensor C').level = tensorLevel C.level C'.level ∧
      ∀ x y, finsuppTensorFinsupp' (ZMod 2) _ _
          (tensorDifferential C.d C'.d (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1)) =
        (C.tensor C').d (Finsupp.single (x, y) 1) := by
  refine ⟨rfl, fun x y => ?_⟩
  have hl : ∀ (v : C.Generator →₀ ZMod 2) (z : C'.Generator),
      finsuppTensorFinsupp' (ZMod 2) _ _ (v ⊗ₜ Finsupp.single z 1) =
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun u => (u, z)) v := by
    intro v z
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w ev ew => rw [TensorProduct.add_tmul, map_add, map_add, ev, ew]
    | single u a => simp
  have hr : ∀ (z : C.Generator) (v : C'.Generator →₀ ZMod 2),
      finsuppTensorFinsupp' (ZMod 2) _ _ (Finsupp.single z 1 ⊗ₜ v) =
        Finsupp.lmapDomain (ZMod 2) (ZMod 2) (fun u => (z, u)) v := by
    intro z v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w ev ew => rw [TensorProduct.tmul_add, map_add, map_add, ev, ew]
    | single u a => simp
  rw [tensorDifferential_tmul, map_add, hl, hr]
  exact (FilteredComplex.tensorD_single C C' (x, y)).symm

end Graded

/-! ### The triangle map -/

section Count

open Complex Metric Set HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open QuarterDisc TriangleModel ConstantTriangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b c : Fin d → Set S} {w : Fin k → S}
  {J : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- A coefficient of the map is the parity of the rigid triangles with those three vertices. -/
theorem triangleMap_coefficient [Finite ↥(torus a ∩ torus c)] (x : ↥(torus a ∩ torus b))
    (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    triangleMap a b c w J (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      ((rigidTriangles a b c w J x y v).ncard : ZMod 2) := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  rw [triangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun v' _ h => Finsupp.single_eq_of_ne' h)
      (fun h => absurd (Finset.mem_univ v) h), Finsupp.single_eq_same]

/-- Without rigid triangles the map is zero. -/
theorem triangleMap_eq_zero [Finite ↥(torus a ∩ torus c)]
    (h : ∀ x y v, rigidTriangles a b c w J x y v = ∅) : triangleMap a b c w J = 0 := by
  refine ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct Finsupp.basisSingleOne).ext
    fun p => Finsupp.ext fun v => ?_
  rw [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne, Finsupp.coe_basisSingleOne,
    triangleMap_coefficient, h, Set.ncard_empty]
  simp

/-- Outside basepoints: the quarter has exactly one rigid triangle, with the three vertices. -/
theorem rigidTriangles_quarter {w : Fin k → ℂ} (hw : ∀ i, w i ∈ outside) :
    (rigidTriangles (single realArc) (single imagArc) (single roundArc) w complexFamily
        (pt 0) (pt I) (pt 1)).ncard = 1 ∧
      ∀ u ∈ rigidTriangles (single realArc) (single imagArc) (single roundArc) w complexFamily
        (pt 0) (pt I) (pt 1), ∀ z : closedBall (0 : ℂ) 1,
          u z = pt (fromDisc z) := by
  obtain ⟨u, ψ, hu, hfree, hmem⟩ := exists_wFree_quarterTriangle hw
  have h : rigidTriangles (single realArc) (single imagArc) (single roundArc) w complexFamily
      (pt 0) (pt I) (pt 1) = {u} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨ψ, hfree, isTriangleIndex_iff ψ, hmem⟩, ?_⟩
    rintro u' ⟨ψ', -, -, hu'⟩
    exact ContinuousMap.ext fun z => (eq_quarterTriangle hu' z).trans (hu z).symm
  refine ⟨by rw [h, Set.ncard_singleton], fun u' hu' z => ?_⟩
  rw [h, Set.mem_singleton_iff] at hu'
  rw [hu', hu]

/-- The generators of the three pairs of arcs. -/
theorem pt_mem : pt 0 ∈ torus (single realArc) ∩ torus (single imagArc) ∧
    pt I ∈ torus (single imagArc) ∩ torus (single roundArc) ∧
    pt 1 ∈ torus (single realArc) ∩ torus (single roundArc) := by
  simp only [pt, mem_inter_iff, mk_mem_torus_single_iff]
  norm_num [realArc, imagArc, roundArc]

/-- The first and the last arc meet in `1` only. -/
theorem eq_one_of_mem {p : ℂ} (ha : p ∈ realArc) (hc : p ∈ roundArc) : p = 1 := by
  have h2 : p.re * p.re = 1 := by
    have := normSq_eq_norm_sq p
    rw [hc.1, normSq_apply, ha.1] at this
    linarith
  refine Complex.ext ?_ ha.1
  rcases mul_self_eq_one_iff.1 h2 with e | e
  · exact e
  · linarith [hc.2.1]

/-- The first and the last arc meet once. -/
theorem subsingleton_output :
    Subsingleton ↥(torus (single realArc) ∩ torus (single roundArc)) := by
  have key : ∀ v : ↥(torus (single realArc) ∩ torus (single roundArc)), v.1 = pt 1 := by
    rintro ⟨_, ⟨p, hp, rfl⟩, hc⟩
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    rw [Subsingleton.elim j 0]
    exact eq_one_of_mem (hp 0) ((mk_mem_torus_single_iff p).1 hc)
  exact ⟨fun v v' => Subtype.ext ((key v).trans (key v').symm)⟩

/-- On the quarter the map sends `0 ⊗ i` to `1`. -/
theorem triangleMap_quarter {w : Fin k → ℂ} (hw : ∀ i, w i ∈ outside) :
    triangleMap (single realArc) (single imagArc) (single roundArc) w complexFamily
        (Finsupp.single ⟨pt 0, pt_mem.1⟩ 1 ⊗ₜ Finsupp.single ⟨pt I, pt_mem.2.1⟩ 1) =
      Finsupp.single ⟨pt 1, pt_mem.2.2⟩ 1 := by
  have := subsingleton_output
  refine Finsupp.ext fun v => ?_
  rw [Subsingleton.elim v ⟨pt 1, pt_mem.2.2⟩, triangleMap_coefficient,
    (rigidTriangles_quarter hw).1, Finsupp.single_eq_same, Nat.cast_one]

/-- A basepoint inside, beside one outside, leaves no triangle and the value zero. -/
theorem triangleMap_quarter_inside :
    rigidTriangles (single realArc) (single imagArc) (single roundArc)
        ![(2 + 2 * I : ℂ), 1 / 4 + 1 / 4 * I] complexFamily (pt 0) (pt I) (pt 1) = ∅ ∧
      triangleMap (single realArc) (single imagArc) (single roundArc)
        ![(2 + 2 * I : ℂ), 1 / 4 + 1 / 4 * I] complexFamily
          (Finsupp.single ⟨pt 0, pt_mem.1⟩ 1 ⊗ₜ Finsupp.single ⟨pt I, pt_mem.2.1⟩ 1) = 0 := by
  have h : rigidTriangles (single realArc) (single imagArc) (single roundArc)
      ![(2 + 2 * I : ℂ), 1 / 4 + 1 / 4 * I] complexFamily (pt 0) (pt I) (pt 1) = ∅ := by
    refine eq_empty_of_forall_notMem fun u hu => ?_
    obtain ⟨ψ, hfree, -, hmem⟩ := hu
    refine not_isWFree_inside (i := 1) ⟨?_, by simp, by simp⟩ hmem hfree
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp
    norm_num
  have := subsingleton_output
  refine ⟨h, Finsupp.ext fun v => ?_⟩
  rw [Subsingleton.elim v ⟨pt 1, pt_mem.2.2⟩, triangleMap_coefficient, h, Set.ncard_empty]
  simp

/-- An example of a basepoint outside the quarter and outside both copies of it. -/
theorem exists_outside :
    (2 + 2 * I : ℂ) ∈ outside ∧ ∀ j, 2 + 2 * I - QuarterPair.centre j ∈ outside := by
  have key : ∀ r : ℝ, r ≠ 0 → (r + 2 * I : ℂ) ∈ outside := fun r hr => by
    have h : (1 : ℝ) < ‖(r + 2 * I : ℂ)‖ := lt_of_lt_of_le (by simp) (Complex.abs_im_le_norm _)
    simp only [outside, mem_compl_iff, mem_union, not_or, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨⟨⟨fun hq => h.not_ge hq.1, by simpa⟩, by simp⟩, h.ne'⟩
  have h2 : (2 + 2 * I : ℂ) ∈ outside := by exact_mod_cast key 2 two_ne_zero
  refine ⟨h2, Fin.forall_fin_two.2 ⟨by simpa [QuarterPair.centre] using h2, ?_⟩⟩
  rw [QuarterPair.centre_values.2, show (2 + 2 * I - 5 : ℂ) = (-3 : ℝ) + 2 * I by push_cast; ring]
  exact key _ (by norm_num)

section Pair

open QuarterPair

/-- The generators of two disjoint copies of the three arcs. -/
theorem pair_mem : pair 0 ∈ torus (copies realArc) ∩ torus (copies imagArc) ∧
    pair I ∈ torus (copies imagArc) ∩ torus (copies roundArc) ∧
    pair 1 ∈ torus (copies realArc) ∩ torus (copies roundArc) := by
  refine ⟨⟨pair_mem_torus ?_, pair_mem_torus ?_⟩, ⟨pair_mem_torus ?_, pair_mem_torus ?_⟩,
    pair_mem_torus ?_, pair_mem_torus ?_⟩ <;> norm_num [realArc, imagArc, roundArc]

/-- The copies of the first and the last arc have one common pair. -/
theorem subsingleton_pair :
    Subsingleton ↥(torus (copies realArc) ∩ torus (copies roundArc)) := by
  have key : ∀ v : ↥(torus (copies realArc) ∩ torus (copies roundArc)), v.1 = pair 1 := by
    rintro ⟨_, ⟨p, hp, rfl⟩, q, hq, he⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he.symm
    refine congrArg SymmetricProductSpace.mk (funext fun j => ?_)
    have hσ : σ (σ.symm j) = σ.symm j := eq_of_mem_copies
      (fun p h => re_mem (Or.inr (Or.inl (Or.inl h)))) (fun p h => re_mem (Or.inr (Or.inr h)))
      (hp _) (hq _)
    have h1 := hq (σ.symm j)
    rw [Equiv.apply_symm_apply] at hσ
    rw [Function.comp_apply, Equiv.apply_symm_apply, ← hσ] at h1
    exact sub_eq_iff_eq_add.1 (eq_one_of_mem (hp j) h1)
  exact ⟨fun v v' => Subtype.ext ((key v).trans (key v').symm)⟩

/-- Two curves in each family.  On two disjoint copies of the quarter, in the symmetric square, one
rigid triangle connects the pairs of vertices, and the map sends the pairs of `0` and of `i` to that
of `1`. -/
theorem triangleMap_pair {w : Fin k → ℂ} (hw : ∀ i j, w i - centre j ∈ outside) :
    (rigidTriangles (copies realArc) (copies imagArc) (copies roundArc) w
        (fun _ => StandardDisk.smulI 0) (pair 0) (pair I) (pair 1)).ncard = 1 ∧
      triangleMap (copies realArc) (copies imagArc) (copies roundArc) w
          (fun _ => StandardDisk.smulI 0)
          (Finsupp.single ⟨pair 0, pair_mem.1⟩ 1 ⊗ₜ Finsupp.single ⟨pair I, pair_mem.2.1⟩ 1) =
        Finsupp.single ⟨pair 1, pair_mem.2.2⟩ 1 := by
  obtain ⟨u, ψ, hu, hfree, hmem⟩ := exists_wFree_pairTriangle hw
  have h : (rigidTriangles (copies realArc) (copies imagArc) (copies roundArc) w
      (fun _ => StandardDisk.smulI 0) (pair 0) (pair I) (pair 1)).ncard = 1 := by
    refine ncard_eq_one.2 ⟨u, Set.eq_singleton_iff_unique_mem.2
      ⟨⟨ψ, hfree, QuarterPair.isTriangleIndex_iff ψ, hmem⟩, ?_⟩⟩
    rintro u' ⟨ψ', -, -, hu'⟩
    exact ContinuousMap.ext fun z => (eq_pairTriangle hu' z).trans (hu z).symm
  have := subsingleton_pair
  refine ⟨h, Finsupp.ext fun v => ?_⟩
  rw [Subsingleton.elim v ⟨pair 1, pair_mem.2.2⟩, triangleMap_coefficient, h,
    Finsupp.single_eq_same, Nat.cast_one]

end Pair

/-- The constant triangle at the triple point avoids the basepoint and is holomorphic, but is not
rigid, its index not being zero. -/
theorem rigidTriangles_constant :
    (∃ ψ : TriangleClass (torus (single PlaneTriangle.horizontal))
        (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0),
      constantTriangle ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ ∧
        IsTriangleMultiplicity (1 + 2 * I : ℂ) ψ 0) ∧
    rigidTriangles (single PlaneTriangle.horizontal) (single PlaneTriangle.vertical)
      (single diagonal) ![(1 + 2 * I : ℂ)] complexFamily (pt 0) (pt 0) (pt 0) = ∅ := by
  obtain ⟨h, hmem, hmult⟩ := constantTriangle_mem
  refine ⟨⟨_, hmem, hmult⟩, eq_empty_of_forall_notMem fun u hu => ?_⟩
  obtain ⟨ψ, -, hind, -⟩ := hu
  exact not_isTriangleIndex_zero ψ ((hind 0).2 rfl)

section Straight

open ScaledTriangle StraightTriangleCount TorusTriple

/-- The complex structure of the torus, at every point of the triangle. -/
def torusFamily (_ : ℂ) (x : SymmetricProductSpace AngleTorus 1) :
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  complexStructure (SymmetricProductSpace AngleTorus 1) x

/-- The three circles meet pairwise in one point. -/
theorem torusPt_mem : torusPt 0 ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveB) ∧
    torusPt (π * I) ∈ torus (range ∘ curveB) ∩ torus (range ∘ curveC) ∧
    torusPt π ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveC) := by
  obtain ⟨h1, h2, h3⟩ := torus_inter_torus
  rw [h1, h2, h3]
  exact ⟨rfl, rfl, rfl⟩

/-- Parity. Two rigid triangles connect the crossings of the three circles and avoid one basepoint;
so the map is zero. With a second basepoint in the next region one triangle is left, and the map is
not zero. -/
theorem triangleMap_straight {p q : AngleTorus} (hp : p ∈ regionSet 0) (hq : q ∈ regionSet 1) :
    (rigidTriangles (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) (fun _ : Fin 1 => p)
        torusFamily (torusPt 0) (torusPt (π * I)) (torusPt π)).ncard = 2 ∧
      triangleMap (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) (fun _ : Fin 1 => p)
        torusFamily = 0 ∧
      triangleMap (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) ![p, q] torusFamily
        (Finsupp.single ⟨_, torusPt_mem.1⟩ 1 ⊗ₜ Finsupp.single ⟨_, torusPt_mem.2.1⟩ 1) =
          Finsupp.single ⟨_, torusPt_mem.2.2⟩ 1 := by
  obtain ⟨h1, h2, h3⟩ := torus_inter_torus
  have h3' : ∀ v : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveC)), v.1 = torusPt π :=
    fun v => mem_singleton_iff.1 (h3.subset v.2)
  have : Subsingleton ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveC)) :=
    ⟨fun v v' => Subtype.ext ((h3' v).trans (h3' v').symm)⟩
  have hp2 := ncard_rigid_eq_two (regionSet_subset 0 hp)
  refine ⟨hp2, ?_, Finsupp.ext fun v => ?_⟩
  · refine ((Finsupp.basisSingleOne (R := ZMod 2)).tensorProduct Finsupp.basisSingleOne).ext
      fun z => Finsupp.ext fun v => ?_
    rw [Module.Basis.tensorProduct_apply, Finsupp.coe_basisSingleOne, Finsupp.coe_basisSingleOne,
      triangleMap_coefficient, mem_singleton_iff.1 (h1.subset z.1.2),
      mem_singleton_iff.1 (h2.subset z.2.2), h3' v]
    exact (congrArg (Nat.cast (R := ZMod 2)) hp2).trans (CharP.cast_eq_zero (ZMod 2) 2)
  · rw [Subsingleton.elim v ⟨torusPt π, torusPt_mem.2.2⟩, triangleMap_coefficient,
      Finsupp.single_eq_same]
    exact (congrArg (Nat.cast (R := ZMod 2)) (ncard_rigid_eq_one hp hq)).trans Nat.cast_one

end Straight

end Count

end

end TriangleMapSanity
end FloerAnalysis
