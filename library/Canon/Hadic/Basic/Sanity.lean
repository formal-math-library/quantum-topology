/-
Tests for 0-convergent families, h-adic sums and topological bases.
-/
import Canon.Hadic.Basic
import Canon.Lemmas.FormalHom.Coordinates
import Canon.Lemmas.FormalHom.SeriesAdic
import Canon.Lemmas.FormalHom.SeriesOfComplete
import Canon.Lemmas.Hadic.Sum
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Order.Filter.Cofinite
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests for `0`-convergent families, `h`-adic sums and topological bases

* `0`-convergent families: finite families, the powers of `X`, a constant family that is not
  `0`-convergent, the description by the cofinite filter.
* Sums: finite sums, a power series as the sum of its monomials, the geometric series, a
  family without sum, uniqueness and existence, continuity of linear maps.
* Topological bases: the standard basis of a finite power of `k⟦X⟧`, the families `δ_j` in the
  module of `0`-convergent families, the description by an isomorphism with that module,
  coordinates, which tend to `0` by themselves, absence of torsion, families that are not
  topological bases.
* Topologically free modules: examples, the independence of the indexing, and modules that
  are not topologically free.
* The module of formal series over a free module: the topologically free modules are the
  modules isomorphic to one of these, and a topological basis is the image of a basis of the
  constant terms; over a field they are the separated, complete modules without `X`-torsion.
-/

namespace Hadic

open PowerSeries

section ZeroConvergent

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- Every family on a finite index type is `0`-convergent. -/
theorem isZeroConvergent_fin (n : ℕ) (x : Fin n → V) : IsZeroConvergent k x :=
  isZeroConvergent_of_finite k x

/-- The powers of `X` form a `0`-convergent family of power series. -/
theorem isZeroConvergent_X_pow : IsZeroConvergent k fun n : ℕ => (X : k⟦X⟧) ^ n := by
  rw [isZeroConvergent_iff]
  intro n
  refine ⟨Finset.range n, fun i hi => ⟨X ^ (i - n), ?_⟩⟩
  rw [smul_eq_mul, ← pow_add, Nat.add_sub_cancel' (not_lt.1 fun h => hi (Finset.mem_range.2 h))]

/-- The constant family `1` on the natural numbers is not `0`-convergent. -/
theorem not_isZeroConvergent_one [Nontrivial k] :
    ¬ IsZeroConvergent k fun _ : ℕ => (1 : k⟦X⟧) := by
  intro h
  have hset : {i : ℕ | ¬ ∃ y : k⟦X⟧, (1 : k⟦X⟧) = (X ^ 1 : k⟦X⟧) • y} = Set.univ :=
    Set.eq_univ_of_forall fun i hy => by
      have h0 := exists_eq_X_pow_smul_iff.1 hy 0 Nat.zero_lt_one
      simp at h0
  have h1 := h 1
  rw [hset] at h1
  exact Set.infinite_univ h1

/-- A family is `0`-convergent iff, for every `n`, it lies in the submodule `(X)ⁿ • ⊤`
eventually along the cofinite filter. -/
theorem isZeroConvergent_iff_eventually (x : ι → V) :
    IsZeroConvergent k x ↔ ∀ n : ℕ, ∀ᶠ i in Filter.cofinite,
      x i ∈ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ V) := by
  simp only [Filter.eventually_cofinite, mem_span_pow_smul_top]
  rfl

/-- A family is `0`-convergent iff it tends to `0` along the cofinite filter in Mathlib's adic
topology of the ideal `(X)` on `V`. -/
theorem isZeroConvergent_iff_tendsto (x : ι → V) :
    IsZeroConvergent k x ↔ Filter.Tendsto x Filter.cofinite
      (@nhds V ((Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V) 0) :=
  isZeroConvergent_iff_tendsto_cofinite k x

/-- Linear maps send `0`-convergent families to `0`-convergent families. -/
theorem isZeroConvergent_map {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] (f : V →ₗ[k⟦X⟧] W)
    {x : ι → V} (hx : IsZeroConvergent k x) : IsZeroConvergent k fun i => f (x i) :=
  hx.map k f

/-- The `0`-convergent families are closed under sums and scalar multiples. -/
theorem isZeroConvergent_add_smul {x y : ι → V} (c : k⟦X⟧) (hx : IsZeroConvergent k x)
    (hy : IsZeroConvergent k y) : IsZeroConvergent k (x + c • y) :=
  hx.add k (hy.smul k c)

end ZeroConvergent

section Sums

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- A finite family has its finite sum as sum. -/
theorem hasSum_fin (n : ℕ) (x : Fin n → V) : HasSum k x (∑ i, x i) :=
  hasSum_sum k x

/-- Every power series is the sum of its monomials `Xⁿ • aₙ`. -/
theorem hasSum_monomials (f : k⟦X⟧) :
    HasSum k (fun n : ℕ => (X ^ n : k⟦X⟧) • (C (coeff n f) : k⟦X⟧)) f := by
  intro n
  refine ⟨Finset.range n, fun G hG => exists_eq_X_pow_smul_iff.2 fun m hm => ?_⟩
  rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single m]
  · rw [smul_eq_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, coeff_C, if_pos rfl]
  · intro i _ hi
    rw [smul_eq_mul, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_C, if_neg (by omega)]
    · rfl
  · intro h
    exact absurd (hG (Finset.mem_range.2 hm)) h

/-- The geometric series: the powers of `X` have sum the power series with all coefficients
`1`, which is the inverse of `1 - X`. -/
theorem hasSum_X_pow :
    HasSum k (fun n : ℕ => (X : k⟦X⟧) ^ n) (PowerSeries.mk fun _ => (1 : k)) ∧
      (PowerSeries.mk fun _ => (1 : k)) * (1 - X) = 1 := by
  refine ⟨?_, PowerSeries.mk_one_mul_one_sub_eq_one k⟩
  have h := hasSum_monomials k (PowerSeries.mk fun _ => (1 : k))
  simpa using h

/-- A family has sum `s` iff it has sum `s` in Mathlib's sense, unconditionally, for Mathlib's
adic topology of the ideal `(X)` on `V`. -/
theorem hasSum_iff_hasSum_adic (x : ι → V) (s : V) :
    HasSum k x s ↔ @_root_.HasSum V ι _ ((Ideal.span {(X : k⟦X⟧)}).adicModuleTopology V) x s
      (SummationFilter.unconditional ι) :=
  hasSum_iff_hasSum_adicTopology k x s

/-- A family that has a sum is `0`-convergent. -/
theorem isZeroConvergent_of_hasSum {x : ι → V} {s : V} (h : HasSum k x s) :
    IsZeroConvergent k x :=
  h.isZeroConvergent k

/-- The constant family `1` on the natural numbers has no sum. -/
theorem not_hasSum_one [Nontrivial k] (s : k⟦X⟧) : ¬ HasSum k (fun _ : ℕ => (1 : k⟦X⟧)) s :=
  fun h => not_isZeroConvergent_one k (h.isZeroConvergent k)

/-- A family of power series has at most one sum. -/
theorem hasSum_unique_powerSeries {x : ι → k⟦X⟧} {s t : k⟦X⟧} (hs : HasSum k x s)
    (ht : HasSum k x t) : s = t :=
  hs.unique k ht

/-- In a separated and complete module the `0`-convergent families are the families that have
a sum, and the sum is unique. -/
theorem isZeroConvergent_iff_existsUnique_hasSum [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V]
    (x : ι → V) : IsZeroConvergent k x ↔ ∃! s : V, HasSum k x s :=
  ⟨fun hx => hx.existsUnique_hasSum k, fun ⟨_, hs, _⟩ => hs.isZeroConvergent k⟩

/-- Linear maps preserve sums. -/
theorem hasSum_map {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] (f : V →ₗ[k⟦X⟧] W) {x : ι → V}
    {s : V} (hx : HasSum k x s) : HasSum k (fun i => f (x i)) (f s) :=
  hx.map k f

/-- Sums do not depend on the indexing of the family. -/
theorem hasSum_comp_equiv {κ : Type*} (e : κ ≃ ι) {x : ι → V} {s : V} (hx : HasSum k x s) :
    HasSum k (x ∘ e) s :=
  hx.comp_equiv k e

end Sums

section Bases

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- The image of a topological basis under a linear isomorphism is a topological basis. -/
theorem IsTopologicalBasis.map_equiv {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W] {e : ι → V}
    (he : IsTopologicalBasis k e) (f : V ≃ₗ[k⟦X⟧] W) : IsTopologicalBasis k fun i => f (e i) := by
  have := he.isAdicComplete
  refine ⟨isAdicComplete_of_linearEquiv (X : k⟦X⟧) f, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := he.existsUnique_coord (f.symm x)
  refine ⟨a, ⟨ha, ?_⟩, fun b hb => hu b ⟨hb.1, ?_⟩⟩
  · have h := hs.map k f.toLinearMap
    simpa using h
  · have h := hb.2.map k f.symm.toLinearMap
    simpa using h

/-- Reindexing a topological basis along a bijection gives a topological basis. -/
theorem IsTopologicalBasis.comp_equiv {κ : Type*} {e : ι → V} (he : IsTopologicalBasis k e)
    (σ : κ ≃ ι) : IsTopologicalBasis k (e ∘ σ) := by
  refine ⟨he.isAdicComplete, fun x => ?_⟩
  obtain ⟨a, ⟨ha, hs⟩, hu⟩ := he.existsUnique_coord x
  refine ⟨a ∘ σ, ⟨ha.comp_injective k σ.injective, hs.comp_equiv k σ⟩, fun b hb => ?_⟩
  have h := hu (b ∘ σ.symm) ⟨hb.1.comp_injective k σ.symm.injective, by
    have h' := hb.2.comp_equiv k σ.symm
    have e' : (fun i => b i • (e ∘ σ) i) ∘ σ.symm = fun i => (b ∘ σ.symm) i • e i := by
      funext i
      simp
    rwa [e'] at h'⟩
  rw [← h]
  funext i
  simp

/-- The family `δ_j` in the module of `0`-convergent families of power series: `δ_j` has the
entry `1` at the index `j` and `0` elsewhere. -/
noncomputable def delta (ι : Type*) [DecidableEq ι] (j : ι) : zeroConvergentSubmodule k ι k⟦X⟧ :=
  ⟨Pi.single j 1, isZeroConvergent_of_eq_zero k {j} fun i hi => by
    rw [Pi.single_apply, if_neg (by simpa using hi)]⟩

/-- The entries of `δ_j`. -/
theorem delta_apply (ι : Type*) [DecidableEq ι] (j i : ι) :
    (delta k ι j).1 i = if i = j then 1 else 0 := by
  simp [delta, Pi.single_apply]

/-- The module of `0`-convergent families of power series is separated and complete. -/
theorem isAdicComplete_zeroConvergentSubmodule (ι : Type*) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (zeroConvergentSubmodule k ι k⟦X⟧) := by
  have : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ι → k⟦X⟧) := isAdicComplete_pi X ι
  refine isAdicComplete_submodule (X : k⟦X⟧) _ (fun m hm => ?_) fun m hm => ?_
  · exact isZeroConvergent_of_X_pow_smul k 1 (by rw [pow_one]; exact hm)
  · rw [mem_zeroConvergentSubmodule, isZeroConvergent_iff]
    intro n
    obtain ⟨w, hw, y, hy⟩ := hm n
    obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 hw n
    refine ⟨F, fun i hi => ?_⟩
    obtain ⟨u, hu⟩ := hF i hi
    refine ⟨y i + u, ?_⟩
    have hi' : m i - w i = (X ^ n : k⟦X⟧) • y i := congrFun hy i
    rw [smul_add, ← hu, ← hi']
    abel

/-- The coordinate projections of the module of `0`-convergent families. -/
noncomputable def zeroConvergentProj (ι : Type*) (j : ι) :
    zeroConvergentSubmodule k ι k⟦X⟧ →ₗ[k⟦X⟧] k⟦X⟧ :=
  (LinearMap.proj j).comp (zeroConvergentSubmodule k ι k⟦X⟧).subtype

/-- The families `δ_j` form a topological basis of the module of `0`-convergent families of
power series, and the coordinates of a family in this basis are its entries. -/
theorem isTopologicalBasis_delta (ι : Type*) [DecidableEq ι] :
    IsTopologicalBasis k (delta k ι) := by
  refine ⟨isAdicComplete_zeroConvergentSubmodule k ι, fun x => ⟨x.1, ⟨x.2, fun n => ?_⟩, ?_⟩⟩
  · obtain ⟨F, hF⟩ := (isZeroConvergent_iff k).1 x.2 n
    refine ⟨F, fun G hG => ?_⟩
    have hr : ∀ j : ι, (x - ∑ i ∈ G, x.1 i • delta k ι i).1 j = if j ∈ G then 0 else x.1 j := by
      intro j
      have e1 : (x - ∑ i ∈ G, x.1 i • delta k ι i).1 j =
          x.1 j - ∑ i ∈ G, x.1 i * (if j = i then 1 else 0) := by
        have e2 : (∑ i ∈ G, x.1 i • delta k ι i).1 j = ∑ i ∈ G, x.1 i * (delta k ι i).1 j :=
          (map_sum (zeroConvergentProj k ι j) (fun i => x.1 i • delta k ι i) G).trans
            (Finset.sum_congr rfl fun _ _ => rfl)
        change x.1 j - (∑ i ∈ G, x.1 i • delta k ι i).1 j = _
        rw [e2]
        simp only [delta_apply]
      rw [e1]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs <;> simp
    have hdiv : ∀ j : ι, ∃ y : k⟦X⟧, (x - ∑ i ∈ G, x.1 i • delta k ι i).1 j =
        (X ^ n : k⟦X⟧) • y := by
      intro j
      rw [hr j]
      split_ifs with hj
      · exact ⟨0, by simp⟩
      · exact hF j fun h => hj (hG h)
    choose y hy using hdiv
    have hyW : IsZeroConvergent k y := isZeroConvergent_of_X_pow_smul k n (by
      have e3 : (X ^ n : k⟦X⟧) • y = (x - ∑ i ∈ G, x.1 i • delta k ι i).1 := funext fun j =>
        (hy j).symm
      rw [e3]
      exact (x - ∑ i ∈ G, x.1 i • delta k ι i).2)
    exact ⟨⟨y, hyW⟩, Subtype.ext (funext hy)⟩
  · rintro b ⟨-, hb⟩
    funext j
    have h1 := hb.map k (zeroConvergentProj k ι j)
    have h2 := hasSum_of_eq_zero k (x := fun i => zeroConvergentProj k ι j (b i • delta k ι i))
      {j} fun i hi => by
        have hne : j ≠ i := fun h => hi (by simp [h])
        simp [zeroConvergentProj, delta_apply, hne]
    have h3 := h1.unique k h2
    simpa [zeroConvergentProj, delta_apply] using h3.symm

/-- A topological basis `e` of `V` gives an isomorphism from the module of `0`-convergent
families of power series to `V` that sends `δ_i` to `e i`: it sends a family of coefficients
to the sum of the corresponding combination of `e`. -/
theorem IsTopologicalBasis.exists_linearEquiv [DecidableEq ι] {e : ι → V}
    (he : IsTopologicalBasis k e) :
    ∃ f : zeroConvergentSubmodule k ι k⟦X⟧ ≃ₗ[k⟦X⟧] V, ∀ i, f (delta k ι i) = e i := by
  have := he.isAdicComplete
  have hsum : ∀ a : zeroConvergentSubmodule k ι k⟦X⟧,
      ∃ s : V, HasSum k (fun i => a.1 i • e i) s := fun a =>
    (IsZeroConvergent.smul_right k a.2 e).exists_hasSum k
  choose σ hσ using hsum
  have hadd : ∀ a b, σ (a + b) = σ a + σ b := fun a b => by
    refine (hσ (a + b)).unique k ?_
    have h := (hσ a).add k (hσ b)
    have e' : (fun i => (a + b).1 i • e i) = (fun i => a.1 i • e i) + fun i => b.1 i • e i := by
      funext i
      simp [add_smul]
    rwa [e']
  have hsmul : ∀ (c : k⟦X⟧) a, σ (c • a) = c • σ a := fun c a => by
    refine (hσ (c • a)).unique k ?_
    have h := (hσ a).smul k c
    have e' : (fun i => (c • a).1 i • e i) = c • fun i => a.1 i • e i := by
      funext i
      simp [mul_smul]
    rwa [e']
  let f : zeroConvergentSubmodule k ι k⟦X⟧ →ₗ[k⟦X⟧] V :=
    { toFun := σ, map_add' := hadd, map_smul' := hsmul }
  have hinj : Function.Injective f := fun a b hab => by
    obtain ⟨c, -, hu⟩ := he.existsUnique_coord (σ a)
    have ha := hu a.1 ⟨a.2, hσ a⟩
    have hb := hu b.1 ⟨b.2, by rw [show σ a = σ b from hab]; exact hσ b⟩
    exact Subtype.ext (ha.trans hb.symm)
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨a, ⟨ha, hs⟩, -⟩ := he.existsUnique_coord x
    exact ⟨⟨a, ha⟩, (hσ ⟨a, ha⟩).unique k hs⟩
  refine ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ?_⟩
  change σ (delta k ι i) = e i
  refine (hσ (delta k ι i)).unique k ?_
  have h := hasSum_of_eq_zero k (x := fun j => (delta k ι i).1 j • e j) {i} fun j hj => by
    have hne : j ≠ i := by simpa using hj
    simp [delta_apply, hne]
  simpa [delta_apply] using h

/-- A family `e` is a topological basis of `V` exactly when some isomorphism from the module of
`0`-convergent families of power series to `V` sends each `δ_i` to `e i`. -/
theorem isTopologicalBasis_iff_exists_linearEquiv [DecidableEq ι] (e : ι → V) :
    IsTopologicalBasis k e ↔
      ∃ f : zeroConvergentSubmodule k ι k⟦X⟧ ≃ₗ[k⟦X⟧] V, ∀ i, f (delta k ι i) = e i := by
  refine ⟨fun he => he.exists_linearEquiv k, fun ⟨f, hf⟩ => ?_⟩
  have h := (isTopologicalBasis_delta k ι).map_equiv k f
  have e' : (fun i => f (delta k ι i)) = e := funext hf
  rwa [e'] at h

/-- A module with a topological basis has no `X`-torsion. -/
theorem IsTopologicalBasis.eq_zero_of_X_smul_eq_zero {e : ι → V} (he : IsTopologicalBasis k e)
    {x : V} (hx : (X : k⟦X⟧) • x = 0) : x = 0 := by
  classical
  obtain ⟨f, -⟩ := he.exists_linearEquiv k
  have h0 : (X : k⟦X⟧) • f.symm x = 0 := by rw [← map_smul, hx, map_zero]
  have h1 : f.symm x = 0 := Subtype.ext (funext fun i => by
    have h2 : (X : k⟦X⟧) * (f.symm x).1 i = X * 0 := by
      rw [mul_zero]
      exact congrArg (fun w : zeroConvergentSubmodule k ι k⟦X⟧ => w.1 i) h0
    exact X_mul_cancel h2)
  simpa using congrArg f h1

/-- Over a nonzero ring the members of a topological basis are pairwise distinct. -/
theorem IsTopologicalBasis.injective [Nontrivial k] {e : ι → V} (he : IsTopologicalBasis k e) :
    Function.Injective e := by
  classical
  obtain ⟨f, hf⟩ := he.exists_linearEquiv k
  intro i j hij
  have h0 : delta k ι i = delta k ι j := f.injective (by rw [hf, hf, hij])
  by_contra hne
  have h1 := congrArg (fun w : zeroConvergentSubmodule k ι k⟦X⟧ => w.1 i) h0
  simp [delta_apply, hne] at h1

/-- The coordinates in a topological basis: every element is the sum of exactly one
combination of the basis with `0`-convergent coefficients, and the coefficients of `e j` itself
are `1` at `j` and `0` elsewhere. -/
theorem IsTopologicalBasis.coord_self [DecidableEq ι] {e : ι → V} (he : IsTopologicalBasis k e)
    (j : ι) {a : ι → k⟦X⟧} (ha : IsZeroConvergent k a) (hs : HasSum k (fun i => a i • e i) (e j)) :
    a = Pi.single j 1 := by
  obtain ⟨c, -, hu⟩ := he.existsUnique_coord (e j)
  have h1 := hu a ⟨ha, hs⟩
  have h2 := hu (Pi.single j 1) ⟨(delta k ι j).2, by
    have h := hasSum_of_eq_zero k (x := fun i => (Pi.single j 1 : ι → k⟦X⟧) i • e i) {j}
      fun i hi => by
        have hne : i ≠ j := by simpa using hi
        simp [hne]
    simpa using h⟩
  exact h1.trans h2.symm

/-- The coefficients of a convergent combination of a topological basis tend to `0` by
themselves: a family in a separated and complete module is a topological basis as soon as every
element is the sum of exactly one combination of the family. -/
theorem isTopologicalBasis_iff_existsUnique_hasSum (e : ι → V) :
    IsTopologicalBasis k e ↔ IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V ∧
      ∀ x : V, ∃! a : ι → k⟦X⟧, HasSum k (fun i => a i • e i) x := by
  classical
  have key : ∀ P : (ι → k⟦X⟧) → Prop, (∀ i c, P (Pi.single i c)) →
      (∀ n b, P b → P ((X ^ n : k⟦X⟧) • b)) →
      (∀ x, ∃! a : ι → k⟦X⟧, P a ∧ HasSum k (fun i => a i • e i) x) →
      ∀ (a : ι → k⟦X⟧) x, HasSum k (fun i => a i • e i) x → IsZeroConvergent k a := by
    intro P h1 h2 h a x hx n
    refine (hx.isZeroConvergent k n).subset fun i hi hy => hi ?_
    obtain ⟨y, hy⟩ := hy
    obtain ⟨b, ⟨hb, hs⟩, -⟩ := h y
    have h3 := hasSum_of_eq_zero k (x := fun j => (Pi.single i (a i) : ι → k⟦X⟧) j • e j) {i}
      fun j hj => by
        have hne : j ≠ i := by simpa using hj
        simp [hne]
    have h4 := hs.smul k (X ^ n)
    have h5 := (h (a i • e i)).unique ⟨h1 i (a i), by simpa using h3⟩ ⟨h2 n b hb, by
      simpa [hy, mul_smul, Pi.smul_def] using h4⟩
    exact ⟨b i, by simpa using congrFun h5 i⟩
  constructor
  · intro he
    refine ⟨he.isAdicComplete, fun x => ?_⟩
    obtain ⟨a, ⟨-, hs⟩, hu⟩ := he.existsUnique_coord x
    exact ⟨a, hs, fun b hb => hu b ⟨key _
      (fun i c => by simpa [delta, ← Pi.single_smul] using (delta k ι i).2.smul k c)
      (fun _ _ hb => hb.smul k _) he.existsUnique_coord b x hb, hb⟩⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun x => ?_⟩
    obtain ⟨a, hs, hu⟩ := h x
    exact ⟨a, ⟨key (fun _ => True) (fun _ _ => trivial) (fun _ _ _ => trivial)
      (by simpa using h) a x hs, hs⟩, fun b hb => hu b hb.2⟩

/-- The standard basis of a finite power of `k⟦X⟧` is a topological basis. -/
theorem isTopologicalBasis_pi_single (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsTopologicalBasis k fun i : ι => (Pi.single i 1 : ι → k⟦X⟧) := by
  have hc : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (ι → k⟦X⟧) := isAdicComplete_pi X ι
  have key : ∀ a : ι → k⟦X⟧, ∑ i, a i • (Pi.single i 1 : ι → k⟦X⟧) = a := fun a => by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  refine ⟨hc, fun x => ⟨x, ⟨isZeroConvergent_of_finite k x, ?_⟩, ?_⟩⟩
  · have h := hasSum_sum k fun i => x i • (Pi.single i 1 : ι → k⟦X⟧)
    rwa [key] at h
  · rintro b ⟨-, hb⟩
    have h := hb.unique k (hasSum_sum k fun i => b i • (Pi.single i 1 : ι → k⟦X⟧))
    rw [key] at h
    exact h.symm

/-- The element `1` is a topological basis of `k⟦X⟧`. -/
theorem isTopologicalBasis_one : IsTopologicalBasis k fun _ : Unit => (1 : k⟦X⟧) := by
  refine ⟨inferInstance, fun x => ⟨fun _ => x, ⟨isZeroConvergent_of_finite k _, ?_⟩, ?_⟩⟩
  · have h := hasSum_sum k fun _ : Unit => x • (1 : k⟦X⟧)
    simpa using h
  · rintro b ⟨-, hb⟩
    have h := hb.unique k (hasSum_sum k fun i : Unit => b i • (1 : k⟦X⟧))
    funext i
    simpa using h.symm

/-- The element `X` is not a topological basis of `k⟦X⟧`: the series `1` is not a multiple of
it. -/
theorem not_isTopologicalBasis_X [Nontrivial k] :
    ¬ IsTopologicalBasis k fun _ : Unit => (X : k⟦X⟧) := by
  intro h
  obtain ⟨a, ⟨-, hs⟩, -⟩ := h.existsUnique_coord 1
  have h1 := hs.unique k (hasSum_sum k fun i : Unit => a i • (X : k⟦X⟧))
  have h2 := congrArg constantCoeff h1
  simp at h2

/-- The pair `(1, 1)` is not a topological basis of `k⟦X⟧`: coordinates are not unique. -/
theorem not_isTopologicalBasis_one_one [Nontrivial k] :
    ¬ IsTopologicalBasis k fun _ : Bool => (1 : k⟦X⟧) := by
  intro h
  have h1 := h.injective k (a₁ := true) (a₂ := false) rfl
  exact Bool.noConfusion h1

/-- The module of finitely supported families of power series indexed by the natural numbers
is not complete: the series `∑ Xⁱ • δ_i` has no limit in it. -/
theorem not_isPrecomplete_finsupp [Nontrivial k] :
    ¬ IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) (ℕ →₀ k⟦X⟧) := by
  intro hP
  obtain ⟨L, hL⟩ := exists_seriesLimit (X : k⟦X⟧) fun i : ℕ => (Finsupp.single i 1 : ℕ →₀ k⟦X⟧)
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset L.support
  obtain ⟨y, hy⟩ := hL (j + 1)
  have h1 := congrArg (fun v : ℕ →₀ k⟦X⟧ => coeff j (v j)) hy
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
  rw [Finsupp.notMem_support_iff.1 hj, Finset.sum_eq_single j] at h1
  · simp [coeff_X_pow_mul', coeff_X_pow] at h1
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_self j)) h

/-- The standard basis of the module of finitely supported families of power series indexed by
the natural numbers is not a topological basis: this module is not complete. -/
theorem not_isTopologicalBasis_finsupp [Nontrivial k] :
    ¬ IsTopologicalBasis k fun i : ℕ => (Finsupp.single i 1 : ℕ →₀ k⟦X⟧) :=
  fun h => not_isPrecomplete_finsupp k h.isAdicComplete.toIsPrecomplete

end Bases

section Free

variable (k : Type*) [CommRing k]

/-- The module `k⟦X⟧` is topologically free. -/
theorem isTopologicallyFree_powerSeries : IsTopologicallyFree k k⟦X⟧ := by
  refine ⟨{1}, ?_⟩
  have h := (isTopologicalBasis_one k).comp_equiv k
    (Equiv.equivPUnit.{_, 1} (({1} : Set k⟦X⟧) : Type _))
  have e' : ((fun _ : Unit => (1 : k⟦X⟧)) ∘ Equiv.equivPUnit.{_, 1} (({1} : Set k⟦X⟧) : Type _))
      = fun x : ({1} : Set k⟦X⟧) => (x : k⟦X⟧) := funext fun x => x.2.symm
  rwa [e'] at h

/-- Being topologically free does not depend on how a topological basis is indexed: a module
is topologically free as soon as some family in it is a topological basis. -/
theorem isTopologicallyFree_of_isTopologicalBasis {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {ι : Type*} {e : ι → V} (he : IsTopologicalBasis k e) : IsTopologicallyFree k V := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · have hV : Subsingleton V := Module.subsingleton k⟦X⟧ V
    refine ⟨∅, he.isAdicComplete, fun x => ⟨fun i => i.2.elim, ⟨isZeroConvergent_of_finite k _, ?_⟩,
      fun b _ => funext fun i => i.2.elim⟩⟩
    have h := hasSum_sum k fun i : (∅ : Set V) => (i.2.elim : k⟦X⟧) • (i : V)
    rwa [Subsingleton.elim (∑ i : (∅ : Set V), (i.2.elim : k⟦X⟧) • (i : V)) x] at h
  · have h := he.comp_equiv k (Equiv.ofInjective e (he.injective k)).symm
    have e' : e ∘ (Equiv.ofInjective e (he.injective k)).symm =
        fun x : Set.range e => (x : V) := funext fun x =>
      Equiv.apply_ofInjective_symm (he.injective k) x
    exact ⟨Set.range e, by rwa [e'] at h⟩

/-- A module is topologically free iff some family in it is a topological basis. -/
theorem isTopologicallyFree_iff_exists_basis {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] :
    IsTopologicallyFree k V ↔ ∃ s : Set V, ∃ e : s → V, IsTopologicalBasis k e :=
  ⟨fun ⟨s, hs⟩ => ⟨s, _, hs⟩, fun ⟨_, _, he⟩ => isTopologicallyFree_of_isTopologicalBasis k he⟩

/-- A finite power of `k⟦X⟧` is topologically free. -/
theorem isTopologicallyFree_pi (ι : Type*) [Finite ι] : IsTopologicallyFree k (ι → k⟦X⟧) := by
  classical
  have := Fintype.ofFinite ι
  exact isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_pi_single k ι)

/-- The module of `0`-convergent families of power series on any index type is topologically
free. -/
theorem isTopologicallyFree_zeroConvergentSubmodule (ι : Type*) :
    IsTopologicallyFree k (zeroConvergentSubmodule k ι k⟦X⟧) := by
  classical
  exact isTopologicallyFree_of_isTopologicalBasis k (isTopologicalBasis_delta k ι)

/-- A module is topologically free iff it is isomorphic to the module of `0`-convergent
families of power series on some index type. -/
theorem isTopologicallyFree_iff_exists_linearEquiv {V : Type*} [AddCommGroup V]
    [Module k⟦X⟧ V] :
    IsTopologicallyFree k V ↔
      ∃ s : Set V, Nonempty (zeroConvergentSubmodule k s k⟦X⟧ ≃ₗ[k⟦X⟧] V) := by
  classical
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨f, -⟩ := hs.exists_linearEquiv k
    exact ⟨s, ⟨f⟩⟩
  · rintro ⟨s, ⟨f⟩⟩
    exact isTopologicallyFree_of_isTopologicalBasis k ((isTopologicalBasis_delta k s).map_equiv k f)

/-- A topologically free module is separated and complete, and has no `X`-torsion. -/
theorem IsTopologicallyFree.isAdicComplete_and_torsionFree {V : Type*} [AddCommGroup V]
    [Module k⟦X⟧ V] (h : IsTopologicallyFree k V) :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V ∧ ∀ x : V, (X : k⟦X⟧) • x = 0 → x = 0 := by
  obtain ⟨s, hs⟩ := h
  exact ⟨hs.isAdicComplete, fun x hx => hs.eq_zero_of_X_smul_eq_zero k hx⟩

/-- The module of finitely supported families of power series indexed by the natural numbers,
which is free, is not topologically free: it is not complete. -/
theorem not_isTopologicallyFree_finsupp [Nontrivial k] :
    ¬ IsTopologicallyFree k (ℕ →₀ k⟦X⟧) :=
  fun h => not_isPrecomplete_finsupp k
    (h.isAdicComplete_and_torsionFree k).1.toIsPrecomplete

/-- The quotient of `k⟦X⟧` by the ideal `(X)`, which is separated and complete, is not
topologically free: it is killed by `X`. -/
theorem not_isTopologicallyFree_quotient [Nontrivial k] :
    ¬ IsTopologicallyFree k (k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧)}) := by
  intro h
  have h1 := (h.isAdicComplete_and_torsionFree k).2 (Ideal.Quotient.mk _ 1) (by
    rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      smul_eq_mul, mul_one]
    exact Ideal.subset_span rfl)
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff] at h1
  simp at h1

end Free

section Series

open FormalHom (Series)

variable (k : Type*) [CommRing k]

/-- The constant series of the vectors of a basis of `A` form a topological basis of the module
of formal series over `A`. -/
theorem isTopologicalBasis_single_zero {A : Type*} [AddCommGroup A] [Module k A] {ι : Type*}
    (b : Module.Basis ι k A) :
    IsTopologicalBasis k fun i => (Series.mk (Pi.single 0 (b i)) : Series A) := by
  classical
  have h := (isTopologicalBasis_delta k ι).map_equiv k (Series.equivZeroConvergent b).symm
  convert h using 1
  funext i
  rw [eq_comm, LinearEquiv.symm_apply_eq]
  exact Subtype.ext (Series.coord_single b i).symm

/-- The module of formal series over a free module is topologically free. -/
theorem isTopologicallyFree_formalSeries (A : Type*) [AddCommGroup A] [Module k A]
    [Module.Free k A] : IsTopologicallyFree k (Series A) :=
  isTopologicallyFree_of_isTopologicalBasis k
    (isTopologicalBasis_single_zero k (Module.Free.chooseBasis k A))

/-- The module of `0`-convergent families indexed by `I` is the module of formal series over
the free module on `I`, the family `δ_i` corresponding to the constant series `i`. -/
theorem exists_formalSeries_equiv_zeroConvergent (I : Type*) [DecidableEq I] :
    ∃ f : Series (I →₀ k) ≃ₗ[k⟦X⟧] zeroConvergentSubmodule k I k⟦X⟧,
      ∀ i, f (Series.mk (Pi.single 0 (Finsupp.single i 1))) = delta k I i := by
  refine ⟨Series.equivZeroConvergent Finsupp.basisSingleOne, fun i => Subtype.ext ?_⟩
  have h := Series.coord_single (k := k) Finsupp.basisSingleOne i
  rw [Finsupp.coe_basisSingleOne] at h
  exact h

/-- A family is a topological basis exactly when an isomorphism from a module of formal series
sends the constant series of a basis to it. -/
theorem isTopologicalBasis_iff_exists_formalSeries {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V]
    {ι : Type*} (e : ι → V) :
    IsTopologicalBasis k e ↔ ∃ f : Series (ι →₀ k) ≃ₗ[k⟦X⟧] V,
      ∀ i, f (Series.mk (Pi.single 0 (Finsupp.single i 1))) = e i := by
  classical
  constructor
  · intro he
    obtain ⟨g, hg⟩ := he.exists_linearEquiv k
    obtain ⟨f, hf⟩ := exists_formalSeries_equiv_zeroConvergent k ι
    exact ⟨f.trans g, fun i => by rw [LinearEquiv.trans_apply, hf, hg]⟩
  · rintro ⟨f, hf⟩
    have h := (isTopologicalBasis_single_zero k
      (Finsupp.basisSingleOne : Module.Basis ι k (ι →₀ k))).map_equiv k f
    simpa only [Finsupp.coe_basisSingleOne, hf] using h

/-- A module is topologically free exactly when it is isomorphic to the module of formal series
over some free module. -/
theorem isTopologicallyFree_iff_exists_formalSeries.{u, v} (k : Type u) [CommRing k]
    {V : Type v} [AddCommGroup V] [Module k⟦X⟧ V] :
    IsTopologicallyFree k V ↔
      ∃ (A : Type (max u v)) (_ : AddCommGroup A) (_ : Module k A) (_ : Module.Free k A),
        Nonempty (Series A ≃ₗ[k⟦X⟧] V) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨f, -⟩ := (isTopologicalBasis_iff_exists_formalSeries k _).1 hs
    exact ⟨s →₀ k, inferInstance, inferInstance, inferInstance, ⟨f⟩⟩
  · rintro ⟨A, _, _, _, ⟨f⟩⟩
    exact isTopologicallyFree_of_isTopologicalBasis k
      ((isTopologicalBasis_single_zero k (Module.Free.chooseBasis k A)).map_equiv k f)

/-- Over a field the topologically free modules are the separated and complete modules without
`X`-torsion. -/
theorem isTopologicallyFree_iff_isAdicComplete_and_torsionFree (K : Type*) [Field K]
    {V : Type*} [AddCommGroup V] [Module K⟦X⟧ V] :
    IsTopologicallyFree K V ↔
      IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) V ∧ ∀ x : V, (X : K⟦X⟧) • x = 0 → x = 0 := by
  refine ⟨fun h => h.isAdicComplete_and_torsionFree K, fun ⟨_, hX⟩ => ?_⟩
  obtain ⟨ι, ⟨f⟩⟩ := Series.exists_linearEquiv_of_field K hX
  exact isTopologicallyFree_of_isTopologicalBasis K ((isTopologicalBasis_single_zero K
    (Finsupp.basisSingleOne : Module.Basis ι K (ι →₀ K))).map_equiv K f)

/-- Over a field the product of any family of copies of the power series ring is topologically
free, whatever the size of the family. -/
theorem isTopologicallyFree_pi_of_field (K : Type*) [Field K] (I : Type*) :
    IsTopologicallyFree K (I → K⟦X⟧) :=
  (isTopologicallyFree_iff_isAdicComplete_and_torsionFree K).2
    ⟨isAdicComplete_pi X I, fun _ hx => funext fun i => X_mul_cancel <| by
      rw [Pi.zero_apply, mul_zero]
      exact congrFun hx i⟩

end Series

end Hadic
