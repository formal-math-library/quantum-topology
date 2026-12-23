/-
The regular functions on the scheme glued from the tori of the seeds with frozen indices.
-/
import Canon.Lemmas.Checks.Cluster.GluedSpectra
import Canon.Lemmas.Checks.Cluster.RegularFunctions
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun

/-!
# The scheme glued from the tori of the seeds

Each seed reached from a first one by mutations at exchangeable indices has a torus, the spectrum of
the Laurent polynomials in its coordinates. The mutation formulas are birational maps between the
tori, along which they are glued to a scheme over the ground field. The regular functions on this
scheme are the algebra `GarsideBaxter.frozenXUpperAlgebra`, defined there as the rational functions
that are Laurent polynomials in the coordinates of every seed.

## Main definitions

* `Checks.SeedTori.torus ε ex k ks`: the functions on the torus of the seed reached by `ks`.

## Main results

* `Checks.SeedTori.point_chart_eq_nil`: the tori have one generic point in the glued scheme.
* `Checks.SeedTori.range_value_torus`: the regular functions on the glued scheme.
-/

open AlgebraicGeometry CategoryTheory Cluster GarsideBaxter MvPolynomial

noncomputable section

universe u

namespace Checks.SeedTori

open GluedSpectra GarsideBaxter.DonaldsonThomas

open RegularFunctions (laurent)

section Mutation

variable {k K J : Type u} [Field k] [Field K] [Algebra k K]

/-- The elements of a family are Laurent polynomials in the family. -/
theorem mem_laurent (y : J → K) (i : J) : y i ∈ laurent k y :=
  Algebra.subset_adjoin (.inl ⟨i, rfl⟩)

/-- The inverses of the elements of a family are Laurent polynomials in the family. -/
theorem inv_mem_laurent (y : J → K) (i : J) : (y i)⁻¹ ∈ laurent k y :=
  Algebra.subset_adjoin (.inr ⟨i, rfl⟩)

/-- A subalgebra that contains `f⁻¹`, the elements of a family and their inverses contains the
Laurent polynomials in the family with `f` inverted. -/
theorem away_laurent_le {S : Subalgebra k K} {y : J → K} {f : K} (hf : f⁻¹ ∈ S)
    (hy : ∀ j, y j ∈ S ∧ (y j)⁻¹ ∈ S) : away (laurent k y) f ≤ S := by
  refine Algebra.adjoin_le ?_
  rintro _ (rfl | h)
  · exact hf
  · refine Algebra.adjoin_le ?_ h
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩)
    exacts [(hy j).1, (hy j).2]

/-- Powers of an invertible element of a subalgebra. -/
theorem zpow_mem {S : Subalgebra k K} {c : K} (hc : c ∈ S) (hc' : c⁻¹ ∈ S) (n : ℤ) :
    c ^ n ∈ S := by
  cases n with
  | ofNat n => simpa using pow_mem hc n
  | negSucc n => simpa [zpow_negSucc] using pow_mem hc' (n + 1)

/-- The factor in the mutation formula and its inverse lie in every subalgebra in which `c` and
`1 + c` are invertible. -/
theorem factor_mem {S : Subalgebra k K} {c : K} (h0 : c ≠ 0) (hc : c ∈ S) (hc' : c⁻¹ ∈ S)
    (h1 : (1 + c)⁻¹ ∈ S) (a : ℤ) :
    (1 + c ^ (-a.sign)) ^ (-a) ∈ S ∧ ((1 + c ^ (-a.sign)) ^ (-a))⁻¹ ∈ S := by
  have h2 := add_mem (one_mem S) hc
  rw [one_add_zpow_neg_sign h0, mul_inv, ← zpow_neg, ← zpow_neg]
  exact ⟨mul_mem (zpow_mem hc hc' _) (zpow_mem h2 h1 _),
    mul_mem (zpow_mem hc hc' _) (zpow_mem h2 h1 _)⟩

variable [DecidableEq J]

/-- The torus of a seed without the zeros of `1 + y i` is the torus of the seed mutated at `i`
without the zeros of `1 + y' i`. -/
theorem away_xMutationValue (ε : Matrix J J ℤ) (i : J) {y : J → K} (hy : y i ≠ 0)
    (hy1 : 1 + y i ≠ 0) :
    away (laurent k (xMutationValue ε i y)) (1 + xMutationValue ε i y i) =
      away (laurent k y) (1 + y i) := by
  have hi : xMutationValue ε i y i = (y i)⁻¹ := if_pos rfl
  have hj (j : J) (h : j ≠ i) :
      xMutationValue ε i y j = y j * (1 + y i ^ (-(ε j i).sign)) ^ (-ε j i) := if_neg h
  have e : (1 + xMutationValue ε i y i)⁻¹ = y i * (1 + y i)⁻¹ := by
    rw [hi, show 1 + (y i)⁻¹ = (y i)⁻¹ * (1 + y i) by
      rw [mul_add, mul_one, inv_mul_cancel₀ hy, add_comm], mul_inv, inv_inv]
  apply le_antisymm
  · set S := away (laurent k y) (1 + y i)
    have hS (j : J) : y j ∈ S ∧ (y j)⁻¹ ∈ S :=
      ⟨le_away _ _ (mem_laurent y j), le_away _ _ (inv_mem_laurent y j)⟩
    refine away_laurent_le (e ▸ mul_mem (hS i).1 (inv_mem_away _ _)) fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · rw [hi, inv_inv]
      exact (hS j).symm
    · obtain ⟨h1, h2⟩ := factor_mem hy (hS i).1 (hS i).2 (inv_mem_away _ _) (ε j i)
      rw [hj j h, mul_inv]
      exact ⟨mul_mem (hS j).1 h1, mul_mem (hS j).2 h2⟩
  · set S := away (laurent k (xMutationValue ε i y)) (1 + xMutationValue ε i y i)
    have hS (j : J) : xMutationValue ε i y j ∈ S ∧ (xMutationValue ε i y j)⁻¹ ∈ S :=
      ⟨le_away _ _ (mem_laurent _ j), le_away _ _ (inv_mem_laurent _ j)⟩
    have hi1 := (hS i).1
    have hi2 := (hS i).2
    rw [hi] at hi1 hi2
    rw [inv_inv] at hi2
    have h3 : (1 + y i)⁻¹ ∈ S := by
      have := mul_mem hi1 (inv_mem_away (laurent k (xMutationValue ε i y))
        (1 + xMutationValue ε i y i))
      rwa [e, inv_mul_cancel_left₀ hy] at this
    refine away_laurent_le h3 fun j => ?_
    rcases eq_or_ne j i with rfl | h
    · exact ⟨hi2, hi1⟩
    · obtain ⟨h1, h2⟩ := factor_mem hy hi2 hi1 h3 (ε j i)
      have h4 := hS j
      rw [hj j h, mul_inv] at h4
      have h5 : (1 + y i ^ (-(ε j i).sign)) ^ (-ε j i) ≠ 0 := by
        rw [one_add_zpow_neg_sign hy]
        exact mul_ne_zero (zpow_ne_zero _ hy) (zpow_ne_zero _ hy1)
      constructor
      · have := mul_mem h4.1 h2
        rwa [mul_inv_cancel_right₀ h5] at this
      · have := mul_mem h4.2 h1
        rwa [inv_mul_cancel_right₀ h5] at this

end Mutation

variable {J : Type u} [Fintype J] [DecidableEq J] (ε : Matrix J J ℤ) (ex : Finset J)
  (k : Type u) [Field k]

/-- The coordinates of the seed reached by the mutations `ks`, as rational functions on the torus
of the first seed. -/
def coordinates (ks : List ex) : J → FractionRing (MvPolynomial J k) :=
  xMutationRun ε (ks.map Subtype.val) fun i =>
    algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X i)

/-- The coordinates of every seed are algebraically independent. -/
theorem algebraicIndependent_coordinates (ks : List ex) :
    AlgebraicIndependent k (coordinates ε ex k ks) :=
  (coordinates_xMutationRun (ks.map Subtype.val) ε (isTranscendenceBasis_algebraMap_X J k).1
    (adjoin_range_algebraMap_X J k)).1

/-- The functions on the torus of the seed reached by the mutations `ks`: the Laurent polynomials
in its coordinates. -/
def torus (ks : List ex) : Subalgebra k (FractionRing (MvPolynomial J k)) :=
  laurent k (coordinates ε ex k ks)

omit [Fintype J] in
/-- One plus a coordinate is a function on the torus of the seed. -/
theorem one_add_mem_torus (ks : List ex) (i : J) :
    1 + coordinates ε ex k ks i ∈ torus ε ex k ks :=
  add_mem (one_mem _) (mem_laurent _ i)

/-- The tori have one generic point in the glued scheme. -/
theorem point_chart_eq_nil (ks : List ex) :
    point (torus ε ex k ks) ≫ chart (torus ε ex k) ks =
      point (torus ε ex k []) ≫ chart (torus ε ex k) [] := by
  induction ks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ks i ih =>
    have hy := algebraicIndependent_coordinates ε ex k ks
    have hy' := algebraicIndependent_coordinates ε ex k (ks ++ [i])
    have e : coordinates ε ex k (ks ++ [i]) =
        xMutationValue ((ks.map Subtype.val).foldl (matrixMutation id) ε) i
          (coordinates ε ex k ks) := by
      rw [coordinates, List.map_append, xMutationRun_append]
      rfl
    have hS : away (torus ε ex k (ks ++ [i])) (1 + coordinates ε ex k (ks ++ [i]) i) =
        away (torus ε ex k ks) (1 + coordinates ε ex k ks i) := by
      rw [torus, e]
      exact away_xMutationValue _ _ (hy.ne_zero i) (hy.one_add_ne_zero i)
    have h1 := isOpenImmersion_away ⟨_, one_add_mem_torus ε ex k (ks ++ [i]) i⟩
      (hy'.one_add_ne_zero i)
    have h2 := isOpenImmersion_away ⟨_, one_add_mem_torus ε ex k ks i⟩ (hy.one_add_ne_zero i)
    have h3 : ∀ S, away (torus ε ex k (ks ++ [i])) (1 + coordinates ε ex k (ks ++ [i]) i) = S →
        ∃ h : torus ε ex k (ks ++ [i]) ≤ S, IsOpenImmersion (specMap h) := by
      rintro _ rfl
      exact ⟨_, h1⟩
    obtain ⟨h4, h5⟩ := h3 _ hS
    exact (point_chart_eq _ h4 (le_away _ _) h5 h2).trans ih

/-- **A regular function on the scheme glued from the tori of the seeds is determined by its value
as a rational function, and these values are the algebra `frozenXUpperAlgebra`.** -/
theorem range_value_torus (ks : List ex) :
    Function.Injective (value (torus ε ex k) ks) ∧
      (value (torus ε ex k) ks).range = (frozenXUpperAlgebra ε ex k).toSubring := by
  have h (v w : List ex) := (point_chart_eq_nil ε ex k v).trans (point_chart_eq_nil ε ex k w).symm
  exact ⟨value_injective h ks, range_value h ks⟩

end Checks.SeedTori
