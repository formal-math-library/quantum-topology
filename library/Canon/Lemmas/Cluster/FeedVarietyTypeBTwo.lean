import Canon.Cluster.FeedAVariety
import Canon.Lemmas.Cluster.LaurentValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The function `(A_1 ^ 2 + 1) / A_0` on the cluster `A`-varieties of the types `B₂` and `C₂`

A feed on two indices with the exchange matrix `!![0, 2; -1, 0]`, of type `C₂`, has six
clusters up to relabelling: with `u = A_0` and `v = A_1` the coordinates of its feed `A`-torus,
the cluster variables are `u`, `v`, `(v ^ 2 + 1) / u`, `(u + v ^ 2 + 1) / (u * v)`,
`((u + 1) ^ 2 + v ^ 2) / (u * v ^ 2)` and `(u + 1) / v`.  The rational function
`(v ^ 2 + 1) / u` is a Laurent polynomial with integer coefficients in each of the six clusters,
so it is a regular function on the cluster `A`-variety of the feed.  For the feed of type `B₂`,
with the exchange matrix `!![0, 1; -2, 0]`, it is not a Laurent polynomial in the coordinates
`(v + 1) / u` and `v` of the first mutation, so it is not a regular function on the cluster
`A`-variety.

## Main results

* `Cluster.RationalFeed.clusterAVariety.sq_add_one_div_mem_regularFunctions`: the function
  `(A_1 ^ 2 + 1) / A_0` is regular on the cluster `A`-variety of a feed of type `C₂`.
* `Cluster.RationalFeed.clusterAVariety.sq_add_one_div_notMem_regularFunctions_typeB2`: it is
  not regular on the cluster `A`-variety of the feed of type `B₂`.
-/

namespace Cluster.RationalFeed.clusterAVariety

open ClusterTransformation

universe u

/-- A regular function on the cluster `A`-variety is a Laurent polynomial with integer
coefficients in the cluster coordinates of every feed equivalent to the given one. -/
theorem regularFunctions_le_closure {I : Type u} [Finite I] (f : RationalFeed I) {J : Type u}
    [Finite J] {g : RationalFeed J} (c : ClusterTransformation f g) :
    regularFunctions f ≤ Subring.closure (Set.range (coordinates coordinate c) ∪
      Set.range fun j => (coordinates coordinate c j)⁻¹) :=
  iInf_le_of_le J (iInf_le_of_le ‹Finite J› (iInf_le_of_le g (iInf_le _ c)))

/-- The cluster coordinates of the first mutation of the feed `A`-torus of the feed of type
`B₂`: `(A_1 + 1) / A_0` and `A_1`. -/
theorem coordinates_mutate_typeB2 :
    coordinates coordinate (mutate (nil : ClusterTransformation typeB2 typeB2) 0) =
      ![(coordinate 1 + 1) / coordinate 0, coordinate 1] := by
  funext j
  fin_cases j
  · change mutateA typeB2 0 coordinate 0 = _
    simp [mutateA, finprod_eq_prod_of_fintype, Fin.prod_univ_two, typeB2, div_eq_inv_mul]
  · change mutateA typeB2 0 coordinate 1 = _
    simp [mutateA]

/-- The rational function `(A_1 ^ 2 + 1) / A_0` is not a regular function on the cluster
`A`-variety of the feed of type `B₂`: it is not a Laurent polynomial in the cluster coordinates
`(A_1 + 1) / A_0` and `A_1` of the first mutation. -/
theorem sq_add_one_div_notMem_regularFunctions_typeB2 :
    (coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0 ∉ regularFunctions typeB2 := fun h => by
  have h1 := regularFunctions_le_closure typeB2 (mutate nil 0) h
  rw [coordinates_mutate_typeB2] at h1
  exact sq_add_one_div_notMem_closure h1

section TypeCTwo

variable {K : Type*} [Field K]

/-- The pair `(E, O)` is one of the six clusters of type `C₂` with the first cluster `(u, v)`:
the clusters are `(u, v)`, `((v ^ 2 + 1) / u, v)`,
`((v ^ 2 + 1) / u, (u + v ^ 2 + 1) / (u * v))`,
`(((u + 1) ^ 2 + v ^ 2) / (u * v ^ 2), (u + v ^ 2 + 1) / (u * v))`,
`(((u + 1) ^ 2 + v ^ 2) / (u * v ^ 2), (u + 1) / v)` and `(u, (u + 1) / v)`. -/
def IsClusterTypeC2 (u v E O : K) : Prop :=
  (E = u ∧ O = v) ∨ (E = (v ^ 2 + 1) / u ∧ O = v) ∨
    (E = (v ^ 2 + 1) / u ∧ O = (u + v ^ 2 + 1) / (u * v)) ∨
    (E = ((u + 1) ^ 2 + v ^ 2) / (u * v ^ 2) ∧ O = (u + v ^ 2 + 1) / (u * v)) ∨
    (E = ((u + 1) ^ 2 + v ^ 2) / (u * v ^ 2) ∧ O = (u + 1) / v) ∨
    (E = u ∧ O = (u + 1) / v)

variable {u v E O : K}

/-- The mutation at the first index, `E' = (O ^ 2 + 1) / E`, takes a cluster of type `C₂` to a
cluster. -/
theorem IsClusterTypeC2.mutate_zero (hu : u ≠ 0) (hv : v ≠ 0) (h1 : v ^ 2 + 1 ≠ 0)
    (h2 : u + v ^ 2 + 1 ≠ 0) (h3 : (u + 1) ^ 2 + v ^ 2 ≠ 0) (h4 : u + 1 ≠ 0)
    (h : IsClusterTypeC2 u v E O) : IsClusterTypeC2 u v (E⁻¹ * (O ^ 2 + 1)) O := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨by field_simp, rfl⟩)
  · exact Or.inl ⟨by field_simp, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by field_simp; ring, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by field_simp; ring, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by field_simp, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by field_simp, rfl⟩))))

/-- The mutation at the second index, `O' = (E + 1) / O`, takes a cluster of type `C₂` to a
cluster. -/
theorem IsClusterTypeC2.mutate_one (hu : u ≠ 0) (hv : v ≠ 0) (h1 : v ^ 2 + 1 ≠ 0)
    (h2 : u + v ^ 2 + 1 ≠ 0) (h3 : (u + 1) ^ 2 + v ^ 2 ≠ 0) (h4 : u + 1 ≠ 0)
    (h : IsClusterTypeC2 u v E O) : IsClusterTypeC2 u v E (O⁻¹ * (E + 1)) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by field_simp⟩))))
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩))
  · exact Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by field_simp; ring⟩)))
  · exact Or.inl ⟨rfl, by field_simp⟩

/-- The cluster variable `(v ^ 2 + 1) / u` of type `C₂` is a Laurent polynomial with integer
coefficients in each cluster `(E, O)`: it lies in every subring that contains `E`, `O` and
their inverses. -/
theorem IsClusterTypeC2.sq_add_one_div_mem (hu : u ≠ 0) (hv : v ≠ 0) (h1 : v ^ 2 + 1 ≠ 0)
    (h2 : u + v ^ 2 + 1 ≠ 0) (h3 : (u + 1) ^ 2 + v ^ 2 ≠ 0) (h4 : u + 1 ≠ 0)
    (h : IsClusterTypeC2 u v E O) (R : Subring K) (hE : E ∈ R) (hO : O ∈ R) (hE' : E⁻¹ ∈ R)
    (hO' : O⁻¹ ∈ R) : (v ^ 2 + 1) / u ∈ R := by
  have key : (v ^ 2 + 1) / u = E ∨ (v ^ 2 + 1) / u = E⁻¹ * (O ^ 2 + 1) ∨
      (v ^ 2 + 1) / u = E⁻¹ * ((O⁻¹ * (E + 1)) ^ 2 + 1) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl (by field_simp))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by field_simp; ring))
    · exact Or.inr (Or.inr (by field_simp; ring))
    · exact Or.inr (Or.inr (by field_simp))
  rcases key with e | e | e <;> rw [e]
  · exact hE
  · exact mul_mem hE' (add_mem (pow_mem hO 2) (one_mem R))
  · exact mul_mem hE' (add_mem (pow_mem (mul_mem hO' (add_mem hE (one_mem R))) 2) (one_mem R))

end TypeCTwo

/-- A rational function that is the image of a polynomial with a nonzero value at some integer
point is not zero. -/
theorem algebraMap_ne_zero_of_eval_ne_zero {σ : Type*} (p : MvPolynomial σ ℤ) (x : σ → ℤ)
    (h : MvPolynomial.eval x p ≠ 0) :
    algebraMap (MvPolynomial σ ℤ) (FractionRing (MvPolynomial σ ℤ)) p ≠ 0 := fun h0 =>
  h (by rw [IsFractionRing.injective (MvPolynomial σ ℤ) _ (h0.trans (map_zero _).symm), map_zero])

/-- The denominators of the cluster variables of type `C₂` are not zero in the field of
rational functions of two coordinates. -/
theorem coordinate_ne_zero_typeC2 :
    coordinate (0 : Fin 2) ≠ 0 ∧ coordinate (1 : Fin 2) ≠ 0 ∧
      coordinate (1 : Fin 2) ^ 2 + 1 ≠ 0 ∧ coordinate (0 : Fin 2) + coordinate 1 ^ 2 + 1 ≠ 0 ∧
      (coordinate (0 : Fin 2) + 1) ^ 2 + coordinate 1 ^ 2 ≠ 0 ∧ coordinate (0 : Fin 2) + 1 ≠ 0 := by
  refine ⟨algebraMap_X_ne_zero 0, algebraMap_X_ne_zero 1, ?_, ?_, ?_, ?_⟩
  · have h := algebraMap_ne_zero_of_eval_ne_zero
      (MvPolynomial.X (1 : Fin 2) ^ 2 + 1) (fun _ => 1) (by simp)
    rwa [map_add, map_pow, map_one] at h
  · have h := algebraMap_ne_zero_of_eval_ne_zero
      (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X 1 ^ 2 + 1) (fun _ => 1) (by simp)
    rwa [map_add, map_add, map_pow, map_one] at h
  · have h := algebraMap_ne_zero_of_eval_ne_zero
      ((MvPolynomial.X (0 : Fin 2) + 1) ^ 2 + MvPolynomial.X 1 ^ 2) (fun _ => 1) (by simp)
    rwa [map_add, map_pow, map_pow, map_add, map_one] at h
  · have h := algebraMap_ne_zero_of_eval_ne_zero
      (MvPolynomial.X (0 : Fin 2) + 1) (fun _ => 1) (by simp)
    rwa [map_add, map_one] at h

/-- The diagonal entries of the exchange matrix of a feed vanish. -/
theorem ε_apply_self {J : Type*} [Finite J] (g : RationalFeed J) (k : J) : g.ε k k = 0 := by
  have h := g.skew k k
  have hd := (g.d_pos k).ne'
  field_simp at h
  have h2 : (g.ε k k : ℚ) = 0 := by linarith
  exact_mod_cast h2

/-- A finite product over a type with two elements. -/
theorem finprod_eq_mul_of_equiv {J : Type*} {K : Type*} [CommMonoid K] (e : Fin 2 ≃ J)
    (F : J → K) : ∏ᶠ j, F j = F (e 0) * F (e 1) := by
  rw [← finprod_comp_equiv e, finprod_eq_prod_of_fintype, Fin.prod_univ_two]

/-- The new coordinate of the mutation of feed `A`-tori in the direction of the first of two
indices. -/
theorem mutateA_apply_zero_of_equiv {J : Type*} [Finite J] {K : Type*} [Field K]
    (h : RationalFeed J) (e : Fin 2 ≃ J) (a : J → K) :
    mutateA h (e 0) a (e 0) = (a (e 0))⁻¹ *
      (a (e 1) ^ (h.ε (e 0) (e 1)).toNat + a (e 1) ^ (-h.ε (e 0) (e 1)).toNat) := by
  simp only [mutateA, Function.update_self, finprod_eq_mul_of_equiv e, ε_apply_self, neg_zero,
    Int.toNat_zero, pow_zero, one_mul]

/-- The new coordinate of the mutation of feed `A`-tori in the direction of the second of two
indices. -/
theorem mutateA_apply_one_of_equiv {J : Type*} [Finite J] {K : Type*} [Field K]
    (h : RationalFeed J) (e : Fin 2 ≃ J) (a : J → K) :
    mutateA h (e 1) a (e 1) = (a (e 1))⁻¹ *
      (a (e 0) ^ (h.ε (e 1) (e 0)).toNat + a (e 0) ^ (-h.ε (e 1) (e 0)).toNat) := by
  simp only [mutateA, Function.update_self, finprod_eq_mul_of_equiv e, ε_apply_self, neg_zero,
    Int.toNat_zero, pow_zero, mul_one]

/-- For a feed `g` on two indices with the exchange matrix `!![0, 2; -1, 0]`, every feed
equivalent to `g` has, after a relabelling of its indices by `0` and `1`, the exchange matrix
`!![0, 2; -1, 0]` or its opposite, and its cluster coordinates form one of the six clusters of
type `C₂`. -/
theorem exists_isClusterTypeC2 {g : RationalFeed (Fin 2)} (hg : g.ε = !![0, 2; -1, 0])
    {J : Type} [Finite J] {h : RationalFeed J} (c : ClusterTransformation g h) :
    ∃ (e : Fin 2 ≃ J) (s : ℤ), (s = 1 ∨ s = -1) ∧ h.ε (e 0) (e 1) = 2 * s ∧
      h.ε (e 1) (e 0) = -s ∧
      IsClusterTypeC2 (coordinate (0 : Fin 2)) (coordinate 1) (coordinates coordinate c (e 0))
        (coordinates coordinate c (e 1)) := by
  obtain ⟨hu, hv, h1, h2, h3, h4⟩ := coordinate_ne_zero_typeC2
  induction c with
  | nil =>
    exact ⟨Equiv.refl _, 1, Or.inl rfl, by rw [hg]; rfl, by rw [hg]; rfl, Or.inl ⟨rfl, rfl⟩⟩
  | mutate c k ih =>
    obtain ⟨e, s, hs, h01, h10, hcl⟩ := ih
    have hne : e 1 ≠ e 0 := e.injective.ne (by decide)
    have hk : k = e 0 ∨ k = e 1 := by
      have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      rcases h2 (e.symm k) with h | h
      · exact Or.inl ((Equiv.symm_apply_eq e).1 h)
      · exact Or.inr ((Equiv.symm_apply_eq e).1 h)
    refine ⟨e, -s, by rcases hs with rfl | rfl <;> simp, ?_, ?_, ?_⟩
    · rcases hk with rfl | rfl <;> simp [mutation, mutationMatrix, h01]
    · rcases hk with rfl | rfl <;> simp [mutation, mutationMatrix, h10]
    · rcases hk with rfl | rfl
      · have e0 : coordinates coordinate (mutate c (e 0)) (e 0) =
            (coordinates coordinate c (e 0))⁻¹ * (coordinates coordinate c (e 1) ^ 2 + 1) := by
          change mutateA _ (e 0) (coordinates coordinate c) (e 0) = _
          rw [mutateA_apply_zero_of_equiv, h01]
          rcases hs with rfl | rfl
          · rw [show ((2 : ℤ) * 1).toNat = 2 from rfl, show (-((2 : ℤ) * 1)).toNat = 0 from rfl,
              pow_zero]
          · rw [show ((2 : ℤ) * -1).toNat = 0 from rfl, show (-((2 : ℤ) * -1)).toNat = 2 from rfl,
              pow_zero, add_comm]
        have e1 : coordinates coordinate (mutate c (e 0)) (e 1) =
            coordinates coordinate c (e 1) := by
          change mutateA _ (e 0) (coordinates coordinate c) (e 1) = _
          simp only [mutateA, Function.update_apply, if_neg hne]
        rw [e0, e1]
        exact hcl.mutate_zero hu hv h1 h2 h3 h4
      · have e1 : coordinates coordinate (mutate c (e 1)) (e 1) =
            (coordinates coordinate c (e 1))⁻¹ * (coordinates coordinate c (e 0) + 1) := by
          change mutateA _ (e 1) (coordinates coordinate c) (e 1) = _
          rw [mutateA_apply_one_of_equiv, h10]
          rcases hs with rfl | rfl
          · rw [show (-(1 : ℤ)).toNat = 0 from rfl, show (- -(1 : ℤ)).toNat = 1 from rfl,
              pow_zero, pow_one, add_comm]
          · rw [show (- -(1 : ℤ)).toNat = 1 from rfl, show (- - -(1 : ℤ)).toNat = 0 from rfl,
              pow_zero, pow_one]
        have e0 : coordinates coordinate (mutate c (e 1)) (e 0) =
            coordinates coordinate c (e 0) := by
          change mutateA _ (e 1) (coordinates coordinate c) (e 0) = _
          simp only [mutateA, Function.update_apply, if_neg hne.symm]
        rw [e0, e1]
        exact hcl.mutate_one hu hv h1 h2 h3 h4
  | relabel c σ hσ ih =>
    obtain ⟨e, s, hs, h01, h10, hcl⟩ := ih
    refine ⟨e.trans σ, s, hs, (hσ.1 (e 0) (e 1)).trans h01, (hσ.1 (e 1) (e 0)).trans h10, ?_⟩
    change IsClusterTypeC2 _ _ (coordinates coordinate c (σ.symm (σ (e 0))))
      (coordinates coordinate c (σ.symm (σ (e 1))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hcl

/-- The rational function `(A_1 ^ 2 + 1) / A_0` is a regular function on the cluster
`A`-variety of a feed on two indices with the exchange matrix `!![0, 2; -1, 0]`, of type `C₂`:
it is a Laurent polynomial with integer coefficients in each of the six clusters. -/
theorem sq_add_one_div_mem_regularFunctions (g : RationalFeed (Fin 2))
    (hg : g.ε = !![0, 2; -1, 0]) :
    (coordinate (1 : Fin 2) ^ 2 + 1) / coordinate 0 ∈ regularFunctions g := by
  simp only [regularFunctions, Subring.mem_iInf]
  intro J _ h c
  obtain ⟨e, s, -, -, -, hcl⟩ := exists_isClusterTypeC2 hg c
  obtain ⟨hu, hv, h1, h2, h3, h4⟩ := coordinate_ne_zero_typeC2
  exact hcl.sq_add_one_div_mem hu hv h1 h2 h3 h4 _
    (Subring.subset_closure (Or.inl ⟨e 0, rfl⟩)) (Subring.subset_closure (Or.inl ⟨e 1, rfl⟩))
    (Subring.subset_closure (Or.inr ⟨e 0, rfl⟩)) (Subring.subset_closure (Or.inr ⟨e 1, rfl⟩))

end Cluster.RationalFeed.clusterAVariety
