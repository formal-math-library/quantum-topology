import Canon.KLR.Juxtaposition
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.FlipVertical
import Canon.Lemmas.KLR.RestrictionTwoStrands
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for diagrams placed side by side

Tests for `KLRAlgebra.juxt`: its values on the idempotents, dots and crossings of the two
diagrams, the idempotent `1_{ν,ν'}` as the image of the unit, an example where the unit is not
preserved, degrees, associativity and the unit laws; for two strands of different colours `i`,
`j` the map is injective and its image is `1_{ij} R(i + j) 1_{ij}`.
-/

namespace KLRAlgebra.JuxtapositionSanity

universe u v

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν ν' : Multiset I}

/-- `ι_{ν,ν'}` is multiplicative. -/
theorem juxt_mul (x y : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    juxt Q ν ν' (x * y) = juxt Q ν ν' x * juxt Q ν ν' y := map_mul _ x y

/-- `ι_{ν,ν'}` takes `1_i ⊗ 1_j` to `1_{ij}`. -/
theorem juxt_idem_idem (i : Seq ν) (j : Seq ν') :
    juxt Q ν ν' (idem Q i ⊗ₜ[k] idem Q j) = idem Q (i.append j) := juxt_idem_tmul_idem Q i j

/-- `ι_{ν,ν'}` takes the unit to `1_{ν,ν'} = ∑ 1_{ij}`, an idempotent. -/
theorem juxt_unit :
    juxt Q ν ν' 1 = splitIdem Q ν ν' ∧ splitIdem Q ν ν' * splitIdem Q ν ν' = splitIdem Q ν ν' :=
  ⟨juxt_one Q ν ν', splitIdem_mul_self Q⟩

/-- `1_{ν,ν'}` is the sum of the `1_{ij}`, as a finite sum over the types of sequences. -/
theorem juxt_unit_eq_finsum :
    juxt Q ν ν' 1 = ∑ᶠ i : Seq ν, ∑ᶠ j : Seq ν', idem Q (i.append j) := by
  rw [juxt_one, splitIdem, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_fintype _).symm

/-- A dot or a crossing of the left diagram stays where it is. -/
theorem juxt_left_generators (i : Seq ν) (j : Seq ν') (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν - 1)) :
    juxt Q ν ν' (dot Q a i ⊗ₜ[k] idem Q j) = dot Q (posLeft ν ν' a) (i.append j) ∧
      juxt Q ν ν' (cross Q b i ⊗ₜ[k] idem Q j) = cross Q (crossLeft ν ν' b) (i.append j) :=
  ⟨juxt_dot_tmul_idem Q a i j, juxt_cross_tmul_idem Q b i j⟩

/-- A dot or a crossing of the right diagram moves `|ν|` strands to the right. -/
theorem juxt_right_generators (i : Seq ν) (j : Seq ν') (a : Fin (Multiset.card ν'))
    (b : Fin (Multiset.card ν' - 1)) :
    juxt Q ν ν' (idem Q i ⊗ₜ[k] dot Q a j) = dot Q (posRight ν ν' a) (i.append j) ∧
      juxt Q ν ν' (idem Q i ⊗ₜ[k] cross Q b j) = cross Q (crossRight ν ν' b) (i.append j) :=
  ⟨juxt_idem_tmul_dot Q i a j, juxt_idem_tmul_cross Q i b j⟩

/-- The positions of the strands of the two diagrams, and the entries of a concatenation. -/
theorem append_entries (i : Seq ν) (j : Seq ν') (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν')) :
    (posLeft ν ν' a).1 = a.1 ∧ (posRight ν ν' b).1 = Multiset.card ν + b.1 ∧
      (i.append j).1 (posLeft ν ν' a) = i.1 a ∧ (i.append j).1 (posRight ν ν' b) = j.1 b :=
  ⟨rfl, rfl, Seq.append_posLeft i j a, Seq.append_posRight i j b⟩

/-- `ι_{ν,ν'}` adds degrees. -/
theorem juxt_degree (c : I → I → ℤ) (d d' : ℤ) (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν')
    (hx : x ∈ grading c Q ν d) (hy : y ∈ grading c Q ν' d') :
    juxt Q ν ν' (x ⊗ₜ[k] y) ∈ grading c Q (ν + ν') (d + d') := juxt_mem_grading Q c hx hy

/-- Placing diagrams side by side is associative. -/
theorem juxt_associative {ν'' : Multiset I} (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν')
    (z : KLRAlgebra Q ν'') :
    HEq (juxt Q (ν + ν') ν'' (juxt Q ν ν' (x ⊗ₜ[k] y) ⊗ₜ[k] z))
      (juxt Q ν (ν' + ν'') (x ⊗ₜ[k] juxt Q ν' ν'' (y ⊗ₜ[k] z))) := by
  have key : ∀ {μ μ' : Multiset I} (h : μ = μ') (w : KLRAlgebra Q μ), HEq (congr Q h w) w := by
    intro μ μ' h w
    subst h
    rfl
  exact (key (add_assoc ν ν' ν'') _).symm.trans (heq_of_eq (juxt_assoc Q x y z))

/-- The empty diagram is a unit for placing diagrams side by side. -/
theorem juxt_empty (x : KLRAlgebra Q ν) :
    HEq (juxt Q 0 ν (1 ⊗ₜ[k] x)) x ∧ HEq (juxt Q ν 0 (x ⊗ₜ[k] 1)) x := by
  have key : ∀ {μ μ' : Multiset I} (h : μ = μ') (w : KLRAlgebra Q μ), HEq (congr Q h w) w := by
    intro μ μ' h w
    subst h
    rfl
  exact ⟨(key (zero_add ν) _).symm.trans (heq_of_eq (juxt_one_tmul Q x)),
    (key (add_zero ν) _).symm.trans (heq_of_eq (juxt_tmul_one Q x))⟩

end General

section Pair

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- For two different vertices `i`, `j` with `Q j i (u, v) = Q i j (v, u)`, the map `ι_{i,j}`
is injective: it embeds `R(i) ⊗ R(j)` into `R(i + j)`. -/
theorem juxt_injective_pair {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j)) :
    Function.Injective (juxt Q {i} {j}) :=
  (injective_iff_map_eq_zero (juxt Q {i} {j})).2 (juxt_pair_injective Q hij hQ)

/-- For the matrix of a graph and two different vertices `i`, `j`, the map `ι_{i,j}` is
injective. -/
theorem juxt_injective_graph (G : SimpleGraph I) {i j : I} (hij : i ≠ j) :
    Function.Injective (juxt (graphDatum (k := k) G) {i} {j}) :=
  juxt_injective_pair _ hij (graphDatum_rename_swap G i j)

/-- For two different vertices `i`, `j`, the image of `ι_{i,j}` is `1_{ij} R(i + j) 1_{ij}`: an
element `y` of `R(i + j)` is the image of an element of `R(i) ⊗ R(j)` exactly when
`1_{ij} y 1_{ij} = y`. -/
theorem exists_juxt_eq_iff_pair {i j : I} (hij : i ≠ j) (s : Seq ({i} : Multiset I))
    (s' : Seq ({j} : Multiset I)) (y : KLRAlgebra Q (({i} : Multiset I) + {j})) :
    (∃ z, juxt Q {i} {j} z = y) ↔ idem Q (s.append s') * y * idem Q (s.append s') = y := by
  constructor
  · rintro ⟨z, rfl⟩
    have h : juxt Q {i} {j} z = juxt Q {i} {j} (1 * z * 1) := by rw [one_mul, mul_one]
    conv_rhs => rw [h]
    rw [map_mul, map_mul, juxt_one, splitIdem_pair Q s s']
  · intro h
    refine exists_juxt_eq_of_idem_mul Q hij s s' y ?_ ?_
    · rw [← h, mul_assoc, idem_mul_idem]
    · rw [← h, ← mul_assoc, ← mul_assoc, idem_mul_idem]

end Pair

section Examples

/-- The concatenation of the sequences `i` and `j` is `ij`. -/
theorem append_example :
    ∀ (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2))),
      (i.append j).1 = ![0, 1] := by
  intro i j
  have hi : ∀ a, i.1 a = 0 := fun a => by simpa using Seq.mem i a
  have hj : ∀ b, j.1 b = 1 := fun b => by simpa using Seq.mem j b
  funext c
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft, hi]
    have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
    subst ha
    rfl
  · rw [Seq.append_posRight, hj]
    have hb : b = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp b.2)
    subst hb
    rfl

/-- For two strands of different colours `i`, `j`, the map `ι_{i,j}` takes `1_i ⊗ 1_j` to
`1_{ij}`, the idempotent of the sequence with `i` on the left. -/
theorem juxt_idem_example :
    ∀ (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2)))
      (s : Seq (({0} : Multiset (Fin 2)) + {1})), s.1 = ![0, 1] →
      juxt (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) {0} {1}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) j) =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro i j s hs
  rw [juxt_idem_tmul_idem]
  congr 1
  exact Subtype.ext ((append_example i j).trans hs.symm)

/-- `ι_{i,j}` does not preserve the unit: `1_{i,j} = 1_{ij}` is not `1 = 1_{ij} + 1_{ji}`. -/
theorem juxt_not_unital :
    juxt (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) ({0} : Multiset (Fin 2)) {1} 1 ≠ 1 := by
  intro h
  have hν : (({0} : Multiset (Fin 2)) + {1}).Nodup := by decide
  let Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ := fun _ _ => 1
  let t : Seq (({0} : Multiset (Fin 2)) + {1}) := ⟨![1, 0], by decide⟩
  have ht : ∀ (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2))),
      idem Q (i.append j) * idem Q t = 0 := by
    intro i j
    refine idem_mul_idem_of_ne Q fun e => ?_
    have := congrArg (fun s : Seq (({0} : Multiset (Fin 2)) + {1}) => s.1 ⟨0, by decide⟩) e
    rw [append_example i j] at this
    exact absurd this (by decide)
  have h2 : splitIdem Q ({0} : Multiset (Fin 2)) {1} * idem Q t = 0 := by
    rw [splitIdem, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => ht i j
  rw [juxt_one] at h
  rw [h, one_mul] at h2
  exact idem_ne_zero_of_nodup Q hν (fun _ _ _ => rfl) t h2

end Examples

end KLRAlgebra.JuxtapositionSanity
