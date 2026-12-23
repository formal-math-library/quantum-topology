/-
Tests for the parabolic inclusion of Khovanov–Lauda–Rouquier algebras.
-/
import Canon.KLR.ParabolicInclusion
import Canon.Lemmas.KLR.Juxtaposition
import Canon.Lemmas.KLR.Examples
import Canon.Lemmas.KLR.RestrictionTwoStrands
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `KLRAlgebra.parabolicInclusion`

* Link: the parabolic inclusion is the juxtaposition `KLRAlgebra.juxt`.
* Values on the generators, as in the source: `1_i ⊗ 1_j ↦ 1_{ij}`; a dot or a crossing of the
  left factor keeps its position; a dot or a crossing of the right factor is moved `|ν|`
  strands to the right (`parabolicInclusion_left`, `parabolicInclusion_right`, `positions`).
* These values determine the map (`eq_parabolicInclusion_of_generators`).
* It is multiplicative, adds degrees, and sends the unit to the idempotent
  `1_{ν,ν'} = ∑ 1_{ij}`, which is not the unit in general (`parabolicInclusion_not_unital`).
* For two strands of different colours `i`, `j`: `1_i ⊗ 1_j` goes to the idempotent of the
  sequence `ij`, not `ji` (`parabolicInclusion_idem_example`); the map is injective, with image
  `1_{ij} R(i + j) 1_{ij}`.
* A left factor of two strands is read in its own order (`parabolicInclusion_idem_example_left`)
  and a dot keeps its sign (`parabolicInclusion_dot_empty_example`).
* A right factor of two strands is read in its own order: `1_0 ⊗ 1_{12}` goes to `1_{012}`
  (`parabolicInclusion_idem_example_three`). An empty left factor is allowed and changes nothing
  (`parabolicInclusion_idem_empty_example`).
* A dot on the first strand of a right factor of two strands lands on the middle of the three
  strands (`parabolicInclusion_dot_example_three`).
* Juxtaposition of three diagrams is associative.
-/

namespace KLRAlgebra.ParabolicInclusionSanity

universe u v

open scoped TensorProduct

section General

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν ν' : Multiset I}

/-- Link. The parabolic inclusion is the juxtaposition of diagrams. -/
theorem parabolicInclusion_eq_juxt : parabolicInclusion Q ν ν' = juxt Q ν ν' :=
  rfl

/-- The parabolic inclusion sends `1_i ⊗ 1_j` to `1_{ij}`. -/
theorem parabolicInclusion_idem (i : Seq ν) (j : Seq ν') :
    parabolicInclusion Q ν ν' (idem Q i ⊗ₜ[k] idem Q j) = idem Q (i.append j) :=
  juxt_idem_tmul_idem Q i j

/-- A dot of the left factor keeps its position: `x_a 1_i ⊗ 1_j ↦ x_a 1_{ij}`. -/
theorem parabolicInclusion_dot_left (a : Fin (Multiset.card ν)) (i : Seq ν) (j : Seq ν') :
    parabolicInclusion Q ν ν' (dot Q a i ⊗ₜ[k] idem Q j) = dot Q (posLeft ν ν' a) (i.append j) :=
  juxt_dot_tmul_idem Q a i j

/-- A crossing of the left factor keeps its position: `τ_b 1_i ⊗ 1_j ↦ τ_b 1_{ij}`. -/
theorem parabolicInclusion_cross_left (b : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (j : Seq ν') :
    parabolicInclusion Q ν ν' (cross Q b i ⊗ₜ[k] idem Q j) =
      cross Q (crossLeft ν ν' b) (i.append j) :=
  juxt_cross_tmul_idem Q b i j

/-- A dot of the right factor is moved `|ν|` strands to the right:
`1_i ⊗ x_a 1_j ↦ x_{|ν|+a} 1_{ij}`. -/
theorem parabolicInclusion_dot_right (i : Seq ν) (a : Fin (Multiset.card ν')) (j : Seq ν') :
    parabolicInclusion Q ν ν' (idem Q i ⊗ₜ[k] dot Q a j) =
      dot Q (posRight ν ν' a) (i.append j) :=
  juxt_idem_tmul_dot Q i a j

/-- A crossing of the right factor is moved `|ν|` strands to the right:
`1_i ⊗ τ_b 1_j ↦ τ_{|ν|+b} 1_{ij}`. -/
theorem parabolicInclusion_cross_right (i : Seq ν) (b : Fin (Multiset.card ν' - 1))
    (j : Seq ν') :
    parabolicInclusion Q ν ν' (idem Q i ⊗ₜ[k] cross Q b j) =
      cross Q (crossRight ν ν' b) (i.append j) :=
  juxt_idem_tmul_cross Q i b j

/-- The positions named in the four tests above: those of the left factor are unchanged, those
of the right factor are shifted by `|ν|`, and `ij` is `i` followed by `j`. -/
theorem positions (i : Seq ν) (j : Seq ν') (a : Fin (Multiset.card ν))
    (b : Fin (Multiset.card ν')) (c : Fin (Multiset.card ν - 1))
    (d : Fin (Multiset.card ν' - 1)) :
    (posLeft ν ν' a).1 = a.1 ∧ (posRight ν ν' b).1 = Multiset.card ν + b.1 ∧
      (crossLeft ν ν' c).1 = c.1 ∧ (crossRight ν ν' d).1 = Multiset.card ν + d.1 ∧
      (i.append j).1 (posLeft ν ν' a) = i.1 a ∧ (i.append j).1 (posRight ν ν' b) = j.1 b :=
  ⟨rfl, rfl, rfl, rfl, Seq.append_posLeft i j a, Seq.append_posRight i j b⟩

/-- Two homomorphisms, not required to preserve the unit, out of `R(ν) ⊗ R(ν')` are equal when
they agree on the elements `g ⊗ 1_j` and `1_i ⊗ g'`, for `g` and `g'` running over the
generators of the two factors. -/
theorem hom_ext_of_generators {B : Type*} [NonUnitalNonAssocSemiring B] [Module k B]
    {f g : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙₐ[k] B}
    (h1 : ∀ i j, f (idem Q i ⊗ₜ[k] idem Q j) = g (idem Q i ⊗ₜ[k] idem Q j))
    (h2 : ∀ a i j, f (dot Q a i ⊗ₜ[k] idem Q j) = g (dot Q a i ⊗ₜ[k] idem Q j))
    (h3 : ∀ b i j, f (cross Q b i ⊗ₜ[k] idem Q j) = g (cross Q b i ⊗ₜ[k] idem Q j))
    (h4 : ∀ i a j, f (idem Q i ⊗ₜ[k] dot Q a j) = g (idem Q i ⊗ₜ[k] dot Q a j))
    (h5 : ∀ i b j, f (idem Q i ⊗ₜ[k] cross Q b j) = g (idem Q i ⊗ₜ[k] cross Q b j)) :
    f = g := by
  have hl : ∀ x : KLRAlgebra Q ν, f (x ⊗ₜ[k] 1) = g (x ⊗ₜ[k] 1) := by
    have h : f.comp (tmulRightHom (1 : KLRAlgebra Q ν') (one_mul 1)) =
        g.comp (tmulRightHom (1 : KLRAlgebra Q ν') (one_mul 1)) := by
      refine nonUnitalAlgHom_ext Q (fun i => ?_) (fun a i => ?_) fun b i => ?_
      · change f (idem Q i ⊗ₜ[k] 1) = g (idem Q i ⊗ₜ[k] 1)
        rw [← sum_idem Q, TensorProduct.tmul_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => h1 i j
      · change f (dot Q a i ⊗ₜ[k] 1) = g (dot Q a i ⊗ₜ[k] 1)
        rw [← sum_idem Q, TensorProduct.tmul_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => h2 a i j
      · change f (cross Q b i ⊗ₜ[k] 1) = g (cross Q b i ⊗ₜ[k] 1)
        rw [← sum_idem Q, TensorProduct.tmul_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ => h3 b i j
    exact fun x => congrArg (fun φ : KLRAlgebra Q ν →ₙₐ[k] B => φ x) h
  have hr : ∀ y : KLRAlgebra Q ν', f (1 ⊗ₜ[k] y) = g (1 ⊗ₜ[k] y) := by
    have h : f.comp (tmulLeftHom (1 : KLRAlgebra Q ν) (one_mul 1)) =
        g.comp (tmulLeftHom (1 : KLRAlgebra Q ν) (one_mul 1)) := by
      refine nonUnitalAlgHom_ext Q (fun j => ?_) (fun a j => ?_) fun b j => ?_
      · change f (1 ⊗ₜ[k] idem Q j) = g (1 ⊗ₜ[k] idem Q j)
        rw [← sum_idem Q, TensorProduct.sum_tmul, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => h1 i j
      · change f (1 ⊗ₜ[k] dot Q a j) = g (1 ⊗ₜ[k] dot Q a j)
        rw [← sum_idem Q, TensorProduct.sum_tmul, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => h4 i a j
      · change f (1 ⊗ₜ[k] cross Q b j) = g (1 ⊗ₜ[k] cross Q b j)
        rw [← sum_idem Q, TensorProduct.sum_tmul, map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => h5 i b j
    exact fun y => congrArg (fun φ : KLRAlgebra Q ν' →ₙₐ[k] B => φ y) h
  refine NonUnitalAlgHom.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y =>
    have hxy : x ⊗ₜ[k] y = (x ⊗ₜ[k] (1 : KLRAlgebra Q ν')) * ((1 : KLRAlgebra Q ν) ⊗ₜ[k] y) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hxy, map_mul, map_mul, hl, hr]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- The values on the generators determine the parabolic inclusion: it is the only
homomorphism, not required to preserve the unit, that sends `1_i ⊗ 1_j` to `1_{ij}`, keeps the
dots and crossings of the left factor in place and moves those of the right factor `|ν|`
strands to the right. -/
theorem eq_parabolicInclusion_of_generators
    (f : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν' →ₙₐ[k] KLRAlgebra Q (ν + ν'))
    (h1 : ∀ i j, f (idem Q i ⊗ₜ[k] idem Q j) = idem Q (i.append j))
    (h2 : ∀ a i j, f (dot Q a i ⊗ₜ[k] idem Q j) = dot Q (posLeft ν ν' a) (i.append j))
    (h3 : ∀ b i j, f (cross Q b i ⊗ₜ[k] idem Q j) = cross Q (crossLeft ν ν' b) (i.append j))
    (h4 : ∀ i a j, f (idem Q i ⊗ₜ[k] dot Q a j) = dot Q (posRight ν ν' a) (i.append j))
    (h5 : ∀ i b j, f (idem Q i ⊗ₜ[k] cross Q b j) = cross Q (crossRight ν ν' b) (i.append j)) :
    f = parabolicInclusion Q ν ν' :=
  hom_ext_of_generators Q
    (fun i j => (h1 i j).trans (parabolicInclusion_idem Q i j).symm)
    (fun a i j => (h2 a i j).trans (parabolicInclusion_dot_left Q a i j).symm)
    (fun b i j => (h3 b i j).trans (parabolicInclusion_cross_left Q b i j).symm)
    (fun i a j => (h4 i a j).trans (parabolicInclusion_dot_right Q i a j).symm)
    (fun i b j => (h5 i b j).trans (parabolicInclusion_cross_right Q i b j).symm)

/-- The parabolic inclusion is multiplicative. -/
theorem parabolicInclusion_mul (x y : KLRAlgebra Q ν ⊗[k] KLRAlgebra Q ν') :
    parabolicInclusion Q ν ν' (x * y) =
      parabolicInclusion Q ν ν' x * parabolicInclusion Q ν ν' y :=
  map_mul _ x y

/-- The parabolic inclusion is a homomorphism of graded algebras: it adds the degrees of the
two factors. -/
theorem parabolicInclusion_degree (c : I → I → ℤ) (d d' : ℤ) (x : KLRAlgebra Q ν)
    (y : KLRAlgebra Q ν') (hx : x ∈ grading c Q ν d) (hy : y ∈ grading c Q ν' d') :
    parabolicInclusion Q ν ν' (x ⊗ₜ[k] y) ∈ grading c Q (ν + ν') (d + d') :=
  juxt_mem_grading Q c hx hy

/-- The parabolic inclusion sends the unit `1 ⊗ 1` to `1_{ν,ν'} = ∑_{i,j} 1_{ij}`, an
idempotent of `R(ν + ν')`. -/
theorem parabolicInclusion_one :
    parabolicInclusion Q ν ν' 1 = ∑ i : Seq ν, ∑ j : Seq ν', idem Q (i.append j) ∧
      parabolicInclusion Q ν ν' 1 * parabolicInclusion Q ν ν' 1 = parabolicInclusion Q ν ν' 1 :=
  ⟨juxt_one Q ν ν', by
    change juxt Q ν ν' 1 * juxt Q ν ν' 1 = juxt Q ν ν' 1
    rw [juxt_one]
    exact splitIdem_mul_self Q⟩

/-- Juxtaposition of three diagrams is associative, up to the identification of
`R((ν + ν') + ν'')` with `R(ν + (ν' + ν''))`. -/
theorem parabolicInclusion_assoc {ν'' : Multiset I} (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν')
    (z : KLRAlgebra Q ν'') :
    congr Q (add_assoc ν ν' ν'')
        (parabolicInclusion Q (ν + ν') ν'' (parabolicInclusion Q ν ν' (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      parabolicInclusion Q ν (ν' + ν'') (x ⊗ₜ[k] parabolicInclusion Q ν' ν'' (y ⊗ₜ[k] z)) :=
  juxt_assoc Q x y z

end General

section Pair

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- For two different vertices `i`, `j` with `Q j i (u, v) = Q i j (v, u)`, the parabolic
inclusion of `R(i) ⊗ R(j)` into `R(i + j)` is injective. -/
theorem parabolicInclusion_injective_pair {i j : I} (hij : i ≠ j)
    (hQ : Q j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q i j)) :
    Function.Injective (parabolicInclusion Q {i} {j}) :=
  (injective_iff_map_eq_zero (juxt Q {i} {j})).2 (juxt_pair_injective Q hij hQ)

/-- For two different vertices `i`, `j` the image of the parabolic inclusion is
`1_{ij} R(i + j) 1_{ij}`. -/
theorem exists_parabolicInclusion_eq_iff_pair {i j : I} (hij : i ≠ j)
    (s : Seq ({i} : Multiset I)) (s' : Seq ({j} : Multiset I))
    (y : KLRAlgebra Q (({i} : Multiset I) + {j})) :
    (∃ z, parabolicInclusion Q {i} {j} z = y) ↔
      idem Q (s.append s') * y * idem Q (s.append s') = y := by
  constructor
  · rintro ⟨z, rfl⟩
    have h : parabolicInclusion Q {i} {j} z = parabolicInclusion Q {i} {j} (1 * z * 1) := by
      rw [one_mul, mul_one]
    conv_rhs => rw [h]
    rw [map_mul, map_mul]
    change idem Q (s.append s') * juxt Q {i} {j} z * idem Q (s.append s') =
      juxt Q {i} {j} 1 * juxt Q {i} {j} z * juxt Q {i} {j} 1
    rw [juxt_one, splitIdem_pair Q s s']
  · intro h
    refine exists_juxt_eq_of_idem_mul Q hij s s' y ?_ ?_
    · rw [← h, mul_assoc, idem_mul_idem]
    · rw [← h, ← mul_assoc, ← mul_assoc, idem_mul_idem]

end Pair

section Examples

/-- The concatenation of the sequence `0` and the sequence `1` is the sequence `01`. -/
theorem append_example (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2))) :
    (i.append j).1 = ![0, 1] := by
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

/-- For two strands of the colours `0` and `1`, the parabolic inclusion sends `1_0 ⊗ 1_1` to
the idempotent of the sequence `01`, with the strand of the left factor on the left. -/
theorem parabolicInclusion_idem_example :
    ∀ (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2)))
      (s : Seq (({0} : Multiset (Fin 2)) + {1})), s.1 = ![0, 1] →
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) {0} {1}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) j) =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro i j s hs
  rw [parabolicInclusion_idem]
  congr 1
  exact Subtype.ext ((append_example i j).trans hs.symm)

/-- The parabolic inclusion does not preserve the unit: for the colours `0` and `1` the image
`1_{01}` of the unit is not the unit `1_{01} + 1_{10}`. -/
theorem parabolicInclusion_not_unital :
    parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) ({0} : Multiset (Fin 2)) {1} 1 ≠
      1 := by
  intro h
  have hν : (({0} : Multiset (Fin 2)) + {1}).Nodup := by decide
  let Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℚ := fun _ _ => 1
  let t : Seq (({0} : Multiset (Fin 2)) + {1}) := ⟨![1, 0], by decide⟩
  have ht : ∀ (i : Seq ({0} : Multiset (Fin 2))) (j : Seq ({1} : Multiset (Fin 2))),
      idem Q (i.append j) * idem Q t = 0 := by
    intro i j
    refine idem_mul_idem_of_ne Q fun e => ?_
    have e0 := congrArg (fun s : Seq (({0} : Multiset (Fin 2)) + {1}) => s.1 ⟨0, by decide⟩) e
    rw [append_example i j] at e0
    exact absurd e0 (by decide)
  have h2 : parabolicInclusion Q ({0} : Multiset (Fin 2)) {1} 1 * idem Q t = 0 := by
    rw [(parabolicInclusion_one Q).1, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j _ => ht i j
  rw [h, one_mul] at h2
  exact idem_ne_zero_of_nodup Q hν (fun _ _ _ => rfl) t h2

/-- The strands of the right factor keep their order: for three colours `0`, `1`, `2`, the
image of `1_0 ⊗ 1_{12}` is the idempotent of the sequence `012`. -/
theorem parabolicInclusion_idem_example_three :
    ∀ (i : Seq ({0} : Multiset (Fin 3))) (j : Seq ({1, 2} : Multiset (Fin 3)))
      (s : Seq (({0} : Multiset (Fin 3)) + {1, 2})), j.1 = ![1, 2] → s.1 = ![0, 1, 2] →
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) {0} {1, 2}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) j) =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro i j s hj hs
  rw [parabolicInclusion_idem]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft, hs]
    have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
    subst ha
    exact Multiset.mem_singleton.mp (Seq.mem i _)
  · rw [Seq.append_posRight, hj, hs]
    obtain ⟨b, hb⟩ := b
    have hb' : b < 2 := hb
    interval_cases b <;> rfl

/-- The strands of the left factor keep their order: for three colours `0`, `1`, `2`, the image
of `1_{01} ⊗ 1_2` is the idempotent of the sequence `012`. -/
theorem parabolicInclusion_idem_example_left :
    ∀ (i : Seq ({0, 1} : Multiset (Fin 3))) (j : Seq ({2} : Multiset (Fin 3)))
      (s : Seq (({0, 1} : Multiset (Fin 3)) + {2})), i.1 = ![0, 1] → s.1 = ![0, 1, 2] →
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) {0, 1} {2}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) j) =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro i j s hi hs
  rw [parabolicInclusion_idem]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft, hi, hs]
    obtain ⟨a, ha⟩ := a
    have ha' : a < 2 := ha
    interval_cases a <;> rfl
  · rw [Seq.append_posRight, hs]
    have hb : b = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp b.2)
    subst hb
    exact Multiset.mem_singleton.mp (Seq.mem j _)

/-- A dot of the right factor keeps its sign: with an empty left factor the image of
`1 ⊗ x_1 1_0` is `x_1 1_0`. -/
theorem parabolicInclusion_dot_empty_example :
    ∀ (i : Seq (0 : Multiset (Fin 1))) (j : Seq ({0} : Multiset (Fin 1)))
      (a : Fin (Multiset.card ({0} : Multiset (Fin 1))))
      (c : Fin (Multiset.card ((0 : Multiset (Fin 1)) + {0})))
      (s : Seq ((0 : Multiset (Fin 1)) + {0})),
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) 0 {0}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          dot (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) a j) =
        dot (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) c s := by
  intro i j a c s
  rw [parabolicInclusion_dot_right]
  congr 1
  · exact Fin.ext (by have := c.2; have := (posRight 0 {0} a).2; simp at *; omega)
  · exact Subtype.ext (funext fun _ => Subsingleton.elim _ _)

/-- Past a left factor of one strand, a dot on the first of the two strands of the right factor
lands on the middle strand: the image of `1_0 ⊗ x_1 1_{12}` is `x_2 1_{012}`, strands being
counted from `1`. -/
theorem parabolicInclusion_dot_example_three :
    ∀ (i : Seq ({0} : Multiset (Fin 3))) (j : Seq ({1, 2} : Multiset (Fin 3)))
      (s : Seq (({0} : Multiset (Fin 3)) + {1, 2})), j.1 = ![1, 2] → s.1 = ![0, 1, 2] →
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) {0} {1, 2}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          dot (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) ⟨0, by decide⟩ j) =
        dot (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) ⟨1, by decide⟩ s := by
  intro i j s hj hs
  rw [parabolicInclusion_dot_right]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  rcases pos_cases c with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [Seq.append_posLeft, hs]
    have ha : a = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp a.2)
    subst ha
    exact Multiset.mem_singleton.mp (Seq.mem i _)
  · rw [Seq.append_posRight, hj, hs]
    obtain ⟨b, hb⟩ := b
    have hb' : b < 2 := hb
    interval_cases b <;> rfl

/-- The empty diagram on the left is the identity for juxtaposition: the image of `1 ⊗ 1_0` is
the idempotent of the sequence `0`. -/
theorem parabolicInclusion_idem_empty_example :
    ∀ (i : Seq (0 : Multiset (Fin 1))) (j : Seq ({0} : Multiset (Fin 1)))
      (s : Seq ((0 : Multiset (Fin 1)) + {0})),
      parabolicInclusion (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) 0 {0}
        (idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) i ⊗ₜ[ℚ]
          idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) j) =
        idem (fun _ _ => (1 : MvPolynomial (Fin 2) ℚ)) s := by
  intro i j s
  rw [parabolicInclusion_idem]
  congr 1
  exact Subtype.ext (funext fun _ => Subsingleton.elim _ _)

end Examples

end KLRAlgebra.ParabolicInclusionSanity
