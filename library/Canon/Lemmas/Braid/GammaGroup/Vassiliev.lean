/-
Alternating sums over the resolutions of a marked braid word as relators of the group ring.
-/
import Canon.Lemmas.Braid.MarkedWordSum
import Canon.Lemmas.Braid.Dehornoy.SigmaWord
import Canon.Lemmas.Braid.GammaGroup.Relators
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Vassiliev.SingularAlexander
import Canon.Lemmas.Vassiliev.SingularCriterion

/-!
# Marked braid words, relators and Vassiliev invariants of knots

The alternating sum of the braids of a marked braid word with `k` marks is, in the group ring of
the braid group, a product `(x₁ - 1) ⋯ (x_k - 1) Y`: here `Y` is the braid of the word in which
every marked letter is the inverse of a generator, and `x_j` is the conjugate of the square of
the generator of the `j`-th marked letter by the part of that word before the letter, a pure
braid (`Braid.MarkedWord.IsMarked.exists_altSum_eq_prod`).

By the singular Alexander theorem every singular knot has a positive resolution whose knots are
the closures of the braids of one marked word. Hence an isotopy invariant of knots whose linear
extension to the group rings of the braid groups vanishes on the products
`(x₁ - 1) ⋯ (x_s - 1) Y` with more than `d` pure factors and `Y` a braid with one cycle is a
Vassiliev invariant of order at most `d` (`Braid.isVassilievOfOrderLE_of_relators`).

## Main results

* `GroupAlgebra.single_mul_prod_sub_one_mul`: a group element passes through a product of
  factors `x - 1` by conjugating them.
* `Braid.MarkedWord.IsMarked.exists_altSum_eq_prod`: the alternating sum of a marked word as a
  relator.
* `Braid.isVassilievOfOrderLE_of_relators`: the criterion.
* `Braid.ClosureGammaRel.isVassilievOfOrderLE`: an additive invariant of the classes of `R_n` is
  a Vassiliev invariant of order less than `n`.
-/

open MonoidAlgebra

open scoped Manifold

namespace GroupAlgebra

variable {G : Type*} [Group G]

/-- In the group ring, a group element moves through a product of factors `x - 1` by conjugating
every `x`: `g (x₁ - 1) ⋯ (x_s - 1) y = (g x₁ g⁻¹ - 1) ⋯ (g x_s g⁻¹ - 1) g y`. -/
theorem single_mul_prod_sub_one_mul (g : G) (xs : List G) (y : G) :
    single g (1 : ℤ) * ((xs.map fun x => single x (1 : ℤ) - 1).prod * single y 1) =
      ((xs.map fun x => g * x * g⁻¹).map fun x => single x (1 : ℤ) - 1).prod *
        single (g * y) 1 := by
  induction xs with
  | nil => simp [single_mul_single]
  | cons x xs ih =>
    have e : single g (1 : ℤ) * (single x (1 : ℤ) - 1) =
        (single (g * x * g⁻¹) (1 : ℤ) - 1) * single g (1 : ℤ) := by
      rw [mul_sub, sub_mul, single_mul_single, single_mul_single, mul_one, mul_one, one_mul,
        inv_mul_cancel_right]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.map_cons, List.prod_cons, mul_assoc,
      ← mul_assoc (single g (1 : ℤ)), e, mul_assoc, ih]
    simp only [mul_assoc]

end GroupAlgebra

namespace Braid

open BraidGroup

variable {n k : ℕ}

namespace MarkedWord

/-- The value in the group ring of the braid group of a marked word, a marked letter standing
for the difference of the generator and its inverse, is a relator: a product of factors `x - 1`
with `x` a pure braid, one for each marked letter, times the braid of the word in which every
marked letter is the inverse of a generator. -/
theorem exists_crossedValue_eq (w : MarkedWord n k) :
    ∃ xs : List (BraidGroup n), xs.length = (marks w).length ∧
      (∀ x ∈ xs, x ∈ PureBraidGroup n) ∧
      crossedValue (fun i b => single (mk n (FreeGroup.mk [(i, b)])) (1 : ℤ))
          (fun _ => AddMonoidHom.id _) 1 w =
        (xs.map fun x => single x (1 : ℤ) - 1).prod *
          single (mk n (FreeGroup.mk (w.resolve fun _ => false))) 1 := by
  induction w with
  | nil =>
    refine ⟨[], rfl, by simp, ?_⟩
    rw [resolve_nil, mk_mk_nil, List.map_nil, List.prod_nil, one_mul, ← one_def]
    rfl
  | cons l w ih =>
    obtain ⟨xs, hlen, hpure, hval⟩ := ih
    have hconj : ∀ g : BraidGroup n, ∀ x ∈ xs.map fun x => g * x * g⁻¹,
        x ∈ PureBraidGroup n := by
      intro g x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact (PureBraidGroup.instNormal n).conj_mem y (hpure y hy) g
    rcases l with ⟨i, b | j⟩
    · refine ⟨xs.map fun x =>
          mk n (FreeGroup.mk [(i, b)]) * x * (mk n (FreeGroup.mk [(i, b)]))⁻¹,
        by rw [List.length_map, marks_cons_inl, hlen], hconj _, ?_⟩
      change single (mk n (FreeGroup.mk [(i, b)])) (1 : ℤ) * crossedValue _ _ 1 w = _
      rw [hval, GroupAlgebra.single_mul_prod_sub_one_mul, resolve_cons_inl,
        ← BraidGroup.mk_mk_append]
      rfl
    · refine ⟨σ i ^ 2 :: xs.map fun x => (σ i)⁻¹ * x * (σ i)⁻¹⁻¹,
        by rw [List.length_cons, List.length_map, marks_cons_inr, List.length_cons, hlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (MonoidHom.mem_ker).2 (toPerm_σ_sq i)
        · exact hconj _ x hx
      · change (single (mk n (FreeGroup.mk [(i, true)])) (1 : ℤ) -
          single (mk n (FreeGroup.mk [(i, false)])) (1 : ℤ)) * crossedValue _ _ 1 w = _
        have e : single (mk n (FreeGroup.mk [(i, true)])) (1 : ℤ) -
            single (mk n (FreeGroup.mk [(i, false)])) (1 : ℤ) =
            (single (σ i ^ 2) (1 : ℤ) - 1) * single (σ i)⁻¹ (1 : ℤ) := by
          rw [mk_mk_singleton_true, mk_mk_singleton_false, sub_mul, single_mul_single, mul_one,
            one_mul, pow_two, mul_inv_cancel_right]
        rw [e, hval, mul_assoc, GroupAlgebra.single_mul_prod_sub_one_mul, resolve_cons_inr,
          mk_mk_cons_false, List.map_cons, List.prod_cons, mul_assoc]

/-- **The alternating sum of the braids of a marked word is a relator.** In the group ring of
the braid group, the alternating sum of the braids of a marked word with `k` marks is a product
`(x₁ - 1) ⋯ (x_k - 1) Y` with pure braids `x_j`, where `Y` is the braid of the word in which
every marked letter is the inverse of a generator. -/
theorem IsMarked.exists_altSum_eq_prod {w : MarkedWord n k} (hw : w.IsMarked) :
    ∃ xs : List (BraidGroup n), xs.length = k ∧ (∀ x ∈ xs, x ∈ PureBraidGroup n) ∧
      altSum (fun u => single (mk n (FreeGroup.mk u)) (1 : ℤ)) w =
        (xs.map fun x => single x (1 : ℤ) - 1).prod *
          single (mk n (FreeGroup.mk (w.resolve fun _ => false))) 1 := by
  obtain ⟨xs, hlen, hpure, hval⟩ := exists_crossedValue_eq w
  refine ⟨xs, hlen.trans hw.length_marks, hpure, ?_⟩
  rw [← hval]
  have h := hw.altSum_eq_crossedValue
    (c := fun i b => single (mk n (FreeGroup.mk [(i, b)])) (1 : ℤ))
    (T := fun _ => AddMonoidHom.id _)
    (f := fun u => single (mk n (FreeGroup.mk u)) (1 : ℤ)) (fun i b u => by
      change single (mk n (FreeGroup.mk ((i, b) :: u))) (1 : ℤ) =
        single (mk n (FreeGroup.mk [(i, b)])) (1 : ℤ) * single (mk n (FreeGroup.mk u)) (1 : ℤ)
      rw [single_mul_single, mul_one, ← BraidGroup.mk_mk_append]
      rfl)
  rw [h, mk_mk_nil, ← one_def]

end MarkedWord

/-- **Relators and Vassiliev invariants.** Let `v` be an isotopy invariant of knots in `ℝ³` with
values in an abelian group, and let `Φ N` be additive maps on the group rings of the braid
groups with `Φ N β = v K` for every braid `β` on `N` strands and every knot `K` that is a
closure of `β`.  If `Φ` vanishes on the relators `(x₁ - 1) ⋯ (x_s - 1) Y` with more than `d`
factors, `x₁, …, x_s` pure braids and `Y` a braid whose permutation is one cycle, then `v` is a
Vassiliev invariant of order at most `d`. -/
theorem isVassilievOfOrderLE_of_relators {A : Type*} [AddCommGroup A] (d : ℕ)
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    (Φ : ∀ N : ℕ, MonoidAlgebra ℤ (BraidGroup N) →+ A)
    (hΦ : ∀ (N : ℕ) (β : BraidGroup N)
      (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosure β K → Φ N (single β 1) = v K)
    (hrel : ∀ (N : ℕ) (xs : List (BraidGroup N)) (Y : BraidGroup N), d < xs.length →
      (∀ x ∈ xs, x ∈ PureBraidGroup N) →
      (∀ i j : Fin N, (BraidGroup.toPerm N Y).SameCycle i j) →
        Φ N ((xs.map fun x => single x (1 : ℤ) - 1).prod * single Y 1) = 0) :
    Knot.Link.IsVassilievOfOrderLE d v := by
  refine Knot.Link.isVassilievOfOrderLE_of_exists_isPositiveResolution d v hv fun k K hk => ?_
  obtain ⟨T, N, w, hT, hw, hcl⟩ := Vassiliev.exists_markedWord_isPositiveResolution_of_knot K
  refine ⟨T, hT, ?_⟩
  obtain ⟨xs, hlen, hpure, hsum⟩ := hw.exists_altSum_eq_prod
  have h1 : ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) =
      w.altSum fun u => Φ N (single (BraidGroup.mk N (FreeGroup.mk u)) (1 : ℤ)) :=
    Finset.sum_congr rfl fun ε _ => congrArg _ (hΦ N _ (T ε) (hcl ε)).symm
  rw [h1, MarkedWord.altSum_map (Φ N), hsum]
  exact hrel N xs _ (hlen ▸ hk) hpure (hcl fun _ => false).sameCycle_toPerm

/-- **An additive invariant of the classes of `R_n` is a Vassiliev invariant of order less than
`n`.** Let `v` be a map on the knots in `ℝ³` with values in an abelian group, constant on the
classes of `R_n` (`Braid.ClosureGammaRel n`), `n` positive, and additive under the connected sum.
Then `v` is a Vassiliev invariant of order at most `n - 1`: its linear extension to the group
rings of the braid groups (`Braid.closureSum`) vanishes on the relators with at least `n` pure
factors (`Braid.closureSum_relator`). -/
theorem ClosureGammaRel.isVassilievOfOrderLE {A : Type*} [AddCommGroup A] (n : ℕ) (hn : 0 < n)
    (v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A)
    (hv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ClosureGammaRel n K K' → v K = v K')
    (hadd : ∀ K₁ K₂ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsConnectedSum K₁ K₂ K → v K = v K₁ + v K₂) :
    Knot.Link.IsVassilievOfOrderLE (n - 1) v := by
  have hiso : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L' := fun L L' h =>
    hv L L' (ClosureGammaRel.of_isotopic n h)
  refine isVassilievOfOrderLE_of_relators (n - 1) v hiso (closureSum v)
    (fun N β K h => closureSum_of v hiso h) fun N xs Y hlen hpure hY => ?_
  have h := closureSum_relator n v hv hadd (xs.map fun x => (x, 0))
    (fun p hp => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      exact hpure x hx)
    (by
      rw [List.map_map]
      have : (xs.map ((fun p : BraidGroup N × ℕ => p.2 + 1) ∘ fun x => (x, 0))).sum =
          xs.length := by
        simp [Function.comp_def]
      omega)
    (fun h0 => by
      rw [List.map_eq_nil_iff] at h0
      rw [h0] at hlen
      simp at hlen) Y hY
  rw [List.map_map] at h
  exact h

end Braid
