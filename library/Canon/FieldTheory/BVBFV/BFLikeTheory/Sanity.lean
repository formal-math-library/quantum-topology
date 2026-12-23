/-
Tests for BF-like theories.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory
import Canon.FieldTheory.BVBFV.Interaction.Sanity
import Canon.FieldTheory.BVBFV.LieTheory.Sanity
import Canon.Lemmas.Checks.BVBFVInteraction.YangMills
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.CubicBracket
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamMonomial
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Manifold.DeRham
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.List.OfFn

/-!
# Tests for `BVBFV.BFLikeTheory` and unimodularity

* The examples of the source that are not in `LieTheory`: mechanics with any polynomial Hamiltonian,
  a Poisson sigma model, and Yang–Mills theory on a surface, which is one exactly for an invariant
  form.
* Components of different shifts: a line acting on a complex gives a theory, and with a wrong sign
  the master equation fails.  A connection on a graded plane gives a theory, which is unimodular
  exactly when the supertrace of the connection vanishes.
* A bivector that violates the Jacobi identity gives no theory.
* For shifts one the theories are the interactions that satisfy the master equation.
* A polynomial is the one of a BF-like theory exactly when all its multiples solve the whole master
  equation, in which the derivatives of the coefficients enter.
* Along given forms for the fields the density `V(A, B)` is a polynomial, and its Taylor
  coefficients come from the monomials of each order.
* BF theory of a Lie algebra is unimodular exactly when the Lie algebra is.
-/

namespace BVBFV

noncomputable section

open scoped Manifold ContDiff

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The integer by which the constants of the words `L` enter the master equation at `w`. -/
def wordBracket (n : ℕ) (k : ι → ℤ) (L : List (ℤ × List (ι ⊕ ι))) (w : List (ι ⊕ ι)) : ℤ :=
  ∑ s : Fin L.length, ∑ t : Fin L.length, ∑ a : Fin (L.get s).2.length,
    ∑ b : Fin (L.get t).2.length,
      if ∃ i, (L.get s).2.get a = Sum.inl i ∧ (L.get t).2.get b = Sum.inr i then
        ∑ σ : ({p // p ≠ a} ⊕ {p // p ≠ b}) → Fin w.length,
          if (∀ p, w.get (σ (Sum.inl p)) = (L.get s).2.get p.1) ∧
              (∀ p, w.get (σ (Sum.inr p)) = (L.get t).2.get p.1) ∧ Function.Bijective σ then
            (((n + 1) * shiftedDegree n k ((L.get s).2.get a)).negOnePow *
              sortingSign (((0 : ℤ), 1) :: (List.finRange (L.get s).2.length).map fun p =>
                (shiftedDegree n k ((L.get s).2.get p), if p = a then 0 else 1)) *
              sortingSign (((0 : ℤ), 1) :: (List.finRange (L.get t).2.length).map fun p =>
                (shiftedDegree n k ((L.get t).2.get p), if p = b then 0 else 1)) *
              sortingSign (α := WithBot (Fin w.length))
                (((0 : ℤ), ⊥) ::
                  (List.finRange (L.get s).2.length).filterMap (fun p => if h : p ≠ a then
                    some (shiftedDegree n k ((L.get s).2.get p),
                      ((σ (Sum.inl ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length))) else none) ++
                  ((0 : ℤ), ⊥) ::
                  (List.finRange (L.get t).2.length).filterMap (fun p => if h : p ≠ b then
                    some (shiftedDegree n k ((L.get t).2.get p),
                      ((σ (Sum.inr ⟨p, h⟩) : Fin w.length) : WithBot (Fin w.length)))
                    else none)) : ℤˣ) * ((L.get s).1 * (L.get t).1)
          else 0
      else 0

/-- The expression of the master equation for words with constants. -/
theorem masterCoefficient_words {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] (k : ι → ℤ) (L : List (ℤ × List (ι ⊕ ι)))
    (w : List (ι ⊕ ι)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient k (fun t : Fin L.length => (L.get t).2.length) (fun t => (L.get t).2.get)
      (fun t => ⟨0, constantForm ((L.get t).1 : ℝ) x⟩) w v =
        if q = 0 then (wordBracket n k L w : ℝ) else 0 := by
  have hc : ∀ s t : Fin L.length, wedgeValue [(⟨0, constantForm ((L.get s).1 : ℝ) x⟩ :
      HomForm (EuclideanSpace ℝ (Fin (n + 1)))), ⟨0, constantForm ((L.get t).1 : ℝ) x⟩] v =
        if q = 0 then ((L.get s).1 : ℝ) * (L.get t).1 else 0 := fun s t =>
    wedgeValue_constant_pair _ _ v
  unfold masterCoefficient wordBracket
  rcases eq_or_ne q 0 with rfl | hq
  · rw [if_pos rfl, Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hP : ∃ i, (L.get s).2.get a = Sum.inl i ∧ (L.get t).2.get b = Sum.inr i
    · rw [if_pos hP, Int.cast_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hR : (∀ p, w.get (σ (Sum.inl p)) = (L.get s).2.get p.1) ∧
          (∀ p, w.get (σ (Sum.inr p)) = (L.get t).2.get p.1) ∧ Function.Bijective σ
      · rw [if_pos ⟨hP, hR.2.2, hR.1, hR.2.1⟩, if_pos hR, hc, if_pos rfl]
        push_cast
        rfl
      · rw [if_neg fun h => hR ⟨h.2.2.1, h.2.2.2, h.2.1⟩, if_neg hR, Int.cast_zero]
    · rw [if_neg hP, Int.cast_zero]
      exact Finset.sum_eq_zero fun σ _ => if_neg fun h => hP h.1
  · rw [if_neg hq]
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs
    · rw [hc, if_neg hq, mul_zero]
    · rfl

omit [Fintype ι] [DecidableEq ι] in
/-- The letters of a word at some of its places. -/
theorem map_get_subtype (u : List (ι ⊕ ι)) (P : Fin u.length → Prop) [DecidablePred P] :
    ((Finset.univ : Finset {p // P p}).val.map fun p => u.get p.1) =
      (((List.finRange u.length).filter P).map u.get : List (ι ⊕ ι)) := by
  have h := congrArg Finset.val (Finset.subtype_map (s := Finset.univ) P)
  rw [Finset.subtype_univ, Finset.map_val, Finset.filter_val] at h
  have h' := congrArg (Multiset.map u.get) h
  rw [Multiset.map_map] at h'
  exact h'

omit [Fintype ι] [DecidableEq ι] in
/-- The letters of a word, along a bijection onto its places. -/
theorem coe_eq_map {S : Type} [Fintype S] {w : List (ι ⊕ ι)} {σ : S → Fin w.length}
    (hσ : Function.Bijective σ) : (w : Multiset (ι ⊕ ι)) = Finset.univ.val.map (w.get ∘ σ) := by
  rw [show w.get ∘ σ = w.get ∘ Equiv.ofBijective σ hσ from rfl, ← Multiset.map_map,
    Multiset.map_univ_val_equiv, Fin.univ_val_map, List.ofFn_get]

/-- For the master equation of words with constants it suffices to look at the letters that are left
when `A^i` is taken out of one of them and `B_i` out of another. -/
theorem wordBracket_eq_zero (n : ℕ) (k : ι → ℤ) (L : List (ℤ × List (ι ⊕ ι)))
    (h : ∀ (s t : Fin L.length) (a : Fin (L.get s).2.length) (b : Fin (L.get t).2.length),
      (∃ i, (L.get s).2.get a = Sum.inl i ∧ (L.get t).2.get b = Sum.inr i) →
        ∀ w ∈ ((((List.finRange _).filter (· ≠ a)).map (L.get s).2.get) ++
          (((List.finRange _).filter (· ≠ b)).map (L.get t).2.get)).permutations',
            wordBracket n k L w = 0) (w : List (ι ⊕ ι)) : wordBracket n k L w = 0 := by
  by_contra hw
  obtain ⟨s, -, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨t, -, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  obtain ⟨a, -, h₃⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₂
  obtain ⟨b, -, h₄⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₃
  obtain ⟨hP, h₅⟩ := ite_ne_right_iff.1 h₄
  obtain ⟨σ, -, h₆⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₅
  obtain ⟨⟨hs, ht, hσ⟩, -⟩ := ite_ne_right_iff.1 h₆
  refine hw (h s t a b hP w (List.mem_permutations'.2 (Multiset.coe_eq_coe.1 ?_)))
  rw [coe_eq_map hσ, ← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum,
    Multiset.map_add, Multiset.map_map, Multiset.map_map, ← Multiset.coe_add, ← map_get_subtype,
    ← map_get_subtype]
  congr 1
  · exact Multiset.map_congr rfl fun p _ => hs p
  · exact Multiset.map_congr rfl fun p _ => ht p

end Words

/-- The expression of the master equation does not depend on the names of the monomials. -/
theorem masterCoefficient_equiv {n : ℕ} {ι S T : Type} [Fintype S] [Fintype T] (e : S ≃ T)
    (k : ι → ℤ) (arity : T → ℕ) (field : (t : T) → Fin (arity t) → ι ⊕ ι)
    (c : T → HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient k (fun s => arity (e s)) (fun s => field (e s)) (fun s => c (e s)) w v =
      masterCoefficient k arity field c w v := by
  unfold masterCoefficient
  refine Fintype.sum_equiv e _ _ fun s => ?_
  exact Fintype.sum_equiv e _ _ fun t => rfl

/-- For coefficients of top degree the master equation says nothing. -/
theorem masterCoefficient_eq_zero {n : ℕ} {M ι T : Type} [Fintype T] (k : ι → ℤ) (arity : T → ℕ)
    (field : (t : T) → Fin (arity t) → ι ⊕ ι)
    {c : M → T → HomForm (EuclideanSpace ℝ (Fin (n + 1)))} (hc : ∀ x t, (c x t).1 = n + 1)
    (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    masterCoefficient k arity field (c x) w v = 0 := by
  refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
    fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · refine mul_eq_zero_of_right _ ?_
    unfold wedgeValue
    split_ifs
    · rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt (by simp [degreeSum, hc]) (wedgeList _)]
      rfl
    · rfl
  · rfl

section Given

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {k : ι → ℤ}

/-- The polynomial of the theory `V` has the constants and words of the list `L`. -/
def HasWords (V : BFLikeTheory n M k) (L : List (ℤ × List (ι ⊕ ι))) : Prop :=
  ∃ e : Fin L.length ≃ V.Monomial, ∀ t, List.ofFn (V.field (e t)) = (L.get t).2 ∧
    ∀ x, V.coeffAt (e t) x = ⟨0, constantForm ((L.get t).1 : ℝ) x⟩

variable [Fintype ι] [DecidableEq ι]

/-- **Theories with constant coefficients**: words of total degree `d` with constants make a BF-like
theory if and only if they satisfy the master equation. -/
theorem exists_hasWords_iff [Nonempty M] {L : List (ℤ × List (ι ⊕ ι))} :
    (∃ V : BFLikeTheory n M k, HasWords V L) ↔
      (∀ t : Fin L.length, ∑ p, shiftedDegree n k ((L.get t).2.get p) = n + 1) ∧
        ∀ w, wordBracket n k L w = 0 := by
  refine ⟨?_, fun h => ⟨{ Monomial := Fin L.length
                          arity := fun t => (L.get t).2.length
                          field := fun t => (L.get t).2.get
                          coeffDegree := fun _ => 0
                          coeff := fun t => constantForm (L.get t).1
                          degree_eq := fun t => by rw [h.1 t, Nat.cast_zero, zero_add]
                          isSmooth := fun _ => isSmoothForm_constantForm _
                          closed := fun _ => extDeriv_constantForm _
                          masterEquation := fun w x q v => by
                            rw [masterCoefficient_words, h.2, Int.cast_zero, ite_self] },
    Equiv.refl _, fun t => ⟨List.ofFn_get _, fun _ => rfl⟩⟩⟩
  rintro ⟨V, e, he⟩
  have hg : ∀ t, (⟨V.arity (e t), V.field (e t)⟩ : Σ m, Fin m → ι ⊕ ι) =
      ⟨(L.get t).2.length, (L.get t).2.get⟩ := fun t =>
    List.ofFn_inj'.1 ((he t).1.trans (List.ofFn_get _).symm)
  obtain ⟨x⟩ := ‹Nonempty M›
  refine ⟨fun t => ?_, fun w => ?_⟩
  · have hd := V.degree_eq (e t)
    have h0 : V.coeffDegree (e t) = 0 := congrArg Sigma.fst ((he t).2 x)
    rw [h0, Nat.cast_zero, zero_add] at hd
    rw [← hd]
    exact congrArg (fun z : Σ m, Fin m → ι ⊕ ι => ∑ p, shiftedDegree n k (z.2 p)) (hg t).symm
  · let F : (Fin L.length → Σ m, Fin m → ι ⊕ ι) →
        (Fin L.length → HomForm (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ := fun z c =>
      masterCoefficient k (fun t => (z t).1) (fun t => (z t).2) c w ![]
    have h₁ : F (fun t => ⟨V.arity (e t), V.field (e t)⟩) (fun t => V.coeffAt (e t) x) = 0 :=
      (masterCoefficient_equiv e k V.arity V.field (fun t => V.coeffAt t x) w ![]).trans
        (V.masterEquation w x 0 ![])
    rw [funext hg, funext fun t => (he t).2 x] at h₁
    have h₂ := (masterCoefficient_words k L w x ![]).symm.trans h₁
    rw [if_pos rfl] at h₂
    exact Int.cast_eq_zero.1 h₂

end Given

section Parameter

/-- The sign of sorting is one if no two odd factors stand against the order of their keys. -/
theorem sortingSign_eq_one_of_even_pairs {α : Type*} [LinearOrder α] {l : List (ℤ × α)}
    (h : l.Pairwise fun x y => y.2 < x.2 → Even (x.1 * y.1)) : sortingSign l = 1 := by
  refine Int.negOnePow_even _ ?_
  induction l with
  | nil => exact Even.zero
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    refine Even.add ?_ (ih h.2)
    rw [← List.sum_map_mul_left]
    refine List.sum_induction Even (fun _ _ => Even.add) Even.zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    exact h.1 y (List.mem_of_mem_filter hy) (by simpa using (List.mem_filter.1 hy).2)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι T : Type} [Fintype T]

/-- The polynomial of the theory `V` has the monomials `word t` with the coefficients `c t`. -/
def HasMonomials {k : ι → ℤ} (V : BFLikeTheory n M k) (word : T → List (ι ⊕ ι)) {r : T → ℕ}
    (c : (t : T) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (r t)]→L[ℝ] ℝ) : Prop :=
  ∃ e : T ≃ V.Monomial, ∀ t, List.ofFn (V.field (e t)) = word t ∧
    ∀ x, V.coeffAt (e t) x = ⟨r t, c t x⟩

/-- No two of the monomials agree up to order, and none has an odd field twice. -/
def AreNormalMonomials (n : ℕ) (k : ι → ℤ) (word : T → List (ι ⊕ ι)) : Prop :=
  (∀ s t, (word s).Perm (word t) → s = t) ∧
    ∀ t (p p' : Fin (word t).length), (word t).get p = (word t).get p' → p ≠ p' →
      Even (shiftedDegree n k ((word t).get p))

open Classical in
/-- The coefficient of `dV` at the word `w`, for the polynomial `V` with the monomials `word t`,
whose coefficients have the derivatives `dc t`. -/
def derivativeCoefficient (k : ι → ℤ) (word : T → List (ι ⊕ ι))
    (dc : T → HomForm (EuclideanSpace ℝ (Fin (n + 1)))) (w : List (ι ⊕ ι)) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ t : T, ∑ σ : Fin (word t).length → Fin w.length,
    if Function.Bijective σ ∧ ∀ p, w.get (σ p) = (word t).get p then
      ((sortingSign ((List.finRange _).map fun p =>
        (shiftedDegree n k ((word t).get p), σ p)) : ℤˣ) : ℤ) * wedgeValue [dc t] v
    else 0

/-- The coefficient at `w` of the whole expression `dV + ∑ᵢ ± ∂V/∂A^i · ∂V/∂B_i` of the master
equation, for the polynomial `V` with the monomials `word t` and the coefficients `c t`. -/
def wholeCoefficient (k : ι → ℤ) (word : T → List (ι ⊕ ι)) {r : T → ℕ}
    (c : (t : T) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (r t)]→L[ℝ] ℝ)
    (w : List (ι ⊕ ι)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  derivativeCoefficient k word (fun t => ⟨r t + 1, Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x⟩) w v +
    masterCoefficient k (fun t => (word t).length) (fun t => (word t).get)
      (fun t => ⟨r t, c t x⟩) w v

/-- With a parameter `ε` the first term is linear in it and the second one quadratic. -/
theorem wholeCoefficient_smul (k : ι → ℤ) (word : T → List (ι ⊕ ι)) {r : T → ℕ}
    (c : (t : T) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (r t)]→L[ℝ] ℝ) (ε : ℝ)
    (w : List (ι ⊕ ι)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    wholeCoefficient k word (fun t => ε • c t) w x v =
      ε * derivativeCoefficient k word
          (fun t => ⟨r t + 1, Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x⟩) w v +
        ε ^ 2 * masterCoefficient k (fun t => (word t).length) (fun t => (word t).get)
          (fun t => ⟨r t, c t x⟩) w v := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  refine congr_arg₂ (· + ·) ?_ ?_
  · simp only [Manifold.extDeriv_smul]
    unfold derivativeCoefficient
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [mul_left_comm]
      exact congrArg (_ * ·) (wedgeValue_smul (V := E) [] [] ε
        (Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x) v)
    · rw [mul_zero]
  · unfold masterCoefficient
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl
      fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · have h : wedgeValue [(⟨r s, ε • c s x⟩ : HomForm E), ⟨r t, ε • c t x⟩] v =
          ε ^ 2 * wedgeValue [(⟨r s, c s x⟩ : HomForm E), ⟨r t, c t x⟩] v := by
        rw [sq, mul_assoc]
        exact (wedgeValue_smul (V := E) [] _ ε (c s x) v).trans (congrArg (ε * ·)
          (wedgeValue_smul (V := E) [⟨r s, c s x⟩] [] ε (c t x) v))
      exact (congrArg (_ * ·) h).trans (mul_left_comm _ _ _)
    · rw [mul_zero]

/-- The coefficient of `dV` at one of the monomials is a positive multiple of the derivative of the
coefficient there. -/
theorem exists_derivativeCoefficient_eq {k : ι → ℤ} {word : T → List (ι ⊕ ι)}
    (h : AreNormalMonomials n k word) (t : T) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ (dc : T → HomForm (EuclideanSpace ℝ (Fin (n + 1)))) {q : ℕ}
      (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        derivativeCoefficient k word dc (word t) v = N * wedgeValue [dc t] v := by
  classical
  let P : (Fin (word t).length → Fin (word t).length) → Prop := fun σ =>
    Function.Bijective σ ∧ ∀ p, (word t).get (σ p) = (word t).get p
  refine ⟨(Finset.univ.filter P).card, Finset.card_ne_zero_of_mem (Finset.mem_filter.2
    ⟨Finset.mem_univ id, Function.bijective_id, fun _ => rfl⟩), fun dc q v => ?_⟩
  unfold derivativeCoefficient
  rw [Finset.sum_eq_single t]
  · rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : P σ
    · rw [if_pos hσ, if_pos hσ, sortingSign_eq_one_of_even_pairs, Units.val_one, Int.cast_one,
        one_mul]
      rw [List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {p p'} hp hlt => ?_
      by_contra hne
      rw [Int.even_mul, not_or] at hne
      have hfix : ∀ p, ¬ Even (shiftedDegree n k ((word t).get p)) → σ p = p := fun p hp => by
        by_contra h'
        exact hp (hσ.2 p ▸ h.2 t (σ p) p (hσ.2 p) h')
      rw [hfix p hne.1, hfix p' hne.2] at hlt
      exact absurd hlt hp.asymm
    · rw [if_neg hσ, if_neg hσ]
  · intro s _ hs
    refine Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hs (h.1 s t ?_)
    refine Multiset.coe_eq_coe.1 ((coe_eq_map hσ.1).trans ?_).symm
    rw [show (word t).get ∘ σ = (word s).get from funext hσ.2, Fin.univ_val_map, List.ofFn_get]
  · exact fun h => absurd (Finset.mem_univ t) h

/-- **The master equation for every value of the parameter.**  A polynomial of total degree `d` is
the one of a BF-like theory exactly when `ε V` solves the whole master equation for every real
`ε`. -/
theorem exists_hasMonomials_iff {k : ι → ℤ} {word : T → List (ι ⊕ ι)}
    (h : AreNormalMonomials n k word) {r : T → ℕ}
    (hr : ∀ t, (r t : ℤ) + ∑ p, shiftedDegree n k ((word t).get p) = n + 1)
    {c : (t : T) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (r t)]→L[ℝ] ℝ}
    (hc : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c t)) :
    (∃ V : BFLikeTheory n M k, HasMonomials V word c) ↔
      ∀ (ε : ℝ) (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        wholeCoefficient k word (fun t => ε • c t) w x v = 0 := by
  simp only [wholeCoefficient_smul]
  constructor
  · rintro ⟨V, e, he⟩ ε w x q v
    have hg : (fun t => (⟨V.arity (e t), V.field (e t)⟩ : Σ m, Fin m → ι ⊕ ι)) =
        fun t => ⟨(word t).length, (word t).get⟩ := funext fun t =>
      List.ofFn_inj'.1 ((he t).1.trans (List.ofFn_get _).symm)
    let F : (T → Σ m, Fin m → ι ⊕ ι) → (T → HomForm (EuclideanSpace ℝ (Fin (n + 1)))) → ℝ :=
      fun z c' => masterCoefficient k (fun t => (z t).1) (fun t => (z t).2) c' w v
    have h₁ : F (fun t => ⟨V.arity (e t), V.field (e t)⟩) (fun t => V.coeffAt (e t) x) = 0 :=
      (masterCoefficient_equiv e k V.arity V.field (fun t => V.coeffAt t x) w v).trans
        (V.masterEquation w x q v)
    rw [hg, funext fun t => (he t).2 x] at h₁
    have h₂ : ∀ t, Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x = 0 := fun t => by
      have key : ∀ {d : ℕ} {f : (y : M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin d]→L[ℝ] ℝ},
          (∀ y, (⟨d, f y⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨r t, c t y⟩) →
            Manifold.extDeriv (𝓡∂ (n + 1)) f = 0 → Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x = 0 := by
        intro d f hf h₀
        obtain rfl : d = r t := congrArg Sigma.fst (hf x)
        rw [← (funext fun y => eq_of_heq (Sigma.mk.inj (hf y)).2 : f = c t), h₀]
        rfl
      exact key (he t).2 (V.closed (e t))
    rw [show derivativeCoefficient k word
        (fun t => ⟨r t + 1, Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x⟩) w v = 0 from
      Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun σ _ => by
        split_ifs
        · exact mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem (q := r t + 1)
            (List.mem_singleton.2 (congrArg (Sigma.mk (β := fun q =>
              EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) _) (h₂ t).symm)) v)
        · rfl, mul_zero, zero_add]
    exact mul_eq_zero_of_right _ h₁
  · intro h'
    have h₁ : ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        derivativeCoefficient k word
          (fun t => ⟨r t + 1, Manifold.extDeriv (𝓡∂ (n + 1)) (c t) x⟩) w v = 0 ∧
        masterCoefficient k (fun t => (word t).length) (fun t => (word t).get)
          (fun t => ⟨r t, c t x⟩) w v = 0 := fun w x q v => by
      constructor <;> linarith [h' 1 w x q v, h' (-1) w x q v]
    refine ⟨{ Monomial := T
              arity := fun t => (word t).length
              field := fun t => (word t).get
              coeffDegree := r
              coeff := c
              degree_eq := hr
              isSmooth := hc
              closed := fun t => funext fun x => ContinuousAlternatingMap.ext fun v => ?_
              masterEquation := fun w x q v => (h₁ w x q v).2 }, Equiv.refl _,
      fun t => ⟨List.ofFn_get _, fun _ => rfl⟩⟩
    obtain ⟨N, hN, hd⟩ := exists_derivativeCoefficient_eq h t
    exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (n + 1))) _ v).symm.trans
      ((mul_eq_zero.1 ((hd _ v).symm.trans (h₁ (word t) x (r t + 1) v).1)).resolve_left
        (Nat.cast_ne_zero.2 hN))

end Parameter

section Taylor

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} {k : ι → ℤ}

/-- A common factor of the last forms comes out of a product once for each of them. -/
theorem wedgeValue_map_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (a : ℝ) {N : ℕ} (v : Fin N → V) : ∀ l pre : List (HomForm V),
    wedgeValue (pre ++ l.map fun φ => ⟨φ.1, a • φ.2⟩) v = a ^ l.length * wedgeValue (pre ++ l) v
  | [], pre => by simp
  | φ :: l, pre => by
    refine (wedgeValue_smul pre _ a φ.2 v).trans ?_
    have h := wedgeValue_map_smul a v l (pre ++ [φ])
    rw [List.append_assoc, List.append_assoc] at h
    rw [List.length_cons, pow_succ', mul_assoc]
    exact congrArg (a * ·) h

/-- **The Taylor expansion of `V(A, B)`**: along the forms `φ` for the fields the density is a
polynomial, and its term of order `m` comes from the monomials with `m` fields. -/
theorem exists_polynomial_valueAt (V : BFLikeTheory n M k) (x : M)
    (φ : ι ⊕ ι → HomForm (EuclideanSpace ℝ (Fin (n + 1))))
    (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) : ∃ P : Polynomial ℝ,
      (∀ a : ℝ, LieTheory.valueAt V x (fun z => ⟨(φ z).1, a • (φ z).2⟩) v = P.eval a) ∧
      ∀ m, P.coeff m = ∑ t with V.arity t = m,
        wedgeValue (V.coeffAt t x :: List.ofFn fun p => φ (V.field t p)) v := by
  refine ⟨∑ t, Polynomial.monomial (V.arity t)
    (wedgeValue (V.coeffAt t x :: List.ofFn fun p => φ (V.field t p)) v), fun a => ?_, fun m => ?_⟩
  · rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Polynomial.eval_monomial, mul_comm]
    have h := wedgeValue_map_smul a v (List.ofFn fun p => φ (V.field t p)) [V.coeffAt t x]
    rw [List.map_ofFn, List.length_ofFn] at h
    exact h
  · rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun t _ => Polynomial.coeff_monomial

end Taylor

section Interaction

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The theories whose shifts are all one are the interactions that satisfy the master equation. -/
theorem exists_toInteraction_eq_iff (I : Interaction n M ι) :
    (∃ V : BFLikeTheory n M (1 : ι → ℤ), V.toInteraction = I) ↔ I.SatisfiesCME := by
  refine ⟨?_, fun h => ⟨{ Monomial := I.Monomial
                          arity := I.arity
                          field := I.field
                          coeffDegree := I.coeffDegree
                          coeff := I.coeff
                          degree_eq := fun t => by rw [shiftedDegree_one, I.degree_eq]
                          isSmooth := I.isSmooth
                          closed := I.closed
                          masterEquation := fun w x q v => (masterCoefficient_one I w x v).trans
                            (by rw [h w x q v, mul_zero]) }, rfl⟩⟩
  rintro ⟨V, rfl⟩
  exact V.satisfiesCME_toInteraction

end Interaction

section LieAlgebra

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤]
  [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)

/-- **Non-abelian BF theory**: a short loop puts minus the trace of `ad A` at its vertex. -/
theorem loopCoefficient_bf_eq_neg_trace (m : ι) (x : M)
    (v : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) :
    (BFLikeTheory.bf n M b).loopCoefficient [Sum.inl m] x v =
      -LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 (b m)) := by
  rw [BFLikeTheory.loopCoefficient_toInteraction,
    show (BFLikeTheory.bf n M b).toInteraction = Interaction.bf n M b from rfl, loopCoefficient_bf,
    ← mul_assoc, ← pow_add, (show Odd (n + 1 + n) from ⟨n, by ring⟩).neg_one_pow, neg_one_mul,
    LinearMap.trace_eq_matrix_trace ℝ b]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    (LinearMap.toMatrix_apply b b (LieAlgebra.ad ℝ 𝔤 (b m)) i i).symm)

/-- Non-abelian BF theory is unimodular exactly when the Lie algebra is. -/
theorem isUnimodular_bf_iff [Nonempty M] : (BFLikeTheory.bf n M b).IsUnimodular ↔
    ∀ u : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 u) = 0 := by
  refine ⟨fun h u => ?_, fun h =>
    (BFLikeTheory.isUnimodular_toInteraction _).1 (isUnimodular_bf b h)⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have h' : LinearMap.trace ℝ 𝔤 ∘ₗ (LieAlgebra.ad ℝ 𝔤 : 𝔤 →ₗ[ℝ] _) = 0 := b.ext fun m =>
    neg_eq_zero.1 ((loopCoefficient_bf_eq_neg_trace b m x ![]).symm.trans (h _ x 0 ![]))
  exact LinearMap.congr_fun h' u

end LieAlgebra

/-- **Two-dimensional Yang–Mills theory**: with a symmetric form `Q` on the dual of the Lie algebra
and a form `θ` of degree two, not zero at some point, `V = ½ ⟨B, [A, A]⟩ + ½ Q(B, B) θ` is a BF-like
theory exactly when `Q` is invariant. -/
theorem exists_yangMills_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (1 + 1)) M] [IsManifold (𝓡∂ (1 + 1)) ∞ M] {ι : Type}
    [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (b : Module.Basis ι ℝ 𝔤)
    (Q : LinearMap.BilinForm ℝ (Module.Dual ℝ 𝔤)) (hQ : ∀ φ ψ, Q φ ψ = Q ψ φ)
    {θ : (x : M) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm (𝓡∂ (1 + 1)) θ) {x : M} (hx : θ x ≠ 0) :
    (∃ V : BFLikeTheory 1 M (1 : ι → ℤ),
      V.toInteraction = Checks.YangMills.interaction b Q θ fun [_] => hθ) ↔
      ∀ (u : 𝔤) (φ ψ : Module.Dual ℝ 𝔤),
        Q (φ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) ψ + Q φ (ψ ∘ₗ LieAlgebra.ad ℝ 𝔤 u) = 0 :=
  (exists_toInteraction_eq_iff _).trans (Checks.YangMills.satisfiesCME_iff hQ hx)

section TopForm

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι : Type}

/-- **Top forms times functions of the fields of degree zero**: for a smooth form `τ` of top degree
and a polynomial `H` in these fields there is a BF-like theory with `V(A, B) = H(A, B) τ`. -/
theorem exists_topForm (k : ι → ℤ)
    {τ : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1)]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) τ) (H : MvPolynomial (ι ⊕ ι) ℝ)
    (hH : ∀ z ∈ H.vars, shiftedDegree n k z = 0) :
    ∃ V : BFLikeTheory n M k, ∀ (z : ι ⊕ ι → ℝ) (x : M)
      (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      ∑ t, wedgeValue [V.coeffAt t x] u * ∏ p, z (V.field t p) = MvPolynomial.eval z H * τ x u := by
  refine ⟨{ Monomial := H.support
            arity := fun m => (Finsupp.toMultiset m.1).toList.length
            field := fun m => (Finsupp.toMultiset m.1).toList.get
            coeffDegree := fun _ => n + 1
            coeff := fun m => H.coeff m.1 • τ
            degree_eq := fun m => ?_
            isSmooth := fun m => (Manifold.smoothForms (𝓡∂ (n + 1)) M (n + 1)).smul_mem _ hτ
            closed := fun m => Manifold.eq_zero_of_finrank_lt (by simp) _
            masterEquation := masterCoefficient_eq_zero _ _ _ fun _ _ => rfl }, fun z x u => ?_⟩
  · rw [Finset.sum_eq_zero fun p _ => hH _ ((MvPolynomial.mem_vars_iff_mem_support _).2 ⟨m.1, m.2,
      (Finsupp.mem_toMultiset _ _).1 (Multiset.mem_toList.1 (List.get_mem _ p))⟩), add_zero]
    push_cast
    rfl
  · have h : ∀ m : ι ⊕ ι →₀ ℕ, ∏ p, z ((Finsupp.toMultiset m).toList.get p) =
        ∏ i ∈ m.support, z i ^ m i := fun m => by
      classical
      refine (Fin.prod_univ_fun_getElem (Finsupp.toMultiset m).toList z).trans ?_
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList,
        Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
      simp only [Finsupp.count_toMultiset]
    refine Eq.trans ?_ ((Finset.sum_mul _ _ _).symm.trans
      (congrArg (· * τ x u) (MvPolynomial.eval_eq z H)).symm)
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) (Finset.sum_coe_sort H.support
      fun d => H.coeff d * (∏ i ∈ d.support, z i ^ d i) * τ x u)
    calc _ = H.coeff m.1 * τ x u * ∏ i ∈ m.1.support, z i ^ m.1 i :=
          congr_arg₂ (· * ·) (wedgeValue_singleton_apply _ u) (h m.1)
      _ = _ := mul_right_comm _ _ _

end TopForm

section Weights

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M]
  {τ : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **A connection on a graded plane**, `d = 1`: lines of the shifts `0` and `1` with the connection
forms `a τ` and `b τ`, hence `V = B₀ a τ A⁰ + B₁ b τ A¹`. -/
abbrev weights (hτ : Manifold.IsSmoothForm (𝓡∂ (0 + 1)) τ) (a b : ℝ) :
    BFLikeTheory 0 M (![0, 1] : Fin 2 → ℤ) where
  Monomial := Fin 2
  arity _ := 2
  field t := ![Sum.inr t, Sum.inl t]
  coeffDegree _ := 1
  coeff t := ![a, -b] t • τ
  degree_eq t := by simp [Fin.sum_univ_two, shiftedDegree]
  isSmooth t := (Manifold.smoothForms (𝓡∂ (0 + 1)) M 1).smul_mem _ hτ
  closed t := Manifold.eq_zero_of_finrank_lt (by simp) _
  masterEquation := masterCoefficient_eq_zero _ _ _ fun _ _ => rfl

/-- The theory is unimodular exactly when the supertrace of the connection vanishes. -/
theorem isUnimodular_weights_iff (hτ : Manifold.IsSmoothForm (𝓡∂ (0 + 1)) τ) {x : M} (hx : τ x ≠ 0)
    (a b : ℝ) : (weights hτ a b).IsUnimodular ↔ a - b = 0 := by
  have key : ∀ (w : List (Fin 2 ⊕ Fin 2)) (y : M) (q : ℕ)
      (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))), (weights hτ a b).loopCoefficient w y v =
        if w = [] then (a - b) * wedgeValue [⟨1, τ y⟩] v else 0 := by
    intro w y q v
    rcases w with _ | ⟨z, w⟩
    · have h : IsEmpty {p : Fin 2 // ¬p = 1 ∧ ¬p = 0} := ⟨by decide⟩
      simp [BFLikeTheory.loopCoefficient, Fin.sum_univ_two, BFLikeTheory.coeffAt,
        Finset.univ_eq_empty_iff, List.finRange, sortingSign, sortingParity, shiftedDegree]
      rw [sub_eq_add_neg, add_mul]
      exact congr_arg₂ (· + ·)
        (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (0 + 1))) [] [] a (τ y) v)
        (wedgeValue_smul (V := EuclideanSpace ℝ (Fin (0 + 1))) [] [] (-b) (τ y) v)
    · refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero
        fun d _ => Finset.sum_eq_zero fun σ _ => if_neg fun h => ?_
      obtain ⟨p, -⟩ := h.2.1.surjective ⟨0, Nat.succ_pos _⟩
      obtain ⟨i, hc, hd⟩ := h.1
      exact (by decide : ∀ c d p : Fin 2, c ≠ d → ¬ (p ≠ c ∧ p ≠ d)) c d p.1
        (fun e => Sum.inl_ne_inr (hc.symm.trans ((congrArg _ e).trans hd))) p.2
  refine ⟨fun h => ?_, fun h w y q v => by rw [key, h, zero_mul, ite_self]⟩
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hx
  exact (mul_eq_zero.1 ((if_pos rfl).symm.trans ((key [] x 1 v).symm.trans
    (h [] x 1 v)))).resolve_right fun h =>
      hv ((wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (0 + 1))) _ v).symm.trans h)

end Weights

section Examples

variable (M : Type) [TopologicalSpace M]

section Line

variable [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] [IsManifold (𝓡∂ (0 + 1)) ∞ M]

/-- **Mechanics**, `d = 1`: every polynomial Hamiltonian `H` of the coordinates `Q^i = A^i` and
momenta `P_i = B_i`, of degree zero, and every one-form `dt` give the theory with
`V = H(Q, P) dt`. -/
theorem exists_mechanics {ι : Type} (H : MvPolynomial (ι ⊕ ι) ℝ)
    {τ : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (0 + 1)]→L[ℝ] ℝ}
    (hτ : Manifold.IsSmoothForm (𝓡∂ (0 + 1)) τ) :
    ∃ V : BFLikeTheory 0 M (0 : ι → ℤ), ∀ (z : ι ⊕ ι → ℝ) (x : M)
      (u : Fin (0 + 1) → EuclideanSpace ℝ (Fin (0 + 1))),
      ∑ t, wedgeValue [V.coeffAt t x] u * ∏ p, z (V.field t p) = MvPolynomial.eval z H * τ x u :=
  exists_topForm 0 hτ H fun z _ => by rcases z with i | i <;> rfl

variable [Nonempty M]

/-- **Components of different shifts:** a line with generator `A⁰` acts on the complex `A¹ → A²`,
so `A¹ ↦ A² + A⁰ A¹` and `A² ↦ A⁰ A²` squares to zero, and `V = B₁ (A² + A⁰ A¹) + B₂ A⁰ A²` is a
BF-like theory in dimension one. -/
theorem exists_complex : ∃ V : BFLikeTheory 0 M (![1, 0, 1] : Fin 3 → ℤ), HasWords V
    [(1, [.inr 1, .inl 2]), (1, [.inr 1, .inl 0, .inl 1]), (1, [.inr 2, .inl 0, .inl 2])] :=
  exists_hasWords_iff.2 ⟨by decide, wordBracket_eq_zero _ _ _ (by decide +kernel)⟩

/-- With `A² ↦ -A⁰ A²` the square is not zero, and there is no such theory. -/
theorem not_exists_complex : ¬ ∃ V : BFLikeTheory 0 M (![1, 0, 1] : Fin 3 → ℤ), HasWords V
    [(1, [.inr 1, .inl 2]), (1, [.inr 1, .inl 0, .inl 1]), (-1, [.inr 2, .inl 0, .inl 2])] :=
  fun h => absurd ((exists_hasWords_iff.1 h).2 [.inr 1, .inl 0, .inl 2]) (by decide +kernel)

end Line

section Surface

variable [ChartedSpace (EuclideanHalfSpace (1 + 1)) M] [IsManifold (𝓡∂ (1 + 1)) ∞ M] [Nonempty M]

/-- **The Poisson sigma model**, `d = 2`: the Poisson bracket `{x⁰, x¹} = x⁰` on the plane gives the
theory with `V = A⁰ B₀ B₁`, where `A^i` has shift zero. -/
theorem exists_poisson : ∃ V : BFLikeTheory 1 M (0 : Fin 2 → ℤ),
    HasWords V [(1, [.inl 0, .inr 0, .inr 1])] :=
  exists_hasWords_iff.2 ⟨by decide, wordBracket_eq_zero _ _ _ (by decide +kernel)⟩

/-- The bivector with `{x⁰, x¹} = 1` and `{x¹, x²} = x¹` on three-space violates the Jacobi
identity, and there is no theory with `V = B₀ B₁ + A¹ B₁ B₂`. -/
theorem not_exists_poisson : ¬ ∃ V : BFLikeTheory 1 M (0 : Fin 3 → ℤ),
    HasWords V [(1, [.inr 0, .inr 1]), (1, [.inl 1, .inr 1, .inr 2])] :=
  fun h => absurd ((exists_hasWords_iff.1 h).2 [.inr 0, .inr 1, .inr 2]) (by decide +kernel)

end Surface

end Examples

end

end BVBFV
