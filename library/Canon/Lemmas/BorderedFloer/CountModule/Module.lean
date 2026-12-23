/-
The modules of a bordered diagram from the counts of its curves.
-/
import Canon.BorderedFloer.Invariants
import Canon.Lemmas.BorderedFloer.CountModule.Coefficients
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.FurtherNotions.BorderedRows.Basic

/-!
# The bordered modules from the counts

The operations that the counts of curves define on the finitely many generators are multilinear
over the idempotents and strictly unital as soon as every counted curve ends in the pairs that its
chords leave occupied; so they form an A∞ module when they satisfy the A∞ relations.  The
coefficients of `δ¹` always lie between the idempotents of the generators, so they form a type D
structure when they satisfy the structure equation.

## Main results

* `BorderedFloer.exists_isTypeAModule`: the type A module of the counts.
* `BorderedFloer.exists_isTypeDStructure`: the type D structure of the counts.
-/

open Finset FurtherNotions

namespace BorderedFloer

open MatchedAlgebra AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)
  (J : H.StructureFamily)

/-- Every counted curve ends in the pairs that its chords leave occupied. -/
def EndsOccupied : Prop :=
  ∀ x y ρs, H.curveCount J x y ρs ≠ 0 → occupiedAfter Z (H.occupied x) ρs = H.occupied y

/-- The product of the coefficients of the inputs at the pairs met along a sequence of sets of
chords. -/
noncomputable def inputProduct (Z : PointedMatchedCircle k) :
    Finset (Fin (2 * k)) → List (MatchedAlgebra Z) →
      List (Finset (Fin (4 * k) × Fin (4 * k))) → ZMod 2
  | _, [], [] => 1
  | s, a :: as, ρ :: ρs => a.coeffAt s ρ * inputProduct Z (occupiedAfter Z s [ρ]) as ρs
  | _, _, _ => 0

/-- The product along the sequence, recursively. -/
theorem prod_coeffAt_eq (s : Finset (Fin (2 * k))) :
    ∀ (as : List (MatchedAlgebra Z)) (ρ : Fin as.length → Finset (Fin (4 * k) × Fin (4 * k))),
      (∏ i : Fin as.length,
        (as[(i : ℕ)]).coeffAt (occupiedAfter Z s ((List.ofFn ρ).take i)) (ρ i)) =
        inputProduct Z s as (List.ofFn ρ) := by
  intro as
  induction as generalizing s with
  | nil => intro ρ; simp [inputProduct]
  | cons a as ih =>
    intro ρ
    refine (Fin.prod_univ_succ (n := as.length) _).trans ?_
    rw [List.ofFn_succ, inputProduct, ← ih]
    simp [occupiedAfter, List.foldl_cons]

/-- The sequences of non-empty sets of chords of a given length, summed. -/
noncomputable def chordSum {R : Type*} [AddCommMonoid R] (n : ℕ)
    (F : List (Finset (Fin (4 * k) × Fin (4 * k))) → R) : R :=
  ∑ ρ ∈ (Finset.univ : Finset (Fin n → Finset (Fin (4 * k) × Fin (4 * k)))).filter
    (fun ρ => ∀ i, (ρ i).Nonempty), F (List.ofFn ρ)

/-- A sum over sequences is additive. -/
theorem chordSum_add {R : Type*} [AddCommMonoid R] (n : ℕ)
    (F G : List (Finset (Fin (4 * k) × Fin (4 * k))) → R) :
    chordSum n (fun ρs => F ρs + G ρs) = chordSum n F + chordSum n G :=
  Finset.sum_add_distrib

/-- A sum over sequences of zeros vanishes. -/
theorem chordSum_zero {R : Type*} [AddCommMonoid R] (n : ℕ) :
    chordSum (k := k) n (fun _ => (0 : R)) = 0 :=
  Finset.sum_const_zero

open Classical in
/-- The operation through the recursive product. -/
theorem typeAOperation_eq (x y : H.Generator) (as : List (MatchedAlgebra Z)) :
    H.typeAOperation J x as y =
      (if h : as.length = 1 ∧ x = y then (as[0]'(by omega)).coeffAt (H.occupied x) ∅ else 0) +
        chordSum as.length fun ρs =>
          H.curveCount J x y ρs * inputProduct Z (H.occupied x) as ρs := by
  simp only [typeAOperation, inputCoefficient, chordSum, prod_coeffAt_eq]

/-- The product is additive in each input. -/
theorem inputProduct_add : ∀ (pre : List (MatchedAlgebra Z)) (a b : MatchedAlgebra Z)
    (post : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
    inputProduct Z s (pre ++ (a + b) :: post) ρs =
      inputProduct Z s (pre ++ a :: post) ρs + inputProduct Z s (pre ++ b :: post) ρs
  | [], a, b, post, s, [] => by simp [inputProduct]
  | [], a, b, post, s, ρ :: ρs => by simp [inputProduct, coeffAt_add, add_mul]
  | c :: pre, a, b, post, s, [] => by simp [inputProduct]
  | c :: pre, a, b, post, s, ρ :: ρs => by
    simp [inputProduct, inputProduct_add pre a b post _ ρs, mul_add]

/-- An idempotent moves between neighbouring inputs of the product. -/
theorem inputProduct_middle (i : Finset (Fin (2 * k))) :
    ∀ (pre : List (MatchedAlgebra Z)) (a b : MatchedAlgebra Z)
      (post : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      inputProduct Z s (pre ++ a * idempotent Z i :: b :: post) ρs =
        inputProduct Z s (pre ++ a :: idempotent Z i * b :: post) ρs
  | [], a, b, post, s, [] => by simp [inputProduct]
  | [], a, b, post, s, [ρ] => by simp [inputProduct]
  | [], a, b, post, s, ρ :: σ :: ρs => by
    simp only [List.nil_append, inputProduct, coeffAt_mul_idempotent, coeffAt_idempotent_mul,
      occupiedAfter, List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp
  | c :: pre, a, b, post, s, [] => by simp [inputProduct]
  | c :: pre, a, b, post, s, ρ :: ρs => by
    simp only [List.cons_append, inputProduct, inputProduct_middle i pre a b post]

/-- An idempotent before the first input acts on the initial pairs. -/
theorem inputProduct_head (i s : Finset (Fin (2 * k))) (a : MatchedAlgebra Z)
    (post : List (MatchedAlgebra Z)) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) :
    inputProduct Z s (idempotent Z i * a :: post) ρs =
      if s = i then inputProduct Z s (a :: post) ρs else 0 := by
  cases ρs with
  | nil => simp [inputProduct]
  | cons ρ ρs =>
    simp only [inputProduct, coeffAt_idempotent_mul]
    split_ifs <;> simp

/-- An idempotent after the last input acts on the final pairs. -/
theorem inputProduct_tail (i : Finset (Fin (2 * k))) :
    ∀ (pre : List (MatchedAlgebra Z)) (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))),
      inputProduct Z s (pre ++ [a * idempotent Z i]) ρs =
        if occupiedAfter Z s ρs = i then inputProduct Z s (pre ++ [a]) ρs else 0
  | [], a, s, [] => by simp [inputProduct]
  | [], a, s, [ρ] => by
    simp only [List.nil_append, inputProduct, coeffAt_mul_idempotent, occupiedAfter,
      List.foldl_cons, List.foldl_nil]
    split_ifs <;> simp
  | [], a, s, ρ :: σ :: ρs => by simp [inputProduct]
  | c :: pre, a, s, [] => by simp [inputProduct]
  | c :: pre, a, s, ρ :: ρs => by
    simp only [List.cons_append, inputProduct, inputProduct_tail i pre a]
    rw [show occupiedAfter Z s (ρ :: ρs) = occupiedAfter Z (occupiedAfter Z s [ρ]) ρs by
      simp [occupiedAfter, List.foldl_cons]]
    split_ifs <;> simp

/-- A unit input kills the product with non-empty sets of chords. -/
theorem inputProduct_one_mem : ∀ (as : List (MatchedAlgebra Z)) (s : Finset (Fin (2 * k)))
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), 1 ∈ as → (∀ ρ ∈ ρs, ρ.Nonempty) →
    inputProduct Z s as ρs = 0
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | a :: as, s, [], _, _ => by simp [inputProduct]
  | a :: as, s, ρ :: ρs, h, hρ => by
    rw [inputProduct]
    rcases List.mem_cons.1 h with rfl | h
    · rw [coeffAt_one, if_neg (hρ ρ List.mem_cons_self).ne_empty, zero_mul]
    · rw [inputProduct_one_mem as _ ρs h fun ρ' hρ' => hρ ρ' (List.mem_cons_of_mem _ hρ'),
        mul_zero]

/-- Additivity of the operation. -/
theorem typeAOperation_add (x y : H.Generator) (pre : List (MatchedAlgebra Z))
    (a b : MatchedAlgebra Z) (post : List (MatchedAlgebra Z)) :
    H.typeAOperation J x (pre ++ (a + b) :: post) y =
      H.typeAOperation J x (pre ++ a :: post) y + H.typeAOperation J x (pre ++ b :: post) y := by
  classical
  have hl : ∀ c, (pre ++ c :: post).length = pre.length + post.length + 1 := fun c => by
    simp only [List.length_append, List.length_cons]; omega
  simp only [typeAOperation_eq, inputProduct_add, mul_add, hl, chordSum_add]
  rw [add_add_add_comm]
  congr 1
  split_ifs with h
  · obtain rfl : pre = [] := List.length_eq_zero_iff.1 (by omega)
    exact coeffAt_add a b _ _
  · simp

/-- The operations of the counts are balanced over the idempotents. -/
theorem isBalanced_typeAOperation [Finite H.Generator] (hend : EndsOccupied H J) :
    IsBalanced (borderedDGA Z) (fun x : H.Generator => H.occupied x)
      (fun x : H.Generator => H.occupied x)
      fun as => matrixRows fun x y => H.typeAOperation J x as y := by
  classical
  refine ⟨fun pre a b post => ?_, fun pre a i b post => ?_, fun i a post x y => ?_,
    fun pre a i x y => ?_, fun x y h => ?_⟩
  · ext x y
    exact typeAOperation_add H J x y pre a b post
  · ext x y
    simp only [matrixRows_apply, borderedDGA, typeAOperation_eq, inputProduct_middle]
    have hl : ∀ c d : MatchedAlgebra Z,
        (pre ++ c :: d :: post).length = pre.length + post.length + 2 := fun c d => by
      simp only [List.length_append, List.length_cons]; omega
    rw [dif_neg (fun h => by rw [hl] at h; omega), dif_neg (fun h => by rw [hl] at h; omega),
      hl, hl]
  · simp only [matrixRows_apply, borderedDGA, typeAOperation_eq, inputProduct_head,
      List.length_cons, List.getElem_cons_zero, coeffAt_idempotent_mul]
    by_cases hx : H.occupied x = i
    · simp [hx]
    · simp [hx, chordSum_zero]
  · simp only [matrixRows_apply, borderedDGA, typeAOperation_eq, inputProduct_tail]
    have hl : ∀ c : MatchedAlgebra Z, (pre ++ [c]).length = pre.length + 1 := fun c => by simp
    simp only [hl]
    have hterm : ∀ ρs, H.curveCount J x y ρs *
        (if occupiedAfter Z (H.occupied x) ρs = i then
          inputProduct Z (H.occupied x) (pre ++ [a]) ρs else 0) =
        if H.occupied y = i then
          H.curveCount J x y ρs * inputProduct Z (H.occupied x) (pre ++ [a]) ρs else 0 := by
      intro ρs
      by_cases hc : H.curveCount J x y ρs = 0
      · simp [hc]
      · rw [hend x y ρs hc]
        split_ifs <;> simp
    simp only [hterm]
    have hfirst : ∀ (h : pre.length + 1 = 1 ∧ x = y),
        ((pre ++ [a * idempotent Z i])[0]'(by simp)).coeffAt (H.occupied x) ∅ =
          if H.occupied y = i then
            ((pre ++ [a])[0]'(by simp)).coeffAt (H.occupied x) ∅ else 0 := by
      rintro ⟨h, rfl⟩
      obtain rfl : pre = [] := List.length_eq_zero_iff.1 (by omega)
      simp [coeffAt_mul_idempotent]
    by_cases hy : H.occupied y = i
    · simp only [hy, if_true] at hfirst ⊢
      congr 1
      split_ifs with h
      · exact hfirst h
      · rfl
    · simp only [hy, if_false, chordSum_zero, add_zero] at hfirst ⊢
      split_ifs with h
      · exact hfirst h
      · rfl
  · by_contra hne
    refine hne (hend x y [] fun hc => h ?_)
    simp [typeAOperation_eq, chordSum, inputProduct, hc]

/-- The unit acts as the identity. -/
theorem typeAOperation_one [DecidableEq H.Generator] (x y : H.Generator) :
    H.typeAOperation J x [1] y = if x = y then 1 else 0 := by
  rw [typeAOperation_eq, chordSum, Finset.sum_eq_zero, add_zero]
  · simp [coeffAt_one]
  · intro ρ hρ
    rw [inputProduct_one_mem, mul_zero]
    · simp
    · intro σ hσ
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 hσ
      exact (Finset.mem_filter.1 hρ).2 i

/-- The higher operations vanish on the unit. -/
theorem typeAOperation_one_mem (x y : H.Generator) {as : List (MatchedAlgebra Z)}
    (hlen : 2 ≤ as.length) (h : 1 ∈ as) : H.typeAOperation J x as y = 0 := by
  classical
  rw [typeAOperation_eq, dif_neg (fun e => by omega), zero_add, chordSum]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  rw [inputProduct_one_mem _ _ _ h, mul_zero]
  intro σ hσ
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' ..).1 hσ
  exact (Finset.mem_filter.1 hρ).2 i

/-- **The type A module of the counts.** -/
theorem exists_isTypeAModule [Fintype H.Generator] (hJ : J ∈ H.admissibleStructures)
    (hend : EndsOccupied H J)
    (hrel : ∀ as, splitSum (fun as => matrixRows fun x y => H.typeAOperation J x as y)
        (fun as => matrixRows fun x y => H.typeAOperation J x as y) as +
      algebraTerms (borderedDGA Z)
        (fun as => matrixRows fun x y => H.typeAOperation J x as y) as = 0) :
    ∃ M : AInfinityModule (borderedDGA Z), H.IsTypeAModule J M := by
  classical
  exact ⟨{ Gen := H.Generator
           idem := fun x => H.occupied x
           op := fun as => matrixRows fun x y => H.typeAOperation J x as y
           balanced := isBalanced_typeAOperation H J hend
           op_one := fun x => Finsupp.ext fun y =>
             (typeAOperation_one H J x y).trans Finsupp.single_apply.symm
           op_one_mem := fun as hl h => funext fun x => Finsupp.ext fun y =>
             typeAOperation_one_mem H J x y hl h
           relation := hrel },
    hJ, Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩

/-- The type A module of a diagram has finitely many generators. -/
noncomputable abbrev AnalyticBorderedDiagram.IsTypeAModule.fintype
    {M : AInfinityModule (borderedDGA Z)} (hM : H.IsTypeAModule J M) : Fintype M.Gen :=
  have := finite_generators H
  have : Finite M.Gen := let ⟨_, e, _⟩ := hM; Finite.of_equiv _ e.symm
  Fintype.ofFinite _

/-- **The type D structure of the counts.** -/
theorem exists_isTypeDStructure [Fintype H.Generator] (hJ : J ∈ H.admissibleStructures)
    (hrel : (Matrix.of fun x y => H.typeDCoefficient J x y) *
        (Matrix.of fun x y => H.typeDCoefficient J x y) +
      (Matrix.of fun x y => H.typeDCoefficient J x y).map (borderedDGA Z.reverse).d = 0) :
    ∃ N : TypeDStructure (borderedDGA Z.reverse), H.IsTypeDStructure J N := by
  classical
  exact ⟨{ Gen := H.Generator
           idem := fun x => (H.occupied x)ᶜ
           δ := Matrix.of fun x y => H.typeDCoefficient J x y
           idem_mul_δ_mul_idem := fun x y => by
             simp only [Matrix.of_apply, borderedDGA, typeDCoefficient, ← mul_assoc,
               idempotent_mul_idempotent, if_true]
             rw [mul_assoc _ (idempotent Z.reverse (H.occupied y)ᶜ), idempotent_mul_idempotent,
               if_pos rfl]
           relation := hrel },
    hJ, Equiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

end BorderedFloer
