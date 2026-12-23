/-
Tests of the augmentation set and of the augmentation polynomials.
-/
import Canon.KnotContact.Augmentation
import Canon.KnotContact.AugmentationCurve.Sanity
import Canon.KnotContact.DGA.Sanity
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Homogeneous
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Inversion
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Abelian
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Stabilisation
import Canon.Lemmas.FurtherTheory.LinkAugmentation.TwoVariables
import Canon.Lemmas.KnotContact.FigureEightAugmentation
import Canon.Lemmas.KnotContact.MarkovInvariance
import Canon.Lemmas.KnotContact.ReducibleAugmentation
import Canon.Lemmas.KnotContact.UnknotAugmentation
import Canon.Lemmas.NgDGA.TrefoilCurve
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Tests of augmentations

The augmentation variety of a link of `r` components has `2 r + 1` coordinates; it is computed for
the unlinks, the Hopf link, from three words, and the `(2, 4)` torus link, and it contains the
abelian representations.

For a knot the set with the coordinates `λ`, `μ`, `U`, `V` is the inverse image of the variety in
the coordinates `μ`, `λ`, `Q` under a monomial map. So the polynomial in four variables is
homogeneous and gives the one in three and that of the slice `U = 1`. The polynomials in four, three
and two variables are computed for the unknot, the trefoil and the figure-eight knot, wrong
candidates fail, and each is determined by the variety. In two variables there is a polynomial for
every knot, that of Ng with the opposite sign of `μ`.
-/

namespace KnotContact

open MvPolynomial

section Link

open FurtherTheory.LinkAugmentation

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- For a knot the variety in three coordinates is the slice `V = 1`, `U = Q` of the set in four. -/
theorem mem_augmentationSet_three_iff (hw : IsKnotWord n w) (l m Q : ℂ) :
    ![m, l, Q] ∈ augmentationSet n w 3 ↔ ![l, m, Q, 1] ∈ augmentationSet n w := by
  rw [FurtherTheory.LinkAugmentation.mem_augmentationSet_iff (by decide),
    firstStrands_of_isKnotWord hw]
  constructor
  · rintro ⟨lam, μ, Q', hc, he, h⟩
    obtain ⟨l', rfl⟩ : ∃ l, lam = fun _ => l :=
      ⟨lam ⟨0, hw.1⟩, funext fun i => (hc i _ (hw.2 i ⟨0, hw.1⟩)).1⟩
    obtain ⟨m', rfl⟩ : ∃ m, μ = fun _ => m :=
      ⟨μ ⟨0, hw.1⟩, funext fun i => (hc i _ (hw.2 i ⟨0, hw.1⟩)).2⟩
    rw [linkDifferential_eq_differential hw] at h
    simp at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨hw, l', m', Q', 1, by simp, h⟩
  · rintro ⟨-, l', m', Q', V', he, h⟩
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have e3 := congrFun he 3
    simp [Matrix.cons_val_two, Matrix.cons_val_three] at e0 e1 e2 e3
    obtain rfl : V' = 1 := Units.ext e3.symm
    refine ⟨fun _ => l', fun _ => m', Q', fun _ _ _ => ⟨rfl, rfl⟩, by simp [e0, e1, e2], ?_⟩
    rw [linkDifferential_eq_differential hw]
    exact h

/-- The variety of a link has two coordinates for each component and `Q`; for another number the set
is empty, but for the four coordinates of a knot. -/
theorem augmentationSet_eq_empty_of_ne {k : ℕ} (h : k ≠ 2 * (firstStrands n w).length + 1)
    (h4 : k = 4 → ¬ IsKnotWord n w) : augmentationSet n w k = ∅ :=
  augmentationSet_eq_empty h h4

/-- The unlink of `n` components: the fibre product over `Q` of `n` varieties of the unknot. -/
theorem mem_augmentationSet_unlink (lam μ : Fin n → ℂ) (Q : ℂ) :
    Fin.append (Fin.append μ lam) ![Q] ∈ augmentationSet n [] (n + n + 1) ↔
      Q ≠ 0 ∧ ∀ i, lam i ≠ 0 ∧ μ i ≠ 0 ∧ Q - lam i - μ i + lam i * μ i = 0 :=
  mem_augmentationSet_unlink_iff lam μ Q

/-- The Hopf link `σ₁²`: both components satisfy the equation of the unknot, or `λ₂ = μ₁` and
`λ₁ = μ₂`, as Aganagic, Ekholm, Ng and Vafa find (p. 29). -/
theorem mem_augmentationSet_hopf (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 [(0, true), (0, true)] 5 ↔
      (l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ Q ≠ 0) ∧
        (Q - l₁ - m₁ + l₁ * m₁ = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ = 0 ∨ l₂ = m₁ ∧ l₁ = m₂) :=
  mem_augmentationSet_hopf_iff l₁ l₂ m₁ m₂ Q

/-- Stabilising the word of the Hopf link, with either sign, does not change the variety. -/
theorem augmentationSet_stabilisedHopf (b : Bool) :
    augmentationSet 3 [(0, true), (0, true), (1, b)] 5 =
      augmentationSet 2 [(0, true), (0, true)] 5 := by
  ext p
  have hp : p = ![p 0, p 1, p 2, p 3, p 4] := by funext i; fin_cases i <;> rfl
  rw [hp]
  exact mem_augmentationSet_stabilisedHopf_iff b _ _ _ _ _

/-- The `(2, 4)` torus link `σ₁⁴`: the unlink or the second component that Aganagic, Ekholm, Ng and
Vafa find (p. 61). -/
theorem mem_augmentationSet_torusLink (l₁ l₂ m₁ m₂ Q : ℂ) :
    ![m₁, m₂, l₁, l₂, Q] ∈ augmentationSet 2 [(0, true), (0, true), (0, true), (0, true)] 5 ↔
      (l₁ ≠ 0 ∧ l₂ ≠ 0 ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ Q ≠ 0) ∧
        (Q - l₁ - m₁ + l₁ * m₁ = 0 ∧ Q - l₂ - m₂ + l₂ * m₂ = 0 ∨
          l₁ * m₁ ^ 2 = l₂ * m₂ ^ 2 ∧
            m₁ * l₁ ^ 2 + (-m₁ * m₂ ^ 2 + Q * m₂) * l₁ - m₂ ^ 3 = 0) :=
  mem_augmentationSet_four_iff l₁ l₂ m₁ m₂ Q

open ReshetikhinTuraev in
/-- The abelian representations of a link: at `Q = 1` the variety has a point for all values `m` of
the meridians of the components, at which the longitude of a component is the product of the
meridians of the others to the linking numbers. With all meridians but one equal to `1` these are
the curves of Aganagic, Ekholm, Ng and Vafa (p. 30). -/
theorem mem_augmentationSet_abelian (m : Component w → ℂˣ) {k : ℕ} (p : Fin k → ℂ)
    (hp : List.ofFn p = (firstStrands n w).map (fun i => (m (Component.mk w i) : ℂ)) ++
      (firstStrands n w).map (fun i => ((∏ d ∈ Finset.univ.erase (Component.mk w i),
        m d ^ linkingMatrix w (Component.mk w i) d : ℂˣ) : ℂ)) ++ [1]) :
    p ∈ augmentationSet n w k := by
  have hk : k ≠ 4 := fun hk => by
    have := congrArg List.length hp
    simp only [List.length_ofFn, List.length_append, List.length_map, List.length_singleton] at this
    omega
  refine (FurtherTheory.LinkAugmentation.mem_augmentationSet_iff hk p).2 ⟨_, _, 1, fun i j h => ?_,
    hp.trans (by rw [Units.val_one]), (hasAugmentation_iff w _ _ _).2 (exists_augments_abelian w m)⟩
  simp only [component_mk_eq_iff.2 h, and_self]

end Link

section Knot

/-- The variety of the unknot. -/
theorem mem_augmentationSet_unknot_three (l m Q : ℂ) :
    ![m, l, Q] ∈ augmentationSet 1 [] 3 ↔ (l ≠ 0 ∧ m ≠ 0 ∧ Q ≠ 0) ∧ Q - l - m + l * m = 0 := by
  have h : ![m, l, Q] = Fin.append (Fin.append ![m] ![l]) ![Q] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  refine (mem_augmentationSet_unlink (n := 1) ![l] ![m] Q).trans ?_
  simp
  tauto

theorem mem_augmentationSet_unknot_iff (p : Fin 4 → ℂ) :
    p ∈ augmentationSet 1 [] ↔
      (∀ i, p i ≠ 0) ∧ p 2 - p 0 - p 1 + p 0 * p 1 * p 3 = 0 := by
  rw [augmentationSet_one, Set.mem_ofPred_eq, aeval_unknotPoly]

theorem augmentationSet_unknot_points :
    (![2, 3, 5, 0] : Fin 4 → ℂ) ∉ augmentationSet 1 [] ∧
      (![2, 3, 1, 2/3] : Fin 4 → ℂ) ∈ augmentationSet 1 [] ∧
      (![2, 3, 1, 1] : Fin 4 → ℂ) ∉ augmentationSet 1 [] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_augmentationSet_unknot_iff]
    exact fun h => h.1 3 rfl
  · rw [mem_augmentationSet_unknot_iff]
    refine ⟨fun i => by fin_cases i <;> norm_num, by
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three]⟩
  · rw [mem_augmentationSet_unknot_iff]
    rintro ⟨-, h⟩
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three] at h

/-- For a knot the four coordinates carry no more than the three: the set is the inverse image of
the variety under `(μ V, λ V, U V)`. -/
theorem mem_augmentationSet_iff_three {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    (p : Fin 4 → ℂ) :
    p ∈ augmentationSet n w ↔
      (∀ i, p i ≠ 0) ∧ ![p 1 * p 3, p 0 * p 3, p 2 * p 3] ∈ augmentationSet n w 3 := by
  rw [FurtherTheory.mem_augmentationSet_iff_sliceAtOne hw, mem_augmentationSet_three_iff hw]
  simp [FurtherTheory.sliceAtOne]

private theorem cutsOut_neg {k : ℕ} {A : MvPolynomial (Fin k) ℤ} {d : ℕ} {S : Set (Fin k → ℂ)}
    (h : CutsOut A d S) : CutsOut (-A) d S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun d hd => h1 d (dvd_neg.1 hd), ?_, fun i hi => h3 i (dvd_neg.1 hi), ?_⟩
  · rw [map_neg]
    exact h2.squarefree_of_dvd (neg_dvd.2 dvd_rfl)
  · rw [map_neg, Ideal.span_singleton_neg, h4]

/-- The slice `U = 1`, `V = Q` is the variety with `λ` and `μ` inverted. -/
theorem mem_augmentationSet_slice_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) (l m Q : ℂ) :
    ![l, m, 1, Q] ∈ augmentationSet n w ↔ ![m⁻¹, l⁻¹, Q] ∈ augmentationSet n w 3 := by
  rw [mem_augmentationSet_three_iff hw, FurtherTheory.mem_augmentationSet_inv_iff]

/-- The two signs of `U - λ - μ + λ μ V` are the polynomials of the unknot. -/
theorem isAugmentationPolynomial_unknot (A : MvPolynomial (Fin 4) ℤ) :
    IsAugmentationPolynomial 1 [] A ↔
      A = X 2 - X 0 - X 1 + X 0 * X 1 * X 3 ∨ A = -(X 2 - X 0 - X 1 + X 0 * X 1 * X 3) := by
  refine ⟨eq_unknotPoly_or_eq_neg, ?_⟩
  rintro (rfl | rfl)
  · exact isAugmentationPolynomial_one
  · exact ⟨isKnotWord_one, cutsOut_neg isAugmentationPolynomial_one.2⟩

/-- A wrong equation, a constant, a common factor of the coefficients, a variable factor and a
repeated factor fail. -/
theorem not_isAugmentationPolynomial_unknot :
    ¬ IsAugmentationPolynomial 1 [] (X 2 - X 0 - X 1 + X 0 * X 1 : MvPolynomial (Fin 4) ℤ) ∧
      ¬ IsAugmentationPolynomial 1 [] (1 : MvPolynomial (Fin 4) ℤ) ∧
      ¬ IsAugmentationPolynomial 1 [] (2 * unknotPoly ℤ) ∧
      ¬ IsAugmentationPolynomial 1 [] (X 0 * unknotPoly ℤ) ∧
      ¬ IsAugmentationPolynomial 1 [] (unknotPoly ℤ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    rcases eq_unknotPoly_or_eq_neg h with e | e <;>
    first
      | (have := congrArg (eval (![2, 3, 5, 7] : Fin 4 → ℤ)) e
         norm_num [unknotPoly, Matrix.cons_val_two, Matrix.cons_val_three] at this)

/-- A common factor of the coefficients is excluded. -/
theorem not_isAugmentationPolynomial_two :
    ¬ IsAugmentationPolynomial 1 [] (2 * (X 2 - X 0 - X 1 + X 0 * X 1 * X 3)) := fun h => by
  rcases Int.isUnit_iff.1 (h.2.1 2 (by rw [map_ofNat]; exact dvd_mul_right _ _)) with h | h <;>
    simp at h

/-- The augmentation polynomial is unique up to sign. -/
theorem eq_or_eq_neg_of_isAugmentationPolynomial {k : ℕ} {h : k = 3 ∨ k = 4} {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {A B : MvPolynomial (Fin k) ℤ}
    (hA : IsAugmentationPolynomial n w A h) (hB : IsAugmentationPolynomial n w B h) :
    B = A ∨ B = -A := by
  rcases h with rfl | rfl <;>
    exact PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq hA.2.1 hB.2.1 hA.2.2.1 hB.2.2.1
      (hA.2.2.2.2.trans hB.2.2.2.2.symm)

/-- In three variables the polynomial is that in four at `V = 1`. -/
theorem isAugmentationPolynomial_three {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {A : MvPolynomial (Fin 4) ℤ} (hA : IsAugmentationPolynomial n w A) :
    IsAugmentationPolynomial n w (aeval ![X 0, X 1, X 2, 1] A : MvPolynomial (Fin 3) ℤ) := by
  refine ⟨hA.1, ?_⟩
  simp only [mem_augmentationSet_three_iff hA.1]
  exact FurtherTheory.cutsOut_atV hA

/-- In three variables the unknot has `Q - λ - μ + λ μ`. -/
theorem isAugmentationPolynomial_unknot_three (A : MvPolynomial (Fin 3) ℤ) :
    IsAugmentationPolynomial 1 [] A ↔
      A = X 2 - X 0 - X 1 + X 0 * X 1 ∨ A = -(X 2 - X 0 - X 1 + X 0 * X 1) := by
  have h := isAugmentationPolynomial_three isAugmentationPolynomial_one
  have e : aeval ![X 0, X 1, X 2, 1] (unknotPoly ℤ) =
      (X 2 - X 0 - X 1 + X 0 * X 1 : MvPolynomial (Fin 3) ℤ) := by
    simp [unknotPoly, Matrix.cons_val_three]
  rw [e] at h
  refine ⟨eq_or_eq_neg_of_isAugmentationPolynomial h, ?_⟩
  rintro (rfl | rfl)
  · exact h
  · exact ⟨isKnotWord_one, cutsOut_neg h.2⟩

/-- The right-handed trefoil `σ³` has the polynomial `Aug_K(λ, μ, Q)` that Aganagic, Ekholm, Ng and
Vafa print (p. 36). -/
theorem isAugmentationPolynomial_trefoil :
    let l : MvPolynomial (Fin 3) ℤ := X 0
    let m : MvPolynomial (Fin 3) ℤ := X 1
    let Q : MvPolynomial (Fin 3) ℤ := X 2
    IsAugmentationPolynomial 2 [(0, true), (0, true), (0, true)]
      (Q ^ 3 - Q ^ 3 * l - Q ^ 2 * m + Q ^ 2 * l * m - 2 * Q * l * m ^ 2 + 2 * Q ^ 2 * l * m ^ 2 +
        Q * l * m ^ 3 - l ^ 2 * m ^ 3 - Q * l * m ^ 4 + l ^ 2 * m ^ 4) := by
  intro l m Q
  have h := isAugmentationPolynomial_three isAugmentationPolynomial_trefoilWord
  have e : aeval ![X 0, X 1, X 2, 1] (trefoilPoly ℤ) =
      -(Q ^ 3 - Q ^ 3 * l - Q ^ 2 * m + Q ^ 2 * l * m - 2 * Q * l * m ^ 2 +
        2 * Q ^ 2 * l * m ^ 2 + Q * l * m ^ 3 - l ^ 2 * m ^ 3 - Q * l * m ^ 4 + l ^ 2 * m ^ 4) := by
    rw [aeval_trefoilPoly]
    simp [l, m, Q]
    ring
  rw [e] at h
  have h' := cutsOut_neg h.2
  rw [neg_neg] at h'
  exact ⟨h.1, h'⟩

/-- The polynomial is homogeneous when `λ`, `μ`, `U` have weight one and `V` has weight minus
one. -/
theorem isAugmentationPolynomial_homogeneous {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {A : MvPolynomial (Fin 4) ℤ} (hA : IsAugmentationPolynomial n w A) {m m' : Fin 4 →₀ ℕ}
    (hm : coeff m A ≠ 0) (hm' : coeff m' A ≠ 0) :
    (m 0 + m 1 + m 2 - m 3 : ℤ) = m' 0 + m' 1 + m' 2 - m' 3 := by
  have := FurtherTheory.isHomogeneousAlongV hA m (mem_support_iff.2 hm) m' (mem_support_iff.2 hm')
  omega

end Knot

section Slice

open FurtherTheory.LinkAugmentation

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The polynomial of the slice `U = 1` is `A(λ, μ, 1, Q)`. -/
theorem isSlicedAugmentationPolynomial_of_isAugmentationPolynomial {A : MvPolynomial (Fin 4) ℤ}
    (hA : IsAugmentationPolynomial n w A) :
    IsSlicedAugmentationPolynomial n w (aeval ![X 0, X 1, 1, X 2] A : MvPolynomial (Fin 3) ℤ) :=
  FurtherTheory.isSlicedAugmentationPolynomial_atU hA

/-- The polynomial of the slice `U = 1` is the one in three variables in the coordinates `λ Q`,
`μ Q`, `Q`. -/
theorem aeval_eq_zero_iff_of_isSlicedAugmentationPolynomial {A B : MvPolynomial (Fin 3) ℤ}
    (hA : IsSlicedAugmentationPolynomial n w A) (hB : IsAugmentationPolynomial n w B)
    (p : Fin 3 → ℂ) (hp : ∀ i, p i ≠ 0) :
    aeval p A = 0 ↔ aeval ![p 0 * p 2, p 1 * p 2, p 2] B = 0 := by
  rw [((FurtherTheory.isSlicedAugmentationPolynomial_iff_sliceAtOne A).1 hA).2.2.2.2 p hp,
    ← FurtherTheory.mem_zeroLocus_span_singleton_iff, hB.2.2.2.2]
  simp only [mem_augmentationSet_three_iff hA.1]
  rfl

private theorem slice_two (hw : IsKnotWord n w) :
    {p : Fin 2 → ℂ | ![p 1, p 0, 1] ∈ augmentationSet n w 3} =
      {p | ![p 0, p 1, 1, 1] ∈ augmentationSet n w} :=
  Set.ext fun _ => mem_augmentationSet_three_iff hw _ _ _

/-- The two-variable augmentation polynomial of the unknot is `(λ - 1) (μ - 1)`. -/
theorem isSlicedAugmentationPolynomial_unknot_two :
    IsSlicedAugmentationPolynomial 1 [] ((X 0 - 1) * (X 1 - 1) : MvPolynomial (Fin 2) ℤ) := by
  refine ⟨isKnotWord_one, cutsOut_torus
    (fun d => PlaneLocus.isUnit_of_C_dvd_of_isUnit_eval ![2, 2] (by simp)) ?_ (fun i hi => ?_)
    fun p => ?_⟩
  · have h : Irreducible (X 1 - 1 : MvPolynomial (Fin 2) ℂ) := by
      refine PlaneLocus.irreducible_of_coeff_single_eq_one ?_ 1 ?_
      · exact (totalDegree_sub _ _).trans (by simp)
      · simp [coeff_one, PlaneLocus.zero_ne_single]
    simpa using PlaneLocus.squarefree_X_sub_one_mul h.squarefree 0 (by simp)
  · obtain ⟨f, hf⟩ := hi
    have := congrArg (eval (fun j : Fin 2 => if j = i then (0 : ℤ) else 2)) hf
    fin_cases i <;> simp at this
  · rw [slice_two isKnotWord_one, Set.mem_ofPred_eq, mem_augmentationSet_unknot_iff]
    simp [Fin.forall_fin_succ, and_assoc]
    intro _ _
    rw [← mul_eq_zero]
    constructor <;> intro h <;> linear_combination h

/-- The two-variable augmentation polynomial of the right-handed trefoil `σ³`. -/
theorem isSlicedAugmentationPolynomial_trefoil_two :
    IsSlicedAugmentationPolynomial 2 [(0, true), (0, true), (0, true)]
      ((X 0 - 1) * (X 1 - 1) * (X 0 * X 1 ^ 3 + 1) : MvPolynomial (Fin 2) ℤ) := by
  have hw : IsKnotWord 2 [(0, true), (0, true), (0, true)] := isKnotWord_trefoilWord
  refine ⟨hw, ?_⟩
  rw [slice_two hw]
  refine (isTwoVariableAugmentationPolynomial_negSecond_iff hw ?_ _).1 ?_
  · rw [purePart_augmentationVariety_trefoil]
    exact ⟨![1, 0], by simp [zeroLocus_span]⟩
  · convert isTwoVariableAugmentationPolynomial_trefoil using 1
    simp [negSecond_apply]
    ring

/-- The variety of the trefoil at `Q = 1`, which tells `λ` from `μ`. -/
theorem mem_augmentationSet_trefoil (l m : ℂ) :
    ![m, l, 1] ∈ augmentationSet 2 [(0, true), (0, true), (0, true)] 3 ↔
      l ≠ 0 ∧ m ≠ 0 ∧ (l - 1) * (m - 1) * (l * m ^ 3 + 1) = 0 := by
  have hw : IsKnotWord 2 [(0, true), (0, true), (0, true)] := isKnotWord_trefoilWord
  have h := mem_augmentationVariety_trefoil_iff ![l, -m]
  rw [augmentationVariety_eq, Set.mem_ofPred_eq] at h
  rw [mem_augmentationSet_three_iff hw,
    show (l - 1) * (m - 1) * (l * m ^ 3 + 1) = (l - 1) * (-m + 1) * (l * (-m) ^ 3 - 1) by ring]
  simpa using h

/-- Every knot has a two-variable augmentation polynomial. -/
theorem exists_isSlicedAugmentationPolynomial (hw : IsKnotWord n w) :
    ∃ A : MvPolynomial (Fin 2) ℤ, IsSlicedAugmentationPolynomial n w A :=
  (exists_cutsOut_slice hw).imp fun _ hA => ⟨hw, slice_two hw ▸ hA⟩

/-- The two-variable augmentation polynomial is that of Ng with the opposite sign of `μ`. -/
theorem isSlicedAugmentationPolynomial_iff_twoVariable (hw : IsKnotWord n w)
    (hne : (purePart ℂ 1 (augmentationVariety n w)).Nonempty) (A : MvPolynomial (Fin 2) ℤ) :
    IsSlicedAugmentationPolynomial n w A ↔
      IsTwoVariableAugmentationPolynomial n w (aeval ![X 0, -X 1] A) := by
  refine (and_iff_right hw).trans ?_
  rw [slice_two hw]
  exact (isTwoVariableAugmentationPolynomial_negSecond_iff hw hne A).symm

/-- The factors `λ - 1` and `μ - 1` of the two-variable augmentation polynomial of a knot, which
come from reducible representations. -/
theorem dvd_of_isSlicedAugmentationPolynomial {A : MvPolynomial (Fin 2) ℤ}
    (hA : IsSlicedAugmentationPolynomial n w A) (h1 : ¬ IsUnit A) :
    ((X 0 - 1) * (X 1 - 1) : MvPolynomial (Fin 2) ℂ) ∣ map (Int.castRingHom ℂ) A := by
  have hne : (purePart ℂ 1 (augmentationVariety n w)).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h => h1 ?_
    have hz := hA.2.2.2.2
    rw [slice_two hA.1] at hz
    rw [purePart_augmentationVariety, Set.preimage_eq_empty_iff, surjective_neg.range_eq,
      Set.disjoint_univ] at h
    have hu : Ideal.span {map (Int.castRingHom ℂ) A} = ⊤ := by
      rw [← Ideal.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
      exact (congrArg _ (hz.trans h)).trans vanishingIdeal_empty
    obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 (Ideal.span_singleton_eq_top.1 hu)
    have e : A = C (coeff 0 A) := by
      refine map_injective (Int.castRingHom ℂ) Int.cast_injective ?_
      rw [map_C, hc, ← coeff_map, hc, coeff_C, if_pos rfl]
    rw [e]
    exact (hA.2.1 _ (e ▸ dvd_rfl)).map C
  have h := (lines_of_augmentationVariety hA.1).2 _
    ((isSlicedAugmentationPolynomial_iff_twoVariable hA.1 hne A).1 hA)
  have h' := map_dvd (negSecond ℂ) h
  rw [← negSecond_apply, map_negSecond] at h'
  have e : negSecond ℂ (negSecond ℂ (map (Int.castRingHom ℂ) A)) = map (Int.castRingHom ℂ) A :=
    (negSecond ℂ).apply_symm_apply _
  rw [e] at h'
  refine dvd_trans (Dvd.intro (-1) ?_) h'
  simp [negSecond_apply]
  ring

private theorem irreducible_slice :
    Irreducible (X 0 * X 1 * X 2 + (1 - X 0 - X 1) : MvPolynomial (Fin 3) ℂ) := by
  refine irreducible_mul_X_add _ _ 2 ?_ ?_ ?_ ?_
  · exact mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)
  · intro h
    have := vars_mul _ _ h
    simp at this
  · intro h
    rcases Finset.mem_union.1 (vars_sub_subset _ h) with h | h
    · rcases Finset.mem_union.1 (vars_sub_subset _ h) with h | h <;> simp at h
    · simp at h
  · have key : ∀ i : Fin 3, i ≠ 2 →
        IsRelPrime (X i : MvPolynomial (Fin 3) ℂ) (1 - X 0 - X 1) := by
      intro i hi
      refine ((X_prime (R := ℂ) (i := i)).irreducible.isRelPrime_iff_not_dvd).2 ?_
      rintro ⟨f, hf⟩
      have := congrArg (eval (fun j : Fin 3 => if j = i then (0 : ℂ) else 3)) hf
      fin_cases i <;> first | exact absurd rfl hi | norm_num at this
    exact (key 0 (by decide)).mul_left (key 1 (by decide))

private theorem slice_eq :
    map (Int.castRingHom ℂ) (1 - X 0 - X 1 + X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
      X 0 * X 1 * X 2 + (1 - X 0 - X 1) := by
  simp [add_comm]

/-- On the slice `U = 1` the unknot has `1 - λ - μ + λ μ Q`. -/
theorem isSlicedAugmentationPolynomial_unknot :
    IsSlicedAugmentationPolynomial 1 []
      (1 - X 0 - X 1 + X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  refine ⟨isKnotWord_one, cutsOut_torus (fun d hd => ?_) ?_ (fun i hi => ?_) fun p => ?_⟩
  · obtain ⟨f, hf⟩ := hd
    have := congrArg (eval (![1, 1, 2] : Fin 3 → ℤ)) hf
    norm_num [Matrix.cons_val_two] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  · rw [slice_eq]
    exact irreducible_slice.squarefree
  · obtain ⟨f, hf⟩ := hi
    have := congrArg (eval (fun j : Fin 3 => if j = i then (0 : ℤ) else 3)) hf
    fin_cases i <;> simp at this
  · rw [Set.mem_ofPred_eq, mem_augmentationSet_unknot_iff]
    simp [Fin.forall_fin_succ, and_assoc]

/-- A common factor of the coefficients is excluded from the sliced polynomial as well. -/
theorem not_isSlicedAugmentationPolynomial_two :
    ¬ IsSlicedAugmentationPolynomial 1 []
      (2 * (1 - X 0 - X 1 + X 0 * X 1 * X 2) : MvPolynomial (Fin 3) ℤ) := fun h => by
  rcases Int.isUnit_iff.1 (h.2.1 2 (by rw [map_ofNat]; exact dvd_mul_right _ _)) with h | h <;>
    simp at h

/-- There are two or three variables, and the closure is a knot. -/
theorem isKnotWord_of_isSlicedAugmentationPolynomial {k : ℕ} {A : MvPolynomial (Fin k) ℤ}
    (hA : IsSlicedAugmentationPolynomial n w A) : (k = 2 ∨ k = 3) ∧ IsKnotWord n w := by
  match k, A, hA with
  | 2, _, hA => exact ⟨.inl rfl, hA.1⟩
  | 3, _, hA => exact ⟨.inr rfl, hA.1⟩

/-- The sliced polynomials are unique up to sign. -/
theorem eq_or_eq_neg_of_isSlicedAugmentationPolynomial {k : ℕ} {A B : MvPolynomial (Fin k) ℤ}
    (hA : IsSlicedAugmentationPolynomial n w A) (hB : IsSlicedAugmentationPolynomial n w B) :
    B = A ∨ B = -A := by
  rcases (isKnotWord_of_isSlicedAugmentationPolynomial hA).1 with rfl | rfl <;>
    exact PlaneLocus.eq_or_eq_neg_of_zeroLocus_eq hA.2.1 hB.2.1 hA.2.2.1 hB.2.2.1
      (hA.2.2.2.2.trans hB.2.2.2.2.symm)

/-- For the trefoil the two-variable polynomial is the one in three variables at `Q = 1`, as
conjectured for every knot up to repeated factors. -/
theorem trefoil_at_one {A : MvPolynomial (Fin 4) ℤ} {B : MvPolynomial (Fin 2) ℤ}
    (hA : IsAugmentationPolynomial 2 trefoilWord A)
    (hB : IsSlicedAugmentationPolynomial 2 trefoilWord B) :
    aeval ![X 0, X 1, 1, 1] A = B ∨ aeval ![X 0, X 1, 1, 1] A = -B := by
  have h : aeval ![X 0, X 1, 1, 1] (trefoilPoly ℤ) =
      -((X 0 - 1) * (X 1 - 1) * (X 0 * X 1 ^ 3 + 1) : MvPolynomial (Fin 2) ℤ) := by
    rw [aeval_trefoilPoly]
    simp
    ring
  rcases eq_trefoilPoly_or_eq_neg hA with rfl | rfl <;>
    rcases eq_or_eq_neg_of_isSlicedAugmentationPolynomial isSlicedAugmentationPolynomial_trefoil_two
      hB with rfl | rfl <;> simp only [map_neg, h, neg_neg, or_true, true_or]

/-- The sliced polynomials of the figure-eight word exist and at `Q = 1` are, up to sign,
`(μ - 1) (λ - 1)` times the A-polynomial of the figure-eight knot at the square root of `μ`. -/
theorem figureEight_at_one :
    (∃ A : MvPolynomial (Fin 3) ℤ, IsSlicedAugmentationPolynomial 3 figureEightWord A) ∧
      ∀ A : MvPolynomial (Fin 3) ℤ, IsSlicedAugmentationPolynomial 3 figureEightWord A →
        let P : MvPolynomial (Fin 2) ℤ := (X 1 - 1) * (X 0 - 1) *
          (X 1 ^ 2 * X 0 ^ 2 + (-X 1 ^ 4 + X 1 ^ 3 + 2 * X 1 ^ 2 + X 1 - 1) * X 0 + X 1 ^ 2)
        aeval ![X 0, X 1, 1] A = P ∨ aeval ![X 0, X 1, 1] A = -P := by
  refine ⟨⟨_, isSlicedAugmentationPolynomial_figureEightWord⟩, fun A hA => ?_⟩
  intro P
  rcases eq_figureEightPoly_or_eq_neg hA with rfl | rfl
  · refine Or.inl ?_
    rw [aeval_figureEightPoly]
    simp [P]
    ring
  · refine Or.inr ?_
    rw [map_neg, aeval_figureEightPoly]
    simp [P]
    ring

/-- A repeated factor, a variable factor, a factor too many and the equation of the slice `V = 1`
fail. -/
theorem not_isSlicedAugmentationPolynomial_unknot :
    let P : MvPolynomial (Fin 3) ℤ := 1 - X 0 - X 1 + X 0 * X 1 * X 2
    ¬ IsSlicedAugmentationPolynomial 1 [] (P ^ 2) ∧
      ¬ IsSlicedAugmentationPolynomial 1 [] (X 0 * P) ∧
      ¬ IsSlicedAugmentationPolynomial 1 [] ((X 0 - 1) * P) ∧
      ¬ IsSlicedAugmentationPolynomial 1 []
        (X 2 - X 0 - X 1 + X 0 * X 1 : MvPolynomial (Fin 3) ℤ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    rcases eq_or_eq_neg_of_isSlicedAugmentationPolynomial isSlicedAugmentationPolynomial_unknot h
      with e | e <;>
    first
      | (have := congrArg (eval (![3, 3, 5] : Fin 3 → ℤ)) e
         norm_num [Matrix.cons_val_two] at this)

/-- At `Q = 1` the lines of reducible representations lie in the variety of every knot: the zero
character gives `μ = 1`, the abelian one gives `λ = 1`, whence the factors `(μ - 1) (λ - 1)`. -/
theorem lines_mem_augmentationSet (hw : IsKnotWord n w) (x : ℂˣ) :
    ![1, (x : ℂ), 1] ∈ augmentationSet n w 3 ∧ ![(x : ℂ), 1, 1] ∈ augmentationSet n w 3 := by
  rw [mem_augmentationSet_three_iff hw, mem_augmentationSet_three_iff hw]
  exact ⟨line_mem_augmentationPairs hw x,
    (mem_augmentationSet_iff w _).2 ⟨hw, 1, x, 1, 1, by simp, isAugmentablePoint_reducible x hw⟩⟩

/-- The set and the polynomials of a knot do not change along Markov moves. -/
theorem augmentation_invariant {n' : ℕ} {w' : List (Fin (n' - 1) × Bool)}
    (h : Braid.MarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨n', Braid.BraidGroup.mk n' (FreeGroup.mk w')⟩)
    (hw : IsKnotWord n w) (hw' : IsKnotWord n' w') :
    augmentationSet n w = augmentationSet n' w' ∧
      augmentationSet n w 3 = augmentationSet n' w' 3 ∧
      (∀ (k : ℕ) (hk : k = 3 ∨ k = 4) (A : MvPolynomial (Fin k) ℤ),
        IsAugmentationPolynomial n w A hk ↔ IsAugmentationPolynomial n' w' A hk) ∧
      ∀ (k : ℕ) (A : MvPolynomial (Fin k) ℤ),
        IsSlicedAugmentationPolynomial n w A ↔ IsSlicedAugmentationPolynomial n' w' A := by
  have he := augmentationSet_eq_of_markovEquiv h hw
  have he' : augmentationSet n w 3 = augmentationSet n' w' 3 := Set.ext fun p => by
    rw [show p = ![p 0, p 1, p 2] by funext i; fin_cases i <;> rfl,
      mem_augmentationSet_three_iff hw, mem_augmentationSet_three_iff hw', he]
  refine ⟨he, he', fun k hk A => ?_, fun k A => ?_⟩
  · rcases hk with rfl | rfl <;> simp [IsAugmentationPolynomial, he, he', hw, hw']
  · match k, A with
    | 2, A => simp [IsSlicedAugmentationPolynomial, he', hw, hw']
    | 3, A => simp [IsSlicedAugmentationPolynomial, he, hw, hw']
    | 0, A | 1, A | k + 4, A => exact Iff.rfl

end Slice

end KnotContact
