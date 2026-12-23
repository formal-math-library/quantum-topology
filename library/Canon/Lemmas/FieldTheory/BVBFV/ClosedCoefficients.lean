/-
Which interactions solve the classical master equation.
-/
import Canon.FieldTheory.BVBFV.BFLikeTheory.Sanity
import Canon.FieldTheory.BVBFV.Collapse.Sanity

/-!
# The master equation and closed coefficients

An interaction that perturbs `∫ B dA` has closed coefficients by definition.  Here polynomials in
the fields with any smooth coefficients are compared with it.

* `BVBFV.interaction_tfae`: three descriptions of the interactions that satisfy the master equation.
* `BVBFV.mixedOrder_solves`: a polynomial that solves the whole equation without being one of them.
-/

open scoped Manifold ContDiff

namespace BVBFV

section Parameter

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] {ι T : Type} [Fintype T] [Fintype ι] [DecidableEq ι]

/-- **Closed coefficients.**  For a polynomial `V` of total degree `d` in the fields, with smooth forms
as coefficients, the following are equivalent.

* It is the polynomial of an `Interaction` that satisfies the master equation, `SatisfiesCME`.
* The perturbation may be scaled: `∫ B dA + ε ∫ V` solves the whole master equation, in which the
  derivatives of the coefficients enter, for every real `ε`.
* The whole equation holds for `V` itself, and so does `∑ᵢ ± ∂V/∂A^i · ∂V/∂B_i = 0`, which the source
  calls equivalent to it.

See more: cmr-perturbative-quantum-gauge p.29
See more: cmr-perturbative-quantum-gauge p.59 -/
theorem interaction_tfae {word : T → List (ι ⊕ ι)} (h : AreNormalMonomials n (1 : ι → ℤ) word)
    {r : T → ℕ} (hr : ∀ t, (r t : ℤ) + ∑ p, fieldDegree n ((word t).get p) = n + 1)
    {c : (t : T) → (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (r t)]→L[ℝ] ℝ}
    (hc : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c t)) :
    List.TFAE [
      ∃ I : Interaction n M ι, I.SatisfiesCME ∧ ∃ e : T ≃ I.Monomial, ∀ t,
        List.ofFn (I.field (e t)) = word t ∧ ∀ x, I.coeffAt (e t) x = ⟨r t, c t x⟩,
      ∀ (ε : ℝ) (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        wholeCoefficient 1 word (fun t => ε • c t) w x v = 0,
      ∀ (w : List (ι ⊕ ι)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
        wholeCoefficient 1 word c w x v = 0 ∧
          masterCoefficient 1 (fun t => (word t).length) (fun t => (word t).get)
            (fun t => ⟨r t, c t x⟩) w v = 0] := by
  have key := exists_hasMonomials_iff h (by simpa only [shiftedDegree_one] using hr) hc
  tfae_have 1 ↔ 2 := by
    rw [← key]
    constructor
    · rintro ⟨I, hI, he⟩
      obtain ⟨V, rfl⟩ := (exists_toInteraction_eq_iff I).2 hI
      exact ⟨V, he⟩
    · rintro ⟨V, he⟩
      exact ⟨V.toInteraction, V.satisfiesCME_toInteraction, he⟩
  tfae_have 2 → 3 := fun h' w x q v => by
    have h₁ := h' 1 w x q v
    have h₂ := h' (-1) w x q v
    rw [wholeCoefficient_smul] at h₁ h₂
    unfold wholeCoefficient
    constructor <;> linarith
  tfae_have 3 → 2 := fun h' ε w x q v => by
    have h₁ := h' w x q v
    rw [wholeCoefficient_smul, h₁.2, mul_zero, add_zero]
    refine mul_eq_zero_of_right _ ?_
    have h₂ := h₁.1
    unfold wholeCoefficient at h₂
    rwa [h₁.2, add_zero] at h₂
  tfae_finish

end Parameter

section Example

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) ∞ M]

/-- The fields of `A⁰ + df B₀A¹ - f A¹`. -/
def mixedWord : Fin 3 → List (Fin 2 ⊕ Fin 2) :=
  ![[Sum.inl 0], [Sum.inr 0, Sum.inl 1], [Sum.inl 1]]

/-- The degrees of the coefficients of `A⁰ + df B₀A¹ - f A¹`. -/
def mixedDegree : Fin 3 → ℕ :=
  ![0, 1, 0]

/-- The coefficients of `A⁰ + df B₀A¹ - f A¹`. -/
noncomputable def mixedCoeff (f : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ) :
    (t : Fin 3) → (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (mixedDegree t)]→L[ℝ] ℝ
  | 0 => constantForm 1
  | 1 => Manifold.extDeriv (𝓡∂ (0 + 1)) f
  | 2 => (-1 : ℝ) • f

theorem mixed_pairs : ∀ (s t : Fin 3) (a : Fin (mixedWord s).length)
    (b : Fin (mixedWord t).length), (∃ i, (mixedWord s).get a = Sum.inl i ∧
      (mixedWord t).get b = Sum.inr i) → s = 0 ∧ t = 1 ∧ a.1 = 0 ∧ b.1 = 0 := by
  decide

/-- The only contraction in `A⁰ + df B₀A¹ - f A¹` leaves `df A¹`. -/
theorem masterCoefficient_mixed (f : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ)
    (w : List (Fin 2 ⊕ Fin 2)) (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    masterCoefficient 1 (fun t => (mixedWord t).length) (fun t => (mixedWord t).get)
        (fun t => ⟨mixedDegree t, mixedCoeff f t x⟩) w v =
      if w = [Sum.inl 1] then wedgeValue
        [(⟨1, Manifold.extDeriv (𝓡∂ (0 + 1)) f x⟩ : HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v
      else 0 := by
  unfold masterCoefficient
  refine (Fintype.sum_eq_single 0 fun s hs => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun h => hs (mixed_pairs s t a b h.1).1).trans ?_
  refine (Fintype.sum_eq_single 1 fun t ht => Finset.sum_eq_zero
      fun a _ => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun h => ht (mixed_pairs 0 t a b h.1).2.1).trans ?_
  refine (Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (mixedWord 0).length) fun a ha =>
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun σ _ =>
      if_neg fun h => ha (Fin.ext (mixed_pairs 0 1 a b h.1).2.2.1)).trans ?_
  refine (Fintype.sum_eq_single (⟨0, by decide⟩ : Fin (mixedWord 1).length) fun b hb =>
      Finset.sum_eq_zero fun σ _ =>
      if_neg fun h => hb (Fin.ext (mixed_pairs 0 1 _ b h.1).2.2.2)).trans ?_
  have hcard : Fintype.card ({p : Fin (mixedWord 0).length // p ≠ ⟨0, by decide⟩} ⊕
      {p : Fin (mixedWord 1).length // p ≠ ⟨0, by decide⟩}) = 1 := by decide
  split_ifs with hw
  · subst hw
    refine (Fintype.sum_eq_single (fun _ => (0 : Fin 1)) fun σ hσ =>
      absurd (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) hσ).trans ?_
    refine (if_pos ⟨⟨0, rfl, rfl⟩, by decide, by decide, by decide⟩).trans ?_
    refine (congrArg (fun z : ℤ => (z : ℝ) * _) (?_ : _ = (1 : ℤ))).trans
      ((congrArg (· * _) Int.cast_one).trans ((one_mul _).trans ?_))
    · dsimp only
      decide +kernel
    · exact (CollapseSanity.wedgeValue_cons_zero _ _ v).trans (one_mul _)
  · refine Finset.sum_eq_zero fun σ _ => if_neg fun ⟨_, hσ, _, ht⟩ => hw ?_
    have hl : w.length = 1 := by
      rw [← Fintype.card_fin w.length, ← Fintype.card_of_bijective hσ, hcard]
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl
    have h1 := ht ⟨⟨1, by decide⟩, by decide⟩
    have h2 : ∀ i : Fin [y].length, [y].get i = y := fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
    exact congrArg (fun z => [z]) ((h2 _).symm.trans h1)

/-- The derivative of the polynomial `A⁰ + df B₀A¹ - f A¹` is `-df A¹`. -/
theorem derivativeCoefficient_mixed
    (f : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ) (w : List (Fin 2 ⊕ Fin 2))
    (x : M) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    derivativeCoefficient 1 mixedWord (fun t =>
        ⟨mixedDegree t + 1, Manifold.extDeriv (𝓡∂ (0 + 1)) (mixedCoeff f t) x⟩) w v =
      if w = [Sum.inl 1] then -wedgeValue
        [(⟨1, Manifold.extDeriv (𝓡∂ (0 + 1)) f x⟩ : HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v
      else 0 := by
  have hz : ∀ t : Fin 3, t ≠ 2 → wedgeValue [(⟨mixedDegree t + 1,
      Manifold.extDeriv (𝓡∂ (0 + 1)) (mixedCoeff f t) x⟩ :
        HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v = 0 := fun t ht => by
    have h : Manifold.extDeriv (𝓡∂ (0 + 1)) (mixedCoeff f t) x = 0 := by
      match t, ht with
      | 0, _ => exact congrFun (extDeriv_constantForm (n := 0) (M := M) 1) x
      | 1, _ => exact congrFun (Manifold.eq_zero_of_finrank_lt (by simp)
          (Manifold.extDeriv (𝓡∂ (0 + 1)) (Manifold.extDeriv (𝓡∂ (0 + 1)) f))) x
      | 2, ht => exact absurd rfl ht
    exact wedgeValue_eq_zero_of_mem (q := mixedDegree t + 1) (List.mem_singleton.2
      (congrArg (Sigma.mk (β := fun q => EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin q]→L[ℝ] ℝ) _)
        h.symm)) v
  have h2 : wedgeValue [(⟨mixedDegree 2 + 1,
      Manifold.extDeriv (𝓡∂ (0 + 1)) (mixedCoeff f 2) x⟩ :
        HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v = -wedgeValue
        [(⟨1, Manifold.extDeriv (𝓡∂ (0 + 1)) f x⟩ :
          HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v := by
    have h : Manifold.extDeriv (𝓡∂ (0 + 1)) (mixedCoeff f 2) x =
        (-1 : ℝ) • Manifold.extDeriv (𝓡∂ (0 + 1)) f x :=
      congrFun (Manifold.extDeriv_smul (-1 : ℝ) f) x
    refine (congrArg (fun a : EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ =>
      wedgeValue [(⟨1, a⟩ : HomForm (EuclideanSpace ℝ (Fin (0 + 1))))] v) h).trans ?_
    exact (wedgeValue_smul [] [] (-1 : ℝ) _ v).trans (neg_one_mul _)
  unfold derivativeCoefficient
  refine (Fintype.sum_eq_single 2 fun t ht => Finset.sum_eq_zero fun σ _ => by
    split_ifs
    · exact mul_eq_zero_of_right _ (hz t ht)
    · rfl).trans ?_
  split_ifs with hw
  · subst hw
    refine (Fintype.sum_eq_single (fun _ => (0 : Fin 1)) fun σ hσ =>
      absurd (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) hσ).trans ?_
    refine (if_pos ⟨by decide, by decide⟩).trans ?_
    refine (congrArg (fun z : ℤ => (z : ℝ) * _) (?_ : _ = (1 : ℤ))).trans
      ((congrArg (· * _) Int.cast_one).trans ((one_mul _).trans h2))
    decide +kernel
  · refine Finset.sum_eq_zero fun σ _ => if_neg fun ⟨hσ, ht⟩ => hw ?_
    have hl : w.length = 1 := by
      rw [← Fintype.card_fin w.length, ← Fintype.card_of_bijective hσ]; rfl
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.1 hl
    have h1 := ht ⟨0, by decide⟩
    have h3 : ∀ i : Fin [y].length, [y].get i = y := fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; rfl
    exact congrArg (fun z => [z]) ((h3 _).symm.trans h1)

/-- **Coefficients that are not closed.**  In dimension one let `f` be a smooth function.  Then
`V = A⁰ + df B₀A¹ - f A¹` solves the whole master equation, since `dV = -df A¹` cancels the
contraction `df A¹`.  The equation `∑ᵢ ± ∂V/∂A^i · ∂V/∂B_i = 0`, which the source calls equivalent,
holds only if `df = 0`.  So the two are not equivalent for coefficients that are not closed.

See more: cmr-perturbative-quantum-gauge p.59 -/
theorem mixedOrder_solves (f : (x : M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 0]→L[ℝ] ℝ) :
    (∀ (w : List (Fin 2 ⊕ Fin 2)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))),
      wholeCoefficient 1 mixedWord (mixedCoeff f) w x v = 0) ∧
    ((∀ (w : List (Fin 2 ⊕ Fin 2)) (x : M) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))),
      masterCoefficient 1 (fun t => (mixedWord t).length) (fun t => (mixedWord t).get)
        (fun t => ⟨mixedDegree t, mixedCoeff f t x⟩) w v = 0) ↔
      Manifold.extDeriv (𝓡∂ (0 + 1)) f = 0) := by
  refine ⟨fun w x q v => ?_, fun h => funext fun x => ContinuousAlternatingMap.ext fun v => ?_,
    fun h w x q v => ?_⟩
  · unfold wholeCoefficient
    rw [derivativeCoefficient_mixed, masterCoefficient_mixed]
    split_ifs
    · exact neg_add_cancel _
    · exact add_zero _
  · have h1 := (masterCoefficient_mixed f [Sum.inl 1] x v).symm.trans (h [Sum.inl 1] x 1 v)
    rw [if_pos rfl] at h1
    exact (wedgeValue_singleton_apply (V := EuclideanSpace ℝ (Fin (0 + 1))) _ v).symm.trans h1
  · rw [masterCoefficient_mixed]
    split_ifs
    · exact wedgeValue_eq_zero_of_mem (q := 1) (List.mem_singleton.2
        (congrArg (Sigma.mk (β := fun q => EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin q]→L[ℝ] ℝ) _)
          (congrFun h x).symm)) v
    · rfl

end Example

end BVBFV
