/-
Two vertices joined by one edge on the half line, without the master equation.
-/
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation.Witnesses.TwoVertexFace

/-!
# A face of one edge that survives

The monomials `A⁰` and `B₀ A¹ A²` do not satisfy the master equation.  Where they collapse along
their one edge the jump of the step propagator is left, for the two orders of the vertices with
the same sign.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.SingleEdgeExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- A choice of monomials for two vertices. -/
abbrev Choice : Type := Fin (0 + 2) → Bool

/-- The insertions of two vertices. -/
abbrev Insertion (τ : Choice) : Type :=
  HalfEdge chainInteraction (rayData Set.univ) τ
    ([] : List ((rayData Set.univ).variables (Fin 3)).Point)

/-- The monomial `A⁰` before the other. -/
abbrev direct : Choice := ![false, true]

/-- The other order. -/
abbrev reversed : Choice := ![true, false]

/-- The word of the two external fields. -/
abbrev external : List (Fin 3 ⊕ Fin 3) := [Sum.inl 1, Sum.inl 2]

/-- The partner of an insertion: the one with the conjugate field. -/
def partner (τ : Choice) (h : Insertion τ) : Option (Insertion τ) :=
  (insertionList chainInteraction (rayData Set.univ) τ []).find? fun h' =>
    h'.field = h.field.swap

/-- Where the external fields stand in the word. -/
def place (τ : Choice) (h : {h // partner τ h = none}) : Fin external.length :=
  if h.1.field = Sum.inl 1 then ⟨0, Nat.two_pos⟩ else ⟨1, Nat.one_lt_two⟩

/-- The order key of the external fields. -/
def placeKey (τ : Choice) (h : Insertion τ) : ℕ :=
  if hh : partner τ h = none then (place τ ⟨h, hh⟩).1 else 0

theorem partner_data {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    (∀ h h', partner τ h = some h' → partner τ h' = some h ∧ h'.field = h.field.swap ∧
      h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) ≠
        h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2)))) ∧
    (∀ h h' : Insertion τ, h.field = h'.field → h = h') ∧
    internalEdgeCount chainInteraction (rayData Set.univ) τ [] (partner τ) = 1 ∧
    (∀ h : Insertion τ, h.field = Sum.inl 1 ∨ h.field = Sum.inl 2 → partner τ h = none) ∧
    Function.Bijective (place τ) ∧ ∀ h, external.get (place τ h) = h.1.field := by
  rcases hτ with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem isJoining_partner {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    IsJoining chainInteraction (rayData Set.univ) τ [] (partner τ) := by
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := (partner_data hτ).1 h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- A collapse leaving the two external fields joins the two monomials along their edge. -/
theorem eq_partner (τ : Choice) (Q : Insertion τ → Option (Insertion τ))
    (hQ : IsJoining chainInteraction (rayData Set.univ) τ [] Q)
    (σ : {h // Q h = none} → Fin external.length)
    (hσ : Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field) :
    (τ = direct ∨ τ = reversed) ∧ Q = partner τ := by
  have hext : ∀ h, Q h = none → h.field = Sum.inl 1 ∨ h.field = Sum.inl 2 := fun h e => by
    rw [← hσ.2 ⟨h, e⟩]
    generalize σ ⟨h, e⟩ = a
    revert a
    decide
  have hswap : ∀ h h' : Insertion τ, Q h = some h' → h'.field = h.field.swap := by
    intro h h' e
    obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ h h' e <;> rw [h1, h2] <;> rfl
  have hτ : τ = direct ∨ τ = reversed := by
    refine (show ∀ τ : Choice, τ 0 ≠ τ 1 → τ = direct ∨ τ = reversed by decide) τ fun he => ?_
    have hp : 0 < chainInteraction.arity (τ 0) := by cases τ 0 <;> decide
    have key : ∀ τ : Choice, τ 0 = τ 1 → ∀ (hp : 0 < chainInteraction.arity (τ 0)),
        ¬ (HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩) = Sum.inl 1 ∨
          HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩) = Sum.inl 2) ∧
        ∀ h' : Insertion τ, h'.field ≠
          (HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩)).swap := by
      decide +kernel
    obtain ⟨hno, hnone⟩ := key τ he hp
    match e : Q (Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩) with
    | none => exact hno (hext _ e)
    | some h' => exact hnone h' (hswap _ h' e)
  refine ⟨hτ, funext fun h => ?_⟩
  obtain ⟨hjoin, hinj, -, hfree, -⟩ := partner_data hτ
  cases e : Q h with
  | none => exact (hfree h (hext h e)).symm
  | some h' =>
      cases hf : partner τ h with
      | none =>
          have := List.find?_eq_none.1 hf h' (mem_insertionList ..)
          simp [hswap h h' e] at this
      | some g => rw [hinj h' g ((hswap h h' e).trans (hjoin h g hf).2.1.symm)]

/-- The limit of the integrand on the half `ε` of the sphere of directions. -/
theorem integrand_limit {τ : Choice} (hτ : τ = direct ∨ τ = reversed) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (u : ConfigurationVector 0 0 1) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t => hiddenFaceIntegrand chainInteraction
        (rayData Set.univ) τ (partner τ) onePoint ε (![] : Fin 0 → _) t u) =
      if τ = direct then (if ε = 1 then 2 else 1) else (if ε = 1 then 1 else 2) := by
  refine limUnder_eq_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have habs : |t * ε| < 1 := by
    rcases hε with rfl | rfl <;> simp [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  have hc := TwoVertexExample.interiorPoints_coord habs u
  unfold hiddenFaceIntegrand
  rcases hτ with rfl | rfl
  · rw [if_pos rfl]
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    show (1 : ℝ) * ((1 : ℝ) *
      ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 2 else 1) * 1)) = _
    rw [hc, hc]
    rcases hε with rfl | rfl <;> norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]
  · rw [if_neg (by decide)]
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    show (1 : ℝ) * ((1 : ℝ) *
      ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
          then 2 else 1) * 1)) = _
    rw [hc, hc]
    rcases hε with rfl | rfl <;> norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]

/-- The two halves differ by one, with opposite signs for the two orders. -/
theorem hiddenFaceIntegral_partner {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    hiddenFaceIntegral chainInteraction (rayData Set.univ) τ (partner τ) onePoint
      (![] : Fin 0 → _) = if τ = direct then 1 else -1 := by
  unfold hiddenFaceIntegral
  simp only [integrand_limit hτ (Or.inl rfl), integrand_limit hτ (Or.inr rfl), if_pos,
    if_neg (show (-1 : ℝ) ≠ 1 by norm_num), setIntegral_const,
    volume_interiorDomain 1 one_ne_zero, volume_interiorDomain (-1) (by norm_num)]
  split_ifs <;> norm_num

theorem sign_direct :
    sortingSign (actionOrder chainInteraction (rayData Set.univ) direct []
      (collapsedRank chainInteraction (rayData Set.univ) direct [] (partner direct)
        (placeKey direct))) =
    -sortingSign (actionOrder chainInteraction (rayData Set.univ) reversed []
      (collapsedRank chainInteraction (rayData Set.univ) reversed [] (partner reversed)
        (placeKey reversed))) := by
  decide +kernel

/-- **The face of the one edge survives.** -/
theorem twoVertexFaceTotal_chain :
    twoVertexFaceTotal chainInteraction (rayData Set.univ) external onePoint
      (![] : Fin 0 → _) ≠ 0 := by
  classical
  set W : Choice → LaurentPolynomial ℂ := fun τ => hbarMonomial
    (((-1) ^ (0 + 1) * Complex.I) ^ 1 *
      (((sortingSign (actionOrder chainInteraction (rayData Set.univ) τ []
        (collapsedRank chainInteraction (rayData Set.univ) τ [] (partner τ) (placeKey τ))) :
          ℤˣ) : ℤ) : ℂ) * ((if τ = direct then 1 else -1 : ℝ) : ℂ)) 1 with hW
  have hterm : ∀ τ : Choice, τ = direct ∨ τ = reversed →
      (∑ Q ∈ Finset.univ.filter (IsJoining chainInteraction (rayData Set.univ) τ []),
        ∑ σ : {h // Q h = none} → Fin external.length,
          if Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field then
            hbarMonomial
              (((-1) ^ (0 + 1) * Complex.I) ^
                  internalEdgeCount chainInteraction (rayData Set.univ) τ [] Q *
                (((sortingSign (actionOrder chainInteraction (rayData Set.univ) τ []
                  (collapsedRank chainInteraction (rayData Set.univ) τ [] Q fun h =>
                    if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (hiddenFaceIntegral chainInteraction (rayData Set.univ) τ Q onePoint
                  (![] : Fin 0 → _) : ℂ))
              (internalEdgeCount chainInteraction (rayData Set.univ) τ [] Q)
          else 0) = W τ := by
    intro τ hτ
    obtain ⟨-, -, hcount, -, hb⟩ := partner_data hτ
    rw [Finset.sum_eq_single (partner τ)]
    rotate_left
    · exact fun Q hQ hne => Finset.sum_eq_zero fun σ _ => if_neg fun hσ =>
        hne (eq_partner τ Q (Finset.mem_filter.1 hQ).2 σ hσ).2
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_partner hτ⟩) h
    rw [Finset.sum_eq_single (place τ)]
    rotate_left
    · refine fun σ _ hne => if_neg fun hσ => hne (funext fun h => ?_)
      have e : external.get (σ h) = external.get (place τ h) := (hσ.2 h).trans (hb.2 h).symm
      exact (show ∀ a b : Fin external.length, external.get a = external.get b → a = b by decide)
        _ _ e
    · exact fun h => absurd (Finset.mem_univ _) h
    rw [if_pos hb, hcount, hiddenFaceIntegral_partner hτ, hW]
    rfl
  have htotal : twoVertexFaceTotal chainInteraction (rayData Set.univ) external onePoint
      (![] : Fin 0 → _) = W direct + W reversed := by
    rw [twoVertexFaceTotal, ← Finset.sum_subset
      (Finset.subset_univ ({direct, reversed} : Finset Choice))
      fun τ _ hτ => Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ =>
        if_neg fun hσ => hτ (by simpa using (eq_partner τ Q (Finset.mem_filter.1 hQ).2 σ hσ).1)]
    rw [Finset.sum_pair (by decide)]
    exact congrArg₂ (· + ·) (hterm _ (Or.inl rfl)) (hterm _ (Or.inr rfl))
  rw [htotal, hW]
  simp only [sign_direct, if_pos, if_neg (show reversed ≠ direct by decide)]
  simp only [hbarMonomial, ← add_mul, ← map_add]
  refine (IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.2 ?_))
    (LaurentPolynomial.isUnit_T _)).ne_zero
  generalize sortingSign (actionOrder chainInteraction (rayData Set.univ) reversed []
    (collapsedRank chainInteraction (rayData Set.univ) reversed [] (partner reversed)
      (placeKey reversed))) = s
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [Complex.ext_iff]

end BVBFV.SingleEdgeExample

end
