/-
Two vertices with constant coefficients joined by three edges on the half line.
-/
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.Interaction.Sanity

/-!
# A face of two vertices that survives

The monomials `A⁰ A¹ B₂` and `B₀ B₁ A² A³ A⁴` with constant coefficients on the half line with the
step propagator: where they collapse along their three edges a face is left, and collapses of more
vertices have no form to fill the fibre.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.TwoVertexExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- The monomials `A⁰ A¹ B₂` and `B₀ B₁ A² A³ A⁴`. -/
def tripleWords : List (List (Fin 5 ⊕ Fin 5)) :=
  [[Sum.inl 0, Sum.inl 1, Sum.inr 2], [Sum.inr 0, Sum.inr 1, Sum.inl 2, Sum.inl 3, Sum.inl 4]]

theorem tripleWords_degree (t : Fin tripleWords.length) :
    ∑ p, fieldDegree 0 ((tripleWords.get t).get p) = 1 := by
  revert t; decide

/-- The interaction of the two monomials. -/
abbrev triple : Interaction 0 Ray (Fin 5) := lineInteraction Ray tripleWords tripleWords_degree

/-- The word of the two external fields. -/
abbrev external : List (Fin 5 ⊕ Fin 5) := [Sum.inl 3, Sum.inl 4]

/-- A choice of monomials for two vertices. -/
abbrev Choice : Type := Fin (0 + 2) → Fin tripleWords.length

/-- The first monomial before the second. -/
abbrev direct : Choice := ![(0 : Fin 2), (1 : Fin 2)]

/-- The second monomial before the first. -/
abbrev reversed : Choice := ![(1 : Fin 2), (0 : Fin 2)]

/-- The insertions of two vertices. -/
abbrev Insertion (τ : Choice) : Type :=
  HalfEdge triple (rayData Set.univ) τ ([] : List ((rayData Set.univ).variables (Fin 5)).Point)

/-- The partner of an insertion: the one with the conjugate field. -/
def partner (τ : Choice) (h : Insertion τ) : Option (Insertion τ) :=
  (insertionList triple (rayData Set.univ) τ []).find? fun h' => h'.field = h.field.swap

/-- Where the external fields stand in the word. -/
def place (τ : Choice) (h : {h // partner τ h = none}) : Fin external.length :=
  if h.1.field = Sum.inl 3 then ⟨0, Nat.two_pos⟩ else ⟨1, Nat.one_lt_two⟩

/-- The order key of the external fields. -/
def placeKey (τ : Choice) (h : Insertion τ) : ℕ :=
  if hh : partner τ h = none then (place τ ⟨h, hh⟩).1 else 0

theorem choice_cases : ∀ τ : Choice, (τ = direct ∨ τ = reversed) ∨
    τ 0 = τ 1 := by
  decide

theorem partner_data {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    (∀ h h', partner τ h = some h' → partner τ h' = some h ∧ h'.field = h.field.swap ∧
      h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) ≠
        h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2)))) ∧
    (∀ h h' : Insertion τ, h.field = h'.field → h = h') ∧
    internalEdgeCount triple (rayData Set.univ) τ [] (partner τ) = 3 ∧
    (∀ h : Insertion τ, h.field = Sum.inl 3 ∨ h.field = Sum.inl 4 → partner τ h = none) ∧
    Function.Bijective (place τ) ∧ ∀ h, external.get (place τ h) = h.1.field := by
  rcases hτ with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

theorem isJoining_partner {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    IsJoining triple (rayData Set.univ) τ [] (partner τ) := by
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := (partner_data hτ).1 h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- A collapse leaving the two external fields joins the two monomials completely. -/
theorem eq_partner (τ : Choice) (Q : Insertion τ → Option (Insertion τ))
    (hQ : IsJoining triple (rayData Set.univ) τ [] Q)
    (σ : {h // Q h = none} → Fin external.length)
    (hσ : Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field) :
    (τ = direct ∨ τ = reversed) ∧ Q = partner τ := by
  have hext : ∀ h, Q h = none → h.field = Sum.inl 3 ∨ h.field = Sum.inl 4 := fun h e => by
    have := hσ.2 ⟨h, e⟩
    rw [← this]
    generalize σ ⟨h, e⟩ = a
    revert a
    decide
  have hswap : ∀ h h' : Insertion τ, Q h = some h' → h'.field = h.field.swap := by
    intro h h' e
    obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ h h' e <;> rw [h1, h2] <;> rfl
  have hτ : τ = direct ∨ τ = reversed := by
    refine (choice_cases τ).resolve_right fun he => ?_
    have hp : 0 < (tripleWords.get (τ 0)).length := by
      generalize τ 0 = a
      revert a
      decide
    let h : Insertion τ := Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩
    have key : ∀ τ : Choice, τ 0 = τ 1 → ∀ (hp : 0 < (tripleWords.get (τ 0)).length),
        ¬ (HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩) = Sum.inl 3 ∨
          HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩) = Sum.inl 4) ∧
        ∀ h' : Insertion τ, h'.field ≠
          (HalfEdge.field (show Insertion τ from Sum.inl ⟨(0 : Fin (0 + 2)), ⟨0, hp⟩⟩)).swap := by
      decide +kernel
    obtain ⟨hno, hnone⟩ := key τ he hp
    match e : Q h with
    | none => exact hno (hext h e)
    | some h' => exact hnone h' (hswap h h' e)
  refine ⟨hτ, funext fun h => ?_⟩
  obtain ⟨hjoin, hinj, -, hfree, -⟩ := partner_data hτ
  cases e : Q h with
  | none => exact (hfree h (hext h e)).symm
  | some h' =>
      cases hf : partner τ h with
      | none =>
          have := List.find?_eq_none.1 hf h' (CollapseSanity.mem_insertionList _ _ _ _ h')
          simp [hswap h h' e] at this
      | some g => rw [hinj h' g ((hswap h h' e).trans (hjoin h g hf).2.1.symm)]

/-- The coordinates of the two collapsing points. -/
theorem interiorPoints_coord {ε t : ℝ} (habs : |t * ε| < 1) (u : ConfigurationVector 0 0 1)
    (v : Fin (0 + 2)) :
    (interiorPoints onePoint ε t (0, u) v).1 0 = 1 + t * (if v = 0 then 0 else ε) := by
  rw [interiorPoints_eq, symm_apply_zero]
  · simp [interiorRelative_apply, onePoint]
  · simp only [PiLp.add_apply, PiLp.smul_apply, interiorRelative_apply, smul_eq_mul]
    have h1 : onePoint.1 0 = 1 := rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := rfl
    rw [h1, h0]
    split_ifs
    · simp
    · linarith [abs_lt.1 habs]

/-- The limit of the integrand on the half `ε` of the sphere of directions. -/
theorem integrand_limit {τ : Choice} (hτ : τ = direct ∨ τ = reversed) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (u : ConfigurationVector 0 0 1) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t => hiddenFaceIntegrand triple
        (rayData Set.univ) τ (partner τ) onePoint ε (![] : Fin 0 → _) t u) =
      if τ = direct then (if ε = 1 then 4 else 2) else (if ε = 1 then 2 else 4) := by
  refine limUnder_eq_of_eventually_eq ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have habs : |t * ε| < 1 := by
    rcases hε with rfl | rfl <;> simp [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  have hc := interiorPoints_coord habs u
  unfold hiddenFaceIntegrand
  rcases hτ with rfl | rfl
  · rw [if_pos rfl]
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero,
      wedgeValue_cons_zero, wedgeValue_nil]
    show (1 : ℝ) * ((1 : ℝ) *
      ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 2 else 1) *
        ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
            then 2 else 1) *
          ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
              then 2 else 1) * 1)))) = _
    rw [hc, hc]
    rcases hε with rfl | rfl <;> norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]
  · rw [if_neg (by decide)]
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero,
      wedgeValue_cons_zero, wedgeValue_nil]
    show (1 : ℝ) * ((1 : ℝ) *
      ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 2 else 1) *
        ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
            then 2 else 1) *
          ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
              then 2 else 1) * 1)))) = _
    rw [hc, hc]
    rcases hε with rfl | rfl <;> norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]

/-- The two halves of the sphere differ by two, with opposite signs for the two orders. -/
theorem hiddenFaceIntegral_triple {τ : Choice} (hτ : τ = direct ∨ τ = reversed) :
    hiddenFaceIntegral triple (rayData Set.univ) τ (partner τ) onePoint (![] : Fin 0 → _) =
      if τ = direct then 2 else -2 := by
  unfold hiddenFaceIntegral
  simp only [integrand_limit hτ (Or.inl rfl), integrand_limit hτ (Or.inr rfl), if_pos,
    if_neg (show (-1 : ℝ) ≠ 1 by norm_num), setIntegral_const,
    volume_interiorDomain 1 one_ne_zero, volume_interiorDomain (-1) (by norm_num)]
  split_ifs <;> norm_num

theorem sign_direct :
    sortingSign (actionOrder triple (rayData Set.univ) direct []
      (collapsedRank triple (rayData Set.univ) direct [] (partner direct) (placeKey direct))) =
    -sortingSign (actionOrder triple (rayData Set.univ) reversed []
      (collapsedRank triple (rayData Set.univ) reversed [] (partner reversed) (placeKey reversed))) := by
  decide +kernel

/-- **The face of the two vertices survives.** -/
theorem hiddenFaceTotal_triple :
    hiddenFaceTotal triple (rayData Set.univ) 0 external onePoint (![] : Fin 0 → _) ≠ 0 := by
  classical
  set W : Choice → LaurentPolynomial ℂ := fun τ => hbarMonomial
    (((-1) ^ (0 + 1) * Complex.I) ^ 3 *
      (((sortingSign (actionOrder triple (rayData Set.univ) τ []
        (collapsedRank triple (rayData Set.univ) τ [] (partner τ) (placeKey τ))) : ℤˣ) : ℤ) : ℂ) *
      ((if τ = direct then 2 else -2 : ℝ) : ℂ)) 3 with hW
  have hterm : ∀ τ : Choice, τ = direct ∨ τ = reversed →
      (∑ Q ∈ Finset.univ.filter (fun Q => IsJoining triple (rayData Set.univ) τ [] Q ∧
          (1 ≤ 0 ∨ 2 ≤ internalEdgeCount triple (rayData Set.univ) τ [] Q)),
        ∑ σ : {h // Q h = none} → Fin external.length,
          if Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field then
            hbarMonomial
              (((-1) ^ (0 + 1) * Complex.I) ^ internalEdgeCount triple (rayData Set.univ) τ [] Q *
                (((sortingSign (actionOrder triple (rayData Set.univ) τ []
                  (collapsedRank triple (rayData Set.univ) τ [] Q fun h =>
                    if hh : Q h = none then (σ ⟨h, hh⟩).1 else 0)) : ℤˣ) : ℤ) : ℂ) *
                (hiddenFaceIntegral triple (rayData Set.univ) τ Q onePoint (![] : Fin 0 → _) : ℂ))
              (internalEdgeCount triple (rayData Set.univ) τ [] Q)
          else 0) = W τ := by
    intro τ hτ
    obtain ⟨-, hinj, hcount, -, hb⟩ := partner_data hτ
    rw [Finset.sum_eq_single (partner τ)]
    rotate_left
    · exact fun Q hQ hne => Finset.sum_eq_zero fun σ _ => if_neg fun hσ =>
        hne (eq_partner τ Q (Finset.mem_filter.1 hQ).2.1 σ hσ).2
    · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_partner hτ,
        Or.inr (by rw [hcount]; norm_num)⟩) h
    rw [Finset.sum_eq_single (place τ)]
    rotate_left
    · refine fun σ _ hne => if_neg fun hσ => hne (funext fun h => ?_)
      have e : external.get (σ h) = external.get (place τ h) := (hσ.2 h).trans (hb.2 h).symm
      exact (show ∀ a b : Fin external.length, external.get a = external.get b → a = b by decide)
        _ _ e
    · exact fun h => absurd (Finset.mem_univ _) h
    rw [if_pos hb, hcount, hiddenFaceIntegral_triple hτ, hW]
    rfl
  have hzero : ∀ τ : Choice, τ ∉ ({direct, reversed} : Finset Choice) →
      ∀ Q : Insertion τ → Option (Insertion τ), IsJoining triple (rayData Set.univ) τ [] Q →
        ∀ σ : {h // Q h = none} → Fin external.length,
          ¬ (Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field) := by
    intro τ hτ Q hQ σ hσ
    exact hτ (by simpa using (eq_partner τ Q hQ σ hσ).1)
  have htotal : hiddenFaceTotal triple (rayData Set.univ) 0 external onePoint (![] : Fin 0 → _) =
      W direct + W reversed := by
    rw [hiddenFaceTotal, ← Finset.sum_subset (Finset.subset_univ ({direct, reversed} : Finset Choice))
      fun τ _ hτ => Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ =>
        if_neg (hzero τ hτ Q (Finset.mem_filter.1 hQ).2.1 σ)]
    rw [Finset.sum_pair (by decide)]
    exact congrArg₂ (· + ·) (hterm _ (Or.inl rfl)) (hterm _ (Or.inr rfl))
  rw [htotal, hW]
  simp only [sign_direct, if_pos, if_neg (show reversed ≠ direct by decide)]
  simp only [hbarMonomial, ← add_mul, ← map_add]
  refine (IsUnit.mul (IsUnit.map _ (isUnit_iff_ne_zero.2 ?_)) (LaurentPolynomial.isUnit_T _)).ne_zero
  generalize sortingSign (actionOrder triple (rayData Set.univ) reversed []
    (collapsedRank triple (rayData Set.univ) reversed [] (partner reversed)
      (placeKey reversed))) = s
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp [pow_succ, Complex.ext_iff]

/-- **Three and more vertices leave no face.** -/
theorem hiddenFaceIntegral_triple_succ {j q : ℕ} (τ : Fin (j + 1 + 2) → triple.Monomial)
    (Q : HalfEdge triple (rayData Set.univ) τ
        ([] : List ((rayData Set.univ).variables (Fin 5)).Point) →
      Option (HalfEdge triple (rayData Set.univ) τ
        ([] : List ((rayData Set.univ).variables (Fin 5)).Point)))
    (x : Ray) (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral triple (rayData Set.univ) τ Q x v = 0 := by
  have hzero : ∀ ε t u, hiddenFaceIntegrand triple (rayData Set.univ) τ Q x ε v t u = 0 := by
    intro ε t u
    rw [hiddenFaceIntegrand, wedgeValue, dif_neg]
    rw [CollapseSanity.degreeSum_eq_zero]
    · omega
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      rcases List.mem_append.1 hg with hg | hg
      · rcases List.mem_append.1 hg with hg | hg
        · obtain ⟨v', -, rfl⟩ := List.mem_map.1 hg; rfl
        · obtain ⟨b, -, -⟩ := List.mem_map.1 hg; exact Fin.elim0 (show Fin 0 from b)
      · obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hg
        split at hh
        · obtain rfl := Option.some.inj hh; rfl
        · exact absurd hh (by simp)
  simp only [hiddenFaceIntegral, hzero, tendsto_const_nhds.limUnder_eq, integral_zero, sub_self]

end BVBFV.TwoVertexExample

end
