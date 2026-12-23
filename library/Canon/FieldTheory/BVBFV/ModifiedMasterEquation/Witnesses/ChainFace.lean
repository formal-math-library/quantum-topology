/-
Three vertices in a chain collapsing on the half line.
-/
import Canon.FieldTheory.BVBFV.Collapse.Sanity
import Canon.FieldTheory.BVBFV.ModifiedMasterEquation

/-!
# A face of three vertices that survives

The monomials `A⁰`, `B₀ A¹ A²` and `B₁ A² dx` on the half line, with a propagator of the scale of
the inverse distance from the point `1`: where the three collapse at `1` in a chain the middle of
the coordinates is left between the other two and the face is one.  The two external fields are the
same odd field, so the two graphs that place them on the last two vertices cancel in the total of
the word, and each has a face.

This file contains examples and lemmas only.
-/

noncomputable section

namespace BVBFV.ChainExample

open scoped Manifold ContDiff
open MeasureTheory CollapseSanity

/-- The fields of `A⁰`, `B₀ A¹ A²` and `B₁ A² dx`. -/
def chainFields : (t : Fin 3) → Fin ((![1, 3, 2] : Fin 3 → ℕ) t) → Fin 3 ⊕ Fin 3
  | ⟨0, _⟩ => ![Sum.inl 0]
  | ⟨1, _⟩ => ![Sum.inr 0, Sum.inl 1, Sum.inl 2]
  | ⟨2, _⟩ => ![Sum.inr 1, Sum.inl 2]

/-- The coefficients `1`, `1` and `dx`. -/
def chainCoeff : (t : Fin 3) → (x : Ray) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin ((![0, 0, 1] : Fin 3 → ℕ) t)]→L[ℝ] ℝ
  | ⟨0, _⟩ => constantForm 1
  | ⟨1, _⟩ => constantForm 1
  | ⟨2, _⟩ => lineForm

/-- The interaction of the three monomials. -/
@[reducible] def chain : Interaction 0 Ray (Fin 3) where
  Monomial := Fin 3
  fintypeMonomial := inferInstance
  arity := ![1, 3, 2]
  field := chainFields
  coeffDegree := ![0, 0, 1]
  coeff := chainCoeff
  degree_eq t := by revert t; decide
  isSmooth t := by
    fin_cases t
    · exact isSmoothForm_constantForm 1
    · exact isSmoothForm_constantForm 1
    · exact isSmoothForm_lineForm
  closed t := by
    fin_cases t
    · exact extDeriv_constantForm 1
    · exact extDeriv_constantForm 1
    · exact extDeriv_lineForm

/-- From the point `1` the inverse distance, elsewhere one if the second point lies strictly
between `1` and the first one. -/
@[reducible] def scaledData : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := Set.univ
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if p.1.1 0 = 1 then |p.2.1 0 - 1|⁻¹
      else if 1 < p.2.1 0 ∧ p.2.1 0 < p.1.1 0 then 1 else 0)

/-- The word of the two external fields. -/
abbrev external : List (Fin 3 ⊕ Fin 3) := [Sum.inl 2, Sum.inl 2]

/-- A choice of monomials for three vertices. -/
abbrev Choice : Type := Fin (1 + 2) → Fin 3

/-- The insertions of three vertices. -/
abbrev Insertion (τ : Choice) : Type :=
  HalfEdge chain scaledData τ ([] : List (scaledData.variables (Fin 3)).Point)

/-- The partner of an insertion: the one with the conjugate field. -/
def partner (τ : Choice) (h : Insertion τ) : Option (Insertion τ) :=
  (insertionList chain scaledData τ []).find? fun h' => h'.field = h.field.swap

/-- Where the external fields stand in the word. -/
def place (τ : Choice) (h : {h // partner τ h = none}) : Fin external.length :=
  if τ (collapseVertex chain scaledData h.1) = (1 : Fin 3) then ⟨0, Nat.two_pos⟩
  else ⟨1, Nat.one_lt_two⟩

/-- The three monomials in their order. -/
abbrev ordered : Choice := ![(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)]

/-- The orders of three different monomials. -/
theorem injective_cases : ∀ τ : Choice, Function.Injective τ → τ = ordered ∨ τ = ![1, 0, 2] ∨
    τ = ![2, 0, 1] ∨ τ = ![2, 1, 0] ∨ τ = ![0, 2, 1] ∨ τ = ![1, 2, 0] := by
  decide +kernel

theorem partner_data (τ : Choice) (hτ : Function.Injective τ) :
    (∀ h h', partner τ h = some h' → partner τ h' = some h ∧ h'.field = h.field.swap ∧
      h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 2))) ≠
        h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 2)))) ∧
    (∀ h h' g : Insertion τ, partner τ h = some g → h'.field = h.field.swap → h' = g) ∧
    (∀ h : Insertion τ, h.field = Sum.inl 2 → partner τ h = none) := by
  rcases injective_cases τ hτ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ordered_data : internalEdgeCount chain scaledData ordered [] (partner ordered) = 2 ∧
    Function.Bijective (place ordered) ∧ ∀ h, external.get (place ordered h) = h.1.field :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The places of the two external fields: as in the word or exchanged. -/
theorem place_cases : ∀ σ : {h // partner ordered h = none} → Fin external.length,
    Function.Bijective σ → σ = place ordered ∨ σ = Fin.rev ∘ place ordered := by
  decide +kernel

/-- Exchanging the two fields changes the sign of their order. -/
theorem sign_exchange :
    sortingSign (actionOrder chain scaledData ordered []
      (collapsedRank chain scaledData ordered [] (partner ordered) fun h =>
        if hh : partner ordered h = none then (Fin.rev (place ordered ⟨h, hh⟩)).1 else 0)) =
    -sortingSign (actionOrder chain scaledData ordered []
      (collapsedRank chain scaledData ordered [] (partner ordered) fun h =>
        if hh : partner ordered h = none then (place ordered ⟨h, hh⟩).1 else 0)) := by
  decide +kernel

/-- The monomial of each partner of an internal field. -/
theorem monomial_of_field : ∀ (t : Fin 3) (p : Fin ((![1, 3, 2] : Fin 3 → ℕ) t)),
    (chainFields t p = Sum.inr 0 → t = 1) ∧ (chainFields t p = Sum.inl 0 → t = 0) ∧
      (chainFields t p = Sum.inr 1 → t = 2) ∧ (chainFields t p = Sum.inl 1 → t = 1) := by
  decide +kernel

theorem isJoining_partner {τ : Choice} (hτ : Function.Injective τ) :
    IsJoining chain scaledData τ [] (partner τ) := by
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := (partner_data τ hτ).1 h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- A collapse leaving the two external fields takes each monomial once, joined in a chain. -/
theorem eq_partner (τ : Choice) (Q : Insertion τ → Option (Insertion τ))
    (hQ : IsJoining chain scaledData τ [] Q)
    (σ : {h // Q h = none} → Fin external.length)
    (hσ : Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field) :
    Function.Injective τ ∧ Q = partner τ := by
  have hext : ∀ h, Q h = none → h.field = Sum.inl 2 := fun h e => by
    have := hσ.2 ⟨h, e⟩
    rw [← this]
    generalize σ ⟨h, e⟩ = a
    revert a
    decide
  have hswap : ∀ h h' : Insertion τ, Q h = some h' → h'.field = h.field.swap := by
    intro h h' e
    obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ h h' e <;> rw [h1, h2] <;> rfl
  have hτ : Function.Injective τ := by
    by_contra hno
    have hkey : ∀ τ : Choice, ¬ Function.Injective τ →
        (∃ v, τ v = 0 ∧ ∀ v', τ v' ≠ 1) ∨ (∃ v, τ v = 1 ∧ ∀ v', τ v' ≠ 0) ∨
          (∃ v, τ v = 1 ∧ ∀ v', τ v' ≠ 2) ∨ (∃ v, τ v = 2 ∧ ∀ v', τ v' ≠ 1) := by
      decide +kernel
    have hget : ∀ (t : Fin 3) (c : Fin 3 ⊕ Fin 3) (v : Fin (1 + 2)), τ v = t →
        (∃ p, chainFields t p = c) → ∃ h : Insertion τ, h.field = c := by
      rintro t c v rfl ⟨p, hp⟩
      exact ⟨Sum.inl ⟨v, p⟩, hp⟩
    have alone : ∀ (c : Fin 3 ⊕ Fin 3) (t : Fin 3), c ≠ Sum.inl 2 →
        (∀ t' p, chainFields t' p = c.swap → t' = t) → (∀ v, τ v ≠ t) →
          (∃ h : Insertion τ, h.field = c) → False := by
      rintro c t h2 honly hmissing ⟨h, hh⟩
      match e : Q h with
      | none => exact h2 (hh.symm.trans (hext h e))
      | some (Sum.inl ⟨v', p⟩) =>
          refine hmissing v' (honly _ p ?_)
          rw [← hh]
          exact hswap h _ e
      | some (Sum.inr ⟨b, _⟩) => exact Fin.elim0 (show Fin 0 from b)
    rcases hkey τ hno with ⟨v, hv, hm⟩ | ⟨v, hv, hm⟩ | ⟨v, hv, hm⟩ | ⟨v, hv, hm⟩
    · exact alone (Sum.inl 0) 1 (by decide) (fun t p => (monomial_of_field t p).1) hm
        (hget 0 _ v hv ⟨⟨0, by decide⟩, rfl⟩)
    · exact alone (Sum.inr 0) 0 (by decide) (fun t p => (monomial_of_field t p).2.1) hm
        (hget 1 _ v hv ⟨⟨0, by decide⟩, rfl⟩)
    · exact alone (Sum.inl 1) 2 (by decide) (fun t p => (monomial_of_field t p).2.2.1)
        hm (hget 1 _ v hv ⟨⟨1, by decide⟩, rfl⟩)
    · exact alone (Sum.inr 1) 1 (by decide) (fun t p => (monomial_of_field t p).2.2.2)
        hm (hget 2 _ v hv ⟨⟨0, by decide⟩, rfl⟩)
  refine ⟨hτ, funext fun h => ?_⟩
  obtain ⟨-, hinj, hfree⟩ := partner_data τ hτ
  cases e : Q h with
  | none => exact (hfree h (hext h e)).symm
  | some h' =>
      cases hf : partner τ h with
      | none =>
          have := List.find?_eq_none.1 hf h' (CollapseSanity.mem_insertionList _ _ _ _ h')
          simp [hswap h h' e] at this
      | some g => rw [hinj h h' g hf (hswap h h' e)]

/-- The relative coordinates of three points. -/
theorem relative_apply (ε : ℝ) (u : ConfigurationVector 0 1 1) (v : Fin (1 + 2)) :
    interiorRelative ε u v 0 = if v = 0 then 0 else if v = 1 then ε else u.1 0 0 := by
  fin_cases v <;> simp [interiorRelative] <;> rfl

/-- The coordinates of the collapsing points. -/
theorem points_coord {ε t : ℝ} (hε : |t * ε| < 1) (u : ConfigurationVector 0 1 1)
    (hu : |t * u.1 0 0| < 1) (v : Fin (1 + 2)) :
    (interiorPoints onePoint ε t (0, u) v).1 0 =
      1 + t * (if v = 0 then 0 else if v = 1 then ε else u.1 0 0) := by
  have hp : interiorPoints onePoint ε t (0, u) v =
      (𝓡∂ (0 + 1)).symm (onePoint.1 + 0 + t • interiorRelative ε u v) := by
    simp [interiorPoints, extChartAt, chartAt_self_eq]
  rw [hp, symm_apply_zero]
  · simp [relative_apply, onePoint]
  · simp only [PiLp.add_apply, PiLp.smul_apply, relative_apply, smul_eq_mul]
    have h1 : onePoint.1 0 = 1 := rfl
    have h0 : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := rfl
    rw [h1, h0]
    split_ifs
    · simp
    · linarith [abs_lt.1 hε]
    · linarith [abs_lt.1 hu]

/-- Only the third point moves with the coordinate of the fibre. -/
def slope (v : Fin (1 + 2)) : ConfigurationVector 0 1 1 →L[ℝ] EuclideanSpace ℝ (Fin (0 + 1)) :=
  if v = 2 then (ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _) else 0

/-- The differentials of the collapsing points. -/
theorem mfderiv_points (ε t : ℝ) (hε : |t * ε| < 1) (u : ConfigurationVector 0 1 1)
    (hu : |t * u.1 0 0| < 1) (v : Fin (1 + 2)) :
    (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
        (fun z => interiorPoints onePoint ε t z v) (0, u)) =
      ContinuousLinearMap.fst ℝ _ _ +
        t • (slope v).comp (ContinuousLinearMap.snd ℝ _ _) := by
  set L : (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (0 + 1)) := ContinuousLinearMap.fst ℝ _ _ +
        t • (slope v).comp (ContinuousLinearMap.snd ℝ _ _) with hL
  set c := onePoint.1 + t • interiorRelative ε u v - t • slope v u with hc
  have hrel : ∀ u' : ConfigurationVector 0 1 1,
      interiorRelative ε u' v = interiorRelative ε u v + slope v (u' - u) := by
    intro u'
    refine PiLp.ext fun i => ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    simp only [PiLp.add_apply, relative_apply]
    fin_cases v <;> simp [slope]
  have hf : (fun z => interiorPoints onePoint ε t z v) =
      fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1 =>
        (𝓡∂ (0 + 1)).symm (c + L z) := by
    funext z
    rw [show interiorPoints onePoint ε t z v =
        (𝓡∂ (0 + 1)).symm (onePoint.1 + z.1 + t • interiorRelative ε z.2 v) by
      simp [interiorPoints, extChartAt, chartAt_self_eq], hrel z.2, hc, hL]
    congr 1
    simp [map_sub, smul_add, smul_sub]
    abel
  have h0c : 0 < (c + L ((0 : EuclideanSpace ℝ (Fin (0 + 1))), u)) 0 := by
    have : c + L ((0 : EuclideanSpace ℝ (Fin (0 + 1))), u) =
        onePoint.1 + t • interiorRelative ε u v := by simp [hc, hL]
    rw [this]
    simp only [PiLp.add_apply, PiLp.smul_apply, relative_apply, smul_eq_mul]
    have h1 : onePoint.1 0 = 1 := rfl
    rw [h1]
    split_ifs
    · simp
    · linarith [abs_lt.1 hε]
    · linarith [abs_lt.1 hu]
  have hw : ∀ᶠ z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1 in nhds (0, u),
      ((𝓡∂ (0 + 1)).symm (c + L z)).1 = c + L z := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1 =>
        (c + L z) 0 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds h0c] with z hz
    exact symm_apply_zero (le_of_lt hz)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1 =>
      ((𝓡∂ (0 + 1)).symm (c + L z)).1) L (0, u) :=
    (L.hasFDerivAt.const_add c).congr_of_eventuallyEq hw
  have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1)
      (𝓡∂ (0 + 1)) (fun z => interiorPoints onePoint ε t z v) (0, u) := by
    rw [hf, mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (0 + 1)).continuous_symm.comp (continuous_const.add L.continuous)).continuousAt,
      ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv, hf]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

/-- A vertex that does not move with the fibre kills the form on it. -/
theorem lineForm_still (ε t : ℝ) (hε : |t * ε| < 1) (u : ConfigurationVector 0 1 1)
    (hu : |t * u.1 0 0| < 1) (v : Fin (1 + 2)) (hv : v ≠ 2) (a : ConfigurationVector 0 1 1) :
    (((show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z v) (0, u))
        ((0 : EuclideanSpace ℝ (Fin (0 + 1))), a)) 0) = 0 := by
  rw [mfderiv_points ε t hε u hu v]
  simp [slope, hv]

/-- The integrand near scale zero: one for the ordered chain with the last point between. -/
theorem integrand_limit (τ : Choice) (hτ : Function.Injective τ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (u : ConfigurationVector 0 1 1) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t => hiddenFaceIntegrand chain
        scaledData τ (partner τ) onePoint ε (![] : Fin 0 → _) t u) =
      if τ = ordered ∧ 0 < u.1 0 0 ∧ u.1 0 0 < ε then 1 else 0 := by
  refine limUnder_eq_of_eventually_eq ?_
  have hpos : (0 : ℝ) < 1 / (2 * (|u.1 0 0| + 1)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
    Ioo_mem_nhdsGT hpos] with t ht ht'
  have habs : |t * ε| < 1 := by
    rcases hε with rfl | rfl <;> (simp [abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hu : |t * u.1 0 0| < 1 := by
    rw [abs_mul, abs_of_pos ht.1]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|u.1 0 0| + 1))).1 ht'.2
    nlinarith [abs_nonneg (u.1 0 0), ht.1]
  have hc := points_coord habs u hu
  unfold hiddenFaceIntegrand
  rcases injective_cases τ hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl,
      wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    show (1 : ℝ) * ((1 : ℝ) *
      (((show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
            EuclideanSpace ℝ (Fin (0 + 1)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
            (fun z => interiorPoints onePoint ε t z 2) (0, u))
          ((0 : EuclideanSpace ℝ (Fin (0 + 1))),
            (Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)),
              (0 : Fin 1 → EuclideanSpace ℝ (Fin 0))))) 0 *
        ((if (interiorPoints onePoint ε t (0, u) 0).1 0 = 1
            then |(interiorPoints onePoint ε t (0, u) 1).1 0 - 1|⁻¹
            else if 1 < (interiorPoints onePoint ε t (0, u) 1).1 0 ∧
              (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
              then 1 else 0) *
          ((if (interiorPoints onePoint ε t (0, u) 1).1 0 = 1
              then |(interiorPoints onePoint ε t (0, u) 2).1 0 - 1|⁻¹
              else if 1 < (interiorPoints onePoint ε t (0, u) 2).1 0 ∧
                (interiorPoints onePoint ε t (0, u) 2).1 0 <
                  (interiorPoints onePoint ε t (0, u) 1).1 0
                then 1 else 0) * 1)))) = _
    rw [mfderiv_points ε t habs u hu 2, hc, hc, hc]
    have hsl : slope 2 (Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)),
        (0 : Fin 1 → EuclideanSpace ℝ (Fin 0))) 0 = 1 := by simp [slope]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hsl]
    have hne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
    have h1 : (1 : Fin (1 + 2)) ≠ 0 := by decide
    have h20 : (2 : Fin (1 + 2)) ≠ 0 := by decide
    have h21 : (2 : Fin (1 + 2)) ≠ 1 := by decide
    have hiff : (1 < 1 + t * u.1 0 0 ∧ 1 + t * u.1 0 0 < 1 + t * ε) ↔
        (0 < u.1 0 0 ∧ u.1 0 0 < ε) := by
      simp [ht.1, mul_lt_mul_iff_right₀ ht.1]
    simp only [if_neg h1, if_neg h20, if_neg h21, if_true, mul_zero, add_zero, hne, ht.1.ne',
      true_and, hiff, add_sub_cancel_left, abs_mul, abs_of_pos ht.1, if_false,
      add_eq_left, mul_eq_zero, or_self]
    rcases hε with rfl | rfl <;> norm_num <;> field_simp [ht.1.ne']
  · erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl,
      wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    refine Eq.trans ?_ (Eq.symm (if_neg (by simp [ordered, funext_iff, Fin.forall_fin_succ])))
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
      (mul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _))))
    show (if (interiorPoints onePoint ε t (0, u) 1).1 0 = 1
        then |(interiorPoints onePoint ε t (0, u) 0).1 0 - 1|⁻¹
        else if 1 < (interiorPoints onePoint ε t (0, u) 0).1 0 ∧
          (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 1 else 0) = (0 : ℝ)
    rw [hc, hc]
    have h1 : (1 : Fin (1 + 2)) ≠ 0 := by decide
    rcases hε with rfl | rfl <;> simp [h1, ht.1.ne']
  · erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl]
    rw [if_neg (by simp [ordered, funext_iff, Fin.forall_fin_succ])]
    exact mul_eq_zero_of_left (lineForm_still ε t habs u hu 0 (by decide) _) _
  · erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl]
    rw [if_neg (by simp [ordered, funext_iff, Fin.forall_fin_succ])]
    exact mul_eq_zero_of_left (lineForm_still ε t habs u hu 0 (by decide) _) _
  · erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl]
    rw [if_neg (by simp [ordered, funext_iff, Fin.forall_fin_succ])]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (lineForm_still ε t habs u hu 1 (by decide) _) _)
  · erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl]
    rw [if_neg (by simp [ordered, funext_iff, Fin.forall_fin_succ])]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (lineForm_still ε t habs u hu 1 (by decide) _) _)

/-- The open unit interval of the fibre. -/
def middle : Set (ConfigurationVector 0 1 1) := {u | 0 < u.1 0 0 ∧ u.1 0 0 < 1}

/-- The middle has length one. -/
theorem volume_middle : (volume : Measure (ConfigurationVector 0 1 1)).real middle = 1 := by
  have hdot : (volume : Measure Dot) Set.univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    simp [volume_pi]
  have hm : middle = ((fun a : Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)) => a 0 0) ⁻¹' Set.Ioo 0 1) ×ˢ
      (Set.univ : Set (Fin 1 → Dot)) := by
    ext u
    simp [middle]
  have hI : (volume : Measure (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))))
      ((fun a => a 0 0) ⁻¹' Set.Ioo 0 1) = 1 := by
    have hp := ((volume_preserving_funUnique (Fin 1) ℝ).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).comp
        (volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin 1))))).measure_preimage
      (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo.nullMeasurableSet
    refine Eq.trans hp ?_
    simp
  rw [hm, Measure.real, Measure.volume_eq_prod, Measure.prod_prod, hI]
  simp [volume_pi, Measure.pi_univ, hdot]

/-- The ordered chain has the face one, every other order none. -/
theorem hiddenFaceIntegral_chain (τ : Choice) (hτ : Function.Injective τ) :
    hiddenFaceIntegral chain scaledData τ (partner τ) onePoint (![] : Fin 0 → _) =
      if τ = ordered then 1 else 0 := by
  unfold hiddenFaceIntegral
  simp only [integrand_limit τ hτ (Or.inl rfl), integrand_limit τ hτ (Or.inr rfl)]
  by_cases h : τ = ordered
  · have hneg : ∀ u : ConfigurationVector 0 1 1, ¬ (τ = ordered ∧ 0 < u.1 0 0 ∧ u.1 0 0 < -1) :=
      fun u hu => by linarith [hu.2.1, hu.2.2]
    simp only [hneg, if_false, integral_zero, sub_zero, if_pos h]
    have hsub : middle ⊆ interiorDomain (n := 0) (j := 1) 1 := by
      intro u hu a b hab
      have e := congrArg (fun e : EuclideanSpace ℝ (Fin (0 + 1)) => e 0) hab
      simp only [relative_apply] at e
      obtain ⟨h1, h2⟩ := hu
      fin_cases a <;> fin_cases b <;> simp_all <;> linarith
    have hms : MeasurableSet middle := by
      have hc : Continuous fun u : ConfigurationVector 0 1 1 => u.1 0 0 := by fun_prop
      exact ((isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)).measurableSet
    have : (fun u : ConfigurationVector 0 1 1 =>
        if τ = ordered ∧ 0 < u.1 0 0 ∧ u.1 0 0 < 1 then (1 : ℝ) else 0) =
          middle.indicator fun _ => 1 := by
      funext u
      by_cases hu : 0 < u.1 0 0 ∧ u.1 0 0 < 1
      · rw [if_pos ⟨h, hu⟩, Set.indicator_of_mem (show u ∈ middle from hu)]
      · rw [if_neg fun e => hu e.2, Set.indicator_of_notMem (show u ∉ middle from hu)]
    rw [this, setIntegral_indicator hms, setIntegral_const, Set.inter_eq_right.2 hsub,
      volume_middle]
    simp
  · simp [h]

/-- Only the ordered chain has a face. -/
theorem hiddenFaceIntegral_eq_zero {τ : Choice} {Q : Insertion τ → Option (Insertion τ)}
    (σ : {h // Q h = none} → Fin external.length) (hQ : IsJoining chain scaledData τ [] Q)
    (hσ : Function.Bijective σ ∧ ∀ h, external.get (σ h) = h.1.field) (hτ : τ ≠ ordered) :
    hiddenFaceIntegral chain scaledData τ Q onePoint (![] : Fin 0 → _) = 0 := by
  obtain ⟨hi, rfl⟩ := eq_partner τ Q hQ σ hσ
  rw [hiddenFaceIntegral_chain τ hi, if_neg hτ]

/-- The edges of the chain, from the first vertex to the second and from that to the third. -/
abbrev edges : Fin (1 + 2) → Fin (1 + 2) → ℕ :=
  fun u u' => if u.1 + 1 = u'.1 then 1 else 0

/-- **The face of the chain survives.** -/
theorem collapsedGraphTotal_chain :
    collapsedGraphTotal chain scaledData 1 edges external ![1, 2] onePoint
      (![] : Fin 0 → _) ≠ 0 := by
  classical
  have hinj : Function.Injective ordered := by decide
  have hedges : ∀ u u', (Finset.univ.filter fun h => collapseVertex chain scaledData h = u ∧
      h.field.isLeft ∧ (partner ordered h).map (collapseVertex chain scaledData) = some u').card =
        edges u u' := by decide +kernel
  have hplace : ∀ h, ((![1, 2] : Fin external.length → Fin (1 + 2)) (place ordered h)) =
      collapseVertex chain scaledData h.1 := by decide +kernel
  rw [collapsedGraphTotal, Finset.sum_eq_single ordered]
  rotate_left
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · rw [hiddenFaceIntegral_eq_zero σ (Finset.mem_filter.1 hQ).2.1 ⟨hσ.1, hσ.2.1⟩ hτ, mul_zero]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (partner ordered)]
  rotate_left
  · exact fun Q hQ hne => Finset.sum_eq_zero fun σ _ => if_neg fun hσ =>
      hne (eq_partner ordered Q (Finset.mem_filter.1 hQ).2.1 σ ⟨hσ.1, hσ.2.1⟩).2
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_partner hinj, hedges⟩) h
  rw [Finset.sum_eq_single (place ordered)]
  rotate_left
  · refine fun σ _ hne => if_neg fun hσ => hne (funext fun h => ?_)
    exact (show Function.Injective (![1, 2] : Fin external.length → Fin (1 + 2)) by decide)
      ((hσ.2.2 h).trans (hplace h).symm)
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [if_pos ⟨ordered_data.2.1, ordered_data.2.2, hplace⟩]
  rw [hiddenFaceIntegral_chain _ hinj, if_pos rfl, mul_one]
  exact Int.cast_ne_zero.2 (Units.ne_zero _)

/-- **The two graphs of the chain cancel in the total of their word.** -/
theorem hiddenFaceTotal_chain :
    hiddenFaceTotal chain scaledData 1 external onePoint (![] : Fin 0 → _) = 0 := by
  classical
  have hinj : Function.Injective ordered := by decide
  have hother : Function.Bijective (Fin.rev ∘ place ordered) ∧
      ∀ h, external.get ((Fin.rev ∘ place ordered) h) = h.1.field :=
    ⟨by decide +kernel, by decide +kernel⟩
  rw [hiddenFaceTotal, Finset.sum_eq_single ordered]
  rotate_left
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · rw [hiddenFaceIntegral_eq_zero σ (Finset.mem_filter.1 hQ).2.1 hσ hτ]
      simp [hbarMonomial]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (partner ordered)]
  rotate_left
  · exact fun Q hQ hne => Finset.sum_eq_zero fun σ _ => if_neg fun hσ =>
      hne (eq_partner ordered Q (Finset.mem_filter.1 hQ).2.1 σ hσ).2
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_partner hinj,
      Or.inl le_rfl⟩) h
  rw [← Finset.sum_subset (Finset.subset_univ
      ({place ordered, Fin.rev ∘ place ordered} : Finset _))
    fun σ _ hne => if_neg fun hσ => hne (by simpa using place_cases σ hσ.1),
    Finset.sum_pair (by decide +kernel), if_pos ordered_data.2, if_pos hother]
  simp only [Function.comp_apply, sign_exchange, hbarMonomial, ← add_mul, ← map_add,
    Units.val_neg, Int.cast_neg]
  simp [mul_neg, neg_mul]

end BVBFV.ChainExample

end
