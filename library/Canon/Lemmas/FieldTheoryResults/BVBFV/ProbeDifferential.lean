/-
The master equation on gauge data with test residual coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Probe.Data
import Canon.Lemmas.FieldTheoryResults.BVBFV.LeafDifferential

/-!
# The differential on test residual coordinates

With test coordinates added to those of a gauge fixing, the variable of a test form `β t` goes to
that of its derivative with the sign of its parameter.  All other residual fields are closed, so the
state on these coordinates satisfies the master equation with this derivation added.

## Main definitions

* `FieldTheoryResults.BVBFV.probeDifferential`: the linear field on the test coordinates.

## Main results

* `FieldTheoryResults.BVBFV.isBoundaryAdapted_probeData`
* `FieldTheoryResults.BVBFV.carriesDifferential_or_closed_probeData`
* `FieldTheoryResults.BVBFV.coeff_masterOperator_add_probeDifferential_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

section Forms

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {l : List (G.variables ι).Point}

/-- A homogeneous form that is equal to a zero form is zero. -/
theorem eq_zero_of_sigma_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℕ}
    {a : E [⋀^Fin p]→L[ℝ] ℝ} (h : (⟨p, a⟩ : HomForm E) = ⟨q, 0⟩) : a = 0 := by
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.mp h
  exact eq_of_heq h

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The residual field as a homogeneous form is the form of its variable. -/
theorem sigma_residualFieldForm {a : Fin l.length}
    (hb : CompositeIndex.block? (l.get a).1 = none) (x : M) :
    (⟨variableFormDegree G (l.get a).1,
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (variableFormDegree G (l.get a).1)]→L[ℝ] ℝ from
        residualFieldForm (G := G) a x)⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
      residualForm (G := G) a x := by
  simp only [residualFieldForm, dif_pos hb]
  suffices key : ∀ (b : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) {q : ℕ} (h : b.1 = q),
      (⟨q, castDegree h b.2⟩ : HomForm _) = b from key _ _
  intro b q h
  subst h
  rfl

/-- The differential of a residual field is that of the form it is equal to. -/
theorem sigma_extDeriv_residualFieldForm {a : Fin l.length}
    (hb : CompositeIndex.block? (l.get a).1 = none) {q : ℕ}
    (hq : variableFormDegree G (l.get a).1 = q)
    (f : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (hf : ∀ x, residualForm (G := G) a x = ⟨q, f x⟩) (x : M) :
    (⟨variableFormDegree G (l.get a).1 + 1,
      (show EuclideanSpace ℝ (Fin (n + 1))
          [⋀^Fin (variableFormDegree G (l.get a).1 + 1)]→L[ℝ] ℝ from
        Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) x)⟩ :
          HomForm (EuclideanSpace ℝ (Fin (n + 1)))) =
      ⟨q + 1, Manifold.extDeriv (𝓡∂ (n + 1)) f x⟩ := by
  subst hq
  have h : residualFieldForm (G := G) a = f := funext fun y =>
    eq_of_heq (Sigma.mk.inj_iff.mp ((sigma_residualFieldForm hb y).trans (hf y))).2
  rw [h]

/-- A residual field that is equal to a closed form is closed. -/
theorem extDeriv_residualFieldForm_eq_zero {a : Fin l.length}
    (hb : CompositeIndex.block? (l.get a).1 = none) {q : ℕ}
    (hq : variableFormDegree G (l.get a).1 = q)
    (f : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (hf : ∀ x, residualForm (G := G) a x = ⟨q, f x⟩)
    (hd : Manifold.extDeriv (𝓡∂ (n + 1)) f = 0) :
    Manifold.extDeriv (𝓡∂ (n + 1)) (residualFieldForm (G := G) a) = 0 := by
  funext x
  refine eq_zero_of_sigma_eq_zero (q := q + 1)
    ((sigma_extDeriv_residualFieldForm hb hq f hf x).trans ?_)
  rw [hd]
  rfl

end Forms

section Probe

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P} (c : ResidualBases gf)
  {T : Type} [Fintype T] {p : T → ℕ} (inA : T → Bool) (hp : ∀ t, p t ≤ n)
  (β : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p t)]→L[ℝ] ℝ) {ι : Type}

/-- The linear field that takes the variable of a test form to that of its derivative, with the
sign of the parameter. -/
def probeDifferential :
    GradedMap ((probeData c inA hp β).variables ι) ((probeData c inA hp β).variables ι) (-1) where
  components
    | Sum.inl (b, j, Sum.inr (t, false)) =>
      if b = !inA t then [⟨Sum.inl (b, j, Sum.inr (t, true)),
        show ℝ →ₗ[ℝ] ℝ from (((((probeData c inA hp β).variables ι).degree
          (Sum.inl (b, j, Sum.inr (t, false)))).negOnePow : ℤ) : ℝ) • LinearMap.id⟩]
      else []
    | _ => []
  degree_eq i e he := by
    rcases i with ⟨b, j, r | ⟨t, _ | _⟩⟩ | i
    · exact absurd he List.not_mem_nil
    · simp only at he
      split at he
      next hb =>
        obtain rfl := List.mem_singleton.1 he
        have := hp t
        subst hb
        show (if (!inA t) = true then 1 - (probeDegree n p inA (t, true) : ℤ)
            else (probeDegree n p inA (t, true) : ℤ) - 2) =
          (if (!inA t) = true then 1 - (probeDegree n p inA (t, false) : ℤ)
            else (probeDegree n p inA (t, false) : ℤ) - 2) + -1
        cases h : inA t <;> simp [probeDegree, h] <;> omega
      next => exact absurd he List.not_mem_nil
    · exact absurd he List.not_mem_nil
    · exact absurd he List.not_mem_nil

/-- The variable of a test coordinate on its live side has the degree of its form. -/
theorem variableFormDegree_probeData (j : ι) (te : T × Bool) :
    variableFormDegree (probeData c inA hp β)
      (Sum.inl (!inA te.1, j, Sum.inr te) : CompositeIndex ι (probeData c inA hp β).Res) =
        p te.1 + te.2.toNat := by
  have := hp te.1
  have := te.2.toNat_le
  cases h : inA te.1 <;>
    simp only [variableFormDegree, probeData, probeDegree, Sum.elim_inr, h, cond_true, cond_false,
      Bool.not_true, Bool.not_false]
  omega

variable {inA} {hp} {β}

/-- The form of a variable of a test coordinate on its live side. -/
theorem residualForm_probeData_live {l : List ((probeData c inA hp β).variables ι).Point}
    {a : Fin l.length} {j : ι} {te : T × Bool} {v : ℝ}
    (hl : l.get a = ⟨Sum.inl (!inA te.1, j, Sum.inr te), v⟩) (x : P.M) :
    residualForm (G := probeData c inA hp β) a x = ⟨p te.1 + te.2.toNat, v •
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p te.1 + te.2.toNat)]→L[ℝ] ℝ from
        probeForm β te x)⟩ := by
  unfold residualForm
  rw [hl]
  cases h : inA te.1
  · exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (⟨f.1, v • f.2⟩ : HomForm _)) (probeChi_apply (inA := inA) (β := β) h x)
  · exact congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
      (⟨f.1, v • f.2⟩ : HomForm _)) (probeChiDual_apply (inA := inA) (hp := hp) (β := β) h x)

/-- **Every residual variable is closed or goes to one that carries the differential of its
field.** -/
theorem carriesDifferential_or_closed_probeData
    (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
    (l : List ((probeData c inA hp β).variables ι).Point) (a : Fin l.length) :
    (∃ z, (probeDifferential c inA hp β).apply (l.get a) = [z] ∧ CarriesDifferential a z) ∨
      ((probeDifferential c inA hp β).apply (l.get a) = [] ∧
        (CompositeIndex.block? (l.get a).1 = none →
          Manifold.extDeriv (𝓡∂ (n + 1))
            (residualFieldForm (G := probeData c inA hp β) a) = 0)) := by
  obtain ⟨x₀, hl⟩ : ∃ x₀, l.get a = x₀ := ⟨_, rfl⟩
  rcases x₀ with ⟨⟨b, j, r | ⟨t, e⟩⟩ | s, v⟩
  · refine Or.inr ⟨by rw [hl]; rfl, fun _ => ?_⟩
    have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
    cases b
    · refine extDeriv_residualFieldForm_eq_zero hb (q := n + 1 - c.gaugeData.deg r)
        (by rw [hl]; rfl) (fun x => (show ℝ from v) • c.gaugeData.chiDual r x) (fun x => ?_)
        ((Manifold.extDeriv_smul (show ℝ from v) _).trans ?_)
      · unfold residualForm
        rw [hl]
        rfl
      · rw [show Manifold.extDeriv (𝓡∂ (n + 1)) (c.gaugeData.chiDual r) = 0 from
          LinearMap.mem_ker.mp (gf.repB _ (c.basisB r.1 r.2)).2, smul_zero]
    · refine extDeriv_residualFieldForm_eq_zero hb (q := c.gaugeData.deg r)
        (by rw [hl]; rfl) (fun x => (show ℝ from v) • c.gaugeData.chi r x) (fun x => ?_)
        ((Manifold.extDeriv_smul (show ℝ from v) _).trans ?_)
      · unfold residualForm
        rw [hl]
        rfl
      · rw [show Manifold.extDeriv (𝓡∂ (n + 1)) (c.gaugeData.chi r) = 0 from
          LinearMap.mem_ker.mp (gf.repA _ (c.basisA r.1 r.2)).2, smul_zero]
  · have hb : CompositeIndex.block? (l.get a).1 = none := by rw [hl]; rfl
    by_cases hbA : b = !inA t
    · subst hbA
      have hdeg : variableFormDegree (probeData c inA hp β) (l.get a).1 = p t + e.toNat := by
        rw [hl]
        exact variableFormDegree_probeData c inA hp β j (t, e)
      have hform := residualForm_probeData_live c (te := (t, e)) hl
      cases e
      · have hd := sigma_extDeriv_residualFieldForm hb hdeg
          (fun x => (show ℝ from v) • probeForm β (t, false) x) hform
        refine Or.inl ⟨⟨Sum.inl (!inA t, j, Sum.inr (t, true)),
          ((((((probeData c inA hp β).variables ι).degree
            (Sum.inl (!inA t, j, Sum.inr (t, false)))).negOnePow : ℤ) : ℝ) *
              (show ℝ from v) : ℝ)⟩, ?_,
          ⟨!inA t, j, Sum.inr (t, false), Sum.inr (t, true), by rw [hl], rfl⟩, ?_, ?_, fun x => ?_⟩
        · rw [hl]
          simp only [GradedMap.apply, probeDifferential, if_true]
          rfl
        · rw [hdeg]
          exact variableFormDegree_probeData c inA hp β j (t, true)
        · rw [hl]
          exact (probeDifferential c inA hp β).degree_eq (Sum.inl (!inA t, j, Sum.inr (t, false))) _
            (by simp only [probeDifferential, if_true]; exact List.mem_singleton.2 rfl)
        · refine (residualForm_probeData_live c (te := (t, true)) (a := 0) rfl x).trans ?_
          refine Eq.trans ?_ (congrArg (fun f : HomForm (EuclideanSpace ℝ (Fin (n + 1))) =>
            (⟨f.1, ((((((probeData c inA hp β).variables ι).degree (l.get a).1).negOnePow : ℤ))
              : ℝ) • f.2⟩ : HomForm _)) (hd x)).symm
          have he : Manifold.extDeriv (𝓡∂ (n + 1))
              (fun y => (show ℝ from v) • probeForm β (t, false) y) =
                (show ℝ from v) • Manifold.extDeriv (𝓡∂ (n + 1)) (β t) :=
            Manifold.extDeriv_smul (show ℝ from v) (β t)
          rw [hl, he, mul_smul]
          rfl
      · refine Or.inr ⟨by rw [hl]; rfl, fun _ => ?_⟩
        refine extDeriv_residualFieldForm_eq_zero hb hdeg
          (fun x => (show ℝ from v) • probeForm β (t, true) x) hform
          ((Manifold.extDeriv_smul (show ℝ from v) _).trans ?_)
        rw [extDeriv_probeForm_true hβ t, smul_zero]
    · refine Or.inr ⟨?_, fun _ => ?_⟩
      · rw [hl]
        cases e
        · simp only [GradedMap.apply, probeDifferential, if_neg hbA, List.map_nil]
        · rfl
      have h0 : residualFieldForm (G := probeData c inA hp β) a = 0 := funext fun x => by
        refine eq_zero_of_sigma_eq_zero
          (q := (residualForm (G := probeData c inA hp β) a x).1) ?_
        refine (sigma_residualFieldForm hb x).trans (Sigma.ext rfl (heq_of_eq ?_))
        unfold residualForm
        revert hl
        rcases l.get a with ⟨⟨b', j', r'⟩ | s', v'⟩ <;> intro hl <;> cases hl
        obtain rfl : b = inA t := by cases b <;> cases h : inA t <;> simp_all
        cases h : inA t
        · show (show ℝ from v) • probeChiDual inA hp β (t, e) x = 0
          rw [probeChiDual_eq_zero h]
          exact smul_zero _
        · show (show ℝ from v) • probeChi inA β (t, e) x = 0
          rw [probeChi_eq_zero h]
          exact smul_zero _
      have h1 : residualFieldForm (G := probeData c inA hp β) a =
          (0 : ℝ) • residualFieldForm (G := probeData c inA hp β) a := by
        rw [h0, smul_zero]
      rw [h1]
      exact (Manifold.extDeriv_smul (0 : ℝ) _).trans (zero_smul ℝ _)
  · exact Or.inr ⟨by rw [hl]; rfl, fun h => absurd (hl ▸ h) (Option.some_ne_none _)⟩

variable (hβ : ∀ t, Manifold.IsSmoothForm (𝓡∂ (n + 1)) (β t))
  (hβ0 : ∀ t, ∀ y ∉ (bif inA t then P.aPart else P.bPart),
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (β t) y = 0)

include hβ hβ0 in
/-- The forms with test coordinates vanish on their parts of the boundary. -/
theorem isBoundaryAdapted_probeData : IsBoundaryAdapted P (probeData c inA hp β) where
  eta_fst z hz x hx u w := gf.isPropagator.2.1 z hz x hx u w
  eta_snd z hz x hx u w := gf.isPropagator.2.2.1 z hz x hx u w
  chi_eq_zero r z hz v := DFunLike.congr_fun (pullback_chi_probeData c hβ hβ0 r z hz) v
  chiDual_eq_zero r z hz v := DFunLike.congr_fun (pullback_chiDual_probeData c hβ hβ0 r z hz) v

include hβ hβ0 in
/-- **The master equation with test coordinates.** -/
theorem coeff_masterOperator_add_probeDifferential_eq_zero [Fintype ι] [DecidableEq ι]
    {V : Interaction n P.M ι} (hcme : V.SatisfiesCME) (hV : V.IsUnimodular)
    (hhidden : HiddenFacesVanish V c.gaugeData) (K : ℕ)
    (l : List ((probeData c inA hp β).variables ι).Point) :
    PowerSeries.coeff K (masterOperator V (probeData c inA hp β) P.boundaryOrientation
        (feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation) l +
      constantCoefficient ((-1) ^ (n + 1) * Complex.I) 1 *
        derivation (probeDifferential c inA hp β)
          (feynmanState V (probeData c inA hp β) P.orientation P.boundaryOrientation) l) = 0 :=
  coeff_masterOperator_add_leafDerivation_eq_zero (isStokesGaugeData_probeData c hβ)
    (isBoundaryAdapted_probeData c hβ hβ0) hcme hV
    ((hiddenFacesVanish_probeData_iff c V).mpr hhidden)
    _ (carriesDifferential_or_closed_probeData c hβ) K l

end Probe

end FieldTheoryResults.BVBFV
