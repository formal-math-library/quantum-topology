import Canon.Bridge.Proofs.Diagram.OrientedCode
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PresentsIso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Other.Proofs.Knot.Diagram.Drawing
import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode

/-!
# Diagrams of links of period `2π` and of period one

A parametrized link of period `2π` has a plane diagram exactly when its form of period one is in
general position (`Diagram.exists_isProjectionOf_iff_isGeneric`), an oriented code is then read
off the plane diagram exactly when its translation `Diagram.PD.toLinkDiagram` is the projection of
the link of period one, and hence an oriented code is a diagram of a link exactly when the
translated code represents it (`Diagram.PD.isDiagramOf_iff_represents`).
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Diagram

variable {n : ℕ}

/-- The coordinates of a vector of the plane, as a continuous linear map. -/
def coordPairL : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

/-- The pair of coordinates of a vector of the plane. -/
@[simp] theorem coordPairL_apply (v : EuclideanSpace ℝ (Fin 2)) : coordPairL v = (v 0, v 1) := rfl

/-- A vector of the plane is determined by its pair of coordinates. -/
theorem coordPairL_injective : Function.Injective coordPairL := fun v w h => by
  simp only [coordPairL_apply, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

/-- The determinant of two vectors is the cross product of their coordinate pairs, and scales in
both arguments. -/
theorem planeCross_smul_coordPairL (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    Canon.Link.planeCross (a • coordPairL u) (b • coordPairL v) = a * b * planeDet u v := by
  simp only [Canon.Link.planeCross, planeDet, coordPairL_apply, Prod.smul_mk, smul_eq_mul]
  ring

/-- Parameters of period one give the same point of a circle exactly when their multiples by
`2π` do. -/
theorem sameParam_two_pi_mul_iff_add {i j : Fin n} {s t : ℝ} :
    SameParam i j (2 * π * s) (2 * π * t) ↔ i = j ∧ ∃ k : ℤ, s = t + k := by
  refine and_congr_right fun _ => exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · refine mul_left_cancel₀ (by positivity : (2 * π) ≠ 0) ?_
    linear_combination h
  · rw [h]; ring

/-- Parameters in one period that give the same point of a circle are equal. -/
theorem eq_of_sameParam_two_pi_mul {p q : Fin n × ℝ} (hp : p.2 ∈ Ico (0 : ℝ) 1)
    (hq : q.2 ∈ Ico (0 : ℝ) 1) (h : SameParam p.1 q.1 (2 * π * p.2) (2 * π * q.2)) : p = q := by
  obtain ⟨hi, k, hk⟩ := sameParam_two_pi_mul_iff_add.1 h
  have := Canon.Link.sub_eq_zero_of_mem_Ico hq hp hk
  subst this
  exact Prod.ext hi (by simpa using hk)

/-- The representative in `[0, 1)` of a parameter of period `2π` gives the same point of its
circle. -/
theorem sameParam_fract (i : Fin n) (u : ℝ) :
    SameParam i i (2 * π * Int.fract (u / (2 * π))) u := by
  refine ⟨rfl, -⌊u / (2 * π)⌋, ?_⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {D : PlaneDiagram n}

/-- The shadow of the link of period one, in the coordinates of the plane diagram. -/
theorem shadow_toPeriodOne (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    L.toPeriodOne.shadow i t = coordPairL (D i (2 * π * t)) := by
  rw [coordPairL_apply, hD.1 i (2 * π * t)]
  simp [Canon.Link.shadow, vertProj]

/-- The velocity of the shadow of the link of period one. -/
theorem deriv_shadow_toPeriodOne (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    deriv (L.toPeriodOne.shadow i) t = (2 * π) • coordPairL (deriv (D i) (2 * π * t)) := by
  rw [funext fun s => shadow_toPeriodOne hD i s,
    Knot.Link.deriv_curve_comp_const_mul (fun u => coordPairL (D i u))]
  congr 1
  exact (coordPairL.hasFDerivAt.comp_hasDerivAt _
    ((D.contDiff i).differentiable (by simp) _).hasDerivAt).deriv

/-- The cross product of two velocities of the shadow is a positive multiple of the determinant
of the velocities of the diagram. -/
theorem planeCross_deriv_shadow (hD : D.IsProjectionOf L) (i j : Fin n) (s t : ℝ) :
    Canon.Link.planeCross (deriv (L.toPeriodOne.shadow i) s)
        (deriv (L.toPeriodOne.shadow j) t) =
      (2 * π) * (2 * π) * planeDet (deriv (D i) (2 * π * s)) (deriv (D j) (2 * π * t)) := by
  rw [deriv_shadow_toPeriodOne hD, deriv_shadow_toPeriodOne hD, planeCross_smul_coordPairL]

/-- Two shadows of the link of period one agree exactly where the diagram meets itself. -/
theorem shadow_eq_shadow_iff (hD : D.IsProjectionOf L) {i j : Fin n} {s t : ℝ} :
    L.toPeriodOne.shadow i s = L.toPeriodOne.shadow j t ↔
      D i (2 * π * s) = D j (2 * π * t) := by
  rw [shadow_toPeriodOne hD, shadow_toPeriodOne hD]
  exact coordPairL_injective.eq_iff

/-- A link with a plane diagram gives a link of period one in general position. -/
theorem PlaneDiagram.IsProjectionOf.isGeneric_toPeriodOne (hD : D.IsProjectionOf L) :
    L.toPeriodOne.IsGeneric := by
  refine ⟨fun (i : Fin n) t => ?_, ?_, ?_⟩
  · rw [deriv_shadow_toPeriodOne hD]
    exact smul_ne_zero (by positivity)
      ((map_ne_zero_iff _ coordPairL_injective).2 (D.deriv_ne_zero i _))
  · rintro (p : Fin n × ℝ) (q : Fin n × ℝ) (r : Fin n × ℝ) hp hq hr h h'
    rw [shadow_eq_shadow_iff hD] at h h'
    rcases D.no_triple h (h.symm.trans h') with h₁ | h₁ | h₁
    · exact .inl (eq_of_sameParam_two_pi_mul hp hq h₁)
    · exact .inr (.inr (eq_of_sameParam_two_pi_mul hq hr h₁))
    · exact .inr (.inl (eq_of_sameParam_two_pi_mul hp hr h₁))
  · rintro (p : Fin n × ℝ) (q : Fin n × ℝ) hp hq hne h
    rw [shadow_eq_shadow_iff hD] at h
    rw [planeCross_deriv_shadow hD]
    exact mul_ne_zero (by positivity)
      (D.planeDet_deriv_ne_zero h fun h' => hne (eq_of_sameParam_two_pi_mul hp hq h'))

/-- A link whose form of period one is in general position has a plane diagram. -/
theorem exists_isProjectionOf_of_isGeneric_toPeriodOne (hL : L.toPeriodOne.IsGeneric) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L := by
  have hc : 2 * π ≠ 0 := by positivity
  have hsh : ∀ (i : Fin n) u,
      L.toPeriodOne.shadow i (u / (2 * π)) = coordPairL (vertProj (L i u)) := by
    intro i u
    rw [coordPairL_apply]
    simp [Canon.Link.shadow, vertProj, mul_div_cancel₀ u hc]
  have hd : ∀ (i : Fin n) u, deriv (L.toPeriodOne.shadow i) (u / (2 * π)) =
      (2 * π) • coordPairL (vertProj (deriv (L i) u)) := by
    intro i u
    have he : L.toPeriodOne.shadow i = fun t => coordPairL (vertProj (L i (2 * π * t))) :=
      funext fun t => by
        have := hsh i (2 * π * t)
        rwa [mul_div_cancel_left₀ t hc] at this
    rw [he, Knot.Link.deriv_curve_comp_const_mul (fun w => coordPairL (vertProj (L i w))),
      mul_div_cancel₀ u hc]
    congr 1
    exact ((coordPairL.comp vertProjL).hasFDerivAt.comp_hasDerivAt u
      ((L.contDiff i).differentiable (by simp) u).hasDerivAt).deriv
  have hfr : ∀ (i : Fin n) u, L.toPeriodOne.shadow i (Int.fract (u / (2 * π))) =
      coordPairL (vertProj (L i u)) ∧
      deriv (L.toPeriodOne.shadow i) (Int.fract (u / (2 * π))) =
        (2 * π) • coordPairL (vertProj (deriv (L i) u)) := by
    intro i u
    have hk : Int.fract (u / (2 * π)) = u / (2 * π) + ((-⌊u / (2 * π)⌋ : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [hk]
    exact ⟨(Canon.Link.shadow_add_int L.toPeriodOne i _ _).trans (hsh i u),
      (Canon.Link.deriv_shadow_add_int L.toPeriodOne i _ _).trans (hd i u)⟩
  have hmem : ∀ u : ℝ, Int.fract (u / (2 * π)) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hsame : ∀ {i j : Fin n} {s t : ℝ},
      ((i, Int.fract (s / (2 * π))) : Fin n × ℝ) = (j, Int.fract (t / (2 * π))) →
        SameParam i j s t := by
    intro i j s t h
    obtain ⟨rfl, h₂⟩ := Prod.mk.injEq .. ▸ h
    have := sameParam_fract i s
    rw [h₂] at this
    exact this.symm.trans (sameParam_fract i t)
  refine ⟨PlaneDiagram.ofLink L (fun i u h0 => ?_) (fun i j s t h hne => ?_)
    (fun i j k s t u h h' => ?_), PlaneDiagram.isProjectionOf_ofLink ..⟩
  · exact hL.immersed i (u / (2 * π)) (by rw [hd, h0]; simp)
  · have hcross := hL.transverse (i, Int.fract (s / (2 * π))) (j, Int.fract (t / (2 * π)))
      (hmem s) (hmem t) (fun e => hne (hsame e)) (by rw [(hfr i s).1, (hfr j t).1, h])
    rw [(hfr i s).2, (hfr j t).2, planeCross_smul_coordPairL] at hcross
    replace hcross := right_ne_zero_of_mul hcross
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) hab
    have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) hab
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1
    constructor
    · refine (mul_eq_zero.1 ?_).resolve_right hcross
      simp only [planeDet]
      linear_combination (vertProj (deriv (L j) t) 1) * h0 - (vertProj (deriv (L j) t) 0) * h1
    · refine (mul_eq_zero.1 ?_).resolve_right hcross
      simp only [planeDet]
      linear_combination -(vertProj (deriv (L i) s) 1) * h0 + (vertProj (deriv (L i) s) 0) * h1
  · rcases hL.double (i, Int.fract (s / (2 * π))) (j, Int.fract (t / (2 * π)))
        (k, Int.fract (u / (2 * π))) (hmem s) (hmem t) (hmem u)
        (by rw [(hfr i s).1, (hfr j t).1, h]) (by rw [(hfr i s).1, (hfr k u).1, h, h']) with
      e | e | e
    · exact .inl (hsame e)
    · exact .inr (.inr (hsame e))
    · exact .inr (.inl (hsame e))

/-- A link has a plane diagram exactly when its form of period one is in general position. -/
theorem exists_isProjectionOf_iff_isGeneric :
    (∃ D : PlaneDiagram n, D.IsProjectionOf L) ↔ L.toPeriodOne.IsGeneric :=
  ⟨fun ⟨_, hD⟩ => hD.isGeneric_toPeriodOne, exists_isProjectionOf_of_isGeneric_toPeriodOne⟩

/-- The double points of the link of period one lie over the crossings of its diagram. -/
theorem isDoublePoint_toPeriodOne_iff (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    L.toPeriodOne.IsDoublePoint (i, t) ↔ D i (2 * π * t) ∈ D.crossings := by
  constructor
  · rintro ⟨(q : Fin n × ℝ), hq, hne, h⟩
    rw [shadow_eq_shadow_iff hD] at h
    refine ⟨q.1, i, 2 * π * q.2, 2 * π * t, h, rfl, fun h' => hne ?_⟩
    obtain ⟨hi, k, hk⟩ := sameParam_two_pi_mul_iff_add.1 h'
    exact ⟨hi, -k, by push_cast; linarith⟩
  · rintro ⟨i₁, j₁, s, u, hs, hu, hne⟩
    obtain ⟨j, v, hv, hvne⟩ : ∃ j v, D j v = D i (2 * π * t) ∧ ¬ SameParam j i v (2 * π * t) := by
      by_cases h : SameParam i₁ i s (2 * π * t)
      · exact ⟨j₁, u, hu, fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨i₁, s, hs, h⟩
    refine ⟨(j, Int.fract (v / (2 * π))), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩
    · rintro ⟨hji, k, hk⟩
      change j = i at hji
      subst hji
      refine hvne ((sameParam_fract j v).symm.trans (sameParam_two_pi_mul_iff_add.2
        ⟨rfl, -k, ?_⟩))
      change t = Int.fract (v / (2 * π)) + k at hk
      push_cast
      linarith
    · rw [shadow_eq_shadow_iff hD]
      exact (D.apply_eq_of_sameParam (sameParam_fract j v)).trans hv

namespace PD

variable {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}

/-- Darts on one strand of a crossing are placed at one parameter. -/
theorem IsMarking.eq_of_isOver_eq (hm : P.IsMarking o D comp par) (c : P.Crossing)
    (a b : ZMod 4) (h : P.isOver (c, a) = P.isOver (c, b)) :
    comp (c, a) = comp (c, b) ∧ par (c, a) = par (c, b) := by
  have key : ∀ (o₁ : Bool) (a b : ZMod 4), (decide (a = 1 ∨ a = 3) == o₁) =
      (decide (b = 1 ∨ b = 3) == o₁) → b = a ∨ b = a + 2 := by decide
  rw [P.isOver_eq, P.isOver_eq] at h
  rcases key _ a b h with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact ⟨(hm.comp_opp (c, a)).symm, (hm.par_opp (c, a)).symm⟩

/-- The two parameters of a crossing of a marked code lie at the point of its dart `0`. -/
theorem IsMarking.apply_dart (hm : P.IsMarking o D comp par) (c : P.Crossing) (a : ZMod 4) :
    D (comp (c, a)) (par (c, a)) = D (comp (c, 0)) (par (c, 0)) :=
  marking_point hm.1 hm.2.1 c a

/-- The sign of a marked crossing decides the determinant of the over and the under velocity. -/
theorem IsMarking.isPositiveAt_iff (hm : P.IsMarking o D comp par) (c : P.Crossing)
    (a b : ZMod 4) (ha : P.isOver (c, a) = true) (hb : P.isOver (c, b) = false) :
    P.isPositiveAt o c = true ↔
      0 < planeDet (deriv (D (comp (c, a))) (par (c, a)))
        (deriv (D (comp (c, b))) (par (c, b))) := by
  have hover := (marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 (c, a)).1 ha
  have hne : ¬ SameParam (comp (c, a)) (comp (c, b)) (par (c, a)) (par (c, b)) := by
    intro h
    have hb' := fun h' => Bool.false_ne_true
      (hb.symm.trans ((marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 (c, b)).2 h'))
    exact hb' ((D.over_iff_of_sameParam h).1 hover)
  have h := D.localWrithe_of_over ((hm.apply_dart c a).trans (hm.apply_dart c b).symm) hne hover
  rw [hm.apply_dart c a, hm.localWrithe_eq, sign_eq_ite_isPositiveAt] at h
  cases hp : P.isPositiveAt o c <;> rw [hp] at h <;> simp only [Bool.false_eq_true, if_false,
    if_true] at h <;> split_ifs at h with hd <;> simp_all

/-- The strands of a marked code, placed in `[0, 1)`, exhibit its translation as the projection of
the link of period one; every strand lies on the component and at the parameter of its darts. -/
theorem IsMarking.exists_isProjectionVia (hm : P.IsMarking o D comp par)
    (hD : D.IsProjectionOf L) :
    ∃ strand : Fin P.numCrossings × Bool → Fin n × ℝ,
      (∀ d : P.Dart, strand (d.1, P.isOver d) = (comp d, Int.fract (par d / (2 * π)))) ∧
        (P.toLinkDiagram o).IsProjectionVia L.toPeriodOne strand := by
  let rep : P.Dart → Fin n × ℝ := fun d => (comp d, Int.fract (par d / (2 * π)))
  have hsame : ∀ d, SameParam (rep d).1 (comp d) (2 * π * (rep d).2) (par d) := fun d =>
    sameParam_fract (comp d) (par d)
  have hrep : ∀ c a b, P.isOver (c, a) = P.isOver (c, b) → rep (c, a) = rep (c, b) := by
    intro c a b hab
    obtain ⟨h₁, h₂⟩ := hm.eq_of_isOver_eq c a b hab
    simp only [rep, h₁, h₂]
  let slot : Bool → Fin 4 := fun b => if b then 1 else 0
  let strand : Fin P.numCrossings × Bool → Fin n × ℝ :=
    fun x => rep (P.slotDart o (x.1, slot x.2))
  have hstrand : ∀ d : P.Dart, strand (d.1, P.isOver d) = rep d := by
    rintro ⟨c, a⟩
    refine hrep c _ a ?_
    change P.isOver (P.slotDart o (c, slot (P.isOver (c, a)))) = _
    rw [isOver_slotDart]
    cases P.isOver (c, a) <;> rfl
  have hover : ∀ c b, P.isOver (P.slotDart o (c, slot b)) = b := fun c b => by
    rw [isOver_slotDart]; cases b <;> rfl
  have hpoint : ∀ d, D (rep d).1 (2 * π * (rep d).2) = D (comp (d.1, 0)) (par (d.1, 0)) := by
    rintro ⟨c, a⟩
    exact (D.apply_eq_of_sameParam (hsame (c, a))).trans (hm.apply_dart c a)
  have hrange : ∀ (i : Fin n) (t : ℝ), D i t ∈ D.crossings →
      ∃ d, SameParam (comp d) i (par d) t := by
    intro i t ht
    obtain ⟨c, -, hc⟩ := hm.bijOn.surjOn ht
    rcases D.sameParam_or_sameParam (hm.apply_eq c)
      (hc.symm : D i t = D (comp (c, 0)) (par (c, 0))) (hm.not_sameParam c) with h₁ | h₁
    · exact ⟨(c, 0), h₁.symm⟩
    · exact ⟨(c, 1), h₁.symm⟩
  have hdp : ∀ d, D (comp d) (par d) ∈ D.crossings := fun d => by
    rw [hm.apply_dart d.1 d.2]; exact hm.bijOn.mapsTo (mem_univ d.1)
  refine ⟨strand, hstrand, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, b⟩ ⟨c', b'⟩ he
    have hp := congrArg (fun p : Fin n × ℝ => D p.1 (2 * π * p.2)) he
    simp only [strand, hpoint, slotDart_fst] at hp
    obtain rfl : c = c' := hm.bijOn.injOn (mem_univ c) (mem_univ c') hp
    by_contra hne
    have hbb : b ≠ b' := fun h => hne (by rw [h])
    have h₀₁ : rep (c, 0) = rep (c, 1) := by
      have hs := P.isOver_rot c 0
      rw [zero_add] at hs
      have h₀ := hstrand (c, 0)
      have h₁ := hstrand (c, 1)
      rw [hs] at h₁
      rw [← h₀, ← h₁]
      revert he hbb
      cases b <;> cases b' <;> cases P.isOver (c, 0) <;> simp_all
    obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ h₀₁
    refine hm.not_sameParam c (((hsame (c, 0)).symm).trans ?_)
    have := hsame (c, 1)
    simp only [rep] at this ⊢
    rw [← e₂] at this
    exact ⟨e₁, ((e₁.symm ▸ this : SameParam (comp (c, 0)) (comp (c, 1)) _ _)).2⟩
  · rintro (p : Fin n × ℝ)
    constructor
    · rintro ⟨⟨c, b⟩, rfl⟩
      refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
      refine (isDoublePoint_toPeriodOne_iff hD _ _).2 ?_
      change D (rep (P.slotDart o (c, slot b))).1 (2 * π * (rep (P.slotDart o (c, slot b))).2) ∈ _
      rw [hpoint]
      exact hdp (c, 0)
    · rintro ⟨hp, hd⟩
      obtain ⟨i, t⟩ := p
      obtain ⟨d, hd'⟩ := hrange i _ ((isDoublePoint_toPeriodOne_iff hD i t).1 hd)
      exact ⟨(d.1, P.isOver d), (hstrand d).trans
        (eq_of_sameParam_two_pi_mul ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ hp
          ((hsame d).trans hd'))⟩
  · intro (c : P.Crossing)
    set d₁ := P.slotDart o (c, slot true) with hd₁
    set d₀ := P.slotDart o (c, slot false) with hd₀
    have hc₁ : d₁ = (c, d₁.2) := rfl
    have hc₀ : d₀ = (c, d₀.2) := rfl
    have hpt : D (rep d₁).1 (2 * π * (rep d₁).2) = D (rep d₀).1 (2 * π * (rep d₀).2) := by
      rw [hpoint, hpoint]; rfl
    have hov : D.IsOver (rep d₁).1 (2 * π * (rep d₁).2) :=
      (D.over_iff_of_sameParam (hsame d₁)).2
        ((marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 d₁).1 (hover c true))
    have hun : ¬ D.IsOver (rep d₀).1 (2 * π * (rep d₀).2) := fun h => by
      have := (marking_isOver_iff hm.1 hm.2.1 hm.2.2.1 d₀).2
        ((D.over_iff_of_sameParam (hsame d₀)).1 h)
      rw [hd₀, hover c false] at this
      exact Bool.false_ne_true this
    have hne : ¬ SameParam (rep d₁).1 (rep d₀).1 (2 * π * (rep d₁).2) (2 * π * (rep d₀).2) :=
      fun h => hun ((D.over_iff_of_sameParam h).1 hov)
    refine ⟨(shadow_eq_shadow_iff hD).2 hpt, ?_, ?_⟩
    · exact (hD.2 _ _ _ _ hpt hne).1 hov
    · change P.isPositiveAt o c = true ↔ _
      rw [hm.isPositiveAt_iff c d₁.2 d₀.2 (hc₁ ▸ hover c true) (hc₀ ▸ hover c false), ← hc₁, ← hc₀]
      rw [planeCross_deriv_shadow hD]
      rw [D.deriv_eq_of_sameParam (hsame d₁), D.deriv_eq_of_sameParam (hsame d₀)]
      exact (mul_pos_iff_of_pos_left (by positivity)).symm
  · intro (c : P.Crossing) b
    set d := P.slotDart o (c, (P.toLinkDiagram o).outSlot c b) with hdef
    have hout : o.out d = true := by
      rw [hdef, out_slotDart]
      change ![false, P.isPositiveAt o c, true, !P.isPositiveAt o c]
        (if b then (if P.isPositiveAt o c then 1 else 3) else 2) = true
      cases b <;> cases P.isPositiveAt o c <;> rfl
    have hbd : P.isOver d = b := by
      rw [hdef, isOver_slotDart]
      change decide ((if b then (if P.isPositiveAt o c then (1 : Fin 4) else 3) else 2) = 1 ∨
        (if b then (if P.isPositiveAt o c then (1 : Fin 4) else 3) else 2) = 3) = b
      cases b <;> cases P.isPositiveAt o c <;> rfl
    obtain ⟨δ, hδ, hnext, hfree⟩ := hm.2.2.2.2.2.1 d hout
    set e := P.edge d with hedef
    obtain ⟨⟨c', s'⟩, hs'⟩ := (P.slotDart o).surjective e
    refine ⟨c', P.isOver e, ?_, ?_⟩
    · apply (P.slotDart o).injective
      erw [slotDart_toLinkDiagram_edge, ← hdef, ← hedef, ← hs']
      refine congrArg _ (Prod.ext rfl ?_)
      have h₁ : o.out e = false := by rw [hedef, o.out_edge, hout]; rfl
      rw [← hs', out_slotDart] at h₁
      change ![false, P.isPositiveAt o c', true, !P.isPositiveAt o c'] s' = false at h₁
      rw [isOver_slotDart]
      change s' = if decide (s' = 1 ∨ s' = 3) then (if P.isPositiveAt o c' then 3 else 1) else 0
      have key : ∀ (u : Fin 4) (p : Bool), ![false, p, true, !p] u = false →
          u = if decide (u = 1 ∨ u = 3) then (if p then 3 else 1) else 0 := by decide
      exact key s' _ h₁
    · have hd' : strand (c, b) = rep d := by
        have := hstrand d
        rw [hbd] at this
        exact this
      have he' : strand (c', P.isOver e) = rep e := by
        have hc' : e.1 = c' := by rw [← hs']; rfl
        exact hc' ▸ hstrand e
      rw [hd', he']
      obtain ⟨hcomp, k, hk⟩ := hnext
      refine ⟨hcomp, δ / (2 * π), by positivity, ?_, ?_, ?_⟩
      · rw [div_le_one (by positivity)]
        by_contra hlt
        refine hfree (2 * π) ⟨by positivity, not_le.1 hlt⟩ ?_
        rw [D.periodic (comp d) (par d)]
        exact hdp d
      · obtain ⟨-, k₁, hk₁⟩ := hsame d
        obtain ⟨-, k₂, hk₂⟩ := hsame e
        refine ⟨k₁ - k₂ - k, ?_⟩
        have hp : (2 * π) ≠ 0 := by positivity
        apply mul_left_cancel₀ hp
        push_cast
        rw [mul_add, mul_div_cancel₀ _ hp]
        linear_combination hk₁ - hk₂ - hk
      · intro u hu hdbl
        rw [isDoublePoint_toPeriodOne_iff hD] at hdbl
        have hp : (0 : ℝ) < 2 * π := by positivity
        obtain ⟨-, k₁, hk₁⟩ := hsame d
        refine hfree (2 * π * (u - (rep d).2)) ⟨?_, ?_⟩ ?_
        · exact mul_pos hp (sub_pos.2 hu.1)
        · have := mul_lt_mul_of_pos_left (sub_lt_iff_lt_add'.2 hu.2) hp
          rwa [mul_div_cancel₀ _ hp.ne'] at this
        · rw [D.apply_eq_of_sameParam (j := (rep d).1) (t := 2 * π * u) ⟨rfl, -k₁, by
            push_cast; linarith⟩]
          exact hdbl
  · rw [toLinkDiagram_numFreeCircles, hm.loops_eq]
    refine Nat.card_congr
      (Equiv.subtypeEquivRight fun (i : Fin n) => ⟨fun hi x hx => ?_, fun hi t ht => ?_⟩)
    · refine hi (2 * π * (strand x).2) ?_
      rw [← hx, hpoint]
      exact hdp (_, 0)
    · obtain ⟨d, hd⟩ := hrange i t ht
      exact hi (d.1, P.isOver d) (by rw [hstrand]; exact hd.1)

/-- The translation of a marked code of the diagram of a link is placed on the link of period one
with every strand on the component that the marking gives to its darts. -/
theorem IsMarking.exists_visits_toLinkDiagram (hm : P.IsMarking o D comp par)
    (hD : D.IsProjectionOf L) :
    ∃ V : (P.toLinkDiagram o).Visits L.toPeriodOne,
      ∀ d : P.Dart, (V.strand (d.1, P.isOver d)).1 = comp d := by
  obtain ⟨strand, hstrand, hs⟩ := hm.exists_isProjectionVia hD
  exact ⟨⟨hD.isGeneric_toPeriodOne, strand, hs.1, hs.2.1, fun c => (hs.2.2.1 c).1,
    fun c => (hs.2.2.1 c).2.1, fun c => (hs.2.2.1 c).2.2, hs.2.2.2.1, hs.2.2.2.2⟩,
    fun d => congrArg Prod.fst (hstrand d)⟩

/-- The translation of a code read off the diagram of a link is the projection of the link of
period one. -/
theorem Presents.isProjectionOf_toLinkDiagram (h : P.Presents o D) (hD : D.IsProjectionOf L) :
    (P.toLinkDiagram o).IsProjectionOf L.toPeriodOne := by
  obtain ⟨comp, par, hm⟩ := h
  obtain ⟨strand, -, hs⟩ := hm.exists_isProjectionVia hD
  exact ⟨hD.isGeneric_toPeriodOne, strand, hs⟩

/-- An oriented code is read off the diagram of a link exactly when its translation is the
projection of the link of period one. -/
theorem isProjectionOf_toLinkDiagram_iff :
    (P.toLinkDiagram o).IsProjectionOf L.toPeriodOne ↔
      ∃ D : PlaneDiagram n, D.IsProjectionOf L ∧ P.Presents o D := by
  refine ⟨fun h => ?_, fun ⟨D, hD, h'⟩ => h'.isProjectionOf_toLinkDiagram hD⟩
  obtain ⟨D, hD⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne h.1
  obtain ⟨P', o', hP'⟩ := exists_presents D
  obtain ⟨e, r, hv, ho⟩ := exists_isIsoVia_of_isIso_toLinkDiagram
    ((hP'.isProjectionOf_toLinkDiagram hD).isIso h)
  refine ⟨D, hD, ?_⟩
  obtain ⟨comp, par, hm⟩ := hv.presents hP'
  have hout : (hv.mapOrientation o').out = o.out := funext fun d => by
    rw [IsIsoVia.mapOrientation_out_apply, ← ho, Equiv.apply_symm_apply]
  refine ⟨comp, par, hm.1, hm.2.1, hm.2.2.1, ?_, hm.2.2.2.2.1, ?_, hm.2.2.2.2.2.2⟩
  · simpa only [hout] using hm.2.2.2.1
  · simpa only [hout] using hm.2.2.2.2.2.1

/-- An oriented code is a diagram of a link exactly when its translation represents the link of
period one. -/
theorem isDiagramOf_iff_represents :
    P.IsDiagramOf o L ↔ (P.toLinkDiagram o).Represents L.toPeriodOne := by
  constructor
  · rintro ⟨D, hP, L', hL', hD⟩
    exact ⟨L'.toPeriodOne, Knot.Link.isIsotopic_toPeriodOne hL',
      hP.isProjectionOf_toLinkDiagram hD⟩
  · rintro ⟨M, hM, hproj⟩
    obtain ⟨e, he⟩ := hM
    have e' : Fin n ≃ Fin M.numComponents := e
    obtain rfl : n = M.numComponents := by simpa using Fintype.card_congr e'
    let L' := Knot.Link.ofPeriodOne M (Equiv.refl _)
    have hL' : L'.toPeriodOne = M := Knot.Link.toPeriodOne_ofPeriodOne M
    have hLM : L.toPeriodOne.IsIsotopic L'.toPeriodOne := by
      rw [hL']; exact ⟨e, he⟩
    obtain ⟨σ, hσ⟩ := (Knot.Link.equivalent_of_isIsotopic_toPeriodOne hLM).symm
    obtain ⟨D, hD, hP⟩ := isProjectionOf_toLinkDiagram_iff.1 (hL'.symm ▸ hproj)
    exact ((hP.isDiagramOf hD).reindex σ).of_isotopic hσ

/-- Every code that represents a link of period one is the translation of an oriented code, up
to renumbering the crossings. -/
theorem exists_toLinkDiagram_isIso_of_represents {D : Canon.LinkDiagram} {M : Canon.Link}
    (h : D.Represents M) : ∃ (P : PD) (o : P.Orientation), (P.toLinkDiagram o).IsIso D := by
  obtain ⟨M', -, hM'⟩ := h
  have hL' := Knot.Link.toPeriodOne_ofPeriodOne M'
  have hg := hM'.1
  rw [← hL'] at hg hM'
  obtain ⟨D', hD'⟩ := exists_isProjectionOf_of_isGeneric_toPeriodOne hg
  obtain ⟨P, o, hP⟩ := exists_presents D'
  exact ⟨P, o, (hP.isProjectionOf_toLinkDiagram hD').isIso hM'⟩

end PD

end Diagram
