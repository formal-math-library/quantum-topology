/-
Tests for collapsing subgraphs.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.EqualLetters
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.WedgeAlgebra.Pointwise
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Integral.Frame
import Canon.Lemmas.Manifold.Integral.Properties
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for `BVBFV.IsCollapsedGraph`, `BVBFV.boundaryFaceForm` and `BVBFV.HiddenFacesVanish`

* a vertex `c A` may collapse where `A` does not vanish, not on the other part, and no insertion
  is joined to itself; joined to a boundary vertex it may collapse on the other part, with both ends
  of the edge joined;
* in dimension one the faces of `c A`, alone and onto a boundary vertex, have the values `c` and
  `-(c a)`, the propagator being evaluated from the bulk to the boundary;
* two boundary vertices do not meet at one end of a line;
* two collapsing vertices: the first coordinate of the fibre is the outward normal;
* two vertices collapsing along an edge whose propagator is an inverse distance: the form is `-1`,
  the outward length of the interval between the first vertex and the end;
* the face of an inverse distance converges; it does not where the integrand has no limit at scale
  zero, nor where the limit falls off too slowly;
* on the half plane the face of one vertex restricts its coefficient to the boundary, and with the
  angle propagator the fibre integral is a half turn;
* there a vertex that collapses onto a boundary field of degree one gives this one-form;
* on the half plane the collapsing points lie at `t` times their relative positions, so that a
  second vertex with the area form has the integrand `-t²`;
* the other orientation of the boundary changes a face by one sign for each relative position;
* for a jumping propagator the faces of two vertices with three edges add up to `-4 i ħ³`, so they
  do not vanish; they vanish where two vertices have at most one edge, and without monomials;
* hidden faces that leave the same odd field twice cancel;
* two points that meet inside the plane see each other turn once; where nothing depends on the
  direction, the two directions on a line cancel;
* the hidden faces of three points count, with a single edge too;
* in every dimension the fibre of a hidden face has each configuration whose first two points differ
  in the first coordinate once, up to translations and scalings.
-/

namespace BVBFV.CollapseSanity

noncomputable section

open scoped Manifold ContDiff
open MeasureTheory

/-- A point. -/
abbrev Dot : Type := EuclideanSpace ℝ (Fin 0)

/-- The half line. -/
abbrev Ray : Type := EuclideanHalfSpace (0 + 1)

/-- The form `dx₀` on the half line. -/
def lineForm : (x : Ray) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  show EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj 0)

/-- The form `dx₀` is smooth. -/
theorem isSmoothForm_lineForm : Manifold.IsSmoothForm (𝓡∂ (0 + 1)) lineForm :=
  (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (0 + 1)) lineForm).2 contDiffOn_const

/-- The form `dx₀` is closed. -/
theorem extDeriv_lineForm : Manifold.extDeriv (𝓡∂ (0 + 1)) lineForm = 0 := by
  funext x
  rw [Manifold.extDeriv_modelSpace]
  simp only [extDerivWithin, lineForm, Pi.zero_apply]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  rfl

/-- The fields of the two monomials `A⁰ A¹ B₂` and `B₀ B₁ A² A³ dx`. -/
def pairField : (t : Bool) → Fin (bif t then 4 else 3) → Fin 4 ⊕ Fin 4
  | false => ![Sum.inl 0, Sum.inl 1, Sum.inr 2]
  | true => ![Sum.inr 0, Sum.inr 1, Sum.inl 2, Sum.inl 3]

/-- The coefficients `1` and `dx`. -/
def pairCoeff : (t : Bool) → (x : Ray) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (bif t then 1 else 0)]→L[ℝ] ℝ
  | false => constantForm 1
  | true => lineForm

/-- An interaction in dimension one with two monomials. -/
@[reducible] def pairInteraction : Interaction 0 Ray (Fin 4) where
  Monomial := Bool
  fintypeMonomial := inferInstance
  arity t := bif t then 4 else 3
  field := pairField
  coeffDegree t := bif t then 1 else 0
  coeff := pairCoeff
  degree_eq t := by
    cases t
    · show (0 : ℤ) + ∑ p : Fin 3, fieldDegree 0 (pairField false p) = 1
      simp [Fin.sum_univ_three, pairField, fieldDegree]
    · show (1 : ℤ) + ∑ p : Fin 4, fieldDegree 0 (pairField true p) = 1
      simp [Fin.sum_univ_four, pairField, fieldDegree]
  isSmooth t := by
    cases t
    · exact isSmoothForm_constantForm 1
    · exact isSmoothForm_lineForm
  closed t := by
    cases t
    · exact extDeriv_constantForm 1
    · exact extDeriv_lineForm

/-- Data on the half line with boundary in the representation given by `A`: the step propagator,
two where the second point lies to the right of the first, one elsewhere. -/
@[reducible] def rayData (A : Set Dot) : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := A
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if p.1.1 0 < p.2.1 0 then 2 else 1)

/-- The point `1`. -/
def onePoint : Ray := ⟨WithLp.toLp 2 fun _ => 1, zero_le_one⟩

/-- The point `1` is no boundary point. -/
theorem isInteriorPoint_onePoint : (𝓡∂ (0 + 1)).IsInteriorPoint onePoint := by
  rw [ModelWithCorners.isInteriorPoint_iff]
  simp only [extChartAt, chartAt_self_eq, mfld_simps]
  rw [interior_range_modelWithCornersEuclideanHalfSpace]
  show (0 : ℝ) < onePoint.1 0
  simp [onePoint]

/-- Inside the half line the chart does not move a vector. -/
theorem symm_apply_zero {z : EuclideanSpace ℝ (Fin (0 + 1))} (hz : 0 ≤ z 0) :
    ((𝓡∂ (0 + 1)).symm z).1 = z :=
  (𝓡∂ (0 + 1)).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)

/-- The points of a collapse at `1`, in coordinates. -/
theorem interiorPoints_eq (ε t : ℝ)
    (z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (v : Fin (0 + 2)) :
    interiorPoints onePoint ε t z v =
      (𝓡∂ (0 + 1)).symm (onePoint.1 + z.1 + t • interiorRelative ε z.2 v) := by
  simp [interiorPoints, extChartAt, chartAt_self_eq]

/-- The relative coordinates of two points. -/
theorem interiorRelative_apply (ε : ℝ) (u : ConfigurationVector 0 0 1) (v : Fin (0 + 2)) :
    interiorRelative ε u v 0 = if v = 0 then 0 else ε := by
  fin_cases v <;> simp [interiorRelative]

/-- **The fibre of a face in the interior:** up to translations and scalings every configuration
whose first two points differ in the first coordinate has exactly one relative position. -/
theorem existsUnique_interiorRelative {n j : ℕ} (x : Fin (j + 2) → EuclideanSpace ℝ (Fin (n + 1)))
    (hx : x 0 0 ≠ x 1 0) : ∃! p : ℝ × ℝ × ConfigurationVector n j 1,
      (p.1 = 1 ∨ p.1 = -1) ∧ 0 < p.2.1 ∧
        ∀ v, x v = x 0 + p.2.1 • interiorRelative p.1 p.2.2 v := by
  obtain ⟨ε, r, hε, hr, hεr⟩ : ∃ ε r : ℝ, (ε = 1 ∨ ε = -1) ∧ 0 < r ∧ x 1 0 - x 0 0 = r * ε := by
    rcases hx.lt_or_gt with h | h
    · exact ⟨1, x 1 0 - x 0 0, Or.inl rfl, sub_pos.2 h, (mul_one _).symm⟩
    · exact ⟨-1, x 0 0 - x 1 0, Or.inr rfl, sub_pos.2 h, by ring⟩
  refine ⟨(ε, r, fun v => r⁻¹ • (x v.succ.succ - x 0),
    fun _ => WithLp.toLp 2 fun i => r⁻¹ * (x 1 i.succ - x 0 i.succ)), ⟨hε, hr, ?_⟩, ?_⟩
  · refine Fin.cases (by simp [interiorRelative]) (Fin.cases ?_ fun v => ?_)
    · ext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [interiorRelative, ← hεr]
      · simp [interiorRelative, hr.ne']
    · simp [interiorRelative, smul_smul, hr.ne']
  · rintro ⟨ε', r', u⟩ ⟨hε', hr', hu⟩
    have h1 (i) : x 1 i - x 0 i = r' * interiorRelative ε' u 1 i := by
      conv_lhs => rw [hu 1]
      simp
    have h0 : r' * ε' = r * ε := (h1 0).symm.trans hεr
    obtain ⟨rfl, rfl⟩ : r' = r ∧ ε' = ε := by
      simp only at hε' hr'
      rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> constructor <;> linarith
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun v => ?_) (funext fun a => ?_)))
    · have h2 : x v.succ.succ - x 0 = r' • u.1 v := by
        conv_lhs => rw [hu v.succ.succ]
        simp [interiorRelative]
      simp [h2, smul_smul, hr'.ne']
    · obtain rfl := Subsingleton.elim a 0
      ext i
      simp only [h1 i.succ]
      exact (inv_mul_cancel_left₀ hr'.ne' _).symm

/-- The moving points of a collapse at `1` move with the displacement. -/
theorem mfderiv_interiorPoints (ε t : ℝ) (ht : |t * ε| < 1) (u : ConfigurationVector 0 0 1)
    (v : Fin (0 + 2)) :
    (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (𝓡∂ (0 + 1))
        (fun z => interiorPoints onePoint ε t z v) (0, u)) =
      ContinuousLinearMap.fst ℝ _ _ := by
  set c := onePoint.1 + t • interiorRelative ε u v with hc
  have hsub : ∀ z : ConfigurationVector 0 0 1, z = u := fun z => Subsingleton.elim _ _
  have hf : (fun z => interiorPoints onePoint ε t z v) =
      fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1 =>
        (𝓡∂ (0 + 1)).symm (c + z.1) := by
    funext z
    rw [interiorPoints_eq, hsub z.2, hc]
    congr 1; abel
  have hc0 : 0 < c 0 := by
    rw [hc]
    simp only [PiLp.add_apply, PiLp.smul_apply, interiorRelative_apply, smul_eq_mul]
    have h1 : onePoint.1 0 = 1 := rfl
    rw [h1]
    split_ifs with hv
    · simp
    · linarith [abs_lt.1 ht]
  have hw : ∀ᶠ z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1 in nhds (0, u),
      ((𝓡∂ (0 + 1)).symm (c + z.1)).1 = c + z.1 := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1 =>
        (c + z.1) 0 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
      (show (0 : ℝ) < (c + (0 : EuclideanSpace ℝ (Fin (0 + 1)))) 0 by simpa using hc0)] with z hz
    exact symm_apply_zero (le_of_lt hz)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1 =>
      ((𝓡∂ (0 + 1)).symm (c + z.1)).1) (ContinuousLinearMap.fst ℝ _ _) (0, u) :=
    (hasFDerivAt_fst.const_add c).congr_of_eventuallyEq hw
  have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1)
      (𝓡∂ (0 + 1)) (fun z => interiorPoints onePoint ε t z v) (0, u) := by
    rw [hf, mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (0 + 1)).continuous_symm.comp (continuous_const.add continuous_fst)).continuousAt,
      ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv, hf]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

section Wedge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A factor of degree zero multiplies the value. -/
theorem wedgeValue_cons_zero (a : V [⋀^Fin 0]→L[ℝ] ℝ) (l : List (HomForm V)) {N : ℕ}
    (w : Fin N → V) :
    wedgeValue ((⟨0, a⟩ : HomForm V) :: l) w = a ![] * wedgeValue l w := by
  have hd : degreeSum ((⟨0, a⟩ : HomForm V) :: l) = degreeSum l := Nat.zero_add _
  by_cases h : degreeSum l = N
  · rw [wedgeValue, dif_pos (hd.trans h), wedgeValue, dif_pos h]
    show Manifold.wedgeAt a (wedgeList l) (w ∘ Fin.cast _) = _
    rw [Manifold.WedgeAlgebra.wedgeAt_apply]
    have hG : (fun u : Fin (0 + degreeSum l) → V =>
        a (u ∘ Fin.castAdd (degreeSum l)) * wedgeList l (u ∘ Fin.natAdd 0)) =
        fun u => a ![] * wedgeList l (u ∘ ⇑(finCongr (Nat.zero_add (degreeSum l)).symm)) := by
      funext u
      congr 2
      · exact Subsingleton.elim _ _
      · funext i; simp only [Function.comp_apply]; congr 1; ext; simp
    rw [hG]
    have hs : ∀ (G : (Fin (0 + degreeSum l) → V) → ℝ) v,
        Manifold.WedgeAlgebra.altSum (fun u => a ![] * G u) v =
          a ![] * Manifold.WedgeAlgebra.altSum G v := fun G v => by
      simp [Manifold.WedgeAlgebra.altSum, Finset.mul_sum, mul_left_comm]
    rw [hs, ← Manifold.WedgeAlgebra.altSum_comp_equiv, Manifold.WedgeAlgebra.altSum_map]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, smul_eq_mul]
    field_simp
    congr 1
  · rw [wedgeValue, dif_neg (hd ▸ h), wedgeValue, dif_neg h, mul_zero]

/-- A factor of degree zero on the right multiplies the value. -/
theorem wedgeAt_zero_right {p q : ℕ} (a : V [⋀^Fin p]→L[ℝ] ℝ) (b : V [⋀^Fin q]→L[ℝ] ℝ)
    (hq : q = 0) (h : p + q = p) (w : Fin p → V) :
    Manifold.wedgeAt a b (w ∘ Fin.cast h) = a w * b (![] ∘ Fin.cast hq) := by
  subst hq
  rw [Manifold.WedgeAlgebra.wedgeAt_apply]
  have hG : (fun u : Fin (p + 0) → V => a (u ∘ Fin.castAdd 0) * b (u ∘ Fin.natAdd p)) =
      fun u => b ![] * a u := by
    funext u
    rw [mul_comm, Subsingleton.elim (u ∘ Fin.natAdd p) ![]]
    rfl
  have hs : ∀ (G : (Fin (p + 0) → V) → ℝ) v,
      Manifold.WedgeAlgebra.altSum (fun u => b ![] * G u) v =
        b ![] * Manifold.WedgeAlgebra.altSum G v := fun G v => by
    simp [Manifold.WedgeAlgebra.altSum, Finset.mul_sum, mul_left_comm]
  rw [hG]; erw [hs]
  erw [Manifold.WedgeAlgebra.altSum_map]
  rw [Subsingleton.elim (![] ∘ Fin.cast _) (![] : Fin 0 → V)]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, smul_eq_mul]
  field_simp
  show b ![] * (p.factorial : ℝ) * a w = _
  ring

/-- Behind a form only factors of degree zero. -/
theorem wedgeValue_cons_of_degreeSum_eq_zero {p : ℕ} (a : V [⋀^Fin p]→L[ℝ] ℝ)
    (l : List (HomForm V)) (hl : degreeSum l = 0) (w : Fin p → V) :
    wedgeValue ((⟨p, a⟩ : HomForm V) :: l) w = a w * wedgeValue l ![] := by
  have hd : p + degreeSum l = p := by rw [hl, Nat.add_zero]
  rw [wedgeValue, dif_pos (show degreeSum ((⟨p, a⟩ : HomForm V) :: l) = p from hd),
    wedgeValue, dif_pos hl]
  exact wedgeAt_zero_right a (wedgeList l) hl hd w

/-- The empty product is one. -/
theorem wedgeValue_nil : wedgeValue ([] : List (HomForm V)) (![] : Fin 0 → V) = 1 := rfl

end Wedge

/-- Every insertion is listed. -/
theorem mem_insertionList {n : ℕ} {M N ι : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (V : Interaction n M ι) (G : GaugeData n M N) {k : ℕ} (τ : Fin k → V.Monomial)
    (S : List (G.variables ι).Point) (h : HalfEdge V G τ S) : h ∈ insertionList V G τ S := by
  rcases h with ⟨v, p⟩ | ⟨b, p⟩ <;>
    simp [insertionList, bulkInsertions, boundaryInsertions]

/-- Partners in the collapsing pair: the insertion of the conjugate field. -/
def pairing (τ : Fin (0 + 2) → Bool) (A : Set Dot)
    (h : HalfEdge pairInteraction (rayData A) τ []) :
    Option (HalfEdge pairInteraction (rayData A) τ []) :=
  (insertionList pairInteraction (rayData A) τ []).find? fun h' => h'.field = h.field.swap

/-- The fields at two different vertices are all different. -/
theorem field_injective (τ : Fin (0 + 2) → Bool) (hτ : τ 0 ≠ τ 1) :
    ∀ h h' : HalfEdge pairInteraction (rayData Set.univ) τ [], h.field = h'.field → h = h' := by
  rcases Bool.eq_false_or_eq_true (τ 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (τ 1) with h1 | h1 <;>
  simp [h0, h1] at hτ
  · obtain rfl : τ = ![true, false] := by funext i; fin_cases i <;> assumption
    decide +kernel
  · obtain rfl : τ = ![false, true] := by funext i; fin_cases i <;> assumption
    decide +kernel

/-- The pair has three edges. -/
theorem internalEdgeCount_pairing :
    internalEdgeCount pairInteraction (rayData Set.univ) ![false, true] []
      (pairing ![false, true] Set.univ) = 3 := by
  decide +kernel

/-- The partners are joins. -/
theorem isJoining_pairing :
    IsJoining pairInteraction (rayData Set.univ) ![false, true] []
      (pairing ![false, true] Set.univ) := by
  have hp : ∀ h h' : HalfEdge pairInteraction (rayData Set.univ) ![false, true] [],
      pairing ![false, true] Set.univ h = some h' →
        pairing ![false, true] Set.univ h' = some h ∧ h'.field = h.field.swap ∧
          h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) ≠
            h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) := by
    decide +kernel
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := hp h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- The limit of an eventually constant function. -/
theorem limUnder_eq_of_eventually_eq {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f t = c) :
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) f = c :=
  (tendsto_const_nhds.congr' (h.mono fun _ ht => ht.symm)).limUnder_eq

/-- The integrand of the pair near scale zero. -/
theorem step_values (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (u : ConfigurationVector 0 0 1) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      hiddenFaceIntegrand pairInteraction (rayData Set.univ) ![false, true]
        (pairing ![false, true] Set.univ) onePoint ε
        (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u =
      (if ε = 1 then 4 else 2 : ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have habs : |t * ε| < 1 := by
    rcases hε with rfl | rfl <;> simp [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  unfold hiddenFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero,
    wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
  have hcoord : ∀ v, (interiorPoints onePoint ε t (0, u) v).1 0 =
      1 + t * (if v = 0 then 0 else ε) := by
    intro v
    rw [interiorPoints_eq, symm_apply_zero]
    · simp [interiorRelative_apply, onePoint]
    · simp only [PiLp.add_apply, PiLp.smul_apply, interiorRelative_apply, smul_eq_mul]
      have h1 : onePoint.1 0 = 1 := rfl
      have h0 : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := rfl
      rw [h1, h0]
      split_ifs
      · simp
      · linarith [abs_lt.1 habs]
  show (1 : ℝ) *
    (((show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z 1) (0, u))
        (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ), 0)) 0 *
      ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 2 else 1) *
        ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
            then 2 else 1) *
          ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
              then 2 else 1) * 1)))) = _
  rw [mfderiv_interiorPoints ε t habs u 1, hcoord, hcoord]
  rcases hε with rfl | rfl
  · norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]
  · norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]

/-- The other order of the two vertices. -/
theorem step_values_swap (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (u : ConfigurationVector 0 0 1) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      hiddenFaceIntegrand pairInteraction (rayData Set.univ) ![true, false]
        (pairing ![true, false] Set.univ) onePoint ε
        (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u =
      (if ε = 1 then 2 else 4 : ℝ) := by
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  have habs : |t * ε| < 1 := by
    rcases hε with rfl | rfl <;> simp [abs_lt] <;> constructor <;> linarith [ht.1, ht.2]
  have hcoord : ∀ v, (interiorPoints onePoint ε t (0, u) v).1 0 =
      1 + t * (if v = 0 then 0 else ε) := by
    intro v
    rw [interiorPoints_eq, symm_apply_zero]
    · simp [interiorRelative_apply, onePoint]
    · simp only [PiLp.add_apply, PiLp.smul_apply, interiorRelative_apply, smul_eq_mul]
      have h1 : onePoint.1 0 = 1 := rfl
      have h0 : (0 : EuclideanSpace ℝ (Fin (0 + 1))) 0 = 0 := rfl
      rw [h1, h0]
      split_ifs
      · simp
      · linarith [abs_lt.1 habs]
  unfold hiddenFaceIntegrand
  erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero, wedgeValue_cons_zero,
    wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
  show (((show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 0 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z 0) (0, u))
        (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ), 0)) 0 *
    ((1 : ℝ) *
      ((if (interiorPoints onePoint ε t (0, u) 0).1 0 < (interiorPoints onePoint ε t (0, u) 1).1 0
          then 2 else 1) *
        ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
            then 2 else 1) *
          ((if (interiorPoints onePoint ε t (0, u) 1).1 0 < (interiorPoints onePoint ε t (0, u) 0).1 0
              then 2 else 1) * 1))))) = _
  rw [mfderiv_interiorPoints ε t habs u 0, hcoord, hcoord]
  rcases hε with rfl | rfl
  · norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]
  · norm_num [ht.1, not_lt.2 (le_of_lt ht.1)]

/-- The relative positions of two points fill a space of total volume one. -/
theorem volume_interiorDomain (ε : ℝ) (hε : ε ≠ 0) :
    (volume : Measure (ConfigurationVector 0 0 1)).real (interiorDomain ε) = 1 := by
  have hu : interiorDomain (n := 0) (j := 0) ε = Set.univ := by
    refine Set.eq_univ_of_forall fun u a b hab => ?_
    have h := congrArg (fun e : EuclideanSpace ℝ (Fin (0 + 1)) => e 0) hab
    simp only [interiorRelative_apply] at h
    fin_cases a <;> fin_cases b <;> simp_all
  have hdot : (volume : Measure Dot) Set.univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    simp [volume_pi]
  rw [hu, Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [volume_pi, Measure.pi_univ, hdot]

/-- The jump of the propagator: the two halves of the sphere of directions differ. -/
theorem hiddenFaceIntegral_step :
    hiddenFaceIntegral pairInteraction (rayData Set.univ) ![false, true]
        (pairing ![false, true] Set.univ) onePoint
        (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) = 2 := by
  unfold hiddenFaceIntegral
  rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => hiddenFaceIntegrand
      pairInteraction (rayData Set.univ) ![false, true] (pairing ![false, true] Set.univ) onePoint 1
      (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u) = fun _ => 4 from
    funext fun u => (limUnder_eq_of_eventually_eq (step_values 1 (Or.inl rfl) u)).trans (if_pos rfl)]
  rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => hiddenFaceIntegrand
      pairInteraction (rayData Set.univ) ![false, true] (pairing ![false, true] Set.univ) onePoint
      (-1) (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u) = fun _ => 2 from
    funext fun u => (limUnder_eq_of_eventually_eq (step_values (-1) (Or.inr rfl) u)).trans
      (if_neg (by norm_num))]
  rw [setIntegral_const, setIntegral_const, volume_interiorDomain 1 one_ne_zero,
    volume_interiorDomain (-1) (by norm_num)]
  norm_num

/-- The same with the vertices exchanged. -/
theorem hiddenFaceIntegral_step_swap :
    hiddenFaceIntegral pairInteraction (rayData Set.univ) ![true, false]
        (pairing ![true, false] Set.univ) onePoint
        (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) = -2 := by
  unfold hiddenFaceIntegral
  rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => hiddenFaceIntegrand
      pairInteraction (rayData Set.univ) ![true, false] (pairing ![true, false] Set.univ) onePoint 1
      (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u) = fun _ => 2 from
    funext fun u => (limUnder_eq_of_eventually_eq (step_values_swap 1 (Or.inl rfl) u)).trans (if_pos rfl)]
  rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => hiddenFaceIntegrand
      pairInteraction (rayData Set.univ) ![true, false] (pairing ![true, false] Set.univ) onePoint
      (-1) (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) t u) = fun _ => 4 from
    funext fun u => (limUnder_eq_of_eventually_eq (step_values_swap (-1) (Or.inr rfl) u)).trans
      (if_neg (by norm_num))]
  rw [setIntegral_const, setIntegral_const, volume_interiorDomain 1 one_ne_zero,
    volume_interiorDomain (-1) (by norm_num)]
  norm_num

/-- The sign of the pair. -/
theorem sign_pair :
    sortingSign (actionOrder pairInteraction (rayData Set.univ) ![false, true] []
      (collapsedRank pairInteraction (rayData Set.univ) ![false, true] []
        (pairing ![false, true] Set.univ) fun _ => 0)) = -1 := by
  decide +kernel

/-- The sign of the exchanged pair. -/
theorem sign_pair_swap :
    sortingSign (actionOrder pairInteraction (rayData Set.univ) ![true, false] []
      (collapsedRank pairInteraction (rayData Set.univ) ![true, false] []
        (pairing ![true, false] Set.univ) fun _ => 0)) = 1 := by
  decide +kernel

/-- The partners of the exchanged pair are joins. -/
theorem isJoining_pairing_swap :
    IsJoining pairInteraction (rayData Set.univ) ![true, false] []
      (pairing ![true, false] Set.univ) := by
  have hp : ∀ h h' : HalfEdge pairInteraction (rayData Set.univ) ![true, false] [],
      pairing ![true, false] Set.univ h = some h' →
        pairing ![true, false] Set.univ h' = some h ∧ h'.field = h.field.swap ∧
          h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) ≠
            h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (0 + 2))) := by
    decide +kernel
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := hp h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- The exchanged pair has three edges. -/
theorem internalEdgeCount_pairing_swap :
    internalEdgeCount pairInteraction (rayData Set.univ) ![true, false] []
      (pairing ![true, false] Set.univ) = 3 := by
  decide +kernel

/-- A collapse leaving one external `A³` joins two different vertices completely. -/
theorem eq_pairing (τ : Fin (0 + 2) → Bool)
    (Q : HalfEdge pairInteraction (rayData Set.univ) τ [] →
      Option (HalfEdge pairInteraction (rayData Set.univ) τ []))
    (hQ : IsJoining pairInteraction (rayData Set.univ) τ [] Q)
    (hext : ∀ h : HalfEdge pairInteraction (rayData Set.univ) τ [],
      Q h = none → h.field = Sum.inl 3) :
    (τ = ![false, true] ∨ τ = ![true, false]) ∧ Q = pairing τ Set.univ := by
  have hswap : ∀ h h' : HalfEdge pairInteraction (rayData Set.univ) τ [],
      Q h = some h' → h'.field = h.field.swap := by
    intro h h' e
    obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hQ h h' e <;> rw [h1, h2] <;> rfl
  have hsome : ∀ h : HalfEdge pairInteraction (rayData Set.univ) τ [], h.field ≠ Sum.inl 3 →
      ∃ h' : HalfEdge pairInteraction (rayData Set.univ) τ [], h'.field = h.field.swap := fun h hh =>
    match e : Q h with
    | none => absurd (hext h e) hh
    | some h' => ⟨h', hswap h h' e⟩
  have hτ : τ = ![false, true] ∨ τ = ![true, false] := by
    rcases Bool.eq_false_or_eq_true (τ 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (τ 1) with h1 | h1
    · obtain rfl : τ = ![true, true] := by funext i; fin_cases i <;> assumption
      obtain ⟨h', hh'⟩ := hsome (Sum.inl ⟨(0 : Fin 2), (0 : Fin 4)⟩) (by decide +kernel)
      revert h'
      decide +kernel
    · exact Or.inr (by funext i; fin_cases i <;> assumption)
    · exact Or.inl (by funext i; fin_cases i <;> assumption)
    · obtain rfl : τ = ![false, false] := by funext i; fin_cases i <;> assumption
      obtain ⟨h', hh'⟩ := hsome (Sum.inl ⟨(0 : Fin 2), (0 : Fin 3)⟩) (by decide +kernel)
      revert h'
      decide +kernel
  refine ⟨hτ, funext fun h => ?_⟩
  have hne : τ 0 ≠ τ 1 := by rcases hτ with rfl | rfl <;> simp
  cases e : Q h with
  | some h' =>
      cases hf : pairing τ Set.univ h with
      | none =>
          have := List.find?_eq_none.1 hf h' (mem_insertionList _ _ _ _ h')
          simp [hswap h h' e] at this
      | some g =>
          have hg : g.field = h.field.swap := of_decide_eq_true (List.find?_some hf :)
          exact congrArg some (field_injective τ hne h' g ((hswap h h' e).trans hg.symm))
  | none =>
      have h3 := hext h e
      symm
      refine List.find?_eq_none.2 fun g _ => ?_
      rw [h3]
      rcases hτ with rfl | rfl <;> revert g <;> decide +kernel

/-- The value of the hidden faces of two points joined by three edges. -/
theorem hiddenFaceTotal_step :
    hiddenFaceTotal pairInteraction (rayData Set.univ) 0 [Sum.inl 3] onePoint
        (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) =
      hbarMonomial (-4 * Complex.I) 3 := by
  classical
  rw [hiddenFaceTotal]
  have key : ∀ (τ : Fin (0 + 2) → pairInteraction.Monomial)
      (Q : HalfEdge pairInteraction (rayData Set.univ) τ [] →
        Option (HalfEdge pairInteraction (rayData Set.univ) τ [])),
      IsJoining pairInteraction (rayData Set.univ) τ [] Q →
      ∀ σ : {h // Q h = none} → Fin ([Sum.inl 3] : List (Fin 4 ⊕ Fin 4)).length,
        (Function.Bijective σ ∧ ∀ h, ([Sum.inl 3] : List (Fin 4 ⊕ Fin 4)).get (σ h) = h.1.field) →
        (τ = ![false, true] ∨ τ = ![true, false]) ∧ Q = pairing τ Set.univ := by
    intro τ Q hQ σ hσ
    refine eq_pairing τ Q hQ fun h hh => ?_
    rw [← hσ.2 ⟨h, hh⟩, Subsingleton.elim (α := Fin 1) (σ ⟨h, hh⟩) 0]
    rfl
  rw [Finset.sum_eq_add (![false, true] : Fin (0 + 2) → pairInteraction.Monomial) ![true, false]
    (fun h => absurd (congrFun h 0) (by decide))]
  rotate_left
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun Q hQ => Finset.sum_eq_zero fun σ _ => if_neg fun hσ => ?_
    rcases (key τ Q (Finset.mem_filter.1 hQ).2.1 σ hσ).1 with rfl | rfl
    · exact hτ.1 rfl
    · exact hτ.2 rfl
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (pairing ![false, true] Set.univ), Finset.sum_eq_single
    (pairing ![true, false] Set.univ)]
  rotate_left
  · intro Q hQ hne
    refine Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hne ?_
    exact (key _ Q (Finset.mem_filter.1 hQ).2.1 σ hσ).2
  · refine fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_pairing_swap,
      Or.inr ?_⟩) h
    rw [internalEdgeCount_pairing_swap]; norm_num
  · intro Q hQ hne
    refine Finset.sum_eq_zero fun σ _ => if_neg fun hσ => hne ?_
    exact (key _ Q (Finset.mem_filter.1 hQ).2.1 σ hσ).2
  · refine fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_pairing,
      Or.inr ?_⟩) h
    rw [internalEdgeCount_pairing]; norm_num
  rw [Finset.sum_eq_single (fun _ => (⟨0, by simp⟩ : Fin _)), Finset.sum_eq_single
    (fun _ => (⟨0, by simp⟩ : Fin _))]
  rotate_left
  · exact fun σ _ hne => absurd (funext fun h => Subsingleton.elim (α := Fin 1) _ _) hne
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun σ _ hne => absurd (funext fun h => Subsingleton.elim (α := Fin 1) _ _) hne
  · exact fun h => absurd (Finset.mem_univ _) h
  have hb : ∀ τ : Fin (0 + 2) → Bool, τ = ![false, true] ∨ τ = ![true, false] →
      ∀ f : {h // pairing τ Set.univ h = none} → Fin 1,
        Function.Bijective f ∧ ∀ h, ([Sum.inl 3] : List (Fin 4 ⊕ Fin 4)).get (f h) = h.1.field := by
    intro τ hτ f
    have h1 : (Fintype.card {h // pairing τ Set.univ h = none}) = 1 ∧
        ∀ h : {h // pairing τ Set.univ h = none}, h.1.field = Sum.inl 3 := by
      rcases hτ with rfl | rfl <;> constructor <;> decide +kernel
    refine ⟨(Fintype.bijective_iff_surjective_and_card f).2 ⟨fun b => ?_, by simp [h1.1]⟩,
      fun h => ?_⟩
    · obtain ⟨x⟩ : Nonempty {h // pairing τ Set.univ h = none} :=
        Fintype.card_pos_iff.1 (by omega)
      exact ⟨x, Subsingleton.elim _ _⟩
    · rw [h1.2 h, Subsingleton.elim (f h) 0]; rfl
  rw [if_pos (hb _ (Or.inl rfl) _), if_pos (hb _ (Or.inr rfl) _)]
  simp only [dite_eq_ite, ite_self]
  rw [show sortingSign _ = _ from sign_pair, show sortingSign _ = _ from sign_pair_swap,
    internalEdgeCount_pairing, internalEdgeCount_pairing_swap, hiddenFaceIntegral_step,
    hiddenFaceIntegral_step_swap]
  simp only [hbarMonomial, ← add_mul, ← map_add]
  congr 1
  push_cast
  norm_num [pow_succ, mul_assoc]
  rw [show (4 : ℂ) = 2 * 2 by norm_num, map_mul, map_ofNat]
  ring

/-- The hidden faces of that interaction with a jumping propagator do not vanish. -/
theorem not_hiddenFacesVanish_step :
    ¬ HiddenFacesVanish pairInteraction (rayData Set.univ) := by
  intro h
  have h' := h 0 [Sum.inl 3] onePoint isInteriorPoint_onePoint 1
    fun _ => EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)
  rw [hiddenFaceTotal_step, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T] at h'
  simp at h'
  exact (LaurentPolynomial.isUnit_T 3).ne_zero h'

/-- The fields of the two monomials `A⁰` and `B₀ A¹ A²`. -/
def chainField : (t : Bool) → Fin (bif t then 3 else 1) → Fin 3 ⊕ Fin 3
  | false => ![Sum.inl 0]
  | true => ![Sum.inr 0, Sum.inl 1, Sum.inl 2]

/-- An interaction in dimension one whose vertices have at most one edge between two. -/
@[reducible] def chainInteraction : Interaction 0 Ray (Fin 3) where
  Monomial := Bool
  fintypeMonomial := inferInstance
  arity t := bif t then 3 else 1
  field := chainField
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq t := by
    cases t
    · show (0 : ℤ) + ∑ p : Fin 1, fieldDegree 0 (chainField false p) = 1
      simp [chainField, fieldDegree]
    · show (0 : ℤ) + ∑ p : Fin 3, fieldDegree 0 (chainField true p) = 1
      simp [Fin.sum_univ_three, chainField, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

/-- A list of functions has degree zero. -/
theorem degreeSum_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ l : List (HomForm V), (∀ f ∈ l, f.1 = 0) → degreeSum l = 0
  | [], _ => rfl
  | a :: l, h => by
    show a.1 + degreeSum l = 0
    rw [h a List.mem_cons_self, degreeSum_eq_zero l fun f hf => h f (List.mem_cons_of_mem a hf)]

/-- Where two vertices have at most one edge, the hidden faces vanish, with a jumping
propagator too. -/
theorem hiddenFacesVanish_chain :
    HiddenFacesVanish chainInteraction (rayData Set.univ) := by
  classical
  intro j w x _ q v
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
    Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨-, hjoin, hcount⟩ := Finset.mem_filter.1 hQ
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exfalso
    refine absurd (hcount.resolve_left (by norm_num)) (not_le.2 ?_)
    have hsub : (Finset.univ.filter fun h => (Q h).isSome) ⊆
        Finset.univ.image fun v : Fin (0 + 2) =>
          (Sum.inl ⟨v, (⟨0, by cases τ v <;> decide⟩ : Fin (chainInteraction.arity (τ v)))⟩ :
            HalfEdge chainInteraction (rayData Set.univ) τ []) := by
      intro h hh
      obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hh).2
      have hc := (hjoin h h' e).2.1
      have h0 : ∀ g : HalfEdge chainInteraction (rayData Set.univ) τ [],
          (∃ i, g.field = Sum.inr i) → g.field = Sum.inr 0 := by
        rintro (⟨v, p⟩ | ⟨b, _⟩) ⟨i, hi⟩
        · show chainField (τ v) p = _
          change chainField (τ v) p = _ at hi
          revert p
          cases τ v <;> intro p <;> fin_cases p <;> simp [chainField]
        · exact Fin.elim0 (show Fin 0 from b)
      rcases h with ⟨v, p⟩ | ⟨b, _⟩
      · refine Finset.mem_image.2 ⟨v, Finset.mem_univ _, congrArg Sum.inl (Sigma.ext rfl
          (heq_of_eq (Fin.ext ?_)))⟩
        have hf : chainField (τ v) p = Sum.inl 0 ∨ chainField (τ v) p = Sum.inr 0 := by
          rcases hc with ⟨i, h1, h2⟩ | ⟨i, h1, -⟩
          · exact Or.inl (h1.trans (congrArg Sum.inl (Sum.inr.inj
              ((h0 h' ⟨i, h2⟩).symm.trans h2)).symm))
          · exact Or.inr (h0 _ ⟨i, h1⟩)
        show 0 = (p : ℕ)
        revert hf
        clear hc e hh
        revert p
        cases τ v <;> intro p <;> fin_cases p <;> simp [chainField]
      · exact Fin.elim0 (show Fin 0 from b)
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle
    unfold internalEdgeCount
    omega
  · have hzero : ∀ ε t u, hiddenFaceIntegrand chainInteraction (rayData Set.univ) τ Q x ε v t u
        = 0 := by
      intro ε t u
      rw [hiddenFaceIntegrand, wedgeValue, dif_neg]
      rw [degreeSum_eq_zero]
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
    have hint : hiddenFaceIntegral chainInteraction (rayData Set.univ) τ Q x v = 0 := by
      simp only [hiddenFaceIntegral, hzero, tendsto_const_nhds.limUnder_eq, integral_zero, sub_self]
    split_ifs
    · simp [hint, hbarMonomial]
    · rfl

/-- Without monomials there are no hidden faces. -/
theorem hiddenFacesVanish_of_isEmpty {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Interaction n M ι) (G : GaugeData n M N) [IsEmpty V.Monomial] :
    HiddenFacesVanish V G :=
  fun _ _ _ _ _ _ => Finset.sum_eq_zero fun τ _ => isEmptyElim (τ 0)

/-! ### Faces at the boundary in dimension one -/

/-- **The square of an odd field is zero**: hidden faces that leave it twice cancel. -/
theorem hiddenFaceTotal_square {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} [Fintype ι] [DecidableEq ι] (V : Interaction n M ι)
    (G : GaugeData n M N) {a : ι ⊕ ι} (ha : Odd (fieldDegree n a)) (j : ℕ) (x : M) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) : hiddenFaceTotal V G j [a, a] x v = 0 :=
  hiddenFaceTotal_eq_zero_of_odd ha j x v

/-- The interaction `c A` in dimension one. -/
@[reducible] def sourceInteraction (c : ℝ) : Interaction 0 Ray Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 0
  coeff _ := constantForm c
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := isSmoothForm_constantForm c
  closed _ := extDeriv_constantForm c

/-- The constant `a` as a boundary field on a part that is everything. -/
def dotField (a : ℝ) : sideForms 0 Dot (Set.univ : Set Dot) 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a, by
    refine ⟨fun x₀ => ?_, fun y hy => absurd (Set.mem_univ y) hy⟩
    have h : Manifold.formInChartB (𝓡 0) x₀ (fun _ : Dot =>
        (ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a :
          EuclideanSpace ℝ (Fin 0) [⋀^Fin 0]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin 0)) (Fin 0) a := by
      funext z; ext v; rfl
    rw [h]; exact contDiffOn_const⟩

/-- The boundary variable with the value `a`, a composite field with one letter. -/
def dotPoint (a : ℝ) : ((rayData Set.univ).variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), dotField a⟩

/-- A vertex `c A` alone may collapse on the `B`-part. -/
theorem isCollapsedGraph_source (c : ℝ) :
    IsCollapsedGraph (sourceInteraction c) (rayData ∅) (fun _ : Fin 1 => ()) [] false
      (fun _ => none) := by
  refine ⟨fun h h' e => by simp at e, fun h _ => ⟨(), ?_⟩⟩
  rcases h with ⟨v, p⟩ | ⟨b, p⟩
  · rfl
  · exact Fin.elim0 (show Fin 0 from b)

/-- It may not collapse on the `A`-part, where the external field would vanish. -/
theorem not_isCollapsedGraph_source (c : ℝ) :
    ¬ IsCollapsedGraph (sourceInteraction c) (rayData Set.univ) (fun _ : Fin 1 => ()) [] true
      (fun _ => none) := by
  intro h
  obtain ⟨i, hi⟩ := h.2 (Sum.inl ⟨0, 0⟩) rfl
  simp [HalfEdge.field] at hi

/-- An insertion is not joined to itself. -/
theorem not_isCollapsedGraph_self_join (c : ℝ) (inA : Bool) :
    ¬ IsCollapsedGraph (sourceInteraction c) (rayData ∅) (fun _ : Fin 1 => ()) [] inA some :=
  fun h => (h.1 (Sum.inl ⟨0, 0⟩) _ rfl).2.2 ⟨0, 0⟩ ⟨0, 0⟩ rfl rfl rfl

/-- Off its part the form of a face is zero. -/
theorem boundaryFaceForm_off_part {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
    (S : List (G.variables ι).Point) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (oN : Manifold.Orientation (𝓡 n) N) (y : N)
    (hy : y ∉ G.aPart) : boundaryFaceForm V G S τ P oN true y = 0 :=
  if_neg fun h => hy h.1

/-- The standard frame is positive. -/
theorem frameSign_euclidean (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    Manifold.frameSign ((Manifold.Orientation.euclidean n).toFun y)
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin n))) = 1 := by
  rw [show (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin n))) = ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) from by
    funext a; simp [Module.Basis.reindex_apply]]
  refine Manifold.frameSign_basis_of_eq ?_
  exact Module.Basis.orientation_reindex _ _

/-- A value that is the value of a form is taken by `formOfValues`. -/
theorem formOfValues_apply {d q : ℕ} (α : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ)
    (f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ) (h : ∀ v, α v = f v)
    (v : Fin q → EuclideanSpace ℝ (Fin d)) : formOfValues f v = f v := by
  have hex : ∃ β : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ, ∀ v, β v = f v := ⟨α, h⟩
  rw [formOfValues, dif_pos hex]
  exact hex.choose_spec v

/-- Every value on no vectors is that of a form. -/
theorem formOfValues_zero_apply (f : (Fin 0 → Dot) → ℝ) (v : Fin 0 → Dot) :
    formOfValues f v = f v :=
  formOfValues_apply (ContinuousAlternatingMap.constOfIsEmpty ℝ Dot (Fin 0) (f ![])) f
    (fun w => by rw [Subsingleton.elim w ![]]; rfl) v

/-- In dimension one a fibre with one bulk point is a point. -/
theorem volume_relativeDomain_zero (m : ℕ) (hm : m ≤ 1) :
    (volume : Measure (ConfigurationVector 0 0 m)).real (relativeDomain m) = 1 := by
  have hu : relativeDomain (n := 0) (k' := 0) m = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ⟨fun v => v.elim0, ?_, ?_⟩
    · exact fun a b _ => Subsingleton.elim (α := Fin 1) a b
    · have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 hm
      exact Function.injective_of_subsingleton _
  have hdot : (volume : Measure Dot) Set.univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    simp [volume_pi]
  rw [hu, Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
  simp [volume_pi, Measure.pi_univ, hdot]

/-- On the `B`-part the collapse of `c A` alone has the form `c`. -/
theorem boundaryFaceForm_source (c : ℝ) (y : Dot) (v) :
    boundaryFaceForm (sourceInteraction c) (rayData ∅) [] (fun _ : Fin (0 + 1) => ())
      (fun _ => none) (Manifold.Orientation.euclidean 0) false y v = c := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, Nat.zero_le _⟩]
  erw [formOfValues_zero_apply]
  have hI : ∀ u t, boundaryFaceIntegrand (sourceInteraction c) (rayData ∅) []
      (fun _ : Fin (0 + 1) => ()) (fun _ => none) y (v : Fin 0 → Dot) t u = c := by
    intro u t
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_nil]
    exact mul_one c
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
    (sourceInteraction c) (rayData ∅) [] (fun _ : Fin (0 + 1) => ()) (fun _ => none) y
      (v : Fin 0 → Dot) t u) = c from by
    simp only [hI, tendsto_const_nhds.limUnder_eq, setIntegral_const]
    erw [volume_relativeDomain_zero 0 zero_le_one]
    exact one_smul _ _]
  rw [show sortingSign (actionOrder (sourceInteraction c) (rayData ∅) (fun _ : Fin (0 + 1) => ())
    [] (collapsedRank (sourceInteraction c) (rayData ∅) (fun _ : Fin (0 + 1) => ()) []
      (fun _ => none) HalfEdge.position)) = 1 from rfl]
  rw [show internalParity (sourceInteraction c) (rayData ∅) [] (fun _ : Fin (0 + 1) => ())
    (fun _ => none) y = 1 from rfl]
  simp [relativeSign, frameSign_euclidean]

/-- The join of a vertex `c A` to the boundary vertex of a composite field. -/
def crossJoin (c a : ℝ) :
    HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ()) [dotPoint a] →
      Option (HalfEdge (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
        [dotPoint a])
  | Sum.inl _ => some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)
  | Sum.inr _ => some (Sum.inl ⟨0, 0⟩)

/-- Joined to the boundary vertex, the vertex `c A` may collapse on the `A`-part, but not if only one
end of the edge is joined and the other one is left external. -/
theorem isCollapsedGraph_cross (c a : ℝ) :
    IsCollapsedGraph (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
        [dotPoint a] true (crossJoin c a) ∧
      ¬ IsCollapsedGraph (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 1) => ())
        [dotPoint a] true fun h => h.elim (fun g => crossJoin c a (Sum.inl g)) fun _ => none := by
  refine ⟨⟨fun h h' e => ?_, fun h e => ?_⟩, fun h => ?_⟩
  · rcases h with ⟨v, p⟩ | ⟨b, p⟩
    · obtain rfl := Option.some_injective _ e
      obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨rfl, Or.inl ⟨(), rfl, rfl⟩, fun g g' _ hg => by simp at hg⟩
    · obtain rfl := Option.some_injective _ e
      obtain rfl : b = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : p = (⟨0, Nat.one_pos⟩ : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨rfl, Or.inr ⟨(), rfl, rfl⟩, fun g g' hg => by simp at hg⟩
  · rcases h with h | h <;> simp [crossJoin] at e
  · exact Option.some_ne_none _ (h.1 (Sum.inl ⟨0, 0⟩) _ rfl).1.symm

set_option maxHeartbeats 1000000 in
-- unfolding the signs of the concrete subgraph
/-- On the `A`-part the collapse of `c A` onto a boundary vertex carries the propagator from the
bulk point to the boundary, here one, and the sign of exchanging the two odd factors. -/
theorem boundaryFaceForm_cross (c a : ℝ) (y : Dot) (v) :
    boundaryFaceForm (sourceInteraction c) (rayData Set.univ) [dotPoint a]
      (fun _ : Fin (0 + 1) => ()) (crossJoin c a) (Manifold.Orientation.euclidean 0) true y v =
      -(c * a) := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.mem_univ y, Nat.zero_le _⟩]
  erw [formOfValues_zero_apply]
  have hI : ∀ u (t : ℝ), 0 < t → boundaryFaceIntegrand (sourceInteraction c) (rayData Set.univ)
      [dotPoint a] (fun _ : Fin (0 + 1) => ()) (crossJoin c a) y (v : Fin 0 → Dot) t u =
        c * a := by
    intro u t ht
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    show c * (a * ((if (collapseBulk (rayData Set.univ) y t (0 : Dot)
        (boundaryRelative (k' := 0) u 0)).1 0 < ((rayData Set.univ).incl
          (collapseBase y ((0 : Dot) + t • u.2 ⟨0, Nat.one_pos⟩))).1 0 then (2 : ℝ) else 1) * 1)) = c * a
    rw [if_neg (not_lt.2 ?_)]
    · ring
    · exact (collapseBulk (rayData Set.univ) y t (0 : Dot) (boundaryRelative (k' := 0) u 0)).2
  erw [show (∫ u in relativeDomain _, Filter.limUnder _ fun t => boundaryFaceIntegrand
    (sourceInteraction c) (rayData Set.univ) [dotPoint a] (fun _ : Fin (0 + 1) => ())
      (crossJoin c a) y (v : Fin 0 → Dot) t u) = c * a from by
    rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand
      (sourceInteraction c) (rayData Set.univ) [dotPoint a] (fun _ : Fin (0 + 1) => ())
      (crossJoin c a) y (v : Fin 0 → Dot) t u) = fun _ => c * a from
      funext fun u => limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht => hI u t ht)]
    rw [setIntegral_const]
    erw [volume_relativeDomain_zero 1 le_rfl]
    exact one_smul _ _]
  rw [show sortingSign (actionOrder (sourceInteraction c) (rayData Set.univ)
    (fun _ : Fin (0 + 1) => ()) [dotPoint a] (collapsedRank (sourceInteraction c)
      (rayData Set.univ) (fun _ : Fin (0 + 1) => ()) [dotPoint a] (crossJoin c a)
        HalfEdge.position)) = -1 from rfl]
  rw [show internalParity (sourceInteraction c) (rayData Set.univ) [dotPoint a]
    (fun _ : Fin (0 + 1) => ()) (crossJoin c a) y = 1 from rfl]
  erw [show relativeSign (Manifold.Orientation.euclidean 0) y (0 + 1) = 1 by
    rw [relativeSign, frameSign_euclidean, one_pow]]
  simp

/-- For the opposite orientation the standard frame changes its sign. -/
theorem relativeSign_neg {n : ℕ} {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    (oN : Manifold.Orientation (𝓡 n) N) (y : N) (j : ℕ) :
    relativeSign (-oN) y j = (-1) ^ j * relativeSign oN y j := by
  have h : (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin n))) = ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)) := by
    funext a; simp [Module.Basis.reindex_apply]
  rw [relativeSign, relativeSign, h, ← mul_pow, neg_one_mul]
  exact congrArg (· ^ j) (Manifold.frameSign_neg_basis (oN.toFun y) _)

/-- The opposite values are those of the opposite form. -/
theorem formOfValues_neg {d q : ℕ} (f : (Fin q → EuclideanSpace ℝ (Fin d)) → ℝ) :
    formOfValues (fun v => -f v) = -formOfValues f := by
  by_cases h : ∃ α : EuclideanSpace ℝ (Fin d) [⋀^Fin q]→L[ℝ] ℝ, ∀ v, α v = f v
  · obtain ⟨α, hα⟩ := h
    ext v
    rw [ContinuousAlternatingMap.neg_apply, formOfValues_apply α f hα,
      formOfValues_apply (-α) _ fun v => by rw [ContinuousAlternatingMap.neg_apply, hα]]
  · rw [formOfValues, formOfValues, dif_neg h, dif_neg, neg_zero]
    rintro ⟨α, hα⟩
    exact h ⟨-α, fun v => by rw [ContinuousAlternatingMap.neg_apply, hα, neg_neg]⟩

/-- **The other orientation of the boundary** changes a face by one sign for each collapsing point
other than the first bulk point. -/
theorem boundaryFaceForm_neg {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N)
    (S : List (G.variables ι).Point) {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (oN : Manifold.Orientation (𝓡 n) N)
    (inA : Bool) (y : N) : boundaryFaceForm V G S τ P (-oN) inA y =
      (-1 : ℝ) ^ (k' + boundaryCount G S) • boundaryFaceForm V G S τ P oN inA y := by
  by_cases h : y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P
  · let f (s : ℝ) (v : Fin (boundaryFaceDegree V G S τ P) → EuclideanSpace ℝ (Fin n)) : ℝ :=
      (((sortingSign (actionOrder V G τ S (collapsedRank V G τ S P HalfEdge.position)) *
          internalParity V G S τ P y : ℤˣ) : ℤ) : ℝ) * s *
        ∫ u in relativeDomain (boundaryCount G S),
          Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
            boundaryFaceIntegrand V G S τ P y v t u
    have hf : ∀ o, boundaryFaceForm V G S τ P o inA y =
        formOfValues (f (relativeSign o y (k' + boundaryCount G S))) := fun o => if_pos h
    rw [hf, hf, relativeSign_neg]
    obtain h | h := neg_one_pow_eq_or ℝ (k' + boundaryCount G S)
    · rw [h, one_mul]
      exact (one_smul ℝ _).symm
    · rw [h, neg_one_mul, show f (-relativeSign oN y (k' + boundaryCount G S)) = fun v =>
        -f (relativeSign oN y (k' + boundaryCount G S)) v from funext fun v => by
          simp only [f]; ring, formOfValues_neg]
      exact (neg_one_smul ℝ _).symm
  · have hf : ∀ o, boundaryFaceForm V G S τ P o inA y = 0 := fun o => if_neg h
    rw [hf, hf]
    exact (smul_zero _).symm

/-- The face of `c A` alone does not depend on the orientation of the boundary. -/
theorem boundaryFaceForm_source_neg (c : ℝ) (y : Dot) (v) :
    boundaryFaceForm (sourceInteraction c) (rayData ∅) [] (fun _ : Fin (0 + 1) => ())
      (fun _ => none) (-Manifold.Orientation.euclidean 0) false y v = c := by
  rw [boundaryFaceForm_neg]
  exact (one_mul _).trans (boundaryFaceForm_source c y v)

/-- The face of `c A` and a boundary vertex changes its sign. -/
theorem boundaryFaceForm_cross_neg (c a : ℝ) (y : Dot) (v) :
    boundaryFaceForm (sourceInteraction c) (rayData Set.univ) [dotPoint a]
      (fun _ : Fin (0 + 1) => ()) (crossJoin c a) (-Manifold.Orientation.euclidean 0) true y v =
      c * a := by
  rw [boundaryFaceForm_neg]
  refine (congrArg₂ (· * ·) (pow_one (-1 : ℝ)) (boundaryFaceForm_cross c a y v)).trans ?_
  ring

/-- **Two boundary vertices do not meet at one end of a line**: in dimension one such a face is
zero. -/
theorem boundaryFaceForm_eq_zero_of_two_le {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (0 + 1)) M] [IsManifold (𝓡∂ (0 + 1)) ∞ M] {N : Type}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
    [IsManifold (𝓡 0) ∞ N] {ι : Type} (V : Interaction 0 M ι) (G : GaugeData 0 M N)
    (S : List (G.variables ι).Point) (hS : 2 ≤ boundaryCount G S) {k' : ℕ}
    (τ : Fin (k' + 1) → V.Monomial) (P : HalfEdge V G τ S → Option (HalfEdge V G τ S))
    (oN : Manifold.Orientation (𝓡 0) N) (inA : Bool) (y : N) :
    boundaryFaceForm V G S τ P oN inA y = 0 := by
  have hd : relativeDomain (n := 0) (k' := k') (boundaryCount G S) = ∅ :=
    Set.eq_empty_of_forall_notMem fun u hu => absurd
      (hu.2.2 (Subsingleton.elim (u.2 ⟨0, by omega⟩) (u.2 ⟨1, by omega⟩))) (by simp)
  by_cases h : y ∈ (bif inA then G.aPart else G.aPartᶜ) ∧
      k' * (0 + 1) + boundaryCount G S * 0 ≤ internalDegree V G τ S P
  · refine (if_pos h).trans ?_
    simp only [hd, Measure.restrict_empty, integral_zero_measure, mul_zero]
    exact ContinuousAlternatingMap.ext fun v => formOfValues_apply 0 _ (fun _ => rfl) v
  · exact if_neg h

/-- The second point of a collapse moves with `t` times its relative position. -/
theorem mfderiv_collapseBulk_second (t : ℝ) (ht : 0 < t) (y : Dot)
    (u : ConfigurationVector 0 1 0) (hu : 0 < u.1 0 0) :
    (show (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z => (collapsePoints (rayData Set.univ) y t z).1 1) (0, u)) =
      t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) := by
  set L : (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
      EuclideanSpace ℝ (Fin (0 + 1)) := t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) with hL
  have hf : (fun z => (collapsePoints (rayData Set.univ) y t z).1 1) =
      fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
        (𝓡∂ (0 + 1)).symm (L z) := by
    funext z
    show collapseBulk (rayData Set.univ) y t z.1 (z.2.1 0) = _
    simp only [collapseBulk, extChartAt, chartAt_self_eq, mfld_simps]
    congr 1
    have h0 : horizontalPart (z.2.1 0) = 0 := Subsingleton.elim _ _
    rw [h0]
    erw [map_zero]
    ext i
    fin_cases i
    show ((0 : Ray).1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 +
      t * (z.2.1 0 0 * (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 + 0) = t * z.2.1 0 0
    simp
    rfl
  have hw : ∀ᶠ z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 in nhds (0, u),
      ((𝓡∂ (0 + 1)).symm (L z)).1 = L z := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
        L z 0 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
      (show (0 : ℝ) < L ((0 : EuclideanSpace ℝ (Fin 0)), u) 0 by
        show (0 : ℝ) < t * u.1 0 0
        positivity)] with z hz
    exact symm_apply_zero (le_of_lt hz)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
      ((𝓡∂ (0 + 1)).symm (L z)).1) L (0, u) :=
    L.hasFDerivAt.congr_of_eventuallyEq hw
  have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0)
      (𝓡∂ (0 + 1)) (fun z => (collapsePoints (rayData Set.univ) y t z).1 1) (0, u) := by
    rw [hf, mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (0 + 1)).continuous_symm.comp L.continuous).continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv, hf]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

/-- Two collapsing vertices with the coefficients `1` and `dx`: the first basis vector of the
relative position is the outward normal, and the form scales with `t`. -/
theorem boundaryFaceIntegrand_normal (t : ℝ) (ht : 0 < t) (y : Dot)
    (u : ConfigurationVector 0 1 0) (hu : 0 < u.1 0 0) :
    boundaryFaceIntegrand pairInteraction (rayData Set.univ) []
      (![false, true] : Fin (1 + 1) → Bool) (fun _ => none) y (fun i : Fin 0 => i.elim0) t u =
      -t := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_nil]
  show (1 : ℝ) * (((show (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z => (collapsePoints (rayData Set.univ) y t z).1 1) (0, u))
      ((0 : EuclideanSpace ℝ (Fin 0)),
        ((Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin (0 + 1)) (-1 : ℝ)) :
          Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))), (0 : Fin 0 → EuclideanSpace ℝ (Fin 0))))) 0 * 1) =
    -t
  rw [mfderiv_collapseBulk_second t ht y u hu]
  simp

/-- Two collapsing vertices `1` and `dx`: the fibre uses the one degree that there is. -/
theorem boundaryFaceDegree_normal :
    boundaryFaceDegree pairInteraction (rayData Set.univ) []
      (![false, true] : Fin (1 + 1) → Bool) (fun _ => none) = 0 := by
  unfold boundaryFaceDegree internalDegree internalEdgeCount
  with_unfolding_all rfl

/-- The points of the fibre give bulk points off the boundary. -/
theorem collapsePoints_interior (y : Dot) (t : ℝ) (ht : 0 < t) (u : ConfigurationVector 0 1 0)
    (hu : u ∈ relativeDomain 0) :
    0 < ((collapsePoints (rayData Set.univ) y t (0, u)).1 1).1 0 := by
  have hv : 0 < u.1 0 0 := hu.1 0
  have h : (collapsePoints (rayData Set.univ) y t ((0 : Dot), u)).1 1 =
      (𝓡∂ (0 + 1)).symm (t • u.1 0) := by
    show collapseBulk (rayData Set.univ) y t 0 (u.1 0) = _
    simp only [collapseBulk, extChartAt, chartAt_self_eq, mfld_simps]
    congr 1
    rw [show horizontalPart (u.1 0) = 0 from Subsingleton.elim _ _]
    erw [map_zero]
    ext i
    fin_cases i
    show ((0 : Ray).1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 +
      t * (u.1 0 0 * (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 + 0) = t * u.1 0 0
    simp
    rfl
  rw [h, symm_apply_zero (le_of_lt (by simpa using mul_pos ht hv))]
  simpa using mul_pos ht hv

/-! ### Two vertices joined by an edge -/

/-- The fields of the two monomials `A¹` and `dx A⁰ B₁`. -/
def edgeField : (t : Bool) → Fin (bif t then 2 else 1) → Fin 2 ⊕ Fin 2
  | false => ![Sum.inl 1]
  | true => ![Sum.inl 0, Sum.inr 1]

/-- The coefficients `1` and `dx`. -/
def edgeCoeff : (t : Bool) → (x : Ray) →
    TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin (bif t then 1 else 0)]→L[ℝ] ℝ
  | false => constantForm 1
  | true => lineForm

/-- The interaction `A¹ + dx A⁰ B₁` in dimension one. -/
@[reducible] def edgeInteraction : Interaction 0 Ray (Fin 2) where
  Monomial := Bool
  fintypeMonomial := inferInstance
  arity t := bif t then 2 else 1
  field := edgeField
  coeffDegree t := bif t then 1 else 0
  coeff := edgeCoeff
  degree_eq t := by
    cases t
    · show (0 : ℤ) + ∑ p : Fin 1, fieldDegree 0 (edgeField false p) = 1
      simp [edgeField, fieldDegree]
    · show (1 : ℤ) + ∑ p : Fin 2, fieldDegree 0 (edgeField true p) = 1
      simp [Fin.sum_univ_two, edgeField, fieldDegree]
  isSmooth t := by
    cases t
    · exact isSmoothForm_constantForm 1
    · exact isSmoothForm_lineForm
  closed t := by
    cases t
    · exact extDeriv_constantForm 1
    · exact extDeriv_lineForm

/-- Data on the half line with its end in the `B`-representation: the propagator is the inverse
distance of the first point from the end if the second one lies between, and zero elsewhere. -/
@[reducible] def inverseData : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := ∅
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (if p.2.1 0 < p.1.1 0 then (p.1.1 0)⁻¹ else 0)

/-- Partners in a collapsing pair: the insertion of the conjugate field, if there is one. -/
def edgePartner (τ : Fin (1 + 1) → Bool) (h : HalfEdge edgeInteraction inverseData τ []) :
    Option (HalfEdge edgeInteraction inverseData τ []) :=
  (insertionList edgeInteraction inverseData τ []).find? fun h' => h'.field = h.field.swap

/-- The coordinates of the points of a collapse. -/
theorem collapsePoints_coordinate (y : Dot) (t : ℝ) (ht : 0 < t) (u : ConfigurationVector 0 1 0)
    (hu : 0 < u.1 0 0) (v : Fin (1 + 1)) :
    ((collapsePoints inverseData y t (0, u)).1 v).1 0 = t * if v = 0 then 1 else u.1 0 0 := by
  have h : (collapsePoints inverseData y t ((0 : Dot), u)).1 v =
      (𝓡∂ (0 + 1)).symm (t • boundaryRelative u v) := by
    show collapseBulk inverseData y t 0 (boundaryRelative u v) = _
    simp only [collapseBulk, extChartAt, chartAt_self_eq, mfld_simps]
    congr 1
    rw [show horizontalPart (boundaryRelative u v) = 0 from Subsingleton.elim _ _]
    erw [map_zero]
    ext i
    fin_cases i
    show ((0 : Ray).1 : EuclideanSpace ℝ (Fin (0 + 1))) 0 + t * (boundaryRelative u v 0 *
      (EuclideanSpace.single (0 : Fin (0 + 1)) (1 : ℝ)) 0 + 0) = t * boundaryRelative u v 0
    simp
    rfl
  have hr : boundaryRelative u v 0 = if v = 0 then 1 else u.1 0 0 := by
    fin_cases v <;> simp [boundaryRelative]
  rw [h, symm_apply_zero]
  · simp [hr]
  · simp only [PiLp.smul_apply, hr, smul_eq_mul]
    split_ifs <;> positivity

theorem boundaryFaceIntegrand_edge (t : ℝ) (ht : 0 < t) (y : Dot) (v : Fin 0 → Dot)
    (u : ConfigurationVector 0 1 0) (hu : 0 < u.1 0 0) :
    boundaryFaceIntegrand edgeInteraction inverseData [] (![false, true] : Fin (1 + 1) → Bool)
      (edgePartner ![false, true]) y v t u = if u.1 0 0 < 1 then -1 else 0 := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero,
    wedgeValue_nil]
  show (1 : ℝ) * (((show (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z => (collapsePoints (rayData Set.univ) y t z).1 1) (0, u))
      ((0 : EuclideanSpace ℝ (Fin 0)),
        ((Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin (0 + 1)) (-1 : ℝ)) :
          Fin 1 → EuclideanSpace ℝ (Fin (0 + 1))), (0 : Fin 0 → EuclideanSpace ℝ (Fin 0))))) 0 *
    ((if ((collapsePoints inverseData y t (0, u)).1 1).1 0 <
        ((collapsePoints inverseData y t (0, u)).1 0).1 0 then
      (((collapsePoints inverseData y t (0, u)).1 0).1 0)⁻¹ else 0) * 1)) = _
  rw [mfderiv_collapseBulk_second t ht y u hu, collapsePoints_coordinate y t ht u hu,
    collapsePoints_coordinate y t ht u hu]
  simp only [one_ne_zero, if_false, if_true, mul_one, mul_lt_iff_lt_one_right ht]
  split_ifs
  · simp [ht.ne']
  · simp

/-- The fibre of a collapse of two points in dimension one is a half line without a point. -/
theorem relativeDomain_pair : relativeDomain (n := 0) (k' := 1) 0 =
    (fun u : ConfigurationVector 0 1 0 => u.1 0 0) ⁻¹' (Set.Ioi 0 \ {1}) := by
  ext u
  have h1 : u.1 0 0 = 1 ↔ u.1 0 = EuclideanSpace.single 0 1 :=
    ⟨fun h => by ext i; fin_cases i; simpa using h, fun h => by rw [h]; simp⟩
  refine ⟨fun h => ⟨h.1 0, fun e => ?_⟩, fun h => ⟨fun v => ?_, fun a b hab => ?_,
    Function.injective_of_subsingleton _⟩⟩
  · exact absurd (h.2.1 (a₁ := 1) (a₂ := 0) (h1.1 e)) (by decide)
  · rw [Subsingleton.elim v 0]
    exact h.1
  · have h2 := mt h1.2 h.2
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab.symm h2
    · exact absurd hab h2
    · rfl

/-- The domain of the fibre integral is measurable. -/
theorem measurableSet_relativeDomain_pair :
    MeasurableSet (relativeDomain (n := 0) (k' := 1) 0) := by
  rw [relativeDomain_pair]
  exact (Continuous.measurable (by fun_prop)) (measurableSet_Ioi.diff (measurableSet_singleton 1))

/-- The integral over this fibre is one over the half line. -/
theorem integral_relativeDomain_pair (f : ℝ → ℝ) :
    ∫ u in relativeDomain (n := 0) (k' := 1) 0, f (u.1 0 0) = ∫ r in Set.Ioi 0, f r := by
  have hint : ∀ g : ℝ → ℝ, ∫ u : ConfigurationVector 0 1 0, g (u.1 0 0) = ∫ r, g r := fun g => by
    rw [Measure.volume_eq_prod]
    refine (integral_fun_fst (μ := (volume : Measure (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)))))
      (ν := (volume : Measure (Fin 0 → Dot))) fun w => g (w 0 0)).trans ?_
    rw [show (volume : Measure (Fin 0 → Dot)).real Set.univ = 1 by
      simp [Measure.real, volume_pi], one_smul]
    refine (((volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (0 + 1)))).integral_comp'
      fun w : EuclideanSpace ℝ (Fin (0 + 1)) => g (w 0)).trans ?_)
    refine (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).integral_comp'
      fun w : Fin 1 → ℝ => g (w 0)).trans ?_)
    exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g
  rw [← integral_indicator measurableSet_relativeDomain_pair, relativeDomain_pair]
  refine (hint ((Set.Ioi (0 : ℝ) \ {1}).indicator f)).trans ?_
  rw [integral_indicator (measurableSet_Ioi.diff (measurableSet_singleton 1))]
  exact setIntegral_congr_set (sdiff_null_ae_eq_self Real.volume_singleton)

/-- The signs of the collapse along the edge. -/
theorem sign_edge (y : Dot) :
    sortingSign (actionOrder edgeInteraction inverseData (![false, true] : Fin (1 + 1) → Bool) []
      (collapsedRank edgeInteraction inverseData ![false, true] [] (edgePartner ![false, true])
        HalfEdge.position)) = 1 ∧
      internalParity edgeInteraction inverseData [] (![false, true] : Fin (1 + 1) → Bool)
        (edgePartner ![false, true]) y = 1 :=
  ⟨by decide +kernel, rfl⟩

/-- **Two vertices collapsing along an edge**: the form `dx` at the second one and the inverse
distance of the first one from the end give the outward length of the interval between. -/
theorem boundaryFaceForm_edge (y : Dot) (v) :
    boundaryFaceForm edgeInteraction inverseData [] (![false, true] : Fin (1 + 1) → Bool)
      (edgePartner ![false, true]) (Manifold.Orientation.euclidean 0) false y v = -1 := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, by decide +kernel⟩]
  erw [formOfValues_zero_apply]
  have hI : ∫ u in relativeDomain (n := 0) (k' := 1) 0,
      Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun t =>
        boundaryFaceIntegrand edgeInteraction inverseData []
          (![false, true] : Fin (1 + 1) → Bool) (edgePartner ![false, true]) y
          (v : Fin 0 → Dot) t u) = -1 := by
    refine (setIntegral_congr_fun measurableSet_relativeDomain_pair fun u hu =>
      limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht =>
        boundaryFaceIntegrand_edge t ht y v u (hu.1 0))).trans
      ((integral_relativeDomain_pair fun r => if r < 1 then -1 else 0).trans ?_)
    have h1 : (fun r : ℝ => if r < 1 then (-1 : ℝ) else 0) =
      (Set.Iio 1).indicator fun _ => -1 := rfl
    rw [h1, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, setIntegral_const]
    simp
  erw [hI, (sign_edge y).1, (sign_edge y).2]
  simp [relativeSign, frameSign_euclidean]

/-- With `dx A⁰ B₁` at the first vertex, which fixes the scale, the form of the collapse is zero. -/
theorem boundaryFaceForm_edge_swap (y : Dot) (v) :
    boundaryFaceForm edgeInteraction inverseData [] (![true, false] : Fin (1 + 1) → Bool)
      (edgePartner ![true, false]) (Manifold.Orientation.euclidean 0) false y v = 0 := by
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, by decide +kernel⟩]
  erw [formOfValues_zero_apply]
  have hI : ∀ (t : ℝ) (u : ConfigurationVector 0 1 0), boundaryFaceIntegrand edgeInteraction
      inverseData [] (![true, false] : Fin (1 + 1) → Bool) (edgePartner ![true, false]) y
        (v : Fin 0 → Dot) t u = 0 := by
    intro t u
    have h0 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
          (collapsePoints inverseData y t z).1 0) (0, u) = 0 := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
          (collapsePoints inverseData y t z).1 0) =
        fun _ => collapseBulk inverseData y t 0 (EuclideanSpace.single 0 1) from
        funext fun z => congrArg (collapseBulk inverseData y t · _) (Subsingleton.elim z.1 0)]
      exact mfderiv_const
    unfold boundaryFaceIntegrand
    erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl]
    refine mul_eq_zero_of_left ?_ _
    show ((show (EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) →L[ℝ]
        EuclideanSpace ℝ (Fin (0 + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0) (𝓡∂ (0 + 1))
        (fun z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0 =>
          (collapsePoints inverseData y t z).1 0) (0, u)) _) 0 = 0
    rw [h0]
    rfl
  refine mul_eq_zero_of_right _ ?_
  refine (integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  exact limUnder_eq_of_eventually_eq (Filter.Eventually.of_forall fun t => hI t u)

/-- There is no field `B₀`. -/
theorem edgeField_ne (τ : Fin (1 + 1) → Bool) (h : HalfEdge edgeInteraction inverseData τ []) :
    h.field ≠ Sum.inr 0 := by
  obtain ⟨v, p⟩ | ⟨b, _⟩ := h
  · show edgeField (τ v) p ≠ Sum.inr 0
    change Fin (bif τ v then 2 else 1) at p
    revert p
    cases τ v <;> decide
  · exact Fin.elim0 (show Fin 0 from b)

/-- The fields at two different vertices are all different. -/
theorem edgeField_injective {τ : Fin (1 + 1) → Bool} (hτ : τ 0 ≠ τ 1)
    (h h' : HalfEdge edgeInteraction inverseData τ []) (e : h.field = h'.field) : h = h' := by
  obtain rfl | rfl : τ = ![false, true] ∨ τ = ![true, false] := by
    revert τ; decide
  · revert h h'; decide +kernel
  · revert h h'; decide +kernel

/-- A subgraph that may collapse lies on the `B`-part, its two vertices are not both `dx A⁰ B₁`,
and every insertion is joined to its partner. -/
theorem eq_edgePartner {τ : Fin (1 + 1) → Bool} {inA : Bool}
    {P : HalfEdge edgeInteraction inverseData τ [] →
      Option (HalfEdge edgeInteraction inverseData τ [])}
    (hP : IsCollapsedGraph edgeInteraction inverseData τ [] inA P) :
    inA = false ∧ τ ≠ ![true, true] ∧ P = edgePartner τ := by
  have hswap : ∀ h h' : HalfEdge edgeInteraction inverseData τ [],
      P h = some h' → h'.field = h.field.swap := by
    intro h h' e
    obtain ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩, -⟩ := hP.1 h h' e <;> rw [h1, h2] <;> rfl
  have hA : ∀ h : HalfEdge edgeInteraction inverseData τ [], h.field = Sum.inl 0 → P h = none :=
    fun h hf => Option.eq_none_iff_forall_ne_some.2 fun h' e =>
      edgeField_ne τ h' ((hswap h h' e).trans (by rw [hf]; rfl))
  have hfalse : ∀ h : HalfEdge edgeInteraction inverseData τ [], P h = none →
      (∃ i, h.field = Sum.inl i) → inA = false := fun h e ⟨i, hi⟩ => by
    obtain ⟨j, hj⟩ := hP.2 h e
    cases inA with
    | false => rfl
    | true => exact absurd (hi.symm.trans hj) Sum.inl_ne_inr
  have hmixed : ∀ a b c : HalfEdge edgeInteraction inverseData τ [], a.field = Sum.inl 0 →
      b.field = Sum.inr 1 → c.field = Sum.inl 1 → (∀ h, h.field = Sum.inl 1 → h = c) →
      (∀ h, h = a ∨ h = b ∨ h = c) → edgePartner τ a = none → edgePartner τ b = some c →
      edgePartner τ c = some b → inA = false ∧ P = edgePartner τ := by
    intro a b c ha hb hc huniq hall pa pb pc
    have h0 := hfalse a (hA a ha) ⟨0, ha⟩
    cases e : P b with
    | none =>
        obtain ⟨j, hj⟩ := hP.2 b e
        rw [h0, hb] at hj
        exact absurd hj Sum.inr_ne_inl
    | some h' =>
        obtain rfl := huniq h' ((hswap b h' e).trans (by rw [hb]; rfl))
        refine ⟨h0, funext fun h => ?_⟩
        obtain rfl | rfl | rfl := hall h
        · rw [hA _ ha, pa]
        · rw [e, pb]
        · rw [(hP.1 _ _ e).1, pc]
  obtain rfl | rfl | rfl | rfl : τ = ![false, false] ∨ τ = ![true, true] ∨ τ = ![false, true] ∨
      τ = ![true, false] := by
    clear * -
    revert τ; decide
  · have h1 : ∀ h : HalfEdge edgeInteraction inverseData ![false, false] [],
        h.field = Sum.inl 1 ∧ edgePartner ![false, false] h = none := by decide +kernel
    have hnone : ∀ h, P h = none := fun h => Option.eq_none_iff_forall_ne_some.2 fun h' e =>
      Sum.inl_ne_inr ((h1 h').1.symm.trans ((hswap h h' e).trans (by rw [(h1 h).1]; rfl)))
    exact ⟨hfalse (Sum.inl ⟨0, (0 : Fin 1)⟩) (hnone _) ⟨1, rfl⟩, by decide,
      funext fun h => (hnone h).trans (h1 h).2.symm⟩
  · exfalso
    have h0 := hfalse (Sum.inl ⟨0, (0 : Fin 2)⟩) (hA _ rfl) ⟨0, rfl⟩
    cases e : P (Sum.inl ⟨0, (1 : Fin 2)⟩) with
    | none =>
        obtain ⟨j, hj⟩ := hP.2 _ e
        rw [h0] at hj
        exact absurd hj Sum.inr_ne_inl
    | some h' =>
        exact (by decide +kernel : ∀ g : HalfEdge edgeInteraction inverseData ![true, true] [],
          g.field ≠ Sum.inl 1) h' (hswap _ h' e)
  · obtain ⟨h1, h2⟩ := hmixed (Sum.inl ⟨1, (0 : Fin 2)⟩) (Sum.inl ⟨1, (1 : Fin 2)⟩)
      (Sum.inl ⟨0, (0 : Fin 1)⟩) rfl rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨h1, by decide, h2⟩
  · obtain ⟨h1, h2⟩ := hmixed (Sum.inl ⟨0, (0 : Fin 2)⟩) (Sum.inl ⟨0, (1 : Fin 2)⟩)
      (Sum.inl ⟨1, (0 : Fin 1)⟩) rfl rfl rfl (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    exact ⟨h1, by decide, h2⟩

/-- The vertices `A¹` and `dx A⁰ B₁` may collapse along their edge. -/
theorem isCollapsedGraph_edgePartner :
    IsCollapsedGraph edgeInteraction inverseData (![false, true] : Fin (1 + 1) → Bool) [] false
      (edgePartner ![false, true]) := by
  have hp : ∀ h h' : HalfEdge edgeInteraction inverseData ![false, true] [],
      edgePartner ![false, true] h = some h' →
        edgePartner ![false, true] h' = some h ∧ h'.field = h.field.swap ∧
          h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 1))) ≠
            h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 1))) := by
    decide +kernel
  refine ⟨fun h h' e => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hp h h' e
    refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
    cases hf : h.field with
    | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
    | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩
  · decide +kernel

/-- The external fields of the possible collapses. -/
theorem externalWord_edgePartner :
    externalWord edgeInteraction inverseData (![false, true] : Fin (1 + 1) → Bool) []
        (edgePartner ![false, true]) = [0] ∧
      externalWord edgeInteraction inverseData (![false, false] : Fin (1 + 1) → Bool) []
        (edgePartner ![false, false]) = [1, 1] ∧
      externalWord edgeInteraction inverseData (![true, false] : Fin (1 + 1) → Bool) []
        (edgePartner ![true, false]) = [0] := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-! ### Convergence of the faces -/

/-- Data on the half line whose propagator is a function of the coordinates of the two points. -/
@[reducible] def kernelData (f : ℝ → ℝ → ℝ) : GaugeData 0 Ray Dot where
  incl := fun _ => 0
  aPart := ∅
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta p := ContinuousAlternatingMap.constOfIsEmpty ℝ
    (EuclideanSpace ℝ (Fin (0 + 1)) × EuclideanSpace ℝ (Fin (0 + 1))) (Fin 0)
    (f (p.1.1 0) (p.2.1 0))

/-- The join of the vertices `A¹` and `dx A⁰ B₁` by their edge. -/
def kernelJoin (f : ℝ → ℝ → ℝ) (h : HalfEdge edgeInteraction (kernelData f)
      (![false, true] : Fin (1 + 1) → Bool) []) :
    Option (HalfEdge edgeInteraction (kernelData f) (![false, true] : Fin (1 + 1) → Bool) []) :=
  (insertionList edgeInteraction (kernelData f) _ []).find? fun h' => h'.field = h.field.swap

/-- The integrand of the collapse of these two vertices. -/
def kernelIntegrand (f : ℝ → ℝ → ℝ) {q : ℕ} (y : Dot) (v : Fin q → Dot) (t : ℝ)
    (u : ConfigurationVector 0 1 0) : ℝ :=
  boundaryFaceIntegrand edgeInteraction (kernelData f) [] (![false, true] : Fin (1 + 1) → Bool)
    (kernelJoin f) y v t u

/-- The integrand at scale `t` in terms of the propagator. -/
theorem kernelIntegrand_eq (f : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 < t) (y : Dot) (v : Fin 0 → Dot)
    {u : ConfigurationVector 0 1 0} (hu : 0 < u.1 0 0) :
    kernelIntegrand f y v t u = -(t * f t (t * u.1 0 0)) := by
  unfold kernelIntegrand boundaryFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero,
    wedgeValue_nil]
  have hp : ∀ w, ((collapsePoints (kernelData f) y t (0, u)).1 w).1 0 =
      t * if w = 0 then 1 else u.1 0 0 := collapsePoints_coordinate y t ht u hu
  have hd : ∀ z : EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0,
      (collapseDeriv (kernelData f) y t (0, u) z).1 1 0 = t * z.2.1 0 0 := fun z =>
    congrArg (fun x : EuclideanSpace ℝ (Fin (0 + 1)) => x 0)
      (DFunLike.congr_fun (mfderiv_collapseBulk_second t ht y u hu) z)
  show 1 * ((collapseDeriv (kernelData f) y t (0, u) ((Fin.append (fun i => (v i, 0)) fun i =>
    (0, relativeFrame i) : Fin (0 + 1) → EuclideanSpace ℝ (Fin 0) × ConfigurationVector 0 1 0)
      0)).1 1 0 * (f (((collapsePoints (kernelData f) y t (0, u)).1 0).1 0)
        (((collapsePoints (kernelData f) y t (0, u)).1 1).1 0) * 1)) = _
  rw [hd, hp, hp]
  show 1 * (t * (EuclideanSpace.single (0 : Fin (0 + 1)) (-1 : ℝ)) 0 * _) = _
  simp

/-- In positive degree the integrand is zero. -/
theorem kernelIntegrand_eq_zero (f : ℝ → ℝ → ℝ) {q : ℕ} (hq : q ≠ 0) (y : Dot) (v : Fin q → Dot)
    (t : ℝ) (u : ConfigurationVector 0 1 0) : kernelIntegrand f y v t u = 0 :=
  dif_neg fun h => hq (Nat.add_right_cancel ((show 0 + 1 = q + 1 from h).symm))

/-- The relative coordinate of the second point preserves the measure. -/
theorem measurePreserving_coordinate :
    MeasurePreserving (fun u : ConfigurationVector 0 1 0 => u.1 0 0) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 0 → Dot)) := ⟨by simp [volume_pi]⟩
  exact (volume_preserving_funUnique (Fin 1) ℝ).comp
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).comp
      ((volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (0 + 1)))).comp
        measurePreserving_fst))

/-- A property of the relative coordinate holds almost everywhere on the fibre if it does so on the
half line. -/
theorem ae_relativeDomain_pair_iff {p : ℝ → Prop} (hp : MeasurableSet {r | p r}) :
    (∀ᵐ u ∂volume.restrict (relativeDomain (n := 0) (k' := 1) 0), p (u.1 0 0)) ↔
      ∀ᵐ r ∂volume.restrict (Set.Ioi (0 : ℝ)), p r := by
  have hs : MeasurableSet (Set.Ioi (0 : ℝ) \ {1}) :=
    measurableSet_Ioi.diff (measurableSet_singleton 1)
  have h := measurePreserving_coordinate.restrict_preimage hs
  rw [relativeDomain_pair, ← Measure.restrict_congr_set (sdiff_null_ae_eq_self
    Real.volume_singleton : (Set.Ioi (0 : ℝ) \ {1} : Set ℝ) =ᵐ[volume] Set.Ioi 0), ← h.map_eq]
  exact (ae_map_iff h.measurable.aemeasurable hp).symm

/-- For a propagator of the order of an inverse distance the integrand has a limit, and the face
converges if and only if that limit is integrable. -/
theorem boundaryFaceConverges_kernel_iff {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hg : Measurable g)
    (hf : ∀ t r, 0 < t → 0 < r → t * f t (t * r) = g r) :
    BoundaryFaceConverges edgeInteraction (kernelData f) [] (![false, true] : Fin (1 + 1) → Bool)
      (kernelJoin f) ↔ IntegrableOn g (Set.Ioi 0) := by
  have hD := measurableSet_relativeDomain_pair
  have ht : ∀ (y : Dot) (v : Fin 0 → Dot) {u : ConfigurationVector 0 1 0}, 0 < u.1 0 0 →
      Filter.Tendsto (fun t => kernelIntegrand f y v t u) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (-g (u.1 0 0))) := fun y v u hu =>
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => by
      rw [← hf t _ ht hu, ← kernelIntegrand_eq f ht y v hu])
  have hi : ∀ (y : Dot) (v : Fin 0 → Dot), IntegrableOn (fun u => Filter.limUnder
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => kernelIntegrand f y v t u)
          (relativeDomain (n := 0) (k' := 1) 0) ↔ IntegrableOn g (Set.Ioi 0) := fun y v => by
    have hs : MeasurableSet (Set.Ioi (0 : ℝ) \ {1}) :=
      measurableSet_Ioi.diff (measurableSet_singleton 1)
    rw [integrableOn_congr_fun (g := (fun r => -g r) ∘ fun u : ConfigurationVector 0 1 0 => u.1 0 0)
      (fun u hu => (ht y v (hu.1 0)).limUnder_eq) hD, relativeDomain_pair]
    refine ((measurePreserving_coordinate.restrict_preimage hs).integrable_comp
      hg.neg.aestronglyMeasurable).trans (integrable_neg_iff.trans ?_)
    exact integrableOn_congr_set_ae (sdiff_null_ae_eq_self Real.volume_singleton)
  refine ⟨fun h => (hi 0 0).1 (h 0 0 0).2, fun h y q v => ?_⟩
  obtain rfl | hq := eq_or_ne q 0
  · exact ⟨(ae_restrict_iff' hD).2 (Filter.Eventually.of_forall fun u hu => ⟨_, ht y v (hu.1 0)⟩),
      (hi y v).2 h⟩
  · have h0 := kernelIntegrand_eq_zero f hq y v
    exact ⟨Filter.Eventually.of_forall fun u =>
        ⟨0, tendsto_const_nhds.congr fun t => (h0 t u).symm⟩,
      integrableOn_zero.congr_fun (fun u _ => Eq.symm (limUnder_eq_of_eventually_eq
        (Filter.Eventually.of_forall fun t => h0 t u))) hD⟩

/-- The face of the inverse distance converges. -/
theorem boundaryFaceConverges_edge :
    BoundaryFaceConverges edgeInteraction inverseData [] (![false, true] : Fin (1 + 1) → Bool)
      (edgePartner ![false, true]) := by
  refine (boundaryFaceConverges_kernel_iff (f := fun a b => if b < a then a⁻¹ else 0)
    (g := (Set.Iio 1).indicator 1) (measurable_one.indicator measurableSet_Iio)
      fun t r ht _ => ?_).2 ?_
  · simp only [mul_lt_iff_lt_one_right ht, Set.indicator, Set.mem_Iio, Pi.one_apply]
    split_ifs
    · exact mul_inv_cancel₀ ht.ne'
    · exact mul_zero t
  · refine (integrable_indicator_iff measurableSet_Iio).2 ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
      Set.Ioi_inter_Iio]
    exact integrableOn_const (by simp)

/-- It does not converge where the limit falls off too slowly. -/
theorem not_boundaryFaceConverges_tail :
    ¬ BoundaryFaceConverges edgeInteraction (kernelData fun _ b => b⁻¹) []
      (![false, true] : Fin (1 + 1) → Bool) (kernelJoin fun _ b => b⁻¹) :=
  fun h => not_integrableOn_Ioi_inv ((boundaryFaceConverges_kernel_iff measurable_inv
    fun t r ht hr => by field_simp).1 h)

/-- It does not converge where the integrand grows without bound at scale zero. -/
theorem not_boundaryFaceConverges_pole :
    ¬ BoundaryFaceConverges edgeInteraction (kernelData fun a b => if b < a then (a ^ 2)⁻¹ else 0)
      [] (![false, true] : Fin (1 + 1) → Bool)
        (kernelJoin fun a b => if b < a then (a ^ 2)⁻¹ else 0) := by
  intro h
  have h1 : ∀ᵐ u ∂volume.restrict (relativeDomain (n := 0) (k' := 1) 0), 1 ≤ u.1 0 0 := by
    filter_upwards [(h 0 0 0).1, ae_restrict_mem measurableSet_relativeDomain_pair]
      with u ⟨c, hc⟩ hu
    by_contra hlt
    refine not_tendsto_nhds_of_tendsto_atBot ((Filter.tendsto_neg_atTop_atBot.comp
      tendsto_inv_nhdsGT_zero).congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)) c hc
    refine Eq.trans ?_ (kernelIntegrand_eq _ ht 0 0 (hu.1 0)).symm
    simp only [Function.comp_apply]
    rw [if_pos (mul_lt_of_lt_one_right ht (not_le.1 hlt))]
    have : t ≠ 0 := ne_of_gt (Set.mem_Ioi.1 ht)
    field_simp
  have h2 := (ae_restrict_iff' measurableSet_Ioi).1
    ((ae_relativeDomain_pair_iff measurableSet_Ici).1 h1)
  have h3 : volume (Set.Ioo (0 : ℝ) 1) = 0 := measure_mono_null
    (t := {r | ¬(r ∈ Set.Ioi (0 : ℝ) → 1 ≤ r)}) (fun r hr h => (h hr.1).not_gt hr.2) h2
  simp at h3

/-- **The two sides of a point count with opposite signs**: where nothing depends on the side, as
for two constants in dimension one, the fibre integral is zero. -/
theorem hiddenFaceIntegral_const (c : ℝ) (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral (sourceInteraction c) (rayData Set.univ) (fun _ : Fin (0 + 2) => ())
      (fun _ => none) onePoint v = 0 := by
  have h : ∀ ε t u, hiddenFaceIntegrand (sourceInteraction c) (rayData Set.univ)
      (fun _ : Fin (0 + 2) => ()) (fun _ => none) onePoint ε v t u = c * c := fun ε t u => by
    unfold hiddenFaceIntegrand
    erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_nil]
    exact congrArg (c * ·) (mul_one c)
  simp only [hiddenFaceIntegral, h, tendsto_const_nhds.limUnder_eq, setIntegral_const,
    volume_interiorDomain 1 one_ne_zero, volume_interiorDomain (-1) (by norm_num), sub_self]

/-! ### Hidden faces of three points -/

/-- A point of a collapse inside a half space whose relative position is an affine function of the
fibre coordinates: its place and its movement. -/
theorem interiorPoints_affine {n j : ℕ} (x : EuclideanHalfSpace (n + 1)) (ε t : ℝ)
    (u : ConfigurationVector n j 1) (v : Fin (j + 2)) (b : EuclideanSpace ℝ (Fin (n + 1)))
    (L : ConfigurationVector n j 1 →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hL : ∀ w, interiorRelative ε w v = b + L w) (h0 : 0 < (x.1 + t • (b + L u)) 0) :
    (interiorPoints x ε t (0, u) v).1 = x.1 + t • (b + L u) ∧
    (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) (𝓡∂ (n + 1))
        (fun z => interiorPoints x ε t z v) (0, u)) =
      ContinuousLinearMap.fst ℝ _ _ + t • L.comp (ContinuousLinearMap.snd ℝ _ _) := by
  set D : (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.fst ℝ _ _ + t • L.comp (ContinuousLinearMap.snd ℝ _ _) with hD
  have hf : (fun z => interiorPoints x ε t z v) =
      fun z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 =>
        (𝓡∂ (n + 1)).symm (x.1 + t • b + D z) := by
    funext z
    simp only [interiorPoints, extChartAt, chartAt_self_eq, mfld_simps]
    rw [hL, hD]
    congr 1
    simp only [add_apply, ContinuousLinearMap.coe_fst',
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      smul_add]
    show x.1 + z.1 + _ = _
    abel
  have hright : ∀ z : EuclideanSpace ℝ (Fin (n + 1)), 0 ≤ z 0 → ((𝓡∂ (n + 1)).symm z).1 = z :=
    fun z hz => (𝓡∂ (n + 1)).right_inv (by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)
  have hc : x.1 + t • b + D (0, u) = x.1 + t • (b + L u) := by
    simp [hD, smul_add, add_assoc]
  refine ⟨?_, ?_⟩
  · rw [congrFun hf (0, u), hright _ (hc ▸ h0.le), hc]
  have hw : ∀ᶠ z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 in nhds (0, u),
      ((𝓡∂ (n + 1)).symm (x.1 + t • b + D z)).1 = x.1 + t • b + D z := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 =>
        (x.1 + t • b + D z) 0 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds
      (show (0 : ℝ) < (x.1 + t • b + D (0, u)) 0 from hc ▸ h0)] with z hz
    exact hright _ (le_of_lt hz)
  have hd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 =>
      ((𝓡∂ (n + 1)).symm (x.1 + t • b + D z)).1) D (0, u) :=
    (D.hasFDerivAt.const_add _).congr_of_eventuallyEq hw
  have hm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1)
      (𝓡∂ (n + 1)) (fun z => interiorPoints x ε t z v) (0, u) := by
    rw [hf, mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (n + 1)).continuous_symm.comp (continuous_const.add D.continuous)).continuousAt,
      ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv, hf]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

/-- The points of a collapse of three points at `1`: their places and movements. -/
theorem interiorPoints_three {ε t : ℝ} {u : ConfigurationVector 0 1 1} (h1 : |t * ε| < 1)
    (h2 : |t * u.1 0 0| < 1) (w : Fin (1 + 2)) :
    (interiorPoints onePoint ε t (0, u) w).1 0 =
        1 + t * (if w = 0 then 0 else if w = 1 then ε else u.1 0 0) ∧
      ∀ z, (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z w) (0, u)) z =
        z.1 + t • if w = 2 then z.2.1 0 else 0 := by
  have hE : ∀ (b : EuclideanSpace ℝ (Fin (0 + 1)))
      (L : ConfigurationVector 0 1 1 →L[ℝ] EuclideanSpace ℝ (Fin (0 + 1))),
      (∀ u, interiorRelative ε u w = b + L u) → |t * (b + L u) 0| < 1 →
      (interiorPoints onePoint ε t (0, u) w).1 0 = 1 + t * (b + L u) 0 ∧
      ∀ z, (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z w) (0, u)) z = z.1 + t • L z.2 := by
    intro b L hL h
    obtain ⟨e1, e2⟩ := interiorPoints_affine onePoint ε t u w b L hL (by
      show 0 < onePoint.1 0 + t * (b + L u) 0
      linarith [(abs_lt.1 h).1, show onePoint.1 0 = 1 from rfl])
    exact ⟨congrArg (fun z : EuclideanSpace ℝ (Fin (0 + 1)) => z 0) e1, DFunLike.congr_fun e2⟩
  fin_cases w
  · obtain ⟨e1, e2⟩ := hE 0 0 (fun _ => (add_zero _).symm) (by simp)
    exact ⟨by simpa using e1, fun z => by simpa using e2 z⟩
  · obtain ⟨e1, e2⟩ := hE (EuclideanSpace.single 0 ε) 0
      (fun u => by ext i; fin_cases i; simp [interiorRelative]) (by simpa using h1)
    exact ⟨by simpa using e1, fun z => by simpa using e2 z⟩
  · obtain ⟨e1, e2⟩ := hE 0
      ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun u => (zero_add _).symm) (by simpa using h2)
    exact ⟨by simpa using e1, fun z => by simpa using e2 z⟩

/-- Two vertices of the interaction `A¹ + dx A⁰ B₁` have at most one edge, so that none of their
faces counts. -/
theorem hiddenFaceTotal_edge_two (f : ℝ → ℝ → ℝ) (w : List (Fin 2 ⊕ Fin 2)) (x : Ray) {q : ℕ}
    (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceTotal edgeInteraction (kernelData f) 0 w x v = 0 := by
  classical
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ => ?_
  obtain ⟨-, hjoin, hcount⟩ := Finset.mem_filter.1 hQ
  refine absurd (hcount.resolve_left (by norm_num)) (not_le.2 ?_)
  have hsub : (Finset.univ.filter fun h => (Q h).isSome) ⊆
      Finset.univ.image fun v : Fin (0 + 2) =>
        (Sum.inl ⟨v, (⟨edgeInteraction.arity (τ v) - 1, by cases τ v <;> decide⟩ :
          Fin (edgeInteraction.arity (τ v)))⟩ :
          HalfEdge edgeInteraction (kernelData f) τ []) := by
    intro h hh
    obtain ⟨h', e⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hh).2
    have h1 : ∀ g g' : HalfEdge edgeInteraction (kernelData f) τ [], g.CanJoin g' →
        g.field ≠ Sum.inl 0 := by
      rintro g (⟨v', p⟩ | ⟨b, _⟩) ⟨⟨i, hi, hi'⟩ | ⟨i, hi, -⟩, -⟩ h0
      · obtain rfl : 0 = i := Sum.inl.inj (h0.symm.trans hi)
        change edgeField (τ v') p = _ at hi'
        revert p
        cases τ v' <;> intro p <;> fin_cases p <;> simp [edgeField]
      · exact absurd (h0.symm.trans hi) (by simp)
      · exact Fin.elim0 (show Fin 0 from b)
      · exact Fin.elim0 (show Fin 0 from b)
    have h2 := h1 h h' (hjoin h h' e).2
    rcases h with ⟨v, p⟩ | ⟨b, _⟩
    · refine Finset.mem_image.2 ⟨v, Finset.mem_univ _, congrArg Sum.inl (Sigma.ext rfl
        (heq_of_eq (Fin.ext ?_)))⟩
      change edgeField (τ v) p ≠ _ at h2
      show edgeInteraction.arity (τ v) - 1 = (p : ℕ)
      clear e hh
      revert p
      cases τ v <;> intro p <;> fin_cases p <;> simp [edgeField]
    · exact Fin.elim0 (show Fin 0 from b)
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle
  unfold internalEdgeCount
  omega

/-- A propagator on the half line with a singularity where both points are `1`. -/
def coneKernel (a b : ℝ) : ℝ := (a - 1) / ((a - 1) ^ 2 + (b - 1) ^ 2)

/-- The insertions of the three vertices `A¹`, `A¹` and `dx A⁰ B₁`. -/
abbrev ThreeInsertions : Type :=
  HalfEdge edgeInteraction (kernelData coneKernel) (![false, false, true] : Fin (1 + 2) → Bool) []

/-- The field `A¹` at the vertex `i`. -/
def threeStart (i : Fin 2) : ThreeInsertions :=
  match i with
  | 0 => Sum.inl ⟨(0 : Fin 3), (0 : Fin 1)⟩
  | 1 => Sum.inl ⟨(1 : Fin 3), (0 : Fin 1)⟩

/-- The field `B₁`. -/
def threeEnd : ThreeInsertions := Sum.inl ⟨(2 : Fin 3), (1 : Fin 2)⟩

/-- The join of the field `A¹` at the vertex `i` with `B₁`. -/
def threeJoin (i : Fin 2) (h : ThreeInsertions) : Option ThreeInsertions :=
  if h = threeStart i then some threeEnd else if h = threeEnd then some (threeStart i) else none

/-- These are the only joins without `B₁` outside. -/
theorem eq_threeJoin (Q : ThreeInsertions → Option ThreeInsertions)
    (hQ : IsJoining edgeInteraction (kernelData coneKernel) ![false, false, true] [] Q)
    (hB : Q threeEnd ≠ none) : ∃ i, Q = threeJoin i := by
  have hB' : ∀ h : ThreeInsertions, (∃ i, h.field = Sum.inr i) → h = threeEnd := by decide +kernel
  have hA' : ∀ h : ThreeInsertions, h.field = Sum.inl 1 → ∃ i, h = threeStart i := by
    decide +kernel
  have hE : (threeEnd : ThreeInsertions).field = Sum.inr 1 := by decide +kernel
  have hS : ∀ i, (threeStart i : ThreeInsertions).field = Sum.inl 1 := by decide +kernel
  obtain ⟨h', e⟩ := Option.ne_none_iff_exists'.1 hB
  obtain ⟨e', ⟨i, h1, -⟩ | ⟨i, h1, h2⟩, -⟩ := hQ _ _ e
  · exact absurd (hE.symm.trans h1) (by simp)
  obtain rfl : 1 = i := Sum.inr.inj (hE.symm.trans h1)
  obtain ⟨k, rfl⟩ := hA' h' h2
  refine ⟨k, funext fun h => ?_⟩
  unfold threeJoin
  split_ifs with hs he
  · rw [hs, e']
  · rw [he, e]
  · cases eq : Q h with
    | none => rfl
    | some g =>
      obtain ⟨eg, ⟨i, -, h2⟩ | ⟨i, h1, -⟩, -⟩ := hQ _ _ eq
      · rw [hB' g ⟨i, h2⟩, e] at eg
        exact absurd (Option.some.inj eg).symm hs
      · exact absurd (hB' h ⟨i, h1⟩) he

/-- They have one edge. -/
theorem internalEdgeCount_threeJoin (i : Fin 2) :
    internalEdgeCount edgeInteraction (kernelData coneKernel) ![false, false, true] []
      (threeJoin i) = 1 := by
  revert i
  decide +kernel

/-- Both are joins. -/
theorem isJoining_threeJoin (i : Fin 2) :
    IsJoining edgeInteraction (kernelData coneKernel) ![false, false, true] [] (threeJoin i) := by
  have hp : ∀ (i : Fin 2) (h h' : ThreeInsertions), threeJoin i h = some h' →
      threeJoin i h' = some h ∧ h'.field = h.field.swap ∧
        h.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 2))) ≠
          h'.elim Sigma.fst (fun g => (Fin.elim0 (show Fin 0 from g.1) : Fin (1 + 2))) := by
    decide +kernel
  intro h h' e
  obtain ⟨h1, h2, h3⟩ := hp i h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by subst hg hg'; exact h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- The fibre of a collapse of three points inside a line is a line without two points. -/
theorem integral_interiorDomain_three {ε : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ) :
    ∫ u in interiorDomain (n := 0) (j := 1) ε, f (u.1 0 0) = ∫ s, f s := by
  have hD : interiorDomain (n := 0) (j := 1) ε =
      (fun u : ConfigurationVector 0 1 1 => u.1 0 0) ⁻¹' ({0, ε} : Set ℝ)ᶜ := by
    ext u
    have hr : ∀ v : Fin (1 + 2), interiorRelative ε u v 0 =
        if v = 0 then 0 else if v = 1 then ε else u.1 0 0 := fun v => by
      fin_cases v <;> rfl
    have hi : Function.Injective (interiorRelative ε u) ↔
        Function.Injective fun v : Fin (1 + 2) => interiorRelative ε u v 0 :=
      ⟨fun h a b hab => h (PiLp.ext fun i => by fin_cases i; exact hab),
        fun h a b hab => h (congrArg (fun z : EuclideanSpace ℝ (Fin (0 + 1)) => z 0) hab)⟩
    refine hi.trans ?_
    simp only [hr, Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or]
    refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_⟩, fun h a b hab => ?_⟩
    · exact absurd (h (a₁ := (2 : Fin 3)) (a₂ := (0 : Fin 3)) (by simpa using h0)) (by decide)
    · exact absurd (h (a₁ := (2 : Fin 3)) (a₂ := (1 : Fin 3)) (by simpa using h0)) (by decide)
    · fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hdot : (volume : Measure Dot) Set.univ = 1 := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    simp [volume_pi]
  have hint : ∀ g : ℝ → ℝ, ∫ u : ConfigurationVector 0 1 1, g (u.1 0 0) = ∫ r, g r := fun g => by
    rw [Measure.volume_eq_prod]
    refine (integral_fun_fst (μ := (volume : Measure (Fin 1 → EuclideanSpace ℝ (Fin (0 + 1)))))
      (ν := (volume : Measure (Fin 1 → Dot))) fun w => g (w 0 0)).trans ?_
    rw [show (volume : Measure (Fin 1 → Dot)).real Set.univ = 1 by
      simp [Measure.real, volume_pi, Measure.pi_univ, hdot], one_smul]
    refine (((volume_preserving_funUnique (Fin 1) (EuclideanSpace ℝ (Fin (0 + 1)))).integral_comp'
      fun w : EuclideanSpace ℝ (Fin (0 + 1)) => g (w 0)).trans ?_)
    refine (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).integral_comp'
      fun w : Fin 1 → ℝ => g (w 0)).trans ?_)
    exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g
  have hs : MeasurableSet ({0, ε} : Set ℝ)ᶜ := (Set.toFinite _).measurableSet.compl
  rw [hD, ← integral_indicator (hs.preimage (Continuous.measurable (by fun_prop)))]
  refine (hint (({0, ε} : Set ℝ)ᶜ.indicator f)).trans ?_
  rw [integral_indicator hs]
  refine (setIntegral_congr_set (ae_eq_univ.2 ?_)).trans setIntegral_univ
  rw [compl_compl]
  exact (Set.toFinite _).measure_zero _

/-- The integrand of the collapse of the three vertices. -/
theorem hiddenFaceIntegrand_three (i : Fin 2) (ε t : ℝ) (u : ConfigurationVector 0 1 1)
    (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) (h1 : |t * ε| < 1) (h2 : |t * u.1 0 0| < 1) :
    hiddenFaceIntegrand edgeInteraction (kernelData coneKernel) ![false, false, true]
      (threeJoin i) onePoint ε v t u =
        t * coneKernel (1 + t * if i = 0 then 0 else ε) (1 + t * u.1 0 0) := by
  have hd := (interiorPoints_three h1 h2 2).2 (0, (Pi.single 0 (EuclideanSpace.single 0 1), 0))
  have hp := fun w => (interiorPoints_three h1 h2 w).1
  unfold hiddenFaceIntegrand
  have hv : ∀ w : Fin (1 + 2), (1 : ℝ) * (1 * (
      (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (0 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
          (fun z => interiorPoints onePoint ε t z (2 : Fin (1 + 2))) (0, u))
            (0, (Pi.single 0 (EuclideanSpace.single 0 1), 0)) 0 *
      (coneKernel ((interiorPoints onePoint ε t (0, u) w).1 0)
        ((interiorPoints onePoint ε t (0, u) (2 : Fin (1 + 2))).1 0) * 1))) =
      t * coneKernel (1 + t * if w = 0 then 0 else if w = 1 then ε else u.1 0 0)
        (1 + t * u.1 0 0) := by
    intro w
    rw [hd, hp, hp]
    simp
  fin_cases i
  · erw [wedgeValue_cons_zero, wedgeValue_cons_zero,
      wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero, wedgeValue_nil]
    exact (hv 0).trans (by simp)
  · erw [wedgeValue_cons_zero, wedgeValue_cons_zero,
      wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_cons_zero, wedgeValue_nil]
    exact (hv 1).trans (by simp)

/-- The face at which the `A¹` at the vertex `i` is joined. -/
theorem hiddenFaceIntegral_three (i : Fin 2) (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral edgeInteraction (kernelData coneKernel) ![false, false, true]
      (threeJoin i) onePoint v = if i = 0 then 0 else 2 * Real.pi := by
  have hlim : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ u : ConfigurationVector 0 1 1,
      (Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
        hiddenFaceIntegrand edgeInteraction (kernelData coneKernel) ![false, false, true]
          (threeJoin i) onePoint ε v t u) = if i = 0 then 0 else ε * (1 + u.1 0 0 ^ 2)⁻¹ := by
    intro ε hε u
    refine limUnder_eq_of_eventually_eq ?_
    have hsmall : ∀ s : ℝ, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t * s| < 1 := fun s => by
      have hc : ContinuousAt (fun t : ℝ => |t * s|) 0 := by fun_prop
      exact nhdsWithin_le_nhds (hc.eventually_lt continuousAt_const (by simp))
    filter_upwards [hsmall ε, hsmall (u.1 0 0), self_mem_nhdsWithin] with t h1 h2 (ht : 0 < t)
    rw [hiddenFaceIntegrand_three i ε t u v h1 h2]
    split_ifs with hi
    · simp [coneKernel]
    · have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      have hs : 0 < 1 + u.1 0 0 ^ 2 := by positivity
      rw [coneKernel]
      have h3 : (1 + t * ε - 1) ^ 2 + (1 + t * u.1 0 0 - 1) ^ 2 = t ^ 2 * (1 + u.1 0 0 ^ 2) := by
        linear_combination t ^ 2 * hε2
      rw [h3]
      field_simp
      ring
  unfold hiddenFaceIntegral
  simp only [hlim 1 (Or.inl rfl), hlim (-1) (Or.inr rfl)]
  split_ifs with hi
  · simp
  · rw [integral_interiorDomain_three one_ne_zero fun s => 1 * (1 + s ^ 2)⁻¹,
      integral_interiorDomain_three (by norm_num) fun s => -1 * (1 + s ^ 2)⁻¹, integral_const_mul,
      integral_const_mul, integral_univ_inv_one_add_sq]
    ring

/-- Small multiples of a number are small. -/
theorem eventually_abs_mul_lt (s : ℝ) : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t * s| < 1 :=
  nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun t : ℝ => |t * s|) 0).eventually_lt
    continuousAt_const (by simp))

/-- Unless `dx` stands at the third vertex alone, the face is zero: the other two do not move. -/
theorem hiddenFaceIntegral_three_eq_zero {τ : Fin (1 + 2) → Bool} (hτ : τ ≠ ![false, false, true])
    (Q : HalfEdge edgeInteraction (kernelData coneKernel) τ [] →
      Option (HalfEdge edgeInteraction (kernelData coneKernel) τ []))
    (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceIntegral edgeInteraction (kernelData coneKernel) τ Q onePoint v = 0 := by
  have key : ∀ ε (u : ConfigurationVector 0 1 1) t, |t * ε| < 1 → |t * u.1 0 0| < 1 →
      hiddenFaceIntegrand edgeInteraction (kernelData coneKernel) τ Q onePoint ε v t u = 0 := by
    intro ε u t h1 h2
    have hd : ∀ w : Fin (1 + 2), w ≠ 2 →
        (show (EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) →L[ℝ]
            EuclideanSpace ℝ (Fin (0 + 1)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1)) × ConfigurationVector 0 1 1) (𝓡∂ (0 + 1))
            (fun z => interiorPoints onePoint ε t z w) (0, u))
              (0, (Pi.single 0 (EuclideanSpace.single 0 1), 0)) 0 = 0 := fun w hw => by
      rw [(interiorPoints_three h1 h2 w).2, if_neg hw]
      simp
    unfold hiddenFaceIntegrand internalFactors
    rw [List.map_append]
    set l := List.map _ (List.filterMap _ _) with hl
    have h0 : degreeSum l = 0 := degreeSum_eq_zero _ fun f hf => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
      obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hg
      split at hh
      · obtain rfl := Option.some.inj hh; rfl
      · exact absurd hh (by simp)
    clear_value l
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, τ = ![a, b, c] :=
      ⟨τ 0, τ 1, τ 2, by funext i; fin_cases i <;> rfl⟩
    by_cases hs : (bif a then 1 else 0) + ((bif b then 1 else 0) +
        ((bif c then 1 else 0) + degreeSum l)) = 1
    swap
    · exact dif_neg hs
    rw [h0] at hs
    cases a <;> cases b <;> cases c <;> simp at hs hτ
    · erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero]
      · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left (hd 1 (by decide)) _)
      · exact (zero_add _).trans h0
    · erw [wedgeValue_cons_of_degreeSum_eq_zero]
      · exact mul_eq_zero_of_left (hd 0 (by decide)) _
      · exact (zero_add _).trans ((zero_add _).trans h0)
  have hlim : ∀ ε (u : ConfigurationVector 0 1 1), (Filter.limUnder (nhdsWithin 0 (Set.Ioi 0))
      fun t => hiddenFaceIntegrand edgeInteraction (kernelData coneKernel) τ Q onePoint ε v t u) =
        0 := fun ε u => limUnder_eq_of_eventually_eq <| by
    filter_upwards [eventually_abs_mul_lt ε, eventually_abs_mul_lt (u.1 0 0)] with t h1 h2
    exact key ε u t h1 h2
  simp only [hiddenFaceIntegral, hlim, integral_zero, sub_self]

/-- The hidden faces of three points leaving `A¹` and `A⁰`. -/
theorem hiddenFaceTotal_three (v : Fin 0 → EuclideanSpace ℝ (Fin (0 + 1))) :
    hiddenFaceTotal edgeInteraction (kernelData coneKernel) 1 [Sum.inl 1, Sum.inl 0] onePoint v =
      hbarMonomial (2 * Real.pi * Complex.I) 1 := by
  classical
  have hzero : ∀ (c : ℂ) (e : ℤ), hbarMonomial (c * ((0 : ℝ) : ℂ)) e = 0 := fun c e => by
    simp [hbarMonomial]
  rw [hiddenFaceTotal, Finset.sum_eq_single (![false, false, true] : Fin (1 + 2) → Bool)]
  rotate_left
  · intro τ _ hτ
    refine Finset.sum_eq_zero fun Q _ => Finset.sum_eq_zero fun σ _ => ?_
    split_ifs
    · rw [hiddenFaceIntegral_three_eq_zero hτ Q v, hzero]
    · rfl
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (threeJoin 1)]
  rotate_left
  · intro Q hQ hne
    refine Finset.sum_eq_zero fun σ _ => ?_
    split_ifs with hσ
    · obtain ⟨i, rfl⟩ := eq_threeJoin Q (Finset.mem_filter.1 hQ).2.1 fun h0 => by
        have h1 := hσ.2 ⟨threeEnd, h0⟩
        rw [show (⟨threeEnd, h0⟩ : {h // Q h = none}).1.field = Sum.inr 1 from rfl] at h1
        generalize σ ⟨threeEnd, h0⟩ = k at h1
        revert k
        decide +kernel
      obtain rfl : i = 0 := by
        revert hne; fin_cases i <;> simp
      rw [hiddenFaceIntegral_three, if_pos rfl, hzero]
    · rfl
  · exact fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, isJoining_threeJoin 1,
      Or.inl le_rfl⟩) h
  have hext : ∀ h : {h // threeJoin 1 h = none}, h.1.field = Sum.inl 1 ∨ h.1.field = Sum.inl 0 := by
    decide +kernel
  rw [Finset.sum_eq_single fun h => if h.1.field = Sum.inl 1 then 0 else 1]
  rotate_left
  · refine fun σ _ hne => if_neg fun hσ => hne (funext fun h => ?_)
    have h1 := hσ.2 h
    generalize σ h = k at h1
    rcases hext h with h0 | h0 <;> rw [h0] at h1 ⊢ <;> revert k <;> decide +kernel
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [if_pos (by decide +kernel), internalEdgeCount_threeJoin, hiddenFaceIntegral_three,
    if_neg one_ne_zero, show sortingSign _ = -1 by decide +kernel]
  push_cast
  congr 1
  ring

/-- **Collapses of three points count**: here two points never have two edges, so that none of
their faces counts, and yet the hidden faces do not vanish. -/
theorem not_hiddenFacesVanish_three :
    (∀ (w : List (Fin 2 ⊕ Fin 2)) (x : Ray) (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin (0 + 1))),
      hiddenFaceTotal edgeInteraction (kernelData coneKernel) 0 w x v = 0) ∧
    ¬ HiddenFacesVanish edgeInteraction (kernelData coneKernel) := by
  refine ⟨fun w x q v => hiddenFaceTotal_edge_two coneKernel w x v, fun h => ?_⟩
  have h1 := h 1 [Sum.inl 1, Sum.inl 0] onePoint isInteriorPoint_onePoint 0 ![]
  rw [hiddenFaceTotal_three, hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T] at h1
  simp [Real.pi_ne_zero] at h1
  exact (LaurentPolynomial.isUnit_T 1).ne_zero h1

/-! ### Faces at the boundary of the half plane -/

/-- The boundary line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The half plane. -/
abbrev HalfPlane : Type := EuclideanHalfSpace (1 + 1)

/-- The vector `(0, y)`. -/
def edgeMap : Line →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) :=
  (EuclideanSpace.proj (0 : Fin 1)).smulRight (EuclideanSpace.single (1 : Fin (1 + 1)) (1 : ℝ))

/-- The boundary map of the half plane. -/
def edgePoint (y : Line) : HalfPlane := (𝓡∂ (1 + 1)).symm (edgeMap y)

/-- The edge has normal coordinate zero. -/
theorem edgeMap_zero (y : Line) : edgeMap y 0 = 0 := by simp [edgeMap]

/-- The edge coordinate. -/
theorem edgeMap_one (y : Line) : edgeMap y 1 = y 0 := by simp [edgeMap]

/-- Inside the half plane the chart does not move a vector. -/
theorem symm_apply_plane {z : EuclideanSpace ℝ (Fin (1 + 1))} (hz : 0 ≤ z 0) :
    ((𝓡∂ (1 + 1)).symm z).1 = z :=
  (𝓡∂ (1 + 1)).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz)

/-- The derivative of the boundary map. -/
theorem mfderiv_edgePoint (y : Line) :
    (show Line →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv (𝓡 1) (𝓡∂ (1 + 1)) edgePoint y) = edgeMap := by
  have hval : (fun z : Line => ((𝓡∂ (1 + 1)).symm (edgeMap z)).1) = edgeMap :=
    funext fun z => symm_apply_plane (edgeMap_zero z).ge
  have hm : MDifferentiableAt (𝓡 1) (𝓡∂ (1 + 1)) edgePoint y := by
    rw [mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (1 + 1)).continuous_symm.comp edgeMap.continuous).continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    show DifferentiableWithinAt ℝ (fun z : Line => ((𝓡∂ (1 + 1)).symm (edgeMap z)).1) _ _
    rw [hval]
    exact edgeMap.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  show fderiv ℝ (fun z : Line => ((𝓡∂ (1 + 1)).symm (edgeMap z)).1) y = _
  rw [hval]
  exact edgeMap.fderiv

/-- The form `(v, w) ↦ d arg (q - p)` of the angle of the line from the first point to the second,
over `π`. -/
def angleForm (p : HalfPlane × HalfPlane) :
    (EuclideanSpace ℝ (Fin (1 + 1)) × EuclideanSpace ℝ (Fin (1 + 1))) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
    ((((p.2.1 0 - p.1.1 0) ^ 2 + (p.2.1 1 - p.1.1 1) ^ 2) * Real.pi)⁻¹ •
      ((p.2.1 0 - p.1.1 0) • (EuclideanSpace.proj (1 : Fin (1 + 1))).comp
          (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _) -
        (p.2.1 1 - p.1.1 1) • (EuclideanSpace.proj (0 : Fin (1 + 1))).comp
          (ContinuousLinearMap.snd ℝ _ _ - ContinuousLinearMap.fst ℝ _ _)))

/-- The half plane with its boundary and the angle form as propagator. -/
@[reducible] def planeData (A : Set Line) : GaugeData 1 HalfPlane Line where
  incl := edgePoint
  aPart := A
  Res := Empty
  deg r := r.elim
  chi r := r.elim
  chiDual r := r.elim
  eta := angleForm

/-- The constant form `dxᵢ`. -/
def planeForm (i : Fin (1 + 1)) :
    (x : HalfPlane) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 1]→L[ℝ] ℝ := fun _ =>
  show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (EuclideanSpace.proj i)

/-- The interaction `dxᵢ A` in dimension two. -/
@[reducible] def planeInteraction (i : Fin (1 + 1)) : Interaction 1 HalfPlane Unit where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 1
  field _ _ := Sum.inl ()
  coeffDegree _ := 1
  coeff _ := planeForm i
  degree_eq _ := by simp [fieldDegree]
  isSmooth _ := (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (1 + 1)) (planeForm i)).2
    contDiffOn_const
  closed _ := by
    funext x
    rw [Manifold.extDeriv_modelSpace]
    simp only [extDerivWithin, planeForm, Pi.zero_apply]
    ext v
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl

/-- The first bulk point moves along the boundary with the place of collapse. -/
theorem mfderiv_collapsePoints_first (A : Set Line) {m : ℕ} (y : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 m) :
    (show (Line × ConfigurationVector 1 0 m) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 0 m) (𝓡∂ (1 + 1))
        (fun z => (collapsePoints (planeData A) y t z).1 0) (0, u)) =
      edgeMap.comp (ContinuousLinearMap.fst ℝ _ _) := by
  set c : EuclideanSpace ℝ (Fin (1 + 1)) := edgeMap y + t • EuclideanSpace.single 0 1 with hc
  have hf : (fun z => (collapsePoints (planeData A) y t z).1 0) =
      fun z : Line × ConfigurationVector 1 0 m => (𝓡∂ (1 + 1)).symm (c + edgeMap z.1) := by
    funext z
    show collapseBulk (planeData A) y t z.1 (EuclideanSpace.single 0 1) = _
    have h0 : horizontalPart (EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)) = 0 := by
      ext i; simp [horizontalPart, Fin.ext_iff]
    unfold collapseBulk
    rw [h0, map_zero]
    simp only [collapseBase, extChartAt, chartAt_self_eq, mfld_simps]
    rw [show (𝓡∂ (1 + 1)) (edgePoint (y + z.1)) = edgeMap (y + z.1) from
      symm_apply_plane (edgeMap_zero _).ge, map_add, hc]
    congr 1
    simp
    abel
  have hc0 : ∀ z : Line, (c + edgeMap z) 0 = t := fun z => by
    simp [hc, edgeMap_zero]
  have hw : (fun z : Line × ConfigurationVector 1 0 m =>
      ((𝓡∂ (1 + 1)).symm (c + edgeMap z.1)).1) = fun z => c + edgeMap z.1 :=
    funext fun z => symm_apply_plane ((hc0 z.1).symm ▸ ht.le)
  have hd : HasFDerivAt (fun z : Line × ConfigurationVector 1 0 m =>
      ((𝓡∂ (1 + 1)).symm (c + edgeMap z.1)).1) (edgeMap.comp (ContinuousLinearMap.fst ℝ _ _))
      (0, u) := by
    rw [hw]
    exact (edgeMap.hasFDerivAt.comp ((0 : Line), u) hasFDerivAt_fst).const_add c
  have hm : MDifferentiableAt 𝓘(ℝ, Line × ConfigurationVector 1 0 m) (𝓡∂ (1 + 1))
      (fun z => (collapsePoints (planeData A) y t z).1 0) (0, u) := by
    rw [hf, mdifferentiableAt_iff]
    refine ⟨((𝓡∂ (1 + 1)).continuous_symm.comp
      (continuous_const.add (edgeMap.continuous.comp continuous_fst))).continuousAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
    exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv, hf]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

/-- A single vertex gives the restriction of its coefficient to the boundary: `dx₁` gives the
coordinate of the vector, `dx₀` nothing. -/
theorem boundaryFaceIntegrand_restriction (i : Fin (1 + 1)) (y v : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 0) :
    boundaryFaceIntegrand (planeInteraction i) (planeData ∅) [] (fun _ : Fin (0 + 1) => ())
      (fun _ => none) y (fun _ : Fin 1 => v) t u = edgeMap v i := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_nil]
  show ((show (Line × ConfigurationVector 1 0 0) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 0 0) (𝓡∂ (1 + 1))
        (fun z => (collapsePoints (planeData ∅) y t z).1 0) (0, u)) (v, 0)) i * 1 = _
  rw [mfderiv_collapsePoints_first ∅ y t ht u]
  simp

/-- The product of a one-form, a function and a one-form on two vectors. -/
theorem wedgeValue_one_zero_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f h : V [⋀^Fin 1]→L[ℝ] ℝ) (g : V [⋀^Fin 0]→L[ℝ] ℝ) (w : Fin 2 → V) :
    wedgeValue [(⟨1, f⟩ : HomForm V), ⟨0, g⟩, ⟨1, h⟩] w =
      g ![] * (f ![w 0] * h ![w 1] - f ![w 1] * h ![w 0]) := by
  rw [wedgeValue, dif_pos (by rfl)]
  erw [Manifold.WedgeAlgebra.wedgeAt_apply]
  have hin : ∀ z : Fin (degreeSum [(⟨0, g⟩ : HomForm V), ⟨1, h⟩]) → V,
      wedgeList [(⟨0, g⟩ : HomForm V), ⟨1, h⟩] z =
        g ![] * h (z : Fin 1 → V) := by
    intro z
    have hv : wedgeValue [(⟨0, g⟩ : HomForm V), ⟨1, h⟩] (z : Fin 1 → V) =
        wedgeList [(⟨0, g⟩ : HomForm V), ⟨1, h⟩] z := dif_pos rfl
    exact hv.symm.trans ((wedgeValue_cons_zero g [(⟨1, h⟩ : HomForm V)] (z : Fin 1 → V)).trans
      (congrArg (g ![] * ·) ((wedgeValue_cons_of_degreeSum_eq_zero h [] rfl _).trans (mul_one _))))
  simp only [hin]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hone : ∀ (e : V [⋀^Fin 1]→L[ℝ] ℝ) (z : Fin 1 → V), e z = e ![z 0] := fun e z =>
    congrArg e (funext fun i => by fin_cases i; rfl)
  show ((Nat.factorial 1 : ℝ) * (Nat.factorial 1))⁻¹ •
    Manifold.WedgeAlgebra.altSum (n := 2)
      (fun u => f (fun i : Fin 1 => u (Fin.castAdd 1 i)) *
        (g ![] * h (fun i : Fin 1 => u (Fin.natAdd 1 i)))) w = _
  rw [show (fun u : Fin 2 → V => f (fun i : Fin 1 => u (Fin.castAdd 1 i)) *
      (g ![] * h (fun i : Fin 1 => u (Fin.natAdd 1 i)))) =
      fun u => f ![u 0] * (g ![] * h ![u 1]) from funext fun u => by rw [hone f, hone h]; rfl]
  rw [Manifold.WedgeAlgebra.altSum, huniv, Finset.sum_pair (by decide)]
  simp
  ring

/-- The constant `a` on the line, as a boundary field. -/
def lineField (a : ℝ) : sideForms 1 Line (Set.univ : Set Line) 0 :=
  ⟨fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ Line (Fin 0) a, by
    refine ⟨fun x₀ => ?_, fun y hy => absurd (Set.mem_univ y) hy⟩
    have h : Manifold.formInChartB (𝓡 1) x₀ (fun _ : Line =>
        (ContinuousAlternatingMap.constOfIsEmpty ℝ Line (Fin 0) a : Line [⋀^Fin 0]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ Line (Fin 0) a := by
      funext z; ext v; rfl
    rw [h]; exact contDiffOn_const⟩

/-- The boundary variable with the value `a` on the line. -/
def linePoint (a : ℝ) : ((planeData Set.univ).variables Unit).Point :=
  ⟨Sum.inr (true, ⟨[()], List.cons_ne_nil _ _⟩, 0), lineField a⟩

/-- The join of the vertex `dx₁ A` to the boundary vertex. -/
def edgeJoin (a : ℝ) :
    HalfEdge (planeInteraction 1) (planeData Set.univ) (fun _ : Fin (0 + 1) => ()) [linePoint a] →
      Option (HalfEdge (planeInteraction 1) (planeData Set.univ) (fun _ : Fin (0 + 1) => ())
        [linePoint a])
  | Sum.inl _ => some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩)
  | Sum.inr _ => some (Sum.inl ⟨0, 0⟩)

/-- The boundary point moves with the place of collapse and `t` times its relative position. -/
theorem mfderiv_collapsePoints_boundary (y : Line) (t : ℝ) (u : ConfigurationVector 1 0 1) :
    (show (Line × ConfigurationVector 1 0 1) →L[ℝ] Line from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 0 1) (𝓡 1)
        (fun z => (collapsePoints (planeData Set.univ) y t z).2 0) (0, u)) =
      ContinuousLinearMap.fst ℝ _ _ + t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) := by
  set L := ContinuousLinearMap.fst ℝ Line (ConfigurationVector 1 0 1) +
    t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) with hL
  have hf : (fun z => (collapsePoints (planeData Set.univ) y t z).2 0) = fun z => y + L z := by
    funext z
    simp [collapsePoints, collapseBase, extChartAt, chartAt_self_eq, hL]
  rw [hf, mfderiv_eq_fderiv]
  exact (L.hasFDerivAt.const_add y).fderiv

/-- The angle does not depend on the order of the points. -/
theorem angleForm_swap (p q : HalfPlane) (v w : EuclideanSpace ℝ (Fin (1 + 1))) :
    angleForm (q, p) ![(w, v)] = angleForm (p, q) ![(v, w)] := by
  simp only [angleForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp
  rw [← neg_sub (q.1 0), ← neg_sub (q.1 1), neg_sq, neg_sq]
  ring

/-- The angle form between the bulk point and the boundary point of a collapse: the Poisson kernel
times the movement of the boundary point. -/
theorem angleForm_collapse (A : Set Line) (y : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 1) (z : Line × ConfigurationVector 1 0 1) :
    angleForm ((collapsePoints (planeData A) y t (0, u)).1 0,
        edgePoint ((collapsePoints (planeData A) y t (0, u)).2 0))
      ![((collapseDeriv (planeData A) y t (0, u) z).1 0,
        (show Line →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from mfderiv (𝓡 1) (𝓡∂ (1 + 1)) edgePoint
          ((collapsePoints (planeData A) y t (0, u)).2 0))
          ((collapseDeriv (planeData A) y t (0, u) z).2 0))] =
      -z.2.2 0 0 * (Real.pi⁻¹ * (1 + (u.2 0 0) ^ 2)⁻¹) := by
  have hp : (collapsePoints (planeData A) y t (0, u)).1 0 =
      (𝓡∂ (1 + 1)).symm (edgeMap y + t • EuclideanSpace.single 0 1) := by
    show collapseBulk (planeData A) y t 0 (EuclideanSpace.single 0 1) = _
    have h0 : horizontalPart (EuclideanSpace.single (0 : Fin (1 + 1)) (1 : ℝ)) = 0 := by
      ext i; simp [horizontalPart, Fin.ext_iff]
    unfold collapseBulk
    rw [h0, map_zero]
    simp only [collapseBase, extChartAt, chartAt_self_eq, mfld_simps]
    rw [add_zero, show (𝓡∂ (1 + 1)) (edgePoint y) = edgeMap y from
      symm_apply_plane (edgeMap_zero _).ge]
    congr 1
    simp
  have hq : edgePoint ((collapsePoints (planeData A) y t (0, u)).2 0) =
      (𝓡∂ (1 + 1)).symm (edgeMap (y + t • u.2 0)) := by
    simp [collapsePoints, collapseBase, extChartAt, chartAt_self_eq]
    simp [edgePoint]
  have h1 : (collapseDeriv (planeData A) y t (0, u) z).1 0 = edgeMap z.1 :=
    DFunLike.congr_fun (mfderiv_collapsePoints_first A y t ht u) z
  have h2 : (collapseDeriv (planeData A) y t (0, u) z).2 0 = z.1 + t • z.2.2 0 :=
    DFunLike.congr_fun (mfderiv_collapsePoints_boundary y t u) z
  have hnum : ((𝓡∂ (1 + 1)).symm (edgeMap y + t • EuclideanSpace.single 0 1)).1 =
      edgeMap y + t • EuclideanSpace.single 0 1 :=
    symm_apply_plane (by simp [edgeMap_zero, ht.le])
  have hden : ((𝓡∂ (1 + 1)).symm (edgeMap (y + t • u.2 0))).1 = edgeMap (y + t • u.2 0) :=
    symm_apply_plane (edgeMap_zero _).ge
  rw [mfderiv_edgePoint, h1, h2, hp, hq]
  simp only [angleForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply, hnum, hden]
  simp [edgeMap_zero, edgeMap_one]
  field_simp

/-- The vectors of the collapse of one bulk point onto one boundary point. -/
theorem append_relativeFrame (v : Line) :
    (Fin.append (fun _ : Fin 1 => ((v, 0) : Line × ConfigurationVector 1 0 1))
      (fun i : Fin 1 => (0, relativeFrame i)) : Fin 2 → Line × ConfigurationVector 1 0 1) =
    ![(v, 0), (0, (0, Pi.single (0 : Fin 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))))] := by
  funext i
  fin_cases i <;> rfl

/-- The integrand of the collapse with one propagator: the Poisson kernel. -/
theorem boundaryFaceIntegrand_angle (a : ℝ) (y v : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 1) :
    boundaryFaceIntegrand (planeInteraction 1) (planeData Set.univ) [linePoint a]
      (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y (fun _ : Fin 1 => v) t u =
      -(a * v 0) * (Real.pi⁻¹ * (1 + (u.2 0 0) ^ 2)⁻¹) := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_one_zero_one, append_relativeFrame]
  have h := angleForm_collapse Set.univ y t ht u
  have h1 : ∀ z : Line × ConfigurationVector 1 0 1,
      (collapseDeriv (planeData Set.univ) y t (0, u) z).1 0 = edgeMap z.1 := fun z =>
    DFunLike.congr_fun (mfderiv_collapsePoints_first Set.univ y t ht u) z
  refine (congrArg (a * ·) (congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (congrArg (· 1) (h1 _)) (h _))
    (congrArg₂ (· * ·) (congrArg (· 1) (h1 _)) (h _)))).trans ?_
  simp [edgeMap_one]
  ring

/-- The fibre of a collapse onto one boundary point is a line. -/
theorem integral_relativeDomain_line (f : ℝ → ℝ) :
    ∫ u in relativeDomain (n := 1) (k' := 0) 1, f (u.2 0 0) = ∫ r, f r := by
  have hu : relativeDomain (n := 1) (k' := 0) 1 = Set.univ := by
    refine Set.eq_univ_of_forall fun u => ⟨fun v => v.elim0, ?_, ?_⟩
    · exact fun a b _ => Subsingleton.elim (α := Fin 1) a b
    · exact Function.injective_of_subsingleton _
  rw [hu, setIntegral_univ, Measure.volume_eq_prod]
  refine (integral_fun_snd (μ := (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (1 + 1)))))
    (ν := (volume : Measure (Fin 1 → Line))) fun w => f (w 0 0)).trans ?_
  rw [show (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (1 + 1)))).real Set.univ = 1 by
    simp [Measure.real, volume_pi], one_smul]
  refine (((volume_preserving_funUnique (Fin 1) Line).integral_comp'
    fun w : Line => f (w 0)).trans ?_)
  refine (((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).integral_comp'
    fun w : Fin 1 → ℝ => f (w 0)).trans ?_)
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' f

/-- A form of degree one with given linear values is taken by `formOfValues`. -/
theorem formOfValues_apply_one {q : ℕ} (hq : q = 1) (L : Line →L[ℝ] ℝ)
    (f : (Fin q → Line) → ℝ) (h : ∀ v, f v = L (v ⟨0, by omega⟩)) (v : Fin q → Line) :
    formOfValues f v = L (v ⟨0, by omega⟩) := by
  subst hq
  rw [formOfValues_apply (ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1) L) f
    (fun w => (h w).symm) v]
  exact h v

/-- A collapse of `dx₁ A` onto a boundary vertex: the whole angle form is integrated, so the
field is restricted with the factor `-1` of its half turn. -/
theorem boundaryFaceForm_angle (a : ℝ) (y v : Line) :
    boundaryFaceForm (planeInteraction 1) (planeData Set.univ) [linePoint a]
      (fun _ : Fin (0 + 1) => ()) (edgeJoin a) (Manifold.Orientation.euclidean 1) true y
      (fun _ => v) = -(a * v 0) := by
  have hq : boundaryFaceDegree (planeInteraction 1) (planeData Set.univ) [linePoint a]
      (fun _ : Fin (0 + 1) => ()) (edgeJoin a) = 1 := by
    unfold boundaryFaceDegree internalDegree internalEdgeCount
    with_unfolding_all rfl
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.mem_univ y, by
    have := hq
    unfold boundaryFaceDegree at this
    omega⟩]
  have hI : ∀ (w : Fin 1 → Line), (∫ u in relativeDomain _, Filter.limUnder
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand (planeInteraction 1)
        (planeData Set.univ) [linePoint a] (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y w t u) =
      -(a * w 0 0) := by
    intro w
    obtain ⟨z, rfl⟩ : ∃ z, w = fun _ => z := ⟨w 0, funext fun i => by
      rw [Subsingleton.elim i 0]⟩
    rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t =>
      boundaryFaceIntegrand (planeInteraction 1) (planeData Set.univ) [linePoint a]
        (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y (fun _ : Fin 1 => z) t u) =
      fun u : ConfigurationVector 1 0 1 => -(a * z 0) * (Real.pi⁻¹ * (1 + (u.2 0 0) ^ 2)⁻¹) from
      funext fun u => limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht =>
        boundaryFaceIntegrand_angle a y z t ht u)]
    erw [integral_relativeDomain_line fun r => -(a * z 0) * (Real.pi⁻¹ * (1 + r ^ 2)⁻¹)]
    rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq,
      inv_mul_cancel₀ Real.pi_ne_zero, mul_one]
  have hs : sortingSign (actionOrder (planeInteraction 1) (planeData Set.univ)
      (fun _ : Fin (0 + 1) => ()) [linePoint a] (collapsedRank (planeInteraction 1)
        (planeData Set.univ) (fun _ : Fin (0 + 1) => ()) [linePoint a] (edgeJoin a)
          HalfEdge.position)) = -1 := rfl
  have hp : internalParity (planeInteraction 1) (planeData Set.univ) [linePoint a]
      (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y = -1 := rfl
  have hr : relativeSign (Manifold.Orientation.euclidean 1) y (0 + 1) = 1 := by
    rw [relativeSign, frameSign_euclidean, one_pow]
  refine (formOfValues_apply_one hq ((-a) • EuclideanSpace.proj (0 : Fin 1)) _ (fun w => ?_)
    (fun _ => v)).trans ?_
  · have hw := hI fun _ => w ⟨0, by omega⟩
    have hcast : ∀ (q : ℕ) (h : q = 1) (w : Fin q → Line),
        boundaryFaceIntegrand (planeInteraction 1) (planeData Set.univ) [linePoint a]
          (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y w =
        boundaryFaceIntegrand (planeInteraction 1) (planeData Set.univ) [linePoint a]
          (fun _ : Fin (0 + 1) => ()) (edgeJoin a) y (fun _ : Fin 1 => w ⟨0, by omega⟩) := by
      rintro q rfl w
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    erw [hcast _ hq w, hw, hs, hp, hr]
    simp
  · simp

/-- On the line with the opposite orientation the half turn counts the other way. -/
theorem boundaryFaceForm_angle_neg (a : ℝ) (y v : Line) :
    boundaryFaceForm (planeInteraction 1) (planeData Set.univ) [linePoint a]
      (fun _ : Fin (0 + 1) => ()) (edgeJoin a) (-Manifold.Orientation.euclidean 1) true y
      (fun _ => v) = a * v 0 := by
  rw [boundaryFaceForm_neg]
  refine (congrArg₂ (· * ·) (pow_one (-1 : ℝ)) (boundaryFaceForm_angle a y v)).trans ?_
  ring

/-- The interaction `A⁰ A¹ B₂` in dimension two. -/
@[reducible] def tripleInteraction : Interaction 1 HalfPlane (Fin 3) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 3
  field _ := ![Sum.inl 0, Sum.inl 1, Sum.inr 2]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [Fin.sum_univ_three, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

/-- The form `dx` on the line, as a boundary field. -/
def lineOneForm : sideForms 1 Line ((∅ : Set Line)ᶜ) 1 :=
  ⟨fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
      (EuclideanSpace.proj (0 : Fin 1)), by
    refine ⟨fun x₀ => ?_, fun y hy => absurd (Set.notMem_empty y) hy⟩
    have h : Manifold.formInChartB (𝓡 1) x₀ (fun _ : Line =>
        (ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
          (EuclideanSpace.proj (0 : Fin 1)) : Line [⋀^Fin 1]→L[ℝ] ℝ)) =
        fun _ => ContinuousAlternatingMap.ofSubsingleton ℝ Line ℝ (0 : Fin 1)
          (EuclideanSpace.proj (0 : Fin 1)) := by
      funext z; ext v
      simp [Manifold.formInChartB]
      rfl
    rw [h]; exact contDiffOn_const⟩

/-- The boundary variable with the value `dx` on the line. -/
def lineFormPoint : ((planeData ∅).variables (Fin 3)).Point :=
  ⟨Sum.inr (false, ⟨[2], List.cons_ne_nil _ _⟩, 1), lineOneForm⟩

/-- The join of the field `B₂` of a vertex to the boundary vertex. -/
def tripleJoin :
    HalfEdge tripleInteraction (planeData ∅) (fun _ : Fin (0 + 1) => ()) [lineFormPoint] →
      Option (HalfEdge tripleInteraction (planeData ∅) (fun _ : Fin (0 + 1) => ())
        [lineFormPoint])
  | Sum.inl ⟨_, p⟩ => if p = (2 : Fin 3) then
      some (Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), (⟨0, Nat.one_pos⟩ : Fin 1)⟩) else none
  | Sum.inr _ => some (Sum.inl ⟨0, (2 : Fin 3)⟩)

/-- It is a collapsed graph on the `B`-part: `A⁰` and `A¹` are external. -/
theorem isCollapsedGraph_triple :
    IsCollapsedGraph tripleInteraction (planeData ∅) (fun _ : Fin (0 + 1) => ()) [lineFormPoint]
      false tripleJoin := by
  have hp : ∀ h h' : HalfEdge tripleInteraction (planeData ∅) (fun _ : Fin (0 + 1) => ())
      [lineFormPoint], tripleJoin h = some h' →
        tripleJoin h' = some h ∧ h'.field = h.field.swap ∧ h.isLeft ≠ h'.isLeft := by
    decide +kernel
  have hn : ∀ h : HalfEdge tripleInteraction (planeData ∅) (fun _ : Fin (0 + 1) => ())
      [lineFormPoint], tripleJoin h = none → h.field.isLeft := by
    decide +kernel
  refine ⟨fun h h' e => ?_, fun h e => Sum.isLeft_iff.1 (hn h e)⟩
  obtain ⟨h1, h2, h3⟩ := hp h h' e
  refine ⟨h1, ?_, fun g g' hg hg' => by simp [hg, hg'] at h3⟩
  cases hf : h.field with
  | inl i => exact Or.inl ⟨i, rfl, by rw [h2, hf]; rfl⟩
  | inr i => exact Or.inr ⟨i, rfl, by rw [h2, hf]; rfl⟩

/-- The product of a function and two one-forms on two vectors. -/
theorem wedgeValue_zero_one_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : V [⋀^Fin 0]→L[ℝ] ℝ) (f h : V [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 2 → V) :
    wedgeValue [(⟨0, g⟩ : HomForm V), ⟨1, f⟩, ⟨1, h⟩] w =
      g ![] * (f ![w 0] * h ![w 1] - f ![w 1] * h ![w 0]) := by
  have h1 := wedgeValue_one_zero_one f h (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1) w
  rw [wedgeValue_cons_zero]
  refine congrArg (g ![] * ·) (Eq.trans ?_ (h1.trans (one_mul _)))
  rw [wedgeValue, dif_pos (by rfl), wedgeValue, dif_pos (by rfl)]
  erw [Manifold.WedgeAlgebra.wedgeAt_apply, Manifold.WedgeAlgebra.wedgeAt_apply]
  congr 2
  funext u
  congr 1
  have h2 := (wedgeValue_cons_zero (ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1)
    [(⟨1, h⟩ : HomForm V)] (fun i : Fin 1 => u (Fin.natAdd 1 i))).trans (one_mul _)
  unfold wedgeValue at h2
  rw [dif_pos (by rfl), dif_pos (by rfl)] at h2
  exact h2.symm

/-- The integrand when the boundary field is a one-form. -/
theorem boundaryFaceIntegrand_oneForm (y v : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 0 1) :
    boundaryFaceIntegrand tripleInteraction (planeData ∅) [lineFormPoint]
      (fun _ : Fin (0 + 1) => ()) tripleJoin y (fun _ : Fin 1 => v) t u =
      -v 0 * (Real.pi⁻¹ * (1 + (u.2 0 0) ^ 2)⁻¹) := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_zero_one_one, append_relativeFrame]
  have h := fun z => (angleForm_swap _ _ _ _).trans (angleForm_collapse ∅ y t ht u z)
  have h2 : ∀ z : Line × ConfigurationVector 1 0 1,
      (collapseDeriv (planeData ∅) y t (0, u) z).2 0 = z.1 + t • z.2.2 0 := fun z =>
    DFunLike.congr_fun (mfderiv_collapsePoints_boundary y t u) z
  refine (congrArg ((1 : ℝ) * ·) (congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (congrArg (· 0) (h2 _)) (h _))
    (congrArg₂ (· * ·) (congrArg (· 0) (h2 _)) (h _)))).trans ?_
  simp

/-- A collapse of `A⁰ A¹ B₂` onto a boundary vertex whose field is `dx`: the face is this one-form,
with the factor `-1` of the half turn. -/
theorem boundaryFaceForm_oneForm (y v : Line) :
    boundaryFaceForm tripleInteraction (planeData ∅) [lineFormPoint]
      (fun _ : Fin (0 + 1) => ()) tripleJoin (Manifold.Orientation.euclidean 1) false y
      (fun _ => v) = -v 0 := by
  have hq : boundaryFaceDegree tripleInteraction (planeData ∅) [lineFormPoint]
      (fun _ : Fin (0 + 1) => ()) tripleJoin = 1 := by
    unfold boundaryFaceDegree internalDegree internalEdgeCount
    with_unfolding_all rfl
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, by
    have := hq
    unfold boundaryFaceDegree at this
    omega⟩]
  have hI : ∀ (w : Fin 1 → Line), (∫ u in relativeDomain _, Filter.limUnder
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand tripleInteraction
        (planeData ∅) [lineFormPoint] (fun _ : Fin (0 + 1) => ()) tripleJoin y w t u) =
      -w 0 0 := by
    intro w
    obtain ⟨z, rfl⟩ : ∃ z, w = fun _ => z := ⟨w 0, funext fun i => by
      rw [Subsingleton.elim i 0]⟩
    rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t =>
      boundaryFaceIntegrand tripleInteraction (planeData ∅) [lineFormPoint]
        (fun _ : Fin (0 + 1) => ()) tripleJoin y (fun _ : Fin 1 => z) t u) =
      fun u : ConfigurationVector 1 0 1 => -z 0 * (Real.pi⁻¹ * (1 + (u.2 0 0) ^ 2)⁻¹) from
      funext fun u => limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht =>
        boundaryFaceIntegrand_oneForm y z t ht u)]
    erw [integral_relativeDomain_line fun r => -z 0 * (Real.pi⁻¹ * (1 + r ^ 2)⁻¹)]
    rw [integral_const_mul, integral_const_mul, integral_univ_inv_one_add_sq,
      inv_mul_cancel₀ Real.pi_ne_zero, mul_one]
  have hs : sortingSign (actionOrder tripleInteraction (planeData ∅)
      (fun _ : Fin (0 + 1) => ()) [lineFormPoint] (collapsedRank tripleInteraction (planeData ∅)
        (fun _ : Fin (0 + 1) => ()) [lineFormPoint] tripleJoin HalfEdge.position)) = 1 := by
    decide +kernel
  have hp : internalParity tripleInteraction (planeData ∅) [lineFormPoint]
      (fun _ : Fin (0 + 1) => ()) tripleJoin y = 1 := rfl
  have hr : relativeSign (Manifold.Orientation.euclidean 1) y (0 + 1) = 1 := by
    rw [relativeSign, frameSign_euclidean, one_pow]
  refine (formOfValues_apply_one hq (-EuclideanSpace.proj (0 : Fin 1)) _ (fun w => ?_)
    (fun _ => v)).trans ?_
  · have hw := hI fun _ => w ⟨0, by omega⟩
    have hcast : ∀ (q : ℕ) (h : q = 1) (w : Fin q → Line),
        boundaryFaceIntegrand tripleInteraction (planeData ∅) [lineFormPoint]
          (fun _ : Fin (0 + 1) => ()) tripleJoin y w =
        boundaryFaceIntegrand tripleInteraction (planeData ∅) [lineFormPoint]
          (fun _ : Fin (0 + 1) => ()) tripleJoin y (fun _ : Fin 1 => w ⟨0, by omega⟩) := by
      rintro q rfl w
      congr 1
      funext i
      rw [Subsingleton.elim i 0]
      rfl
    erw [hcast _ hq w, hw, hs, hp, hr]
    simp
  · simp

/-- A single vertex `dxᵢ A` collapsing on the `B`-part gives the restriction of its coefficient. -/
theorem boundaryFaceForm_restriction (i : Fin (1 + 1)) (y v : Line) :
    boundaryFaceForm (planeInteraction i) (planeData ∅) []
      (fun _ : Fin (0 + 1) => ()) (fun _ => none) (Manifold.Orientation.euclidean 1) false y
      (fun _ => v) = edgeMap v i := by
  have hq : boundaryFaceDegree (planeInteraction i) (planeData ∅) []
      (fun _ : Fin (0 + 1) => ()) (fun _ => none) = 1 := by
    unfold boundaryFaceDegree internalDegree internalEdgeCount
    with_unfolding_all rfl
  unfold boundaryFaceForm
  erw [if_pos ⟨Set.notMem_empty y, Nat.zero_le _⟩]
  have hI : ∀ (w : Fin 1 → Line), (∫ u in relativeDomain _, Filter.limUnder
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t => boundaryFaceIntegrand (planeInteraction i)
        (planeData ∅) [] (fun _ : Fin (0 + 1) => ()) (fun _ => none) y w t u) = edgeMap (w 0) i := by
    intro w
    obtain ⟨z, rfl⟩ : ∃ z, w = fun _ => z := ⟨w 0, funext fun j => by
      rw [Subsingleton.elim j 0]⟩
    rw [show (fun u => Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun t =>
      boundaryFaceIntegrand (planeInteraction i) (planeData ∅) []
        (fun _ : Fin (0 + 1) => ()) (fun _ => none) y (fun _ : Fin 1 => z) t u) =
      fun _ => edgeMap z i from
      funext fun u => limUnder_eq_of_eventually_eq (eventually_nhdsWithin_of_forall fun t ht =>
        boundaryFaceIntegrand_restriction i y z t ht u)]
    rw [setIntegral_const]
    have hu : (volume : Measure (ConfigurationVector 1 0 0)).real (relativeDomain 0) = 1 := by
      rw [show relativeDomain (n := 1) (k' := 0) 0 = Set.univ from
        Set.eq_univ_of_forall fun u => ⟨fun v => v.elim0,
          fun a b _ => Subsingleton.elim (α := Fin 1) a b, Function.injective_of_subsingleton _⟩,
        Measure.real, Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod]
      simp [volume_pi]
    erw [hu, one_smul]
  have hs : sortingSign (actionOrder (planeInteraction i) (planeData ∅)
      (fun _ : Fin (0 + 1) => ()) [] (collapsedRank (planeInteraction i) (planeData ∅)
        (fun _ : Fin (0 + 1) => ()) [] (fun _ => none) HalfEdge.position)) = 1 := rfl
  have hp : internalParity (planeInteraction i) (planeData ∅) []
      (fun _ : Fin (0 + 1) => ()) (fun _ => none) y = 1 := rfl
  have hr : relativeSign (Manifold.Orientation.euclidean 1) y (0 + 0) = 1 := pow_zero _
  refine (formOfValues_apply_one hq ((EuclideanSpace.proj i).comp edgeMap) _ (fun w => ?_)
    (fun _ => v)).trans ?_
  · have hw := hI fun _ => w ⟨0, by omega⟩
    have hcast : ∀ (q : ℕ) (h : q = 1) (w : Fin q → Line),
        boundaryFaceIntegrand (planeInteraction i) (planeData ∅) []
          (fun _ : Fin (0 + 1) => ()) (fun _ => none) y w =
        boundaryFaceIntegrand (planeInteraction i) (planeData ∅) []
          (fun _ : Fin (0 + 1) => ()) (fun _ => none) y (fun _ : Fin 1 => w ⟨0, by omega⟩) := by
      rintro q rfl w
      congr 1
      funext k
      rw [Subsingleton.elim k 0]
      rfl
    erw [hcast _ hq w, hw, hs, hp, hr]
    simp
  · simp

/-! ### Two points collapsing at the boundary of the half plane -/

/-- A collapsing bulk point of the half plane, in the chart. -/
theorem collapseBulk_eq (A : Set Line) (y h : Line) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (1 + 1))) :
    collapseBulk (planeData A) y t h u = (𝓡∂ (1 + 1)).symm (edgeMap (y + h) + t • u) := by
  have h1 : u 0 • EuclideanSpace.single 0 1 +
      (show Line →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
        mfderiv (𝓡 1) (𝓡∂ (1 + 1)) (planeData A).incl y) (horizontalPart u) = u := by
    rw [show (show Line →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv (𝓡 1) (𝓡∂ (1 + 1)) (planeData A).incl y) = edgeMap from mfderiv_edgePoint y]
    ext i
    fin_cases i
    · simp [edgeMap_zero]
    · simp [edgeMap_one, horizontalPart]
  unfold collapseBulk
  rw [h1]
  simp only [collapseBase, extChartAt, chartAt_self_eq, mfld_simps]
  rw [show (𝓡∂ (1 + 1)) (edgePoint (y + h)) = edgeMap (y + h) from
    symm_apply_plane (edgeMap_zero _).ge]

/-- Value. On the half plane a collapsing bulk point lies at `t` times its relative position from
the place of collapse, in the normal direction and along the boundary. -/
theorem collapseBulk_plane (A : Set Line) (y h : Line) (t : ℝ)
    (u : EuclideanSpace ℝ (Fin (1 + 1))) (hu : 0 ≤ t * u 0) :
    (collapseBulk (planeData A) y t h u).1 = edgeMap (y + h) + t • u := by
  rw [collapseBulk_eq]
  exact symm_apply_plane (by simpa [edgeMap_zero] using hu)

/-- The second bulk point moves with the place of collapse and `t` times its relative position. -/
theorem mfderiv_collapsePoints_second (A : Set Line) (y : Line) (t : ℝ) (ht : 0 < t)
    (u : ConfigurationVector 1 1 0) (hu : 0 < u.1 0 0) :
    (show (Line × ConfigurationVector 1 1 0) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 1 0) (𝓡∂ (1 + 1))
        (fun z => (collapsePoints (planeData A) y t z).1 1) (0, u)) =
      edgeMap.comp (ContinuousLinearMap.fst ℝ _ _) +
        t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) := by
  set L := edgeMap.comp (ContinuousLinearMap.fst ℝ Line (ConfigurationVector 1 1 0)) +
    t • ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) with hL
  have hw : ∀ᶠ z : Line × ConfigurationVector 1 1 0 in nhds (0, u),
      ((collapsePoints (planeData A) y t z).1 1).1 = edgeMap y + L z := by
    have hcont : Continuous fun z : Line × ConfigurationVector 1 1 0 => z.2.1 0 0 := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds hu] with z hz
    refine (collapseBulk_plane A y z.1 t (z.2.1 0) (mul_nonneg ht.le (le_of_lt hz))).trans ?_
    simp [hL, add_assoc]
  have hd : HasFDerivAt (fun z : Line × ConfigurationVector 1 1 0 =>
      ((collapsePoints (planeData A) y t z).1 1).1) L (0, u) :=
    (L.hasFDerivAt.const_add (edgeMap y)).congr_of_eventuallyEq hw
  have hm : MDifferentiableAt 𝓘(ℝ, Line × ConfigurationVector 1 1 0) (𝓡∂ (1 + 1))
      (fun z => (collapsePoints (planeData A) y t z).1 1) (0, u) := by
    rw [mdifferentiableAt_iff]
    refine ⟨?_, ?_⟩
    · have hf : (fun z => (collapsePoints (planeData A) y t z).1 1) =
          fun z : Line × ConfigurationVector 1 1 0 =>
            (𝓡∂ (1 + 1)).symm (edgeMap (y + z.1) + t • z.2.1 0) :=
        funext fun z => collapseBulk_eq A y z.1 t (z.2.1 0)
      rw [hf]
      exact ((𝓡∂ (1 + 1)).continuous_symm.comp (by fun_prop)).continuousAt
    · simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps]
      exact hd.differentiableAt.differentiableWithinAt
  rw [hm.mfderiv]
  simp only [writtenInExtChartAt, extChartAt, chartAt_self_eq, mfld_simps, fderivWithin_univ]
  exact hd.fderiv

/-- The area form `dx₀ ∧ dx₁`. -/
def planeArea : (x : HalfPlane) → TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin 2]→L[ℝ] ℝ := fun _ =>
  show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 2]→L[ℝ] ℝ from
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((EuclideanSpace.proj (0 : Fin (1 + 1))).smulRight
        (ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)
          (EuclideanSpace.proj (1 : Fin (1 + 1)))))

/-- The value of the area form. -/
theorem planeArea_apply (x : HalfPlane) (v : Fin 2 → EuclideanSpace ℝ (Fin (1 + 1))) :
    (show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 2]→L[ℝ] ℝ from planeArea x) v =
      v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  simp [planeArea, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ,
    Fin.removeNth_apply]
  ring

/-- The fields of the two monomials `A⁰ A¹` and `B₀`. -/
def areaField : (t : Bool) → Fin (bif t then 1 else 2) → Fin 2 ⊕ Fin 2
  | false => ![Sum.inl 0, Sum.inl 1]
  | true => ![Sum.inr 0]

/-- The coefficients `1` and `dx₀ ∧ dx₁`. -/
def areaCoeff : (t : Bool) → (x : HalfPlane) →
    TangentSpace (𝓡∂ (1 + 1)) x [⋀^Fin (bif t then 2 else 0)]→L[ℝ] ℝ
  | false => constantForm 1
  | true => planeArea

/-- The interaction `A⁰ A¹ + B₀ dx₀ ∧ dx₁` in dimension two. -/
@[reducible] def areaInteraction : Interaction 1 HalfPlane (Fin 2) where
  Monomial := Bool
  fintypeMonomial := inferInstance
  arity t := bif t then 1 else 2
  field := areaField
  coeffDegree t := bif t then 2 else 0
  coeff := areaCoeff
  degree_eq t := by
    cases t
    · show (0 : ℤ) + ∑ p : Fin 2, fieldDegree 1 (areaField false p) = 2
      simp [Fin.sum_univ_two, areaField, fieldDegree]
    · show (2 : ℤ) + ∑ p : Fin 1, fieldDegree 1 (areaField true p) = 2
      simp [areaField, fieldDegree]
  isSmooth t := by
    cases t
    · exact isSmoothForm_constantForm 1
    · exact (Manifold.isSmoothForm_modelSpace_iff (I := 𝓡∂ (1 + 1)) planeArea).2 contDiffOn_const
  closed t := by
    cases t
    · exact extDeriv_constantForm 1
    · funext x
      show Manifold.extDeriv (𝓡∂ (1 + 1)) planeArea x = 0
      rw [Manifold.extDeriv_modelSpace]
      simp only [extDerivWithin, planeArea]
      ext v
      simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      rfl

/-- Two vertices collapsing at the boundary of the half plane, the second one with the area form:
the integrand has the sign of the outward normal and scales with `t` in both directions. -/
theorem boundaryFaceIntegrand_area (y : Line) (t : ℝ) (ht : 0 < t) (u : ConfigurationVector 1 1 0)
    (hu : 0 < u.1 0 0) :
    boundaryFaceIntegrand areaInteraction (planeData Set.univ) []
      (![false, true] : Fin (1 + 1) → Bool) (fun _ => none) y (fun i : Fin 0 => i.elim0) t u =
      -t ^ 2 := by
  unfold boundaryFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl, wedgeValue_nil]
  let D : Line × ConfigurationVector 1 1 0 → EuclideanSpace ℝ (Fin (1 + 1)) := fun z =>
    (show (Line × ConfigurationVector 1 1 0) →L[ℝ] EuclideanSpace ℝ (Fin (1 + 1)) from
      mfderiv 𝓘(ℝ, Line × ConfigurationVector 1 1 0) (𝓡∂ (1 + 1))
        (fun z => (collapsePoints (planeData Set.univ) y t z).1 1) (0, u)) z
  let F : Fin 2 → Line × ConfigurationVector 1 1 0 := fun i =>
    ((0 : Line), ((Pi.single (0 : Fin 1) (EuclideanSpace.single i (if i = 0 then (-1 : ℝ) else 1)) :
      Fin 1 → EuclideanSpace ℝ (Fin (1 + 1))), (0 : Fin 0 → Line)))
  have hD : ∀ z, D z = edgeMap z.1 + t • z.2.1 0 := fun z =>
    DFunLike.congr_fun (mfderiv_collapsePoints_second Set.univ y t ht u hu) z
  have key : ∀ A : Fin 2 → Line × ConfigurationVector 1 1 0, A = F →
      (1 : ℝ) * ((show EuclideanSpace ℝ (Fin (1 + 1)) [⋀^Fin 2]→L[ℝ] ℝ from planeArea
        ((collapsePoints (planeData Set.univ) y t (0, u)).1 1)) (fun i => D (A i)) * 1) =
          -t ^ 2 := by
    rintro _ rfl
    rw [planeArea_apply, hD, hD]
    simp [F, edgeMap]
    ring
  exact key _ (funext fun i => by fin_cases i <;> rfl)

section Edge

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) {k : ℕ} (τ : Fin k → V.Monomial)
  (S : List (G.variables ι).Point) {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
  {h h' : HalfEdge V G τ S}

/-- **The ends of an edge are neighbours**: the `B`-end comes right after the `A`-end. -/
theorem collapsedRank_edge (hP : P h = some h') (hP' : P h' = some h) {i : ι}
    (hA : h.field = Sum.inl i) (hB : h'.field = Sum.inr i) (key : HalfEdge V G τ S → ℕ) :
    collapsedRank V G τ S P key h' = collapsedRank V G τ S P key h + 1 := by
  simp only [collapsedRank, hP, hP', hA, hB]
  rfl

/-- A subgraph in which only two insertions are joined has one internal edge. -/
theorem internalEdgeCount_eq_one (hne : h ≠ h') (hP : ∀ g, (P g).isSome ↔ g = h ∨ g = h') :
    internalEdgeCount V G τ S P = 1 := by
  classical
  have e : (Finset.univ.filter fun g => (P g).isSome) = {h, h'} := by
    ext g
    simp [hP]
  rw [internalEdgeCount]
  convert_to Finset.card _ / 2 = 1
  rw [e, Finset.card_pair hne]

end Edge

/-- **The form of a face**: two vertices with the area form that collapse at the boundary of the half
plane leave a form of degree two, as the fibre has dimension two. -/
theorem boundaryFaceDegree_area : boundaryFaceDegree areaInteraction (planeData Set.univ) []
    (![true, true] : Fin (1 + 1) → Bool) (fun _ => none) = 2 := by
  simp [boundaryFaceDegree, internalDegree, internalEdgeCount]
  rfl

/-- **Bulk points collapse from inside**: seen from the first point at `(1, 0)` a second one may be
at `(2, -1)`, above the boundary, and not at `(-1, 2)`. -/
theorem mem_relativeDomain_plane :
    ((fun _ => !₂[2, -1], fun b => b.elim0) : ConfigurationVector 1 1 0) ∈ relativeDomain 0 ∧
      ((fun _ => !₂[-1, 2], fun b => b.elim0) : ConfigurationVector 1 1 0) ∉ relativeDomain 0 := by
  refine ⟨⟨fun _ => two_pos, fun a b h => ?_, Function.injective_of_subsingleton _⟩,
    fun h => absurd (h.1 0) (by simp)⟩
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin (1 + 1)) => z 0) h
  fin_cases a <;> fin_cases b <;> simp [boundaryRelative] at h ⊢

/-- The interaction `A⁰ A¹ B₀` in dimension two. -/
@[reducible] def turnInteraction : Interaction 1 HalfPlane (Fin 2) where
  Monomial := Unit
  fintypeMonomial := inferInstance
  arity _ := 3
  field _ := ![Sum.inl 0, Sum.inl 1, Sum.inr 0]
  coeffDegree _ := 0
  coeff _ := constantForm 1
  degree_eq _ := by simp [Fin.sum_univ_three, fieldDegree]
  isSmooth _ := isSmoothForm_constantForm 1
  closed _ := extDeriv_constantForm 1

/-- The edge from the field `A⁰` of the first vertex to the field `B₀` of the second. -/
def turnJoin (h : HalfEdge turnInteraction (planeData Set.univ) (fun _ : Fin (0 + 2) => ()) []) :
    Option (HalfEdge turnInteraction (planeData Set.univ) (fun _ : Fin (0 + 2) => ()) []) :=
  if h = Sum.inl ⟨(0 : Fin 2), (0 : Fin 3)⟩ then some (Sum.inl ⟨(1 : Fin 2), (2 : Fin 3)⟩)
  else if h = Sum.inl ⟨(1 : Fin 2), (2 : Fin 3)⟩ then some (Sum.inl ⟨(0 : Fin 2), (0 : Fin 3)⟩)
  else none

/-- The point `(1, 0)`. -/
def planePoint : HalfPlane := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The integrand of the face at which the two vertices meet. -/
theorem hiddenFaceIntegrand_turn {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (ht : 0 < t) (ht' : t < 1)
    (u : ConfigurationVector 1 0 1) (v : Fin 0 → EuclideanSpace ℝ (Fin (1 + 1))) :
    hiddenFaceIntegrand turnInteraction (planeData Set.univ) (fun _ : Fin (0 + 2) => ()) turnJoin
      planePoint ε v t u = ε * (Real.pi⁻¹ * (1 + u.2 0 0 ^ 2)⁻¹) := by
  have e0 := interiorPoints_affine planePoint ε t u (0 : Fin (0 + 2)) 0 0
    (fun _ => (add_zero _).symm) (by simp [planePoint])
  have e1 := interiorPoints_affine planePoint ε t u (1 : Fin (0 + 2)) (EuclideanSpace.single 0 ε)
    (edgeMap.comp ((ContinuousLinearMap.proj (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)))
    (fun w => by ext i; fin_cases i <;> simp [interiorRelative, edgeMap_zero, edgeMap_one]) (by
      have h1 : -1 < t * ε := by rcases hε with rfl | rfl <;> linarith
      simpa [planePoint, edgeMap_zero] using by linarith)
  unfold hiddenFaceIntegrand
  erw [wedgeValue_cons_zero, wedgeValue_cons_zero, wedgeValue_cons_of_degreeSum_eq_zero _ _ rfl,
    wedgeValue_nil]
  set ξ : EuclideanSpace ℝ (Fin (1 + 1)) × ConfigurationVector 1 0 1 :=
    (0, (0, Pi.single 0 (EuclideanSpace.single 0 1))) with hξ
  show (1 : ℝ) * (1 * (angleForm (interiorPoints planePoint ε t (0, u) (0 : Fin (0 + 2)),
    interiorPoints planePoint ε t (0, u) (1 : Fin (0 + 2))) ![(
      (show (EuclideanSpace ℝ (Fin (1 + 1)) × ConfigurationVector 1 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (1 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)) × ConfigurationVector 1 0 1) (𝓡∂ (1 + 1))
          (fun z => interiorPoints planePoint ε t z (0 : Fin (0 + 2))) (0, u)) ξ,
      (show (EuclideanSpace ℝ (Fin (1 + 1)) × ConfigurationVector 1 0 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (1 + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (1 + 1)) × ConfigurationVector 1 0 1) (𝓡∂ (1 + 1))
          (fun z => interiorPoints planePoint ε t z (1 : Fin (0 + 2))) (0, u)) ξ)] * 1)) = _
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hs : 0 < 1 + u.2 0 0 ^ 2 := by positivity
  rw [e0.2, e1.2]
  simp only [angleForm, ContinuousAlternatingMap.ofSubsingleton_apply_apply, e0.1, e1.1]
  simp [hξ, edgeMap_zero, edgeMap_one]
  rw [show (t * ε) ^ 2 + (t * u.2 0 0) ^ 2 = t ^ 2 * (1 + u.2 0 0 ^ 2) by
    linear_combination t ^ 2 * hε2]
  field_simp

/-- **Two points that meet inside the plane see each other turn once**: with the angle of the edge
between them, over `π`, the fibre integral is `2`. -/
theorem hiddenFaceIntegral_turn (v : Fin 0 → EuclideanSpace ℝ (Fin (1 + 1))) :
    hiddenFaceIntegral turnInteraction (planeData Set.univ) (fun _ : Fin (0 + 2) => ()) turnJoin
      planePoint v = 2 := by
  have hlim : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ u : ConfigurationVector 1 0 1,
      (Filter.limUnder (nhdsWithin 0 (Set.Ioi 0)) fun t =>
        hiddenFaceIntegrand turnInteraction (planeData Set.univ) (fun _ : Fin (0 + 2) => ())
          turnJoin planePoint ε v t u) = ε * (Real.pi⁻¹ * (1 + u.2 0 0 ^ 2)⁻¹) := fun ε hε u =>
    limUnder_eq_of_eventually_eq <| by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds one_pos)] with
        t ht ht'
      exact hiddenFaceIntegrand_turn hε ht ht' u v
  have hint : ∀ (ε : ℝ) (f : ℝ → ℝ), ε ≠ 0 →
      ∫ u in interiorDomain (n := 1) (j := 0) ε, f (u.2 0 0) = ∫ s, f s := fun ε f hε => by
    have hD : interiorDomain (n := 1) (j := 0) ε = relativeDomain (n := 1) (k' := 0) 1 :=
      Set.ext fun u => ⟨fun _ => ⟨fun v => v.elim0, fun a b _ => Subsingleton.elim (α := Fin 1) a b,
        Function.injective_of_subsingleton _⟩, fun _ a b hab => by
          have h := congrArg (fun z : EuclideanSpace ℝ (Fin (1 + 1)) => z 0) hab
          fin_cases a <;> fin_cases b <;> simp [interiorRelative, hε, hε.symm] at h ⊢⟩
    rw [hD, integral_relativeDomain_line]
  unfold hiddenFaceIntegral
  simp only [hlim 1 (Or.inl rfl), hlim (-1) (Or.inr rfl)]
  rw [hint 1 (fun s => 1 * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹)) one_ne_zero,
    hint (-1) (fun s => -1 * (Real.pi⁻¹ * (1 + s ^ 2)⁻¹)) (by norm_num)]
  simp only [integral_const_mul, integral_univ_inv_one_add_sq]
  field_simp
  norm_num

end

end BVBFV.CollapseSanity
