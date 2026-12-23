/-
Tests for two-legged series.
-/
import Canon.Jacobi.TwoLegged
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.Forest.Glue
import Canon.Lemmas.Jacobi.OneLeg
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.SplitSumValues
import Canon.Lemmas.Jacobi.SO3Homogeneous
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.Jacobi.Wheeling.Bijective
import Canon.Lemmas.Jacobi.Wheeling.LegGrading
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue
import Canon.Lemmas.Jacobi.TwoLeggedPart.TwoStrands

/-!
# Tests for two-legged series

The series that is the strut and the series that is the wheel with two spokes are two-legged; the
one that is the wheel with four spokes is not. The two-legged series are those that the operation
`D ↦ 2 ^ n D`, for a diagram `D` with `n` legs, multiplies by `4`; a diagram with two legs that is
not connected has class zero.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

namespace TwoLeggedSanity

variable (k : Type*) [Field k] [CharZero k]

/-- The series with the single term `y`, of degree `d`. -/
def single (d : ℕ) (y : OpenSpace k)
    (hy : y ∈ degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  ⟨PowerSeries.mk fun n => if n = d then y else 0, fun n => by
    rw [PowerSeries.coeff_mk]
    split_ifs with h
    · exact h ▸ hy
    · exact Submodule.zero_mem _⟩

theorem component_single (d : ℕ) (y : OpenSpace k) (hy) (n : ℕ) :
    GradedCompletion.component _ n (single k d y hy) = if n = d then y else 0 := by
  change PowerSeries.coeff n (PowerSeries.mk fun i => if i = d then y else 0) = _
  exact PowerSeries.coeff_mk _ _

/-- The series of the wheel with `n` spokes. -/
def wheelSeries (n : ℕ) : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  single k n (wheel k n) (wheel_mem_degreePart k n)

/-- The series of the strut. -/
def strutSeries : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  single k strut.degree (of k _ strut) (TangleSpace.of_mem_degreePart k _ strut)

/-- The series of the wheel with two spokes is two-legged. -/
theorem isTwoLegged_wheelSeries_two : IsTwoLegged k (wheelSeries k 2) := fun d => by
  rw [wheelSeries, component_single]
  split_ifs with h
  · exact Submodule.subset_span ⟨wheelDiagram 2, WheelSanity.wheelGraph_connected 1,
      Fintype.card_fin 2, (WheelSanity.wheelDiagram_degree 2).trans h.symm, rfl⟩
  · exact Submodule.zero_mem _

/-- The edge of the wheel with four spokes to which a half-edge belongs. -/
def wheelFourEdge : HalfEdge (Fin 4) (Fin 4) → Fin 8
  | Sum.inl (v, i) => ![![0, 4, 7], ![1, 5, 4], ![2, 6, 5], ![3, 7, 6]] v i
  | Sum.inr l => ![0, 1, 2, 3] l

theorem stateSum_wheelGraph_four :
    (wheelGraph 4).stateSum epsilonInt (fun _ => 0) = 2 := by
  rw [Diagram.stateSum_eq_sum_comp epsilonInt (wheelGraph 4) _ wheelFourEdge (by decide)
    (by decide)]
  simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
  decide +kernel

omit [CharZero k] in
/-- The weight system of the cross product takes the value `2` on the wheel with four spokes at
the first basis vector. -/
theorem so3Open_wheel_four : so3Open k ![1, 0, 0] (of k _ (wheelDiagram 4)) = 2 := by
  rw [so3Open_of_intCast, Finset.sum_eq_single (fun _ : (wheelDiagram 4).L => (0 : Fin 3))]
  · show (((wheelGraph 4).stateSum epsilonInt fun _ => 0 : ℤ) : k) * _ = 2
    rw [stateSum_wheelGraph_four]
    simp
  · intro c _ hc
    obtain ⟨l, hl⟩ := Function.ne_iff.mp hc
    refine mul_eq_zero_of_right _ (List.prod_eq_zero (List.mem_map.mpr ⟨l, ?_, ?_⟩))
    · exact List.mem_finRange l
    · generalize c l = i at hl
      fin_cases i <;> simp_all
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The series of the wheel with four spokes, which has four legs, is not two-legged. -/
theorem not_isTwoLegged_wheelSeries_four : ¬ IsTwoLegged k (wheelSeries k 4) := by
  intro h
  have h4 := h 4
  rw [wheelSeries, component_single, if_pos rfl] at h4
  let F : OpenSpace k →ₗ[k] k :=
    so3Open k (fun i => 2 * ![(1 : k), 0, 0] i) - (4 : k) • so3Open k ![1, 0, 0]
  have hF : Submodule.span k {x | ∃ D : TangleDiagram Unit, D.graph.Connected ∧
      Fintype.card D.L = 2 ∧ D.degree = 4 ∧
        x = of k (fun _ : Unit => SiteKind.asterisk) D} ≤ LinearMap.ker F := by
    rw [Submodule.span_le]
    rintro _ ⟨D, -, hL, -, rfl⟩
    show F _ = 0
    simp only [F, LinearMap.sub_apply, LinearMap.smul_apply, so3Open_of_mul, hL]
    simp
    ring
  have h0 : F (wheel k 4) = 0 := hF h4
  have hc : Fintype.card (wheelDiagram 4).L = 4 := Fintype.card_fin 4
  simp only [F, wheel, LinearMap.sub_apply, LinearMap.smul_apply, so3Open_of_mul, hc,
    so3Open_wheel_four, smul_eq_mul] at h0
  norm_num at h0

/-- The series of the strut is two-legged. -/
theorem isTwoLegged_strutSeries : IsTwoLegged k (strutSeries k) := fun d => by
  rw [strutSeries, component_single]
  split_ifs with h
  · exact Submodule.subset_span ⟨strut, connected_strut, Fintype.card_fin 2, h.symm, rfl⟩
  · exact Submodule.zero_mem _

/-- An open diagram with one leg has class zero: placed on a circle it has. -/
theorem of_eq_zero_of_card_eq_one (D : TangleDiagram Unit) (h : Fintype.card D.L = 1) :
    of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
  have h1 : D.numLegs () = 1 := D.numLegs_unit.trans h
  refine (symmetrizationAt_bijective_of_circle (k := k) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ' := fun _ : Unit => SiteKind.circle)
    ⟨Or.inl rfl, rfl⟩ (fun _ ht => absurd rfl ht) (fun _ ht => absurd rfl ht)).1 ?_
  rw [map_zero]
  refine (lift_of _ _ _ _ _ _ D).trans ((orderingSum_of_numLegs_le_two
    (fun n => (n.factorial : k)⁻¹) rfl D (by omega)).trans ?_)
  rw [TangleSpace.of_eq_zero_of_numLegs_eq_one D h1, smul_zero]

/-- An open diagram with two legs that is not connected has class zero: its legs lie on different
components, and a component with one leg has class zero. -/
theorem of_eq_zero_of_not_connected {D : TangleDiagram Unit} (hL : Fintype.card D.L = 2)
    (hD : ¬ D.graph.Connected) : of k (fun _ : Unit => SiteKind.asterisk) D = 0 := by
  classical
  obtain ⟨p, q, -, hall⟩ := Nat.card_eq_two_iff.mp (Nat.card_eq_fintype_card.trans hL)
  have hleg : ∀ l : D.L, l = p ∨ l = q := fun l => hall.ge (Set.mem_univ l)
  have hpq : ¬ D.graph.Linked (Sum.inr p) (Sum.inr q) := fun hl => by
    have all : ∀ a, D.graph.Linked a (Sum.inr p) := by
      have hr : ∀ l : D.L, D.graph.Linked (Sum.inr l) (Sum.inr p) := fun l => by
        rcases hleg l with rfl | rfl
        exacts [Diagram.Linked.refl _ _, hl.symm]
      rintro (v | l)
      · obtain ⟨l, hv⟩ := D.linked_leg v
        exact hv.trans (hr l)
      · exact hr l
    exact hD ⟨⟨Sum.inr p⟩, fun a b => (all a).trans (all b).symm⟩
  have hP := D.isPart_linked p
  have h1 : of k (fun _ : Unit => SiteKind.asterisk) (D.restrict _ hP) = 0 :=
    of_eq_zero_of_card_eq_one k _ <| Fintype.card_eq_one_iff.mpr
      ⟨⟨p, Diagram.Linked.refl _ _⟩, fun ⟨l, hl⟩ => Subtype.ext <|
        (hleg l).resolve_right fun e => hpq (e ▸ hl)⟩
  rw [of_iso (iso_stack_restrict_restrict (fun _ => rfl) D _ _ hP (fun x => (hP x).not)
    fun _ => Iff.rfl),
    ← stack_of_of (k := k) (hκ := fun _ => Or.inr rfl), h1, map_zero, LinearMap.zero_apply]

/-- A series is two-legged exactly when the operation that multiplies each diagram by `2 ^ n`, for
`n` the number of its legs, multiplies the series by `4`. -/
theorem isTwoLegged_iff_legScale
    (β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))) :
    IsTwoLegged k β ↔ ∀ d, legScale k _ () rfl 2 (GradedCompletion.component _ d β) =
      (4 : k) • GradedCompletion.component _ d β := by
  constructor
  · refine fun h d => LinearMap.eqOn_span' (g := (4 : k) • LinearMap.id) ?_ (h d)
    rintro _ ⟨D, -, hL, -, rfl⟩
    rw [legScale_of, D.numLegs_unit, hL]
    norm_num
  · intro h d
    have key : LinearMap.id - legWeight k (fun _ : Unit => SiteKind.asterisk) () rfl
          (fun n => if n = 2 then 1 else 0) =
        legWeight k _ () rfl (fun n => ((2 : k) ^ n - 4)⁻¹) ∘ₗ
          (legScale k _ () rfl 2 - (4 : k) • LinearMap.id) := hom_ext fun D => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply, legWeight_of, legScale_of, ← sub_smul, map_smul, smul_smul]
      by_cases hn : D.numLegs () = 2
      · rw [hn]
        norm_num
      · have h4 : (2 : k) ^ D.numLegs () - 4 ≠ 0 := sub_ne_zero.mpr fun e => hn <|
          Nat.pow_right_injective le_rfl (show 2 ^ D.numLegs () = 2 ^ 2 by exact_mod_cast e)
        rw [if_neg hn, zero_smul, sub_zero, mul_inv_cancel₀ h4, one_smul]
    have hx := LinearMap.congr_fun key (GradedCompletion.component _ d β)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
      h d, sub_self, map_zero, sub_eq_zero] at hx
    rw [hx]
    refine (Submodule.map_span_le _ _ _).mpr ?_ (Submodule.mem_map_of_mem (β.2 d))
    rintro _ ⟨D, hD, rfl⟩
    rw [legWeight_of, D.numLegs_unit]
    split_ifs with hL
    · by_cases hc : D.graph.Connected
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨D, hc, hL, hD, rfl⟩)
      · rw [of_eq_zero_of_not_connected k hL hc, smul_zero]
        exact Submodule.zero_mem _
    · rw [zero_smul]
      exact Submodule.zero_mem _

end TwoLeggedSanity

end Jacobi

end
