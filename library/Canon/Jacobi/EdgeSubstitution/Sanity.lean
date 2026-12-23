/-
Tests for the insertion of a two-legged series into edges.
-/
import Canon.Jacobi.ChordSubstitution.Sanity
import Canon.Jacobi.EdgeSubstitution
import Canon.Jacobi.WheelDiagram.Sanity
import Canon.Lemmas.Jacobi.EdgeSubstitution.Lescop
import Canon.Lemmas.Jacobi.EdgeSubstitution.OneStrut
import Canon.Lemmas.Jacobi.SplitSumValues

/-!
# Tests for the insertion of a two-legged series into edges

* every two-legged series has exactly one map that puts it into the edges;
* it is multiplicative for the disjoint union, and the strut goes to the series;
* the strut put into the edges gives every diagram back;
* a diagram of degree `n` gets `n` copies: its value is multiplied by `r ^ n` when the series is
  multiplied by `r`, so `2 s`, with the strut `s`, multiplies the bubble by four;
* the identity does not put the strut and the bubble into the edges;
* on the circle Lescop's automorphism is the substitution of the series for chords; it is bijective
  exactly when the strut occurs in the series; it takes one chord to the symmetrization of the
  series, and the strut and the bubble give two crossing chords terms with the weights -24 and 24
  for the cross product.
-/

noncomputable section

namespace Jacobi.EdgeSubstitutionSanity

open TangleSpace TangleDiagram StatementNotions.StrutBubble ChordSubstitutionSanity

variable {k : Type*} [Field k] [CharZero k]
  {β : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))}

/-- **Every two-legged series has exactly one map that puts it into the edges.** -/
theorem existsUnique_isEdgeInsertion (hβ : IsTwoLegged k β) : ∃! Ψ, IsEdgeInsertion k β Ψ :=
  ⟨edgeMap hβ, (isEdgeInsertion_iff hβ).mpr rfl, fun _ => (isEdgeInsertion_iff hβ).mp⟩

/-- **The map is multiplicative** for the disjoint union of diagrams. -/
theorem exists_map_mul (hβ : IsTwoLegged k β) :
    ∃ Ψ, IsEdgeInsertion k β Ψ ∧ ∀ x y, Ψ (x * y) = Ψ x * Ψ y :=
  ⟨edgeMap hβ, (isEdgeInsertion_iff hβ).mpr rfl, edgeMap_mul hβ⟩

/-- **The strut goes to the series.** -/
theorem exists_map_openStrut (hβ : IsTwoLegged k β) :
    ∃ Ψ, IsEdgeInsertion k β Ψ ∧ Ψ (openStrut k) = β := by
  have h := (isEdgeInsertion_iff hβ).mpr rfl
  exact ⟨edgeMap hβ, h, h.map_openStrut hβ⟩

/-- The strut put into the edges gives every diagram back. -/
theorem isEdgeInsertion_openStrut_iff
    {Ψ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk))} :
    IsEdgeInsertion k (openStrut k) Ψ ↔ Ψ = LinearMap.id := by
  rw [isEdgeInsertion_iff (isTwoLegged_openStrut k), edgeMap_openStrut]

/-- The series whose only term is the diagram `D`. -/
abbrev single (k : Type*) [Field k] [CharZero k] (D : TangleDiagram Unit) :
    GradedCompletion (degreePart k (fun _ : Unit => SiteKind.asterisk)) :=
  GradedCompletion.ofHomogeneous _ D.degree ⟨of k _ D, of_mem_degreePart k _ D⟩

/-- With `n` cuts the series is put in `n` times. -/
theorem substitutedEdges_smul (r : k) (D : TangleDiagram Unit) {n : ℕ}
    (c : Fin n → HalfEdge D.V D.L) (N : ℕ) :
    substitutedEdges k (r • β) D c N = r ^ n • substitutedEdges k β D c N := by
  have h : ∀ d : Fin n → ℕ,
      (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) (r • β))).prod =
        r ^ n • (List.ofFn fun i => atChord k i (GradedCompletion.component _ (d i) β)).prod :=
    fun d => by
      have hr := List.smul_prod (List.ofFn fun i : Fin n =>
        atChord k i (GradedCompletion.component _ (d i) β)) r
      rw [List.length_ofFn, List.map_ofFn] at hr
      rw [hr]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => by
        rw [map_smul, map_smul]; rfl))
  rw [substitutedEdges, substitutedEdges, Finset.sum_congr rfl fun d _ => h d, ← Finset.smul_sum,
    map_smul, smul_comm]

/-- **A diagram of degree `n` gets `n` copies**: if `β` is multiplied by `r`, its value is
multiplied by `r ^ n`. -/
theorem map_single_smul {r : k} {Ψ Ψ'} (h : IsEdgeInsertion k β Ψ)
    (h' : IsEdgeInsertion k (r • β) Ψ') (D : TangleDiagram Unit) :
    Ψ' (single k D) = r ^ D.degree • Ψ (single k D) := by
  obtain ⟨n, c, hc⟩ := D.graph.exists_isSpreadByDegree
  obtain rfl : D.degree = n := by
    have hn := hc.two_mul
    rw [Nat.card_eq_fintype_card, Fintype.card_sum] at hn
    rw [degree]
    omega
  exact GradedCompletion.ext fun N => by
    rw [map_smul, h'.2 D c hc N, h.2 D c hc N, substitutedEdges_smul]

/-- The bubble is connected and of degree two, so it gets two copies: the series `2 s` multiplies it
by four. -/
theorem exists_map_bubble :
    ∃ Ψ, IsEdgeInsertion k ((2 : k) • openStrut k) Ψ ∧
      Ψ (single k (wheelDiagram 2)) = (4 : k) • single k (wheelDiagram 2) ∧
        single k (wheelDiagram 2) ≠ 0 := by
  obtain ⟨Ψ, h, -⟩ := existsUnique_isEdgeInsertion
    (StatementNotions.isTwoLegged_smul k (isTwoLegged_openStrut k) 2)
  refine ⟨Ψ, h, ?_, fun h0 => WheelSanity.wheel_two_ne_zero k ?_⟩
  · rw [map_single_smul (isEdgeInsertion_openStrut_iff.mpr rfl) h, LinearMap.id_apply]
    norm_num [show (wheelDiagram 2).degree = 2 from rfl]
  · have e := congrArg (GradedCompletion.component _ (wheelDiagram 2).degree) h0
    rwa [GradedCompletion.component_ofHomogeneous_self, map_zero] at e

/-- The identity does not put the strut and the bubble into the edges. -/
theorem not_isEdgeInsertion_id :
    ¬ IsEdgeInsertion k (strutBubble k) LinearMap.id := fun h => by
  have e := congrArg (GradedCompletion.component _ 2) (h.map_openStrut (isTwoLegged_strutBubble k))
  rw [LinearMap.id_apply, component_openStrut, component_strutBubble, if_neg (by decide),
    if_pos rfl, zero_add] at e
  exact WheelSanity.wheel_two_ne_zero k e.symm

/-! ### Lescop's automorphism -/

/-- **Lescop's automorphism is the substitution of the series for chords.** -/
theorem isLescopAutomorphism_iff_isPerChordSubstitution (hβ : IsTwoLegged k β) {ψ} :
    IsLescopAutomorphism k β ψ ↔ IsPerChordSubstitution k β ψ :=
  isLescopAutomorphism_iff hβ

/-- Every two-legged series has exactly one automorphism. -/
theorem existsUnique_isLescopAutomorphism (hβ : IsTwoLegged k β) :
    ∃! ψ, IsLescopAutomorphism k β ψ := by
  simpa only [isLescopAutomorphism_iff hβ] using existsUnique_isPerChordSubstitution k β hβ

/-- **It is bijective exactly when the strut occurs in the series.** -/
theorem bijective_iff (hβ : IsTwoLegged k β) {ψ} (h : IsLescopAutomorphism k β ψ) :
    Function.Bijective ψ ↔ GradedCompletion.component _ 1 β ≠ 0 := by
  obtain ⟨Ψ, hΨ, hψ⟩ := h
  obtain rfl := (isEdgeInsertion_iff hβ).mp hΨ
  have hχ := completedSymmetrization_bijective k
  have e : ψ ∘ completedSymmetrization k = completedSymmetrization k ∘ edgeMap hβ := funext hψ
  rw [← Function.Bijective.of_comp_iff ψ hχ, e, Function.Bijective.of_comp_iff' hχ]
  refine ⟨fun hb h0 => ?_, fun h1 => ?_⟩
  · obtain ⟨x, hx⟩ := hb.2 (openStrut k)
    have h0' : GradedCompletion.component _ 1 β = (0 : k) • of k _ SmallDiagram.strut := by
      rw [h0, zero_smul]
    have hx0 := component_edgeMap_of_mem_degreeGE hβ h0' (N := 0) (x := x)
      (GradedCompletion.mem_degreeGE.mpr fun d hd => absurd hd d.not_lt_zero)
    rw [hx, component_openStrut, if_neg zero_ne_one, pow_zero, one_smul] at hx0
    have hx1 := component_edgeMap_of_mem_degreeGE hβ h0' (N := 1) (x := x)
      (GradedCompletion.mem_degreeGE.mpr fun d hd => by rw [Nat.lt_one_iff.mp hd, ← hx0])
    rw [hx, component_openStrut, if_pos rfl, pow_one, zero_smul] at hx1
    exact SmallDiagram.of_strut_tmul_of_strut_ne_zero k _ (by rw [hx1, TensorProduct.zero_tmul])
  · obtain ⟨r, hr⟩ := hβ.exists_component_one
    exact edgeMap_bijective hβ (fun h => h1 (by rw [hr, h, zero_smul])) hr

/-- It takes one chord to the symmetrization of the series. -/
theorem exists_map_oneChord (hβ : IsTwoLegged k β) :
    ∃ ψ, IsLescopAutomorphism k β ψ ∧ ψ (oneChordSeries k) = completedSymmetrization k β := by
  obtain ⟨ψ, h, -⟩ := existsUnique_isLescopAutomorphism hβ
  exact ⟨ψ, h, map_oneChordSeries hβ ((isLescopAutomorphism_iff hβ).mp h)⟩

/-- The strut and the bubble give two crossing chords in degree three the terms with a bubble at one
of them, of weight -24, and in degree four the term with a bubble at both, of weight 24. -/
theorem exists_so3Closed_crossedChords :
    ∃ ψ, IsLescopAutomorphism k (strutBubble k) ψ ∧
      so3Closed k (GradedCompletion.component _ 3 (ψ (crossedChords k))) = -24 ∧
      so3Closed k (GradedCompletion.component _ 4 (ψ (crossedChords k))) = 24 := by
  obtain ⟨ψ, h, e⟩ := ChordSubstitutionSanity.exists_so3Closed_crossedChords k
  exact ⟨ψ, (isLescopAutomorphism_iff (isTwoLegged_strutBubble k)).mpr h, e⟩

end Jacobi.EdgeSubstitutionSanity

end
