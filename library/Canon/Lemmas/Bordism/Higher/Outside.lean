import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Families that are constant outside the standard simplex

For `l ≥ 2` the part of the extended simplex `|Δ^l|_e` outside the standard simplex is
connected.  A family of sets over the extended `l`-simplex whose members are constant near every
point outside the standard simplex therefore has one and the same member over all these points
(`HigherBord.Total.fibre_eq_of_eventually_const_outside`).
-/

open scoped Topology

namespace HigherBord

variable {r d l : ℕ}

/-- The point `(1 - t) s + t s'` of the extended simplex, for the parameter `t` clamped to the
unit interval: a path from `s` to `s'` along the segment between them. -/
noncomputable def ExtSimplex.lineTo (s s' : ExtSimplex l) (t : ℝ) : ExtSimplex l :=
  ⟨(1 - max 0 (min 1 t)) • s.1 + max 0 (min 1 t) • s'.1, by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, s.2, s'.2]
    ring⟩

theorem ExtSimplex.continuous_lineTo (s s' : ExtSimplex l) :
    Continuous (ExtSimplex.lineTo s s') := by
  have hc : Continuous fun t : ℝ => max 0 (min 1 t) :=
    continuous_const.max (continuous_const.min continuous_id)
  exact Continuous.subtype_mk
    (((continuous_const.sub hc).smul continuous_const).add (hc.smul continuous_const)) _

theorem ExtSimplex.lineTo_zero (s s' : ExtSimplex l) : ExtSimplex.lineTo s s' 0 = s := by
  apply Subtype.ext
  simp [ExtSimplex.lineTo]

theorem ExtSimplex.lineTo_one (s s' : ExtSimplex l) : ExtSimplex.lineTo s s' 1 = s' := by
  apply Subtype.ext
  simp [ExtSimplex.lineTo]

/-- The segment between two points with negative `i`-th coordinate consists of such points. -/
theorem ExtSimplex.lineTo_neg {s s' : ExtSimplex l} {i : Fin (l + 1)} (hs : s.1 i < 0)
    (hs' : s'.1 i < 0) (t : ℝ) : (ExtSimplex.lineTo s s' t).1 i < 0 := by
  have h0 : 0 ≤ max 0 (min 1 t) := le_max_left _ _
  have h1 : max 0 (min 1 t) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  change (1 - max 0 (min 1 t)) * s.1 i + max 0 (min 1 t) * s'.1 i < 0
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (s.1 i) (s'.1 i)) (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left (le_max_right (s.1 i) (s'.1 i)) h0, max_lt hs hs']

/-- With at least three vertices, any two of the outer half-spaces `s_i < 0` and `s_j < 0` of
the extended simplex meet. -/
theorem ExtSimplex.exists_neg_neg (i j : Fin (l + 3)) :
    ∃ p : ExtSimplex (l + 2), p.1 i < 0 ∧ p.1 j < 0 := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({i, j} : Finset (Fin (l + 3)))) (t := Finset.univ) (by
      have := Finset.card_le_two (a := i) (b := j)
      simp only [Finset.card_univ, Fintype.card_fin]
      omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨hci, hcj⟩ := hc
  have hneg : ∀ a b : Fin (l + 3), (Pi.single a (-1) : Fin (l + 3) → ℝ) b ≤ 0 := fun a b => by
    rcases eq_or_ne b a with rfl | hab
    · simp
    · simp [Pi.single_eq_of_ne hab]
  refine ⟨⟨Pi.single i (-1) + Pi.single j (-1) + Pi.single c 3, ?_⟩, ?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    norm_num
  · have h1 := hneg j i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hci)]
    linarith
  · have h1 := hneg i j
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hcj)]
    linarith

/-- For `l ≥ 2` constancy outside the standard simplex leaves a single member there.  Let `M` be
a family of sets over the extended simplex of dimension `l + 2` whose members are constant near
every point outside the standard simplex.  Then the members of `M` over any two points outside
the standard simplex are equal. -/
theorem Total.fibre_eq_of_eventually_const_outside (M : Set (Total r d (l + 2)))
    (h : ∀ s : ExtSimplex (l + 2), (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ M} = {y | (y.1, y.2, s) ∈ M})
    {s s' : ExtSimplex (l + 2)} (hs : ∃ i, s.1 i < 0) (hs' : ∃ i, s'.1 i < 0) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s) ∈ M} = {y | (y.1, y.2, s') ∈ M} := by
  have key : ∀ (i : Fin (l + 3)) (a b : ExtSimplex (l + 2)), a.1 i < 0 → b.1 i < 0 →
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, a) ∈ M} = {y | (y.1, y.2, b) ∈ M} := by
    intro i a b ha hb
    let F : ℝ → Set ((Fin r → ℝ) × (Fin d → ℝ)) := fun t =>
      {y | (y.1, y.2, ExtSimplex.lineTo a b t) ∈ M}
    have hF : IsLocallyConstant F := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro t
      exact (ExtSimplex.continuous_lineTo a b).continuousAt.eventually
        (h (ExtSimplex.lineTo a b t) ⟨i, ExtSimplex.lineTo_neg ha hb t⟩)
    have hc := hF.apply_eq_of_preconnectedSpace 0 1
    simp only [F, ExtSimplex.lineTo_zero, ExtSimplex.lineTo_one] at hc
    exact hc
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := hs'
  obtain ⟨p, hpi, hpj⟩ := ExtSimplex.exists_neg_neg i j
  exact (key i s p hi hpi).trans (key j p s' hpj hj)

/-- The edge of the extended simplex from the vertex `a` to a different vertex `b` carries the
points of the extended `1`-simplex outside the standard simplex to points outside the standard
simplex. -/
theorem ExtSimplex.exists_map_edge_neg {a b : Fin (l + 1)} (hab : a ≠ b) {s : ExtSimplex 1}
    (hs : ∃ i, s.1 i < 0) : ∃ i, (ExtSimplex.map ![a, b] s).1 i < 0 := by
  have ha : (ExtSimplex.map ![a, b] s).1 a = s.1 0 := by
    simp [ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two, hab.symm]
  have hb : (ExtSimplex.map ![a, b] s).1 b = s.1 1 := by
    simp [ExtSimplex.map, ExtSimplex.pushforward, Finset.sum_filter, Fin.sum_univ_two, hab]
  obtain ⟨i, hi⟩ := hs
  fin_cases i
  · exact ⟨a, by rw [ha]; exact hi⟩
  · exact ⟨b, by rw [hb]; exact hi⟩

/-- An edge of a family that is constant outside the standard simplex, in dimension at least
`2`, has the same member before its start and after its end.  Let `M` be a family of sets over
the extended simplex of dimension `l + 2` whose members are constant near every point outside
the standard simplex, and `a ≠ b` two vertices.  Then the members of `M` over the images, under
the edge from `a` to `b`, of any two points of the extended `1`-simplex outside the standard
simplex are equal. -/
theorem Total.fibre_edge_eq_of_eventually_const_outside (M : Set (Total r d (l + 2)))
    (h : ∀ s : ExtSimplex (l + 2), (∃ i, s.1 i < 0) → ∀ᶠ s' in 𝓝 s,
      {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, s') ∈ M} = {y | (y.1, y.2, s) ∈ M})
    {a b : Fin (l + 3)} (hab : a ≠ b) {s s' : ExtSimplex 1} (hs : ∃ i, s.1 i < 0)
    (hs' : ∃ i, s'.1 i < 0) :
    {y : (Fin r → ℝ) × (Fin d → ℝ) | (y.1, y.2, ExtSimplex.map ![a, b] s) ∈ M} =
      {y | (y.1, y.2, ExtSimplex.map ![a, b] s') ∈ M} :=
  Total.fibre_eq_of_eventually_const_outside M h (ExtSimplex.exists_map_edge_neg hab hs)
    (ExtSimplex.exists_map_edge_neg hab hs')

end HigherBord
