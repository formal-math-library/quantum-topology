import Canon.Knot.Transverse.BraidAxis
import Canon.Lemmas.Braid.AngularForm
import Canon.Lemmas.Braid.BraidedFamily
import Canon.Lemmas.Braid.ClosedBraid.BraidedMoves
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Knot.ShiftedCircles
import Canon.Lemmas.Knot.Transverse.ClosedBraidSums
import Canon.Lemmas.Knot.WindingLoop

/-!
# Tests for closed braids about the axis and the braids they represent

Circles about the axis, counterclockwise seen from above, are closed braids, circles beside it or
run clockwise are not; a link through the axis, or one whose angle stands still or runs back, is
not; every half-plane through the axis meets a component in equally many points; the closed
braid of a word represents the braid of the word, every closed braid represents
some braid, a closed braid is a closure of each braid it represents, and the
number of strands is determined, so that the circle, though it is a closure of `σ₀` in `B₂`, does
not represent it.  The closed braid of a word represents the cyclic rotations of the word, and all
braids that it represents have one exponent sum, so it does not represent both a generator of `B₂`
and its inverse.
-/

namespace Knot.Link

open scoped Manifold ContDiff

namespace BraidAxisSanity

variable {m n : ℕ}

/-- A closed braid misses the axis, and along it the polar angle increases. -/
theorem isClosedBraidAboutAxis_spec (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    (h : L.IsClosedBraidAboutAxis) (i : Fin m)
    (t : ℝ) : (L i t 0 ≠ 0 ∨ L i t 1 ≠ 0) ∧
      0 < (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) /
        (L i t 0 ^ 2 + L i t 1 ^ 2) := by
  have h2 := Braid.IsBraided.sq_add_sq_pos h i t
  refine ⟨?_, div_pos (h i t) h2⟩
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  simp [hc.1, hc.2] at h2

/-- Example. The circle `(c + r cos t, r sin t, a sin t)` is a closed braid when it winds round
the axis: `|c| < r`, at any height. -/
theorem isClosedBraidAboutAxis_inclinedCircle (c r a : ℝ) (hr : 0 < r) (hc : |c| < r) :
    (inclinedCircle c r a hr.ne').IsClosedBraidAboutAxis := by
  intro i t
  rw [deriv_inclinedCircle]
  simp [inclinedCurve]
  have h1 := Real.sin_sq_add_cos_sq t
  have h4 : -|c| ≤ c * Real.cos t := by
    have := abs_mul c (Real.cos t) ▸ mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one t)
    linarith [neg_abs_le (c * Real.cos t)]
  nlinarith [mul_pos hr (show 0 < r + c * Real.cos t by linarith),
    (by linear_combination r ^ 2 * h1 :
      r ^ 2 * Real.sin t ^ 2 + r ^ 2 * Real.cos t ^ 2 = r ^ 2)]

/-- Example. The unit circle of the plane is a closed braid. -/
theorem isClosedBraidAboutAxis_unknot : Knot.unknot.IsClosedBraidAboutAxis := by
  rw [← inclinedCircle_eq_unknot]
  exact isClosedBraidAboutAxis_inclinedCircle 0 1 0 one_pos (by norm_num)

/-- Non-example. A circle beside the axis is no closed braid. -/
theorem not_isClosedBraidAboutAxis_beside :
    ¬ (inclinedCircle 3 1 0 one_ne_zero).IsClosedBraidAboutAxis := by
  intro h
  have h0 := h 0 Real.pi
  rw [deriv_inclinedCircle] at h0
  norm_num [inclinedCurve] at h0

/-- Non-example. The unit circle run clockwise is no closed braid. -/
theorem not_isClosedBraidAboutAxis_reverse : ¬ Knot.unknot.reverse.IsClosedBraidAboutAxis := by
  intro h
  have h0 := h 0 0
  have hfun : (Knot.unknot.reverse 0 : ℝ → EuclideanSpace ℝ (Fin 3)) =
      fun t => unknot 0 (-t) := funext fun _ => rfl
  rw [hfun, deriv_comp_neg] at h0
  rw [show (Knot.unknot 0 : ℝ → EuclideanSpace ℝ (Fin 3)) = unknotCurve from rfl] at h0
  norm_num [unknotCurve, (hasDerivAt_unknotCurve 0).deriv] at h0

/-- Non-example. A circle through the axis is no closed braid, though it never turns clockwise. -/
theorem not_isClosedBraidAboutAxis_throughAxis :
    ¬ (inclinedCircle 1 1 0 one_ne_zero).IsClosedBraidAboutAxis := by
  intro h
  have h0 := h 0 Real.pi
  rw [deriv_inclinedCircle] at h0
  norm_num [inclinedCurve] at h0

/-- Non-example. A loop that winds once about the axis, off it, is no closed braid if its angle
stands still or runs back somewhere. -/
theorem not_isClosedBraidAboutAxis_windingLoop (a : ℝ) (ha : 1 ≤ a) :
    ¬ (windingLoop a).IsClosedBraidAboutAxis := by
  intro h
  have h0 := h 0 Real.pi
  rw [windingLoop_angular, Real.cos_pi] at h0
  norm_num at h0
  linarith

/-- Example. The same loop is a closed braid when its angular speed `1 + a cos t` stays
positive. -/
theorem isClosedBraidAboutAxis_windingLoop (a : ℝ) (ha : |a| < 1) :
    (windingLoop a).IsClosedBraidAboutAxis := by
  intro i t
  rw [windingLoop_angular]
  have h1 : |a * Real.cos t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one t)
  exact mul_pos (pow_pos (by linarith [Real.neg_one_le_cos t]) 2)
    (by linarith [neg_abs_le (a * Real.cos t)])

/-- Every half-plane through the axis meets a component of a closed braid in equally many points,
at least one. -/
theorem exists_ncard_halfPlane {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.IsClosedBraidAboutAxis) (i : Fin m) :
    ∃ d : ℕ, 0 < d ∧ ∀ φ : ℝ, {p | p ∈ Set.range (L i) ∧
      ∃ r > 0, p 0 = r * Real.cos φ ∧ p 1 = r * Real.sin φ}.ncard = d := by
  obtain ⟨D, ρ, ζ, Ψ, hψ, hψd, hψp, hD, -, -, -, -, hρ, hco⟩ := exists_reparam_angular_form L h
  refine ⟨D i, hD i, fun φ => ?_⟩
  have hd : (0 : ℝ) < D i := by exact_mod_cast hD i
  set g : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => L i (Ψ i t) with hg
  have hgp : Function.Periodic g (2 * Real.pi) := fun t => by
    simp only [hg, hψp i t, L.periodic i (Ψ i t)]
  have hmono : StrictMono (Ψ i) := strictMono_of_deriv_pos (hψd i)
  have hx : ∀ t, g t 0 = ρ i t * Real.cos (D i * t) := fun t => (hco i t).1
  have hy : ∀ t, g t 1 = ρ i t * Real.sin (D i * t) := fun t => (hco i t).2.1
  have hshift : Function.Periodic (fun t => Ψ i t - t) (2 * Real.pi) := fun t => by
    simp only [hψp i t]
    ring
  have hinj : Function.Injective fun j : Fin (D i) => g ((φ + 2 * Real.pi * j) / D i) := by
    intro j j' e
    obtain ⟨-, k, hk⟩ := L.injective' i i _ _ e
    have h1 := hshift.int_mul k ((φ + 2 * Real.pi * j') / D i)
    beta_reduce at h1
    have h2 := hmono.injective (a₁ := (φ + 2 * Real.pi * j) / D i)
      (a₂ := (φ + 2 * Real.pi * j') / D i + k * (2 * Real.pi)) (by linarith)
    field_simp at h2
    have h3 : ((j : ℤ) : ℝ) = ((j' + k * D i : ℤ) : ℝ) := by
      push_cast
      exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
    have h4 : (j : ℤ) = j' + k * D i := by exact_mod_cast h3
    refine Fin.ext ?_
    have h5 := congrArg (· % (D i : ℤ)) h4
    simp only [Int.add_mul_emod_self_right] at h5
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h5
    exact_mod_cast h5
  suffices {p | p ∈ Set.range (L i) ∧ ∃ r > 0, p 0 = r * Real.cos φ ∧ p 1 = r * Real.sin φ} =
      Set.range fun j : Fin (D i) => g ((φ + 2 * Real.pi * j) / D i) by
    rw [this, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨s, rfl⟩, r, hr, h0, h1⟩
    obtain ⟨t, ht⟩ : ∃ t, g t = L i s := by
      have hcont : Continuous (Ψ i) := (hψ i).continuous
      have hs := toIcoMod_mem_Ico Real.two_pi_pos (Ψ i 0) s
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc Real.two_pi_pos.le hcont.continuousOn
        ⟨hs.1, (by
          have e := hψp i 0
          rw [zero_add] at e
          rw [e]
          exact hs.2.le)⟩
      refine ⟨t, ?_⟩
      simp only [hg, ht]
      rw [toIcoMod, zsmul_eq_mul]
      exact Function.Periodic.sub_int_mul_eq (L.periodic i) _
    rw [← ht, hx] at h0
    rw [← ht, hy] at h1
    have hrr : ρ i t = r := (pow_left_inj₀ (hρ i t).le hr.le two_ne_zero).1 (by
      linear_combination (ρ i t * Real.cos (D i * t) + r * Real.cos φ) * h0 +
        (ρ i t * Real.sin (D i * t) + r * Real.sin φ) * h1 -
        ρ i t ^ 2 * Real.sin_sq_add_cos_sq (D i * t) + r ^ 2 * Real.sin_sq_add_cos_sq φ)
    rw [hrr] at h0 h1
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj
      (mul_left_cancel₀ hr.ne' h0) (mul_left_cancel₀ hr.ne' h1))
    refine ⟨⟨(k % D i).toNat, by
      have := Int.emod_lt_of_pos k (by exact_mod_cast hD i : (0 : ℤ) < D i)
      have := Int.emod_nonneg k (by exact_mod_cast (hD i).ne' : (D i : ℤ) ≠ 0)
      omega⟩, ?_⟩
    rw [← ht, ← hgp.int_mul (k / D i) ((φ + 2 * Real.pi * ((k % D i).toNat : ℕ)) / D i)]
    congr 1
    have hm : (((k % D i).toNat : ℕ) : ℝ) + D i * ((k / D i : ℤ) : ℝ) = k := by
      have h6 : (((k % D i).toNat : ℕ) : ℤ) + D i * (k / D i) = k := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast (hD i).ne'))]
        exact Int.emod_add_mul_ediv k _
      exact_mod_cast h6
    field_simp
    linear_combination 2 * Real.pi * hm - hk
  · rintro ⟨j, rfl⟩
    refine ⟨⟨_, rfl⟩, ρ i ((φ + 2 * Real.pi * j) / D i), hρ i _, ?_, ?_⟩ <;>
      simp only [hx, hy] <;> congr 1 <;>
      rw [mul_div_cancel₀ _ hd.ne', mul_comm (2 * Real.pi)]
    · exact Real.cos_add_nat_mul_two_pi φ j
    · exact Real.sin_add_nat_mul_two_pi φ j

/-- The closed braid of a word represents the braid of the word. -/
theorem representsBraid_of_isClosedBraid {w : List (Fin (n - 1) × Bool)}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : Braid.IsClosedBraid w C) :
    C.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) :=
  ⟨w, C, 1, fun _ => C, rfl, h, isSmoothFamily_const C, rfl, rfl, fun _ => h.isBraided⟩

/-- Example. The unit circle represents the braid on one strand. -/
theorem representsBraid_unknot : Knot.unknot.RepresentsBraid (1 : Braid.BraidGroup 1) := by
  have h := representsBraid_of_isClosedBraid Braid.ClosedBraid.isClosedBraid_nil_unknot
  rwa [show Braid.BraidGroup.mk 1 (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))) = 1 from
    map_one _] at h

/-- A link that represents a braid is a closed braid about the axis. -/
theorem isClosedBraidAboutAxis_of_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    (h : L.RepresentsBraid β) : L.IsClosedBraidAboutAxis := by
  obtain ⟨w, C, σ, F, -, -, -, h0, -, hF⟩ := h
  intro i t
  have := hF 0 (σ.symm i) t
  rw [h0] at this
  simp only [Link.reindex, Link.sublink, Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at this
  exact this

/-- Renumbering the components changes neither the closed braids nor the braids represented. -/
theorem representsBraid_reindex {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    (h : L.RepresentsBraid β) (τ : Equiv.Perm (Fin m)) : (L.reindex τ).RepresentsBraid β := by
  obtain ⟨w, C, σ, F, hw, hC, hs, h0, h1, hF⟩ := h
  refine ⟨w, C, τ⁻¹ * σ, F, hw, hC, hs, ?_, h1, hF⟩
  rw [h0, reindex_reindex, mul_inv_cancel_left]

/-- Deforming a closed braid through closed braids does not change the braids it represents. -/
theorem representsBraid_of_joinedThrough {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    (h : L'.RepresentsBraid β) (hL : JoinedThrough IsClosedBraidAboutAxis L L') :
    L.RepresentsBraid β := by
  obtain ⟨w, C, σ, F, hw, hC, hs, h0, h1, hF⟩ := h
  obtain ⟨G, hG, g0, g1, gP⟩ := (hL.reindex σ fun K hK i t => hK (σ i) t).trans
    ⟨F, hs, h0, h1, hF⟩
  exact ⟨w, C, σ, G, hw, hC, hG, g0, g1, gP⟩

/-- Every closed braid about the axis represents a braid on some number of strands. -/
theorem exists_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.IsClosedBraidAboutAxis) :
    ∃ (n : ℕ) (β : Braid.BraidGroup n), L.RepresentsBraid β := by
  obtain ⟨N, w, C, hC, F, hF, h0, h1, hP⟩ :=
    Braid.IsBraided.exists_isClosedBraid_joinedThrough h
  exact ⟨N, _, w, C, 1, F, rfl, hC, hF, h0, h1, hP⟩

/-- The conjugacy class is what is represented: a closed braid of a word whose last letter is `x`
represents, besides the braid of the word, the braid of the word with `x` moved to the front, the
conjugate by that letter. -/
theorem representsBraid_cyclic {w : List (Fin (n - 1) × Bool)} {x : Fin (n - 1) × Bool}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : Braid.IsClosedBraid (w ++ [x]) C) :
    C.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk (w ++ [x]))) ∧
      C.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk (x :: w))) := by
  refine ⟨representsBraid_of_isClosedBraid h, ?_⟩
  obtain ⟨C', hC', σ, hσ⟩ := h.exists_braidIsotopic_rotate x w
  obtain ⟨F, hs, h0, h1, hF⟩ := hσ
  exact ⟨x :: w, C', σ, F, rfl, hC', hs, h0, h1, hF⟩

open Filter Topology in
/-- Braids that one closed braid represents have equal exponent sums: `4π` times the exponent
sum is the linking integral of the closed braid with a small vertical push-off, which does not
change along deformations through closed braids. -/
theorem exponentSum_eq_of_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β β' : Braid.BraidGroup n} (h : L.RepresentsBraid β) (h' : L.RepresentsBraid β') :
    Braid.BraidGroup.exponentSum n β = Braid.BraidGroup.exponentSum n β' := by
  have key : ∀ {γ : Braid.BraidGroup n}, L.RepresentsBraid γ → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∑ i, ∑ j, linkingIntegral (L i) (fun t => L j t + ε • EuclideanSpace.single 2 1) =
        4 * Real.pi * ((Multiplicative.toAdd (Braid.BraidGroup.exponentSum n γ) : ℤ) : ℝ) := by
    rintro γ ⟨w, C, σ, F, hw, ⟨f, hC⟩, hF, h0, h1, hB⟩
    filter_upwards [Braid.eventually_sum_linkingIntegral_vertical_eq_of_family hF hB,
      hC.eventually_sum_linkingIntegral_vertical] with ε e1 e2
    rw [← hw, ← e2, ← h1, ← e1, h0]
    exact ((Equiv.sum_comp σ _).symm).trans
      (Finset.sum_congr rfl fun i _ => (Equiv.sum_comp σ _).symm)
  obtain ⟨ε, e, e'⟩ := ((key h).and (key h')).exists
  have := mul_left_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0) (e.symm.trans e')
  exact Multiplicative.toAdd.injective (Int.cast_injective this)

/-- Non-example. No closed braid represents both the generator of `B₂` and its inverse, although
the closures of both are unknots. -/
theorem not_representsBraid_σ_and_inv {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (h : L.RepresentsBraid (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2)) :
    ¬ L.RepresentsBraid (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2)⁻¹ := fun h' => by
  have e := congrArg Multiplicative.toAdd (exponentSum_eq_of_representsBraid h h')
  rw [Braid.BraidGroup.toAdd_exponentSum_σ, Braid.BraidGroup.toAdd_exponentSum_σ_inv] at e
  exact absurd e (by norm_num)

/-- A closed braid is, up to isotopy, a closure of every braid that it represents. -/
theorem isClosure_of_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    (h : L.RepresentsBraid β) : Braid.IsClosure β L := by
  obtain ⟨w, C, σ, F, hw, hC, hs, h0, h1, -⟩ := h
  exact (show Braid.IsClosure β (L.reindex σ) from
    ⟨w, C, hw, hC, IsotopicB.symm ⟨F, hs, h0, h1⟩⟩).of_equivalent (equivalent_reindex L σ).symm

/-- The number of strands is the number of turns about the axis: the integral of `dθ` over the
link is `2π n`. -/
theorem totalTurn_of_representsBraid {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    (h : L.RepresentsBraid β) : Braid.totalTurn L = n * (2 * Real.pi) := by
  obtain ⟨w, C, σ, F, -, hC, hs, h0, h1, hF⟩ := h
  have e := Braid.totalTurn_eq_of_joinedThrough
    (show JoinedThrough Braid.IsBraided (L.reindex σ) C from ⟨F, hs, h0, h1, hF⟩)
  rw [hC.totalTurn_eq] at e
  refine Eq.trans ?_ e
  unfold Braid.totalTurn
  exact (Equiv.sum_comp σ fun i => ∫ t in (0 : ℝ)..2 * Real.pi,
    (L i t 0 * deriv (L i) t 1 - L i t 1 * deriv (L i) t 0) / (L i t 0 ^ 2 + L i t 1 ^ 2)).symm

/-- The number of strands of a represented braid is determined by the closed braid. -/
theorem strands_unique {n' : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {β : Braid.BraidGroup n}
    {β' : Braid.BraidGroup n'} (h : L.RepresentsBraid β) (h' : L.RepresentsBraid β') :
    n = n' := by
  have e := (totalTurn_of_representsBraid h).symm.trans (totalTurn_of_representsBraid h')
  exact_mod_cast mul_right_cancel₀ (by positivity) e

/-- Non-example. The unit circle is a closure of the generator of `B₂`, and it does not represent
it: it turns only once about the axis. -/
theorem not_representsBraid_unknot_σ :
    Braid.IsClosure (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) Knot.unknot ∧
      ¬ Knot.unknot.RepresentsBraid (Braid.BraidGroup.σ 0 : Braid.BraidGroup 2) := by
  refine ⟨?_, fun h => absurd (strands_unique representsBraid_unknot h) (by norm_num)⟩
  have h := Braid.ClosedBraid.isClosure_one_unknot.stabilise (0 : Fin (1 + 1 - 1)) rfl true
  simpa using h

/-- Non-example. A circle beside the axis represents no braid. -/
theorem not_representsBraid_beside {β : Braid.BraidGroup n} :
    ¬ (inclinedCircle 3 1 0 one_ne_zero).RepresentsBraid β :=
  fun h => not_isClosedBraidAboutAxis_beside (isClosedBraidAboutAxis_of_representsBraid h)

/-- The link without components is a closed braid, and it represents the braid on no strand. -/
theorem representsBraid_empty (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    L.IsClosedBraidAboutAxis ∧ L.RepresentsBraid (1 : Braid.BraidGroup 0) := by
  refine ⟨fun i => i.elim0, [], L, 1, fun _ => L, map_one _,
    ⟨Fin.elim0, fun k => k.elim0, fun c => c.elim0⟩, isSmoothFamily_const L, rfl, rfl,
    fun _ i => i.elim0⟩

end BraidAxisSanity

end Knot.Link
