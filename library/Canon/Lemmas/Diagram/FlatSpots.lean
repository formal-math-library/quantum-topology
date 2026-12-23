/-
Links that are straight and horizontal near given points.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.CrossingChange
import Canon.Lemmas.Diagram.FlatSpot
import Canon.Lemmas.Diagram.ParallelFamily
import Canon.Lemmas.Diagram.PlaneIsotopyLink

/-!
# Straight horizontal spots of links

A link has a plane diagram of given crossings whose circles are straight near given parameters off
the crossings, and the link over it can be chosen horizontal there.

## Main results

* `Diagram.PlaneDiagram.IsProjectionOf.exists_flat`: the straight horizontal spots.
* `Diagram.PD.IsMarking.of_agreesAtCrossings`: codes are read off the crossings.
-/

open scoped ContDiff Topology Manifold
open Set Filter

noncomputable section

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ} {D D' D'' : PlaneDiagram n}

theorem AgreesAtCrossings.refl (D : PlaneDiagram n) : D.AgreesAtCrossings D :=
  ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ _ _ _ => EventuallyEq.rfl, fun _ _ => Iff.rfl⟩

theorem AgreesAtCrossings.trans (h : D.AgreesAtCrossings D') (h' : D'.AgreesAtCrossings D'') :
    D.AgreesAtCrossings D'' :=
  ⟨fun i j s t hne => (h'.eq_iff i j s t hne).trans (h.eq_iff i j s t hne),
    fun i j s t hne e => (h'.eventuallyEq i j s t hne ((h.eq_iff i j s t hne).2 e)).trans
      (h.eventuallyEq i j s t hne e),
    fun i s => (h'.isOver_iff i s).trans (h.isOver_iff i s)⟩

/-- **Straight spots on all circles**, at given parameters off the crossings.  Off the parameters
within `ρ` of these the circles stay. -/
theorem exists_numberedIsotopic_flat_all (D : PlaneDiagram n) {l : Fin n → ℝ}
    (hl : ∀ i j t, D j t = D i (l i) → SameParam j i t (l i)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D₀ : PlaneDiagram n, D.NumberedIsotopic D₀ ∧ D.AgreesAtCrossings D₀ ∧
      (∀ i t, (∀ m : ℤ, ρ ≤ |t - l i - m * (2 * Real.pi)|) → D₀ i t = D i t) ∧
      ∀ i, ∃ d > 0, ∀ t, |t - l i| ≤ d → D₀ i t = D i (l i) + (t - l i) • deriv (D i) (l i) := by
  classical
  suffices h : ∀ S : Finset (Fin n), ∃ D₀ : PlaneDiagram n, D.NumberedIsotopic D₀ ∧
      D.AgreesAtCrossings D₀ ∧
      (∀ i t, (i ∈ S → ∀ m : ℤ, ρ ≤ |t - l i - m * (2 * Real.pi)|) → D₀ i t = D i t) ∧
      ∀ i ∈ S, ∃ d > 0, ∀ t, |t - l i| ≤ d → D₀ i t = D i (l i) + (t - l i) • deriv (D i) (l i) by
    obtain ⟨D₀, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨D₀, h1, h2, fun i t ht => h3 i t fun _ => ht, fun i => h4 i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨D, .refl D, .refl D, fun _ _ _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i S hi ih =>
    obtain ⟨D₀, h1, h2, h3, h4⟩ := ih
    have h0 : ⇑D₀ i = D i := funext fun t => h3 i t fun h => absurd h hi
    obtain ⟨D₁, d, g1, hd, g2, g3, g4⟩ := D₀.exists_numberedIsotopic_flat_at (i := i) (l := l i)
      (fun j t h => by_contra fun hne => hne (hl i j t ((h2.eq_iff j i t _ hne).1 h))) hρ
    refine ⟨D₁, h1.trans g1, h2.trans g4, fun j t ht => ?_, fun j hj => ?_⟩
    · rw [g3 j t fun hj m => hj ▸ ht (hj ▸ Finset.mem_insert_self i S) m,
        h3 j t fun hj => ht (Finset.mem_insert_of_mem hj)]
    · rcases eq_or_ne j i with rfl | hne
      · refine ⟨d, hd, fun t ht => ?_⟩
        rw [g2 t ht, h0]
      · obtain ⟨e, he, h⟩ := h4 j ((Finset.mem_insert.1 hj).resolve_left hne)
        exact ⟨e, he, fun t ht => by rw [g3 j t fun h => absurd h hne, h t ht]⟩

/-- A smooth function of period `2π` that is `1` near the multiples of the period and `0` at the
distance `ρ` from them. -/
def roundBump (ρ t : ℝ) : ℝ := flatBump (ρ / 4) (2 * Real.sin (t / 2))

theorem contDiff_roundBump (ρ : ℝ) : ContDiff ℝ ∞ (roundBump ρ) :=
  (contDiff_flatBump _).comp (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const 2)))

theorem periodic_roundBump (ρ : ℝ) : Function.Periodic (roundBump ρ) (2 * Real.pi) := fun t => by
  rw [roundBump, roundBump, add_div, mul_div_cancel_left₀ _ two_ne_zero, Real.sin_add_pi, mul_neg,
    flatBump, flatBump, neg_sq]

theorem roundBump_of_abs_le {ρ t : ℝ} (hρ : 0 < ρ) (h : |t| ≤ ρ / 4) : roundBump ρ t = 1 := by
  refine flatBump_of_sq_le (by positivity) (sq_le_sq' ?_ ?_)
  all_goals
    have h1 := abs_le.1 (Real.abs_sin_le_abs (x := t / 2))
    rw [abs_div, abs_two] at h1
    linarith

theorem roundBump_of_le_abs {ρ t : ℝ} (hρ : 0 < ρ) (h : ∀ m : ℤ, ρ ≤ |t - m * (2 * Real.pi)|) :
    roundBump ρ t = 0 := by
  obtain ⟨m, hm⟩ := exists_int_abs_sub_int_mul_le_pi t
  have hper := (periodic_roundBump ρ).int_mul m (t - m * (2 * Real.pi))
  rw [sub_add_cancel] at hper
  rw [hper]
  set u := t - m * (2 * Real.pi)
  refine flatBump_of_le_sq (by positivity) ?_
  have h1 := Real.mul_le_sin (x := |u| / 2) (by positivity) (by linarith)
  have h2 : Real.sin (|u| / 2) ^ 2 = Real.sin (u / 2) ^ 2 := by
    rcases abs_choice u with e | e <;> rw [e]
    rw [neg_div, Real.sin_neg, neg_sq]
  have h3 : ρ / 4 ≤ 2 / Real.pi * (|u| / 2) := by
    have := h m
    rw [div_mul_div_comm, mul_comm Real.pi, mul_div_mul_left _ _ two_ne_zero,
      le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_le_four]
  rw [mul_pow, ← h2]
  have h4 := pow_le_pow_left₀ (by positivity) (h3.trans h1) 2
  linarith [sq_nonneg (ρ / 4)]

/-- **Straight horizontal spots**: if the projection `D` of a link has no crossings within `ρ` of
the parameters `l i`, the link is isotopic to one that is straight and horizontal near these
parameters, has a projection with the same crossings and is the same at all parameters that are not
within `ρ` of `l i`. -/
theorem IsProjectionOf.exists_flat
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsProjectionOf L) {l : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hl : ∀ i j a b, D.IsCrossingParam i j a b → ρ ≤ |a - l i|) :
    ∃ (D₀ : PlaneDiagram n)
      (L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      L.IsotopicB L₀ ∧ D₀.IsProjectionOf L₀ ∧ D.AgreesAtCrossings D₀ ∧
        (∀ i t, (∀ m : ℤ, ρ ≤ |t - l i - m * (2 * Real.pi)|) → L₀ i t = L i t) ∧
        ∀ i, ∃ d > 0, ∃ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 ∧
          ∀ s, |s| ≤ d → L₀ i (l i + s) = L₀ i (l i) + s • v := by
  obtain ⟨D₀, h1, h2, h3, h4⟩ := D.exists_numberedIsotopic_flat_all (l := l) (fun i j t h => by
    by_contra hne
    have := hl i j (l i) t ⟨h.symm, fun h' => hne h'.symm⟩
    rw [sub_self, abs_zero] at this
    linarith) hρ
  let z (i : Fin n) (t : ℝ) : ℝ := L i t 2 + roundBump ρ (t - l i) * (L i (l i) 2 - L i t 2)
  have hz : ∀ i t, (∀ m : ℤ, ρ ≤ |t - l i - m * (2 * Real.pi)|) → z i t = L i t 2 :=
    fun i t ht => by
      show _ + _ = _
      rw [roundBump_of_le_abs hρ ht, zero_mul, add_zero]
  have hLs : ∀ i, ContDiff ℝ ∞ fun t => L i t 2 := fun i => contDiff_euclidean.1 (L.contDiff i) 2
  have hcross : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → z i s = L i s 2 :=
    fun i j s t e hne => hz i s fun m => by
      have := hl i j (s - m * (2 * Real.pi)) t ⟨by rw [(D.periodic i).sub_int_mul_eq, e], fun h =>
        hne ((show SameParam i i s (s - m * (2 * Real.pi)) from ⟨rfl, m, by ring⟩).trans h)⟩
      rwa [sub_right_comm] at this
  obtain ⟨L₀, g1, g2⟩ := D₀.exists_isProjectionOf_of_height z
    (fun i => (hLs i).add (((contDiff_roundBump ρ).comp (contDiff_id.sub contDiff_const)).mul
      (contDiff_const.sub (hLs i))))
    (fun i t => by
      show L i (t + 2 * Real.pi) 2 + roundBump ρ (t + 2 * Real.pi - l i) * _ = _
      rw [L.periodic i t, add_sub_right_comm, periodic_roundBump])
    fun i j s t e hne => by
      have e' := (h2.eq_iff i j s t hne).1 e
      rw [hcross i j s t e' hne, hcross j i t s e'.symm fun h => hne h.symm, h2.isOver_iff]
      exact hD.2 i j s t e' hne
  refine ⟨D₀, L₀, (h1.isDiagramOf hD.isDiagramOf).isotopic g1.isDiagramOf, g1, h2, fun i t ht => ?_,
    fun i => ?_⟩
  · have e : ∀ k : Fin 2, vertProj (L₀ i t) k = vertProj (L i t) k := fun k => by
      rw [← g1.1, ← hD.1, h3 i t ht]
    have e0 := e 0
    have e1 := e 1
    have e2 := (g2 i t).trans (hz i t ht)
    ext k
    fin_cases k
    exacts [e0, e1, e2]
  · obtain ⟨d, hd, h⟩ := h4 i
    refine ⟨min d (ρ / 4), lt_min hd (by positivity),
      !₂[deriv (D i) (l i) 0, deriv (D i) (l i) 1, 0], rfl, fun s hs => ?_⟩
    have hs' : ∀ s, |s| ≤ min d (ρ / 4) → ∀ j : Fin 2, vertProj (L₀ i (l i + s)) j =
        D i (l i) j + s * deriv (D i) (l i) j := fun s hs j => by
      rw [← g1.1, h _ (by simpa using hs.trans (min_le_left _ _))]
      simp
    have hz' : ∀ s, |s| ≤ min d (ρ / 4) → L₀ i (l i + s) 2 = L i (l i) 2 := fun s hs => by
      refine (g2 _ _).trans ?_
      show _ + _ = _
      rw [roundBump_of_abs_le hρ (by simpa using hs.trans (min_le_right _ _)), one_mul]
      ring
    have hm : |(0 : ℝ)| ≤ min d (ρ / 4) := by
      rw [abs_zero]
      exact le_min hd.le (by positivity)
    have h0 := hs' 0 hm
    have hz0 := hz' 0 hm
    ext j
    fin_cases j
    · have a := hs' s hs 0
      have b := h0 0
      simp [vertProj] at a b ⊢
      linarith
    · have a := hs' s hs 1
      have b := h0 1
      simp [vertProj] at a b ⊢
      linarith
    · have a := hz' s hs
      simp at a hz0 ⊢
      linarith

theorem AgreesAtCrossings.crossings_eq (h : D.AgreesAtCrossings D') :
    D'.crossings = D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, rfl, e, hne⟩
    have e' := (h.eq_iff i j s t hne).1 e.symm
    have e1 := (h.eventuallyEq i j s t hne e').self_of_nhds
    exact ⟨i, j, s, t, e1.symm, (e1.trans e').symm, hne⟩
  · rintro ⟨i, j, s, t, rfl, e, hne⟩
    have e1 := (h.eventuallyEq i j s t hne e.symm).self_of_nhds
    exact ⟨i, j, s, t, e1, ((h.eq_iff i j s t hne).2 e.symm).symm.trans e1, hne⟩

theorem AgreesAtCrossings.apply_mem_crossings (h : D.AgreesAtCrossings D') {i : Fin n} {t : ℝ} :
    D' i t ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  rw [D.apply_mem_crossings_iff, D'.apply_mem_crossings_iff]
  exact exists_congr fun j => exists_congr fun s =>
    ⟨fun e => ⟨(h.eq_iff i j t s e.2).1 e.1, e.2⟩, fun e => ⟨(h.eq_iff i j t s e.2).2 e.1, e.2⟩⟩

end PlaneDiagram

/-- **Codes are read off the crossings**: a code of a plane diagram is one of every diagram that
agrees with it there. -/
theorem PD.IsMarking.of_agreesAtCrossings {n : ℕ} {P : PD} {o : P.Orientation}
    {D D' : PlaneDiagram n} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (h : P.IsMarking o D comp par) (hD : D.AgreesAtCrossings D') : P.IsMarking o D' comp par := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hne : ∀ c, ¬ SameParam (comp (c, 1)) (comp (c, 0)) (par (c, 1)) (par (c, 0)) :=
    fun c e => (h2 c).2 e.symm
  have e0 := fun c => hD.eventuallyEq _ _ _ _ (h2 c).2 (h2 c).1
  have e1 := fun c => hD.eventuallyEq _ _ _ _ (hne c) (h2 c).1.symm
  refine ⟨h1, fun c => ⟨(hD.eq_iff _ _ _ _ (h2 c).2).2 (h2 c).1, (h2 c).2⟩,
    fun c => (h3 c).trans (hD.isOver_iff _ _).symm, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [(e0 c).deriv_eq, (e1 c).deriv_eq]
    exact h4 c
  · rw [hD.crossings_eq]
    exact h5.congr fun c _ => (e0 c).self_of_nhds.symm
  · obtain ⟨δ, hδ, g1, g2⟩ := h6 d hd
    exact ⟨δ, hδ, g1, fun θ hθ => fun h => g2 θ hθ (hD.apply_mem_crossings.1 h)⟩
  · simpa only [hD.apply_mem_crossings] using h7

end Diagram

end
