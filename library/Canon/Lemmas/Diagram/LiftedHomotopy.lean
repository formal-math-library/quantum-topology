/-
Lifting a regular homotopy of a plane arc to a family of links without vertical tangents.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Diagram.RegularHomotopy

/-!
# Lifting regular homotopies of plane arcs

Let two links in `ℝ³` have the same heights and differ only along one arc, which lies over a
convex region of the plane that the rest of the link avoids, and along which the height is
injective.  A regular homotopy of the projected arc inside the region then lifts, with the heights
unchanged, to a family of links: the height separates the points of the moving arc.  None of the
links of the family has a vertical tangent, so that the family shows no cusp and the diagrams of
the two links are related by isotopies of the plane and second and third Reidemeister moves.
This is the mechanism of Whitney's trick for diagrams: two curls which turn in opposite senses and
are both passed first on the upper (or both on the lower) branch cancel without a first move.

## Main results

* `Diagram.RegularHomotopy.exists_family_of_eq_off_arc`: the family of links, for two links which
  differ along an arc over a convex region and whose projected arcs turn by the same total angle.
* `Diagram.RegularHomotopy.framedReidemeisterEquivalent_of_eq_off_arc`: Whitney's trick for
  diagrams: two diagrams which differ along an arc inside a convex region that nothing else
  meets, whose arcs turn by the same total angle and pass themselves first above (or first below)
  at all their crossings, are related by isotopies of the plane and second and third moves.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter intervalIntegral
open Reidemeister.Smooth (horizLift)

namespace Diagram

namespace RegularHomotopy

variable {n : ℕ}

/-- The horizontal lift of a point of the plane lies over the point. -/
private theorem vertProj_horizLift (v : EuclideanSpace ℝ (Fin 2)) :
    vertProj (horizLift v) = v := by
  ext k
  fin_cases k <;> first
    | (simp [vertProj, horizLift]; done)
    | rfl

/-- The horizontal lift of a vector of the plane has height zero. -/
private theorem horizLift_apply_two (v : EuclideanSpace ℝ (Fin 2)) : horizLift v 2 = 0 := by
  simp [horizLift]

/-- Every real number has a translate by a multiple of `T` in the interval `(b - T, a + T)`
round an interval `[a, b]` shorter than `T`. -/
theorem exists_int_add_mul_mem_Ioo {a b T : ℝ} (hab : a ≤ b) (hT : b - a < T) (t : ℝ) :
    ∃ k : ℤ, t + k * T ∈ Ioo (b - T) (a + T) := by
  have hT0 : 0 < T := by linarith
  have hmem := toIcoMod_mem_Ico hT0 ((a + b - T) / 2) t
  refine ⟨-toIcoDiv hT0 ((a + b - T) / 2) t, ?_⟩
  have : t + (-toIcoDiv hT0 ((a + b - T) / 2) t : ℤ) * T = toIcoMod hT0 ((a + b - T) / 2) t := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- A real number of the interval `(q - T, p + T)` outside `(p, q)` has no translate by a
multiple of `T` in `(p, q)`. -/
theorem add_mul_notMem_Ioo {p q T t : ℝ} (hT : 0 < T) (h1 : q - T < t) (h2 : t < p + T)
    (h : t ∉ Ioo p q) (k : ℤ) : t + k * T ∉ Ioo p q := by
  intro hk
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    nlinarith [hk.1]
  · rw [hk0] at hk
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    exact h hk
  · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hk0
    nlinarith [hk.2]

/-- The horizontal part of the velocity of a link is the velocity of its diagram. -/
theorem vertProj_deriv_eq {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (i : Fin n) (t : ℝ) : vertProj (deriv (L i) t) = deriv (D i) t := by
  rw [← deriv_vertProj_comp ((L.contDiff i).differentiable (by simp) t)]
  congr 1
  funext s
  exact (h.1 i s).symm

/-- **Lifting a regular homotopy of a plane arc.**  Let `L` and `L'` be links in `ℝ³` over the
diagrams `D` and `D'`, with the same heights, whose diagrams differ only on the arc `(a₁, b₁)` of
the `i`-th circle.  Let `U` be a convex open region of the plane over which `L` has only points of
the arc `(a', b')` of the `i`-th circle, an arc on which the height is injective, and which
contains the arcs `[a, b]` of `D` and of `D'`, where `a' < a < a₁ < b₁ < b < b'`.  Suppose that
`D` moves towards a point `C` of `U` on `[a, a₁]` and away from it on `[b₁, b]`, and that the
tangents of the two arcs turn by the same total angle.  Then `L` and `L'` are joined by a smooth
family of links none of which has a vertical tangent. -/
theorem exists_family_of_eq_off_arc {D D' : PlaneDiagram n}
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hDL : D.IsProjectionOf L) (hDL' : D'.IsProjectionOf L') (i : Fin n)
    {a' a a₁ b₁ b b' : ℝ} (ha' : a' < a) (ha : a < a₁) (hab : a₁ < b₁) (hb : b₁ < b)
    (hb' : b < b') (hper : b' - a' ≤ 2 * Real.pi)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : Convex ℝ U) (hUo : IsOpen U)
    {C : EuclideanSpace ℝ (Fin 2)} (hC : C ∈ U)
    (hoff : ∀ j t, (j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo a₁ b₁) → D' j t = D j t)
    (hz : ∀ j t, L' j t 2 = L j t 2)
    (hover : ∀ j t, D j t ∈ U → j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo a' b')
    (hinj : InjOn (fun t => L i t 2) (Ioo a' b'))
    (hm : ∀ t ∈ Icc a b, D i t ∈ U) (hm' : ∀ t ∈ Icc a b, D' i t ∈ U)
    (hin : ∀ t ∈ Icc a a₁, inner ℝ (D i t - C) (deriv (D i) t) < 0)
    (hout : ∀ t ∈ Icc b₁ b, 0 < inner ℝ (D i t - C) (deriv (D i) t))
    (hturn : ∫ t in a..b, planeDet (deriv (D' i) t) (deriv (deriv (D' i)) t) /
        ‖deriv (D' i) t‖ ^ 2 =
      ∫ t in a..b, planeDet (deriv (D i) t) (deriv (deriv (D i)) t) / ‖deriv (D i) t‖ ^ 2) :
    ∃ Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 j p.2) ∧ Φ 0 = L ∧ Φ 1 = L' ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, vertProj (deriv (Φ u j) t) ≠ 0 := by
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  -- the arc of the second diagram, as a curve which is not periodic
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : ℝ → EuclideanSpace ℝ (Fin 2),
      γ₁ = fun t => D i t + (1 - cutoff a a₁ b₁ b t) • (D' i t - D i t) := ⟨_, rfl⟩
  have hγ₁s : ContDiff ℝ ∞ γ₁ := by
    rw [hγ₁]
    exact (D.contDiff i).add ((contDiff_const.sub (contDiff_cutoff a a₁ b₁ b)).smul
      ((D'.contDiff i).sub (D.contDiff i)))
  have hsame : ∀ t ∈ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi), t ∉ Ioo a₁ b₁ →
      D' i t = D i t := fun t ht ht' =>
    hoff i t fun _ k => add_mul_notMem_Ioo h2π ht.1 ht.2 ht' k
  have hwin : ∀ t ∈ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi), γ₁ t = D' i t := by
    intro t ht
    rw [hγ₁]
    by_cases h : t ∈ Icc a₁ b₁
    · simp only [cutoff_of_mem ha hb h.1 h.2]
      module
    · have h' : t ∉ Ioo a₁ b₁ := fun h'' => h ⟨h''.1.le, h''.2.le⟩
      simp only [hsame t ht h', sub_self, smul_zero, add_zero]
  have heq : ∀ t, t < a₁ ∨ b₁ < t → γ₁ t = D i t := by
    intro t ht
    by_cases h : t ≤ a ∨ b ≤ t
    · have h1 : cutoff a a₁ b₁ b t = 1 := by
        rcases h with h | h
        · exact cutoff_of_le ha h
        · exact cutoff_of_ge hb h
      rw [hγ₁]
      simp only [h1, sub_self, zero_smul, add_zero]
    · rw [not_or, not_le, not_le] at h
      have hw : t ∈ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi) :=
        ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hwin t hw]
      refine hsame t hw fun h' => ?_
      rcases ht with ht | ht
      · exact lt_irrefl _ (ht.trans h'.1)
      · exact lt_irrefl _ (ht.trans h'.2)
  have hd₁ : ∀ t, deriv γ₁ t ≠ 0 := by
    intro t
    by_cases hw : t ∈ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi)
    · rw [deriv_eq_of_forall_eq isOpen_Ioo hwin hw]
      exact D'.deriv_ne_zero i t
    · have ht : t < a₁ ∨ b₁ < t := by
        by_contra hc
        rw [not_or, not_lt, not_lt] at hc
        exact hw ⟨by linarith [hc.1], by linarith [hc.2]⟩
      rw [deriv_eq_of_forall_eq (s := {t : ℝ | t < a₁ ∨ b₁ < t})
        ((isOpen_Iio (a := a₁)).union (isOpen_Ioi (a := b₁))) heq ht]
      exact D.deriv_ne_zero i t
  have hIcc : Icc a b ⊆ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hturn' : ∫ t in a..b, planeDet (deriv γ₁ t) (deriv (deriv γ₁) t) / ‖deriv γ₁ t‖ ^ 2 =
      ∫ t in a..b, planeDet (deriv (D i) t) (deriv (deriv (D i)) t) / ‖deriv (D i) t‖ ^ 2 := by
    rw [← hturn]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have e1 : ∀ s ∈ Ioo (b₁ - 2 * Real.pi) (a₁ + 2 * Real.pi), deriv γ₁ s = deriv (D' i) s :=
      fun s hs => deriv_eq_of_forall_eq isOpen_Ioo hwin hs
    simp only [e1 t (hIcc ht), deriv_eq_of_forall_eq isOpen_Ioo e1 (hIcc ht)]
  -- the regular homotopy of the arc
  obtain ⟨Γ, hΓ, hΓ0, hΓ1, hΓout, hΓU, hΓd⟩ := exists_regularHomotopy (D.contDiff i) hγ₁s
    (D.deriv_ne_zero i) hd₁ ha hab hb heq hU hUo hC hm
    (fun t ht => by rw [hwin t (hIcc ht)]; exact hm' t ht) hin hout hturn'
  -- the change of the arc, made periodic
  have hab' : a ≤ b := by linarith
  have hT : b - a < 2 * Real.pi := by linarith
  have hΔ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2 - D i p.2 :=
    hΓ.sub ((D.contDiff i).comp contDiff_snd)
  have hout' : ∀ u s, s ∉ Ioo a b → Γ u s = D i s := by
    intro u s hs
    refine hΓout u s ?_
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    exact hs hc
  obtain ⟨Δ', hΔ's, hΔ'per, hΔ'ev⟩ := exists_periodic_of_eq_zero hΔ hab' hT (fun u s hs => by
    have : Γ u s = D i s := hout' u s fun h => hs ⟨h.1.le, h.2.le⟩
    simp [this])
  -- the curves of the family
  obtain ⟨Φc, hΦc⟩ : ∃ Φc : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3),
      Φc = fun u j t => L j t + if j = i then horizLift (Δ' (u, t)) else 0 := ⟨_, rfl⟩
  have hΦne : ∀ u j t, j ≠ i → Φc u j t = L j t := fun u j t hj => by simp [hΦc, hj]
  have hΦi : ∀ u t, Φc u i t = L i t + horizLift (Δ' (u, t)) := fun u t => by simp [hΦc]
  have hheight : ∀ u j t, Φc u j t 2 = L j t 2 := by
    intro u j t
    by_cases hj : j = i
    · rw [hj, hΦi]
      simp [horizLift_apply_two]
    · rw [hΦne u j t hj]
  have hproj : ∀ u t (k : ℤ), t + k * (2 * Real.pi) ∈ Ioo (b - 2 * Real.pi) (a + 2 * Real.pi) →
      vertProj (Φc u i t) = Γ u (t + k * (2 * Real.pi)) := by
    intro u t k hk
    rw [hΦi, ← vertProjL_apply, map_add, vertProjL_apply, vertProjL_apply, vertProj_horizLift,
      hΔ'ev u t k hk, ← hDL.1 i t]
    simp only [(D.periodic i).int_mul k t]
    abel
  have hstill : ∀ u j t, ¬ (j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Icc a b) →
      Φc u j t = L j t := by
    intro u j t ht
    by_cases hj : j = i
    · obtain ⟨k, hk⟩ := exists_int_add_mul_mem_Ioo hab' hT t
      have h1 : Γ u (t + k * (2 * Real.pi)) = D i (t + k * (2 * Real.pi)) :=
        hout' u _ fun hc => ht ⟨hj, k, hc.1.le, hc.2.le⟩
      rw [hj, hΦi, hΔ'ev u t k hk]
      simp [h1]
    · exact hΦne u j t hj
  have hjoint : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φc p.1 j p.2 := by
    intro j
    by_cases hj : j = i
    · have h1 : (fun p : ℝ × ℝ => Φc p.1 j p.2) = fun p => L i p.2 + horizLift (Δ' p) := by
        funext p
        rw [hj]
        exact hΦi p.1 p.2
      rw [h1]
      exact ((L.contDiff i).comp contDiff_snd).add (horizLift.contDiff.comp hΔ's)
    · have h1 : (fun p : ℝ × ℝ => Φc p.1 j p.2) = fun p => L j p.2 := by
        funext p
        exact hΦne p.1 j p.2 hj
      rw [h1]
      exact (L.contDiff j).comp contDiff_snd
  have hcurve : ∀ u j, ContDiff ℝ ∞ (Φc u j) := fun u j =>
    (hjoint j).comp (contDiff_const.prodMk contDiff_id)
  have hperiodic : ∀ u j, Function.Periodic (Φc u j) (2 * Real.pi) := by
    intro u j t
    simp only [hΦc, L.periodic j t, hΔ'per u t]
  have hvert : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, vertProj (deriv (Φc u j) t) ≠ 0 := by
    intro u hu j t
    by_cases hj : j = i
    · obtain ⟨k, hk⟩ := exists_int_add_mul_mem_Ioo hab' hT t
      have hopen : IsOpen
          {s : ℝ | s + k * (2 * Real.pi) ∈ Ioo (b - 2 * Real.pi) (a + 2 * Real.pi)} :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      rw [hj, ← deriv_vertProj_comp ((hcurve u i).differentiable (by simp) t),
        deriv_eq_of_forall_eq hopen (fun s hs => hproj u s k hs) hk, deriv_comp_add_const]
      exact hΓd u hu _
    · have h1 : Φc u j = L j := funext fun s => hΦne u j s hj
      rw [h1, vertProj_deriv_eq hDL]
      exact D.deriv_ne_zero j t
  have hinjΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j k s t, Φc u j s = Φc u k t →
      j = k ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
    intro u hu
    have hmove : ∀ s (m : ℤ), s + m * (2 * Real.pi) ∈ Icc a b →
        vertProj (Φc u i s) ∈ U ∧ Φc u i s 2 = L i (s + m * (2 * Real.pi)) 2 := by
      intro s m hsm
      refine ⟨?_, ?_⟩
      · rw [hproj u s m ⟨by linarith [hsm.1], by linarith [hsm.2]⟩]
        exact hΓU u hu _ hsm
      · rw [hheight, (L.periodic i).int_mul m s]
    have key : ∀ s (m : ℤ), s + m * (2 * Real.pi) ∈ Icc a b → ∀ k t, Φc u i s = Φc u k t →
        i = k ∧ ∃ m' : ℤ, s - t = m' * (2 * Real.pi) := by
      intro s m hsm k t hst
      obtain ⟨hsU, hsz⟩ := hmove s m hsm
      have hsm' : s + m * (2 * Real.pi) ∈ Ioo a' b' := ⟨by linarith [hsm.1], by linarith [hsm.2]⟩
      by_cases hkt : k = i ∧ ∃ m' : ℤ, t + m' * (2 * Real.pi) ∈ Icc a b
      · obtain ⟨hk, m', htm⟩ := hkt
        rw [hk] at hst
        obtain ⟨-, htz⟩ := hmove t m' htm
        have hzz : L i (s + m * (2 * Real.pi)) 2 = L i (t + m' * (2 * Real.pi)) 2 := by
          rw [← hsz, ← htz, hst]
        have h1 := hinj hsm' ⟨by linarith [htm.1], by linarith [htm.2]⟩ hzz
        exact ⟨hk.symm, m' - m, by push_cast; linarith⟩
      · have hstill' : Φc u k t = L k t := hstill u k t hkt
        have hU' : D k t ∈ U := by
          rw [hDL.1 k t, ← hstill', ← hst]
          exact hsU
        obtain ⟨hk, m', htm⟩ := hover k t hU'
        exfalso
        have hzz : L i (s + m * (2 * Real.pi)) 2 = L i (t + m' * (2 * Real.pi)) 2 := by
          rw [← hsz, hst, hstill', hk, (L.periodic i).int_mul m' t]
        have h1 := hinj hsm' htm hzz
        exact hkt ⟨hk, m', h1 ▸ hsm⟩
    intro j k s t hst
    by_cases hjs : j = i ∧ ∃ m : ℤ, s + m * (2 * Real.pi) ∈ Icc a b
    · obtain ⟨hj, m, hsm⟩ := hjs
      rw [hj] at hst ⊢
      exact key s m hsm k t hst
    · by_cases hkt : k = i ∧ ∃ m : ℤ, t + m * (2 * Real.pi) ∈ Icc a b
      · obtain ⟨hk, m, htm⟩ := hkt
        rw [hk] at hst ⊢
        obtain ⟨h1, m', h2⟩ := key t m htm j s hst.symm
        exact ⟨h1.symm, -m', by push_cast; linarith⟩
      · rw [hstill u j s hjs, hstill u k t hkt] at hst
        exact L.injective hst
  -- the family of links
  have hφ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hne0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, deriv (Φc u j) t ≠ 0 := by
    intro u hu j t h0
    apply hvert u hu j t
    rw [h0, ← vertProjL_apply, map_zero]
  refine ⟨fun u => Knot.Link.ofContDiff (Φc (Real.smoothTransition u)) (hcurve _) (hperiodic _)
    (hne0 _ (hφ u)) (hinjΦ _ (hφ u)), ?_, ?_, ?_, ?_⟩
  · intro j
    exact (hjoint j).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  · refine Knot.Link.ext fun j t => ?_
    rw [Knot.Link.ofContDiff_apply, Real.smoothTransition.zero]
    by_cases hj : j = i
    · obtain ⟨k, hk⟩ := exists_int_add_mul_mem_Ioo hab' hT t
      rw [hj, hΦi, hΔ'ev 0 t k hk, hΓ0]
      simp
    · exact hΦne 0 j t hj
  · refine Knot.Link.ext fun j t => ?_
    rw [Knot.Link.ofContDiff_apply, Real.smoothTransition.one]
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · by_cases hj : j = i
      · obtain ⟨k, hk⟩ := exists_int_add_mul_mem_Ioo hab' hT t
        rw [hj, hproj 1 t k hk, hΓ1, hwin _ ⟨by linarith [hk.1], by linarith [hk.2]⟩,
          (D'.periodic i).int_mul k t, hDL'.1 i t]
      · rw [hΦne 1 j t hj, ← hDL.1 j t, ← hDL'.1 j t]
        exact (hoff j t fun h => absurd h hj).symm
    · rw [hheight, hz]
  · intro u hu j t
    exact hvert _ (hφ u) j t

/-- **Heights with a monotone stretch.**  A plane diagram has smooth periodic height functions
which are equal to `σ t` on a given arc `[a', b']` of the `i`-th circle and which, at every
crossing parameter outside a slightly larger arc `(A, B)`, are equal to `1` on the overcrossing
and to `0` on the undercrossing. -/
theorem exists_height_of_arc (D : PlaneDiagram n) (i : Fin n) {A a' b' B : ℝ} (hA : A < a')
    (hab : a' ≤ b') (hB : b' < B) (hper : B - A < 2 * Real.pi) (σ : ℝ) :
    ∃ h : Fin n → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (h j)) ∧
      (∀ j, Function.Periodic (h j) (2 * Real.pi)) ∧ (∀ t ∈ Icc a' b', h i t = σ * t) ∧
      ∀ j t, (j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo A B) →
        (∃ j' t', D j t = D j' t' ∧ ¬ SameParam j j' t t') →
        (D.IsOver j t → h j t = 1) ∧ (¬ D.IsOver j t → h j t = 0) := by
  obtain ⟨h₀, h₀s, h₀p, h₀v⟩ := D.exists_height
  have hAB : A ≤ B := by linarith
  have hΔ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - cutoff A a' b' B p.2) * (σ * p.2 - h₀ i p.2) :=
    (contDiff_const.sub ((contDiff_cutoff A a' b' B).comp contDiff_snd)).mul
      ((contDiff_const.mul contDiff_snd).sub ((h₀s i).comp contDiff_snd))
  obtain ⟨Δ, hΔs, hΔp, hΔe⟩ := exists_periodic_of_eq_zero hΔ hAB hper (fun u s hs => by
    have h1 : cutoff A a' b' B s = 1 := by
      by_cases h : s < A
      · exact cutoff_of_le hA h.le
      · exact cutoff_of_ge hB (not_le.1 fun h' => hs ⟨not_lt.1 h, h'⟩).le
    simp [h1])
  classical
  refine ⟨fun j t => h₀ j t + if j = i then Δ (0, t) else 0, fun j => ?_, fun j t => ?_,
    fun t ht => ?_, fun j t hoff hcr => ?_⟩
  · by_cases hj : j = i
    · simp only [hj, if_true]
      exact (h₀s i).add (hΔs.comp (contDiff_const.prodMk contDiff_id))
    · simp only [hj, if_false, add_zero]
      exact h₀s j
  · simp only [h₀p j t, hΔp 0 t]
  · have h1 := hΔe 0 t 0 (by
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    simp only [if_true, h1, cutoff_of_mem hA hB ht.1 ht.2]
    ring
  · have h0 : (if j = i then Δ (0, t) else 0) = 0 := by
      by_cases hj : j = i
      · simp only [hj, if_true]
        obtain ⟨k, hk⟩ := exists_int_add_mul_mem_Ioo hAB hper t
        rw [hΔe 0 t k hk]
        have hk' := hoff hj k
        have h1 : cutoff A a' b' B (t + k * (2 * Real.pi)) = 1 := by
          by_cases h : t + k * (2 * Real.pi) ≤ A
          · exact cutoff_of_le hA h
          · exact cutoff_of_ge hB (not_lt.1 fun h' => hk' ⟨not_le.1 h, h'⟩)
        simp [h1]
      · simp [hj]
    simp only [h0, add_zero]
    exact h₀v j t hcr

/-- A translate of the parameter by a multiple of the period does not change whether a branch is
an overcrossing. -/
theorem isOver_add_int_mul (D : PlaneDiagram n) (i : Fin n) (s : ℝ) (k : ℤ) :
    D.IsOver i (s + k * (2 * Real.pi)) ↔ D.IsOver i s := by
  have h := D.isOver_sub_zsmul i s (-k)
  rwa [neg_zsmul, sub_neg_eq_add, zsmul_eq_mul] at h

/-- A translate of the parameter by a multiple of the period is the same point of the circle. -/
theorem sameParam_add_int_mul_left {i j : Fin n} {s t : ℝ} (k : ℤ) :
    SameParam i j (s + k * (2 * Real.pi)) t ↔ SameParam i j s t := by
  have h := PlaneDiagram.sameParam_sub_zsmul_left (i := i) (j := j) (s := s) (t := t) (-k)
  rwa [neg_zsmul, sub_neg_eq_add, zsmul_eq_mul] at h

/-- Being the same point of the circles is a symmetric relation. -/
theorem sameParam_symm {i j : Fin n} {s t : ℝ} (h : SameParam i j s t) : SameParam j i t s := by
  obtain ⟨rfl, k, hk⟩ := h
  exact ⟨rfl, -k, by push_cast; linarith⟩

/-- **Whitney's trick for diagrams.**  Let the diagrams `D` and `D'` agree, with their
overcrossings, off the arc `(a₁, b₁)` of the `i`-th circle.  Let `U` be a convex open region of
the plane which `D` meets only along the arc `(a', b')` of the `i`-th circle and which contains
the arcs `[a, b]` of `D` and of `D'`, where `A < a' < a < a₁ < b₁ < b < b' < B`, and suppose that
the arc `[A, B]` of `D` has no crossing.  Suppose that `D` moves towards a point `C` of `U` on
`[a, a₁]` and away from it on `[b₁, b]`, that the tangents of the two arcs turn by the same total
angle, and that at all crossings of the arc `(a', b')` of `D'` with itself the first passage is
the overcrossing, or at all of them the undercrossing (`fo`).  Then `D` and `D'` are related by
isotopies of the plane and second and third Reidemeister moves. -/
theorem framedReidemeisterEquivalent_of_eq_off_arc {D D' : PlaneDiagram n} (i : Fin n)
    {A a' a a₁ b₁ b b' B : ℝ} (hA : A < a') (ha' : a' < a) (ha : a < a₁) (hab : a₁ < b₁)
    (hb : b₁ < b) (hb' : b < b') (hB : b' < B) (hper : B - A < 2 * Real.pi)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : Convex ℝ U) (hUo : IsOpen U)
    {C : EuclideanSpace ℝ (Fin 2)} (hC : C ∈ U)
    (hoff : ∀ j t, (j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo a₁ b₁) →
      D' j t = D j t ∧ (D'.IsOver j t ↔ D.IsOver j t))
    (hover : ∀ j t, D j t ∈ U → j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo a' b')
    (hsimple : ∀ s ∈ Icc A B, ∀ j t, D i s = D j t → SameParam i j s t)
    {fo : Prop} (hdesc : ∀ s t, a' < s → s < t → t < b' → D' i s = D' i t → (D'.IsOver i s ↔ fo))
    (hm : ∀ t ∈ Icc a b, D i t ∈ U) (hm' : ∀ t ∈ Icc a b, D' i t ∈ U)
    (hin : ∀ t ∈ Icc a a₁, inner ℝ (D i t - C) (deriv (D i) t) < 0)
    (hout : ∀ t ∈ Icc b₁ b, 0 < inner ℝ (D i t - C) (deriv (D i) t))
    (hturn : ∫ t in a..b, planeDet (deriv (D' i) t) (deriv (deriv (D' i)) t) /
        ‖deriv (D' i) t‖ ^ 2 =
      ∫ t in a..b, planeDet (deriv (D i) t) (deriv (deriv (D i)) t) / ‖deriv (D i) t‖ ^ 2) :
    D.FramedReidemeisterEquivalent D' := by
  classical
  have hpi := Real.pi_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  -- translates of parameters
  have hDp : ∀ (E : PlaneDiagram n) j t (k : ℤ), E j (t + k * (2 * Real.pi)) = E j t := by
    intro E j t k
    exact (E.periodic j).int_mul k t
  -- the crossings of `D'` on the arc lie on its core
  have key : ∀ s ∈ Ioo A B, ∀ j t, D' i s = D' j t → ¬ SameParam i j s t →
      s ∈ Ioo a' b' ∧ j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo a' b' := by
    intro s hs j t hst hne
    by_cases hs1 : s ∈ Ioo a₁ b₁
    · have hsU : D' i s ∈ U := hm' s ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
      have hs' : s ∈ Ioo a' b' := ⟨by linarith [hs1.1], by linarith [hs1.2]⟩
      by_cases ht1 : j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo a₁ b₁
      · rw [hst, (hoff j t ht1).1] at hsU
        exact ⟨hs', hover j t hsU⟩
      · push Not at ht1
        obtain ⟨hj, k, hk⟩ := ht1
        exact ⟨hs', hj, k, by linarith [hk.1], by linarith [hk.2]⟩
    · have hs2 : ∀ k : ℤ, s + k * (2 * Real.pi) ∉ Ioo a₁ b₁ :=
        add_mul_notMem_Ioo h2π (by linarith [hs.1]) (by linarith [hs.2]) hs1
      have hDs := (hoff i s fun _ => hs2).1
      by_cases ht1 : j = i → ∀ k : ℤ, t + k * (2 * Real.pi) ∉ Ioo a₁ b₁
      · exfalso
        apply hne
        apply hsimple s ⟨hs.1.le, hs.2.le⟩ j t
        rw [← hDs, hst, (hoff j t ht1).1]
      · push Not at ht1
        obtain ⟨hj, k, hk⟩ := ht1
        have htU : D' i (t + k * (2 * Real.pi)) ∈ U :=
          hm' _ ⟨by linarith [hk.1], by linarith [hk.2]⟩
        rw [hDp, ← hj, ← hst, hDs] at htU
        obtain ⟨-, k', hk'⟩ := hover i s htU
        refine ⟨?_, hj, k, by linarith [hk.1], by linarith [hk.2]⟩
        by_contra hs3
        exact add_mul_notMem_Ioo h2π (by linarith [hs.1]) (by linarith [hs.2]) hs3 k' hk'
  -- the same, for all parameters of the arc up to translation
  have key' : ∀ j s j' t, D' j s = D' j' t → ¬ SameParam j j' s t →
      (j = i ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Ioo A B) →
      j = i ∧ j' = i ∧ ∃ k k' : ℤ, s + k * (2 * Real.pi) ∈ Ioo a' b' ∧
        t + k' * (2 * Real.pi) ∈ Ioo a' b' := by
    rintro j s j' t hst hne ⟨rfl, k, hk⟩
    obtain ⟨h1, h2, k', h3⟩ := key _ hk j' t (by rw [hDp]; exact hst)
      (fun h => hne ((sameParam_add_int_mul_left k).1 h))
    exact ⟨rfl, h2, k, k', h1, h3⟩
  -- the sign of the slope of the heights on the arc
  obtain ⟨σ, hσ0, hσ⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ (σ < 0 ↔ fo) := by
    by_cases hfo : fo
    · exact ⟨-1, by norm_num, by simp [hfo]⟩
    · exact ⟨1, by norm_num, by simp [hfo]⟩
  obtain ⟨h, hs, hp, harc, hval⟩ :=
    exists_height_of_arc D' i hA (by linarith : a' ≤ b') hB hper σ
  have harc' : ∀ t ∈ Ioo a' b', h i t = σ * t := fun t ht => harc t ⟨ht.1.le, ht.2.le⟩
  have hsub : Ioo a' b' ⊆ Ioo A B := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the heights fit the crossings of `D'`
  have h3' : ∀ j j' s t, D' j s = D' j' t → ¬ SameParam j j' s t →
      (D'.IsOver j s ↔ h j' t < h j s) := by
    intro j j' s t hst hne
    have hne' : ¬ SameParam j' j t s := fun h => hne (sameParam_symm h)
    by_cases hon : j = i ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Ioo A B
    · obtain ⟨hj, hj', k, k', hk, hk'⟩ := key' j s j' t hst hne hon
      rw [hj, hj'] at hst hne ⊢
      have e1 : h i s = σ * (s + k * (2 * Real.pi)) := by
        rw [← harc' _ hk]
        exact ((hp i).int_mul k s).symm
      have e2 : h i t = σ * (t + k' * (2 * Real.pi)) := by
        rw [← harc' _ hk']
        exact ((hp i).int_mul k' t).symm
      have hst' : D' i (s + k * (2 * Real.pi)) = D' i (t + k' * (2 * Real.pi)) := by
        rw [hDp, hDp, hst]
      have hne'' : s + k * (2 * Real.pi) ≠ t + k' * (2 * Real.pi) := by
        intro h
        exact hne ⟨rfl, k' - k, by push_cast; linarith⟩
      rw [e1, e2, ← isOver_add_int_mul D' i s k]
      rcases lt_or_gt_of_ne hne'' with hlt | hgt
      · rw [hdesc _ _ hk.1 hlt hk'.2 hst', ← hσ]
        constructor
        · intro h0
          nlinarith
        · intro h0
          by_contra h1
          nlinarith [not_lt.1 h1]
      · have hne3 : ¬ SameParam i i (s + k * (2 * Real.pi)) (t + k' * (2 * Real.pi)) := by
          rintro ⟨-, m, hm⟩
          exact hne ⟨rfl, m + k' - k, by push_cast; linarith⟩
        rw [D'.isOver_xor hst' hne3, hdesc _ _ hk'.1 hgt hk.2 hst'.symm, ← hσ]
        constructor
        · intro h0
          rcases lt_or_gt_of_ne hσ0 with h1 | h1
          · exact absurd h1 h0
          · nlinarith
        · intro h0 h1
          nlinarith
    · have hon' : ¬ (j' = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo A B) := by
        intro hc
        obtain ⟨-, hj, k, k', hk, hk'⟩ := key' j' t j s hst.symm hne' hc
        exact hon ⟨hj, k', hsub hk'⟩
      have v1 := hval j s (fun hj k hk => hon ⟨hj, k, hk⟩) ⟨j', t, hst, hne⟩
      have v2 := hval j' t (fun hj k hk => hon' ⟨hj, k, hk⟩) ⟨j, s, hst.symm, hne'⟩
      have hx := D'.isOver_xor hst hne
      by_cases ho : D'.IsOver j s
      · rw [v1.1 ho, v2.2 (hx.1 ho)]
        simp [ho]
      · have ho' : D'.IsOver j' t := by
          by_contra h0
          exact ho (hx.2 h0)
        rw [v1.2 ho, v2.1 ho']
        simp [ho]
  -- no crossing of `D` touches the arc
  have hDoff : ∀ j s j' t, D j s = D j' t → ¬ SameParam j j' s t →
      ¬ (j = i ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc A B) := by
    rintro j s j' t hst hne ⟨rfl, k, hk⟩
    exact hne ((sameParam_add_int_mul_left k).1 (hsimple _ hk j' t (by rw [hDp]; exact hst)))
  have hoff' : ∀ j s, ¬ (j = i ∧ ∃ k : ℤ, s + k * (2 * Real.pi) ∈ Icc A B) →
      D' j s = D j s ∧ (D'.IsOver j s ↔ D.IsOver j s) := fun j s hjs =>
    hoff j s fun hj k hk => hjs ⟨hj, k, ⟨by linarith [hk.1], by linarith [hk.2]⟩⟩
  -- the heights fit the crossings of `D`
  have h3 : ∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t →
      (D.IsOver j s ↔ h j' t < h j s) := by
    intro j j' s t hst hne
    have hne' : ¬ SameParam j' j t s := fun h => hne (sameParam_symm h)
    have e1 := hoff' j s (hDoff j s j' t hst hne)
    have e2 := hoff' j' t (hDoff j' t j s hst.symm hne')
    rw [← e1.2]
    exact h3' j j' s t (by rw [e1.1, e2.1, hst]) hne
  obtain ⟨L, hDL, hLz⟩ := D.exists_isProjectionOf_of_height h hs hp h3
  obtain ⟨L', hDL', hLz'⟩ := D'.exists_isProjectionOf_of_height h hs hp h3'
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦc⟩ := exists_family_of_eq_off_arc hDL hDL' i ha' ha hab hb hb'
    (by linarith) hU hUo hC (fun j t hjt => (hoff j t hjt).1)
    (fun j t => by rw [hLz, hLz']) hover
    (fun s hs t ht hst => by
      simp only [hLz, harc' s hs, harc' t ht] at hst
      exact mul_left_cancel₀ hσ0 hst) hm hm' hin hout hturn
  exact framedReidemeisterEquivalent_of_noCusp Φ hΦ hΦc D D' (hΦ0 ▸ hDL) (hΦ1 ▸ hDL')

end RegularHomotopy

end Diagram
