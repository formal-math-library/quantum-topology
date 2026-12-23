/-
Components without crossings of a plane diagram: they may be reversed, and a diagram without
crossings is a diagram of the trivial link.
-/
import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.FlatLink
import Canon.Lemmas.Knot.StandardSymmetries

/-!
# Components without crossings

A component of a plane diagram that passes through no crossing is a simple closed curve disjoint
from the rest of the diagram.  The corresponding component of the link can be lifted above all the
other components, where it is an unknot and can be turned over; so reversing its direction gives
an isotopic link.  If no component passes through a crossing, every component can be lifted to a
height of its own and made round there, so the link is trivial.

## Main results

* `Diagram.PlaneDiagram.loopDiagram`: a component without crossings, as a knot diagram.
* `Diagram.PlaneDiagram.IsDiagramOf.reorient_isotopic_of_loop`: if `D` is a plane diagram of `L`
  and the component `i` of `D` passes through no crossing, then `L` with the component `i`
  reversed is isotopic to `L`.
* `Diagram.PlaneDiagram.IsDiagramOf.reorient_isotopic_of_loops`: the same for any set of
  components without crossings.
* `Diagram.PlaneDiagram.IsDiagramOf.isotopic_unlink_of_crossings_eq_empty`: a link with a plane
  diagram without crossings is isotopic to the trivial link.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- A component of a plane diagram that passes through no crossing, as a knot diagram of its own:
a simple closed curve. -/
def loopDiagram (D : PlaneDiagram n) (i : Fin n) (hi : ∀ t, D i t ∉ D.crossings) :
    PlaneDiagram 1 where
  toFun _ := D i
  contDiff' _ := D.contDiff i
  periodic' _ := D.periodic i
  deriv_ne_zero' _ t := D.deriv_ne_zero i t
  transversal' _ _ s _ h hne :=
    absurd (D.mem_crossings h fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩) (hi s)
  no_triple' _ _ _ s _ _ h _ :=
    Or.inl (by_contra fun hne =>
      hi s (D.mem_crossings h fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩))
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' _ _ s _ h hne :=
    absurd (D.mem_crossings h fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩) (hi s)

/-- The knot diagram of a component without crossings has no crossings. -/
theorem crossingNumber_loopDiagram (D : PlaneDiagram n) (i : Fin n)
    (hi : ∀ t, D i t ∉ D.crossings) : (D.loopDiagram i hi).crossingNumber = 0 := by
  rw [crossingNumber_eq_zero_iff, crossings_eq_empty_iff]
  intro j k s t h
  by_contra hne
  exact hi s (D.mem_crossings h fun hs => hne ⟨Subsingleton.elim _ _, hs.2⟩)

/-- The third coordinates of the points of a smooth family of knots, for parameters of the family
in `[0, 1]`, are bounded. -/
theorem exists_abs_height_le_of_isSmoothFamily
    {G : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hG : Knot.Link.IsSmoothFamily G) :
    ∃ R : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, |G u 0 t 2| ≤ R := by
  have hc : Continuous fun p : ℝ × ℝ => |G p.1 0 p.2 2| :=
    continuous_abs.comp ((continuous_apply 2).comp
      ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp
        (Knot.Link.contMDiff_prod_iff_contDiff.1 (hG 0)).continuous))
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨b, hb⟩ := (hK.image hc).bddAbove
  refine ⟨b, fun u hu t => ?_⟩
  obtain ⟨t', ht', ht⟩ := ((G u).periodic 0).exists_mem_Ico₀ Real.two_pi_pos t
  rw [ht]
  exact hb ⟨(u, t'), ⟨hu, ⟨ht'.1, ht'.2.le⟩⟩, rfl⟩

/-- The third coordinates of the points of a link are bounded above. -/
theorem exists_height_le
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ m : ℝ, ∀ j t, L j t 2 ≤ m := by
  have key : ∀ j, ∃ m : ℝ, ∀ t, L j t 2 ≤ m := by
    intro j
    have hc : Continuous fun t : ℝ => L j t 2 :=
      (continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp (L.contDiff j).continuous)
    have hcomp : IsCompact ((fun t : ℝ => L j t 2) '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.image hc
    obtain ⟨b, hb⟩ := hcomp.bddAbove
    refine ⟨b, fun t => ?_⟩
    obtain ⟨t', ht', ht⟩ := (L.periodic j).exists_mem_Ico₀ Real.two_pi_pos t
    rw [ht]
    exact hb ⟨t', ⟨ht'.1, ht'.2.le⟩, rfl⟩
  choose m hm using key
  refine ⟨∑ j, |m j|, fun j t => (hm j t).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun j => |m j|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)

/-- **A component without crossings may be reversed.**  If `D` is a plane diagram of the link `L`
and the component `i` of `D` passes through no crossing, then the link `L` with the component `i`
reversed is isotopic to `L`: the component is lifted above the other components, where it is an
unknot, and an unknot is isotopic to its reverse. -/
theorem IsDiagramOf.reorient_isotopic_of_loop {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf L) (i : Fin n) (hi : ∀ t, D i t ∉ D.crossings) :
    (L.reorient fun j => decide (j = i)).IsotopicB L := by
  set ε : Fin n → Bool := fun j => decide (j = i) with hε
  have hεi : ε i = true := by simp [hε]
  have hεj : ∀ j, j ≠ i → ε j = false := fun j hj => by simp [hε, hj]
  -- crossings avoid the component `i`
  have hne : ∀ {j k : Fin n} {s t : ℝ}, D j s = D k t → ¬ SameParam j k s t →
      j ≠ i ∧ k ≠ i := by
    intro j k s t h hst
    refine ⟨fun hj => ?_, fun hk => ?_⟩
    · subst hj
      exact hi s (D.mem_crossings h hst)
    · subst hk
      exact hi t (D.mem_crossings h.symm fun hs => hst hs.symm)
  -- the loop as a knot at height `0` is isotopic to its reverse
  obtain ⟨C, hC, hCz⟩ := (D.loopDiagram i hi).exists_isProjectionOf_of_height (fun _ _ => 0)
    (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun _ _ s _ h hst =>
      absurd (D.mem_crossings h fun hs => hst ⟨Subsingleton.elim _ _, hs.2⟩) (hi s))
  have hCu : C.IsotopicB Knot.unknot :=
    hC.isDiagramOf.isotopic_unknot_of_crossingNumber_le_two
      (by rw [D.crossingNumber_loopDiagram i hi]; norm_num)
  have hCr : C.IsotopicB C.reverse :=
    hCu.trans (Knot.unknot_isotopic_reverse.trans hCu.reverse.symm)
  obtain ⟨G, hG, hG0, hG1⟩ := hCr
  obtain ⟨R, hR'⟩ := exists_abs_height_le_of_isSmoothFamily hG
  have hR : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, -R ≤ G u 0 t 2 := fun u hu t =>
    neg_le_of_abs_le (hR' u hu t)
  -- heights of the other components
  obtain ⟨L₁, hL₁⟩ := D.exists_isProjectionOf
  obtain ⟨m, hm⟩ := exists_height_le L₁
  set H : ℝ := m + R + 1 with hH
  set h : Fin n → ℝ → ℝ := fun j t => if j = i then H else L₁ j t 2 with hh
  have h1 : ∀ j, ContDiff ℝ ∞ (h j) := by
    intro j
    by_cases hj : j = i
    · simp only [hh, hj, if_true]
      exact contDiff_const
    · simp only [hh, hj, if_false]
      exact contDiff_euclidean.1 (L₁.contDiff j) 2
  have h2 : ∀ j, Function.Periodic (h j) (2 * Real.pi) := by
    intro j t
    by_cases hj : j = i
    · simp [hh, hj]
    · simp only [hh, hj, if_false]
      rw [L₁.periodic j t]
  obtain ⟨M, hM, hMz⟩ := D.exists_isProjectionOf_of_height h h1 h2 (by
    intro j k s t hst hp
    obtain ⟨hj, hk⟩ := hne hst hp
    simp only [hh, hj, hk, if_false]
    exact hL₁.2 j k s t hst hp)
  obtain ⟨M', hM', hMz'⟩ := (D.reorient ε).exists_isProjectionOf_of_height h h1 h2 (by
    intro j k s t hst hp
    have hst' : D j (flipParam (ε j) s) = D k (flipParam (ε k) t) := hst
    have hp' : ¬ SameParam j k (flipParam (ε j) s) (flipParam (ε k) t) :=
      fun hs => hp ((sameParam_flipParam ε).1 hs)
    obtain ⟨hj, hk⟩ := hne hst' hp'
    rw [hεj j hj, hεj k hk] at hst' hp'
    simp only [hh, hj, hk, if_false]
    rw [reorient_over_iff, hεj j hj]
    exact hL₁.2 j k s t hst' hp')
  -- the isotopy: the lifted loop is turned over above the other components
  have hGs : ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 0 p.2 :=
    Knot.Link.contMDiff_prod_iff_contDiff.1 (hG 0)
  have hshift : ∀ p : EuclideanSpace ℝ (Fin 3),
      (p + (!₂[0, 0, H] : EuclideanSpace ℝ (Fin 3))) 2 = p 2 + H := fun p => by simp
  have hvert : ∀ p : EuclideanSpace ℝ (Fin 3),
      vertProj (p + (!₂[0, 0, H] : EuclideanSpace ℝ (Fin 3))) = vertProj p := fun p => by
    simp [vertProj]
  have key : M.IsotopicB M' := by
    refine Knot.Link.isotopic_of_curveFamily M M'
      (fun u j t => if j = i then G u 0 t + (!₂[0, 0, H] : EuclideanSpace ℝ (Fin 3)) else M j t)
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      by_cases hj : j = i
      · simp only [hj, if_true]
        exact hGs.add contDiff_const
      · simp only [hj, if_false]
        exact (M.contDiff j).comp contDiff_snd
    · intro u _ j t
      by_cases hj : j = i
      · simp only [hj, if_true]
        rw [(G u).periodic 0 t]
      · simp only [hj, if_false]
        rw [M.periodic j t]
    · intro u _ j t
      by_cases hj : j = i
      · simp only [hj, if_true]
        rw [deriv_add_const]
        exact (G u).deriv_ne_zero 0 t
      · simp only [hj, if_false]
        exact M.deriv_ne_zero j t
    · intro u hu j k s t hst
      have hlow : ∀ k, k ≠ i → ∀ s t,
          G u 0 s + (!₂[0, 0, H] : EuclideanSpace ℝ (Fin 3)) ≠ M k t := by
        intro k hk s t heq
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) heq
        simp only [hshift, hMz, hh, hk, if_false] at h2
        have := hR u hu s
        have := hm k t
        linarith
      by_cases hj : j = i <;> by_cases hk : k = i
      · simp only [hj, hk, if_true] at hst
        exact ⟨hj.trans hk.symm, ((G u).injective (add_right_cancel hst)).2⟩
      · simp only [hj, hk, if_true, if_false] at hst
        exact absurd hst (hlow k hk s t)
      · simp only [hj, hk, if_true, if_false] at hst
        exact absurd hst.symm (hlow j hj t s)
      · simp only [hj, hk, if_false] at hst
        exact M.injective hst
    · intro j t
      by_cases hj : j = i
      · subst hj
        simp only [if_true, hG0]
        refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
        · rw [hvert, ← hC.1 0 t, ← hM.1 j t]
          rfl
        · rw [hshift, hCz, hMz]
          simp [hh, hH]
      · simp only [hj, if_false]
    · intro j t
      by_cases hj : j = i
      · subst hj
        simp only [if_true, hG1]
        refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
        · rw [hvert, ← hM'.1 j t]
          have h1 : C.reverse 0 t = C 0 (-t) := rfl
          rw [h1, ← hC.1 0 (-t), reorient_apply, hεi]
          rfl
        · have h1 : C.reverse 0 t = C 0 (-t) := rfl
          rw [hshift, h1, hCz, hMz']
          simp [hh, hH]
      · simp only [hj, if_false]
        refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
        · rw [← hM.1 j t, ← hM'.1 j t, reorient_apply, hεj j hj]
          rfl
        · rw [hMz, hMz']
  exact ((hD.reorient ε).isotopic hM'.isDiagramOf).trans
    (key.symm.trans (hM.isDiagramOf.isotopic hD))

/-- **Components without crossings may be reversed.**  If `D` is a plane diagram of the link `L`,
then `L` with any of the components that pass through no crossing of `D` reversed is isotopic to
`L`. -/
theorem IsDiagramOf.reorient_isotopic_of_loops {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf L) (ε : Fin n → Bool)
    (hε : ∀ i, ε i = true → ∀ t, D i t ∉ D.crossings) : (L.reorient ε).IsotopicB L := by
  suffices key : ∀ s : Finset (Fin n), (∀ i ∈ s, ∀ t, D i t ∉ D.crossings) →
      (L.reorient fun j => decide (j ∈ s)).IsotopicB L by
    have h := key (Finset.univ.filter fun i => ε i = true)
      fun i hi => hε i (Finset.mem_filter.1 hi).2
    have e : (fun j => decide (j ∈ Finset.univ.filter fun i => ε i = true)) = ε := by
      funext j
      simp
    rwa [e] at h
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa using Knot.Link.IsotopicB.refl L
  | insert i s his ih =>
    intro h
    have h1 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h2 := (hD.of_isotopic h1.symm).reorient_isotopic_of_loop i
      (h i (Finset.mem_insert_self i s))
    rw [Knot.Link.reorient_reorient] at h2
    have e : (fun j => xor (decide (j ∈ s)) (decide (j = i))) =
        fun j => decide (j ∈ insert i s) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [his]
      · simp [hj]
    rw [e] at h2
    exact h2.trans h1

/-- The components of a link in the plane `z = 0` may be lifted to any heights: the lifted curves
form a link isotopic to the given one. -/
theorem exists_isotopic_add_height_of_flat
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hz : ∀ i t, L i t 2 = 0) (c : Fin n → ℝ) :
    ∃ N : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, N i t = L i t + (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3))) ∧ N.IsotopicB L := by
  have hinj : ∀ (a : ℝ) (i j : Fin n) (s t : ℝ),
      L i s + a • (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3)) =
        L j t + a • (!₂[0, 0, c j] : EuclideanSpace ℝ (Fin 3)) →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro a i j s t h
    refine L.injective (eq_of_vertProj_eq_of_apply_two_eq ?_ ?_)
    · have h2 := congrArg vertProj h
      simpa [vertProj] using h2
    · rw [hz, hz]
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      L i p.2 + (1 - p.1) • (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3)) := fun i =>
    ((L.contDiff i).comp contDiff_snd).add
      ((contDiff_const.sub contDiff_fst).smul contDiff_const)
  have hcurve : ∀ i, ContDiff ℝ ∞ fun t : ℝ =>
      L i t + (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3)) := fun i =>
    (L.contDiff i).add contDiff_const
  refine ⟨Knot.Link.ofContDiff (fun i t => L i t + (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3)))
    hcurve (fun i t => by simp only [L.periodic i t])
    (fun i t => by rw [deriv_add_const]; exact L.deriv_ne_zero i t)
    (fun i j s t h => hinj 1 i j s t (by simpa using h)), fun _ _ => rfl, ?_⟩
  refine Knot.Link.isotopic_of_curveFamily _ L
    (fun u i t => L i t + (1 - u) • (!₂[0, 0, c i] : EuclideanSpace ℝ (Fin 3)))
    hsmooth (fun u _ i t => by simp only [L.periodic i t])
    (fun u _ i t => by rw [deriv_add_const]; exact L.deriv_ne_zero i t)
    (fun u _ i j s t h => hinj (1 - u) i j s t h)
    (fun i t => by rw [sub_zero, one_smul]; rfl) (fun i t => by rw [sub_self, zero_smul, add_zero])

/-- **A diagram without crossings is a diagram of the trivial link.**  If `D` is a plane diagram
of the link `L` and `D` has no crossings, then `L` is isotopic to the trivial link, wherever the
circles of `D` lie in the plane and however they are numbered and directed: each component is
lifted to a height of its own, where it is an unknot and can be made round, and the round circles
are then moved to their places. -/
theorem IsDiagramOf.isotopic_unlink_of_crossings_eq_empty {D : PlaneDiagram n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hD : D.IsDiagramOf L) (h0 : D.crossings = ∅) : L.IsotopicB (Knot.unlink n) := by
  have hi : ∀ i t, D i t ∉ D.crossings := fun i t => by simp [h0]
  -- each loop at height `0` is an unknot
  have key : ∀ i, ∃ C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      (D.loopDiagram i (hi i)).IsProjectionOf C ∧ (∀ j t, C j t 2 = 0) ∧
        C.IsotopicB Knot.unknot := by
    intro i
    obtain ⟨C, hC, hCz⟩ := (D.loopDiagram i (hi i)).exists_isProjectionOf_of_height
      (fun _ _ => 0) (fun _ => contDiff_const) (fun _ _ => rfl)
      (fun _ _ s _ h hst =>
        absurd (D.mem_crossings h fun hs => hst ⟨Subsingleton.elim _ _, hs.2⟩) (hi i s))
    exact ⟨C, hC, hCz, hC.isDiagramOf.isotopic_unknot_of_crossingNumber_le_two
      (by rw [D.crossingNumber_loopDiagram i (hi i)]; norm_num)⟩
  choose C hC hCz hCu using key
  choose G hG hG0 hG1 using hCu
  have key3 : ∀ i, ∃ R : ℝ, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, |G i u 0 t 2| ≤ R := fun i =>
    exists_abs_height_le_of_isSmoothFamily (hG i)
  choose R hR using key3
  set R₀ : ℝ := ∑ i, |R i| with hR₀
  have hR' : ∀ i, ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t, |G i u 0 t 2| ≤ R₀ := fun i u hu t =>
    (hR i u hu t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |R j|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)))
  have hR₀nn : 0 ≤ R₀ := Finset.sum_nonneg fun k _ => abs_nonneg _
  -- heights, more than `2 R₀` apart
  set H : Fin n → ℝ := fun i => ((i : ℕ) : ℝ) * (2 * R₀ + 1) with hH
  have hHne : ∀ i j : Fin n, i ≠ j → 2 * R₀ < |H i - H j| := by
    intro i j hij
    have h1 : H i - H j = (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * (2 * R₀ + 1) := by
      simp only [hH]
      ring
    have h2 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
      have h3 : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := by omega
      have h4 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs h3
      have h5 : ((|((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| : ℤ) : ℝ) = |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
        push_cast
        rfl
      rw [← h5]
      exact_mod_cast h4
    rw [h1, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * R₀ + 1)]
    nlinarith
  -- the lift of `D` with these constant heights
  obtain ⟨M, hM, hMz⟩ := D.exists_isProjectionOf_of_height (fun i _ => H i)
    (fun _ => contDiff_const) (fun _ _ => rfl)
    (fun i j s t h hst => absurd (D.mem_crossings h hst) (hi i s))
  have hshift : ∀ (p : EuclideanSpace ℝ (Fin 3)) (a b c : ℝ),
      (p + (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3))) 2 = p 2 + c := fun p a b c => by simp
  have hMC : ∀ i t, M i t = C i 0 t + (!₂[0, 0, H i] : EuclideanSpace ℝ (Fin 3)) := by
    intro i t
    refine eq_of_vertProj_eq_of_apply_two_eq ?_ ?_
    · have h1 : vertProj (C i 0 t + (!₂[0, 0, H i] : EuclideanSpace ℝ (Fin 3))) =
          vertProj (C i 0 t) := by simp [vertProj]
      rw [h1, ← hM.1 i t, ← (hC i).1 0 t]
      rfl
    · rw [hshift, hCz, hMz, zero_add]
  -- the round circles at the same heights, above their places in the trivial link
  obtain ⟨N, hN, hNU⟩ := exists_isotopic_add_height_of_flat (Knot.unlink n)
    (Knot.unlink_apply_two n) H
  have hGs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G i p.1 0 p.2 := fun i =>
    Knot.Link.contMDiff_prod_iff_contDiff.1 (hG i 0)
  have hMN : M.IsotopicB N := by
    refine Knot.Link.isotopic_of_curveFamily M N
      (fun u i t => G i u 0 t + (u • (!₂[3 * ((i : ℕ) : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        (!₂[0, 0, H i] : EuclideanSpace ℝ (Fin 3)))) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      exact (hGs i).add ((contDiff_fst.smul contDiff_const).add contDiff_const)
    · intro u _ i t
      simp only [(G i u).periodic 0 t]
    · intro u _ i t
      rw [deriv_add_const]
      exact (G i u).deriv_ne_zero 0 t
    · intro u hu i j s t h
      by_cases hij : i = j
      · subst hij
        exact ⟨rfl, ((G i u).injective (add_right_cancel h)).2⟩
      · exfalso
        have h2 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
        have h3 : G i u 0 s 2 + H i = G j u 0 t 2 + H j := by simpa using h2
        have h4 := hR' i u hu s
        have h5 := hR' j u hu t
        have h6 := hHne i j hij
        have h7 : H i - H j = G j u 0 t 2 - G i u 0 s 2 := by linarith
        rw [h7] at h6
        have h8 := abs_sub (G j u 0 t 2) (G i u 0 s 2)
        linarith
    · intro i t
      rw [hG0, hMC, zero_smul, zero_add]
    · intro i t
      rw [hG1, hN]
      ext k
      fin_cases k
      · simp [Knot.unlink, Knot.unknot, Knot.unlinkCurve, Knot.unknotCurve]
        ring
      · simp [Knot.unlink, Knot.unknot, Knot.unlinkCurve, Knot.unknotCurve]
      · simp [Knot.unlink, Knot.unknot, Knot.unlinkCurve, Knot.unknotCurve]
  exact (hD.isotopic hM.isDiagramOf).trans (hMN.trans hNU)

end PlaneDiagram

end Diagram
