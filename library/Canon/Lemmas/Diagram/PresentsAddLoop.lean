/-
Adding a far round circle to a link adds a loop to its codes.
-/
import Canon.Diagram.Presents
import Canon.Diagram.Resolve
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.IsotopyTrack
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Skein.Kauffman.Code

/-!
# A far round circle adds a loop to the codes of a link

Let `K` be a link of `ℝ³` of `k + 1` components whose last component is a round horizontal circle,
the vertical column over whose disc misses the first `k` components, which form the link `K₀`.
Then `P.addLoop` is a code of `K` for every code `P` of `K₀`.

The circle is first lifted vertically, beside `K₀`, above the whole track of an isotopy from `K₀`
to a link `K₀'` in general position whose vertical projection has the code `P`; then the isotopy
is run while the circle slides horizontally beyond the shadow of `K₀'`.  The vertical projection
of the resulting link is the diagram of `K₀'` with one more simple closed curve, disjoint from
the rest, and a marking of `P` on the former is a marking of `P.addLoop` on the latter.

## Main definitions and results

* `Knot.Link.snocCircle`: a link of `ℝ³` with one more component, a round horizontal circle.
* `Knot.Link.isotopic_of_snocCircle`: moving the circle beside a moving link is an isotopy.
* `Diagram.PD.IsMarking.addLoop_succAbove`, `Diagram.PD.IsMarking.addLoop`: a disjoint simple
  closed curve, as the component of any given index or as the last one, adds a loop to the code.
* `Diagram.PlaneDiagram.exists_isProjectionOf_snocCircle`: the plane diagram of a link with one
  more, far, round circle.
* `Diagram.PD.Presents.exists_addLoop`: a far round circle adds a loop to the code.
* `Skein.KauffmanSphere.isDiagramOf_addLoop`: the statement above.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The velocity of the horizontal circle of radius `r` about `c`. -/
theorem hasDerivAt_add_smul_unknotCurve (c : EuclideanSpace ℝ (Fin 3)) (r t : ℝ) :
    HasDerivAt (fun t => c + r • unknotCurve t)
      (r • (!₂[-Real.sin t, Real.cos t, 0] : EuclideanSpace ℝ (Fin 3))) t :=
  ((hasDerivAt_unknotCurve t).const_smul r).const_add c

/-- The horizontal circle of radius `r ≠ 0` about `c` is injective modulo its period. -/
theorem exists_int_of_add_smul_unknotCurve_eq {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0)
    {s t : ℝ} (h : c + r • unknotCurve s = c + r • unknotCurve t) :
    ∃ m : ℤ, s - t = m * (2 * Real.pi) :=
  unknotCurve_injective (smul_right_injective _ hr (add_left_cancel h))

namespace Link

variable {k : ℕ}

/-- The curves of a link of `ℝ³` together with the horizontal circle of radius `r` about `c` as
a last curve. -/
def snocCircleCurve (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) : Fin (k + 1) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  Fin.snoc (α := fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) (fun i => L i) fun t =>
    c + r • unknotCurve t

@[simp] theorem snocCircleCurve_castSucc
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (i : Fin k) :
    snocCircleCurve L c r i.castSucc = L i := by
  simp [snocCircleCurve]

@[simp] theorem snocCircleCurve_last
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    snocCircleCurve L c r (Fin.last k) = fun t => c + r • unknotCurve t := by
  simp [snocCircleCurve]

/-- The curves `Knot.Link.snocCircleCurve` are smooth. -/
theorem contDiff_snocCircleCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (i : Fin (k + 1)) :
    ContDiff ℝ ∞ (snocCircleCurve L c r i) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snocCircleCurve_last]
    exact contDiff_const.add (contDiff_unknotCurve.const_smul r)
  · rw [snocCircleCurve_castSucc]
    exact L.contDiff i

/-- The curves `Knot.Link.snocCircleCurve` have period `2π`. -/
theorem periodic_snocCircleCurve
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (i : Fin (k + 1)) :
    Function.Periodic (snocCircleCurve L c r i) (2 * Real.pi) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snocCircleCurve_last]
    intro t
    simp only [periodic_unknotCurve t]
  · rw [snocCircleCurve_castSucc]
    exact L.periodic i

/-- The velocity of the curves `Knot.Link.snocCircleCurve` vanishes nowhere. -/
theorem deriv_snocCircleCurve_ne_zero
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : r ≠ 0) (i : Fin (k + 1)) (t : ℝ) :
    deriv (snocCircleCurve L c r i) t ≠ 0 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [snocCircleCurve_last, (hasDerivAt_add_smul_unknotCurve c r t).deriv,
      ← (hasDerivAt_unknotCurve t).deriv]
    exact smul_ne_zero hr (deriv_unknotCurve_ne_zero t)
  · rw [snocCircleCurve_castSucc]
    exact L.deriv_ne_zero i t

/-- The curves `Knot.Link.snocCircleCurve` are injective modulo the period and pairwise disjoint
when the circle misses the link. -/
theorem snocCircleCurve_injective
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0)
    (h : ∀ i s t, L i s ≠ c + r • unknotCurve t) (i j : Fin (k + 1)) (s t : ℝ)
    (hst : snocCircleCurve L c r i s = snocCircleCurve L c r j t) :
    i = j ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      rw [snocCircleCurve_last] at hst
      exact ⟨rfl, exists_int_of_add_smul_unknotCurve_eq hr hst⟩
    | cast j =>
      rw [snocCircleCurve_last, snocCircleCurve_castSucc] at hst
      exact absurd hst.symm (h j t s)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [snocCircleCurve_last, snocCircleCurve_castSucc] at hst
      exact absurd hst (h i s t)
    | cast j =>
      rw [snocCircleCurve_castSucc, snocCircleCurve_castSucc] at hst
      obtain ⟨rfl, hm⟩ := L.injective hst
      exact ⟨rfl, hm⟩

/-- A link of `ℝ³` together with a horizontal circle of radius `r ≠ 0` about `c` that misses it,
as a last component. -/
def snocCircle (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : r ≠ 0)
    (h : ∀ i s t, L i s ≠ c + r • unknotCurve t) :
    Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1) :=
  ofContDiff (snocCircleCurve L c r) (contDiff_snocCircleCurve L c r)
    (periodic_snocCircleCurve L c r) (deriv_snocCircleCurve_ne_zero L c hr)
    (snocCircleCurve_injective L hr h)

@[simp] theorem snocCircle_castSucc
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : r ≠ 0)
    (h : ∀ i s t, L i s ≠ c + r • unknotCurve t) (i : Fin k) :
    L.snocCircle c r hr h i.castSucc = L i :=
  snocCircleCurve_castSucc L c r i

@[simp] theorem snocCircle_last
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr : r ≠ 0)
    (h : ∀ i s t, L i s ≠ c + r • unknotCurve t) :
    L.snocCircle c r hr h (Fin.last k) = fun t => c + r • unknotCurve t :=
  snocCircleCurve_last L c r

/-- **Moving a round circle beside a moving link.**  Let `G u` be a smooth family of links of
`ℝ³` and `c u` a smooth path of centres such that, for `u` in `[0, 1]`, the horizontal circle of
radius `r` about `c u` misses `G u`.  Then two links of one more component, made of `G 0`,
respectively `G 1`, and of the circle about `c 0`, respectively `c 1`, are isotopic. -/
theorem isotopic_of_snocCircle
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    (G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ContDiff ℝ ∞ c) {r : ℝ} (hr : r ≠ 0)
    (hdisj : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i s t, G u i s ≠ c u + r • unknotCurve t)
    (h0 : ∀ i t, L i.castSucc t = G 0 i t)
    (h0' : ∀ t, L (Fin.last k) t = c 0 + r • unknotCurve t)
    (h1 : ∀ i t, L' i.castSucc t = G 1 i t)
    (h1' : ∀ t, L' (Fin.last k) t = c 1 + r • unknotCurve t) : L.IsotopicB L' := by
  refine isotopic_of_curveFamily L L' (fun u => snocCircleCurve (G u) (c u) r) (fun i => ?_)
    (fun u _ => periodic_snocCircleCurve (G u) (c u) r)
    (fun u _ => deriv_snocCircleCurve_ne_zero (G u) (c u) hr)
    (fun u hu => snocCircleCurve_injective (G u) hr (hdisj u hu)) (fun i t => ?_) (fun i t => ?_)
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [snocCircleCurve_last]
      exact (hc.comp contDiff_fst).add ((contDiff_unknotCurve.comp contDiff_snd).const_smul r)
    · simp only [snocCircleCurve_castSucc]
      exact hG i
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [snocCircleCurve_last, h0']
    · rw [snocCircleCurve_castSucc, h0]
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [snocCircleCurve_last, h1']
    · rw [snocCircleCurve_castSucc, h1]

end Link

end Knot

namespace Diagram

variable {k : ℕ}

/-- Two parameter points of the first `k` of `k + 1` circles are the same point exactly when they
are the same point of the `k` circles. -/
theorem sameParam_castSucc {i j : Fin k} {s t : ℝ} :
    SameParam i.castSucc j.castSucc s t ↔ SameParam i j s t :=
  and_congr_left fun _ => Fin.castSucc_inj

/-- Two parameter points of `k` of `k + 1` circles, numbered by skipping the index `j₀`, are the
same point exactly when they are the same point of the `k` circles. -/
theorem sameParam_succAbove (j₀ : Fin (k + 1)) {i j : Fin k} {s t : ℝ} :
    SameParam (j₀.succAbove i) (j₀.succAbove j) s t ↔ SameParam i j s t :=
  and_congr_left fun _ => Fin.succAbove_right_inj

/-- A property of the indices `0, …, n` that holds of the index `j₀` holds of one more index than
its restriction to the other indices. -/
theorem card_subtype_succAbove_add_one {n : ℕ} (j₀ : Fin (n + 1)) (p : Fin (n + 1) → Prop)
    (h : p j₀) :
    Nat.card {i : Fin (n + 1) // p i} = Nat.card {i : Fin n // p (j₀.succAbove i)} + 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ j₀,
    if_pos h, add_comm]

namespace PD

variable {P : PD} {o : P.Orientation}

/-- **A disjoint simple closed curve adds a loop to the code.**  Let `D` be a plane diagram whose
components other than the component `j₀`, with their overcrossings, are those of the plane
diagram `D₀`, and whose component `j₀` is a simple closed curve that misses them.  Then a marking
of a code `P` on `D₀` is a marking of `P.addLoop` on `D`, for every direction of `P.addLoop`
with the directions of the darts of `P`. -/
theorem IsMarking.addLoop_succAbove {D₀ : PlaneDiagram k} {D : PlaneDiagram (k + 1)}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D₀ comp par)
    {o' : P.addLoop.Orientation} (ho : o'.out = o.out) (j₀ : Fin (k + 1))
    (h1 : ∀ i t, D (j₀.succAbove i) t = D₀ i t)
    (h2 : ∀ i t, D.IsOver (j₀.succAbove i) t ↔ D₀.IsOver i t)
    (h3 : ∀ i s t, D j₀ s ≠ D₀ i t)
    (h4 : ∀ s t, D j₀ s = D j₀ t → ∃ m : ℤ, s - t = m * (2 * Real.pi)) :
    P.addLoop.IsMarking o' D (fun d => j₀.succAbove (comp d)) par := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := hm
  have hfun : ∀ i, D (j₀.succAbove i) = D₀ i := fun i => funext (h1 i)
  have hcross : D.crossings = D₀.crossings := by
    ext p
    constructor
    · rintro ⟨i, j, s, t, hi, hj, hne⟩
      rcases Fin.eq_self_or_eq_succAbove j₀ i with rfl | ⟨i, rfl⟩
      · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
        · exact absurd ⟨rfl, h4 s t (hi.trans hj.symm)⟩ hne
        · exact absurd (hi.trans (hj.symm.trans (h1 j t))) (h3 j s t)
      · rcases Fin.eq_self_or_eq_succAbove j₀ j with rfl | ⟨j, rfl⟩
        · exact absurd (hj.trans (hi.symm.trans (h1 i s))) (h3 i t s)
        · exact ⟨i, j, s, t, (h1 i s).symm.trans hi, (h1 j t).symm.trans hj,
            fun hs => hne ((sameParam_succAbove j₀).2 hs)⟩
    · rintro ⟨i, j, s, t, hi, hj, hne⟩
      exact ⟨j₀.succAbove i, j₀.succAbove j, s, t, (h1 i s).trans hi, (h1 j t).trans hj,
        fun hs => hne ((sameParam_succAbove j₀).1 hs)⟩
  have hlast : ∀ t, D j₀ t ∉ D.crossings := by
    intro t ht
    rw [hcross] at ht
    obtain ⟨i, j, s, u, hi, -, -⟩ := ht
    exact h3 i t s hi.symm
  refine ⟨fun d => ⟨congrArg j₀.succAbove (m1 d).1, (m1 d).2⟩,
    fun c => ⟨by rw [h1, h1]; exact (m2 c).1,
      fun hs => (m2 c).2 ((sameParam_succAbove j₀).1 hs)⟩,
    fun c => (m3 c).trans (h2 _ _).symm, fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [ho, hfun, hfun]
    exact m4 c
  · have hb : Set.BijOn (fun c : P.Crossing => D (j₀.succAbove (comp (c, 0))) (par (c, 0)))
        Set.univ D.crossings := by
      rw [hcross]
      simp only [h1]
      exact m5
    exact hb
  · rw [ho] at hd
    obtain ⟨δ, hδ, hs, hθ⟩ := m6 d hd
    refine ⟨δ, hδ, (sameParam_succAbove j₀).2 hs, fun θ hθ' => ?_⟩
    rw [h1, hcross]
    exact hθ θ hθ'
  · rw [card_subtype_succAbove_add_one j₀ _ hlast]
    have : P.addLoop.loops = P.loops + 1 := rfl
    rw [this, m7]
    simp only [h1, hcross]

/-- **A disjoint simple closed curve added as the last component adds a loop to the code.**  Let
`D` be a plane diagram whose first `k` components, with their overcrossings, are those of the
plane diagram `D₀`, and whose last component is a simple closed curve that misses them.  Then a
marking of a code `P` on `D₀` is a marking of `P.addLoop` on `D`, for every direction of
`P.addLoop` with the directions of the darts of `P`. -/
theorem IsMarking.addLoop {D₀ : PlaneDiagram k} {D : PlaneDiagram (k + 1)} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (hm : P.IsMarking o D₀ comp par) {o' : P.addLoop.Orientation}
    (ho : o'.out = o.out) (h1 : ∀ i t, D i.castSucc t = D₀ i t)
    (h2 : ∀ i t, D.IsOver i.castSucc t ↔ D₀.IsOver i t)
    (h3 : ∀ i s t, D (Fin.last k) s ≠ D₀ i t)
    (h4 : ∀ s t, D (Fin.last k) s = D (Fin.last k) t → ∃ m : ℤ, s - t = m * (2 * Real.pi)) :
    P.addLoop.IsMarking o' D (fun d => (comp d).castSucc) par := by
  have h := hm.addLoop_succAbove ho (Fin.last k)
    (fun i t => by rw [Fin.succAbove_last_apply]; exact h1 i t)
    (fun i t => by rw [Fin.succAbove_last_apply]; exact h2 i t) h3 h4
  simpa only [Fin.succAbove_last_apply] using h

end PD

namespace PlaneDiagram

/-- **The plane diagram of a link with one more, far, round circle.**  Let `D₀` be the vertical
projection of a link `L₀` of `ℝ³`, and let `L` consist of `L₀` and of a horizontal circle whose
vertical projection misses that of `L₀`.  Then `L` projects onto a plane diagram whose first
components, with their overcrossings, are those of `D₀`, and whose last component is a simple
closed curve that misses them. -/
theorem exists_isProjectionOf_snocCircle {D₀ : PlaneDiagram k}
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hproj : D₀.IsProjectionOf L₀)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0) (hL : ∀ i t, L i.castSucc t = L₀ i t)
    (hL' : ∀ t, L (Fin.last k) t = c + r • Knot.unknotCurve t)
    (hsh : ∀ i s t, vertProj (L₀ i s) ≠ vertProj (c + r • Knot.unknotCurve t)) :
    ∃ D : PlaneDiagram (k + 1), D.IsProjectionOf L ∧ (∀ i t, D i.castSucc t = D₀ i t) ∧
      (∀ i t, D.IsOver i.castSucc t ↔ D₀.IsOver i t) ∧ (∀ i s t, D (Fin.last k) s ≠ D₀ i t) ∧
      ∀ s t, D (Fin.last k) s = D (Fin.last k) t → ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  have hLf : ∀ i, L i.castSucc = L₀ i := fun i => funext (hL i)
  have hLf' : L (Fin.last k) = fun t => c + r • Knot.unknotCurve t := funext hL'
  have f1 : ∀ i t, vertProj (L i.castSucc t) = D₀ i t := fun i t => by rw [hL, hproj.1]
  have f3 : ∀ i t, vertProj (deriv (L i.castSucc) t) = deriv (D₀ i) t := fun i t => by
    rw [hLf, ← deriv_vertProj_comp ((L₀.contDiff i).differentiable (by simp) t)]
    congr 1
    exact funext fun s => (hproj.1 i s).symm
  have hcirc : ∀ s t, vertProj (L (Fin.last k) s) = vertProj (L (Fin.last k) t) →
      ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun s t h => by
    rw [hL', hL'] at h
    exact Knot.exists_int_of_add_smul_unknotCurve_eq hr
      (eq_of_vertProj_eq_of_apply_two_eq h (by simp [Knot.unknotCurve]))
  have hcol : ∀ i j s t, vertProj (L i s) = vertProj (L j t) →
      (∃ i' j', i = Fin.castSucc i' ∧ j = Fin.castSucc j' ∧ D₀ i' s = D₀ j' t) ∨
        (i = Fin.last k ∧ j = Fin.last k ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi)) := by
    intro i j s t h
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact Or.inr ⟨rfl, rfl, hcirc s t h⟩
      | cast j =>
        rw [hL', hL] at h
        exact absurd h.symm (hsh j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hL', hL] at h
        exact absurd h (hsh i s t)
      | cast j =>
        rw [f1, f1] at h
        exact Or.inl ⟨i, j, rfl, rfl, h⟩
  have himm : ∀ i t, vertProj (deriv (L i) t) ≠ 0 := by
    intro i t
    induction i using Fin.lastCases with
    | last =>
      rw [hLf', (Knot.hasDerivAt_add_smul_unknotCurve c r t).deriv]
      intro h0
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
      simp [vertProj, hr] at h1 h2
      have := Real.sin_sq_add_cos_sq t
      rw [h1, h2] at this
      norm_num at this
    | cast i =>
      rw [f3]
      exact D₀.deriv_ne_zero i t
  have htrans : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
    intro i j s t h hne
    rcases hcol i j s t h with ⟨i', j', rfl, rfl, h'⟩ | ⟨rfl, rfl, hm⟩
    · rw [f3, f3]
      exact D₀.transversal h' fun hs => hne (sameParam_castSucc.2 hs)
    · exact absurd ⟨rfl, hm⟩ hne
  have htriple : ∀ i j l s t u, vertProj (L i s) = vertProj (L j t) →
      vertProj (L j t) = vertProj (L l u) →
      SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := by
    intro i j l s t u h h'
    rcases hcol i j s t h with ⟨i', j', rfl, rfl, h1⟩ | ⟨rfl, rfl, hm⟩
    · rcases hcol _ l t u h' with ⟨j'', l', hj, rfl, h2⟩ | ⟨hj, -, -⟩
      · obtain rfl : j' = j'' := Fin.castSucc_injective _ hj
        rcases D₀.no_triple h1 h2 with a | a | a
        · exact Or.inl (sameParam_castSucc.2 a)
        · exact Or.inr (Or.inl (sameParam_castSucc.2 a))
        · exact Or.inr (Or.inr (sameParam_castSucc.2 a))
      · exact absurd hj (Fin.castSucc_lt_last j').ne
    · exact Or.inl ⟨rfl, hm⟩
  refine ⟨ofLink L himm htrans htriple, isProjectionOf_ofLink L himm htrans htriple, f1,
    fun i s => ⟨?_, fun ho => ?_⟩, fun i s t => ?_, hcirc⟩
  · rintro ⟨j, t, hv, hne, hlt⟩
    rcases hcol _ j s t hv with ⟨i', j', hi, rfl, h'⟩ | ⟨hi, -, -⟩
    · obtain rfl : i = i' := Fin.castSucc_injective _ hi
      rw [hL, hL] at hlt
      exact (hproj.2 i j' s t h' fun hs => hne (sameParam_castSucc.2 hs)).2 hlt
    · exact absurd hi (Fin.castSucc_lt_last i).ne
  · obtain ⟨j, t, hst, hne⟩ := D₀.isOver_crossing ho
    refine ⟨j.castSucc, t, ?_, fun hs => hne (sameParam_castSucc.1 hs), ?_⟩
    · rw [f1, f1]
      exact hst
    · rw [hL, hL]
      exact (hproj.2 i j s t hst hne).1 ho
  · rw [ofLink_apply, hL', hproj.1]
    exact fun h => hsh i t s h.symm

end PlaneDiagram

namespace PD

variable {P : PD} {o : P.Orientation}

/-- **A far round circle adds a loop to the code.**  If the oriented code `(P, o)` is read off
the vertical projection of a link `L₀` of `ℝ³`, and `L` consists of `L₀` and of a horizontal
circle whose vertical projection misses that of `L₀`, then `P.addLoop`, with the directions of
the darts of `P`, is read off the vertical projection of `L`. -/
theorem Presents.exists_addLoop {D₀ : PlaneDiagram k} (hp : P.Presents o D₀)
    {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hproj : D₀.IsProjectionOf L₀)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (k + 1)}
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : r ≠ 0) (hL : ∀ i t, L i.castSucc t = L₀ i t)
    (hL' : ∀ t, L (Fin.last k) t = c + r • Knot.unknotCurve t)
    (hsh : ∀ i s t, vertProj (L₀ i s) ≠ vertProj (c + r • Knot.unknotCurve t))
    {o' : P.addLoop.Orientation} (ho : o'.out = o.out) :
    ∃ D : PlaneDiagram (k + 1), P.addLoop.Presents o' D ∧ D.IsProjectionOf L := by
  obtain ⟨comp, par, hm⟩ := hp
  obtain ⟨D, hD, h1, h2, h3, h4⟩ :=
    PlaneDiagram.exists_isProjectionOf_snocCircle hproj hr hL hL' hsh
  exact ⟨D, ⟨_, _, hm.addLoop ho h1 h2 h3 h4⟩, hD⟩

end PD

end Diagram

namespace Skein

namespace KauffmanSphere

open Diagram

/-- (A5) A link of `k + 1` components whose last component is a round horizontal circle of radius
`r` about `q`, the vertical column over whose disc misses the other components, has the code
`P.addLoop` for every code `P` of the link of its first `k` components. -/
theorem isDiagramOf_addLoop {k : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link 𝓘(ℝ, E3) E3 (k + 1)} {K₀ : Knot.Link 𝓘(ℝ, E3) E3 k}
    (hK₀ : ∀ (i : Fin k) t, K₀ i t = K i.castSucc t) (h : P.IsDiagramOf o K₀) {q : E3} {r : ℝ}
    (hr : 0 < r)
    (hc : ∀ t, K (Fin.last k) t = q + !₂[r * Real.cos t, r * Real.sin t, 0])
    (hfar : ∀ (i : Fin k) t, r ^ 2 < (K₀ i t 0 - q 0) ^ 2 + (K₀ i t 1 - q 1) ^ 2) :
    ∃ o' : P.addLoop.Orientation, P.addLoop.IsDiagramOf o' K := by
  obtain ⟨D₀, hp, K₀', ⟨F, hF, hF0, hF1⟩, hproj⟩ := h
  have hr0 : r ≠ 0 := hr.ne'
  have hc' : ∀ t, K (Fin.last k) t = q + r • Knot.unknotCurve t := by
    intro t
    rw [hc]
    congr 1
    ext i
    fin_cases i <;> simp [Knot.unknotCurve]
  have hFs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    Knot.Link.contMDiff_prod_iff_contDiff.1 (hF i)
  -- the track of the isotopy is bounded
  obtain ⟨B, -, hB⟩ := IsotopyTrack.exists_norm_le (fun u i t => F u i t)
    (fun i => (hFs i).continuous) 0 (2 * Real.pi)
  have hB' : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, F u i t 0 ≤ B ∧ F u i t 2 ≤ B := by
    intro u hu i t
    obtain ⟨t', ht', he⟩ := ((F u).periodic i).exists_mem_Ico₀ Real.two_pi_pos t
    have hn : ‖F u i t‖ ≤ B := by
      rw [he]
      exact hB i u hu t' ⟨ht'.1, ht'.2.le⟩
    have hcoord : ∀ j : Fin 3, F u i t j ≤ B := fun j =>
      (le_abs_self _).trans ((PiLp.norm_apply_le (F u i t) j).trans hn)
    exact ⟨hcoord 0, hcoord 2⟩
  -- the circle is lifted by `v` to the height `B + 1`, then moved by `w` beyond the shadow
  set v : E3 := !₂[0, 0, B + 1 - q 2] with hv
  set w : E3 := !₂[B + r + 1 - q 0, 0, 0] with hw
  have hlift : ∀ (u : ℝ) (i : Fin k) (s t : ℝ), K₀ i s ≠ q + u • v + r • Knot.unknotCurve t := by
    intro u i s t he
    have h0 : K₀ i s 0 = q 0 + r * Real.cos t := by simp [he, hv, Knot.unknotCurve]
    have h1 : K₀ i s 1 = q 1 + r * Real.sin t := by simp [he, hv, Knot.unknotCurve]
    have h2 := hfar i s
    rw [h0, h1] at h2
    have h3 : (q 0 + r * Real.cos t - q 0) ^ 2 + (q 1 + r * Real.sin t - q 1) ^ 2 =
        r ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h3, Real.sin_sq_add_cos_sq, mul_one] at h2
    exact lt_irrefl _ h2
  have hslide : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ (i : Fin k) (s t : ℝ),
      F u i s ≠ q + v + u • w + r • Knot.unknotCurve t := by
    intro u hu i s t he
    have h2 : F u i s 2 = B + 1 := by simp [he, hv, hw, Knot.unknotCurve]
    linarith [(hB' u hu i s).2]
  have hshadow : ∀ (i : Fin k) (s t : ℝ),
      vertProj (K₀' i s) ≠ vertProj (q + v + w + r • Knot.unknotCurve t) := by
    intro i s t he
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) he
    simp [vertProj, hv, hw, Knot.unknotCurve] at h0
    have h1 := (hB' 1 (by simp) i s).1
    rw [hF1, h0] at h1
    nlinarith [Real.neg_one_le_cos t]
  have hdisj : ∀ (i : Fin k) (s t : ℝ), K₀' i s ≠ q + v + w + r • Knot.unknotCurve t :=
    fun i s t he => hshadow i s t (congrArg vertProj he)
  -- the two isotopies
  have hiso₁ : K.IsotopicB (K₀.snocCircle (q + v) r hr0 fun i s t => by
      simpa using hlift 1 i s t) := by
    refine Knot.Link.isotopic_of_snocCircle (fun _ => K₀)
      (fun i => (K₀.contDiff i).comp contDiff_snd) (c := fun u => q + u • v)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) hr0 (fun u _ => hlift u)
      (fun i t => (hK₀ i t).symm) (fun t => by simp [hc']) (fun i t => by simp)
      (fun t => by simp)
  have hiso₂ : (K₀.snocCircle (q + v) r hr0 fun i s t => by simpa using hlift 1 i s t).IsotopicB
      (K₀'.snocCircle (q + v + w) r hr0 hdisj) := by
    refine Knot.Link.isotopic_of_snocCircle F hFs (c := fun u => q + v + u • w)
      (contDiff_const.add (contDiff_id.smul contDiff_const)) hr0 hslide
      (fun i t => by simp [hF0]) (fun t => by simp) (fun i t => by simp [hF1])
      (fun t => by simp)
  obtain ⟨D, hD, hDproj⟩ := hp.exists_addLoop hproj hr0
    (L := K₀'.snocCircle (q + v + w) r hr0 hdisj) (fun i t => by simp) (fun t => by simp) hshadow
    (o' := ⟨o.out, o.out_edge, o.out_opp, fun _ => false⟩) rfl
  exact ⟨_, D, hD, _, hiso₁.trans hiso₂, hDproj⟩

end KauffmanSphere

end Skein
