/-
Events of families of closed plane curves, read on the curves alone.
-/
import Canon.Lemmas.Diagram.EventBranches
import Canon.Lemmas.Diagram.EventTime
import Canon.Lemmas.Diagram.TripleOrder
import Canon.Lemmas.Reidemeister.Smooth.GenericIsotopy
import Canon.Diagram.PlaneMoves

/-!
# Events of families of plane curves, without diagrams

The three events of a generic family of systems of closed plane curves (a cusp, a tangency, a
triple point) change the curves inside a small round disc by the patterns of the three
Reidemeister moves.  The theorems of `Canon/Lemmas/Diagram/EventKink.lean`, `EventBigon.lean`
and `EventTriangle.lean` say this for the diagrams of links in space.  This file provides the
vocabulary for saying it for the curves alone, with the disc and the arcs made explicit, so that
the statements can be transported to curves on a surface through a chart.

## Main definitions

* `Diagram.CurvesChangedInDisc`: two systems of closed plane curves differ only inside a round
  disc, which meets both in the same arcs.
* `Diagram.hybridCurves`: the hybrid of the systems of two times of a family.
* `Diagram.IsLocalCusp`, `Diagram.IsLocalTangency`, `Diagram.IsLocalTriple`: the three events,
  with the conditions at the point of the event only.
* `Diagram.IsKinkPair`, `Diagram.IsBigonPair`, `Diagram.IsTriangleArcs`: what the arcs in the
  disc look like before and after the event.

## Main results

* `Diagram.exists_pos_forall_hybridCurves_close`: the hybrid of two times close to `e` is close
  to the system of the time `e`, with its velocities.
* `Diagram.curvesMeetDisc_of_boxes`: a round disc which meets a system of curves in arcs.
* `Diagram.IsLocalTriple.swap₁₂`, `Diagram.IsLocalTriple.swap₂₃`, `Diagram.IsBigonPair.swap`:
  the branches of the events may be exchanged.
-/

open scoped ContDiff Topology
open Set Filter

namespace Diagram

variable {n : ℕ}

open PlaneDiagram

/-! ### Curves changed in a disc -/

/-- The systems `D` and `H` of closed plane curves differ only inside the closed disc with centre
`x` and radius `R`, which meets both of them in the same arcs, described by the predicates `C`
(closed arcs) and `O` (open arcs) on the points of the circles: a point of the circles is mapped
into the closed disc exactly if it satisfies `C` and into the open disc exactly if it satisfies
`O`, by `D` and by `H`, and at the points which do not satisfy `O` the two systems agree. -/
structure CurvesChangedInDisc (D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (C O : Fin n → ℝ → Prop) : Prop where
  /-- Off the open arcs the two systems agree. -/
  eq_off : ∀ l u, ¬ O l u → H l u = D l u
  /-- The closed arcs of the first system. -/
  mem_closedBall_left : ∀ l u, D l u ∈ Metric.closedBall x R ↔ C l u
  /-- The open arcs of the first system. -/
  mem_ball_left : ∀ l u, D l u ∈ Metric.ball x R ↔ O l u
  /-- The closed arcs of the second system. -/
  mem_closedBall_right : ∀ l u, H l u ∈ Metric.closedBall x R ↔ C l u
  /-- The open arcs of the second system. -/
  mem_ball_right : ∀ l u, H l u ∈ Metric.ball x R ↔ O l u

/-- The relation of differing only inside a disc is symmetric. -/
theorem CurvesChangedInDisc.symm {D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {C O : Fin n → ℝ → Prop}
    (h : CurvesChangedInDisc D H x R C O) : CurvesChangedInDisc H D x R C O :=
  ⟨fun l u hu => (h.eq_off l u hu).symm, h.mem_closedBall_right, h.mem_ball_right,
    h.mem_closedBall_left, h.mem_ball_left⟩

/-- A point of the open arcs is a point of the closed arcs. -/
theorem CurvesChangedInDisc.closed_of_open {D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {C O : Fin n → ℝ → Prop}
    (h : CurvesChangedInDisc D H x R C O) {l : Fin n} {u : ℝ} (hu : O l u) : C l u :=
  (h.mem_closedBall_left l u).1 (Metric.ball_subset_closedBall ((h.mem_ball_left l u).2 hu))

/-- If the parameters of a system of closed plane curves that are mapped into a closed round
disc, or into the open disc, are known inside some parameter boxes on the circles (there they
form closed intervals, resp. the open intervals with the same end points), and every point of
the circles outside the boxes is mapped outside the closed disc, then the disc meets the curves
exactly in the arcs over these intervals. -/
theorem curvesMeetDisc_of_boxes {ι : Type*} {Q : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : ∀ j, Function.Periodic (Q j) (2 * Real.pi)) (x₀ : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) (i : ι → Fin n) (lo hi a b : ι → ℝ)
    (hsub : ∀ l, Icc (a l) (b l) ⊆ Icc (lo l) (hi l))
    (hbox : ∀ l, ∀ τ ∈ Icc (lo l) (hi l),
      (dist (Q (i l) τ) x₀ ≤ r ↔ τ ∈ Icc (a l) (b l)) ∧
        (dist (Q (i l) τ) x₀ < r ↔ τ ∈ Ioo (a l) (b l)))
    (hout : ∀ j u, (∀ l, ¬ OnArc (i l) (lo l) (hi l) j u) → r < dist (Q j u) x₀) :
    (∀ j u, Q j u ∈ Metric.closedBall x₀ r ↔ ∃ l, OnArc (i l) (a l) (b l) j u) ∧
      ∀ j u, Q j u ∈ Metric.ball x₀ r ↔ ∃ l, InArc (i l) (a l) (b l) j u := by
  have hper' : ∀ (j : Fin n) (u : ℝ) (k : ℤ), Q j (u + k * (2 * Real.pi)) = Q j u :=
    fun j u k => (hper j).int_mul k u
  constructor
  · intro j u
    rw [Metric.mem_closedBall]
    constructor
    · intro h
      by_contra hno
      have hall : ∀ l, ¬ OnArc (i l) (lo l) (hi l) j u := by
        intro l hl
        obtain ⟨rfl, k, hk⟩ := hl
        have h' : dist (Q (i l) (u + k * (2 * Real.pi))) x₀ ≤ r := by rwa [hper']
        exact hno ⟨l, rfl, k, ((hbox l _ hk).1).1 h'⟩
      exact absurd (hout j u hall) (not_lt.2 h)
    · rintro ⟨l, rfl, k, hk⟩
      rw [← hper' (i l) u k]
      exact ((hbox l _ (hsub l hk)).1).2 hk
  · intro j u
    rw [Metric.mem_ball]
    constructor
    · intro h
      by_contra hno
      have hall : ∀ l, ¬ OnArc (i l) (lo l) (hi l) j u := by
        intro l hl
        obtain ⟨rfl, k, hk⟩ := hl
        have h' : dist (Q (i l) (u + k * (2 * Real.pi))) x₀ < r := by rwa [hper']
        exact hno ⟨l, rfl, k, ((hbox l _ hk).2).1 h'⟩
      exact absurd (hout j u hall) (not_lt.2 h.le)
    · rintro ⟨l, rfl, k, hk⟩
      rw [← hper' (i l) u k]
      exact ((hbox l _ (hsub l (Ioo_subset_Icc_self hk))).2).2 hk

/-! ### The hybrid of two times -/

/-- The hybrid of the systems of curves of the family `c` at the times `s` and `t`, made with the
function `χ` of the plane at the time `e`: the `l`-th curve is read, at the parameter `τ`, at the
time `s + (t - s) * χ (c e l τ)`; it is the curve of the time `t` where `χ = 1` and the curve of
the time `s` where `χ = 0`. -/
def hybridCurves (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (s t : ℝ) : Fin n → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun l τ => c (s + (t - s) * χ (c e l τ)) l τ

/-- The vertical projection of the horizontal lift of a vector of the plane is the vector. -/
private theorem vertProj_horizLift_eq (v : EuclideanSpace ℝ (Fin 2)) :
    vertProj (Reidemeister.Smooth.horizLift v) = v := by
  ext i
  fin_cases i <;> simp [vertProj, Reidemeister.Smooth.horizLift]

section Hybrid

variable {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ}
  {χ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- The hybrid of a time with itself is the system of this time. -/
theorem hybridCurves_self (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (s : ℝ) : hybridCurves c e χ s s = c s := by
  funext l τ
  simp [hybridCurves]

/-- Where `χ = 1` the hybrid is the curve of the second time. -/
theorem hybridCurves_of_eq_one {l : Fin n} {τ : ℝ} (h : χ (c e l τ) = 1) (s t : ℝ) :
    hybridCurves c e χ s t l τ = c t l τ := by
  simp [hybridCurves, h]

/-- Where `χ = 0` the hybrid is the curve of the first time. -/
theorem hybridCurves_of_eq_zero {l : Fin n} {τ : ℝ} (h : χ (c e l τ) = 0) (s t : ℝ) :
    hybridCurves c e χ s t l τ = c s l τ := by
  simp [hybridCurves, h]

/-- The hybrid is the vertical projection of the frozen family of the curves lifted to the
horizontal plane of space. -/
theorem hybridCurves_eq_freeze (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (s t : ℝ) (l : Fin n) (τ : ℝ) :
    hybridCurves c e χ s t l τ = vertProj (freeze
      (fun u l τ => Reidemeister.Smooth.horizLift (c u l τ)) e χ l ((s, t, 0), τ)) := by
  simp [hybridCurves, freeze, vertProj_horizLift_eq]

/-- The curves of the hybrid of a smooth family are smooth. -/
theorem contDiff_hybridCurves (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hχ : ContDiff ℝ ∞ χ) (s t : ℝ) (l : Fin n) : ContDiff ℝ ∞ (hybridCurves c e χ s t l) := by
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => χ (c e l τ) :=
    hχ.comp ((hc l).comp (contDiff_const.prodMk contDiff_id))
  exact (hc l).comp ((contDiff_const.add (contDiff_const.mul h1)).prodMk contDiff_id)

/-- The curves of the hybrid of a family of closed curves are closed. -/
theorem periodic_hybridCurves (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi))
    (s t : ℝ) (l : Fin n) : Function.Periodic (hybridCurves c e χ s t l) (2 * Real.pi) := by
  intro τ
  simp only [hybridCurves]
  rw [hper e l τ, hper _ l τ]

/-- **The hybrid of two times close to `e` is close to the system of the time `e`.**  For a
jointly smooth family of systems of closed plane curves, a smooth function `χ` and `ε > 0`, the
hybrid of two times close enough to `e` is `ε`-close to the system of the time `e`, together
with its velocities. -/
theorem exists_pos_forall_hybridCurves_close
    (hc : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 l p.2)
    (hper : ∀ u l, Function.Periodic (c u l) (2 * Real.pi)) (hχ : ContDiff ℝ ∞ χ) (e : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t, |s - e| < δ → |t - e| < δ → ∀ l τ,
      dist (hybridCurves c e χ s t l τ) (c e l τ) < ε ∧
        dist (deriv (hybridCurves c e χ s t l) τ) (deriv (c e l) τ) < ε := by
  set F : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u l τ => Reidemeister.Smooth.horizLift (c u l τ) with hF
  have hFs : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    Reidemeister.Smooth.horizLift.contDiff.comp (hc i)
  have hFp : ∀ u i, Function.Periodic (F u i) (2 * Real.pi) := fun u i τ => by
    simp only [hF]
    rw [hper u i τ]
  have hvF : ∀ u l τ, vertProj (F u l τ) = c u l τ := fun u l τ =>
    vertProj_horizLift_eq _
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_freeze_close (F := F) hFs hFp hχ e 0 hε)
  refine ⟨δ, hδ, fun s t hs ht l τ => ?_⟩
  have hmem : dist ((s, t, 0) : ℝ × ℝ × ℝ) (e, e, 0) < δ := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_self]
    exact max_lt hs (max_lt ht hδ)
  have h1 := hball hmem l τ
  have e1 : (fun x => vertProj (freeze F e χ l ((s, t, 0), x))) = hybridCurves c e χ s t l :=
    funext fun x => (hybridCurves_eq_freeze c e χ s t l x).symm
  have e2 : (fun x => vertProj (F e l x)) = c e l := funext fun x => hvF e l x
  rw [e1, e2] at h1
  rw [← hybridCurves_eq_freeze, hvF] at h1
  exact h1

end Hybrid

/-! ### The three events at a point -/

/-- The family `c` of systems of closed plane curves has, at the time `e`, a nondegenerate cusp
at the parameter `t₀` of the `i`-th curve, and no other point of the circles has the image of
the cusp. -/
structure IsLocalCusp (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i : Fin n)
    (t₀ : ℝ) : Prop where
  /-- The velocity vanishes at the cusp. -/
  deriv_eq_zero : deriv (c e i) t₀ = 0
  /-- The time derivative of the velocity and the acceleration are independent at the cusp. -/
  planeDet_time : planeDet (deriv (fun u => deriv (c u i) t₀) e) (iteratedDeriv 2 (c e i) t₀) ≠ 0
  /-- The acceleration and the third derivative are independent at the cusp. -/
  planeDet_cusp : planeDet (iteratedDeriv 2 (c e i) t₀) (iteratedDeriv 3 (c e i) t₀) ≠ 0
  /-- Only the cusp has the image of the cusp. -/
  sameParam_of_eq : ∀ l t, c e l t = c e i t₀ → SameParam i l t₀ t

/-- The family `c` of systems of closed plane curves has, at the time `e`, a nondegenerate
tangency between the branches through the parameter `s` of the `i`-th curve and the parameter
`t` of the `j`-th curve, and no third branch passes through the point of tangency. -/
structure IsLocalTangency (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i j : Fin n)
    (s t : ℝ) : Prop where
  /-- The two parameter points are different. -/
  not_sameParam : ¬ SameParam i j s t
  /-- The two branches meet. -/
  eq : c e i s = c e j t
  /-- The two branches are tangent. -/
  planeDet_eq_zero : planeDet (deriv (c e i) s) (deriv (c e j) t) = 0
  /-- The tangency is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
    (c x.1 i x.2.1 - c x.1 j x.2.2, planeDet (deriv (c x.1 i) x.2.1) (deriv (c x.1 j) x.2.2)))
    (e, s, t))
  /-- The first branch is immersed. -/
  deriv_ne_zero_left : deriv (c e i) s ≠ 0
  /-- The second branch is immersed. -/
  deriv_ne_zero_right : deriv (c e j) t ≠ 0
  /-- Only the two branches pass through the point of tangency. -/
  sameParam_of_eq : ∀ l r, c e l r = c e i s → SameParam i l s r ∨ SameParam j l t r

/-- The family `c` of systems of closed plane curves has, at the time `e`, a nondegenerate triple
point, where the branches through the parameters `s`, `t`, `r` of the curves `i`, `j`, `k`
meet, pairwise transversally, and no fourth branch passes through it. -/
structure IsLocalTriple (c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (e : ℝ) (i j k : Fin n)
    (s t r : ℝ) : Prop where
  /-- The first and the second parameter point are different. -/
  not_sameParam₁₂ : ¬ SameParam i j s t
  /-- The first and the third parameter point are different. -/
  not_sameParam₁₃ : ¬ SameParam i k s r
  /-- The second and the third parameter point are different. -/
  not_sameParam₂₃ : ¬ SameParam j k t r
  /-- The first and the second branch meet. -/
  eq₁₂ : c e i s = c e j t
  /-- The second and the third branch meet. -/
  eq₂₃ : c e j t = c e k r
  /-- The triple point is nondegenerate. -/
  injective_fderiv : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ × ℝ =>
    (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2)) (e, s, t, r))
  /-- The first and the second branch are transversal. -/
  planeDet_ne_zero₁₂ : planeDet (deriv (c e i) s) (deriv (c e j) t) ≠ 0
  /-- The first and the third branch are transversal. -/
  planeDet_ne_zero₁₃ : planeDet (deriv (c e i) s) (deriv (c e k) r) ≠ 0
  /-- The second and the third branch are transversal. -/
  planeDet_ne_zero₂₃ : planeDet (deriv (c e j) t) (deriv (c e k) r) ≠ 0
  /-- Only the three branches pass through the triple point. -/
  sameParam_of_eq : ∀ l q, c e l q = c e i s →
    SameParam i l s q ∨ SameParam j l t q ∨ SameParam k l r q

section Swap

variable {c : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {e : ℝ} {i j k : Fin n} {s t r : ℝ}

/-- A plane vector with a nonzero determinant with another vector is not zero. -/
theorem ne_zero_of_planeDet_ne_zero_left {v w : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet v w ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (by simp [planeDet])

/-- The first branch of a triple point is immersed. -/
theorem IsLocalTriple.deriv_ne_zero₁ (h : IsLocalTriple c e i j k s t r) :
    deriv (c e i) s ≠ 0 :=
  ne_zero_of_planeDet_ne_zero_left h.planeDet_ne_zero₁₂

/-- The second branch of a triple point is immersed. -/
theorem IsLocalTriple.deriv_ne_zero₂ (h : IsLocalTriple c e i j k s t r) :
    deriv (c e j) t ≠ 0 :=
  ne_zero_of_planeDet_ne_zero_left h.planeDet_ne_zero₂₃

/-- The third branch of a triple point is immersed. -/
theorem IsLocalTriple.deriv_ne_zero₃ (h : IsLocalTriple c e i j k s t r) :
    deriv (c e k) r ≠ 0 := by
  have h1 := h.planeDet_ne_zero₁₃
  rw [planeDet_swap] at h1
  exact ne_zero_of_planeDet_ne_zero_left (neg_ne_zero.1 h1)

/-- The first two branches of a nondegenerate triple point may be exchanged. -/
theorem IsLocalTriple.swap₁₂ (h : IsLocalTriple c e i j k s t r) :
    IsLocalTriple c e j i k t s r where
  not_sameParam₁₂ := fun h' => h.not_sameParam₁₂ h'.symm
  not_sameParam₁₃ := h.not_sameParam₂₃
  not_sameParam₂₃ := h.not_sameParam₁₃
  eq₁₂ := h.eq₁₂.symm
  eq₂₃ := h.eq₁₂.trans h.eq₂₃
  injective_fderiv := by
    have h1 : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c x.1 j x.2.1 - c x.1 i x.2.2.1, c x.1 i x.2.2.1 - c x.1 k x.2.2.2)) =
        fun x => pairNegAdd ((fun x : ℝ × ℝ × ℝ × ℝ =>
          (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2))
            (tripleSwapMid x)) := by
      funext x
      exact Prod.ext (neg_sub _ _).symm (sub_add_sub_cancel _ _ _).symm
    rw [h1]
    exact injective_fderiv_equiv_comp pairNegAdd tripleSwapMid (y := (e, t, s, r))
      h.injective_fderiv
  planeDet_ne_zero₁₂ := by
    rw [planeDet_swap]
    exact neg_ne_zero.2 h.planeDet_ne_zero₁₂
  planeDet_ne_zero₁₃ := h.planeDet_ne_zero₂₃
  planeDet_ne_zero₂₃ := h.planeDet_ne_zero₁₃
  sameParam_of_eq := fun l q hq => by
    rcases h.sameParam_of_eq l q (hq.trans h.eq₁₂.symm) with h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')

/-- The last two branches of a nondegenerate triple point may be exchanged. -/
theorem IsLocalTriple.swap₂₃ (h : IsLocalTriple c e i j k s t r) :
    IsLocalTriple c e i k j s r t where
  not_sameParam₁₂ := h.not_sameParam₁₃
  not_sameParam₁₃ := h.not_sameParam₁₂
  not_sameParam₂₃ := fun h' => h.not_sameParam₂₃ h'.symm
  eq₁₂ := h.eq₁₂.trans h.eq₂₃
  eq₂₃ := h.eq₂₃.symm
  injective_fderiv := by
    have h1 : (fun x : ℝ × ℝ × ℝ × ℝ =>
        (c x.1 i x.2.1 - c x.1 k x.2.2.1, c x.1 k x.2.2.1 - c x.1 j x.2.2.2)) =
        fun x => pairAddNeg ((fun x : ℝ × ℝ × ℝ × ℝ =>
          (c x.1 i x.2.1 - c x.1 j x.2.2.1, c x.1 j x.2.2.1 - c x.1 k x.2.2.2))
            (tripleSwapLast x)) := by
      funext x
      exact Prod.ext (sub_add_sub_cancel _ _ _).symm (neg_sub _ _).symm
    rw [h1]
    exact injective_fderiv_equiv_comp pairAddNeg tripleSwapLast (y := (e, s, r, t))
      h.injective_fderiv
  planeDet_ne_zero₁₂ := h.planeDet_ne_zero₁₃
  planeDet_ne_zero₁₃ := h.planeDet_ne_zero₁₂
  planeDet_ne_zero₂₃ := by
    rw [planeDet_swap]
    exact neg_ne_zero.2 h.planeDet_ne_zero₂₃
  sameParam_of_eq := fun l q hq => by
    rcases h.sameParam_of_eq l q hq with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')

end Swap

/-! ### The arcs in the disc -/

/-- The arc `[a, b]` of the `i`-th curve of the system `D` has no double point, and the same arc
of the system `H` has exactly one, passed at the parameters `z.1 < z.2` of the open arc. -/
structure IsKinkPair (D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (a b : ℝ)
    (z : ℝ × ℝ) : Prop where
  /-- The arc of the first system has no double point. -/
  injOn : InjOn (D i) (Icc a b)
  /-- The first parameter of the double point lies in the open arc. -/
  mem₁ : z.1 ∈ Ioo a b
  /-- The second parameter of the double point lies in the open arc. -/
  mem₂ : z.2 ∈ Ioo a b
  /-- The two parameters of the double point are in increasing order. -/
  lt : z.1 < z.2
  /-- The arc of the second system has exactly one double point. -/
  eq_iff : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → (H i u = H i v ↔ u = z.1 ∧ v = z.2)

/-- The arcs `[a, b]` of the `i`-th curve and `[a', b']` of the `j`-th curve have no double
points in either system; in the system `D` they are disjoint, and in the system `H` they meet in
exactly two points, with the different pairs of parameters `z₁` and `z₂` in the open arcs, where
they cross in opposite senses. -/
structure IsBigonPair (D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (i j : Fin n)
    (a b a' b' : ℝ) (z₁ z₂ : ℝ × ℝ) : Prop where
  /-- The first arc of the first system has no double point. -/
  injOn_left₁ : InjOn (D i) (Icc a b)
  /-- The second arc of the first system has no double point. -/
  injOn_left₂ : InjOn (D j) (Icc a' b')
  /-- The first arc of the second system has no double point. -/
  injOn_right₁ : InjOn (H i) (Icc a b)
  /-- The second arc of the second system has no double point. -/
  injOn_right₂ : InjOn (H j) (Icc a' b')
  /-- The arcs of the first system are disjoint. -/
  ne : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b', D i u ≠ D j v
  /-- The first common point lies on the open arcs. -/
  mem₁ : z₁.1 ∈ Ioo a b ∧ z₁.2 ∈ Ioo a' b'
  /-- The second common point lies on the open arcs. -/
  mem₂ : z₂.1 ∈ Ioo a b ∧ z₂.2 ∈ Ioo a' b'
  /-- The two common points are different. -/
  ne_pair : z₁ ≠ z₂
  /-- The arcs of the second system meet exactly at the two points. -/
  eq_iff : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b', H i u = H j v ↔ (u, v) = z₁ ∨ (u, v) = z₂
  /-- The two crossings have opposite senses. -/
  planeDet_mul_neg : planeDet (deriv (H i) z₁.1) (deriv (H j) z₁.2) *
    planeDet (deriv (H i) z₂.1) (deriv (H j) z₂.2) < 0

/-- The two arcs of a bigon may be exchanged. -/
theorem IsBigonPair.swap {D H : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i j : Fin n}
    {a b a' b' : ℝ} {z₁ z₂ : ℝ × ℝ} (h : IsBigonPair D H i j a b a' b' z₁ z₂) :
    IsBigonPair D H j i a' b' a b z₁.swap z₂.swap where
  injOn_left₁ := h.injOn_left₂
  injOn_left₂ := h.injOn_left₁
  injOn_right₁ := h.injOn_right₂
  injOn_right₂ := h.injOn_right₁
  ne := fun u hu v hv heq => h.ne v hv u hu heq.symm
  mem₁ := ⟨h.mem₁.2, h.mem₁.1⟩
  mem₂ := ⟨h.mem₂.2, h.mem₂.1⟩
  ne_pair := fun heq => h.ne_pair (Prod.swap_injective heq)
  eq_iff := fun u hu v hv => by
    rw [eq_comm, h.eq_iff v hv u hu]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (by rw [← h1]; rfl)
      · exact Or.inr (by rw [← h1]; rfl)
    · rintro (h1 | h1)
      · exact Or.inl (Prod.swap_injective (by rw [← h1]; rfl))
      · exact Or.inr (Prod.swap_injective (by rw [← h1]; rfl))
  planeDet_mul_neg := by
    have h1 := h.planeDet_mul_neg
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [planeDet_swap (deriv (H i) z₁.1), planeDet_swap (deriv (H i) z₂.1)]
    linarith

/-- The arcs `[a, b]`, `[a', b']`, `[a'', b'']` of the curves `i`, `j`, `k` of the system `D`
have no double points and meet pairwise in exactly one point, with pairs of parameters `x`
(first and second arc), `y` (first and third) and `z` (second and third), in the open arcs. -/
structure IsTriangleArcs (D : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (i j k : Fin n)
    (a b a' b' a'' b'' : ℝ) (x y z : ℝ × ℝ) : Prop where
  /-- The first arc has no double point. -/
  injOn₁ : InjOn (D i) (Icc a b)
  /-- The second arc has no double point. -/
  injOn₂ : InjOn (D j) (Icc a' b')
  /-- The third arc has no double point. -/
  injOn₃ : InjOn (D k) (Icc a'' b'')
  /-- The common point of the first and the second arc lies on the open arcs. -/
  mem₁₂ : x.1 ∈ Ioo a b ∧ x.2 ∈ Ioo a' b'
  /-- The common point of the first and the third arc lies on the open arcs. -/
  mem₁₃ : y.1 ∈ Ioo a b ∧ y.2 ∈ Ioo a'' b''
  /-- The common point of the second and the third arc lies on the open arcs. -/
  mem₂₃ : z.1 ∈ Ioo a' b' ∧ z.2 ∈ Ioo a'' b''
  /-- The first and the second arc meet exactly once. -/
  eq_iff₁₂ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a' b', D i u = D j v ↔ (u, v) = x
  /-- The first and the third arc meet exactly once. -/
  eq_iff₁₃ : ∀ u ∈ Icc a b, ∀ v ∈ Icc a'' b'', D i u = D k v ↔ (u, v) = y
  /-- The second and the third arc meet exactly once. -/
  eq_iff₂₃ : ∀ u ∈ Icc a' b', ∀ v ∈ Icc a'' b'', D j u = D k v ↔ (u, v) = z

end Diagram
