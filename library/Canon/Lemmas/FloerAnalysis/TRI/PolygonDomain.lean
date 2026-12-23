/-
The domain of a polygon in the symmetric product and its alternating sums at the crossings.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerIdentity
import Canon.Lemmas.FloerAnalysis.TRI.MultiPeriodic
import Canon.Lemmas.FloerAnalysis.TRI.DomainLocallyConstant
import Canon.Lemmas.FloerAnalysis.CLS.Basic

/-!
# Domains of polygons

A polygon is a disc in the symmetric product whose boundary is cut into edges on the tori of
several families, with vertices on two tori.  Its windings about the divisors of the points off
the curves form a function constant on the regions.  At a crossing of two families twice its
alternating sum is a linear function of the vertices, with coefficients the numbers of their
entries at the crossing.

## Main results

* `FloerAnalysis.exists_polygonDomain`: the domain of a polygon.
* `FloerAnalysis.two_mul_alternating_polygonDomain`: its alternating sums.
-/

noncomputable section

namespace FloerAnalysis

open HeegaardFloer HeegaardFloer.DivisorLift Complex Metric Set Filter
open HeegaardFloer.CurveFamily
open scoped Topology Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ}

/-- The disc `u` is a polygon with vertices at the angles `t 0, …, t m`, with its `e`-th edge on
the torus of the family `f e` and every vertex also on a second torus. -/
structure IsPolygon (c : Fin n → Fin d → Circle → S)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (m : ℕ) (t : ℕ → ℝ)
    (f : ℕ → Fin n) : Prop where
  /-- The vertices are in order. -/
  mono : ∀ e < m, t e ≤ t (e + 1)
  /-- The edges go once around. -/
  closed : t m = t 0 + 2 * π
  /-- Every edge is on its torus. -/
  edge : ∀ e < m, ∀ s ∈ Icc (t e) (t (e + 1)),
    diskExtension u (Complex.exp (s * I)) ∈ torus (range ∘ c (f e))
  /-- The first end of every edge is also on a second torus. -/
  vertex : ∀ e < m, ∃ l, l ≠ f e ∧ diskExtension u (Complex.exp (t e * I)) ∈ torus (range ∘ c l)
  /-- The last end of every edge is also on a second torus. -/
  vertex' : ∀ e < m, ∃ l, l ≠ f e ∧
    diskExtension u (Complex.exp (t (e + 1) * I)) ∈ torus (range ∘ c l)

open Classical in
/-- The number of entries of an unordered tuple that are equal to a point. -/
def symCount (p : S) (s : SymmetricProductSpace S d) : ℤ :=
  entryCount p (SymmetricProductSpace.mk_surjective s).choose

omit [ChartedSpace ℂ S] in
/-- It is computed by any tuple of the class. -/
theorem symCount_mk (p : S) (P : Fin d → S) :
    symCount p (SymmetricProductSpace.mk P) = entryCount p P := by
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1
    (SymmetricProductSpace.mk_surjective (SymmetricProductSpace.mk P)).choose_spec
  rw [symCount]
  conv_rhs => rw [hσ, entryCount_comp_perm]

variable [RiemannSurface S] [Nonempty S] {c : Fin n → Fin d → Circle → S}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {m : ℕ} {t : ℕ → ℝ} {f : ℕ → Fin n}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The boundary of a polygon consists of tuples on the curves. -/
theorem IsPolygon.mem_familySet (h : IsPolygon c u m t f) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1)
    {P : Fin d → S} (hP : SymmetricProductSpace.mk P = diskExtension u z) (k : Fin d) :
    P k ∈ ⋃ l, familySet c l := by
  obtain ⟨e, he, s, hs, rfl⟩ := exists_mem_arc h.closed z (mem_sphere_zero_iff_norm.1 hz)
  obtain ⟨Q, hQ, hQq⟩ := h.edge e he s hs
  obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQq.trans hP.symm)
  exact mem_iUnion.2 ⟨f e, mem_iUnion.2 ⟨σ k, hQ (σ k)⟩⟩

omit [Nonempty S] in
/-- A polygon has a domain: its windings about the divisors of the points off the curves, a
function constant on the regions. -/
theorem exists_polygonDomain (h : IsPolygon c u m t f) :
    ∃ N : S → ℤ, ContinuousOn N (⋃ l, familySet c l)ᶜ ∧ ∀ x ∉ ⋃ l, familySet c l,
      HasDiscWinding SymmetricProductSpace.mk x (diskExtension u) (N x) := by
  classical
  have hq := SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)
  have hfib := fun P P' : Fin d → S => SymmetricProductSpace.mk_eq_mk_iff P P'
  have hu := MultiplicityUnique.continuousOn_diskExtension u
  have hoff : ∀ x ∉ ⋃ l, familySet c l, ∀ z ∈ sphere (0 : ℂ) 1, ∀ P,
      SymmetricProductSpace.mk P = diskExtension u z → ∀ k, P k ≠ x :=
    fun x hx z hz P hP k e => hx (e ▸ h.mem_familySet hz hP k)
  choose N hN using fun x hx => exists_hasDiscWinding hq hfib hu (hoff x hx)
  refine ⟨fun x => if hx : x ∈ ⋃ l, familySet c l then 0 else N x hx, fun x hx => ?_,
    fun x hx => ?_⟩
  · refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (dif_neg hx)
    filter_upwards [nhdsWithin_le_nhds ((hN x hx).eventually hq hfib hu (hoff x hx)),
      self_mem_nhdsWithin] with y hy hym
    rw [dif_neg hym]
    exact (hN y hym).unique hq.surjective hy.2
  · simp only [dif_neg hx]
    exact hN x hx

/-- Twice the alternating sum of the domain of a polygon over the pencil at a crossing is the
sum over the edges of the side of the edge times the change of the number of entries there. -/
theorem two_mul_alternating_polygonDomain (hc : ∀ l, IsCurveFamily (c l))
    (h : IsPolygon c u m t f) {N : S → ℤ}
    (hN : ∀ x ∉ ⋃ l, familySet c l,
      HasDiscWinding SymmetricProductSpace.mk x (diskExtension u) (N x))
    {i j : Fin n} {p : S} {κ : ℂ} {δ : ℝ} {Ψ : OpenPartialHomeomorph S ℂ}
    (hd : IsCrossingData c i j p κ δ Ψ) :
    2 * (N (pencilPoint p κ) - N (pencilPoint p (I * κ)) + N (pencilPoint p (-κ)) -
        N (pencilPoint p (-(I * κ)))) =
      ∑ e ∈ Finset.range m, crossSide i j (f e) *
        (symCount p (diskExtension u (Complex.exp (t (e + 1) * I))) -
          symCount p (diskExtension u (Complex.exp (t e * I)))) := by
  classical
  have hoff : ∀ x, pencilForm p κ x * pencilForm p (-κ) x *
      (pencilForm p (I * κ) x * pencilForm p (-(I * κ)) x) = 0 → x ∉ ⋃ l, familySet c l := by
    intro x hx0 hm
    obtain ⟨l, hl⟩ := mem_iUnion.1 hm
    obtain ⟨a, b, e, g⟩ := pencilForm_ne_zero_of_side hd.kappa_ne_zero hd.delta_pos hd.delta_le
      hd.kappa_small (hd.side l) hl
    exact mul_ne_zero (mul_ne_zero a b) (mul_ne_zero e g) hx0
  have hz : ∀ κ', pencilForm p κ' (pencilPoint p κ') = 0 := fun κ' =>
    (pencilForm_eq_zero_iff p κ').2 rfl
  have hlift : ∀ e < m, ∃ P : ℝ → Fin d → S, ContinuousOn P (Icc (t e) (t (e + 1))) ∧
      (∀ s ∈ Icc (t e) (t (e + 1)),
        SymmetricProductSpace.mk (P s) = diskExtension u (Complex.exp (s * I))) ∧
      ∀ s ∈ Icc (t e) (t (e + 1)), ∀ k, P s k ∈ familySet c (f e) := by
    intro e he
    obtain ⟨v, hvc, hvq⟩ := exists_isBoundaryLift (hc (f e)) (h.edge e he)
    exact ⟨fun s k => c (f e) k (Circle.exp (v k s)), continuousOn_pi.2 fun k =>
      (((hc (f e)).continuous k).comp Circle.exp.continuous).comp_continuousOn (hvc k), hvq,
      fun s _ k => mem_iUnion.2 ⟨k, Circle.exp (v k s), rfl⟩⟩
  choose! P hPc hPq hPC using hlift
  have hends : ∀ e < m, ∀ s ∈ Icc (t e) (t (e + 1)),
      (∃ l, l ≠ f e ∧ diskExtension u (Complex.exp (s * I)) ∈ torus (range ∘ c l)) →
      ∀ k, P e s k = p ∨ ¬ IsNear p δ (P e s k) := by
    intro e he s hs hl k
    obtain ⟨l, hle, Q, hQ, hQq⟩ := hl
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff Q (P e s)).1
      (hQq.trans (hPq e he s hs).symm)
    exact hd.eq_or_far l (f e) hle _
      ⟨by rw [hσ]; exact mem_iUnion.2 ⟨σ k, hQ (σ k)⟩, hPC e he s hs k⟩
  have key := corner_identity (u := u) hd.kappa_ne_zero hd.delta_pos hd.delta_le hd.kappa_small
    (hN _ (hoff _ (by rw [hz]; ring))) (hN _ (hoff _ (by rw [hz]; ring)))
    (hN _ (hoff _ (by rw [hz]; ring))) (hN _ (hoff _ (by rw [hz]; ring)))
    h.mono h.closed (fun e _ => hd.side (f e)) hPc hPq hPC fun e he k =>
      ⟨hends e he _ (left_mem_Icc.2 (h.mono e he)) (h.vertex e he) k,
        hends e he _ (right_mem_Icc.2 (h.mono e he)) (h.vertex' e he) k⟩
  rw [key]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := Finset.mem_range.1 he
  rw [← hPq e he' _ (left_mem_Icc.2 (h.mono e he')),
    ← hPq e he' _ (right_mem_Icc.2 (h.mono e he')), symCount_mk, symCount_mk]

end FloerAnalysis
