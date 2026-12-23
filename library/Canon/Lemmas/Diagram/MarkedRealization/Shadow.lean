/-
Marked shadows and the coordinates at the vertices.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Diagram.MarkedRealization.VertexChart

/-!
# Marked shadows in one fibre chart at each vertex

Let `D` be a marked diagram on the surface `F`, and let the curves `c i` of the oriented
three-manifold `M` over `F` lie over the curves of `D`.  At a vertex of `D` the two points of
the curves `c i` over it have two heights in every fibre chart about the vertex, and the marked
corner gives two directions in the base chart; the sign of the determinant of the directions
times the difference of the heights does not depend on the fibre chart.  It is positive exactly
if coordinates of `M` as in the definition of a framed link of `D` exist at the vertex.

## Main results

* `Diagram.MarkedDiagram.exists_vertexChart`: if the sign is positive in one fibre chart, the
  coordinates at the vertex exist.
* `Diagram.MarkedDiagram.planeDet_mul_chartHeight_sub_pos_of_vertexChart`: if the coordinates at
  the vertex exist, the sign is positive in every fibre chart.
* `Diagram.MarkedDiagram.IsMarkedShadow.planeDet_mul_chartHeight_sub_pos`: the sign is positive
  at every vertex of a marked shadow of embedded curves.
* `Diagram.MarkedDiagram.isMarkedShadow_of_forall_exists_chart`: a diagram is a marked shadow
  of the curves as soon as the sign is positive in one fibre chart at every vertex.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

open Skein.Fibred

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {c : Fin n → ℝ → M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
  {i j : Fin n} {s t : ℝ}

/-- **Coordinates at a vertex.**  Let the curves `c k` of `M` lie over the curves of the marked
diagram `D`, and at a vertex of `D` let the determinant of the marked directions, in the base
chart of a fibre chart about the vertex, have the sign of the difference of the heights of the
two points over the vertex.  Then there are coordinates of `M` about the fibre over the vertex
as in the definition of a framed link of `D`: vertical lines go into fibres, orientation is
preserved along the third axis, and the half-branches which bound the marked corner are the
lines `(τ, 0, 1)` and `(0, τ, 0)`. -/
theorem exists_vertexChart (D : MarkedDiagram J F n) (hc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c k))
    (hint : ∀ k u, I.IsInteriorPoint (c k u)) (hpc : ∀ k u, p (c k u) = D k u)
    (hfc : IsFibreChart o p e ψ) (h : D i s = D j t) (hsrc : D i s ∈ e.source)
    (hpos : 0 < planeDet (D.markedDir e i s) (D.markedDir e j t) *
      (chartHeight ψ (c i s) - chartHeight ψ (c j t))) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ ∧
      (∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0])) ∧
      (∀ z, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z]) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), Ψ !₂[τ, 0, 1] = c i (s + D.aheadSign i s * τ) ∧
        Ψ !₂[0, τ, 0] = c j (t + D.aheadSign j t * τ) := by
  have hbranch : ∀ (k : Fin n) (u : ℝ),
      ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun τ : ℝ => c k (u + D.aheadSign k u * τ)) := fun k u =>
    (hc k).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hdir : ∀ (k : Fin n) (u : ℝ),
      deriv (fun τ => e (p (c k (u + D.aheadSign k u * τ)))) 0 = D.markedDir e k u := fun k u => by
    simp only [hpc]
    exact D.deriv_chart_aheadSign e k u
  have hri : c i s ∈ range ψ := hfc.mem_range _ (hint i s) (by rw [hpc]; exact hsrc)
  have hrj : c j t ∈ range ψ := hfc.mem_range _ (hint j t) (by rw [hpc, ← h]; exact hsrc)
  refine hfc.exists_vertexChart (hbranch i s) (hbranch j t) (by simpa using hri)
    (by simpa using hrj) (by simp only [hpc, mul_zero, add_zero, h]) ?_
  rw [hdir, hdir]
  simpa using hpos

/-- If there are coordinates of `M` about the fibre over a vertex of the marked diagram `D` as in
the definition of a framed link of `D`, for the curves `c k` over the curves of `D`, then in
every fibre chart about the vertex the determinant of the marked directions has the sign of the
difference of the heights of the two points over the vertex. -/
theorem planeDet_mul_chartHeight_sub_pos_of_vertexChart (D : MarkedDiagram J F n)
    (hpc : ∀ k u, p (c k u) = D k u) {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hΨ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ Ψ)
    (hfib : ∀ q, p (Ψ q) = p (Ψ !₂[q 0, q 1, 0]))
    (hpres : ∀ z ∈ Icc (0 : ℝ) 1, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[0, 0, z])
    (hev : ∀ᶠ τ in 𝓝 (0 : ℝ), Ψ !₂[τ, 0, 1] = c i (s + D.aheadSign i s * τ) ∧
      Ψ !₂[0, τ, 0] = c j (t + D.aheadSign j t * τ))
    (hfc : IsFibreChart o p e ψ) (hsrc : D j t ∈ e.source) :
    0 < planeDet (D.markedDir e i s) (D.markedDir e j t) *
      (chartHeight ψ (c i s) - chartHeight ψ (c j t)) := by
  have h0 := hev.self_of_nhds
  simp only [mul_zero, add_zero] at h0
  have hsrc' : p (Ψ !₂[0, 0, 0]) ∈ e.source := by
    rw [h0.2, hpc]
    exact hsrc
  have key := hfc.planeDet_mul_chartHeight_sub_pos_of_fibred hΨ hfib hpres hsrc'
  have e1 : deriv (fun x : ℝ => e (p (Ψ !₂[x, 0, 1]))) 0 = D.markedDir e i s := by
    rw [← D.deriv_chart_aheadSign e i s]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with τ hτ
    rw [hτ.1, hpc]
  have e2 : deriv (fun y : ℝ => e (p (Ψ !₂[0, y, 0]))) 0 = D.markedDir e j t := by
    rw [← D.deriv_chart_aheadSign e j t]
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with τ hτ
    rw [hτ.2, hpc]
  rw [e1, e2, h0.1, h0.2] at key
  exact key

/-- At a vertex of a marked shadow of embedded curves in the interior of `M`, in every fibre
chart about the vertex, the determinant of the marked directions has the sign of the difference
of the heights of the two points over the vertex. -/
theorem IsMarkedShadow.planeDet_mul_chartHeight_sub_pos (hsh : D.IsMarkedShadow o p c)
    (hint : ∀ k u, I.IsInteriorPoint (c k u))
    (hinj : ∀ k l u v, c k u = c l v → SameParam k l u v)
    (hfc : IsFibreChart o p e ψ) (h : D i s = D j t) (hne : ¬ SameParam i j s t)
    (hsrc : D i s ∈ e.source) :
    0 < planeDet (D.markedDir e i s) (D.markedDir e j t) *
      (chartHeight ψ (c i s) - chartHeight ψ (c j t)) := by
  have hri : c i s ∈ range ψ := hfc.mem_range _ (hint i s) (by rw [hsh.1]; exact hsrc)
  have hrj : c j t ∈ range ψ := hfc.mem_range _ (hint j t) (by rw [hsh.1, ← h]; exact hsrc)
  have hneq : chartHeight ψ (c i s) ≠ chartHeight ψ (c j t) := by
    intro heq
    rw [hfc.chartHeight_eq hri, hfc.chartHeight_eq hrj] at heq
    have hshadow : Reidemeister.shadowL (fibreInv ψ (c i s)) =
        Reidemeister.shadowL (fibreInv ψ (c j t)) := by
      rw [← hfc.chart_proj_fibreInv hri, ← hfc.chart_proj_fibreInv hrj, hsh.1, hsh.1, h]
    have hinv : fibreInv ψ (c i s) = fibreInv ψ (c j t) := by
      rw [← planeLift_add_heightLift (fibreInv ψ (c i s)),
        ← planeLift_add_heightLift (fibreInv ψ (c j t)), heq]
      exact congrArg (fun v => planeLift v + heightLift (fibreInv ψ (c j t) 2)) hshadow
    apply hne
    apply hinj
    rw [← hfc.apply_fibreInv hri, ← hfc.apply_fibreInv hrj, hinv]
  rcases lt_or_gt_of_ne hneq with hlt | hlt
  · have hover := hsh.2 e ψ hfc j i t s h.symm (fun hh => hne hh.symm) (h ▸ hsrc) hlt
    unfold OverIn at hover
    rw [planeDet_swap] at hover
    exact mul_pos_of_neg_of_neg (by linarith) (sub_neg.2 hlt)
  · exact mul_pos (hsh.2 e ψ hfc i j s t h hne hsrc hlt) (sub_pos.2 hlt)

/-- **Marked shadows in one chart.**  Let the smooth curves `c k` in the interior of `M` lie
over the curves of the marked diagram `D`, and at every vertex of `D` let there be a fibre chart
about the vertex in which the determinant of the marked directions has the sign of the
difference of the heights of the two points over the vertex.  Then `D` is a marked shadow of the
curves `c k`. -/
theorem isMarkedShadow_of_forall_exists_chart (hc : ∀ k, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c k))
    (hint : ∀ k u, I.IsInteriorPoint (c k u)) (hpc : ∀ k u, p (c k u) = D k u)
    (hvert : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      ∃ e ψ, IsFibreChart o p e ψ ∧ D i s ∈ e.source ∧
        0 < planeDet (D.markedDir e i s) (D.markedDir e j t) *
          (chartHeight ψ (c i s) - chartHeight ψ (c j t))) :
    D.IsMarkedShadow o p c := by
  refine ⟨hpc, fun e' ψ' hψ' i j s t hst hne hsrc hlt => ?_⟩
  obtain ⟨e, ψ, hfc, hsrc0, hpos⟩ := hvert i j s t hst hne
  obtain ⟨Ψ, hΨ, hfib, hpres, hev⟩ := D.exists_vertexChart hc hint hpc hfc hst hsrc0 hpos
  have key := D.planeDet_mul_chartHeight_sub_pos_of_vertexChart hpc hΨ hfib
    (fun z _ => hpres z) hev hψ' (hst ▸ hsrc)
  exact (pos_iff_pos_of_mul_pos key).2 (sub_pos.2 hlt)

end MarkedDiagram

end Diagram
