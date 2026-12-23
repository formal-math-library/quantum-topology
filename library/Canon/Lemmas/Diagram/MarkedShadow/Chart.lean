/-
Marked diagrams read in the base charts of fibre charts.
-/
import Canon.Diagram.MarkedMoves
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Lemmas.Skein.Fibred.ChartFacts

/-!
# Marked diagrams in the base charts of fibre charts

Let `p : M → F` be a smooth map with a smooth section from a three-manifold to a surface `F`
modelled on an arbitrary model `J`, for instance the projection of an `I`-bundle with its zero
section.  The base chart `e` of a fibre chart of `p` is then a system of smooth local coordinates
of `F` with values in the whole plane, so it is a disc chart in the sense of the moves of marked
diagrams.  A marked diagram on `F` read in such a chart is a family of smooth plane curves with
nowhere vanishing velocity and transversal double points.

## Main results

* `Skein.Fibred.IsFibreChart.contMDiffOn_chart`, `Skein.Fibred.IsFibreChart.isDiscChart`: the
  base chart of a fibre chart is smooth, and a disc chart.
* `Diagram.MarkedDiagram.deriv_chart_comp_eq`: the velocity of a curve read in smooth local
  coordinates.
* `Diagram.MarkedDiagram.contDiffAt_chart`, `Diagram.MarkedDiagram.deriv_chart_ne_zero`,
  `Diagram.MarkedDiagram.linearIndependent_deriv_chart`: a marked diagram read in smooth local
  coordinates.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {p : M → F} {s : F → M} {o : Manifold.Orientation I M}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- The base chart of a fibre chart of a smooth map with a smooth section, both preserving
interior points, is smooth on its domain, whatever the model of the surface: it is the vertical
projection of the fibre chart read along the section. -/
theorem IsFibreChart.contMDiffOn_chart (h : IsFibreChart o p e ψ) (hps : IsSectioned I J p s) :
    ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source := by
  have hr : ∀ y ∈ e.source, s y ∈ range ψ := fun y hy =>
    h.mem_range (s y) (hps.isInteriorPoint_section (h.isInteriorPoint_of_mem_source hps hy))
      (by rw [hps.proj_section]; exact hy)
  have h1 : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      (fun y => Reidemeister.shadowL (fibreInv ψ (s y))) e.source := by
    intro y hy
    have h2 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => fibreInv ψ (s y)) y :=
      (h.contMDiffAt_fibreInv (hr y hy)).comp y hps.contMDiff_section.contMDiffAt
    exact (Reidemeister.shadowL.contDiff.contMDiff.contMDiffAt.comp y h2).contMDiffWithinAt
  refine h1.congr fun y hy => ?_
  rw [← h.chart_proj_fibreInv (hr y hy), hps.proj_section]

/-- The base chart of a fibre chart of a smooth map with a smooth section is a disc chart of the
surface: it and its inverse are smooth, and its image is the whole plane. -/
theorem IsFibreChart.isDiscChart (h : IsFibreChart o p e ψ) (hps : IsSectioned I J p s) :
    Diagram.MarkedDiagram.IsDiscChart J e :=
  ⟨h.contMDiffOn_chart hps, (h.contMDiff_symm hps.contMDiff_proj).contMDiffOn,
    by rw [h.target_eq]; exact subset_univ _⟩

end Skein.Fibred

namespace Diagram.MarkedDiagram

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {n : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- A component of a marked diagram read in smooth local coordinates is a smooth plane curve. -/
theorem contDiffAt_chart (D : MarkedDiagram J F n)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source) (i : Fin n) {s : ℝ}
    (hs : D i s ∈ e.source) : ContDiffAt ℝ ∞ (fun u => e (D i u)) s := by
  have h1 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e (D i s) :=
    he.contMDiffAt (e.open_source.mem_nhds hs)
  exact contMDiffAt_iff_contDiffAt.1 (h1.comp s (D.contMDiff i).contMDiffAt)

/-- The differential of a system of smooth local coordinates is injective. -/
theorem injective_mfderiv_chart
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) {y : F}
    (hy : y ∈ e.source) :
    Function.Injective (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y) := by
  have h1 : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :=
    (he.contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y) :=
    (he'.contMDiffAt (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)
  have h3 : mfderiv J J (e.symm ∘ e) y =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y)).comp
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y) := mfderiv_comp y h2 h1
  have h4 : mfderiv J J (e.symm ∘ e) y = ContinuousLinearMap.id ℝ (TangentSpace J y) := by
    have h5 : (e.symm ∘ e) =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_source.mem_nhds hy] with z hz using e.left_inv hz
    rw [h5.mfderiv_eq, mfderiv_id]
  intro v w hvw
  have h6 : ∀ u : TangentSpace J y, (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J e.symm (e y))
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y u) = u := fun u => by
    have h7 := DFunLike.congr_fun (h3.symm.trans h4) u
    exact h7
  rw [← h6 v, ← h6 w, hvw]

/-- The velocity of a curve on the surface read in smooth local coordinates is the image of its
velocity on the surface under the differential of the coordinates. -/
theorem deriv_chart_comp_eq (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    {γ : ℝ → F} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J γ s) (hs : γ s ∈ e.source) :
    deriv (fun u => e (γ u)) s =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (γ s) (mfderiv 𝓘(ℝ, ℝ) J γ s (1 : ℝ)) := by
  have h1 : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (γ s) :=
    (he.contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ γ) s =
      (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) J γ s) :=
    mfderiv_comp s h1 hγ
  have h4 : deriv (fun u => e (γ u)) s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (e ∘ γ) s (1 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := fun u => e (γ u)) (x := s)).symm
  rw [h4, h3]
  rfl

/-- The velocity of a component of a marked diagram read in smooth local coordinates is the image
of its velocity on the surface under the differential of the coordinates. -/
theorem deriv_chart_eq (D : MarkedDiagram J F n)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source) (i : Fin n) {s : ℝ}
    (hs : D i s ∈ e.source) :
    deriv (fun u => e (D i u)) s =
      mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e (D i s) (mfderiv 𝓘(ℝ, ℝ) J (D i) s (1 : ℝ)) :=
  deriv_chart_comp_eq he ((D.contMDiff i).mdifferentiableAt (by simp)) hs

/-- The velocity of a component of a marked diagram read in smooth local coordinates vanishes
nowhere. -/
theorem deriv_chart_ne_zero (D : MarkedDiagram J F n)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) (i : Fin n) {s : ℝ}
    (hs : D i s ∈ e.source) : deriv (fun u => e (D i u)) s ≠ 0 := by
  rw [D.deriv_chart_eq he i hs]
  intro h0
  have h1 : mfderiv 𝓘(ℝ, ℝ) J (D i) s (1 : ℝ) = 0 :=
    injective_mfderiv_chart he he' hs (h0.trans (map_zero _).symm)
  exact D.mfderiv_ne_zero' i s (ContinuousLinearMap.ext_ring (h1.trans rfl))

/-- At a vertex of a marked diagram the velocities of the two branches read in smooth local
coordinates are linearly independent. -/
theorem linearIndependent_deriv_chart (D : MarkedDiagram J F n)
    (he : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (he' : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target) {i j : Fin n}
    {s t : ℝ} (h : D i s = D j t) (hne : ¬ SameParam i j s t) (hs : D i s ∈ e.source) :
    LinearIndependent ℝ ![deriv (fun u => e (D i u)) s, deriv (fun u => e (D j u)) t] := by
  have ht : D j t ∈ e.source := h ▸ hs
  rw [D.deriv_chart_eq he i hs, D.deriv_chart_eq he j ht]
  have key : ∀ (y y' : F) (v w : E'), y = y' → y ∈ e.source → LinearIndependent ℝ ![v, w] →
      LinearIndependent ℝ
        ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
          (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y' : E' →L[ℝ] EuclideanSpace ℝ (Fin 2))
            w] := by
    rintro y _ v w rfl hy hvw
    have h1 := hvw.map' (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
        E' →L[ℝ] EuclideanSpace ℝ (Fin 2)).toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_mfderiv_chart he he' hy))
    have h2 : ![(mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y :
          E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) v,
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) w] =
        (mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e y : E' →L[ℝ] EuclideanSpace ℝ (Fin 2)) ∘
          ![v, w] := by
      ext k
      fin_cases k <;> rfl
    rw [h2]
    exact h1
  exact key _ _ _ _ h hs (D.transversal h hne)

end Diagram.MarkedDiagram
