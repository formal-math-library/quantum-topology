/-
The coordinates of vectors of the contact planes in a frame.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic
import Canon.Lemmas.EmbeddedContact.Index.PlaneCoord
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold3.ReebVector

/-!
# Coordinates in frames of the contact planes

The contact planes with a compatible structure `J` are complex lines.  The quotient of two sections
of them along a map is a complex function, continuous or smooth if the sections are.

## Main results

* `EmbeddedContact.frameCoord_mul`: the coordinates in two frames differ by a complex factor.
* `EmbeddedContact.continuousWithinAt_frameCoord`, `contMDiffWithinAt_planeCoord`: the coordinates
  of continuous and smooth sections along a map are continuous and smooth.
-/

open Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {y : M}

theorem frameCoord_eq (ψ : (x : M) → TangentSpace (𝓡 3) x) (y : M)
    (v : EuclideanSpace ℝ (Fin 3)) :
    frameCoord α J ψ y v = planeCoord (E := EuclideanSpace ℝ (Fin 3))
      (Manifold.extDeriv (𝓡 3) α y) (J y) (ψ y) v :=
  (planeCoord_apply (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) (ψ y)
    v).symm

/-- The contact plane at a point. -/
theorem exists_isComplexPlane (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (y : M) :
    ∃ A R, (∀ v, α y (fun _ => v) = A v) ∧
      IsComplexPlane (E := EuclideanSpace ℝ (Fin 3)) A (Manifold.extDeriv (𝓡 3) α y) (J y) R := by
  obtain ⟨R, hR, -⟩ := Reeb.existsUnique_isReebVector hα y
  exact ⟨(ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
    (α y), R, fun _ => rfl, finrank_euclideanSpace_fin, hR.1, hR.2, hJ.2.2.1 y,
    fun v hv => (hJ.2.2.2 y v hv).1, fun v hv => (hJ.2.2.2 y v hv).2⟩

/-- The coordinates determine the vectors of the plane. -/
theorem frameCoord_ne_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0) {v : EuclideanSpace ℝ (Fin 3)}
    (hv : α y (fun _ => v) = 0) (hv0 : v ≠ 0) : frameCoord α J ψ y v ≠ 0 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  rw [frameCoord_eq]
  exact h.planeCoord_ne_zero ((hA _).symm.trans hψ.1) hψ.2 ((hA _).symm.trans hv) hv0

/-- The coordinates in two frames differ by a complex factor. -/
theorem frameCoord_mul (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hψ : α y (fun _ => ψ y) = 0 ∧ ψ y ≠ 0) (hψ' : α y (fun _ => ψ' y) = 0 ∧ ψ' y ≠ 0)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : α y (fun _ => v) = 0) :
    frameCoord α J ψ y v = frameCoord α J ψ y (ψ' y) * frameCoord α J ψ' y v := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  have h1 := frameCoord_eq (α := α) (J := J) ψ y (ψ' y)
  rw [frameCoord_eq, frameCoord_eq, h.planeCoord_mul ((hA _).symm.trans hψ.1) hψ.2
    ((hA _).symm.trans hψ'.1) hψ'.2 ((hA _).symm.trans hv)]
  exact congrArg (· * _) h1.symm

/-- The coordinates, read in a chart, are a smooth function of the point and the frame. -/
theorem exists_planeCoord_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (c : M) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ,
      (∀ y ∈ (extChartAt (𝓡 3) c).source, ∀ w v : EuclideanSpace ℝ (Fin 3),
        Φ (extChartAt (𝓡 3) c y, tangentCoordChange (𝓡 3) y c y w)
          (tangentCoordChange (𝓡 3) y c y v) =
            planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α y) (J y) w v) ∧
      ∀ w : EuclideanSpace ℝ (Fin 3), α c (fun _ => w) = 0 → w ≠ 0 →
        ContDiffAt ℝ ∞ Φ (extChartAt (𝓡 3) c c, tangentCoordChange (𝓡 3) c c c w) := by
  let K (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    let x := (extChartAt (𝓡 3) c).symm z
    (tangentCoordChange (𝓡 3) x c x).comp
      ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from J x).comp
        (tangentCoordChange (𝓡 3) c x x))
  let η := Manifold.formInChartB (𝓡 3) c (Manifold.extDeriv (𝓡 3) α)
  have hT : (extChartAt (𝓡 3) c).target ∈ 𝓝 (extChartAt (𝓡 3) c c) :=
    extChartAt_target_mem_nhds c
  have hη : ContDiffAt ℝ ∞ η (extChartAt (𝓡 3) c c) := (hα.1.extDeriv c).contDiffAt hT
  have hK : ContDiffAt ℝ ∞ K (extChartAt (𝓡 3) c c) := (hJ.1 c).contDiffAt hT
  have h1 (y : M) (hy : y ∈ (extChartAt (𝓡 3) c).source) (v : EuclideanSpace ℝ (Fin 3)) :
      tangentCoordChange (𝓡 3) c y y (tangentCoordChange (𝓡 3) y c y v) = v := by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy⟩, mem_extChartAt_source y⟩,
      tangentCoordChange_self (mem_extChartAt_source y)]
  have h2 (y : M) (hy : y ∈ (extChartAt (𝓡 3) c).source) (w v : EuclideanSpace ℝ (Fin 3)) :
      η (extChartAt (𝓡 3) c y)
        ![tangentCoordChange (𝓡 3) y c y w, tangentCoordChange (𝓡 3) y c y v] =
          Manifold.extDeriv (𝓡 3) α y ![w, v] := by
    refine (congrArg (fun x : M => Manifold.extDeriv (𝓡 3) α x fun i =>
      tangentCoordChange (𝓡 3) c x x (![tangentCoordChange (𝓡 3) y c y w,
        tangentCoordChange (𝓡 3) y c y v] i)) ((extChartAt (𝓡 3) c).left_inv hy)).trans ?_
    exact congrArg (Manifold.extDeriv (𝓡 3) α y) (funext fun i => by
      fin_cases i; exacts [h1 y hy w, h1 y hy v])
  have h3 (y : M) (hy : y ∈ (extChartAt (𝓡 3) c).source) (w v : EuclideanSpace ℝ (Fin 3)) :
      η (extChartAt (𝓡 3) c y) ![tangentCoordChange (𝓡 3) y c y v,
        K (extChartAt (𝓡 3) c y) (tangentCoordChange (𝓡 3) y c y w)] =
          Manifold.extDeriv (𝓡 3) α y ![v, J y w] := by
    refine Eq.trans ?_ (h2 y hy v (J y w))
    refine congrArg (fun x => η (extChartAt (𝓡 3) c y) ![tangentCoordChange (𝓡 3) y c y v, x]) ?_
    refine (congrArg (fun x : M => tangentCoordChange (𝓡 3) x c x
      (J x (tangentCoordChange (𝓡 3) c x x (tangentCoordChange (𝓡 3) y c y w))))
        ((extChartAt (𝓡 3) c).left_inv hy)).trans ?_
    exact congrArg (fun x => tangentCoordChange (𝓡 3) y c y (J y x)) (h1 y hy w)
  refine ⟨fun p => planeCoord (η p.1) (K p.1) p.2, fun y hy w v =>
    planeCoord_congr (h3 y hy w v) (h3 y hy w w) (h2 y hy w v), fun w hw hw0 => ?_⟩
  let P (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := (η p.1, K p.1, p.2)
  have h5 : ContDiffAt ℝ ∞ P (extChartAt (𝓡 3) c c, tangentCoordChange (𝓡 3) c c c w) :=
    hη.fst'.prodMk (hK.fst'.prodMk contDiffAt_snd)
  refine ContDiffAt.comp (f := P) _ (contDiffAt_planeCoord ?_) h5
  exact (h3 c (mem_extChartAt_source c) w w).trans_ne ((hJ.2.2.2 c w hw).2 hw0).ne'

section Along

variable {X : Type*} {f : X → M} {w v : X → EuclideanSpace ℝ (Fin 3)} {s : Set X} {x₀ : X}

/-- Quotients of continuous sections of the contact planes along a map are continuous. -/
theorem continuousWithinAt_planeCoord [TopologicalSpace X] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hw : ContinuousWithinAt (fun x => (⟨f x, w x⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (hv : ContinuousWithinAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (hwk : α (f x₀) (fun _ => w x₀) = 0) (hw0 : w x₀ ≠ 0) :
    ContinuousWithinAt
      (fun x => planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α (f x))
        (J (f x)) (w x) (v x)) s x₀ := by
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_planeCoord_eq hα hJ (f x₀)
  obtain ⟨hf, hw'⟩ := (FiberBundle.continuousWithinAt_totalSpace _ _).1 hw
  obtain ⟨-, hv'⟩ := (FiberBundle.continuousWithinAt_totalSpace _ _).1 hv
  have hz := (continuousAt_extChartAt (I := 𝓡 3) (f x₀)).comp_continuousWithinAt hf
  refine (((hΦc (w x₀) hwk hw0).continuousAt.comp_continuousWithinAt
    (f := fun x => (extChartAt (𝓡 3) (f x₀) (f x),
      tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (w x))) (hz.prodMk hw')).clm_apply
        hv').congr_of_eventuallyEq ?_ (hΦ _ (mem_extChartAt_source _) _ _).symm
  filter_upwards [hf (extChartAt_source_mem_nhds (I := 𝓡 3) (f x₀))] with x hx
  exact (hΦ _ hx _ _).symm

/-- The coordinates of a continuous section along a map in a continuous frame are continuous. -/
theorem continuousWithinAt_frameCoord [TopologicalSpace X] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J)
    (hψ : ContinuousWithinAt (fun x => (⟨f x, ψ (f x)⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (hv : ContinuousWithinAt (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (h0 : α (f x₀) (fun _ => ψ (f x₀)) = 0 ∧ ψ (f x₀) ≠ 0) :
    ContinuousWithinAt (fun x => frameCoord α J ψ (f x) (v x)) s x₀ :=
  (continuousWithinAt_planeCoord hα hJ hψ hv h0.1 h0.2).congr (fun _ _ => frameCoord_eq ..)
    (frameCoord_eq ..)

/-- Quotients of smooth sections of the contact planes along a map are smooth. -/
theorem contMDiffWithinAt_planeCoord {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hw : ContMDiffWithinAt I' (𝓡 3).tangent ∞
      (fun x => (⟨f x, w x⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (hv : ContMDiffWithinAt I' (𝓡 3).tangent ∞
      (fun x => (⟨f x, v x⟩ : TangentBundle (𝓡 3) M)) s x₀)
    (hwk : α (f x₀) (fun _ => w x₀) = 0) (hw0 : w x₀ ≠ 0) :
    ContMDiffWithinAt I' 𝓘(ℝ, ℂ) ∞
      (fun x => planeCoord (E := EuclideanSpace ℝ (Fin 3)) (Manifold.extDeriv (𝓡 3) α (f x))
        (J (f x)) (w x) (v x)) s x₀ := by
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_planeCoord_eq hα hJ (f x₀)
  obtain ⟨hf, hw'⟩ := Bundle.contMDiffWithinAt_totalSpace.1 hw
  obtain ⟨-, hv'⟩ := Bundle.contMDiffWithinAt_totalSpace.1 hv
  have hz := (contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := f x₀)).comp_contMDiffWithinAt x₀ hf
  refine (((hΦc (w x₀) hwk hw0).contMDiffAt.comp_contMDiffWithinAt x₀
    (f := fun x => (extChartAt (𝓡 3) (f x₀) (f x),
      tangentCoordChange (𝓡 3) (f x) (f x₀) (f x) (w x))) (hz.prodMk_space hw')).clm_apply
        hv').congr_of_eventuallyEq ?_ (hΦ _ (mem_extChartAt_source _) _ _).symm
  filter_upwards [hf.continuousWithinAt (extChartAt_source_mem_nhds (I := 𝓡 3) (f x₀))] with x hx
  exact (hΦ _ hx _ _).symm

end Along

end EmbeddedContact
