/-
The corners of a function on the regions of a diagram read off a side flow, in the charts of the
flow.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Corners
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Lines
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# Corners of a reading

At a connecting point of a reading the point below is a function of the first two coordinates of
the chart of the flow, with a section: the surface, moved along the orbit.  Its Jacobian is
positive, as the field followed by a frame of the surface is a positive frame at the crossing and
the flow keeps orientations.  So the quarters keep or reverse both signs and the corner read in
the chart is the alternating sum at the crossing.

## Main results

* `FarFloer.Sutured.TautFlow.FlowReading.exists_jacobian`
* `FarFloer.Sutured.TautFlow.FlowReading.exists_corner`
-/

noncomputable section

namespace Manifold

open scoped Manifold Topology ContDiff
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- For a family of maps `f t` which is jointly `C¹`, preserving orientation at a fixed point `x₀`
is an open condition on the parameter `t`. -/
private theorem Orientation.PreservesAt.eventually_parameter [FiniteDimensional ℝ E]
    {o : Orientation I M}
    {o' : Orientation I' M'} {f : ℝ → M → M'} {t₀ : ℝ} {x₀ : M}
    (hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I' 1 (Function.uncurry f) (t₀, x₀))
    (h : o.PreservesAt o' (f t₀) x₀) : ∀ᶠ t in 𝓝 t₀, o.PreservesAt o' (f t) x₀ := by
  have hD : ContinuousAt (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀) t₀ :=
    (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x₀) hf contMDiffAt_const le_rfl).continuousAt
  have hc : ContinuousAt (fun t : ℝ => f t x₀) t₀ := by
    have h1 : ContinuousAt (fun t : ℝ => (t, x₀)) t₀ := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => (t, x₀)) (g := Function.uncurry f)
      hf.continuousAt h1
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  have hxx : x₀ ∈ (extChartAt I x₀).source := mem_extChartAt_source x₀
  have hfx₀ : f t₀ x₀ ∈ (chartAt H' (f t₀ x₀)).source := mem_chart_source H' (f t₀ x₀)
  have hD₀ : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t₀ = mfderiv I I' (f t₀) x₀ := by
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t₀) hx₀ hfx₀
    refine key.trans ?_
    ext v
    have h1 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h2 : ∀ u, tangentCoordChange I' (f t₀ x₀) (f t₀ x₀) (f t₀ x₀) u = u := fun u =>
      tangentCoordChange_self (by rw [extChartAt_source]; exact hfx₀)
    exact (h2 _).trans (congrArg (mfderiv I I' (f t₀) x₀) h1)
  have h3 : ∀ᶠ t in 𝓝 t₀, CarriesOrientation (E := E) (E' := E') (o.toFun x₀)
      (o'.toFun (f t₀ x₀)) (inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t) := by
    refine hD.eventually ?_
    rw [hD₀]
    exact CarriesOrientation.eventually h
  have h5 : ∀ᶠ t in 𝓝 t₀, f t x₀ ∈ (chartAt H' (f t₀ x₀)).source :=
    hc.eventually ((chartAt H' (f t₀ x₀)).open_source.mem_nhds hfx₀)
  have h7 := hc.eventually (o'.locally_const (f t₀ x₀))
  filter_upwards [h3, h5, h7] with t ht3 ht5 ht7
  obtain ⟨B', hB', hB'o⟩ := ht7
  have hDx : ∀ v, inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) t₀ t ((LinearEquiv.refl ℝ E) v) =
      B' (mfderiv I I' (f t) x₀ v) := by
    intro v
    have key := inTangentCoordinates_eq (I := I) (I' := I') (fun _ : ℝ => x₀) (fun t => f t x₀)
      (fun t => mfderiv I I' (f t) x₀) (x₀ := t₀) (x := t) hx₀ ht5
    have h8 : tangentCoordChange I x₀ x₀ x₀ v = v := tangentCoordChange_self hxx
    have h9 : inTangentCoordinates I I' (fun _ : ℝ => x₀) (fun t => f t x₀)
        (fun t => mfderiv I I' (f t) x₀) t₀ t v =
        tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
          (mfderiv I I' (f t) x₀ (tangentCoordChange I x₀ x₀ x₀ v)) :=
      congrArg (fun L : E →L[ℝ] E' => L v) key
    rw [LinearEquiv.refl_apply, h9, hB' (mfderiv I I' (f t) x₀ v)]
    exact congrArg (fun u => tangentCoordChange I' (f t x₀) (f t₀ x₀) (f t x₀)
      (mfderiv I I' (f t) x₀ u)) h8
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B'
    (by rw [_root_.Orientation.map_refl]; rfl) hB'o ht3 hDx

/-- A map preserves orientation if it does so when followed by a map that preserves
orientation. -/
private theorem Orientation.PreservesAt.of_comp_self [FiniteDimensional ℝ E]
    {o : Orientation I M} {o' : Orientation I' M'} {f : M → M'} {g : M' → M'} {x : M}
    (hf : MDifferentiableAt I I' f x) (hg : MDifferentiableAt I' I' g (f x))
    (hgf : o.PreservesAt o' (g ∘ f) x) (h : o'.PreservesAt o' g (f x)) :
    o.PreservesAt o' f x := by
  obtain ⟨B, hB, hBo⟩ := h
  have hBm : _root_.Orientation.map (Fin (finrank ℝ E')) B (o'.toFun (f x)) =
      o'.toFun (g (f x)) := by
    rw [← hBo]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  let D : E →L[ℝ] E' := mfderiv I I' (g ∘ f) x
  let L : E →L[ℝ] E' := mfderiv I I' f x
  let G : E' →L[ℝ] E' := mfderiv I' I' g (f x)
  have hDv : ∀ v : E, D v = G (L v) := fun v => DFunLike.congr_fun (mfderiv_comp x hg hf) v
  have hD : ∀ v : E, D ((LinearEquiv.refl ℝ E) v) = B (L v) := fun v => by
    rw [LinearEquiv.refl_apply]
    exact (hDv v).trans (hB (L v)).symm
  have hgf' : CarriesOrientation (E := E) (E' := E') (o.toFun x) (o'.toFun (g (f x))) D := hgf
  exact CarriesOrientation.of_conj (E := E) (E' := E') (LinearEquiv.refl ℝ E) B
    (by rw [_root_.Orientation.map_refl]; rfl) (by first | exact hBm | exact hBm.symm) hgf' hD

end Manifold

open Set Filter Function Module Metric Topology Canon Canon.Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N}

/-- A positive basis is carried by a map that preserves orientation to a positive basis. -/
theorem exists_basis_of_preservesAt {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {X : Type} [TopologicalSpace X]
        [ChartedSpace H X]
    [IsManifold I 1 X] {o : Manifold.Orientation I X} {f : X → N} {x : X}
    (hf : o.PreservesAt oN f x) (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
        (TangentSpace I x))
    (hb : b.orientation = o.toFun x) :
    ∃ b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (f x)),
      (∀ k, b' k = mfderiv I (𝓡 3) f x (b k)) ∧ b'.orientation = oN.toFun (f x) := by
  obtain ⟨A, hA, hAo⟩ := hf
  refine ⟨b.map A, fun k => ?_, ?_⟩
  · rw [Basis.map_apply, hA]
  · rw [Basis.orientation_map, hb, ← hAo]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm

/-- In a positive chart a positive frame has a positive Jacobian in the last two vectors, if the
first is vertical. -/
theorem det_two_pos {p : N} {χ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hb : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) χ p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = oN.toFun p)
    {b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p)}
    (hb₁ : b₁.orientation = oN.toFun p) {u v w : (EuclideanSpace ℝ (Fin 3))}
    (hu : mfderiv (𝓡 3) (𝓡 3) χ p u = EuclideanSpace.single 2 (1 : ℝ))
    (huvw : ∀ k, b₁ k = ![u, v, w] (Fin.cast finrank_euclideanSpace_fin k)) :
    let W := fun x : (EuclideanSpace ℝ (Fin 3)) => (show (EuclideanSpace ℝ (Fin 3)) from mfderiv
        (𝓡 3) (𝓡 3) χ p x)
    0 < W v 0 * W w 1 - W v 1 * W w 0 := by
  intro W
  obtain ⟨b', hbe', hbo'⟩ := hb
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b'
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) := b₁
  let L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv (𝓡 3) (𝓡 3) χ p
  have hbe : ∀ k, L (b k) =
      EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ) := hbe'
  set b3 : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := b.reindex
      (finCongr finrank_euclideanSpace_fin)
  have hrepr : ∀ (x : (EuclideanSpace ℝ (Fin 3))) (l : Fin 3), b3.repr x l = W x l := by
    intro x l
    have : b3.coord l = ((EuclideanSpace.proj (𝕜 := ℝ) l).comp L).toLinearMap := by
      refine b3.ext fun k => ?_
      have hk : L (b3 k) = EuclideanSpace.single k (1 : ℝ) := by
        have := hbe ((finCongr finrank_euclideanSpace_fin).symm k)
        rw [Basis.reindex_apply]
        simpa using this
      simp [hk, Finsupp.single_apply, eq_comm]
    exact DFunLike.congr_fun this x
  have hdet : 0 < b.det c := (b.orientation_eq_iff_det_pos c).1 (hbo'.trans hb₁.symm)
  have h3 : 0 < b3.det ![u, v, w] := by
    rw [Basis.det_reindex]
    convert hdet using 2
    funext k
    exact (huvw k).symm
  rw [Basis.det_apply, Matrix.det_fin_three] at h3
  simp only [Basis.toMatrix_apply, hrepr] at h3
  have hu' : W u = EuclideanSpace.single 2 (1 : ℝ) := hu
  simp [hu'] at h3
  linarith

variable {h s : N → ℝ} {F : SideFlow oN h s} {φ : ℝ → N → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The time maps of a flow carry its field to itself. -/
theorem mfderiv_time_field [IsManifold (𝓡 3) ∞ N] {X : N → (EuclideanSpace ℝ (Fin 3))}
    (hφ : IsFlowOf φ X) (τ : ℝ)
    (x : N) : mfderiv (𝓡 3) (𝓡 3) (φ τ) x (X x) = X (φ τ x) := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (φ τ) x :=
    ((hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  have h1 := hφ.isIntegralCurve x 0
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (φ τ ∘ fun t => φ t x) 0
      ((mfderiv (𝓡 3) (𝓡 3) (φ τ) x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (X x))) := by
    have hd' : HasMFDerivAt (𝓡 3) (𝓡 3) (φ τ) (φ 0 x) (mfderiv (𝓡 3) (𝓡 3) (φ τ) x) := by
      rw [hφ.map_zero]; exact hd.hasMFDerivAt
    simp only [hφ.map_zero] at h1
    exact hd'.comp 0 h1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (φ τ ∘ fun t => φ t x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (φ τ x))) := by
    have h4 := hφ.isIntegralCurve (φ τ x) 0
    simp only [hφ.map_zero] at h4
    exact h4.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [← hφ.map_add, add_comm t τ])
  have := DFunLike.congr_fun (hasMFDerivAt_unique h2 h3) (1 : ℝ)
  let L : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv (𝓡 3) (𝓡 3) (φ τ) x
  change L ((1 : ℝ) • X x) = (1 : ℝ) • X (φ τ x) at this
  rw [one_smul, one_smul] at this
  exact this

/-- The time maps of a flow preserve orientation. -/
theorem preservesAt_time {X : N → (EuclideanSpace ℝ (Fin 3))} (hφ : IsFlowOf φ X) (τ : ℝ) (x : N) :
    oN.PreservesAt oN (φ τ) x := by
  have hd : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (φ t) := fun t =>
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have h0 : ∀ y, oN.PreservesAt oN (φ 0) y := fun y =>
    (oN.preservesAt_id y).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (hφ.map_zero z).symm)
  have hev : ∀ (t : ℝ) (y : N), oN.PreservesAt oN (φ t) y →
      ∀ᶠ s in 𝓝 t, oN.PreservesAt oN (φ s) y := fun t y ht =>
    Manifold.Orientation.PreservesAt.eventually_parameter (f := φ)
      ((hφ.contMDiff (t, y)).of_le (by simp)) ht
  have hS : IsClopen {t : ℝ | oN.PreservesAt oN (φ t) x} := by
    refine ⟨isClosed_of_closure_subset fun t ht => ?_,
      isOpen_iff_mem_nhds.2 fun t ht => hev t x ht⟩
    have hc : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) t 0 (sub_self t)
    have hnear : ∀ᶠ s in 𝓝 t, oN.PreservesAt oN (φ (s - t)) (φ t x) :=
      hc.eventually (hev 0 (φ t x) (h0 _))
    obtain ⟨s, hs, hs'⟩ := ((mem_closure_iff_frequently.1 ht).and_eventually hnear).exists
    have hs1 : oN.PreservesAt oN (φ s) x := hs
    have hs2 : oN.PreservesAt oN (φ (s - t) ∘ φ t) x :=
      hs1.congr_of_eventuallyEq (Eventually.of_forall fun y =>
        show φ s y = φ (s - t) (φ t y) by rw [← hφ.map_add, sub_add_cancel])
    exact Manifold.Orientation.PreservesAt.of_comp_self
      ((hd t x).mdifferentiableAt (by simp))
      ((hd (s - t) (φ t x)).mdifferentiableAt (by simp)) hs2 hs'
  exact eq_univ_iff_forall.1 (hS.eq_univ ⟨0, h0 x⟩) τ

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o} {e : M → N}

namespace FlowReading

variable (R : FlowReading γ F e) (hc : γ.IsSideCopy oN h s e) (hφ : IsFlowOf φ F.field)
include hc hφ

/-- **The surface moved along the orbit is a section with a positive Jacobian** of the point
below, in a chart of the flow at a connecting point. -/
theorem exists_jacobian {P : R.diagram.Surface}
    (hP : P ∈ circleSet R.diagram.lower ∩ circleSet R.diagram.upper) {p : N} {τ : ℝ}
    (hτ : φ τ (e (R.diagram.inclusion P)) = p) {χ : OpenPartialHomeomorph N
        (EuclideanSpace ℝ (Fin 3))}
    (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N) (hpχ : p ∈ χ.source)
    (hfield : mfderiv (𝓡 3) (𝓡 3) χ p (F.field p) = EuclideanSpace.single 2 (1 : ℝ))
    (hb : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
      (∀ k, mfderiv (𝓡 3) (𝓡 3) χ p (b k) =
        EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
      b.orientation = oN.toFun p)
    {Ψ : OpenPartialHomeomorph R.diagram.Surface ℂ}
    (hΨ : FloerAnalysis.IsStraightening 1 P Ψ) :
    ∃ C : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)), HasFDerivAt
      (fun w => χ (φ τ (e (R.diagram.inclusion (Ψ.symm w))))) C 0 ∧
      0 < C 1 0 * C Complex.I 1 - C 1 1 * C Complex.I 0 := by
  subst hτ
  have hy : (𝓡∂ 3).IsInteriorPoint (R.diagram.inclusion P) :=
    (R.diagram.range_inclusion.subset (mem_range_self P)).1
  have hdι : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 3) R.diagram.inclusion P :=
    (R.diagram.contMDiff P).mdifferentiableAt (by simp)
  have hde : MDifferentiableAt (𝓡∂ 3) (𝓡 3) e (R.diagram.inclusion P) :=
    (hc.contMDiff (R.diagram.inclusion P)).mdifferentiableAt (by simp)
  have hdφ : MDifferentiableAt (𝓡 3) (𝓡 3) (φ τ) (e (R.diagram.inclusion P)) :=
    ((hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (e (R.diagram.inclusion P))
      ).mdifferentiableAt (by simp)
  have hdχ : MDifferentiableAt (𝓡 3) (𝓡 3) χ (φ τ (e (R.diagram.inclusion P))) :=
    ((contMDiffOn_of_mem_maximalAtlas hχ).contMDiffAt
      (χ.open_source.mem_nhds hpχ)).mdifferentiableAt (by simp)
  have hs0 : Ψ.symm 0 = P := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h0 : (0 : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; exact mem_ball_self one_pos
  set S := fderiv ℝ (chartAt ℂ P ∘ Ψ.symm) 0
  have hS : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ.symm 0 S := by
    refine ⟨Ψ.continuousAt_symm h0, ?_⟩
    have hd : HasFDerivAt (chartAt ℂ P ∘ Ψ.symm) S 0 :=
      ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasFDerivAt
    simp only [writtenInExtChartAt, hs0, mfld_simps]
    exact hd.hasFDerivWithinAt
  let V : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := (mfderiv (𝓡 3) (𝓡 3) (φ τ)
      (e (R.diagram.inclusion P))).comp
    ((mfderiv (𝓡∂ 3) (𝓡 3) e (R.diagram.inclusion P)).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) R.diagram.inclusion P))
  let W : ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := (mfderiv (𝓡 3) (𝓡 3) χ
      (φ τ (e (R.diagram.inclusion P)))).comp V
  have hsec : HasFDerivAt (fun w => χ (φ τ (e (R.diagram.inclusion (Ψ.symm w))))) (W.comp S) 0 := by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun q => χ (φ τ (e (R.diagram.inclusion q))))
        (Ψ.symm 0) W := by
      rw [hs0]
      exact hdχ.hasMFDerivAt.comp P
        (hdφ.hasMFDerivAt.comp P (hde.hasMFDerivAt.comp P hdι.hasMFDerivAt))
    exact hasMFDerivAt_iff_hasFDerivAt.1 (h1.comp (0 : ℂ) hS)
  refine ⟨_, hsec, ?_⟩
  -- the field and the frame of the surface, carried along
  obtain ⟨b₀, hb₀, hb₀o⟩ := R.diagram.positive P
  obtain ⟨b₁, hb₁, hb₁o⟩ := exists_basis_of_preservesAt
    (hc.preservesAt (R.diagram.inclusion P) hy) b₀ hb₀o
  obtain ⟨b₂, hb₂, hb₂o⟩ := exists_basis_of_preservesAt
    (preservesAt_time hφ τ (e (R.diagram.inclusion P))) b₁ hb₁o
  have hW : 0 < W 1 0 * W Complex.I 1 - W 1 1 * W Complex.I 0 := by
    refine det_two_pos hb hb₂o (u := F.field (φ τ (e (R.diagram.inclusion P))))
      (v := V 1) (w := V Complex.I)
      hfield fun k => ?_
    rw [hb₂ k, hb₁ k, hb₀ k]
    generalize Fin.cast finrank_euclideanSpace_fin k = l
    fin_cases l
    · exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (φ τ) (e (R.diagram.inclusion P)))
        (R.mfderiv_field P hP)).trans
        (mfderiv_time_field hφ τ (e (R.diagram.inclusion P)))
    · rfl
    · rfl
  have hCv : ∀ (v : ℂ) (l : Fin 3),
      (W.comp S) v l = (S v).re * W 1 l + (S v).im * W Complex.I l := by
    intro v l
    have : S v = (S v).re • (1 : ℂ) + (S v).im • Complex.I := by apply Complex.ext <;> simp
    rw [ContinuousLinearMap.comp_apply]
    conv_lhs => rw [this]
    rw [map_add, map_smul, map_smul]
    simp
  have hS0 : 0 < (S 1).re * (S Complex.I).im - (S 1).im * (S Complex.I).re := by
    have := hΨ.det_pos 0 (mem_ball_self one_pos)
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI,
      Matrix.det_fin_two] at this
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr] at this
    linarith
  rw [hCv, hCv, hCv, hCv]
  have := mul_pos hS0 hW
  linarith

open Classical FloerAnalysis in
/-- **The corner at a connecting orbit**: in a chart of the flow there, restricted, the values
below of a function on the regions are read off the signs of the first two coordinates and their
alternating sum is the difference of the numbers of the points of the two tuples below. -/
theorem exists_corner [T2Space N] (hh : Continuous h) {f : R.diagram.Surface → ℤ}
    {x y : SymmetricProductSpace R.diagram.Surface R.diagram.size}
    (hf : ∀ P ∉ (⋃ k, range (R.diagram.lower k)) ∪ ⋃ k, range (R.diagram.upper k),
      ∀ P' ∈ connectedComponentIn
        ((⋃ k, range (R.diagram.lower k)) ∪ ⋃ k, range (R.diagram.upper k))ᶜ P, f P' = f P)
    (hco : DomainBoundary.HasCorners (⋃ k, range (R.diagram.lower k))
      (⋃ k, range (R.diagram.upper k)) f x y)
    {i j : Fin F.size} {p : N} (hp : p ∈ F.connection i j) :
    ∃ χ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, p ∈ χ.source ∧ χ p = 0 ∧
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) p),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) χ p (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = oN.toFun p) ∧
      (∀ q ∈ χ.source, mfderiv (𝓡 3) (𝓡 3) χ q (F.field q) = EuclideanSpace.single 2 (1 : ℝ) ∧
        (q ∈ unstableIn h F.field (F.low i) ↔ χ q 1 = 0) ∧
        (q ∈ stableIn h F.field (F.high j) ↔ χ q 0 = 0)) ∧
      ∃ v : Bool → Bool → ℤ,
        (∀ q ∈ χ.source ∩ F.regular, χ q 0 ≠ 0 → χ q 1 ≠ 0 →
          f (R.back q) = v (decide (0 < χ q 0)) (decide (0 < χ q 1))) ∧
        v true true - v false true - v true false + v false false =
          ((SymmetricProductSpace.points x).count (R.back p) : ℤ) -
            (SymmetricProductSpace.points y).count (R.back p) := by
  have hpd := R.connection_subset i j hp
  obtain ⟨hPl, hPu⟩ := R.back_mem_of_connection hp
  obtain ⟨Ψ, hΨ, hax, hsum⟩ := hco _ ⟨mem_iUnion.2 ⟨_, hPl⟩, mem_iUnion.2 ⟨_, hPu⟩⟩
  -- the crossing under the point lies on its orbit
  set x₀ := e (R.diagram.inclusion (R.back p))
  have hx₀d : x₀ ∈ R.domain := R.inclusion_mem _
  have hx₀ : x₀ ∈ connectedComponentIn (F.connection i j) p := by
    rw [R.connectedComponentIn_connection hp]
    exact ⟨hx₀d, R.back_inclusion _⟩
  obtain ⟨τ, hτ⟩ := exists_flow_eq hφ hp hx₀
  obtain ⟨χ, hχ, hpχ, hχ0, hb, hfield, hplanes⟩ := F.transverse i j p hp
  set O := χ.source ∩ (R.domain ∩ R.back ⁻¹' Ψ.source)
  have hO : IsOpen O := χ.open_source.inter
    (R.continuousOn_back.isOpen_inter_preimage R.isOpen_domain Ψ.open_source)
  have hOe : O ⊆ χ.source := inter_subset_left
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (χ.isOpen_image_of_subset_source hO hOe) 0
    ⟨p, ⟨hpχ, hpd.1, hΨ.mem_source⟩, hχ0⟩
  set W := χ.source ∩ χ ⁻¹' ball 0 δ
  have hW : IsOpen W := χ.isOpen_inter_preimage isOpen_ball
  have hWO : W ⊆ O := by
    rintro q ⟨hq, hqb⟩
    obtain ⟨q', hq', e'⟩ := hball hqb
    rwa [← χ.injOn (hOe hq') hq e']
  set U : (EuclideanSpace ℝ (Fin 3)) → ℂ := fun u => Ψ (R.back (χ.symm u))
  have hsymm : ∀ u ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) δ, χ.symm u ∈ O ∧ χ (χ.symm u) = u := fun
      u hu => by
    obtain ⟨q, hq, rfl⟩ := hball hu
    rw [χ.left_inv (hOe hq)]
    exact ⟨hq, rfl⟩
  have hUc : ContinuousOn U (ball 0 δ) := fun u hu => by
    obtain ⟨⟨hq, hqd, hqΨ⟩, hue⟩ := hsymm u hu
    exact (((Ψ.continuousAt hqΨ).comp (R.continuousOn_back.continuousAt
      (R.isOpen_domain.mem_nhds hqd))).comp
      (χ.continuousAt_symm (hue ▸ χ.map_source hq))).continuousWithinAt
  -- the planes go to the axes
  have haxes : ∀ q ∈ O, ((Ψ (R.back q)).re = 0 ↔ χ q 0 = 0) ∧
      ((Ψ (R.back q)).im = 0 ↔ χ q 1 = 0) := by
    rintro q ⟨hq, hqd, hqΨ⟩
    obtain ⟨hu, hs', hnu, hns⟩ := hplanes q hq
    rw [← (hax _ hqΨ).1, ← (hax _ hqΨ).2, ← hu, ← hs', mem_iUnion, mem_iUnion]
    simp only [R.mem_lower_iff _ q hqd, R.mem_upper_iff _ q hqd]
    constructor
    · refine ⟨fun ⟨b, hb⟩ => ?_, fun hl => ⟨R.highIndex.symm j, by rwa [Equiv.apply_symm_apply]⟩⟩
      by_cases hk : R.highIndex b = j
      · rwa [← hk]
      · exact absurd hb (hns _ hk)
    · refine ⟨fun ⟨a, ha⟩ => ?_, fun hl => ⟨R.lowIndex.symm i, by rwa [Equiv.apply_symm_apply]⟩⟩
      by_cases hk : R.lowIndex a = i
      · rwa [← hk]
      · exact absurd ha (hnu _ hk)
  have hre : ∀ u ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) δ, (U u).re = 0 ↔ u 0 = 0 := fun u hu => by
    obtain ⟨h1, h2⟩ := hsymm u hu
    have := (haxes _ h1).1
    rwa [h2] at this
  have him : ∀ u ∈ ball (0 : (EuclideanSpace ℝ (Fin 3))) δ, (U u).im = 0 ↔ u 1 = 0 := fun u hu => by
    obtain ⟨h1, h2⟩ := hsymm u hu
    have := (haxes _ h1).2
    rwa [h2] at this
  -- the section: the surface moved along the orbit
  have hs0 : Ψ.symm 0 = R.back p := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have h0t : (0 : ℂ) ∈ Ψ.target := by rw [hΨ.target_eq]; exact mem_ball_self one_pos
  set g : ℂ → N := fun w => e (R.diagram.inclusion (Ψ.symm w))
  have hg : ContinuousAt g 0 :=
    (hc.contMDiff.continuous.comp R.diagram.contMDiff.continuous).continuousAt.comp
      (Ψ.continuousAt_symm h0t)
  have hg0 : g 0 = x₀ := by simp only [g, hs0, x₀]
  set Φ : ℂ → (EuclideanSpace ℝ (Fin 3)) := fun w => χ (φ τ (g w))
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, hg0, hτ, hχ0]
  have hseg : ∀ u ∈ uIcc 0 τ, 0 < h (φ u x₀) ∧ φ u x₀ ∉ R.tube := fun u _ =>
    have hu := R.connection_subset i j
      (flow_mem_connection hφ (connectedComponentIn_subset _ _ hx₀) u)
    ⟨R.domain_pos _ hu.1, hu.2⟩
  have hid : ∀ᶠ w in 𝓝 (0 : ℂ), U (Φ w) = w := by
    have hopen : IsOpen {q : N | 0 < h q ∧ q ∉ R.tube} :=
      (isOpen_lt continuous_const hh).inter R.isClosed_tube.isOpen_compl
    have hev : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ u ∈ uIcc 0 τ, 0 < h (φ u (g w)) ∧ φ u (g w) ∉ R.tube :=
      isCompact_uIcc.eventually_forall_of_forall_eventually
        (P := fun w u => 0 < h (φ u (g w)) ∧ φ u (g w) ∉ R.tube) fun u hu =>
          (hφ.continuous.continuousAt.comp (continuousAt_snd.prodMk
            (hg.comp_of_eq continuousAt_fst rfl)) :
            ContinuousAt (fun z : ℂ × ℝ => φ z.2 (g z.1)) (0, u)).eventually
            (hopen.eventually_mem (show φ u (g 0) ∈ _ by rw [hg0]; exact hseg u hu))
    filter_upwards [hev, Ψ.open_target.mem_nhds h0t,
      ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.comp
        hg).preimage_mem_nhds (χ.open_source.mem_nhds (show φ τ (g 0) ∈ χ.source by
          rw [hg0, hτ]; exact hpχ))] with w hw hwt hwχ
    have hb' := R.back_segment (fun u => φ u (g w)) 0 τ
      ((hφ.isIntegralCurve (g w)).isMIntegralCurveOn _) hw
      (by simp only [hφ.map_zero]; exact R.inclusion_mem _)
    simp only [U, Φ]
    rw [χ.left_inv (show φ τ (g w) ∈ χ.source from hwχ), hb'.2, hφ.map_zero]
    simp only [g]
    rw [R.back_inclusion, Ψ.right_inv hwt]
  have hfieldp : mfderiv (𝓡 3) (𝓡 3) χ p (F.field p) = EuclideanSpace.single 2 (1 : ℝ) :=
    (hfield p hpχ).2
  obtain ⟨C, hC, hpos⟩ := R.exists_jacobian hc hφ
    (R.back_mem_crossings hp) hτ hχ hpχ hfieldp hb hΨ
  obtain ⟨σ, hσ, hsigns⟩ := exists_signs_of_section hδ hUc hre him hΦ0 hid hC hpos
  have hsrc : (χ.restr W).source = W := by
    rw [χ.restr_source' W hW, inter_eq_right]
    exact inter_subset_left
  refine ⟨χ.restr W, restr_mem_maximalAtlas _ hχ hW, ?_, hχ0, hb, fun q hq => ?_, ?_⟩
  · rw [hsrc]
    exact ⟨hpχ, show χ p ∈ ball 0 δ by rw [hχ0]; exact mem_ball_self hδ⟩
  · rw [hsrc] at hq
    exact ⟨(hfield q hq.1).2, (hplanes q hq.1).1, (hplanes q hq.1).2.1⟩
  let qv : Bool → Bool → ℤ := fun a b =>
    f (quadrantPoint (CornerChart.onUniv Ψ)
      (if a then (if b then 0 else 3) else if b then 1 else 2))
  have hval : ∀ q ∈ W, χ q 0 ≠ 0 → χ q 1 ≠ 0 →
      f (R.back q) = qv (decide (0 < σ * χ q 0)) (decide (0 < σ * χ q 1)) := fun q hq h0 h1 => by
    obtain ⟨hq', hqd, hqΨ⟩ := hWO hq
    have hs' := hsigns (χ q) hq.2 h0 h1
    have hU : U (χ q) = Ψ (R.back q) := by simp only [U, χ.left_inv hq.1]
    rw [hU] at hs'
    set re := (Ψ (R.back q)).re
    set im := (Ψ (R.back q)).im
    have hn : ‖Ψ (R.back q)‖ < 1 := mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hqΨ)
    have hcc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
    have key : ∀ k, Ψ (R.back q) ∈ HeegaardFloer.sector k →
        f (R.back q) = f (quadrantPoint (CornerChart.onUniv Ψ) k) := fun k hk => by
      rw [← CornerChart.apply_eq_quadrantPoint hf hcc hk, CornerChart.onUniv_symm_apply,
        Ψ.left_inv hqΨ]
    have sgn : ∀ {a b : ℝ}, 0 < a * b → (0 < a ↔ 0 < b) := fun h =>
      ⟨fun ha => pos_of_mul_pos_right h ha.le, fun hb => pos_of_mul_pos_left h hb.le⟩
    rw [show decide (0 < σ * χ q 0) = decide (0 < re) from decide_eq_decide.2 (sgn hs'.1),
      show decide (0 < σ * χ q 1) = decide (0 < im) from decide_eq_decide.2 (sgn hs'.2)]
    have hre0 : re ≠ 0 := right_ne_zero_of_mul hs'.1.ne'
    have him0 : im ≠ 0 := right_ne_zero_of_mul hs'.2.ne'
    refine key _ ((Manifold3.mem_sector_iff _ _).2 ⟨hn, ?_⟩)
    rcases hre0.lt_or_gt with a | a <;> rcases him0.lt_or_gt with b | b <;>
      simp [re, im, a, b, a.not_gt, b.not_gt, show (1 : ZMod 4).val = 1 from rfl,
        show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl]
  have hsum' : qv true true - qv false true - qv true false + qv false false =
      ((SymmetricProductSpace.points x).count (R.back p) : ℤ) -
        (SymmetricProductSpace.points y).count (R.back p) := by
    rw [← hsum]
    simp only [qv, CornerChart.alternatingSum, Bool.false_eq_true, if_true, if_false]
    ring
  rcases hσ with rfl | rfl
  · refine ⟨qv, fun q hq h0 h1 => ?_, hsum'⟩
    simpa using hval q (hsrc ▸ hq.1) h0 h1
  · refine ⟨fun a b => qv (!a) (!b), fun q hq h0 h1 => ?_, ?_⟩
    · have flip : ∀ t : ℝ, t ≠ 0 → decide (0 < (-1 : ℝ) * t) = !decide (0 < t) := fun t ht => by
        rcases ht.lt_or_gt with a | a <;> simp [a, a.not_gt]
      show f (R.back q) = qv (!decide (0 < χ q 0)) (!decide (0 < χ q 1))
      rw [hval q (hsrc ▸ hq.1) h0 h1, flip (χ q 0) h0, flip (χ q 1) h1]
    · simp only [Bool.not_true, Bool.not_false]
      rw [← hsum']
      ring

end FlowReading

end FarFloer.Sutured.TautFlow

end
