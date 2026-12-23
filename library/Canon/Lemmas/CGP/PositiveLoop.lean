/-
Existence of positive loops around the points of a finite subset of a closed oriented surface.
-/
import Canon.Bordism.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold3.FlatCrossing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Positive loops around points of a surface

Every point of a finite subset `P` of a closed oriented surface is the centre of a disc which
contains no other point of `P`, and the boundary of this disc is a loop in the complement of `P`.

## Main results

* `CGP.exists_orientation_preserving_disc`: an orientation-preserving smooth open embedding of
  the plane into the surface, centred at a given point and avoiding the other points of `P`.
* `CGP.exists_positive_loop_around`: the loop around a point of `P`, the image of the unit
  circle run counterclockwise.
-/

open scoped Manifold ContDiff Topology
open BordismB

namespace CGP

/-- The reflection `(u₀, u₁) ↦ (u₁, u₀)` of the plane. -/
noncomputable def planeSwap : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

theorem planeSwap_apply (v : EuclideanSpace ℝ (Fin 2)) : planeSwap v = !₂[v 1, v 0] := by
  ext i
  fin_cases i <;> simp [planeSwap, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The reflection of the plane reverses its standard orientation. -/
theorem planeSwap_preservesAt_neg (w : EuclideanSpace ℝ (Fin 2)) :
    (Manifold.Orientation.euclidean 2).PreservesAt (-Manifold.Orientation.euclidean 2)
      planeSwap w := by
  refine Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg ?_
  have h : fderiv ℝ (planeSwap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) w =
      (planeSwap.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] _) :=
    planeSwap.toContinuousLinearEquiv.fderiv
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, h, planeSwap_apply]

/-- The point `(cos θ, sin θ)` of the plane has norm one. -/
theorem norm_cos_sin (θ : ℝ) : ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

/-- Around a point `x` of a closed oriented surface there is an orientation-preserving smooth
open embedding of the plane, sending the origin to `x`, whose image misses a given closed set
which does not contain `x`. -/
theorem exists_orientation_preserving_disc (S : ClosedOrientedManifold 2) {Q : Set S.carrier}
    (hQ : IsClosed Q) {x : S.carrier} (hx : x ∉ Q) :
    ∃ e : EuclideanSpace ℝ (Fin 2) → S.carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
        (Manifold.Orientation.euclidean 2).Preserves S.orientation e ∧ e 0 = x ∧
          ∀ w, e w ∉ Q := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) x with hφ
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have hU : IsOpen (φ.target ∩ φ.symm ⁻¹' Qᶜ) := φ.isOpen_inter_preimage_symm hQ.isOpen_compl
  have hcU : φ x ∈ φ.target ∩ φ.symm ⁻¹' Qᶜ :=
    ⟨φ.map_source hxs, by rw [Set.mem_preimage, φ.left_inv hxs]; exact hx⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hU (φ x) hcU
  set b : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    OpenPartialHomeomorph.univBall (φ x) ρ with hb
  have hbt : b.target = Metric.ball (φ x) ρ := OpenPartialHomeomorph.univBall_target _ hρ
  have hbs : b.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have hbmem : ∀ w, b w ∈ Metric.ball (φ x) ρ := fun w => by
    rw [← hbt]
    exact b.map_source (by rw [hbs]; exact Set.mem_univ w)
  set f : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) S.carrier := b.trans φ.symm with hf
  have hfs : f.source = Set.univ := by
    rw [hf, OpenPartialHomeomorph.trans_source, hbs, Set.univ_inter, Set.eq_univ_iff_forall]
    intro w
    exact (hball (hbmem w)).1
  have hbd : b.MDifferentiable (𝓡 2) (𝓡 2) := by
    refine ⟨?_, ?_⟩
    · exact (OpenPartialHomeomorph.contDiff_univBall (n := 1)).contMDiff.mdifferentiable
        (by norm_num) |>.mdifferentiableOn
    · rw [hbt]
      exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := 1)).contMDiffOn.mdifferentiableOn
        (by norm_num)
  have hfd : f.MDifferentiable (𝓡 2) (𝓡 2) :=
    hbd.trans (mdifferentiable_chart (I := 𝓡 2) x).symm
  have hfsm : ContMDiff (𝓡 2) (𝓡 2) ∞ f := by
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    have h2 : ContMDiff (𝓡 2) (𝓡 2) ∞ b :=
      (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff
    exact h1.comp_contMDiff h2 fun w => (hball (hbmem w)).1
  have hf0 : f 0 = x := by
    change φ.symm (b 0) = x
    rw [hb, OpenPartialHomeomorph.univBall_apply_zero, φ.left_inv hxs]
  have hfQ : ∀ w, f w ∉ Q := fun w => (hball (hbmem w)).2
  have hbij : ∀ w, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) f w) := fun w =>
    hfd.mfderiv_bijective (by rw [hfs]; exact Set.mem_univ w)
  have hemb : Topology.IsOpenEmbedding f := f.isOpenEmbedding hfs
  have hall : ∀ o' : Manifold.Orientation (𝓡 2) S.carrier,
      (Manifold.Orientation.euclidean 2).PreservesAt o' f 0 →
        ∀ w, (Manifold.Orientation.euclidean 2).PreservesAt o' f w := fun o' h0 w =>
    Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ (hfsm.of_le (by norm_num)).contMDiffOn (fun z _ => hbij z)
      (Set.mem_univ 0) h0 (Set.mem_univ w)
  have hsw : ∀ n : WithTop ℕ∞, ContMDiff (𝓡 2) (𝓡 2) n
      (planeSwap : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := fun n =>
    ContinuousLinearMap.contMDiff
      (planeSwap.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 2)
    S.orientation (hbij 0) with h0 | h0
  · exact ⟨f, hemb, hfsm, hall _ h0, hf0, hfQ⟩
  · have hneg := hall _ h0
    refine ⟨f ∘ planeSwap, hemb.comp planeSwap.toHomeomorph.isOpenEmbedding,
      hfsm.comp (hsw _), fun w => ?_, ?_, fun w => hfQ _⟩
    · exact Manifold.Orientation.PreservesAt.comp (hneg (planeSwap w)).of_neg_right
        (planeSwap_preservesAt_neg w) (hfsm.mdifferentiableAt (by norm_num))
        ((hsw 1).mdifferentiableAt (by norm_num))
    · change f (planeSwap 0) = x
      rw [map_zero, hf0]

/-- Every point `x` of a finite subset `P` of a closed oriented surface is the centre of a disc
which contains no other point of `P` and whose boundary, run in the positive sense, is a loop in
the complement of `P`: there are an orientation-preserving smooth open embedding `e` of the plane
with `e 0 = x`, such that `x` is the only point of `P` in the image of the closed unit disc, and
a loop `γ` of the complement of `P` with `γ t = e (cos 2πt, sin 2πt)`. -/
theorem exists_positive_loop_around (S : ClosedOrientedManifold 2) {P : Set S.carrier}
    (hP : P.Finite) {x : S.carrier} (hx : x ∈ P) :
    ∃ (y : ↥Pᶜ) (γ : Path y y), ∃ e : EuclideanSpace ℝ (Fin 2) → S.carrier,
      Topology.IsOpenEmbedding e ∧ ContMDiff (𝓡 2) (𝓡 2) ∞ e ∧
        (Manifold.Orientation.euclidean 2).Preserves S.orientation e ∧ e 0 = x ∧
          e '' Metric.closedBall 0 1 ∩ P = {x} ∧
            ∀ t : unitInterval, (γ t : S.carrier) =
              e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by
  obtain ⟨e, he, hes, heo, he0, heQ⟩ := exists_orientation_preserving_disc S
    (hP.subset (Set.sdiff_subset (t := {x}))).isClosed (fun h => h.2 rfl)
  have hne : ∀ θ : ℝ, e !₂[Real.cos θ, Real.sin θ] ∉ P := by
    intro θ hθ
    have h1 : e !₂[Real.cos θ, Real.sin θ] = x := by
      by_contra hcon
      exact heQ _ ⟨hθ, hcon⟩
    have h2 : (!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2)) = 0 :=
      he.injective (h1.trans he0.symm)
    have h3 := norm_cos_sin θ
    rw [h2, norm_zero] at h3
    exact zero_ne_one h3
  have hcont : Continuous fun t : unitInterval =>
      (!₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
    · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
  refine ⟨⟨e !₂[Real.cos (2 * Real.pi * (0 : unitInterval)),
      Real.sin (2 * Real.pi * (0 : unitInterval))], hne _⟩,
    { toFun := fun t => ⟨e !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)], hne _⟩
      continuous_toFun := (he.continuous.comp hcont).subtype_mk _
      source' := rfl
      target' := by
        refine Subtype.ext ?_
        change e !₂[Real.cos (2 * Real.pi * ((1 : unitInterval) : ℝ)),
          Real.sin (2 * Real.pi * ((1 : unitInterval) : ℝ))] =
            e !₂[Real.cos (2 * Real.pi * ((0 : unitInterval) : ℝ)),
              Real.sin (2 * Real.pi * ((0 : unitInterval) : ℝ))]
        simp },
    e, he, hes, heo, he0, ?_, fun t => rfl⟩
  ext z
  constructor
  · rintro ⟨⟨w, -, rfl⟩, hz⟩
    by_contra hcon
    exact heQ _ ⟨hz, hcon⟩
  · rintro rfl
    exact ⟨⟨0, Metric.mem_closedBall_self zero_le_one, he0⟩, hx⟩

end CGP
