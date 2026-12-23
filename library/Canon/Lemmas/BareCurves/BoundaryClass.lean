/-
The class of the boundary of a curve, in terms of closed curves in three-space.
-/
import Canon.Lemmas.BareCurves.SkewFields
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.SkeinStructure.AnnulusBridge.CurveClass

/-!
# The class of the boundary of a curve

The boundary of a clean curve that is nowhere tangent to a vector field is a system of framed closed
curves, and its class is the value of this system.

## Main results

* `BareCurves.ChainSystem.isCurvesIn`: the closed curves.
* `BareCurves.ChainSystem.boundaryClass_eq`: the class.
-/

open Homfly Manifold Metric Set SkeinCount SkeinStructure.BandBridge
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J : ℝ → EndoField E X}
  {i : SkeinCount.thickening F → X} (C : ChainSystem part J i)
  (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i) {u : BareMap (range i)} {n : ℕ}
  {γ : Fin n → ℝ → u.carrier} {c : Fin n → ℝ → SkeinCount.thickening F} {q : ℝ × R3}

namespace ChainSystem

/-- The vector fields are smooth. -/
theorem contDiffOn_direction_apply (q : ℝ × R3) :
    ContDiffOn ℝ ∞ (C.direction q) (SkeinCount.thickening F) := by
  have h1 : ContDiffOn ℝ ∞ (fun m : R3 => (q.1, m)) (SkeinCount.thickening F) := by fun_prop
  have h2 : MapsTo (fun m : R3 => (q.1, m)) (SkeinCount.thickening F)
      (univ ×ˢ SkeinCount.thickening F) := fun m hm => ⟨trivial, hm⟩
  exact ((C.contDiffOn_direction.comp h1 h2).add ((C.contDiffOn_scale.comp h1 h2).smul
    contDiffOn_const)).congr fun m _ => C.direction_eq q.1 q.2 m

include hi in
/-- **The boundary of a clean curve** that is nowhere tangent to a vector field, as a system of
framed closed curves. -/
theorem isCurvesIn (hu : IsClean E u) (h : C.IsSkew q u) (hγ : IsBoundaryLoops γ)
    (hc : ∀ j s, i (c j s) = u.toFun (γ j s)) (hcs : ∀ j, ContDiff ℝ ∞ fun s => (c j s : R3))
    (hcd : ∀ j s, (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j s)
        (deriv (fun s => (c j s : R3)) s)) =
      BorderedRiemannSurface.boundarySpeed (γ j) univ s •
        (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun (γ j s) (EuclideanSpace.single 1 (1 : ℝ)))) :
    IsCurvesIn F (fun j s => (c j s : R3)) fun j s => C.direction q (c j s) := by
  have hper (j : Fin n) : Function.Periodic (c j) 1 := fun s =>
    hi.isEmbedding.injective ((hc j _).trans ((congrArg u.toFun ((hγ.1 j).2 s).1).trans
      (hc j s).symm))
  refine ⟨⟨hcs, fun j => (C.contDiffOn_direction_apply q).comp_contDiff (hcs j) fun s => (c j s).2,
    fun j s => congrArg Subtype.val (hper j s),
    fun j s => congrArg (fun m : SkeinCount.thickening F => C.direction q m) (hper j s),
    fun j j' s s' hs => ?_, fun j s => ?_⟩, fun j s => (c j s).2⟩
  · have hf (j : Fin n) (s : ℝ) : γ j (Int.fract s) = γ j s := by
      have h1 : Function.Periodic (γ j) 1 := fun s => ((hγ.1 j).2 s).1
      simpa using h1.sub_int_mul_eq (x := s) ⌊s⌋
    have h1 : γ j s = γ j' s' :=
      hu.2.1 ((hc j s).symm.trans ((congrArg i (Subtype.ext hs)).trans (hc j' s')))
    have h2 := (hγ.2 _ ((hγ.1 j).2 s).2.1).unique (y₁ := (j, Int.fract s))
      (y₂ := (j', Int.fract s')) ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hf j s⟩
      ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, (hf j' s').trans h1.symm⟩
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact ⟨h3, Int.fract_eq_fract.1 h4⟩
  · obtain ⟨m, hm, hli⟩ := h _ ((hγ.1 j).2 s).2.1
    obtain rfl : m = c j s := hi.isEmbedding.injective (hm.trans (hc j s).symm)
    let I : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j s)
    have h1 := (LinearIndependent.pair_smul_smul_iff ((hγ.1 j).2 s).2.2.ne'.isUnit isUnit_one).2 hli
    rw [one_smul, ← show I (deriv (fun s => (c j s : R3)) s) = _ from hcd j s] at h1
    have h2 : I.toLinearMap ∘ ![deriv (fun s => (c j s : R3)) s, C.direction q (c j s)] =
        ![I (deriv (fun s => (c j s : R3)) s), I (C.direction q (c j s))] :=
      funext fun l => by fin_cases l <;> rfl
    exact LinearIndependent.of_comp I.toLinearMap (h2 ▸ h1)

variable [IsManifold 𝓘(ℝ, E) ∞ X] {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {a : ι → Rˣ} {z : R} {Φ : ClosedLink F → V}

include hi in
/-- The class of the boundary, in terms of closed curves. -/
theorem boundaryClass_eq (hΦ : IsSkeinValue part a z Φ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hγ : IsBoundaryLoops γ) (hc : ∀ j s, i (c j s) = u.toFun (γ j s))
    (h : IsCurvesIn F (fun j s => (c j s : R3)) fun j s => C.direction q (c j s)) :
    C.boundaryClass Φ q u = Φ ⟨closedCurves _ _, h.isSurfaceTangle⟩ := by
  have h1 : IsBoundaryLink i (fun m => C.direction q m) u.toFun
      ⟨closedCurves _ _, h.isSurfaceTangle⟩ :=
    ⟨γ, fun j => ⟨(hγ.1 j).1, fun s => ((hγ.1 j).2 s).1⟩, fun j s => ((hγ.1 j).2 s).2, hγ.2,
      fun j s => ⟨c j s, hc j s, rfl, rfl⟩⟩
  have h2 : ∃ D, IsBoundaryLink i (fun m => C.direction q m) u.toFun D := ⟨_, h1⟩
  have hi' := hi.contMDiff.mdifferentiable (by simp)
  have hi1 := hi.isEmbedding.injective
  have hi2 := hi.isImmersion.injective_mfderiv (by simp)
  have hu' := hu.mdifferentiable (by simp)
  rw [boundaryClass, dif_pos h2]
  exact hΦ.isotopic _ _ (AnnulusLoop.isotopic_of_points_eq _ _
    ((h2.choose_spec.points_eq hi' hi1 hi2 hu').trans (h1.points_eq hi' hi1 hi2 hu').symm))

end ChainSystem

end BareCurves
