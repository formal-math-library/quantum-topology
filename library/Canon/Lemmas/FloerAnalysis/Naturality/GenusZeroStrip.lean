/-
Strips in the symmetric product of genus zero.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.Lemmas.HeegaardFloer.PointModel
import Mathlib.Tactic

/-!
# Strips in genus zero

The zero-fold symmetric product is a point, so every family over the strip is regular there.

## Main results

* `FloerAnalysis.GenusZeroStrip.isRegularStripFamily`: every family is regular.
-/

open scoped Manifold ContDiff

open HeegaardFloer Set

namespace FloerAnalysis.GenusZeroStrip

/-- A function with values in a space of one point converges at both ends. -/
theorem convergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Subsingleton F]
    (f : ℝ × ℝ → F) (l : ℝ → F) (σ : ℤˣ) : ConvergesAtEnd f l σ := fun _ =>
  ⟨1, one_pos, 0, 0, fun _ _ _ => by simp [Subsingleton.elim (fun q => f q - l q.1) 0]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  (a b : Fin 0 → Set S) (K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))

/-- On the zero-fold symmetric product every family is regular: the one strip has the operator
between spaces of zero. -/
theorem isRegularStripFamily : IsRegularStripFamily a b K := by
  have : Subsingleton ((Fin 0 → ℂ) →L[ℝ] Fin 0 → ℂ) :=
    ⟨fun f g => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _⟩
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  refine ⟨fun x hx y hy φ u ⟨_, hW, hq, _⟩ => ?_, fun x _ y _ φ _ => ?_⟩
  · refine ⟨(fun _ => x, fun _ => 0, fun _ => 0, fun _ => 0), ⟨⟨u, hW, hq,
        fun _ _ => Subsingleton.elim _ _⟩, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      contMDiffOn_of_subsingleton, contDiffOn_const, fun t => ⟨?_, ?_⟩, ?_, ?_⟩,
      fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _,
      fun f hf => ⟨0, ⟨⟨fun _ _ => rfl, contDiffOn_const, fun n => ⟨1, one_pos, 0, fun p _ => by
        simp⟩⟩, fun _ => ⟨fun k => k.elim0, fun k => k.elim0⟩⟩, Subsingleton.elim _ _⟩⟩
    · exact Subset.antisymm (fun v _ => ⟨fun _ => x, contMDiff_const,
        range_subset_iff.2 fun _ => hx.1, Subsingleton.elim _ _,
        Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩) fun v _ => ⟨0, fun k => k.elim0,
          Subsingleton.elim _ _⟩
    · exact Subset.antisymm (fun v _ => ⟨fun _ => x, contMDiff_const,
        range_subset_iff.2 fun _ => hx.2, Subsingleton.elim _ _,
        Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩) fun v _ => ⟨0, fun k => k.elim0,
          Subsingleton.elim _ _⟩
    iterate 2
      exact ⟨fun _ => 0, fun _ => 0,
        fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
        ⟨0, fun _ _ _ => by
          convert mem_extChartAt_source (I := 𝓘(ℝ, Fin 0 → ℂ)) _
          exact Subsingleton.elim _ _⟩,
        convergesAtEnd _ _ _, convergesAtEnd _ _ _,
        convergesAtEnd _ _ _⟩
  · exact Set.Subsingleton.finite fun u _ u' _ =>
      (PointModel.disk_eq SymmetricProductSpace.mk u).trans
        (PointModel.disk_eq SymmetricProductSpace.mk u').symm

end FloerAnalysis.GenusZeroStrip
