/-
The points over which there are string links.
-/
import Canon.Clasper.StringLink
import Canon.Lemmas.Clasper.SweptLink
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The points over which there are string links

## Main results

* `Clasper.nonempty_stringLink_iff`: there are string links over points exactly if these are
  distinct and lie in the interior of the surface, as in the source.
-/

open Function Set
open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S] {n : ℕ} {x : Fin n → S}

/-- **There are string links over the points `x i` exactly when these are distinct points of the
interior.** -/
theorem nonempty_stringLink_iff :
    Nonempty (StringLink I x) ↔ Injective x ∧ ∀ i, x i ∈ I.interior S := by
  constructor
  · rintro ⟨γ⟩
    refine ⟨fun i j h => (γ.arc_injective ((γ.arc_zero i).trans
      ((congrArg (·, 0) h).trans (γ.arc_zero j).symm))).1, fun i => ?_⟩
    by_contra hi
    rw [← mem_compl_iff, I.compl_interior] at hi
    obtain ⟨f, hf, hf0, hne⟩ := γ.arc_transverse' i 0 (.inl rfl)
    refine hne ((mfderiv_comp 0 (hf.mdifferentiableAt (by simp))
      ((γ.arc_contMDiff i).mdifferentiableAt (by simp))).trans ?_)
    rw [γ.arc_zero i, mfderiv_eq_zero_of_corner hf hf0 hi (.inl rfl)]
    exact ContinuousLinearMap.zero_comp _
  · rintro ⟨hx, hint⟩
    refine ⟨ofPaths (fun i _ => x i) (fun i => contMDiff_const) (fun i j _ h => hx h)
      (fun i _ => hint i) fun i => ?_⟩
    obtain ⟨ρ, -, hρ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) (x i)).mem_iff.1
      ((I.isOpen_interior (n := ∞) (by simp)).mem_nhds (hint i))
    rw [← I.compl_boundary] at hρ
    exact ⟨ρ, ρ.contMDiff, fun y hy => image_eq_zero_of_notMem_tsupport fun h => hρ h hy,
      by simp⟩

end Clasper
