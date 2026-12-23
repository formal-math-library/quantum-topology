/-
Loops that are powers of simple loops, in the classical skein algebra of point sets.
-/
import Canon.Bridge.Proofs.MarkedSkein.Bracelets
import Canon.Bridge.Proofs.MarkedSkein.ClassicalHom
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Endgame

/-!
# Powers of simple loops in the classical skein algebra

The older theorem on a loop without null segments whose homotopy class is conjugate to a power
of a simple loop, read on the classes of point sets in `MarkedSurface.SkeinAlgebra`.

## Main results

* `Export.Skein.mk_range_eq_aeval_chebyshev`
* `Export.Skein.loopDiagram`
-/

open Set Function Polynomial
open scoped Manifold ContDiff

noncomputable section

namespace Export.Skein

variable {T : Canon.MarkedSurface}

/-- A periodic smooth immersion of the line into the free points whose self-crossings are
transverse double points, as a diagram of one loop. -/
def loopDiagram (c : ℝ → T.carrier)
    (hc : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false) fun _ => c) :
    Canon.MarkedSurface.CurveDiagram T :=
  ⟨1, fun _ => false, fun _ => c, hc⟩


/-- A loop without null segments that is conjugate to a nonzero power of a simple loop which is
not null has as class the Chebyshev polynomial of the class of the simple loop. -/
theorem mk_range_eq_aeval_chebyshev {a g : ℝ → T.carrier}
    (ha : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false) fun _ => a)
    (hg : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false) fun _ => g)
    (hns : ∀ s t, s < t → t ≤ s + 1 → ¬Canon.IsNullSegment T.freePoints a s t)
    (hsimple : ∀ s t, g s = g t → ∃ m : ℤ, t = s + m)
    (hnull : ¬Canon.IsNullSegment T.freePoints g 0 1) {x₀ : T.freePoints}
    (hax : Canon.RunsIn x₀ a univ) (hgx : Canon.RunsIn x₀ g univ) {k : ℤ} (hk : k ≠ 0)
    (hconj : IsConj (Canon.segmentValue x₀ a 0 1) (Canon.segmentValue x₀ g 0 1 ^ k)) :
    _root_.MarkedSurface.SkeinAlgebra.mk (T.marked : Set T.carrier) (range a) =
      aeval (_root_.MarkedSurface.SkeinAlgebra.mk (T.marked : Set T.carrier) (range g))
        (Chebyshev.C ℤ k.natAbs) := by
  set D := loopDiagram a ha
  set E := loopDiagram g hg
  obtain ⟨Φ, hΦ⟩ := Canon.MarkedSurface.exists_classicalHom T
    (fun _ _ h => Canon.MarkedSurface.CurveDiagram.IsIsotopic.ambientIsotopic h)
    (Homeomorph.refl T.carrier) (M := (T.marked : Set T.carrier)) (image_id _)
  have hval : ∀ (F : Canon.MarkedSurface.CurveDiagram T) (i : Fin F.numCurves),
      Φ (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk (F.single i)) =
        _root_.MarkedSurface.SkeinAlgebra.mk (T.marked : Set T.carrier) (F.component i) :=
    fun F i => by
      rw [hΦ, Homeomorph.refl_apply, image_id, Canon.MarkedSurface.CurveDiagram.single_image]
  have h := Canon.MarkedSurface.CurveDiagram.HasNoNullSegment.mk_single_eq_chebyshev
    (D := D) (E := E) (fun _ s t hst hts _ _ => hns s t hst hts) (i := (0 : Fin 1)) rfl
    (j := (0 : Fin 1)) rfl
    (fun i j s _ t _ he => ⟨Subsingleton.elim (α := Fin 1) i j, hsimple s t he⟩)
    hnull hax hgx hk hconj
  have h' := congrArg Φ h
  have hev : Φ (aeval (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk (E.single (0 : Fin 1)))
      (Chebyshev.C ℤ k.natAbs)) = aeval (Φ (Canon.MarkedSurface.ClassicalSkeinAlgebra.mk
        (E.single (0 : Fin 1)))) (Chebyshev.C ℤ k.natAbs) :=
    (aeval_algHom_apply Φ.toIntAlgHom _ _).symm
  replace h' := ((hval D (0 : Fin 1)).symm.trans h').trans hev
  replace h' := h'.trans (congrArg
    (fun z => aeval z (Chebyshev.C ℤ (k.natAbs : ℤ))) (hval E (0 : Fin 1)))
  beta_reduce at h'
  have hr : ∀ c (hc : Canon.MarkedSurface.IsTransverseMulticurve T (fun _ : Fin 1 => false)
      fun _ => c), (loopDiagram c hc).component (0 : Fin 1) = range c := fun c hc => by
    simp [loopDiagram, Canon.MarkedSurface.CurveDiagram.component,
      Canon.MarkedSurface.paramDomain]
  rw [hr, hr] at h'
  exact h'

end Export.Skein
