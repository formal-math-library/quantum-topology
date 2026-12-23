/-
The signature of sums with the complex projective plane.
-/
import Canon.Bordism.ProjectivePlaneStable
import Canon.Lemmas.Bordism.GluckCriterion.ClosedModels
import Canon.Lemmas.Bordism.SumSignature
import Canon.Lemmas.Kirby.ProjectivePlaneSignature
import Canon.Lemmas.Manifold.SignatureDiffeomorph
import Canon.Lemmas.Manifold.SignatureExistsUnique
import Canon.Lemmas.Manifold.SignatureNeg

/-!
# Sums with the projective plane and the signature

A sum with the plane in its complex orientation adds one to the signature of a closed
four-manifold, and one with the opposite orientation takes one away.

## Main results

* `BordismB.IsProjectivePlaneSum.isSignature_eq_add`: one sum.
* `BordismB.IsProjectivePlaneStablyDiffeomorphic.isSignature_eq`: `CP²`-stably diffeomorphic
  closed four-manifolds have the same signature.
-/

open Metric Module
open Kirby (ProjectivePlane)
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {W W' : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}

/-- A closed four-manifold has a signature. -/
theorem exists_isSignature_closed
    (W : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)) :
    ∃ s : ℤ, Manifold.IsSignature 1 W.orientation s :=
  (Manifold.existsUnique_isSignature (k := 1) (by simp) W.orientation).exists

/-- Diffeomorphic closed bordisms have the same signature. -/
theorem Equiv.isSignature {s : ℤ} (h : W.Equiv W') (hs : Manifold.IsSignature 1 W.orientation s) :
    Manifold.IsSignature 1 W'.orientation s :=
  let ⟨φ, hφ, _⟩ := h
  hs.map_diffeomorph φ hφ rfl

/-- The model of the plane with an orientation has the signature of that orientation. -/
theorem isSignature_projectivePlaneModel {o : Manifold.Orientation (𝓡 4) ProjectivePlane} {s : ℤ}
    (h : Manifold.IsSignature 1 o s) :
    Manifold.IsSignature 1 (projectivePlaneModel o).orientation s :=
  h.map_diffeomorph (projectivePlaneModelDiffeo o).symm
    (preserves_projectivePlaneModelDiffeo o).diffeomorph_symm (by simp)

/-- A sum with the plane adds the signature of its orientation. -/
theorem IsProjectivePlaneSum.isSignature_eq_add
    {o : Manifold.Orientation (𝓡 4) ProjectivePlane} (h : IsProjectivePlaneSum o W W')
    {σ s s' : ℤ} (hσ : Manifold.IsSignature 1 o σ)
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s' = s + σ := by
  obtain ⟨S, ψ, hψ, hsum⟩ := h
  exact hsum.isSignature_eq_add hs
    (hσ.map_diffeomorph ψ.symm hψ.diffeomorph_symm (by simp)) hs'

/-- Sums with `n` planes add `n` times the signature of their orientation. -/
theorem IsProjectivePlaneSums.isSignature_eq_add
    {o : Manifold.Orientation (𝓡 4) ProjectivePlane} {σ : ℤ}
    (hσ : Manifold.IsSignature 1 o σ) :
    ∀ {n : ℕ} {W V : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)},
      IsProjectivePlaneSums o n W V → ∀ {s s' : ℤ}, Manifold.IsSignature 1 W.orientation s →
        Manifold.IsSignature 1 V.orientation s' → s' = s + n * σ
  | 0, W, V, h, s, s', hs, hs' => by
    simpa using hs'.eq_of_compactSpace (Equiv.isSignature h hs)
  | n + 1, W, V, ⟨U, hU, hUV⟩, s, s', hs, hs' => by
    obtain ⟨u, hu⟩ := exists_isSignature_closed U
    rw [hUV.isSignature_eq_add hσ hu hs',
      IsProjectivePlaneSums.isSignature_eq_add hσ hU hs hu]
    push_cast
    ring

/-- **`CP²`-stably diffeomorphic closed four-manifolds have the same signature.** -/
theorem IsProjectivePlaneStablyDiffeomorphic.isSignature_eq
    (h : W.IsProjectivePlaneStablyDiffeomorphic W') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs' : Manifold.IsSignature 1 W'.orientation s') : s = s' := by
  obtain ⟨n, m, U, V, U', V', a, b, c, d, e⟩ := h
  obtain ⟨u, hu⟩ := exists_isSignature_closed U
  obtain ⟨u', hu'⟩ := exists_isSignature_closed U'
  obtain ⟨v, hv⟩ := exists_isSignature_closed V
  have hp := ProjectivePlane.isSignature_orientation
  have h₁ := a.isSignature_eq_add hp hs hu
  have h₂ := b.isSignature_eq_add hp.neg_orientation hu hv
  have h₃ := c.isSignature_eq_add hp hs' hu'
  have h₄ := d.isSignature_eq_add hp.neg_orientation hu' (e.isSignature hv)
  linarith

end BordismB
