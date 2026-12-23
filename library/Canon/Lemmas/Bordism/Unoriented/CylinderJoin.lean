/-
Which points of the two ends the unoriented bordism attached to a diffeomorphism joins.
-/
import Canon.Lemmas.Bordism.Unoriented.Cylinder

/-!
# The unoriented bordism attached to a diffeomorphism joins each point to its image

The bordism attached to a diffeomorphism `f : M ≃ N` of closed manifolds is the cylinder
`[0, 1] × M` whose outgoing end is read through `f`.  Its segment `[0, 1] × {x}` runs from the
point `x` of the incoming end to the point `f x` of the outgoing end, so the point `x` of the
incoming end lies in the connected component of exactly those points `y` of the outgoing end
which lie in the component of `f x` in `N`.  Equivalent bordisms join the same points, so the
same holds for every bordism equivalent to the one attached to `f`.

## Main results

* `Unoriented.BordismB.Equiv.outCollar_mem_connectedComponent_iff`: equivalent bordisms join the
  same points of their ends.
* `Unoriented.BordismB.cylinderDiffeomorph_ofDiffeo_outCollar_zero`: the outgoing end of the
  bordism attached to `f` is `{1} × M`, read through `f`.
* `Unoriented.BordismB.ofDiffeo_outCollar_mem_connectedComponent_iff`: the bordism attached to
  `f` joins `x` to `y` exactly when `y` lies in the component of `f x`.
* `Unoriented.BordismB.Equiv.outCollar_mem_connectedComponent_iff_of_ofDiffeo`: the same for
  every bordism equivalent to it.
-/

namespace Unoriented

open scoped ContDiff Manifold
open Set Manifold

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- Equivalent bordisms join the same points of their ends: the point `y` of the outgoing end
lies in the connected component of the point `x` of the incoming end in the one exactly when it
does in the other. -/
theorem Equiv.outCollar_mem_connectedComponent_iff {W W' : BordismB M N} (h : W.Equiv W')
    (x : M.carrier) (y : N.carrier) :
    W.outCollar (halfLineMk 0, y) ∈ connectedComponent (W.inCollar (halfLineMk 0, x)) ↔
      W'.outCollar (halfLineMk 0, y) ∈ connectedComponent (W'.inCollar (halfLineMk 0, x)) := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have h₁ : ψ (W.inCollar (halfLineMk 0, x)) = W'.inCollar (halfLineMk 0, x) :=
    hin (halfLineMk 0, x) (by simpa [halfLineMk] using hε)
  have h₂ : ψ (W.outCollar (halfLineMk 0, y)) = W'.outCollar (halfLineMk 0, y) :=
    hout (halfLineMk 0, y) (by simpa [halfLineMk] using hδ)
  constructor
  · intro hy
    have := ψ.continuous.image_connectedComponent_subset _ ⟨_, hy, rfl⟩
    rwa [h₁, h₂] at this
  · intro hy
    have := ψ.symm.continuous.image_connectedComponent_subset _ ⟨_, hy, rfl⟩
    rwa [← h₁, ← h₂, ψ.symm_apply_apply, ψ.symm_apply_apply] at this

variable (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The incoming end of the bordism attached to `f : M ≃ N` is `{0} × M`: the in-collar sends
`(0, x)` to `(0, x)`. -/
theorem cylinderDiffeomorph_ofDiffeo_inCollar_zero (x : M.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f).inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) :=
  cylinderDiffeomorph_inCollar_zero x

/-- The outgoing end of the bordism attached to `f : M ≃ N` is `{1} × M`, parametrised by `N`
through `f`: the out-collar sends `(0, y)` to `(1, f⁻¹ y)`. -/
theorem cylinderDiffeomorph_ofDiffeo_outCollar_zero (y : N.carrier) :
    cylinderDiffeomorph M ((ofDiffeo f).outCollar (halfLineMk 0, y)) =
      (⟨1, by simp⟩, f.symm y) :=
  cylinderDiffeomorph_outCollar_zero (f.symm y)

/-- In the bordism attached to a diffeomorphism `f : M ≃ N`, the segment over a point `x` of `M`
joins the point `x` of the incoming end to the point `f x` of the outgoing end. -/
theorem ofDiffeo_outCollar_apply_mem_connectedComponent (x : M.carrier) :
    (ofDiffeo f).outCollar (halfLineMk 0, f x) ∈
      connectedComponent ((ofDiffeo f).inCollar (halfLineMk 0, x)) := by
  let e := cylinderDiffeomorph M
  let γ : Icc (0 : ℝ) 1 → (cylinder M).carrier := fun t => e.symm (t, x)
  have hγ : Continuous γ := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : γ ⟨0, by simp⟩ = (ofDiffeo f).inCollar (halfLineMk 0, x) :=
    e.injective ((e.apply_symm_apply _).trans (cylinderDiffeomorph_inCollar_zero x).symm)
  have h1 : γ ⟨1, by simp⟩ = (ofDiffeo f).outCollar (halfLineMk 0, f x) :=
    e.injective ((e.apply_symm_apply _).trans
      (((cylinderDiffeomorph_ofDiffeo_outCollar_zero f (f x)).trans
        (congrArg (Prod.mk _) (f.symm_apply_apply x))).symm))
  have := (isPreconnected_range hγ).subset_connectedComponent ⟨⟨0, by simp⟩, h0⟩
    ⟨⟨1, by simp⟩, rfl⟩
  rwa [h1] at this

/-- The bordism attached to a diffeomorphism `f : M ≃ N` joins the point `x` of its incoming end
to the point `y` of its outgoing end exactly when `y` lies in the connected component of `f x`
in `N`. -/
theorem ofDiffeo_outCollar_mem_connectedComponent_iff (x : M.carrier) (y : N.carrier) :
    (ofDiffeo f).outCollar (halfLineMk 0, y) ∈
        connectedComponent ((ofDiffeo f).inCollar (halfLineMk 0, x)) ↔
      y ∈ connectedComponent (f x) := by
  let e := cylinderDiffeomorph M
  constructor
  · intro hy
    have hπ : Continuous fun w : (cylinder M).carrier => f (e w).2 :=
      f.continuous.comp (continuous_snd.comp e.continuous)
    have := hπ.image_connectedComponent_subset _ ⟨_, hy, rfl⟩
    have h0 : e ((ofDiffeo f).inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) :=
      cylinderDiffeomorph_inCollar_zero x
    have h1 : e ((ofDiffeo f).outCollar (halfLineMk 0, y)) = (⟨1, by simp⟩, f.symm y) :=
      cylinderDiffeomorph_ofDiffeo_outCollar_zero f y
    simpa only [h0, h1, f.apply_symm_apply] using this
  · intro hy
    have hι : Continuous fun z : N.carrier => (ofDiffeo f).outCollar (halfLineMk 0, z) :=
      (ofDiffeo f).isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)
    have := hι.image_connectedComponent_subset _ ⟨_, hy, rfl⟩
    rwa [connectedComponent_eq (ofDiffeo_outCollar_apply_mem_connectedComponent f x)]

variable {f}

/-- A bordism equivalent to the one attached to a diffeomorphism `f : M ≃ N` joins the point `x`
of its incoming end to the point `y` of its outgoing end exactly when `y` lies in the connected
component of `f x` in `N`. -/
theorem Equiv.outCollar_mem_connectedComponent_iff_of_ofDiffeo {W : BordismB M N}
    (h : W.Equiv (ofDiffeo f)) (x : M.carrier) (y : N.carrier) :
    W.outCollar (halfLineMk 0, y) ∈ connectedComponent (W.inCollar (halfLineMk 0, x)) ↔
      y ∈ connectedComponent (f x) :=
  (h.outCollar_mem_connectedComponent_iff x y).trans
    (ofDiffeo_outCollar_mem_connectedComponent_iff f x y)

end BordismB

end

end Unoriented
