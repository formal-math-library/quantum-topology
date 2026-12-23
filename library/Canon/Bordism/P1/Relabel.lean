/-
Relabelling the ends of a bordism with p₁-structure.
-/
import Canon.Bordism.Relabel
import Canon.Lemmas.Bordism.P1.EndVector
import Canon.Lemmas.Manifold.Orientation.Diffeomorph

/-!
# Relabelling the ends of a bordism with `p₁`-structure

A diffeomorphism that carries the orientation and the `p₁`-structure of one surface to those of
another changes the parametrisation of an end of a bordism with `p₁`-structure.

## Main definitions

* `BordismB.P1Surface.Preserves M N f`: the diffeomorphism `f` carries both structures of `M` to
  those of `N`.
* `BordismB.P1Cobordism.relabelIn W f hf`, `BordismB.P1Cobordism.relabelOut W g hg`: the bordism `W`
  with the incoming or outgoing end read through a diffeomorphism.
-/

open Manifold
open scoped ContDiff

noncomputable section

namespace BordismB

/-- The diffeomorphism `f` carries the orientation and the `p₁`-structure of the surface `M` to
those of `N`; the stabilising line is kept. -/
structure P1Surface.Preserves (M N : P1Surface)
    (f : M.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.manifold.carrier) : Prop where
  orientation : M.manifold.orientation.Preserves N.manifold.orientation f
  p1Structure : ∀ (y : M.manifold.carrier) (u : (Fin 1 → ℝ) × TangentSpace (𝓡 2) y),
    N.p1Structure.toFun (f y) (u.1, mfderiv (𝓡 2) (𝓡 2) f y u.2) = M.p1Structure.toFun y u

namespace P1Surface.Preserves

variable {M N P : P1Surface} {f : M.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N.manifold.carrier}
  {g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ P.manifold.carrier}

/-- The identity carries a `p₁`-structure to itself. -/
theorem refl (M : P1Surface) : M.Preserves M (Diffeomorph.refl (𝓡 2) M.manifold.carrier ∞) where
  orientation := Orientation.Preserves.id _
  p1Structure y u := by
    change M.p1Structure.toFun y (u.1, mfderiv (𝓡 2) (𝓡 2) id y u.2) = _
    rw [mfderiv_id]
    rfl

/-- The inverse carries the `p₁`-structure back. -/
theorem symm (hf : M.Preserves N f) : N.Preserves M f.symm where
  orientation := hf.orientation.diffeomorph_symm
  p1Structure y u := by
    rw [← hf.p1Structure]
    have h := mfderiv_comp y (f.mdifferentiable (by simp) (f.symm y))
      (f.symm.mdifferentiable (by simp) y)
    have hid : f ∘ f.symm = id := funext f.apply_symm_apply
    refine congrArg (fun v : TangentBundle (𝓡 2) N.manifold.carrier =>
      N.p1Structure.toFun v.proj (u.1, v.2)) (a₂ := ⟨y, u.2⟩)
      (a₁ := ⟨f (f.symm y), mfderiv (𝓡 2) (𝓡 2) f (f.symm y)
        (mfderiv (𝓡 2) (𝓡 2) f.symm y u.2)⟩) (Bundle.TotalSpace.ext (f.apply_symm_apply y)
        (heq_of_eq ?_))
    rw [hid, mfderiv_id] at h
    exact (DFunLike.congr_fun h u.2).symm

/-- A composite carries the `p₁`-structure along. -/
theorem trans (hf : M.Preserves N f) (hg : N.Preserves P g) : M.Preserves P (f.trans g) where
  orientation := hf.orientation.diffeomorph_trans hg.orientation
  p1Structure y u := by
    rw [← hf.p1Structure, ← hg.p1Structure]
    exact congrArg (fun v => P.p1Structure.toFun (g (f y)) (u.1, v)) (DFunLike.congr_fun
      (mfderiv_comp y (g.mdifferentiable (by simp) (f y)) (f.mdifferentiable (by simp) y)) u.2)

end P1Surface.Preserves

namespace P1Cobordism

variable {M M' N N' : P1Surface}

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M'` to `N` through a diffeomorphism
`f : M' ≃ M` that carries the `p₁`-structures: the in-collar becomes
`(t, x) ↦ W.inCollar (t, f x)`. -/
def relabelIn (W : P1Cobordism M N) (f : M'.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.manifold.carrier)
    (hf : M'.Preserves M f) : P1Cobordism M' N where
  bordism := W.bordism.relabelIn f hf.orientation
  p1Structure := W.p1Structure
  restrict_inCollar y u := by
    rw [← hf.p1Structure, ← W.restrict_inCollar]
    exact congrArg (fun v => W.p1Structure.toFun _ (0, v)) (stableEndMap_comp_prodMap 1 y
      (W.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
      (f.mdifferentiable (by simp) y) u)
  restrict_outCollar := W.restrict_outCollar

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M` to `N'` through a diffeomorphism
`g : N ≃ N'` that carries the `p₁`-structures: the out-collar becomes
`(t, y) ↦ W.outCollar (t, g⁻¹ y)`. -/
def relabelOut (W : P1Cobordism M N) (g : N.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ N'.manifold.carrier)
    (hg : N.Preserves N' g) : P1Cobordism M N' where
  bordism := W.bordism.relabelOut g hg.orientation
  p1Structure := W.p1Structure
  restrict_inCollar := W.restrict_inCollar
  restrict_outCollar y u := by
    rw [← hg.symm.p1Structure, ← W.restrict_outCollar]
    exact congrArg (fun v => W.p1Structure.toFun _ (0, v)) (stableEndMap_comp_prodMap (-1) y
      (W.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
      (g.symm.mdifferentiable (by simp) y) u)

end P1Cobordism

end BordismB
