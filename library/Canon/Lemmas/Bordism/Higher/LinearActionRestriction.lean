/-
The action of the general linear group on framed bordisms as a functor to module objects.
-/
import Canon.Lemmas.Bordism.Higher.LinearAction

/-!
# The general linear group acting on framed bordisms, on graphs and on orthogonal matrices

A simplex of tuples of framed bordisms consists of the graphs of the framings. This file says
what the action of `GL(n, ℝ)` on framed bordisms does to the graphs, and that the restriction of
the action along the inclusion of `O(n)` is the action of `O(n)`.

## Main results

* `HigherBord.PBordFrGamma.mem_glMod_smul_graph`: the graphs of the framings after the action.
* `HigherBord.PBordFrGamma.glMod_comp_comap_orthogonalToGL`: the restriction to `O(n)`.
-/

open CategoryTheory Opposite Bundle

namespace HigherBord

/-- The action of the general linear group on framed bordisms extends the action of the
orthogonal group: restricted along the homomorphism from the simplicial group of `O(n)` to that
of `GL(n, ℝ)`, it is the action of `O(n)`, as functors to module objects. -/
theorem PBordFrGamma.glMod_comp_comap_orthogonalToGL (n d : ℕ) :
    PBordFrGamma.glMod n d ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.comap (orthogonalToGL n)) =
      PBordFrGamma.mod n d :=
  rfl

/-- The action of the general linear group on the graphs of framings: the framing of the changed
bordism over the parameter `s` takes the value `e` at a tangent vector exactly when the framing
of the given bordism takes the value `(γ s)⁻¹ e` there. -/
theorem PBordFrGamma.mem_glMod_smul_graph (n d : ℕ) (m : HigherCat.SegalGamma)
    (K : (Fin d → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (γ : C(ExtSimplex L.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) (i : Fin _)
    (z : GraphInf (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      d L.unop.len) :
    z ∈ ((((PBordFrGamma.glMod n d).obj m).obj K).mod.smul.app L (γ, p)).1.2 i ↔
      (z.1, ⟨z.2.proj, generalLinearEquiv (γ z.1.1.2.2)⁻¹ z.2.snd⟩) ∈ p.1.2 i := by
  have h1 : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      generalLinearEquiv g⁻¹ (generalLinearEquiv g v) = v := fun g v => by
    rw [← generalLinearEquiv_mul, inv_mul_cancel, generalLinearEquiv_one]
  have h2 : ∀ (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)),
      generalLinearEquiv g (generalLinearEquiv g⁻¹ v) = v := fun g v => by
    rw [← generalLinearEquiv_mul, mul_inv_cancel, generalLinearEquiv_one]
  constructor
  · rintro ⟨z', hz', rfl⟩
    convert hz' using 1
    exact Prod.ext rfl (congrArg (TotalSpace.mk z'.2.proj) (h1 (γ z'.1.1.2.2) z'.2.snd))
  · intro hz
    exact ⟨_, hz, Prod.ext rfl (congrArg (TotalSpace.mk z.2.proj) (h2 (γ z.1.1.2.2) z.2.snd))⟩

end HigherBord
