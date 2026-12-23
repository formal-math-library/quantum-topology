import Canon.Geometry.Manifold.Bordism.Haloed

/-!
# The top halation of a haloed bordism has codimension one

The ends of a `HaloedBordism` are asked to carry the second vector of the normal frame of an object
to the normal frame of the bordism (`HaloPair.Hom.IsTopNormalTo`). That frame has one vector: the
bordism has dimension `n + 1` and its top halation dimension `n + 2`.
-/

open Module SmoothManifoldCat

namespace HaloedBordism

variable {n : ℕ} {A B : HaloedObject n}

/-- The top halation of a bordism between objects of dimension `n` has codimension one. -/
theorem codim_top (V : HaloedBordism A B) : V.halo.top.emb.codim = 1 := by
  rw [InteriorEmbedding.codim, V.halo.top.dim_eq, V.finrank_eq]
  omega

/-- A normal frame of a bordism in its top halation is a single vector: one vector is equal to each
member of the frame as soon as it is the first. -/
theorem forall_frame_top_eq_iff (V : HaloedBordism A B) {x : V.W.M}
    (c : Basis (Fin V.halo.top.emb.codim) ℝ (V.halo.top.emb.normalSpace x))
    (w : V.halo.top.emb.normalSpace x) :
    (∀ j, c j = w) ↔ c ⟨0, V.codim_top ▸ Nat.one_pos⟩ = w := by
  refine ⟨fun h => h _, fun h j => ?_⟩
  have hj : j = ⟨0, V.codim_top ▸ Nat.one_pos⟩ := by
    have := j.2
    have := V.codim_top
    exact Fin.ext (by simp only; omega)
  rw [hj, h]

end HaloedBordism
