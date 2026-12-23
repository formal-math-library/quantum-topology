/-
The classes of the connected surfaces of genus `g` with `n` boundary circles.
-/
import Canon.Bordism.LoopSurface
import Canon.Lemmas.Bordism.ConnectedClassification

/-!
# The connected surfaces of genus `g` with `n` boundary circles

The class `BordismB.loopSurface g n` is glued from a disc, `g` handles and reversed pairs of
pants.  This file records that it is the class of every connected surface of genus `g` whose
boundary is `n` standard circles, and that relabelling the boundary circles by an
orientation-preserving diffeomorphism does not change it.

## Main results

* `BordismB.loopSurface_comp_ofDiffeo`: the class is unchanged by relabelling the boundary.
* `BordismB.eq_loopSurface_of_compCount_eq_one`, `BordismB.Hom.mk_eq_loopSurface`: a connected
  bordism of genus `g` from the empty manifold to `n` standard circles has class
  `loopSurface g n`.
* `BordismB.compCount_loopSurface`, `BordismB.genusSum_loopSurface`: the class has one component,
  of genus `g`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- **The class of the connected surfaces of genus `g` with `n` boundary circles is unchanged by
relabelling the boundary** along an orientation-preserving diffeomorphism of the `n` circles,
which may permute them. -/
theorem loopSurface_comp_ofDiffeo (g : ℕ) : ∀ (n : ℕ)
    (f : (BraidRep.tensorPow circle n).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      (BraidRep.tensorPow circle n).carrier)
    (hf : (BraidRep.tensorPow circle n).orientation.Preserves
      (BraidRep.tensorPow circle n).orientation f),
    (loopSurface g n).comp (Hom.ofDiffeo f hf) = loopSurface g n
  | 0, f, hf => by
    have h : Hom.ofDiffeo f hf = Hom.id (BraidRep.tensorPow circle 0) :=
      (Hom.ofDiffeo_congr hf (preserves_refl _) fun y =>
        isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) y).trans
          (Hom.ofDiffeo_refl _)
    rw [h]
    exact Category.comp_id (closedSurface g)
  | n + 1, f, hf =>
    hspider_comp_hom_of_isGeometric g n (isGeometric_isoOfDiffeo f hf)

/-- **A class of connected surfaces with boundary `n` standard circles is `loopSurface g n`**,
where `g` is the genus of its surfaces. -/
theorem eq_loopSurface_of_compCount_eq_one {n : ℕ}
    (t : 𝟙_ (ClosedOrientedManifold 1) ⟶ BraidRep.tensorPow circle n)
    (hc : Hom.compCount t = 1) : t = loopSurface (Hom.genusSum t) n := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep t
  rcases (isHandledForest_mk W).eq_of_compCount.2 hc with ⟨k, φ, hφ, e⟩ | ⟨ψ, hψ, e⟩
  · have hk : k + 1 = n := by
      have h := hφ.card_circles_eq
      rwa [card_circles_tensorPow_circle, card_circles_tensorPow_circle] at h
    subst hk
    exact e.trans (hspider_comp_hom_of_isGeometric _ k hφ)
  · have hn : n = 0 := by
      have h := hψ.card_circles_eq
      rw [card_circles_unit, card_circles_tensorPow_circle] at h
      exact h.symm
    subst hn
    obtain ⟨d, hd, rfl⟩ := hψ
    exact e.trans (loopSurface_comp_ofDiffeo _ 0 d hd)

/-- **Every connected surface of genus `g` with `n` boundary circles has the class
`loopSurface g n`**: a connected bordism from the empty manifold to `n` standard circles all of
whose components have genus `g` is equivalent to the disc followed by `g` handles and the
reversed pairs of pants. -/
theorem Hom.mk_eq_loopSurface {n : ℕ} (W : BordismB (ClosedOrientedManifold.empty 1)
    (BraidRep.tensorPow circle n)) [ConnectedSpace W.carrier] {g : ℕ}
    (hg : ∀ c, genus W c = g) : Hom.mk W = loopSurface g n := by
  have hc : Hom.compCount (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ _) = 1 :=
    (Hom.compCount_mk W).trans (card_connectedComponents_eq_one W)
  have hs : Hom.genusSum (Hom.mk W : 𝟙_ (ClosedOrientedManifold 1) ⟶ _) = g := by
    rw [Hom.genusSum_mk, Finset.sum_congr rfl fun c _ => hg c, Finset.sum_const,
      Finset.card_univ, card_connectedComponents_eq_one W, one_smul]
  have key := eq_loopSurface_of_compCount_eq_one _ hc
  rwa [hs] at key

/-- The surfaces of the class `loopSurface g n` are connected. -/
theorem compCount_loopSurface (g : ℕ) : ∀ n : ℕ, Hom.compCount (loopSurface g n) = 1
  | 0 => compCount_closedSurface g
  | n + 1 => compCount_hspider g n

/-- The surfaces of the class `loopSurface g n` have genus `g`. -/
theorem genusSum_loopSurface (g : ℕ) : ∀ n : ℕ, Hom.genusSum (loopSurface g n) = g
  | 0 => genusSum_closedSurface g
  | n + 1 => genusSum_hspider g n

end BordismB
