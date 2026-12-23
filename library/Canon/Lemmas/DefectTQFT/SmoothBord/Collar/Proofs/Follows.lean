/-
The smoothed coordinates of a triangulated bordism follow those with a prism over an end.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Collar.Proofs.Prism
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.GrowthParts

/-!
# Families that follow a triangulation with a prism over an end

Glue the prism over an end to a triangulated bordism inside this bordism, and give the two copies of
each vertex of the end the same number. The smoothed coordinates of the given triangulation follow
the coordinates of the new one with these numbers.

## Main results

* `DefectTQFT.SmoothedBordism.IsGlued.followsAt_left`,
  `DefectTQFT.SmoothedBordism.IsGlued.followsAt_right`
-/

open Set Topology Function Manifold TriangulationB
open scoped Manifold ContDiff

/-- The sums over equal numbers on the prism, if the two copies of each vertex have equal ones. -/
theorem FunOnFinite.linearMap_prismProj {n : ℕ} (z : Fin (n + n) → ℝ) :
    linearMap ℝ ℝ (prismProj n) z = prismBase z := by
  funext i
  rw [linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_add]
  simp only [prismProj_castAdd, prismProj_natAdd, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    prismBase]

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y Q : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {r : SmoothedTriangulation Q}
  {u v : SmoothedBordism W s t}
  {ρ : Fin v.toTriangulation.numVertices → Fin u.toTriangulation.numVertices} {x : W.carrier}

/-- The smoothed coordinates of `u` follow those of a triangulation made of `u` and a prism over a
subcomplex, if they are constant along the prism. -/
theorem followsAt_of_isPiece
    {ι : Fin r.toTriangulation.numVertices → Fin u.toTriangulation.numVertices} (hι : Injective ι)
    {k : W.carrier → W.carrier} {j : (BordismB.cylinder Q).carrier → W.carrier}
    {g : Fin u.toTriangulation.numVertices → Fin v.toTriangulation.numVertices}
    {h : Fin r.prism.toTriangulation.numVertices → Fin v.toTriangulation.numVertices}
    (hg : v.toTriangulation.IsPiece u.toTriangulation k g)
    (hh : v.toTriangulation.IsPiece r.prism.toTriangulation j h) (hk : IsClosedEmbedding k)
    (hj : IsClosedEmbedding j) (hkj : range k ∪ range j = univ)
    (huk : ∀ y, u.coord (k y) = u.coord y)
    (huj : ∀ z, u.coord (j z) = extend ι (r.coord (BordismB.cylinderDiffeomorph Q z).2) 0)
    (hρ : ∀ i, ρ (g i) = i) (hρ' : ∀ i, ρ (h i) = ι (prismProj _ i))
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) :
    FollowsAt (𝓡∂ (m + 1)) (coordinates v.toTriangulation) ρ (smoothingError m) u.coord x where
  toGrowsWithAt := by
    refine hg.growsWithAt hh hk hj hkj (fun y _ => ?_) fun z _ => ?_
    · rw [show ρ ∘ g = id from funext hρ, show u.coord ∘ k = u.coord from funext huk]
      exact u.isOfClass.growsWithAt_of_isSmoothedAt (smoothingError_pos m)
        ((u.isSmoothed.contMDiff y).of_le (by simp)) (u.isSmoothed.isSmoothedAt y)
    · have h1 := r.isOfClass.growsWithAt_of_isSmoothedAt (smoothingError_pos m)
        ((r.isSmoothed.contMDiff _).of_le (by simp)) (r.isSmoothed.isSmoothedAt
          (BordismB.cylinderDiffeomorph Q z).2)
      convert (h1.extend hι).comp (Ψ := coordinates r.prism.toTriangulation) (q := prismProj _)
        (f := fun z => (BordismB.cylinderDiffeomorph Q z).2)
        (continuous_snd.comp (BordismB.cylinderDiffeomorph Q).continuous).continuousAt
        (fun z => (FunOnFinite.linearMap_prismProj _).trans (prismBase_coordinates _ z))
        fun v => coordinates_nonneg _ v using 1
      · exact funext hρ'
      · exact funext huj
  isLipschitzAt := ((u.isSmoothed.contMDiff x).of_le (by simp)).isLipschitzAt hx

/-- The coordinates follow those with the prism over the source. -/
theorem IsGlued.followsAt_left {j₁ : (BordismB.cylinder X).carrier → W.carrier}
    {j₂ : W.carrier → W.carrier} {g₁ : _} {g₂ : _} (h : v.IsGlued s.prism u j₁ j₂ g₁ g₂)
    (hG : BordismB.IsGluing (BordismB.cylinder X) W W j₁ j₂)
    (h₁ : ∀ z, u.coord (j₁ z) =
      extend u.inVertex (s.coord (BordismB.cylinderDiffeomorph X z).2) 0)
    (h₂ : ∀ y, u.coord (j₂ y) = u.coord y) (hρ₁ : ∀ k, ρ (g₁ k) = u.inVertex (prismProj _ k))
    (hρ₂ : ∀ r, ρ (g₂ r) = r) (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) :
    FollowsAt (𝓡∂ (m + 1)) (coordinates v.toTriangulation) ρ (smoothingError m) u.coord x :=
  followsAt_of_isPiece u.strictMono_inVertex.injective h.isAmalgam.isPiece₁ h.isAmalgam.isPiece₀
    (hG.continuous_right.isClosedEmbedding hG.injective_right)
    (hG.continuous_left.isClosedEmbedding hG.injective_left)
    ((union_comm _ _).trans hG.range_union) h₂ h₁ hρ₂ hρ₁ hx

/-- The coordinates follow those with the prism over the target. -/
theorem IsGlued.followsAt_right {j₁ : W.carrier → W.carrier}
    {j₂ : (BordismB.cylinder Y).carrier → W.carrier} {g₁ : _} {g₂ : _}
    (h : v.IsGlued u t.prism j₁ j₂ g₁ g₂)
    (hG : BordismB.IsGluing W (BordismB.cylinder Y) W j₁ j₂) (h₁ : ∀ y, u.coord (j₁ y) = u.coord y)
    (h₂ : ∀ z, u.coord (j₂ z) =
      extend u.outVertex (t.coord (BordismB.cylinderDiffeomorph Y z).2) 0)
    (hρ₁ : ∀ r, ρ (g₁ r) = r) (hρ₂ : ∀ k, ρ (g₂ k) = u.outVertex (prismProj _ k))
    (hx : (𝓡∂ (m + 1)).IsInteriorPoint x) :
    FollowsAt (𝓡∂ (m + 1)) (coordinates v.toTriangulation) ρ (smoothingError m) u.coord x :=
  followsAt_of_isPiece u.strictMono_outVertex.injective h.isAmalgam.isPiece₀ h.isAmalgam.isPiece₁
    (hG.continuous_left.isClosedEmbedding hG.injective_left)
    (hG.continuous_right.isClosedEmbedding hG.injective_right) hG.range_union h₁ h₂ hρ₁ hρ₂ hx

end DefectTQFT.SmoothedBordism
