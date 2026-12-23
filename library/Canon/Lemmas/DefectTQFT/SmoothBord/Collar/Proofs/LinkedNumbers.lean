/-
Smoothed coordinates of a triangulation that follow another one with shared numbers.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.Sandwich
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Separated

/-!
# Two triangulations of a bordism with shared numbers

The smoothed coordinates of two triangulations of a bordism are linked if those of the first one
follow the coordinates of the second one with shared numbers for some vertices.

## Main results

* `DefectTQFT.SmoothedBordism.AreNumbered.areLinked_of_followsAt`
-/

open Set Filter Topology Function Manifold TriangulationB
open FieldTheoryResults.Orbifold (mem_simplex_iff)
open scoped Manifold

namespace DefectTQFT.SmoothedBordism

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
  {s : SmoothedTriangulation X} {t : SmoothedTriangulation Y} {u v : SmoothedBordism W s t} {N : ℕ}
  {e : Fin v.toTriangulation.numVertices → Fin N} {f : Fin u.toTriangulation.numVertices → Fin N}
  {ρ : Fin v.toTriangulation.numVertices → Fin u.toTriangulation.numVertices}

/-- Let the smoothed coordinates of `u` follow the coordinates of `v`, where the vertex `w` of `v`
belongs to the vertex `ρ w` of `u`.  The smoothed coordinates of both are linked if the vertices of
`v` whose number is not that of the vertex of `u` can be ordered suitably. -/
theorem AreNumbered.areLinked_of_followsAt (E : v.AreNumbered u e f)
    (hF : ∀ x ∈ (𝓡∂ (m + 1)).interior W.carrier,
      FollowsAt (𝓡∂ (m + 1)) (coordinates v.toTriangulation) ρ (smoothingError m) u.coord x)
    (hin : ∀ a, ρ (v.inVertex a) = u.inVertex a) (hout : ∀ b, ρ (v.outVertex b) = u.outVertex b)
    (hρ : InjOn ρ {w | e w ≠ f (ρ w)}) {r : Fin v.toTriangulation.numVertices → ℕ}
    (hr : InjOn r {w | e w ≠ f (ρ w)})
    (hstar : ∀ w w' w'', e w ≠ f (ρ w) → e w'' ≠ f (ρ w'') → f (ρ w) = e w' →
      {w', w''} ∈ v.toTriangulation.faces → r w ≤ r w'') :
    AreLinked (𝓡∂ (m + 1)) ((𝓡∂ (m + 1)).interior W.carrier)
      (fun x => extend e (v.coord x) (0 : Fin N → ℝ)) fun x => extend f (u.coord x) 0 := by
  have hε := smoothingError_pos m
  refine (v.isOfClass.areLinked_of_merged hε (fun _ => v.smoothingError_mul_card_le) E.injective
    (e := f ∘ ρ) (fun w hw w' hw' h => hρ hw hw' (E.injective' h)) hr hstar
    v.biUnion_simplex_eq_boundary.symm (fun w hw y hy => ?_)
    (fun x hx => (hF x hx).extend E.injective') (u.contMDiff_extend E.injective').continuous
    (fun x hx => (v.isOfClass.followsAt_of_isSmoothedAt hε hx
      ((v.isSmoothed.contMDiff x).of_le (by simp)) (v.isSmoothed.isSmoothedAt x)).extend
        E.injective) (fun y _ => ?_) (E.eventually_eq.mono fun y hy => hy.1.symm)).symm
  · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (v.biUnion_simplex_eq_boundary.superset hy)
    refine (mem_simplex_iff.1 hyc).2 w fun hwc => hw ?_
    rcases hc with ⟨a, -, rfl⟩ | ⟨a, -, rfl⟩ <;> obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hwc
    · exact (E.inVertex p).trans (congrArg f (hin p).symm)
    · exact (E.outVertex p).trans (congrArg f (hout p).symm)
  · rw [← FunOnFinite.linearMap_eq_extend E.injective, ← map_sub,
      FunOnFinite.linearMap_eq_extend E.injective, E.injective.norm_extend_zero]
    exact (v.isSmoothed.isSmoothedAt y).norm_sub_lt

end DefectTQFT.SmoothedBordism
