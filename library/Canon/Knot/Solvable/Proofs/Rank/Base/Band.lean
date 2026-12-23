/-
The band about the surface of a base knot.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TorusPoint
import Canon.Lemmas.Knot.HalfSolvable.Slice.Proofs.Solvable

/-!
# The band of a base knot

In coordinates of the cut standard torus a Seifert surface has a band that ends on a zero framed
tube of the knot and is the normal push over the part `x ≤ 1/2`, which holds both bands.

Route: `Knot.IsSeifertMatrix.IsOrientedSurface.exists_band`,
`Knot.HalfSolvable.exists_rimHomeomorph`.

## Main results

* `FarTopology.Rank.Base.exists_baseBand`: the band.
-/

open Set Metric Topology Real Knot
open scoped Manifold ContDiff
open Knot.SliceBoundary (arcPoint)
open Surface (StandardCut.carrier)

noncomputable section

namespace FarTopology.Rank.Base

/-- The normal push of the point `p` to the height that the band gives to the parameter `s`. -/
def bandPush (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (δ s : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  p + (δ * (s / (1 + |s|))) • ν p

/-- **The band of a base knot.**  It ends on a zero framed tube in the arc and is the normal push
over the part `x ≤ 1/2` of the cut torus, which is thus one-to-one there. -/
theorem exists_baseBand {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hor : IsSeifertMatrix.IsOrientedSurface k F ν) (e : StandardCut.carrier 1 ≃ₜ F)
    (he : ∀ x : StandardCut.carrier 1, (e x : EuclideanSpace ℝ (Fin 3)) ∈ k.carrier ↔
      (x : EuclideanSpace ℝ (Fin 3)) 0 = Surface.StandardCut.level 1) :
    ∃ (T : Tube k.toSphere) (δ : ℝ) (β : C(StandardCut.carrier 1 × ℝ, T.exterior))
      (r : TopManifold.boundary 2 (StandardCut.carrier 1) ≃ₜ Circle),
      T.IsZeroFramed ∧ 0 < δ ∧ IsOpenEmbedding β ∧
      (∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s)) ∧
      (∀ q, β q ∈ range T.framingTorus →
        q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier 1)) ∧
      (∀ (x : StandardCut.carrier 1) s, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
        (β (x, s)).1 = stereoInv (bandPush ν δ s (e x))) ∧
      ∀ x y : StandardCut.carrier 1, (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 →
        (y : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 → ∀ u v : ℝ, |u| < δ → |v| < δ →
        (e x : EuclideanSpace ℝ (Fin 3)) + u • ν (e x) = e y + v • ν (e y) → x = y ∧ u = v := by
  have : CompactSpace (StandardCut.carrier 1) :=
    (Surface.StandardCut.isOfType_carrier 1).compactSpace
  set Q : Set (EuclideanSpace ℝ (Fin 3)) := (fun x : StandardCut.carrier 1 =>
    (e x : EuclideanSpace ℝ (Fin 3))) '' {x | (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2} with hQ
  have hQc : IsCompact Q :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
      continuous_subtype_val) continuous_const).isCompact).image
      (continuous_subtype_val.comp e.continuous)
  have hQk : Disjoint Q k.carrier := disjoint_left.2 fun p ⟨x, hx, hxp⟩ hpk => by
    have h1 : (x : EuclideanSpace ℝ (Fin 3)) 0 ≤ 1 / 2 := hx
    subst hxp
    linarith [(he x).1 hpk, half_lt_level]
  obtain ⟨T, δ, β, hT, hδ, -, hβ, -, hrim, htor, hpush⟩ := hor.exists_band hQc hQk one_pos
  have hkF : k.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hor.2.2.1 p hp) hp
  obtain ⟨r, hr⟩ := HalfSolvable.exists_rimHomeomorph hkF e he
  have heo : IsOpenEmbedding fun q : StandardCut.carrier 1 × ℝ => (e q.1, q.2) :=
    (e.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  refine ⟨T, δ, β.comp ⟨_, heo.continuous⟩, r, hT, hδ, hβ.comp heo, fun z s => Subtype.ext ?_,
    fun q hq => ?_, fun x s hx => hpush _ s ⟨x, hx, rfl⟩, fun x y hx hy u v hu hv h => ?_⟩
  · have h1 := hrim (e z.1) _ s (hr z)
    have h2 := T.framingTorus_exp (Complex.arg (r z : ℂ)) (arcPoint s)
    rw [Circle.exp_arg] at h2
    rw [h2]
    exact h1.trans (by rw [arcPoint, Circle.coe_exp])
  · rw [Tube.range_framingTorus] at hq
    exact HalfSolvable.mem_boundary_cutCarrier.2 ((he _).1 (htor (e q.1) q.2 hq))
  · have key : ∀ x : ℝ, |x| < δ → δ * (x / (δ - |x|) / (1 + |x / (δ - |x|)|)) = x := fun x hx => by
      have hp : 0 < δ - |x| := by linarith
      rw [abs_div, abs_of_pos hp]
      field_simp
      ring
    have h1 : β (e x, u / (δ - |u|)) = β (e y, v / (δ - |v|)) :=
      Subtype.ext (by rw [hpush _ _ ⟨x, hx, rfl⟩, hpush _ _ ⟨y, hy, rfl⟩, key u hu, key v hv, h])
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hβ.injective h1)
    have h3' : u / (δ - |u|) = v / (δ - |v|) := h3
    exact ⟨e.injective h2, by rw [← key u hu, ← key v hv, h3']⟩

end FarTopology.Rank.Base

end
