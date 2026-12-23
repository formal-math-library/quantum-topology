/-
Two pairs of discs in corresponding components of a surface correspond under a diffeomorphism.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Virtual.DiscComplement
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.ConeGerms

/-!
# Homogeneity of pairs of discs in a surface

A parametrised disc of an oriented surface is positive or becomes positive when precomposed with
a reflection.  Two pairs of disjoint positive discs, with the centres in corresponding
components, are carried to each other by an orientation preserving diffeomorphism of the surface:
the disc theorem is used twice, the second time in the complement of the first closed disc, which
is connected in its component.

## Main results

* `BordismPresentation.Generation.preserves_or_preserves_comp_reflectPlane`: the dichotomy.
* `BordismPresentation.Generation.exists_diffeomorph_eqOn_two_discs`: homogeneity.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Generation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- A parametrised disc of an oriented surface preserves the orientations, or does so after the
reflection of the plane. -/
theorem preserves_or_preserves_comp_reflectPlane (o : Manifold.Orientation (𝓡 2) S)
    {d : EuclideanSpace ℝ (Fin 2) → S} (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) :
    (Manifold.Orientation.euclidean 2).Preserves o d ∨
      (Manifold.Orientation.euclidean 2).Preserves o (d ∘ Canon.Cone.reflectPlane) := by
  rcases (Manifold.Orientation.euclidean 2).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => hd x) with h | h
  · exact Or.inl fun x => h x (mem_univ x)
  · refine Or.inr ?_
    have hr : (Manifold.Orientation.euclidean 2).Preserves (-Manifold.Orientation.euclidean 2)
        Canon.Cone.reflectPlane :=
      (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2
        (Canon.Cone.det_reflectPlane.trans_lt (by norm_num))
    refine Manifold.Orientation.Preserves.comp ?_ hr (fun x => (hd x).mdifferentiableAt (by simp))
      (Canon.Cone.reflectPlane.toDiffeomorph.contMDiff.mdifferentiable (by simp))
    intro x
    have h' := h x (mem_univ x)
    have hnn : - -o = o := Manifold.Orientation.ext fun y => neg_neg (o.toFun y)
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, hnn] at h'
    exact h'

variable [T2Space S]

/-- **Homogeneity of pairs of discs.**  Two pairs of disjoint positive discs of a surface, with
corresponding centres in one component, correspond on their closed unit discs under a
diffeomorphism which preserves every orientation. -/
theorem exists_diffeomorph_eqOn_two_discs (o : Manifold.Orientation (𝓡 2) S)
    {d d' : Bool → EuclideanSpace ℝ (Fin 2) → S}
    (hd : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d i)) (hinj : ∀ i, Injective (d i))
    (hdisj : Disjoint (range (d false)) (range (d true)))
    (hdo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves o (d i))
    (hd' : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (d' i)) (hinj' : ∀ i, Injective (d' i))
    (hdisj' : Disjoint (range (d' false)) (range (d' true)))
    (hdo' : ∀ i, (Manifold.Orientation.euclidean 2).Preserves o (d' i))
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (d i 0)) :
    ∃ g : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, (∀ o : Manifold.Orientation (𝓡 2) S, o.Preserves o g) ∧
      ∀ i, ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, g (d i v) = d' i v := by
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hint : ∀ x : S, (𝓡 2).IsInteriorPoint x := fun x => BoundarylessManifold.isInteriorPoint
  have hrange : ∀ {e : EuclideanSpace ℝ (Fin 2) → S}, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e →
      ∀ {x : S}, e 0 ∈ connectedComponent x → ∀ v, e v ∈ connectedComponent x :=
    fun {e} he {x} hx v => connectedComponent_eq hx ▸
      (isPreconnected_range he.contMDiff.continuous).subset_connectedComponent
        (mem_range_self 0) (mem_range_self v)
  -- the first disc, moved inside its component
  set W := connectedComponent (d false 0)
  obtain ⟨g, hgo, ⟨K, -, hKW, hgK⟩, hg⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o (W := W) isOpen_connectedComponent
      isPreconnected_connectedComponent (fun x _ => hint x) (hd false) (hinj false) (hdo false)
      (hrange (hd false) mem_connectedComponent) (hd' false) (hinj' false) (hdo' false)
      (hrange (hd' false) (hcomp false))
  -- the second disc, moved in the complement of the first in its component
  let e : EuclideanSpace ℝ (Fin 2) → S := g ∘ d true
  have he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun v =>
    (hd true v).comp (g := g) (hg := g.isLocalDiffeomorph _)
  have heo : (Manifold.Orientation.euclidean 2).Preserves o e :=
    (hgo o).comp (hdo true) (g.contMDiff.mdifferentiable (by simp))
      ((hd true).contMDiff.mdifferentiable (by simp))
  have he0 : e 0 ∈ connectedComponent (d true 0) := by
    by_cases h : d true 0 ∈ W
    · rw [← connectedComponent_eq h]
      show g (d true 0) ∈ W
      by_contra hn
      have := hgK _ fun hK => hn (hKW hK)
      rw [g.injective this] at hn
      exact hn h
    · show g (d true 0) ∈ connectedComponent (d true 0)
      rw [hgK _ fun hK => h (hKW hK)]
      exact mem_connectedComponent
  set B := d' false '' closedBall 0 1
  have hBc : IsClosed B :=
    ((isCompact_closedBall _ _).image (hd' false).contMDiff.continuous).isClosed
  have hV : IsPreconnected (connectedComponent (d true 0) \ B) := by
    by_cases h : d' false 0 ∈ connectedComponent (d true 0)
    · exact Virtual.isPreconnected_diff_disc isPreconnected_connectedComponent
        isOpen_connectedComponent (hd' false).contMDiff.continuous (hinj' false)
        (hd' false).isOpenMap one_lt_two
        (image_subset_iff.2 fun v _ => hrange (hd' false) h v)
    · rw [sdiff_eq_left.2 (disjoint_right.2 ?_)]
      · exact isPreconnected_connectedComponent
      rintro _ ⟨v, -, rfl⟩ hv
      exact h (connectedComponent_eq hv ▸ (isPreconnected_range
        (hd' false).contMDiff.continuous).subset_connectedComponent (mem_range_self v)
          (mem_range_self 0))
  obtain ⟨g', hg'o, ⟨K', -, hKV, hgK'⟩, hg'⟩ :=
    Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected o
      (isOpen_connectedComponent.sdiff hBc) hV (fun x _ => hint x) he
      (g.injective.comp (hinj true)) heo
      (fun v => ⟨hrange he he0 v, by
        rintro ⟨u, hu, hue⟩
        rw [← hg u hu] at hue
        exact disjoint_left.1 hdisj ⟨u, rfl⟩ ⟨v, (g.injective hue).symm⟩⟩)
      (hd' true) (hinj' true) (hdo' true)
      (fun v => ⟨hrange (hd' true) (hcomp true) v, fun hv =>
        disjoint_left.1 hdisj' (image_subset_range _ _ hv) (mem_range_self v)⟩)
  refine ⟨g.trans g', fun o => (hg'o o).comp (hgo o) (g'.contMDiff.mdifferentiable (by simp))
    (g.contMDiff.mdifferentiable (by simp)), fun i v hv => ?_⟩
  cases i
  · show g' (g (d false v)) = d' false v
    rw [hg v hv, hgK' _ fun hK => (hKV hK).2 ⟨v, hv, rfl⟩]
  · exact hg' v hv

end BordismPresentation.Generation
