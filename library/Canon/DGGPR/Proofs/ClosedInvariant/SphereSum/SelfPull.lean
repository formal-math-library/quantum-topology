/-
Readings of the glued manifold pulled back to readings of the piece.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PulledValue
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator

/-!
# Readings pulled back to the piece

Let the manifold glued from a piece along two balls be read beside the unit circle and let a motion
of space carry the reading of a set of points of the piece to that of their images.  A graph in
coordinates moved from the reading whose points read images of such points is read in the piece,
with the germs of the glued map; if it pictures a graph there, it is carried onto a drawing of
that graph by the reading of the piece.

## Main results

* `DGGPR.SphereSum.exists_pulledPoints`
* `DGGPR.SphereSum.exists_pulledReading`
-/

noncomputable section

open Set Function Filter CategoryTheory MonoidalCategory
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph AmbientIsotopy
  SpatialFramedLink SphereThree toSphereThree)
open Canon.Skein (RibbonPicture)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reading of the piece pulled back along the motion `Mo` of the readings and the coordinates
`B`. -/
def pulledMap {N : Type*} (ψ : SphereThree → N) (Mo B : AmbientIsotopy)
    (u : EuclideanSpace ℝ (Fin 3)) : N :=
  ψ (toSphereThree (Mo.symm.toFun 1 (B.symm.toFun 1 u)))

/-- **Pulled points.**  Where the moved reading of the glued manifold reads the image of a point of
`P`, the pulled map reads that point, off the link, and the glued map makes the germs agree. -/
theorem exists_pulledPoints {X N : Canon.ClosedOrientedManifold 3} {e : N.carrier → X.carrier}
    {L J : SpatialFramedLink} {τ : Fin J.numComponents → ℝ × ℂ → E3}
    {σ : Fin J.numComponents → ℝ × ℂ → X.carrier}
    {ψ : SphereThree → N.carrier} {ψ' : SphereThree → X.carrier}
    (hgl : J.toLink.IsSurgeryGluing X.orientation τ ψ' σ) (Mo B : AmbientIsotopy)
    {P : Set N.carrier} (hP : P ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ)
    (hMo : ∀ z ∉ L.toLink.image, ψ (toSphereThree z) ∈ P →
      Mo.toFun 1 z ∉ J.toLink.image ∧
        ∀ᶠ v in 𝓝 z, ψ' (toSphereThree (Mo.toFun 1 v)) = e (ψ (toSphereThree v)))
    {u : EuclideanSpace ℝ (Fin 3)} (huJ : B.symm.toFun 1 u ∉ J.toLink.image) {p : N.carrier}
    (hp : p ∈ P) (hu : ψ' (toSphereThree (B.symm.toFun 1 u)) = e p) :
    Mo.symm.toFun 1 (B.symm.toFun 1 u) ∉ L.toLink.image ∧ pulledMap ψ Mo B u = p ∧
      e ∘ pulledMap ψ Mo B =ᶠ[𝓝 u] ψ' ∘ toSphereThree ∘ B.symm.toFun 1 := by
  obtain ⟨z, hzL, hz⟩ := hP hp
  obtain ⟨hzJ, hev⟩ := hMo z hzL (by rw [show ψ (toSphereThree z) = p from hz]; exact hp)
  have hb : Mo.toFun 1 z = B.symm.toFun 1 u := hgl.injOn_comp_toSphereThree hzJ huJ
    (hev.self_of_nhds.trans ((congrArg e hz).trans hu.symm))
  have hz' : Mo.symm.toFun 1 (B.symm.toFun 1 u) = z :=
    (congrArg (Mo.symm.toFun 1) hb).symm.trans (Mo.left_inv 1 z)
  refine ⟨hz' ▸ hzL, ?_, ?_⟩
  · rw [pulledMap, hz']
    exact hz
  · have hc : Continuous (fun v => Mo.symm.toFun 1 (B.symm.toFun 1 v)) :=
      (Mo.symm.smooth_at 1).continuous.comp (B.symm.smooth_at 1).continuous
    rw [← hz'] at hev
    filter_upwards [hc.continuousAt.eventually hev] with v hv
    rw [show Mo.toFun 1 (Mo.symm.toFun 1 (B.symm.toFun 1 v)) = B.symm.toFun 1 v from
      Mo.right_inv 1 _] at hv
    exact hv.symm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C]

/-- **The reading of a pictured graph.**  A graph whose pulled points are off the link and which
pictures a graph of the piece along the pulled map is, moved back, carried by the reading of the
piece onto a drawing of that graph. -/
theorem exists_pulledReading {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier]
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {σ : Fin L.numComponents → ℝ × ℂ → N.toOther.carrier}
    {ψ : SphereThree → N.toOther.carrier}
    (hg : L.toLink.IsSurgeryGluing N.toOther.orientation τ ψ σ) (Mo B : AmbientIsotopy)
    {G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}
    {T : RibbonGraphB.InManifold C N.orientation}
    (hL : ∀ u ∈ G.1.image, Mo.symm.toFun 1 (B.symm.toFun 1 u) ∉ L.toLink.image)
    (h : IsPicturedAlong (pulledMap ψ Mo B) G T) :
    ∃ (Q : RibbonGraphB.InManifold.Drawing C N.orientation) (RQ : Q.diagram.Realisation),
      Q.graph = T ∧
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree)
        (Canon.RibbonValue.moved G (Mo.trans B).symm).1
        (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 := by
  set Φ := Mo.trans B
  have hl : ∀ z ∈ L.toLink.imageᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) z := fun z hz =>
    hg.isLocalDiffeomorphAt_comp_toSphereThree hz
  have hback : ∀ u, Φ.symm.toFun 1 u = Mo.symm.toFun 1 (B.symm.toFun 1 u) := fun _ => rfl
  have hS : (Canon.RibbonValue.moved G Φ.symm).1.image ⊆ L.toLink.imageᶜ := by
    rw [Canon.RibbonValue.image_moved]
    rintro _ ⟨u, hu, rfl⟩
    rw [hback]
    exact hL u hu
  have hd : ∀ Ψ : AmbientIsotopy, Differentiable ℝ (Ψ.toFun 1) := fun Ψ =>
    (Ψ.smooth_at 1).differentiable (by simp)
  have hmap : (RibbonPicture.ofGraph (Canon.RibbonValue.moved G Φ.symm).1).map (Φ.toFun 1) =
      RibbonPicture.ofGraph G.1 := by
    rw [show RibbonPicture.ofGraph (Canon.RibbonValue.moved G Φ.symm).1 =
        (RibbonPicture.ofGraph G.1).map (Φ.symm.toFun 1) from
          G.1.ofGraph_map (Φ.symm.smooth_at 1).contMDiff (Φ.symm.injective_at 1)
            (Canon.RibbonValue.injective_mfderiv_end Φ.symm)]
    rw [RibbonPicture.map_map_of_eventuallyEq (g := Φ.symm.toFun 1) (f := Φ.toFun 1) (k := id)
      (fun q hq => RibbonPicture.direction_proj G.1 q hq)
      (fun z _ => Eventually.of_forall fun w => Φ.right_inv 1 w)
      (fun z _ => (hd Φ.symm z).mdifferentiableAt) (fun z _ => (hd Φ _).mdifferentiableAt),
      RibbonPicture.map_id_self]
  have hpic : IsPicturedAlong (ψ ∘ toSphereThree) (Canon.RibbonValue.moved G Φ.symm) T := by
    refine h.comp (g := Φ.toFun 1) hmap (fun x _ => (hd Φ x).mdifferentiableAt) (fun x hx => ?_)
      fun x _ => Eventually.of_forall fun w => ?_
    · have hxG : Φ.toFun 1 x ∈ G.1.image := by
        rw [Canon.RibbonValue.image_moved] at hx
        obtain ⟨u, hu, rfl⟩ := hx
        rwa [show Φ.toFun 1 (Φ.symm.toFun 1 u) = u from Φ.right_inv 1 u]
      have hz := hl _ (hL _ hxG)
      exact MDifferentiableAt.comp (g := ψ ∘ toSphereThree)
        (f := fun u => Mo.symm.toFun 1 (B.symm.toFun 1 u)) (Φ.toFun 1 x)
        (hz.mdifferentiableAt (by simp))
        (((hd Mo.symm _).comp (Φ.toFun 1 x) (hd B.symm _)).mdifferentiableAt)
    · show ψ (toSphereThree w) = ψ (toSphereThree (Φ.symm.toFun 1 (Φ.toFun 1 w)))
      rw [show Φ.symm.toFun 1 (Φ.toFun 1 w) = w from Φ.left_inv 1 w]
  exact hpic.exists_drawing L.toLink.isCompact_image.isClosed.isOpen_compl hS
    hg.injOn_comp_toSphereThree hl

end DGGPR.SphereSum

end
