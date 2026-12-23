/-
Surgery on the Y-clasper of the 3-sphere gives a simply connected manifold, hence an integral
homology sphere.
-/
import Canon.Clasper.YSurgery
import Canon.Lemmas.Clasper.SphereYParallel
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# Surgery on the Y-clasper of the 3-sphere

The framed link of the Y-clasper `Clasper.sphereY` of the 3-sphere has six components: at each
of the three slots a component around the leaf and a component at the node, clasped together,
the three components at the node forming Borromean rings.  Surgery on it, along the solid tori
of the model atlas, gives a simply connected manifold, hence an integral homology sphere.

The proof is the one for a clasper with a leaf that bounds a disc, carried out on fundamental
groups.  The fundamental group of the link complement maps onto that of the new manifold and
kills the six parallels.  The parallel of a leaf component is freely homotopic in the link
complement to a meridian of the node component of its slot, and once the node components are
filled back in, the parallel of a node component is freely homotopic to a meridian of its leaf
component (`Clasper.exists_homotopic_parallel_leaf`, `Clasper.exists_homotopic_parallel_node`).
So all meridians die, and the group of the new manifold is a quotient of the trivial group of
the sphere
(`Manifold3.IsOrientedDehnSurgery.subsingleton_fundamentalGroup_of_homotopic_meridians`).

## Main statements

* `Clasper.isAtlas_sphereY`: the model atlas of the Y-clasper of the sphere.
* `Clasper.subsingleton_fundamentalGroup_of_isOrientedDehnSurgery_sphereY`,
  `Clasper.isIntegralHomologySphere_of_isOrientedDehnSurgery_sphereY`: every surgery along the
  solid tori of the model atlas, for any disc compression, has trivial fundamental group and is
  an integral homology sphere.
* `Clasper.exists_isIntegralHomologySphere_isSurgeryResult_sphereY`: some result of surgery on
  the Y-clasper of the sphere is a closed oriented 3-manifold which is an integral homology
  sphere.
-/

open scoped Manifold ContDiff Topology
open Set Metric

namespace Clasper

/-- The Y-clasper of the 3-sphere has the atlas of star charts obtained from the charts of the
flat Y-clasper by the embedding of the model space into the sphere. -/
theorem isAtlas_sphereY :
    IsAtlas (Manifold.sphereOrientation 3) (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      sphereY.leaf sphereY.diskLeaf sphereY.node sphereY.edge flatYEnds (fun _ => false)
      (fun c => modelToSphere ∘ flatYChart c) :=
  (isAtlas_flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map contMDiff_modelToSphere
    injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- On the closed unit disc, the solid torus at the place matched with an end of an edge of the
flat Y-clasper is the one prescribed by the standard solid torus. -/
theorem placeTube_flatYEnds_symm_apply {M : Type*} (χ : Fin 3 ⊕ Fin 0 ⊕ Fin 1 → ℝ × ℂ → M)
    {ρ : ℂ → ℂ} (hρ : IsDiscCompression ρ) (x : Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    placeTube χ ρ (flatYEnds.symm (flatYEnds x)) (t, w) =
      χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  rw [Equiv.symm_apply_apply]
  exact placeTube_of_norm_le_one χ hρ x t hw

variable {ρ : ℂ → ℂ} {c : ℕ} {e : Fin c ≃ Fin 3 × Bool}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c} {T : Knot.Tube L}

/-- **Surgery on the Y-clasper of the 3-sphere is simply connected.**  Let `T` be the tube of
the six solid tori of the Y-clasper of the sphere in its model atlas, for a disc compression
`ρ`, listed in any order.  Every oriented manifold obtained from the sphere by surgery along
`T`, framed by the parallels, has trivial fundamental group at every point. -/
theorem subsingleton_fundamentalGroup_of_isOrientedDehnSurgery_sphereY
    (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oN) (x : N) : Subsingleton (FundamentalGroup N x) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine hs.subsingleton_fundamentalGroup_of_homotopic_meridians
    (Finset.univ.filter fun j => (e j).2 = true) (fun j hj => ?_) (fun j hj => ?_) x
  · have hj2 : (e j).2 = false := by simpa using hj
    have hj' : e.symm ((e j).1, false) = j := by
      rw [← hj2]
      exact e.symm_apply_apply j
    obtain ⟨γ, μ, hγ, hμ, hγμ⟩ :=
      exists_homotopic_parallel_leaf T e hρ hT (e j).1 Finset.univ
    refine ⟨e.symm ((e j).1, true), -1, γ, μ, by norm_num, hγ, hγμ, Or.inr fun z => ?_⟩
    rw [hμ, hj']
  · have hj2 : (e j).2 = true := by simpa using hj
    have hj' : e.symm ((e j).1, true) = j := by
      rw [← hj2]
      exact e.symm_apply_apply j
    obtain ⟨γ, μ, hγ, hμ, hγμ⟩ := exists_homotopic_parallel_node T e hρ hT (e j).1
      (Finset.univ.filter fun j => (e j).2 = true) (fun i hi => by simpa using hi)
    refine ⟨e.symm ((e j).1, false), -1, γ, μ, by norm_num, hγ, hγμ, Or.inr fun z => ?_⟩
    rw [hμ, hj']

/-- **Surgery on the Y-clasper of the 3-sphere gives an integral homology sphere.**  Let `T` be
the tube of the six solid tori of the Y-clasper of the sphere in its model atlas, for a disc
compression `ρ`.  Every oriented manifold obtained from the sphere by surgery along `T`, framed
by the parallels, is an integral homology sphere. -/
theorem isIntegralHomologySphere_of_isOrientedDehnSurgery_sphereY (hρ : IsDiscCompression ρ)
    (hT : ∀ j, T j = placeTube (fun a => modelToSphere ∘ flatYChart a) ρ (flatYEnds.symm (e j)))
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hs : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oN) : Manifold3.IsIntegralHomologySphere (𝓡 3) N := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hpc := hs.pathConnectedSpace
  have x : N := Classical.arbitrary N
  exact hs.isIntegralHomologySphere_of_subsingleton x
    (subsingleton_fundamentalGroup_of_isOrientedDehnSurgery_sphereY hρ hT hs x)

/-- **The Y-clasper of the 3-sphere has a surgery result which is an integral homology
sphere**: a closed oriented 3-manifold obtained from the sphere by surgery on the six-component
framed link of the clasper, along the solid tori of the model atlas compressed radially. -/
theorem exists_isIntegralHomologySphere_isSurgeryResult_sphereY :
    ∃ N : BordismB.ClosedOrientedManifold 3, Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier ∧
      sphereY.IsSurgeryResult N.orientation := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := isAtlas_sphereY.exists_tube isDiscCompression_discCompress
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
       orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3) T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  exact ⟨N, isIntegralHomologySphere_of_isOrientedDehnSurgery_sphereY
      isDiscCompression_discCompress hT hN,
    ⋃ a, (modelToSphere ∘ flatYChart a) '' chartDomain a,
    fun y => placeTube (fun a => modelToSphere ∘ flatYChart a) discCompress (flatYEnds.symm y),
    ⟨flatYEnds, fun _ => false, _, isAtlas_sphereY, rfl, fun x t w hw =>
      placeTube_flatYEnds_symm_apply _ isDiscCompression_discCompress x t hw⟩,
    c, e, L, T, hT, hN⟩

end Clasper
