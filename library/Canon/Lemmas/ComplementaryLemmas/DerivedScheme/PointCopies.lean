import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.SelfIntersection
import Canon.Lemmas.DerivedGeometry.ArtinStack.DerivedSchemes
import Canon.Lemmas.DerivedGeometry.ArtinStack.OneAtlas
import Canon.Lemmas.DerivedGeometry.ArtinStack.PointCopies

/-!
# Infinitely many points

A small disjoint union of copies of the point is a smooth stack.  If there are infinitely many
copies, no single affine is an atlas, so the stack is not quasi-compact.

## Main results

* `ComplementaryLemmas.DerivedScheme.isSmoothStack_of_affineOpens`
* `ComplementaryLemmas.DerivedScheme.isSmoothStack_pointCopies`
* `ComplementaryLemmas.DerivedScheme.not_isSmoothAtlas_pointCopies`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack Opposite

noncomputable section

namespace ComplementaryLemmas.DerivedScheme

/-- **A derived scheme covered by affine opens that are smooth over the ground ring** is a smooth
stack. -/
theorem isSmoothStack_of_affineOpens {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    (hY : IsDerivedStack Y.obj) {ι : Type (u + 1)} [Small.{u} ι] {P : ι → Set (Y.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P i))
    {v : ∀ i, (InfinityCat.fullSubcomplex Y.points (P i) : SSet.{u + 1}) _⦋0⦌}
    (hv : ∀ i, IsStronglyInitial (v i))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ i, x ∈ P i)
    (hs : ∀ i, animatedAlgebras.IsSmoothOverBase (Y.proj.app _ (v i).1)) : IsSmoothStack Y := by
  have := animatedAlgebras.quasicategory k
  have h := isHigherArtinStack_of_affineOpens hY hP (fun i => ⟨v i, hv i⟩) hcov
  refine ⟨h, fun y hy => ?_⟩
  obtain ⟨-, n, hn⟩ := id h
  have hn' := hn.succ n Y.property
  choose i z f f' hf hf' hp using hn'.exists_smooth_edges Y.property
    (fun i => IsAffineOpenPoint.isSmoothOfLevel ⟨P i, hP i, (v i).2, hv i⟩ n)
    (isJointlySurjective_of_opens hv hcov) ((isSmoothOver_iff hY hn').1 hy)
  have hk := animatedAlgebras.isStronglyInitial_ofAlgebra (k := k)
  choose a ha using hs
  choose c hc using fun p => InfinityCat.exists_compStruct (a (i p)) ((f' p).map Y.proj)
  obtain ⟨g⟩ := hk.nonempty_edge (Y.proj.app _ y)
  have r := fun p => (hk.nonempty_compStruct g ((f p).map Y.proj) (c p)).some
  exact ⟨g, animatedAlgebras.IsSmooth.of_smooth_cover r hf (fun p => ⟨p, hp p⟩) fun p =>
    (ha (i p)).comp (hc p).some (hf' p)⟩

variable (k : Type u) [CommRing k] (I : Type (u + 1))

/-- **A small disjoint union of copies of the point is a smooth stack.** -/
theorem isSmoothStack_pointCopies [Algebra ℚ k] [Small.{u} I] :
    IsSmoothStack (pointCopies k I) := by
  choose v hv hk using fun i : I => FurtherNotions.exists_isStronglyInitial_elementsIn (map_oneCopy k i)
  exact isSmoothStack_of_affineOpens (isDerivedStack_pointCopies k I) (isZariskiOpen_oneCopy k) hv
    (fun _ => exists_mem_oneCopy k) fun i => (hk i).symm ▸ isSmoothOverBase_ground

/-- **Infinitely many copies of the point have no atlas by one affine.** -/
theorem not_isSmoothAtlas_pointCopies [Nontrivial k] [Infinite I]
    (u : PUnit.{u + 2} → (pointCopies k I).points _⦋0⦌) :
    ¬ IsSmoothAtlas (pointCopies k I) u := fun h => by
  obtain ⟨s, hs⟩ := exists_finset_of_isJointlySurjective k h.2
  exact Set.infinite_univ ((s PUnit.unit).finite_toSet.subset fun i _ => (hs i).choose_spec)

end ComplementaryLemmas.DerivedScheme

end
