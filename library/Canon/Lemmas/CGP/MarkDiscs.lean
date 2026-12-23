/-
Discs around the marked points of a decorated surface.
-/
import Canon.CGP.DecoratedSurface
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Discs around the marked points of a decorated surface

The marked points of a decorated surface can be numbered, and each of them is the centre of a
disc on whose boundary the class of the surface takes the value prescribed by the degree of
the point.  Small concentric discs around distinct marked points are disjoint.  This file
packages these data, which are used to draw the vertical ribbons of a cylinder.

## Main definitions

* `CGP.MarkDiscs S n`: a numbering of the marked points of `S` by `Fin n`, with a disc and a
  meridian loop at each of them, a framing vector in each disc and a common radius at which
  the discs are disjoint.
* `CGP.exists_markDiscs`: such data exist.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Metric

noncomputable section

namespace CGP

variable {r : ℕ}

/-- A numbering of the marked points of the decorated surface `S` by `Fin n`, together with,
for the `i`-th marked point: an orientation-preserving smooth open embedding `disc i` of the
plane centred at the point, with no other marked point in the image of the closed unit disc;
the loop `loop i`, the image of the unit circle, on which the class of `S` takes the value of
the meridian condition; the vector `frameVec i` of the plane that the differential of `disc i`
at the origin sends to the framing vector of the point.  The images of the open discs of radius
`radius ≤ 1` are pairwise disjoint. -/
structure MarkDiscs (S : DecoratedSurface r) (n : ℕ) where
  /-- The marked points, numbered. -/
  mark : Fin n → MarkedPoint r S.surface
  mark_mem : ∀ i, mark i ∈ S.marks
  mark_injective : Function.Injective mark
  exists_mark : ∀ p ∈ S.marks, ∃ i, mark i = p
  /-- The disc around a marked point. -/
  disc : Fin n → EuclideanSpace ℝ (Fin 2) → S.surface.carrier
  isOpenEmbedding_disc : ∀ i, Topology.IsOpenEmbedding (disc i)
  contMDiff_disc : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (disc i)
  preserves_disc : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (disc i)
  disc_zero : ∀ i, disc i 0 = (mark i).pt
  disc_inter : ∀ i, disc i '' closedBall 0 1 ∩ MarkedPoint.pt '' S.marks = {(mark i).pt}
  /-- The base point of the meridian loop of a marked point. -/
  loopBase : Fin n → ↥(MarkedPoint.pt '' S.marks)ᶜ
  /-- The meridian loop of a marked point. -/
  loop : ∀ i, Path (loopBase i) (loopBase i)
  loop_apply : ∀ i (t : unitInterval), (loop i t : S.surface.carrier) =
    disc i !₂[Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]
  evalLoop_loop : ∀ i,
    relativeCohomology.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) _ (loop i)
      S.cohomologyClass = if (mark i).positive then -(mark i).degree else (mark i).degree
  /-- The vector of the plane over the framing vector of a marked point. -/
  frameVec : Fin n → EuclideanSpace ℝ (Fin 2)
  mfderiv_frameVec : ∀ i, mfderiv (𝓡 2) (𝓡 2) (disc i) 0 (frameVec i) = (mark i).vec
  /-- A radius at which the discs are disjoint. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le_one : radius ≤ 1
  disjoint_disc : ∀ i j, i ≠ j → Disjoint (disc i '' ball 0 radius) (disc j '' ball 0 radius)

namespace MarkDiscs

variable {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The framing vectors of the plane are not zero. -/
theorem frameVec_ne_zero (i : Fin n) : D.frameVec i ≠ 0 := by
  intro h
  have h1 := D.mfderiv_frameVec i
  rw [h] at h1
  exact (D.mark i).vec_ne_zero
    (h1.symm.trans (ContinuousLinearMap.map_zero (mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0)))

/-- A point of the plane of norm at most one which a disc sends to a marked point is the
origin. -/
theorem eq_zero_of_disc_mem {i : Fin n} {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ≤ 1)
    (h : D.disc i w ∈ MarkedPoint.pt '' S.marks) : w = 0 := by
  have h1 : D.disc i w ∈ D.disc i '' closedBall 0 1 ∩ MarkedPoint.pt '' S.marks :=
    ⟨⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩, h⟩
  rw [D.disc_inter i, mem_singleton_iff, ← D.disc_zero i] at h1
  exact (D.isOpenEmbedding_disc i).injective h1

/-- The discs of the given radius around two marked points meet only if the points are the
same. -/
theorem eq_of_disc_eq {i j : Fin n} {w w' : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ < D.radius)
    (hw' : ‖w'‖ < D.radius) (h : D.disc i w = D.disc j w') : i = j ∧ w = w' := by
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (D.disjoint_disc i j hne) ⟨w, mem_ball_zero_iff.2 hw, rfl⟩
      ⟨w', mem_ball_zero_iff.2 hw', h.symm⟩
  subst hij
  exact ⟨rfl, (D.isOpenEmbedding_disc i).injective h⟩

end MarkDiscs

/-- The marked points of a decorated surface can be numbered, with a disc and a meridian loop
at each of them. -/
theorem exists_markDiscs (S : DecoratedSurface r) : ∃ n, Nonempty (MarkDiscs S n) := by
  classical
  have hfin : Finite ↥S.marks := S.finite_marks.to_subtype
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ↥S.marks
  set mark : Fin n → MarkedPoint r S.surface := fun i => (e₀.symm i : MarkedPoint r S.surface)
    with hmark
  have hmem : ∀ i, mark i ∈ S.marks := fun i => (e₀.symm i).2
  have hinj : Function.Injective mark := fun i j h =>
    e₀.symm.injective (Subtype.ext h)
  have hsurj : ∀ p ∈ S.marks, ∃ i, mark i = p := fun p hp =>
    ⟨e₀ ⟨p, hp⟩, by simp [hmark]⟩
  choose y γ hγ hval using fun i => S.exists_loop (mark i) (hmem i)
  choose e he hes heo he0 heP heγ using hγ
  -- the framing vectors
  have hframe : ∀ i, ∃ a : EuclideanSpace ℝ (Fin 2),
      mfderiv (𝓡 2) (𝓡 2) (e i) 0 a = (mark i).vec := by
    intro i
    have key : ∀ (x : S.surface.carrier) (_ : e i 0 = x) (v : TangentSpace (𝓡 2) x),
        ∃ a : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡 2) (𝓡 2) (e i) 0 a = v := by
      rintro x rfl v
      obtain ⟨A, hA, -⟩ := heo i 0
      exact ⟨A.symm v, by rw [← hA, LinearEquiv.apply_symm_apply]⟩
    exact key _ (he0 i) _
  choose a ha using hframe
  -- the radius
  obtain ⟨U, hU, hUdisj⟩ := (S.finite_marks.image MarkedPoint.pt).t2_separation
  have hrad : ∀ i, ∃ ε > 0, ball (0 : EuclideanSpace ℝ (Fin 2)) ε ⊆ e i ⁻¹' U (mark i).pt := by
    intro i
    refine Metric.isOpen_iff.1 ((hU _).2.preimage (he i).continuous) 0 ?_
    rw [mem_preimage, he0 i]
    exact (hU _).1
  choose ε hε hball using hrad
  set T : Finset ℝ := Finset.univ.image ε ∪ {1} with hT
  have hTne : T.Nonempty := ⟨1, by simp [hT]⟩
  have hδpos : 0 < T.min' hTne := by
    rw [Finset.lt_min'_iff]
    intro x hx
    rw [hT, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
    rcases hx with ⟨i, -, rfl⟩ | rfl
    · exact hε i
    · exact one_pos
  have hδle : ∀ i, T.min' hTne ≤ ε i := fun i =>
    Finset.min'_le _ _ (by simp [hT])
  have hδ1 : T.min' hTne ≤ 1 := Finset.min'_le _ _ (by simp [hT])
  refine ⟨n, ⟨{
    mark := mark
    mark_mem := hmem
    mark_injective := hinj
    exists_mark := hsurj
    disc := e
    isOpenEmbedding_disc := he
    contMDiff_disc := hes
    preserves_disc := heo
    disc_zero := he0
    disc_inter := heP
    loopBase := y
    loop := γ
    loop_apply := heγ
    evalLoop_loop := hval
    frameVec := a
    mfderiv_frameVec := ha
    radius := T.min' hTne
    radius_pos := hδpos
    radius_le_one := hδ1
    disjoint_disc := ?_ }⟩⟩
  intro i j hij
  have hne : (mark i).pt ≠ (mark j).pt := fun h =>
    hij (hinj (S.injOn_pt (hmem i) (hmem j) h))
  have hd : Disjoint (U (mark i).pt) (U (mark j).pt) :=
    hUdisj ⟨mark i, hmem i, rfl⟩ ⟨mark j, hmem j, rfl⟩ hne
  refine hd.mono ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact hball i (ball_subset_ball (hδle i) hw)
  · rintro _ ⟨w, hw, rfl⟩
    exact hball j (ball_subset_ball (hδle j) hw)

end CGP
