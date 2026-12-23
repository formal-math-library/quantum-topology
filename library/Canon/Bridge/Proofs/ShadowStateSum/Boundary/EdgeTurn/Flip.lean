import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn.Glue

/-!
# The reflection does not glue two positive pictures

Two pictures in the used parts of blocks that preserve orientation cannot have, along a common
face, coordinates that differ by the mirror and the reflection of the slots.

Route: near one point of the face the two pictures, the second followed by the continued
reflection, glue to one injective map into the sphere, positive on one side, negative on the other.

## Main results

* `Canon.CraneYetter.UsedPicture.not_mirror_coneFlip`
-/

open Set Function Filter Topology
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {Y : ClosedOrientedManifold 3} {B B' : BlockArcs} {K K' : Set (Fin 5)}
  {J J' : Set (Fin 10)} {A A' : Set Y.carrier} {face face' : Fin 5 → Set Y.carrier}
  {coord coord' : Fin 5 → Y.carrier → ℂ × ℝ} {rim rim' : Fin 10 → Set Y.carrier}
  {angle angle' : Fin 10 → Y.carrier → Circle} {k l : Fin 5}

/-- The continued reflection, read in the sphere, reverses orientation in the box. -/
theorem reverses_flipAcross_sphere (k l : Fin 5) {p : E} (hp : p ∈ window l) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      (-ManifoldOrientation.sphere 3) (onSphere (flipAcross k l)) (toSphereThree p) := by
  have hs : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  exact isTopologicallyOrientationPreservingAt_onSphere (isOpen_window l)
    (continuousOn_flipAcross k l) (injOn_flipAcross k l) hp (hs.at _).neg
    ((isTopologicallyOrientationPreservingAt_flipAcross k l).of_isPreconnected
      (isOpen_window l) (convex_window l).isPreconnected (continuousOn_flipAcross k l)
      (injOn_flipAcross k l) (windowPoint_mem l) hp)

/-- **The reflection does not glue two positive pictures.** -/
theorem UsedPicture.not_mirror_coneFlip (P : UsedPicture B K J A face coord rim angle)
    (P' : UsedPicture B' K' J' A' face' coord' rim' angle') (hA : IsCompact A) (hA' : IsCompact A')
    (hk : k ∈ K) (hl : l ∈ K') (hface : face k = face' l) (hsub : face k ⊆ A ∩ A')
    (hinter : ∀ y ∈ A ∩ A', ∃ k' ∈ K, y ∈ face k')
    (hnear : ∀ y ∈ face k, (∀ j ∈ J, y ∉ rim j) → A ∪ A' ∈ 𝓝 y)
    (hpos : ∀ y ∈ interior A, IsTopologicallyOrientationPreservingAt Y.orientation
      orientedSphereThree.orientation P.picture y)
    (hpos' : ∀ y ∈ interior A', IsTopologicallyOrientationPreservingAt Y.orientation
      orientedSphereThree.orientation P'.picture y) :
    ¬ ∀ y ∈ face k, fingerMirror (coord' l y) = coneFlip (coord k y) := by
  intro hdiff
  have hmm : ∀ x : ℂ × ℝ, fingerMirror (fingerMirror x) = x := fun x => by simp [fingerMirror]
  have hfmid : fingerMirror (coneFlip (⟨0, Real.sqrt orthoSq⟩, -1)) =
      (⟨0, Real.sqrt orthoSq⟩, -1) := by
    have hs := Real.sqrt_nonneg orthoSq
    have hsq := Real.mul_self_sqrt (show 0 ≤ orthoSq by norm_num [orthoSq])
    have hne : Real.sqrt orthoSq ≠ 0 := by linarith [sqrt_orthoSq_bounds.1]
    have hn : ‖(⟨0, Real.sqrt orthoSq⟩ : ℂ)‖ = Real.sqrt orthoSq := by
      rw [Complex.norm_def, Complex.normSq_mk]; simp [hsq]
    rw [coneFlip, if_pos rfl, if_pos (by
      rw [hn]; linarith [sqrt_orthoSq_bounds.1, show orthoSq = 609 / 5625 from rfl])]
    refine Prod.ext (Complex.ext ?_ ?_) rfl <;>
      simp [fingerMirror, Complex.div_re, Complex.div_im, Complex.normSq_mk] <;> field_simp <;>
      linarith
  obtain ⟨a, ha, b, hb, q, hq, hqe, hgc, hsame⟩ :=
    P.exists_glued_signs P' hA hA' hk hl hface hsub hinter hnear
      (f := fingerMirror ∘ coneFlip) (fun y hy => (hmm (coord' l y)).symm.trans
        (congrArg fingerMirror (hdiff y hy))) hfmid (continuousOn_flipAcross k l)
      (injOn_flipAcross k l) (flipAcross_apply_one k l)
      fun x hxb hxn => flipAcross_fingerPoint k l hxb hxn
  have hposA : IsTopologicallyOrientationPreservingAt Y.orientation
      (ManifoldOrientation.sphere 3) P.picture a := hpos a ha
  have hposB : IsTopologicallyOrientationPreservingAt Y.orientation
      (ManifoldOrientation.sphere 3) P'.picture b := hpos' b hb
  have hbW : b ∈ interior A' ∩ P'.picture ⁻¹' (toSphereThree '' window l) :=
    ⟨hb, q, hq, hqe.symm⟩
  have hrev : IsTopologicallyOrientationPreservingAt Y.orientation
      (-ManifoldOrientation.sphere 3) (onSphere (flipAcross k l) ∘ P'.picture) b := by
    refine (isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior hb
      (P'.continuousOn_picture.mono interior_subset) (P'.injOn_picture.mono interior_subset)
      (isOpen_image_toSphereThree (isOpen_window l)) hbW.2
      (continuousOn_onSphere (continuousOn_flipAcross k l))
      (injOn_onSphere (injOn_flipAcross k l)) hposB).2 ?_
    rw [hqe]
    exact reverses_flipAcross_sphere k l hq
  have hneg := hrev.neg
  rw [neg_neg] at hneg
  exact ((hsame _ _).1 hposA).not_neg_left hgc hneg

end Canon.CraneYetter

end
