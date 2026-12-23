/-
Pictures with exactly mirrored coordinates on a common face.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeTurn.Glue

/-!
# Exact mirrors keep the sign

If along a common face the coordinates of one picture are the mirrored coordinates of the other,
the two pictures preserve orientation together: the mirror continues across the bottom of the cone
as a half turn of space, which preserves orientation.

## Main definitions

* `Canon.CraneYetter.mirrorAcross`: the half turn.

## Main results

* `Canon.CraneYetter.UsedPicture.exists_same_sign`: the two pictures have one sign.
-/

open Set Function Filter Topology
open scoped Manifold

noncomputable section

namespace Canon.CraneYetter

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A map of space with a derivative of positive determinant at a point preserves orientation
there; with negative determinant it reverses it. -/
theorem isTopologicallyOrientationPreservingAt_of_det {G : E → E} (hc : Continuous G)
    (hi : Injective G) {p : E} {L : E →L[ℝ] E} (hd : HasFDerivAt G L p) (hdet : L.det ≠ 0) :
    IsTopologicallyOrientationPreservingAt (standardOrientation 3)
      (if 0 < L.det then standardOrientation 3 else -standardOrientation 3) G p := by
  refine isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ p)
    hc.continuousOn hi.injOn hd.differentiableAt.mdifferentiableAt ?_
  rw [show differential (𝓡 3) (𝓡 3) G p = L from mfderiv_eq_fderiv.trans hd.fderiv]
  split_ifs with h
  · exact (preservesOrientation_self_iff_det_pos _ _).2 h
  · refine (preservesOrientation_or_neg ?_ _ _).resolve_left fun h' => ?_
    · exact (Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.isUnit)
    · exact h ((preservesOrientation_self_iff_det_pos _ _).1 h')

/-- A diagonal map of space. -/
def scaleAxes (a : Fin 3 → ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => a i * v i
      map_add' := fun v w => by ext i; simp [mul_add]
      map_smul' := fun r v => by ext i; simp; ring }

@[simp] theorem scaleAxes_apply (a : Fin 3 → ℝ) (v : E) (i : Fin 3) :
    scaleAxes a v i = a i * v i := rfl

theorem det_scaleAxes (a : Fin 3 → ℝ) : (scaleAxes a).det = a 0 * a 1 * a 2 := by
  show LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- The half turn that takes the box at `l` to the one at `k`, upside down and mirrored. -/
def mirrorAcross (k l : Fin 5) (p : E) : E :=
  (!₂[16 * ((k : ℕ) : ℝ) + 16 * ((l : ℕ) : ℝ), 2 * bottomHeight, 0] : E) + scaleAxes ![-1, -1, 1] p

theorem mirrorAcross_apply_one (k l : Fin 5) (p : E) :
    mirrorAcross k l p 1 = 2 * bottomHeight - p 1 := by
  simp [mirrorAcross]; ring

theorem mirrorAcross_mirrorAcross (k l : Fin 5) (p : E) :
    mirrorAcross k l (mirrorAcross l k p) = p := by
  ext i
  fin_cases i <;> simp [mirrorAcross] <;> ring

theorem mirrorAcross_fingerPoint (k l : Fin 5) {x : ℂ × ℝ} (hb : x.2 = -1) :
    mirrorAcross k l (fingerPoint l (fingerMirror x)) = fingerPoint k x := by
  obtain ⟨⟨a, b⟩, y⟩ := x
  dsimp only at hb
  subst hb
  ext i
  fin_cases i <;> simp [mirrorAcross, fingerPoint, fingerMirror, bottomHeight] <;> ring

theorem continuous_mirrorAcross (k l : Fin 5) : Continuous (mirrorAcross k l) :=
  continuous_const.add (scaleAxes _).continuous

theorem injective_mirrorAcross (k l : Fin 5) : Injective (mirrorAcross k l) :=
  LeftInverse.injective (mirrorAcross_mirrorAcross l k)

/-- Read on the sphere the half turn preserves orientation. -/
theorem preservingAt_onSphere_mirrorAcross (k l : Fin 5) (p : E) :
    IsTopologicallyOrientationPreservingAt (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) (onSphere (mirrorAcross k l)) (toSphereThree p) := by
  have hs : IsTopologicallyOrientationPreserving (standardOrientation 3)
      (ManifoldOrientation.sphere 3) toSphereThree :=
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (contMDiff_toSphereThree.mdifferentiable (by simp)) preservesOrientationAt_toSphereThree
  have hd : (scaleAxes ![-1, -1, 1]).det = 1 := by simp [det_scaleAxes]
  have h := isTopologicallyOrientationPreservingAt_of_det (continuous_mirrorAcross k l)
    (injective_mirrorAcross k l) (p := p) ((scaleAxes _).hasFDerivAt.const_add _)
    (by rw [hd]; norm_num)
  rw [if_pos (by rw [hd]; norm_num)] at h
  exact isTopologicallyOrientationPreservingAt_onSphere isOpen_univ
    (continuous_mirrorAcross k l).continuousOn (injective_mirrorAcross k l).injOn (mem_univ p)
    (hs.at _) h

variable {Y : ClosedOrientedManifold 3} {B B' : BlockArcs} {K K' : Set (Fin 5)}
  {J J' : Set (Fin 10)} {A A' : Set Y.carrier} {face face' : Fin 5 → Set Y.carrier}
  {coord coord' : Fin 5 → Y.carrier → ℂ × ℝ} {rim rim' : Fin 10 → Set Y.carrier}
  {angle angle' : Fin 10 → Y.carrier → Circle} {k l : Fin 5}

/-- **Exactly mirrored pictures have one sign**, for either orientation of the manifold. -/
theorem UsedPicture.exists_same_sign (P : UsedPicture B K J A face coord rim angle)
    (P' : UsedPicture B' K' J' A' face' coord' rim' angle') (hA : IsCompact A) (hA' : IsCompact A')
    (hk : k ∈ K) (hl : l ∈ K') (hface : face k = face' l) (hsub : face k ⊆ A ∩ A')
    (hinter : ∀ y ∈ A ∩ A', ∃ k' ∈ K, y ∈ face k')
    (hnear : ∀ y ∈ face k, (∀ j ∈ J, y ∉ rim j) → A ∪ A' ∈ 𝓝 y)
    (hmirror : ∀ y ∈ face k, coord k y = fingerMirror (coord' l y)) :
    ∃ a ∈ interior A, ∃ b ∈ interior A', ∀ o : ManifoldOrientation (𝓡 3) Y.carrier,
      IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3) P.picture a ↔
        IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3) P'.picture b := by
  obtain ⟨a, ha, b, hb, q, hq, hqe, -, hsame⟩ := P.exists_glued_signs P' hA hA' hk hl hface hsub
    hinter hnear (f := fingerMirror) (fun y hy => by simp [hmirror y hy, fingerMirror])
    (by simp [fingerMirror, Complex.ext_iff]) (continuous_mirrorAcross k l).continuousOn
    (injective_mirrorAcross k l).injOn (mirrorAcross_apply_one k l)
    fun x hxb _ => mirrorAcross_fingerPoint k l hxb
  refine ⟨a, ha, b, hb, fun o => (hsame o _).trans ?_⟩
  have hcomp := fun h : IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3)
      P'.picture b => (isTopologicallyOrientationPreservingAt_comp_iff isOpen_interior hb
    (P'.continuousOn_picture.mono interior_subset) (P'.injOn_picture.mono interior_subset)
    (isOpen_image_toSphereThree isOpen_univ) (hqe ▸ mem_image_of_mem _ (mem_univ q))
    (continuousOn_onSphere (continuous_mirrorAcross k l).continuousOn)
    (injOn_onSphere (injective_mirrorAcross k l).injOn) h).2
      (hqe ▸ preservingAt_onSphere_mirrorAcross k l q)
  refine ⟨fun h => ?_, hcomp⟩
  -- back by the inverse half turn, near `b`
  set U := interior A' ∩ P'.picture ⁻¹' (toSphereThree '' univ) with hUdef
  have hU : IsOpen U :=
    (P'.continuousOn_picture.mono interior_subset).isOpen_inter_preimage isOpen_interior
      (isOpen_image_toSphereThree isOpen_univ)
  have hbU : b ∈ U := ⟨hb, q, mem_univ q, hqe.symm⟩
  have hUA : U ⊆ A' := fun y hy => interior_subset hy.1
  have h2 : IsTopologicallyOrientationPreservingAt o (ManifoldOrientation.sphere 3)
      (onSphere (mirrorAcross l k) ∘ (onSphere (mirrorAcross k l) ∘ P'.picture)) b := by
    refine (isTopologicallyOrientationPreservingAt_comp_iff hU hbU
      ((continuousOn_onSphere (continuous_mirrorAcross k l).continuousOn).comp
        (P'.continuousOn_picture.mono hUA) fun y hy => hy.2)
      ((injOn_onSphere (injective_mirrorAcross k l).injOn).comp
        (P'.injOn_picture.mono hUA) fun y hy => hy.2)
      (isOpen_image_toSphereThree isOpen_univ) ?_
      (continuousOn_onSphere (continuous_mirrorAcross l k).continuousOn)
      (injOn_onSphere (injective_mirrorAcross l k).injOn) h).2 ?_
    · rw [comp_apply, hqe, onSphere_toSphereThree]
      exact mem_image_of_mem _ (mem_univ _)
    · rw [comp_apply, hqe, onSphere_toSphereThree]
      exact preservingAt_onSphere_mirrorAcross l k _
  refine h2.congr (eventually_of_mem (hU.mem_nhds hbU) fun y hy => ?_)
  obtain ⟨r, -, hr⟩ := hy.2
  rw [comp_apply, comp_apply, ← hr, onSphere_toSphereThree, onSphere_toSphereThree,
    mirrorAcross_mirrorAcross]

end Canon.CraneYetter

end
