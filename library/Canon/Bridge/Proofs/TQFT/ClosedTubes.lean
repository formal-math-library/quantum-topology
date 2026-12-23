/-
Exteriors of finitely many tubes in closed oriented 3-manifolds.
-/
import Canon.Bridge.Proofs.TQFT.TubesSpliceEvaluation
import Canon.Bridge.Proofs.TuraevViro.CoreOrientation

/-!
# The exterior of finitely many tubes in a closed oriented 3-manifold

Tubes in a closed oriented 3-manifold, carried to the bordism on it and blown up, give a filling
of their tori. The stretching carries the interior of the filling onto the points off the closed
unit tubes.

## Main definitions

* `Canon.TubeExterior.closedTubesExterior`: the filling, as a bordism out of the tori;
* `Canon.TubeExterior.tubesStretching`: its stretching into the manifold.

## Main results

* `Canon.IsFramedLinkTubes.reverse_tubes`: tubes with reflected discs are tubes of the reversed
  manifold;
* `Canon.TubeExterior.mem_image_interior_tubesStretching`: the points off the closed unit tubes.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

variable {M : ClosedOrientedManifold 3} {k : ℕ} {t : Fin k → Circle × ℂ → M.carrier}

/-- The reflection of the disc in coordinates. -/
theorem discConj_eq (q : Circle × ℂ) : discConj q = (q.1, conj q.2) := rfl

/-- Reflecting the disc of a tube keeps its core. -/
theorem coreCircle_comp_discConj (s : Circle × ℂ → M.carrier) :
    coreCircle (s ∘ discConj) = coreCircle s := by
  simp [coreCircle, discConj_eq]

/-- Tubes with their discs reflected are tubes of the reversed manifold. -/
theorem IsFramedLinkTubes.reverse_tubes (h : IsFramedLinkTubes M.orientation t) :
    IsFramedLinkTubes M.reverse.orientation fun i => t i ∘ discConj :=
  ⟨fun i => by rw [coreCircle_comp_discConj]; exact (h.tube i).comp_discConj,
    h.disjoint.mono fun _ _ hd => hd.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _),
    inferInstance⟩

namespace TubeExterior

/-- The tubes carried to the bordism on the manifold. -/
def closedTubes (t : Fin k → Circle × ℂ → M.carrier) :
    Fin k → Circle × ℂ → (closedBordism 2 M).carrier :=
  fun i => closedBordismDiffeomorph 2 M ∘ t i

theorem isFramedLinkTubes_closedTubes (h : IsFramedLinkTubes M.orientation t) :
    IsFramedLinkTubes (closedBordism 2 M).orientation (closedTubes t) :=
  ⟨fun i => (h.tube i).comp_of_range_subset (subset_univ _)
      (closedBordismDiffeomorph 2 M).injective.injOn
      (fun p _ => (closedBordismDiffeomorph 2 M).isLocalDiffeomorph p)
      (fun p _ => isOrientationPreserving_closedBordismDiffeomorph 2 M p),
    fun i j hij => by
      show Disjoint (range (closedBordismDiffeomorph 2 M ∘ t i))
        (range (closedBordismDiffeomorph 2 M ∘ t j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective (closedBordismDiffeomorph 2 M).injective (h.disjoint hij),
    inferInstance⟩

/-- A point of the manifold is off the carried cores when it is off every core. -/
theorem mem_coresExterior_closedTubes_iff {x : M.carrier} :
    closedBordismDiffeomorph 2 M x ∈ coresExterior (closedTubes t) ↔
      ∀ i, x ∉ coreCircle (t i) := by
  refine ⟨fun hx i => ?_, fun hx hc => ?_⟩
  · rintro ⟨z, rfl⟩
    exact hx (mem_iUnion.2 ⟨i, z, rfl⟩)
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 hc
    exact hx i ⟨z, (closedBordismDiffeomorph 2 M).injective hz⟩

/-- The carried manifold off the cores is the manifold off the cores. -/
theorem symm_notMem_coreCircle {w : (closedBordism 2 M).carrier}
    (hw : w ∈ coresExterior (closedTubes t)) (i : Fin k) :
    (closedBordismDiffeomorph 2 M).symm w ∉ coreCircle (t i) :=
  mem_coresExterior_closedTubes_iff.1
    (((closedBordismDiffeomorph 2 M).apply_symm_apply w).symm ▸ hw) i

variable [Nonempty (Fin k)]

/-- The exterior of tubes in a closed manifold, as a bordism out of their tori. -/
abbrev closedTubesExterior (h : IsFramedLinkTubes M.orientation t) :
    Bordism (tori k) (ClosedOrientedManifold.empty 2) :=
  tubesBlowup (isFramedLinkTubes_closedTubes h)

/-- The stretching of the exterior of the tubes into the manifold. -/
def tubesStretching (h : IsFramedLinkTubes M.orientation t) :
    (closedTubesExterior h).carrier → M.carrier :=
  stretchedTubesMap (isFramedLinkTubes_closedTubes h) (closedBordismDiffeomorph 2 M).symm

variable (h : IsFramedLinkTubes M.orientation t)

theorem injective_tubesStretching : Injective (tubesStretching h) :=
  injective_stretchedTubesMap _ (closedBordismDiffeomorph 2 M).symm.injective.injOn

/-- The stretching has as image what is off the open unit tubes. -/
theorem range_tubesStretching :
    range (tubesStretching h) = (⋃ i, t i '' {p | ‖p.2‖ < 1})ᶜ := by
  refine (range_stretchedTubesMap _).trans ?_
  have hb : Bijective ⇑(closedBordismDiffeomorph 2 M).symm :=
    (closedBordismDiffeomorph 2 M).symm.bijective
  rw [image_compl_eq hb, openUnitTubes, image_iUnion]
  refine congrArg compl (iUnion_congr fun i => ?_)
  rw [image_image]
  exact image_congr fun p _ => (closedBordismDiffeomorph 2 M).symm_apply_apply (t i p)

/-- Inside the filling the stretching is an orientation preserving local diffeomorphism. -/
theorem isLocalDiffeomorphAt_and_preservesOrientationAt_tubesStretching
    {x : (closedTubesExterior h).carrier}
    (hx : x ∈ (collarModel 2).interior (closedTubesExterior h).carrier) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ (tubesStretching h) x ∧
      PreservesOrientationAt (closedTubesExterior h).orientation M.orientation
        (tubesStretching h) x :=
  isLocalDiffeomorphAt_and_preservesOrientationAt_stretchedTubesMap _
    (fun v _ => (closedBordismDiffeomorph 2 M).symm.isLocalDiffeomorph v)
    (fun v _ => (isOrientationPreserving_closedBordismDiffeomorph 2 M).symm_diffeomorph v)
    fun y e => (LinkedBordism.notMem_zeroSections _ hx).1 ⟨y, e⟩

/-- A point off the closed unit tubes is the stretching of a point inside the filling. -/
theorem mem_image_interior_tubesStretching {z : M.carrier}
    (hz : ∀ i, z ∉ t i '' {p | ‖p.2‖ ≤ 1}) :
    z ∈ tubesStretching h '' (collarModel 2).interior (closedTubesExterior h).carrier := by
  obtain ⟨x, rfl⟩ : z ∈ range (tubesStretching h) := by
    rw [range_tubesStretching]
    intro hm
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hm
    exact hz i ⟨p, le_of_lt (show ‖p.2‖ < 1 from hp), he⟩
  refine mem_image_of_mem _ ?_
  rw [← ModelWithCorners.compl_boundary, (closedTubesExterior h).boundary_eq]
  rintro (⟨⟨y, s⟩, hs, rfl⟩ | ⟨⟨y, s⟩, -, -⟩)
  · obtain rfl : s = 0 := hs
    refine hz (toriIndex y).1 ⟨stretchTori (y, 0), by simp [Manifold.stretchedRadius_zero], ?_⟩
    rw [tubesStretching, ← Manifold.halfLineMk_of_nonpos le_rfl,
      stretchedTubesMap_inCollar _ y le_rfl (by norm_num)]
    exact ((closedBordismDiffeomorph 2 M).symm_apply_apply _).symm
  · exact isEmptyElim y

end TubeExterior

end Canon

end
