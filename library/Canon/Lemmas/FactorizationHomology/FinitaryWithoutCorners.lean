/-
Finitary surfaces without corners.
-/
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.CornerPoint

/-!
# Finitary surfaces without corners

Ayala and Francis call a manifold with boundary finitary if it has a finite good cover: the
non-empty intersections of its members are diffeomorphic to Euclidean space or to Euclidean
half-space.  These manifolds of dimension two are the finitary surfaces without corners.

## Main results

* `FactorizationHomology.Surface.isFinitary_and_forall_not_isCornerPoint_iff`
-/

universe u

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace FactorizationHomology

/-- Two model spaces are diffeomorphic if a linear isomorphism of the vector spaces takes the range
of one model onto that of the other. -/
theorem nonempty_diffeomorph_of_image_range {E E' H H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
    (φ : E ≃L[ℝ] E') (h : φ '' range I = range I') : Nonempty (H ≃ₘ^∞⟮I, I'⟯ H') := by
  have hφ : ∀ x, φ (I x) ∈ range I' := fun x => h ▸ mem_image_of_mem φ (mem_range_self x)
  have hφ' : ∀ y, φ.symm (I' y) ∈ range I := fun y => by
    obtain ⟨z, hz, e⟩ := h.ge (mem_range_self y)
    rwa [← e, φ.symm_apply_apply]
  exact ⟨{
    toFun x := I'.symm (φ (I x))
    invFun y := I.symm (φ.symm (I' y))
    left_inv x := by simp [I'.right_inv (hφ x)]
    right_inv y := by simp [I.right_inv (hφ' y)]
    contMDiff_toFun := I'.contMDiffOn_symm.comp_contMDiff (φ.contDiff.contMDiff.comp I.contMDiff) hφ
    contMDiff_invFun :=
      I.contMDiffOn_symm.comp_contMDiff (φ.symm.contDiff.contMDiff.comp I'.contMDiff) hφ' }⟩

namespace Surface

variable {s : Bool}

/-- The disk with no constrained coordinates is the plane. -/
theorem nonempty_diffeomorph_disk_empty :
    Nonempty (disk.{u} s ∅ ≃ₘ^∞⟮(disk.{u} s ∅).corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨Φ⟩ := nonempty_diffeomorph_of_image_range (orthantCorners ∅) (𝓡 2) (.refl ℝ _) (by
    simp [range_orthantCorners])
  exact ⟨(ModelDisk.diffeomorph.{u} (orthantCorners ∅) ∞).trans Φ⟩

/-- The disk with one constrained coordinate is the half-plane. -/
theorem nonempty_diffeomorph_disk_singleton (i : Fin 2) :
    Nonempty (disk.{u} s {i} ≃ₘ^∞⟮(disk.{u} s {i}).corners, 𝓡∂ 2⟯ EuclideanHalfSpace 2) := by
  obtain ⟨Φ⟩ := nonempty_diffeomorph_of_image_range (orthantCorners {i}) (𝓡∂ 2)
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)).toContinuousLinearEquiv (by
      rw [range_orthantCorners, range_modelWithCornersEuclideanHalfSpace]
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa using hx i (Finset.mem_singleton_self i)
      · refine fun hy => ⟨(LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)).symm y,
          fun j hj => ?_, LinearIsometryEquiv.apply_symm_apply _ y⟩
        obtain rfl := Finset.mem_singleton.1 hj
        simpa using hy)
  exact ⟨(ModelDisk.diffeomorph.{u} (orthantCorners {i}) ∞).trans Φ⟩

/-- **The finitary surfaces without corners are the finitary manifolds with boundary of the
source**: those with a finite good cover, in which every non-empty intersection of members is
diffeomorphic to the Euclidean plane or to the Euclidean half-plane. -/
theorem isFinitary_and_forall_not_isCornerPoint_iff {M : Surface.{u} s} :
    (M.IsFinitary ∧ ∀ x, ¬ M.IsCornerPoint x) ↔
      ∃ (m : ℕ) (U : Fin m → Opens M), (⨆ i, U i) = ⊤ ∧
        ∀ t : Finset (Fin m), t.Nonempty → ((t.inf U : Opens M) : Set M).Nonempty →
          Nonempty ((t.inf U : Opens M) ≃ₘ^∞⟮M.corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) ∨
            Nonempty ((t.inf U : Opens M) ≃ₘ^∞⟮M.corners, 𝓡∂ 2⟯ EuclideanHalfSpace 2) := by
  have key (V : Opens M) : (Nonempty (V ≃ₘ^∞⟮M.corners, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)) ∨
      Nonempty (V ≃ₘ^∞⟮M.corners, 𝓡∂ 2⟯ EuclideanHalfSpace 2)) ↔ ∃ σ ≠ Finset.univ,
        Nonempty (V ≃ₘ^∞⟮M.corners, (disk.{u} s σ).corners⟯ disk.{u} s σ) := by
    obtain ⟨Ψ⟩ := nonempty_diffeomorph_disk_empty.{u} (s := s)
    constructor
    · rintro (⟨⟨Φ⟩⟩ | ⟨⟨Φ⟩⟩)
      · exact ⟨∅, by decide, ⟨Φ.trans Ψ.symm⟩⟩
      · exact ⟨{0}, by decide, ⟨Φ.trans (nonempty_diffeomorph_disk_singleton 0).some.symm⟩⟩
    · rintro ⟨σ, hσ, ⟨Φ⟩⟩
      have : ∀ σ : Finset (Fin 2), σ ≠ Finset.univ → σ = ∅ ∨ ∃ i, σ = {i} := by decide
      obtain rfl | ⟨i, rfl⟩ := this σ hσ
      · exact .inl ⟨Φ.trans Ψ⟩
      · exact .inr ⟨Φ.trans (nonempty_diffeomorph_disk_singleton i).some⟩
  simp only [key]
  constructor
  · rintro ⟨⟨m, U, hU, h⟩, hM⟩
    refine ⟨m, U, hU, fun t ht hne => ?_⟩
    obtain ⟨σ, ⟨Φ⟩⟩ := h t ht hne
    refine ⟨σ, ?_, ⟨Φ⟩⟩
    rintro rfl
    let V := t.inf U
    obtain ⟨x, hx⟩ := Φ.surjective (ModelDisk.up (⟨0, fun _ _ => le_rfl⟩ : Orthant Finset.univ))
    exact hM x.1 (IsCornerPoint.of_restrict (U := V) (IsCornerPoint.of_isLocalDiffeomorphAt
      (N := M.restrict V) (f := Φ) (hx ▸ isCornerPoint_disk_zero) (Φ.isLocalDiffeomorph x)))
  · rintro ⟨m, U, hU, h⟩
    refine ⟨⟨m, U, hU, fun t ht hne => (h t ht hne).imp fun _ => And.right⟩, fun x hx => ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU ▸ Opens.mem_top x : x ∈ ⨆ i, U i)
    let V := Finset.inf {i} U
    have hV : x ∈ V := by simpa [V] using hi
    obtain ⟨σ, hσ, ⟨Φ⟩⟩ := h {i} (Finset.singleton_nonempty i) ⟨x, hV⟩
    have hx' : (M.restrict V).IsCornerPoint (⟨x, hV⟩ : V) :=
      IsCornerPoint.of_isLocalDiffeomorphAt (f := (Subtype.val : V → M)) (N := M.restrict V)
        (y := (⟨x, hV⟩ : V)) hx (isLocalDiffeomorph_opens_val (I := M.corners) V ⟨x, hV⟩)
    have hd : (disk.{u} s σ).IsCornerPoint (Φ ⟨x, hV⟩) :=
      IsCornerPoint.of_isLocalDiffeomorphAt (M := M.restrict V) (f := Φ.symm)
        (by rwa [Φ.symm_apply_apply]) (Φ.symm.isLocalDiffeomorph _)
    exact hσ (Finset.eq_univ_iff_forall.2 fun j => (hd.coord_eq_zero j).1)

end Surface

end FactorizationHomology
