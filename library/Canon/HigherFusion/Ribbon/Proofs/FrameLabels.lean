import Canon.HigherFusion.Ribbon.Proofs.ExactLabels
import Canon.HigherFusion.Ribbon.Proofs.LabelledCompletion
import Canon.Lemmas.Analysis.InnerProductSpace.RangeProjection

/-!
# Trivialisations of the normal planes as labels

An oriented framed tangle carries at every point a surjective linear map of space onto `ℝ^k` that
kills exactly the tangent space: a label over the normal plane, the orthogonal complement of the
kernel.  The units of the operators move these labels with the planes, so the tangles so labelled
are weakly equivalent to those labelled at the ends of paths of planes, and they present a
monoidal higher category with duals.

## Main definitions

* `HigherFusion.NormalFrames k n`: the surjective maps onto `ℝ^k`.
* `HigherFusion.normalPlane k n`: the complement of the kernel, continuous in the map.

## Main results

* `HigherFusion.ker_label`: the kernel of a label is the tangent space.
* `HigherFusion.exists_completion_normalFrames`
-/

open CategoryTheory Simplicial Opposite ContinuousLinearMap
open TangleGeneral.Labels HigherTangle HigherBord

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace HigherFusion

variable {k n : ℕ}

/-- The space in which the tangles lie. -/
abbrev TangleSpace (k n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))

/-- The surjective linear maps of space onto `ℝ^k`, with injective adjoints. -/
def NormalFrames (k n : ℕ) : Type :=
  {L : TangleSpace k n →L[ℝ] EuclideanSpace ℝ (Fin k) // Function.Injective (adjoint L)}

instance : TopologicalSpace (NormalFrames k n) :=
  instTopologicalSpaceSubtype

/-- Surjective maps have injective adjoints. -/
theorem injective_adjoint_of_surjective {L : TangleSpace k n →L[ℝ] EuclideanSpace ℝ (Fin k)}
    (hL : Function.Surjective L) : Function.Injective (adjoint L) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨v, rfl⟩ := hL w
  rw [← inner_self_eq_zero (𝕜 := ℝ), ← adjoint_inner_right, hw, inner_zero_right]

variable (k n) in
/-- The normal plane of a frame: the orthogonal complement of its kernel. -/
def normalPlane :
    C(NormalFrames k n, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))) where
  toFun L := ⟨RangeProjection.proj (adjoint L.1), RangeProjection.isStarProjection_proj L.2, by
    rw [RangeProjection.finrank_range_proj L.2, finrank_euclideanSpace_fin, Nat.zero_add]⟩
  continuous_toFun := Continuous.subtype_mk (RangeProjection.continuous_proj
    ((adjoint (𝕜 := ℝ) (E := TangleSpace k n)
      (F := EuclideanSpace ℝ (Fin k))).continuous.comp continuous_subtype_val) fun L => L.2) _

/-- The normal plane is the orthogonal complement of the kernel. -/
theorem toSubmodule_normalPlane (L : NormalFrames k n) :
    (normalPlane k n L).toSubmodule = L.1.kerᗮ := by
  change (RangeProjection.proj (adjoint L.1)).range = _
  rw [RangeProjection.range_proj L.2]
  have h := ContinuousLinearMap.orthogonal_range (adjoint L.1)
  rw [adjoint_adjoint] at h
  rw [← h, Submodule.orthogonal_orthogonal]

/-- A point of the Grassmannian is determined by its plane. -/
theorem grassmannian_ext {P Q : RealGrassmannian (0 + k) (TangleSpace k n)}
    (h : P.toSubmodule = Q.toSubmodule) : P = Q :=
  Subtype.ext (ContinuousLinearMap.IsStarProjection.ext P.2.1 Q.2.1 h)

/-- The kernel of the plane of a frame. -/
theorem ker_normalPlane (L : NormalFrames k n) : (normalPlane k n L).1.ker = L.1.ker := by
  obtain ⟨K, hK, hP⟩ := isStarProjection_iff_eq_starProjection.1 (normalPlane k n L).2.1
  have hr : K = L.1.kerᗮ := by
    rw [← toSubmodule_normalPlane L]
    change K = (normalPlane k n L).1.range
    rw [hP, Submodule.range_starProjection]
  rw [hP, Submodule.ker_starProjection]
  subst hr
  rw [Submodule.orthogonal_orthogonal]

/-- Frames are surjective. -/
theorem surjective_frame (L : NormalFrames k n) : Function.Surjective L.1 := fun z =>
  ⟨RangeProjection.rightInv L.1 z, DFunLike.congr_fun (RangeProjection.comp_rightInv L.2) z⟩

/-- The kernel of a label is the tangent space. -/
theorem ker_label {l : ℕ} {K : Fin (k + n) → ℕ}
    (σ : LabelledSimplex (normalPlane k n) K l) (q : points σ.M) :
    (σ.label q).1.ker = tangentSpace (fibre σ.M q.1.2) q.1.1 := by
  have h := (toSubmodule_normalPlane (σ.label q)).symm.trans (σ.toSubmodule_label q)
  rw [StableFraming.gaussPlane_self] at h
  rw [← Submodule.orthogonal_orthogonal (σ.label q).1.ker, h, Submodule.orthogonal_orthogonal]

/-- A unit has the inverse of the ring as a right and a left inverse. -/
theorem unit_inverse_apply (u : {u : Operators 0 k n // IsUnit u}) (v : TangleSpace k n) :
    u.1 (Ring.inverse u.1 v) = v ∧ Ring.inverse u.1 (u.1 v) = v :=
  ⟨DFunLike.congr_fun (Ring.mul_inverse_cancel _ u.2) v,
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ u.2) v⟩

/-- A frame moved by a unit of the operators of space. -/
def moveFrame : C({u : Operators 0 k n // IsUnit u} × NormalFrames k n, NormalFrames k n) where
  toFun p := ⟨p.2.1.comp (Ring.inverse p.1.1), injective_adjoint_of_surjective fun w => by
    have hs : Function.Surjective p.2.1 := by
      have h := RangeProjection.comp_rightInv p.2.2
      exact fun z => ⟨RangeProjection.rightInv p.2.1 z, DFunLike.congr_fun h z⟩
    obtain ⟨v, rfl⟩ := hs w
    exact ⟨p.1.1 v, congrArg p.2.1 (unit_inverse_apply p.1 v).2⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_subtype_val.comp continuous_snd).clm_comp ?_) _
    exact continuous_iff_continuousAt.2 fun p => by
      obtain ⟨u, hu⟩ := p.1.2
      exact ContinuousAt.comp (hu ▸ NormedRing.inverse_continuousAt u)
        (continuous_subtype_val.comp continuous_fst).continuousAt

/-- The identity moves no frame. -/
theorem moveFrame_one (L : NormalFrames k n) :
    moveFrame (⟨1, isUnit_one⟩, L) = L :=
  Subtype.ext (show L.1.comp (Ring.inverse (1 : Operators 0 k n)) = L.1 by
    rw [Ring.inverse_one]
    exact ContinuousLinearMap.comp_id _)

/-- Moved frames have conjugate planes. -/
theorem normalPlane_moveFrame (u : {u : Operators 0 k n // IsUnit u}) (L : NormalFrames k n)
    (P : RealGrassmannian (0 + k) (TangleSpace k n))
    (h : u.1 * (normalPlane k n L).1 = P.1 * u.1) : normalPlane k n (moveFrame (u, L)) = P := by
  refine grassmannian_ext ?_
  rw [toSubmodule_normalPlane]
  have hk : (moveFrame (u, L)).1.ker = P.1.ker := by
    ext v
    have hv : P.1 v = u.1 ((normalPlane k n L).1 (Ring.inverse u.1 v)) := by
      have h' := DFunLike.congr_fun h (Ring.inverse u.1 v)
      change u.1 ((normalPlane k n L).1 (Ring.inverse u.1 v)) =
        P.1 (u.1 (Ring.inverse u.1 v)) at h'
      rw [(unit_inverse_apply u v).1] at h'
      exact h'.symm
    change L.1 (Ring.inverse u.1 v) = 0 ↔ P.1 v = 0
    rw [hv]
    have hinj : Function.Injective u.1 := fun a b e => by
      rw [← (unit_inverse_apply u a).2, e, (unit_inverse_apply u b).2]
    rw [map_eq_zero_iff u.1 hinj]
    exact SetLike.ext_iff.1 (ker_normalPlane L).symm (Ring.inverse u.1 v)
  rw [hk]
  obtain ⟨K, hK, hP⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
  change _ = P.1.range
  rw [hP, Submodule.ker_starProjection, Submodule.range_starProjection,
    Submodule.orthogonal_orthogonal]

/-- Exact frames are frames at the ends of paths of planes. -/
theorem isWeakEquivalence_constPath_normalPlane (K : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence
      ((Labelled.map (a := normalPlane k n) (a' := pathStart (normalPlane k n))
        (constPath (normalPlane k n)) fun _ => rfl).app K) :=
  isWeakEquivalence_constPath (normalPlane k n) moveFrame moveFrame_one
    (fun u x P h => normalPlane_moveFrame u x P h) K

open HigherCat in
/-- **Tangles labelled by frames of their normal planes present a monoidal higher category with
duals**, their inner completion. -/
theorem exists_completion_normalFrames :
    ∃ (T₀ T : NUpleSimplicialSpace.{0} (k + n)) (i : Labelled (normalPlane k n) ⟶ T₀)
      (c : T₀ ⟶ T), (∀ K, IsWeakEquivalence (i.app K)) ∧ (∀ K, SSet.KanComplex (T₀.obj K)) ∧
        IsNFoldSegal T₀ ∧ (∀ j, j + 1 = k → IsJConnected j T₀) ∧
          Canon.MultiSimplicialSpace.IsInnerCompletion c ∧ IsDwyerKanEquivalence c ∧ IsKMonoidal k 0 T ∧ HasAdjoints T := by
  obtain ⟨T₀, T, i, c, hi, h⟩ := exists_completion_labelled (normalPlane k n)
  exact ⟨T₀, T, Labelled.map (a := normalPlane k n) (a' := pathStart (normalPlane k n))
      (constPath (normalPlane k n)) (fun _ => rfl) ≫ i, c,
    fun K => (isWeakEquivalence_constPath_normalPlane K).comp (hi K), h⟩

end HigherFusion

end
