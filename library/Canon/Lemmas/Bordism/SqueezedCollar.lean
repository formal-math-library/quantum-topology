/-
A collar of an end of a cylinder squeezed away from the boundary.
-/
import Canon.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.Manifold.HalfLineIcc
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The squeezed collar of a cylinder

The collar `(t, x) ↦ (t / (1 + 2 t), x)` of the end `{0} × X` of the cylinder `[0, 1] × X`,
followed by a diffeomorphism of the segment which fixes `[0, 1/8]` and carries `[0, 1/2)` into
`[0, 1/4)`.  It is again a collar of that end, it agrees with the first collar where the
half-line coordinate is at most `1/6`, and it is another map.

## Main definitions

* `BordismB.squeezedCollar X`: the squeezed collar of the end `{0} × X` of `[0, 1] × X`.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace BordismB

/-- The squeezed collar of the end `{0} × X` of the cylinder `[0, 1] × X`: the collar
`(t, x) ↦ (t / (1 + 2 t), x)` followed by the squeeze of the segment. -/
def squeezedCollar (X : Type) (p : EuclideanHalfSpace 1 × X) : Icc (0 : ℝ) 1 × X :=
  (intervalSqueeze (cylinderInCollar X p).1, p.2)

section Collar

variable {X : Type}

/-- The squeezed collar agrees with the collar of the end `{0} × X` where the half-line
coordinate is at most `1/6`. -/
theorem squeezedCollar_of_le {p : EuclideanHalfSpace 1 × X} (hp : halfLineCoord p.1 ≤ 1 / 6) :
    squeezedCollar X p = cylinderInCollar X p := by
  refine Prod.ext (intervalSqueeze_of_le ?_) rfl
  rw [cylinderInCollar_fst, collarProfile, div_le_iff₀ (by linarith [halfLineCoord_nonneg p.1])]
  linarith

/-- The points of the squeezed collar lie in `[0, 1/4) × X`. -/
theorem squeezedCollar_fst_lt (p : EuclideanHalfSpace 1 × X) :
    ((squeezedCollar X p).1 : ℝ) < 1 / 4 :=
  coe_intervalSqueeze_lt (cylinderInCollar_fst_lt p)

/-- The squeezed collar is injective. -/
theorem injective_squeezedCollar : Function.Injective (squeezedCollar X) :=
  (intervalSqueeze.injective.prodMap Function.injective_id).comp injective_cylinderInCollar

/-- The images of the squeezed collar and of the collar of the end `{1} × X` are disjoint. -/
theorem disjoint_range_squeezedCollar :
    Disjoint (range (squeezedCollar X)) (range (cylinderOutCollar X)) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := squeezedCollar_fst_lt p
  have h2 : 1 / 2 < ((cylinderOutCollar X q).1 : ℝ) := cylinderOutCollar_fst_gt q
  rw [hq] at h2
  linarith

/-- The squeezed collar and the collar of the end `{0} × X` have the same points at half-line
coordinate `0`. -/
theorem image_squeezedCollar :
    squeezedCollar X '' {p | p.1.1 0 = 0} = cylinderInCollar X '' {p | p.1.1 0 = 0} := by
  apply Set.image_congr
  intro p hp
  have hp' : halfLineCoord p.1 = 0 := hp
  exact squeezedCollar_of_le (by rw [hp']; norm_num)

end Collar

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
  [ChartedSpace H X]

/-- The squeezed collar is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squeezedCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ (squeezedCollar X) := fun p =>
  IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod I) (Icc (0 : ℝ) 1 × X)
    (isLocalDiffeomorph_cylinderInCollar p)
    ((intervalSqueeze.prodCongr (Diffeomorph.refl I X ∞)).isLocalDiffeomorph _)

/-- The real coordinate of the squeezed profile `t ↦ squeeze (t / (1 + 2 t))`. -/
theorem coe_intervalSqueeze_projIcc (t : EuclideanHalfSpace 1) :
    ((intervalSqueeze (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) :
      Icc (0 : ℝ) 1) : ℝ) = (lineSqueeze ∘ collarProfile) (halfLineCoord t) := by
  rw [coe_intervalSqueeze, coe_projIcc_collarProfile]
  rfl

/-- The squeezed collar preserves orientation, from the product of the orientation of the half
line and an orientation of `X` to the product of the standard orientation of the segment and
that orientation. -/
theorem preserves_squeezedCollar [FiniteDimensional ℝ E] [IsManifold I ∞ X]
    (o : Manifold.Orientation I X) :
    (halfLine.prod o).Preserves ((Manifold.Orientation.icc 0 1).prod o) (squeezedCollar X) := by
  have key : ∀ t : EuclideanHalfSpace 1, ∃ d : ℝ, 0 < d ∧
      HasDerivAt (lineSqueeze ∘ collarProfile) d (halfLineCoord t) := by
    intro t
    obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg t)
    have hΦ : HasDerivAt lineSqueeze (deriv lineSqueeze (collarProfile (halfLineCoord t)))
        (collarProfile (halfLineCoord t)) :=
      ((lineSqueeze.contMDiff.contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
    exact ⟨_, mul_pos (deriv_lineSqueeze_pos _) hd, hΦ.comp (halfLineCoord t) hφ⟩
  refine Manifold.Orientation.Preserves.prodMap
    (f := fun t : EuclideanHalfSpace 1 =>
      intervalSqueeze (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))))
    (g := id) (fun t => ?_) (Manifold.Orientation.Preserves.id o) (fun t => ?_)
    mdifferentiable_id
  · obtain ⟨d, hd, h⟩ := key t
    exact Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos coe_intervalSqueeze_projIcc h hd
  · obtain ⟨d, -, h⟩ := key t
    exact mdifferentiableAt_halfLine_icc coe_intervalSqueeze_projIcc h

end Smooth

end BordismB
