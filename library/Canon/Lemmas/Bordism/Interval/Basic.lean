/-
Collars of the interval.
-/
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Sum
import Mathlib.Topology.Connected.Clopen

/-!
# Collars of the interval

* `BordismB.intervalFlip`: the flip `s ↦ 1 - s` of the interval, as a diffeomorphism.
* `BordismB.intervalInCollar`: the collar of the end point `0` of the interval `[0, 1]`: the point
  with half-line coordinate `t` goes to `t / (1 + 2 t)`.
* `BordismB.isLocalDiffeomorph_intervalInCollar`: the collar of the end point `0` of the interval is
  a local diffeomorphism.
* `BordismB.isLocalDiffeomorph_intervalOutCollar`: the collar of the end point `1` of the interval
  is a local diffeomorphism.
* `BordismB.injective_intervalInCollar`: the collar of the end point `0` of the interval is
  injective.
* `BordismB.injective_intervalOutCollar`: the collar of the end point `1` of the interval is
  injective.
* `BordismB.disjoint_range_intervalCollars`: the images of the two collars of the interval are
  disjoint: one lies in `[0, 1/2)`, the other in `(1/2, 1]`.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

/-! ### The interval -/

namespace BordismB

/-- The collar of the end point `0` of the interval `[0, 1]`: the point with half-line coordinate
`t` goes to `t / (1 + 2 t)`. -/
def intervalInCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) : Icc (0 : ℝ) 1 :=
  (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1

/-- The collar of the end point `0` of the interval is a local diffeomorphism. -/
theorem isLocalDiffeomorph_intervalInCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Icc (0 : ℝ) 1)
    (isLocalDiffeomorph_cylinderInCollar (I := 𝓡 0) (X := EuclideanSpace ℝ (Fin 0)) p)
    (isLocalDiffeomorph_fst_prod_euclidean_zero (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞ _)

/-- The collar of the end point `1` of the interval is a local diffeomorphism. -/
theorem isLocalDiffeomorph_intervalOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Icc (0 : ℝ) 1)
    (isLocalDiffeomorph_cylinderOutCollar (I := 𝓡 0) (X := EuclideanSpace ℝ (Fin 0)) p)
    (isLocalDiffeomorph_fst_prod_euclidean_zero (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞ _)

/-- The collar of the end point `0` of the interval is injective. -/
theorem injective_intervalInCollar :
    Function.Injective (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
      (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1) := by
  intro p q hpq
  exact injective_cylinderInCollar (Prod.ext hpq (Subsingleton.elim _ _))

/-- The collar of the end point `1` of the interval is injective. -/
theorem injective_intervalOutCollar :
    Function.Injective (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
      (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) := by
  intro p q hpq
  exact injective_cylinderOutCollar (Prod.ext hpq (Subsingleton.elim _ _))

/-- The images of the two collars of the interval are disjoint: one lies in `[0, 1/2)`, the
other in `(1/2, 1]`. -/
theorem disjoint_range_intervalCollars :
    Disjoint
      (range fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1)
      (range fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := cylinderInCollar_fst_lt p
  have h2 := cylinderOutCollar_fst_gt q
  have h3 : ((cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) q).1 : ℝ) =
      ((cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1 : ℝ) := congrArg Subtype.val hq
  exact h1.not_ge (h2.le.trans h3.le)

/-- The boundary of the interval consists of the values of its two collars at `t = 0`, namely
the end points `0` and `1`. -/
theorem boundary_interval :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) =
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1) '' {p | p.1.1 0 = 0} ∪
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) '' {p | p.1.1 0 = 0} := by
  rw [boundary_Icc]
  ext z
  constructor
  · rintro (hz | hz)
    · left
      refine ⟨(halfLineMk 0, 0), by simp [halfLineMk], Subtype.ext ?_⟩
      show ((cylinderInCollar (EuclideanSpace ℝ (Fin 0)) (halfLineMk 0, 0)).1 : ℝ) = z
      rw [cylinderInCollar_fst]
      simp [collarProfile_zero, hz]
    · right
      refine ⟨(halfLineMk 0, 0), by simp [halfLineMk], Subtype.ext ?_⟩
      show ((cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) (halfLineMk 0, 0)).1 : ℝ) = z
      rw [cylinderOutCollar_fst]
      have hz' : z = ⊤ := hz
      simp [collarProfile_zero, hz']
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff p).2 hp))
    · exact Or.inr (Subtype.ext ((cylinderOutCollar_fst_eq_one_iff p).2 hp))

/-- For the positive point, the collar of the end point `0` of the interval preserves
orientation: the product orientation of `[0, ∞) × ℝ⁰` goes to the standard orientation of the
segment. -/
theorem preserves_intervalInCollar :
    (halfLine.prod (Manifold.Orientation.euclidean 0)).Preserves (Manifold.Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1) := fun p =>
  Manifold.Orientation.PreservesAt.comp
    (g := fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t)))
    (f := Prod.fst) (preserves_collarProfile p.1)
    (halfLine.preservesAt_fst_prod_euclidean_zero p) (mdifferentiable_collarProfile p.1)
    mdifferentiableAt_fst

/-- For the positive point, the collar of the end point `1` of the interval reverses
orientation. -/
theorem reverses_intervalOutCollar :
    (halfLine.prod (Manifold.Orientation.euclidean 0)).Reverses (Manifold.Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) := fun p =>
  Manifold.Orientation.PreservesAt.comp
    (g := fun t : EuclideanHalfSpace 1 =>
      projIcc (0 : ℝ) 1 zero_le_one (1 - collarProfile (halfLineCoord t)))
    (f := Prod.fst) (reverses_one_sub_collarProfile p.1)
    (halfLine.preservesAt_fst_prod_euclidean_zero p) (mdifferentiable_one_sub_collarProfile p.1)
    mdifferentiableAt_fst

/-- The flip `s ↦ 1 - s` of the interval `[0, 1]`, as a diffeomorphism. -/
def intervalFlip : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun := unitInterval.symm
  invFun := unitInterval.symm
  left_inv := unitInterval.symm_symm
  right_inv := unitInterval.symm_symm
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨unitInterval.continuous_symm, ?_⟩
    have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => 1 - s) :=
      (contDiff_const.sub contDiff_id).contMDiff
    exact h.comp contMDiff_subtypeVal_Icc
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    refine ⟨unitInterval.continuous_symm, ?_⟩
    have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s : ℝ => 1 - s) :=
      (contDiff_const.sub contDiff_id).contMDiff
    exact h.comp contMDiff_subtypeVal_Icc

/-- The real coordinate of the flip of a point of the interval. -/
theorem coe_intervalFlip (z : Icc (0 : ℝ) 1) : (intervalFlip z : ℝ) = 1 - z := rfl

end BordismB
