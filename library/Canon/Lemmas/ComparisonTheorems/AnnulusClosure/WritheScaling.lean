/-
The skeins of a plane region for the parameters `1` and `x` differ by powers of `x`.
-/
import Canon.Homfly.SkeinPushMap
import Canon.Lemmas.Homfly.PlaneValue.Circle
import Canon.Lemmas.Homfly.Writhe.Crossing
import Canon.Lemmas.Homfly.Writhe.Twist

/-!
# Scaling the skein by the writhe

The parameter `x` of the crossing relation can be absorbed into the links: the links times
`x ^ (-w)`, where `w` is the writhe, satisfy the relations for the parameter `1`.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_writheScaling`: the linear map from the skein for `1` to the
  skein for `x`.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly

variable {R : Type*} [CommRing R] {F : Set ℂ} {x v : Rˣ} {z : R}

/-- The class of a multiple of a link. -/
theorem proj_single (D : ClosedLink F) (c : R) :
    ClosedSkein.proj F x v z (Finsupp.single (Quot.mk _ D) c) = c • ClosedSkein.mk x v z D := by
  rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, smul_eq_mul, mul_one]
  rfl

/-- The relators vanish in the skein. -/
theorem proj_relator {w : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) →₀ R}
    (hw : w ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z) :
    ClosedSkein.proj F x v z w = 0 := by
  rw [← map_zero (ClosedSkein.proj F x v z)]
  exact ClosedSkein.proj_eq_proj_iff.2 (Submodule.subset_span (by rwa [sub_zero]))

variable (F x v z)

/-- **Scaling by the writhe**: the links times `x` to the power of minus their writhe satisfy the
relations of the skein for the parameter `1`. -/
theorem exists_writheScaling : ∃ S : ClosedSkein F 1 v z →ₗ[R] ClosedSkein F x v z,
    ∀ L, S (ClosedSkein.mk 1 v z L) =
      ((x ^ (-L.1.writhe) : Rˣ) : R) • ClosedSkein.mk x v z L := by
  let e : Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)) → ClosedSkein F x v z :=
    Quot.lift (fun L => ((x ^ (-L.1.writhe) : Rˣ) : R) • ClosedSkein.mk x v z L) fun T T' h => by
      rw [writhe_eq_of_isotopic h, ClosedSkein.mk, ClosedSkein.mk, Quot.sound h]
  have hle : Submodule.span R (skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) 1 v z ∪
      circleRelators F v z) ≤ LinearMap.ker (Finsupp.linearCombination R e) := by
    refine Submodule.span_le.2 ?_
    rintro w ((⟨φ, Tp, Tm, T₀, hφ, hp, hm, h₀, ham, ha₀, rfl⟩ | ⟨φ, T, T', hφ, h, h', ha, rfl⟩) |
      ⟨φ, T, T', hφ, h, h', ha, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, Finsupp.linearCombination_single, e]
    · have key := proj_relator (Or.inl (Or.inl ⟨φ, Tp, Tm, T₀, hφ, hp, hm, h₀, ham, ha₀, rfl⟩) :
        _ ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z)
      simp only [map_sub, proj_single] at key
      have wp := writhe_sub_of_positiveCrossing hφ.1 Tp.2 T₀.2 hp h₀ ha₀
      have wm := writhe_sub_of_negativeCrossing hφ.1 Tm.2 T₀.2 hm h₀ (ham.symm.trans ha₀)
      rw [show -Tp.1.writhe = -T₀.1.writhe + -1 by omega,
        show -Tm.1.writhe = -T₀.1.writhe + 1 by omega, zpow_add, zpow_add, zpow_neg_one, zpow_one,
        Units.val_mul, Units.val_mul, inv_one, Units.val_one]
      linear_combination (norm := module) ((x ^ (-T₀.1.writhe) : Rˣ) : R) • key
    · have key := proj_relator (Or.inl (Or.inr ⟨φ, T, T', hφ, h, h', ha, rfl⟩) :
        _ ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z)
      simp only [map_sub, proj_single] at key
      have hw := writhe_sub_of_twistedStrand hφ.1 T.2 T'.2 h h' ha
      rw [show -T'.1.writhe = -T.1.writhe + 1 by omega, zpow_add, zpow_one, Units.val_mul,
        Units.val_one]
      linear_combination (norm := module) ((x ^ (-T.1.writhe) : Rˣ) : R) • key
    · have key := proj_relator (Or.inr ⟨φ, T, T', hφ, h, h', ha, rfl⟩ :
        _ ∈ skeinRelators (thickening F) (IsSurfaceTangle F ∅ ∅) x v z ∪ circleRelators F v z)
      simp only [map_sub, proj_single] at key
      rw [writhe_eq_of_trivialCircle hφ.1 h h' ha]
      linear_combination (norm := module) ((x ^ (-T.1.writhe) : Rˣ) : R) • key
  exact ⟨Submodule.liftQ _ _ hle, fun L =>
    (Submodule.liftQ_apply _ _ _).trans (by simp [e])⟩

end ComparisonTheorems.AnnulusClosure
