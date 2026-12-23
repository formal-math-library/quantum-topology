import Canon.Lemmas.Braid.DiscMotion.BraidRelation
import Canon.Lemmas.Braid.DiscMotion.BraidHom

/-!
# The twists about three neighbouring punctures

For three neighbouring standard punctures `p_i`, `p_{i+1}`, `p_{i+2}` of the unit disc, the
twist about the middle one with the radius `4 / (n + 1)` turns the closed disc of radius
`2 / (n + 1)` about `p_{i+1}`, which contains the three punctures and no others, rigidly, and
fixes all the other punctures.  The twist by half a turn is a member of the group of the
punctured disc, and its class is the product of the classes of the half twists `σ_i`,
`σ_{i+1}`, `σ_i`.

## Main definitions

* `Braid.tripleHalfTwist n i hi`: the twist about `p_{i+1}` by half a turn, as a member of
  `discHomeoGroup (standardPunctures n)`.

## Main statements

* `Braid.mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist`: the class of the half turn is the
  threefold product `σ_i σ_{i+1} σ_i`.
-/

open Metric

namespace Braid

/-- The twist of the closed unit disc about the inner standard puncture `p_{i+1}` with the
radius `4 / (n + 1)` and the angle `a`: it turns the closed disc of radius `2 / (n + 1)` about
`p_{i+1}` rigidly by the angle `a` and fixes the points at distance at least `4 / (n + 1)`
from `p_{i+1}`. -/
noncomputable def tripleTwistHomeo (n i : ℕ) (hi : i + 2 < n) (a : ℝ) :
    closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1 :=
  DiscTwist.homeo (standardCoord n (i + 1)) (4 / ((n : ℝ) + 1)) (by positivity)
    (norm_standardCoord_succ_add_le hi) a

/-- The twists about `p_{i+1}` by the angles `f s` form an isotopy of the disc that follows the
path of turns with the same angles. -/
theorem follows_turnPath (n i : ℕ) (hi : i + 2 < n) (α : Equiv.Perm (Fin n)) (f : C(ℝ, ℝ))
    (hf : f 0 = 0) {y : DiscConf n} (h0 : turnConf n i hi α (f 0) = stdConf n α)
    (h1 : turnConf n i hi α (f 1) = y) :
    Follows (fun s : unitInterval => tripleTwistHomeo n i hi (f s))
      (turnPath n i hi α f h0 h1) := by
  refine ⟨⟨?_, fun z => Subtype.ext ?_, fun t z hz => Subtype.ext ?_⟩, fun t k z hz => ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact DiscTwist.continuous_rotate_comp _ continuous_const
      (f.continuous.comp (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd) fun _ => by positivity
  · show DiscTwist.rotate _ _ (f ((0 : unitInterval) : ℝ)) (z : ℂ) = z
    rw [Set.Icc.coe_zero, hf, DiscTwist.rotate_zero]
  · exact DiscTwist.rotate_of_norm_eq_one (by positivity) (norm_standardCoord_succ_add_le hi) _ hz
  · show DiscTwist.rotate _ _ _ (z : ℂ) = (turnConf n i hi α (f t)).1 k
    rw [hz]
    rfl

/-- The twist about `p_{i+1}` by half a turn is a member of the group of the disc with its
standard punctures: it exchanges `p_i` and `p_{i+2}` and fixes the other punctures. -/
theorem tripleTwistHomeo_pi_mem (n i : ℕ) (hi : i + 2 < n) :
    tripleTwistHomeo n i hi Real.pi ∈ discHomeoGroup (standardPunctures n) := by
  have h0 : turnConf n i hi 1 (halfTurnAngle true 0) = stdConf n 1 := by
    rw [halfTurnAngle_zero, turnConf_zero]
  have hφ := follows_turnPath n i hi 1 (halfTurnAngle true) (halfTurnAngle_zero true) h0
    (turnConf_turn_eq_left n ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl hi true 1 ▸
      congrArg (turnConf n i hi 1) (halfTurnAngle_one true))
  have hmem := hφ.mem_discHomeoGroup (range_stdConf n 1) (range_stdConf n _)
  have e : halfTurnAngle true ((1 : unitInterval) : ℝ) = Real.pi := by
    rw [Set.Icc.coe_one, halfTurnAngle_one]
    rfl
  have e' : tripleTwistHomeo n i hi (halfTurnAngle true ((1 : unitInterval) : ℝ)) =
      tripleTwistHomeo n i hi Real.pi := by rw [e]
  rw [← e']
  exact hmem

/-- The twist about the standard puncture `p_{i+1}` by half a turn, counterclockwise, as a
member of the group of the disc with its standard punctures: the three punctures `p_i`,
`p_{i+1}`, `p_{i+2}` turn rigidly about the middle one. -/
noncomputable def tripleHalfTwist (n i : ℕ) (hi : i + 2 < n) :
    discHomeoGroup (standardPunctures n) :=
  ⟨tripleTwistHomeo n i hi Real.pi, tripleTwistHomeo_pi_mem n i hi⟩

/-- The class of the half turn about `p_{i+1}` is the mapping class of the path of turns that
accompanies a product of three rotations. -/
theorem motionClass_turnPath_halfTurnAngle (n i : ℕ) (hi : i + 2 < n) {y : DiscConf n}
    (hy : Set.range y.1 = punctures (standardPunctures n))
    (h0 : turnConf n i hi 1 (halfTurnAngle true 0) = stdConf n 1)
    (h1 : turnConf n i hi 1 (halfTurnAngle true 1) = y) :
    motionClass (range_stdConf n 1) hy (turnPath n i hi 1 (halfTurnAngle true) h0 h1) =
      QuotientGroup.mk (tripleHalfTwist n i hi) := by
  rw [motionClass_eq_of_follows _ _
    (follows_turnPath n i hi 1 (halfTurnAngle true) (halfTurnAngle_zero true) h0 h1)]
  refine congrArg _ (Subtype.ext ?_)
  show tripleTwistHomeo n i hi (halfTurnAngle true ((1 : unitInterval) : ℝ)) =
    tripleTwistHomeo n i hi Real.pi
  rw [Set.Icc.coe_one, halfTurnAngle_one]
  rfl

/-- The product of the classes of the half twists `σ_i`, `σ_{i+1}`, `σ_i` is the class of the
half turn of the three punctures `p_i`, `p_{i+1}`, `p_{i+2}` about the middle one. -/
theorem mk_halfTwist_mul_mul_eq_mk_tripleHalfTwist (n : ℕ) (i j : Fin (n - 1))
    (hij : (i : ℕ) + 1 = j) (hi : (i : ℕ) + 2 < n) :
    (QuotientGroup.mk (halfTwist n i) * QuotientGroup.mk (halfTwist n j) *
        QuotientGroup.mk (halfTwist n i) : ↥(discHomeoGroup (standardPunctures n)) ⧸
          Homeomorph.isotopicToOne (discHomeoGroup (standardPunctures n))) =
      QuotientGroup.mk (tripleHalfTwist n i hi) := by
  have h0 : turnConf n i hi 1 (halfTurnAngle true 0) = stdConf n 1 := by
    rw [halfTurnAngle_zero, turnConf_zero]
  have h1 : turnConf n i hi 1 (halfTurnAngle true 1) = stdConf n (BraidGroup.adjSwap n i *
      (BraidGroup.adjSwap n j * (BraidGroup.adjSwap n i * 1))) := by
    rw [halfTurnAngle_one]
    exact turnConf_turn_eq_left n i j hij hi true 1
  have hW := motionClass_eq_of_homotopic (range_stdConf n 1) (range_stdConf n _)
    (rotPath_trans_homotopic_turnPath_left n i j hij hi true 1 h0 h1)
  rw [motionClass_rotPath_trans_trans] at hW
  rw [hW]
  exact motionClass_turnPath_halfTurnAngle n i hi _ h0 h1

end Braid
