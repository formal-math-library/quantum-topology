import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

namespace HT.Witnesses.Topology.Homotopy.Basic

open unitInterval

/-- The contraction `(t, x) ↦ t · x` of `I` onto `0`, from `const 0` to `id`, through maps
fixing `0`. -/
def intervalContraction :
    ContinuousMap.BasedHomotopy (ContinuousMap.const I (0 : I)) (ContinuousMap.id I)
      (0 : I) (0 : I) where
  toFun p := p.1 * p.2
  continuous_toFun := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)) _
  map_zero_left x := zero_mul x
  map_one_left x := one_mul x
  prop' t := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx ⊢
    subst hx
    exact mul_zero t

/-- The unit interval based at `0` is based homotopy equivalent to the one-point space.
 -/
def intervalPt :
    ContinuousMap.BasedHomotopyEquiv (0 : I) PUnit.unit.{1} where
  toFun := ⟨ContinuousMap.const I PUnit.unit, rfl⟩
  invFun := ⟨ContinuousMap.const PUnit (0 : I), rfl⟩
  left_inv := ⟨intervalContraction⟩
  right_inv := by
    have : (ContinuousMap.const I PUnit.unit).comp (ContinuousMap.const PUnit.{1} (0 : I)) =
        ContinuousMap.id PUnit := by ext
    rw [this]
    exact ContinuousMap.HomotopicWith.refl _ (fun _ h ↦ h)

/-- The model is not the identity: its two spaces are not even in bijection. -/
theorem not_subsingleton_interval : ¬ Subsingleton I :=
  fun h ↦ zero_ne_one (h.elim (0 : I) 1)

end HT.Witnesses.Topology.Homotopy.Basic

