import Canon.Braid.ErasingStrand

/-!
# The fibre of forgetting the last point of a configuration

## Main result

* `Braid.ConfigPureBraidGroup.exists_puncturedPlane_homeomorph`: the plane without the points
  `1, …, m` is the fibre of forgetting the last of `m + 1` points, over the points `1, …, m`.
-/

namespace Braid.ConfigPureBraidGroup

variable {m : ℕ}

/-- The last point of the configuration that a point of the fibre gives. -/
theorem fibreIncl_last (w : PuncturedPlane m) : (fibreIncl m w).1 (Fin.last m) = w.1 := by
  change (Fin.snoc (fun k : Fin m => slot k) w.1 : Fin (m + 1) → ℂ) _ = _
  rw [Fin.snoc_last]

/-- The first points of the configuration that a point of the fibre gives. -/
theorem fibreIncl_castSucc (w : PuncturedPlane m) (k : Fin m) :
    (fibreIncl m w).1 k.castSucc = slot k := by
  change (Fin.snoc (fun k : Fin m => slot k) w.1 : Fin (m + 1) → ℂ) _ = _
  rw [Fin.snoc_castSucc]

/-- **The punctured plane is the fibre** over the configuration `(1, …, m)` of the map that forgets
the last of `m + 1` points: a point `w` of it corresponds to the configuration `(1, …, m, w)`, and
only its base point to the base point `(1, …, m + 1)` of the configuration space. -/
theorem exists_puncturedPlane_homeomorph (m : ℕ) :
    ∃ e : PuncturedPlane m ≃ₜ {x // eraseLast m x = orderedBase m},
      (∀ w, (e w).1 = fibreIncl m w) ∧
        ∀ w, (e w).1 = orderedBase (m + 1) ↔ w = fibreBase m := by
  have key (x : {x // eraseLast m x = orderedBase m}) (k : Fin m) :
      x.1.1 k.castSucc = slot k :=
    congrFun (congrArg Subtype.val x.2) k
  let e : PuncturedPlane m ≃ₜ {x // eraseLast m x = orderedBase m} :=
    { toFun w := ⟨fibreIncl m w, Subtype.ext (funext (fibreIncl_castSucc w))⟩
      invFun x := ⟨x.1.1 (Fin.last m), fun k h =>
        (Fin.castSucc_lt_last k).ne (x.1.2 ((key x k).trans h))⟩
      left_inv w := Subtype.ext (fibreIncl_last w)
      right_inv x := Subtype.ext (Subtype.ext (funext fun i => by
        induction i using Fin.lastCases with
        | last => exact fibreIncl_last _
        | cast k => exact (fibreIncl_castSucc _ k).trans (key x k).symm))
      continuous_toFun := (fibreIncl m).continuous.subtype_mk _
      continuous_invFun := ((UnorderedConfigurationSpace.continuous_entry _).comp
        continuous_subtype_val).subtype_mk _ }
  refine ⟨e, fun _ => rfl, fun w => ?_⟩
  rw [← fibreIncl_fibreBase]
  exact ⟨fun h => e.injective (Subtype.ext h), fun h => congrArg (fibreIncl m) h⟩

end Braid.ConfigPureBraidGroup
