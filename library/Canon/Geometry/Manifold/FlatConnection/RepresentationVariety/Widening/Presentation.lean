import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety

namespace PresentationWidening

open FlatConnection

/-- The relators `aₙ²`, one for each of the infinitely many generators `aₙ`, `n : ℕ`. -/
def squares : ℕ → FreeGroup ℕ := fun n => FreeGroup.of n ^ 2

/-- The relator map of `⟨aₙ, n : ℕ | aₙ²⟩` at the constant tuple `aₙ ↦ 1` of `ℤ/4` takes the
value `2` at every relator. -/
theorem relatorMap_const_one (n : ℕ) :
    relatorMap squares (fun _ => Multiplicative.ofAdd (1 : ZMod 4)) n =
      Multiplicative.ofAdd (2 : ZMod 4) := by
  change FreeGroup.lift (fun _ : ℕ => Multiplicative.ofAdd (1 : ZMod 4)) (FreeGroup.of n ^ 2) = _
  rw [map_pow, FreeGroup.lift_apply_of]
  decide

/-- The constant tuple `aₙ ↦ 2` of `ℤ/4` satisfies every relator `aₙ²`: it is a point of the
representation variety of the infinite presentation `⟨aₙ, n : ℕ | aₙ²⟩`. -/
theorem const_two_mem :
    (fun _ => Multiplicative.ofAdd (2 : ZMod 4)) ∈
      representationVariety (G := Multiplicative (ZMod 4)) squares := by
  funext n
  change FreeGroup.lift (fun _ : ℕ => Multiplicative.ofAdd (2 : ZMod 4)) (FreeGroup.of n ^ 2) = 1
  rw [map_pow, FreeGroup.lift_apply_of]
  decide

/-- The constant tuple `aₙ ↦ 1` of `ℤ/4` is not a point of the representation variety of
`⟨aₙ, n : ℕ | aₙ²⟩`: the variety is not all of `G^ℕ`. -/
theorem const_one_not_mem :
    (fun _ => Multiplicative.ofAdd (1 : ZMod 4)) ∉
      representationVariety (G := Multiplicative (ZMod 4)) squares := by
  intro h
  have h0 := congrFun h 0
  rw [relatorMap_const_one] at h0
  exact absurd h0 (by decide)

/-- The source's standing assumption fails at this instance: the type `ℕ` that indexes both the
generators and the relators of `⟨aₙ, n : ℕ | aₙ²⟩` is not finite, so it is no finite
presentation. -/
theorem squares_not_finite : ¬ Finite ℕ :=
  not_finite_iff_infinite.mpr inferInstance

/-- The printed case back: the finite presentation `⟨a | a²⟩` (`α = ι = Fin 1`) has the point
`a ↦ 2` of `ℤ/4`, and its generators and relators are finite. -/
theorem printed_case :
    (fun _ => Multiplicative.ofAdd (2 : ZMod 4)) ∈
        representationVariety (G := Multiplicative (ZMod 4))
          (fun _ : Fin 1 => FreeGroup.of (0 : Fin 1) ^ 2) ∧
      Finite (Fin 1) := by
  refine ⟨?_, inferInstance⟩
  funext j
  change FreeGroup.lift (fun _ : Fin 1 => Multiplicative.ofAdd (2 : ZMod 4))
    (FreeGroup.of 0 ^ 2) = 1
  rw [map_pow, FreeGroup.lift_apply_of]
  decide

end PresentationWidening
