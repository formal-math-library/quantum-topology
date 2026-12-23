import Canon.RepresentationTheory.Homological.ContinuousCohomology

namespace HT.Witnesses.RepresentationTheory.Homological.ContinuousCohomology

/-- The action of `ℤ_[p]ˣ` on `ℤ_[p]` by multiplication, as a continuous representation. -/
noncomputable def unitsMulRep (p : ℕ) [Fact p.Prime] :
    ContRepresentation ℤ_[p] ℤ_[p]ˣ ℤ_[p] :=
  .ofMonoidHom
    { toFun := fun u => (u : ℤ_[p]) • ContinuousLinearMap.id ℤ_[p] ℤ_[p]
      map_one' := by ext; simp
      map_mul' := fun u v => by ext; simp }

/-- The object `ℤ_[2]` of `TopRep ℤ_[2] ℤ_[2]ˣ` with the multiplication action of the units. -/
noncomputable abbrev unitsMulTopRep : TopRep.{0} ℤ_[2] ℤ_[2]ˣ :=
  TopRep.of (unitsMulRep 2)

/-- `ℤ_2` with the multiplication action of the profinite group `ℤ_2ˣ` is a profinite module:
an object of `C_2(ℤ_2ˣ)` on which the group acts non-trivially (`-1` acts by `-1`). -/
theorem unitsMulTopRep_isProfinite : unitsMulTopRep.IsProfinite where
  compactSpace := inferInstanceAs (CompactSpace ℤ_[2])
  t2Space := inferInstanceAs (T2Space ℤ_[2])
  totallyDisconnectedSpace := inferInstanceAs (TotallyDisconnectedSpace ℤ_[2])
  continuous_action := by
    change Continuous fun q : ℤ_[2]ˣ × ℤ_[2] => (q.1 : ℤ_[2]) * q.2
    exact (Units.continuous_val.comp continuous_fst).mul continuous_snd

/-- The action is non-trivial: `-1 ∈ ℤ_[2]ˣ` sends `1` to `-1 ≠ 1`. -/
theorem unitsMulTopRep_action_ne_trivial :
    unitsMulTopRep.ρ (-1) (1 : ℤ_[2]) ≠ 1 := by
  change ((-1 : ℤ_[2]ˣ) : ℤ_[2]) * 1 ≠ 1
  intro h
  have h2 : ((2 : ℕ) : ℤ_[2]) = 0 := by
    have : (-1 : ℤ_[2]) = 1 := by simpa using h
    push_cast
    linear_combination -this
  exact absurd h2 (by
    intro h0
    have := congrArg (‖·‖) h0
    simp at this)

end HT.Witnesses.RepresentationTheory.Homological.ContinuousCohomology
