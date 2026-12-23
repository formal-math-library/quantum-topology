/-
Duality of the two half circles in a vacuum sector.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeDuality

/-!
# Duality of the two half circles in a vacuum sector

On a vacuum sector the algebra of the upper and that of the lower half circle act faithfully, and
each is the commutant of the other.

## Main results

* `ConformalNet.Sector.IsVacuum.upper_injective`, `ConformalNet.Sector.IsVacuum.lower_injective`:
  both actions are faithful.
* `ConformalNet.Sector.IsVacuum.centralizer_upper`,
  `ConformalNet.Sector.IsVacuum.centralizer_lower`: each is the commutant of the other.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet.Sector.IsVacuum

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B : Net} {D : BicolouredNet A B} {H : Sector D D}

/-- The upper half circle acts faithfully on a vacuum sector. -/
theorem upper_injective (h : H.IsVacuum) :
    Function.Injective (H.upper standard isUpper_standard) :=
  h.left_injective

/-- The lower half circle acts faithfully on a vacuum sector. -/
theorem lower_injective (h : H.IsVacuum) :
    Function.Injective (H.lower standard.reverse isLower_standard_reverse) := by
  obtain ⟨S, U, -, hr⟩ := h
  intro x y hxy
  obtain ⟨a, rfl⟩ := D.map_flip_surjective standard x
  obtain ⟨b, rfl⟩ := D.map_flip_surjective standard y
  refine congrArg (D.map standard.flip) ?_
  have hab : ∀ v, (S.right a).unop v = (S.right b).unop v := fun v => U.injective
    ((hr a v).trans ((DFunLike.congr_fun hxy (U v)).trans (hr b v).symm))
  refine star_injective (S.rep_injective (ContinuousLinearMap.ext fun v => S.J.injective ?_))
  have h₀ := hab (S.J v)
  rw [S.right_apply, S.right_apply, S.J_J] at h₀
  exact h₀

/-- **The commutant of the upper half circle is the lower one**, on a vacuum sector. -/
theorem centralizer_upper (h : H.IsVacuum) :
    Set.centralizer (Set.range (H.upper standard isUpper_standard)) =
      Set.range (H.lower standard.reverse isLower_standard_reverse) := by
  ext T
  constructor
  · intro hT
    obtain ⟨x, rfl⟩ := FieldTheoryResults.ConformalNets.exists_lower_of_commute_standard h T
      fun z => (hT _ ⟨z, rfl⟩).symm
    exact ⟨x, rfl⟩
  · rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
    exact H.upper_lower_comm _ _ (by norm_num [standard, reverse])
      (by norm_num [standard, reverse]) x y

/-- **The commutant of the lower half circle is the upper one**, on a vacuum sector. -/
theorem centralizer_lower (h : H.IsVacuum) :
    Set.centralizer (Set.range (H.lower standard.reverse isLower_standard_reverse)) =
      Set.range (H.upper standard isUpper_standard) := by
  rw [← h.centralizer_upper]
  ext T
  constructor
  · intro hT
    have hT' : T ∈ (IsNormalMap.range (H.upper standard isUpper_standard)
        (H.upper_normal _ _)) := by
      rw [← VonNeumannAlgebra.commutant_commutant (IsNormalMap.range _ _), mem_commutant_iff]
      intro g hg
      refine (hT g fun z hz => ?_)
      obtain ⟨x, rfl⟩ := hz
      exact mem_commutant_iff.1 hg _ (IsNormalMap.mem_range.2 ⟨x, rfl⟩)
    exact IsNormalMap.mem_range.1 hT'
  · rintro ⟨x, rfl⟩ y hy
    exact (hy _ ⟨x, rfl⟩).symm

end ConformalNet.Sector.IsVacuum

end
