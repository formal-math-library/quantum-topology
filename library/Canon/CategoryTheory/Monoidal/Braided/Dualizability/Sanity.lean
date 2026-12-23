import Canon.CategoryTheory.Monoidal.Braided.Dualizability
import Canon.Lemmas.PrTensor.CpRigidComparison
import Canon.Lemmas.PrTensor.IdempotentRep
import Canon.Lemmas.PrTensor.ModuleCells
import Canon.Lemmas.PrTensor.MonotoneDay
import Canon.Lemmas.PrTensor.PrComparison

/-!
# Tests for cp-rigidity in `CategoryTheory.Pr`

`CategoryTheory.Pr.IsCPRigid` is cp-rigidity: enough compact projectives, each with a left
and a right dual. The tests identify it with `PrTensor.IsCpRigid` of the library of
statements (`isCPRigid_iff_isCpRigid`); modules over a commutative algebra, in particular
vector spaces, are cp-rigid; vector spaces with an idempotent endomorphism (enough compact
projectives, one of them without dual) and functors on the unbounded monotone maps with Day
convolution (duals on one side only) are not.
-/

namespace CategoryTheory.DualizabilitySanity

universe w v u

open Limits MonoidalCategory Pr PrTensorLemmas

/-! ### Cp-rigid tensor categories -/

section CpRigid

variable (k : Type u) [Field k]

/-- Over a field and in the universes of the presentable setting, `Pr.IsCPRigid` says that the
category has enough compact projectives, in the sense of
`PrTensor.HasEnoughCompactProjectives`, and that every compact projective object has a left
dual and a right dual. -/
theorem isCPRigid_iff (A : Pr.{u, u, u + 1} k) [MonoidalCategory A] :
    A.IsCPRigid ↔ PrTensor.HasEnoughCompactProjectives k A ∧
      ∀ x : A, PrTensor.IsCompactProjective k x →
        Nonempty (HasLeftDual x) ∧ Nonempty (HasRightDual x) := by
  have : HasColimitsOfSize.{u, u} A := by
    obtain ⟨κ, hκ, h'⟩ := IsLocallyPresentable.exists_cardinal.{u} A
    infer_instance
  exact and_congr (exists_small_generating_iff_hasEnoughCompactProjectives k A) Iff.rfl

/-- For a tensor category in `Pr`, over a field and in the universes of the presentable
setting, `Pr.IsCPRigid` is the cp-rigidity `PrTensor.IsCpRigid` of the library of
statements. -/
theorem isCPRigid_iff_isCpRigid (A : Pr.{u, u, u + 1} k) [MonoidalCategory A]
    [IsTensorCategory k A] : A.IsCPRigid ↔ PrTensor.IsCpRigid k A := by
  rw [isCPRigid_iff]
  constructor
  · rintro ⟨hgen, hdual⟩
    obtain ⟨hl, hr⟩ := IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
    exact
      { locallyPresentable := A.isLocallyPresentable
        monoidalPreadditiveB := monoidalPreadditive_of_isTensorCategory A
        monoidalLinear := monoidalLinear_of_isTensorCategory A
        preservesColimits_tensorLeft := fun x => by
          obtain ⟨_, _, h⟩ := hl x
          exact h
        preservesColimits_tensorRight := fun x => by
          obtain ⟨_, _, h⟩ := hr x
          exact h
        hasEnoughCompactProjectives := hgen
        hasRightDual_of_isCompactProjective := fun x hx => (hdual x hx).2
        hasLeftDual_of_isCompactProjective := fun x hx => (hdual x hx).1 }
  · intro h
    exact ⟨h.hasEnoughCompactProjectives, fun x hx =>
      ⟨h.hasLeftDual_of_isCompactProjective x hx, h.hasRightDual_of_isCompactProjective x hx⟩⟩

/-- Modules over a commutative algebra are cp-rigid: the algebra is a compact projective
generator, and the compact projective objects are the finitely generated projective modules,
which have duals. -/
theorem isCPRigid_moduleCat_algebra (R : Type u) [CommRing R] [Algebra k R] :
    (@Pr.mk k _ (ModuleCat.{u} R) _ _ _ (isLocallyPresentable_moduleCat_algebra k R)).IsCPRigid :=
  (isCPRigid_iff k
    (@Pr.mk k _ (ModuleCat.{u} R) _ _ _ (isLocallyPresentable_moduleCat_algebra k R))).2
    ⟨(isCpRigid_moduleCat_algebra k R).hasEnoughCompactProjectives,
    fun x hx => ⟨(isCpRigid_moduleCat_algebra k R).hasLeftDual_of_isCompactProjective x hx,
      (isCpRigid_moduleCat_algebra k R).hasRightDual_of_isCompactProjective x hx⟩⟩

/-- Enough compact projectives do not suffice: the vector spaces with an idempotent
endomorphism (representations of the monoid `WithZero Unit`), with the tensor product of
representations, have enough compact projectives but are not cp-rigid. The line on which the
idempotent acts by zero is compact projective and has no dual. -/
theorem not_isCPRigid_action_withZero_unit :
    ¬ (@Pr.mk k _ (Action (ModuleCat.{u} k) (WithZero Unit)) _ _ _
      (isLocallyPresentable_action_withZero_unit k)).IsCPRigid := by
  rintro ⟨-, h⟩
  obtain ⟨X, hX, hR, -⟩ := exists_isCompactProjective_isEmpty_hasDual_action_withZero_unit k
  obtain ⟨d⟩ := (h X hX).2
  exact hR.false d

/-- Right duals of the compact projective objects do not suffice: the functors from the
unbounded monotone maps `ℕ → ℕ` to vector spaces, with Day convolution, have enough compact
projectives, each with a right dual, but are not cp-rigid. The functor corepresented by the
successor map has no left dual. -/
theorem not_isCPRigid_monotoneDay :
    ¬ (@Pr.mk k _ (MonotoneDay k) _ _ _ (isLocallyPresentable_monotoneDay k)).IsCPRigid := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx, hl⟩ := exists_isCompactProjective_isEmpty_hasLeftDual_monotoneDay k
  obtain ⟨d⟩ := (h x hx).1
  exact hl.false d

/-- Left duals of the compact projective objects do not suffice either: with the tensor
product of the monotone maps reversed, the functors to vector spaces have enough compact
projectives, each with a left dual, but are not cp-rigid. -/
theorem not_isCPRigid_monotoneDayMop :
    ¬ (@Pr.mk k _ (MonotoneDayMop k) _ _ _ (isLocallyPresentable_monotoneDayMop k)).IsCPRigid := by
  rintro ⟨-, h⟩
  obtain ⟨x, hx, hr⟩ := exists_isCompactProjective_isEmpty_hasRightDual_monotoneDayMop k
  obtain ⟨d⟩ := (h x hx).2
  exact hr.false d

end CpRigid

end CategoryTheory.DualizabilitySanity
