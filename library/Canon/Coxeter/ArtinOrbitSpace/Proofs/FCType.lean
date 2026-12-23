import Canon.Coxeter.ArtinOrbitSpace.Statements
import Canon.Lemmas.Coxeter.ArtinKPiOne.Amalgam
import Canon.Lemmas.Coxeter.ArtinKPiOne.FCType
import Canon.Lemmas.Coxeter.ArtinKPiOne.ParabolicInjective
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Artin groups of FC type

* `CoxeterMatrix.isEilenbergMacLane_orbitSpace_of_isOfFCType_proved`: the `K(π, 1)` theorem for
  Artin groups of FC type.
-/

open Topology

namespace CoxeterMatrix

universe u

/-- The covering space of a matrix of FC type is compactly null, by induction on the number of
indices. -/
theorem isCompactlyNull_tubeCover_of_isOfFCType {B : Type u} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (hM : M.IsOfFCType) :
    IsCompactlyNull (Set.univ : Set M.TubeCover) := by
  classical
  induction hn : Fintype.card B using Nat.strong_induction_on generalizing B with
  | _ n ih =>
    by_cases h : ∀ s t, M s t ≠ 0
    · have hfin : Finite (M.toCoxeterSystem.parabolicSubgroup Set.univ) :=
        hM Set.univ fun s _ t _ => h s t
      have htop : M.toCoxeterSystem.parabolicSubgroup Set.univ = ⊤ := by
        rw [CoxeterSystem.parabolicSubgroup, Set.image_univ]
        exact M.toCoxeterSystem.subgroup_closure_range_simple
      rw [htop] at hfin
      have : Finite M.Group := Finite.of_equiv _ Subgroup.topEquiv.toEquiv
      exact M.isCompactlyNull_tubeCover_of_finite
    push Not at h
    obtain ⟨s, t, h0⟩ := h
    have hst : s ≠ t := by
      rintro rfl
      simp at h0
    have hlt : ∀ (T : Set B) [Fintype T], (∃ x, x ∉ T) → Fintype.card T < n := fun T _ ⟨x, hx⟩ =>
      hn ▸ Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := x)
        fun ⟨y, (hy : y.1 = x)⟩ => hx (hy ▸ y.2)
    obtain ⟨r₁, r₂, hr₁, hr₂, hne, hp₁, hp₂⟩ := M.exists_coset_rank hst h0
    exact M.isCompactlyNull_tubeCover_of_tree h0 (fun T => M.restrictBraidHom_injective T)
      (ih _ (hlt _ ⟨s, by simp⟩) _ (hM.restrict M _) rfl)
      (ih _ (hlt _ ⟨t, by simp⟩) _ (hM.restrict M _) rfl)
      (ih _ (hlt _ ⟨s, by simp⟩) _ (hM.restrict M _) rfl)
      (M.range_restrictBraidHom_inf hst h0) r₁ r₂ hr₁ hr₂ hne hp₁ hp₂

/-- **The `K(π, 1)` theorem for Artin groups of FC type** (Charney–Davis).

Route: instead of the Deligne complex and its CAT(0) cube metric, induction on the number of
indices. The covering space with the Artin group as its group
(`CoxeterMatrix.isQuotientCoveringMap_tubeProj`) has no homotopy groups; so van der Lek's theorem on
the fundamental group is proved along the way. Without an infinite entry the Coxeter group is
finite, and this is Deligne's theorem (`CoxeterMatrix.isCompactlyNull_tubeCover_of_finite`). With
`M s t` infinite the covering space over the interior of the Tits cone is a union, along the
Bass–Serre tree of `A = A_{S-s} *_{A_{S-s-t}} A_{S-t}` (`CoxeterMatrix.exists_coset_rank`), of open
pieces that are products of smaller covering spaces with convex sets
(`CoxeterMatrix.isCompactlyNull_tubeCover_of_tree`). Van der Lek's theorem on parabolic subgroups,
which this needs, is `CoxeterMatrix.restrictBraidHom_injective` with
`CoxeterMatrix.range_restrictBraidHom_inf`. -/
theorem isEilenbergMacLane_orbitSpace_of_isOfFCType_proved {B : Type*} [Finite B]
    (M : CoxeterMatrix B) (hM : M.IsOfFCType) :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
        M.tubeArrangementComplement ∧
      IsEilenbergMacLaneOneB M.BraidGroup
        (M.dualTitsRepresentation.DiagonalOrbitSpace M.tubeArrangementComplement) := by
  classical
  have := Fintype.ofFinite B
  have hnull := M.isCompactlyNull_tubeCover_of_isOfFCType hM
  have hp := M.isQuotientCoveringMap_tubeProj
  refine ⟨M.actsFreelyProperlyDiscontinuouslyOn_dual, ?_⟩
  have := hnull.pathConnectedSpace
  have := hnull.simplyConnectedSpace
  refine ⟨hp.surjective.pathConnectedSpace hp.continuous, fun x => ?_⟩
  obtain ⟨e, rfl⟩ := hp.surjective x
  refine ⟨⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' M.BraidGroup).symm⟩,
    fun n hn => ?_⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have : NeZero n := ⟨by omega⟩
  exact hp.isCoveringMap.subsingleton_homotopyGroup_base e (hnull.subsingleton_homotopyGroup e)

end CoxeterMatrix
