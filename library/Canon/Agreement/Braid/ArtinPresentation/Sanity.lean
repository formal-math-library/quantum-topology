import Canon.Agreement.Braid.ArtinPresentation
import Canon.Braid.Perm
import Canon.Lemmas.Agreement.Braid.GeneratorOrientation
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.BraidRep.SmallRank.Mirror

/-!
# Tests of `IsHalfTwistIso`

Such an isomorphism exists and is unique; its composite with the mirror
or with an inner automorphism is not one.
-/

namespace RefAgreement.Braid.ArtinPresentationSanity

variable {n : ℕ}

theorem exists_isHalfTwistIso (n : ℕ) :
    ∃ e : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n, IsHalfTwistIso e :=
  exists_mulEquiv_halfTwistClass n

theorem isHalfTwistIso_unique {e e' : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n}
    (he : IsHalfTwistIso e) (he' : IsHalfTwistIso e') : e = e' :=
  MulEquiv.toMonoidHom_injective (PresentedGroup.ext fun j => (he j).trans (he' j).symm)

/-- The class of a half twist is not its inverse. -/
theorem halfTwistClass_ne_inv :
    _root_.Braid.halfTwistClass (n := 2) 0 ≠ (_root_.Braid.halfTwistClass (n := 2) 0)⁻¹ := by
  obtain ⟨e, he⟩ := exists_isHalfTwistIso 2
  intro h
  rw [← he 0, ← map_inv] at h
  have h2 : (_root_.Braid.BraidGroup.σ 0 : _root_.Braid.BraidGroup 2) ^ (1 : ℤ) =
      _root_.Braid.BraidGroup.σ 0 ^ (-1 : ℤ) := by
    rw [zpow_one, zpow_neg_one]
    exact e.injective h
  exact absurd (_root_.Braid.BraidGroup.σ_zpow_injective 0 h2) (by norm_num)

/-- The full twist of two strands goes to the counterclockwise full twist. -/
theorem isHalfTwistIso_sq {e : _root_.Braid.BraidGroup 2 ≃* _root_.Braid.ConfigBraidGroup 2}
    (he : IsHalfTwistIso e) :
    e (_root_.Braid.BraidGroup.σ 0 ^ 2) = _root_.Braid.halfTwistClass 0 ^ 2 := by
  rw [map_pow, he 0]

/-- An isomorphism onto clockwise twists is not one. -/
theorem not_isHalfTwistIso_mirror {e : _root_.Braid.BraidGroup 2 ≃* _root_.Braid.ConfigBraidGroup 2}
    (he : IsHalfTwistIso e) :
    ¬ IsHalfTwistIso ((MonoidHom.toMulEquiv (_root_.Braid.BraidGroup.mirror 2)
      (_root_.Braid.BraidGroup.mirror 2)
      (MonoidHom.ext _root_.Braid.BraidGroup.mirror_mirror)
      (MonoidHom.ext _root_.Braid.BraidGroup.mirror_mirror)).trans e) := fun h => by
  have h0 := h 0
  simp [MonoidHom.toMulEquiv, _root_.Braid.BraidGroup.mirror_σ, he 0] at h0
  exact halfTwistClass_ne_inv h0.symm

/-- Changing one by an inner automorphism that moves some half twist destroys it. -/
theorem not_isHalfTwistIso_conj {e : _root_.Braid.BraidGroup n ≃* _root_.Braid.ConfigBraidGroup n}
    (he : IsHalfTwistIso e) {g : _root_.Braid.ConfigBraidGroup n} {j : Fin (n - 1)}
    (hg : g * _root_.Braid.halfTwistClass j ≠ _root_.Braid.halfTwistClass j * g) :
    ¬ IsHalfTwistIso (e.trans (MulAut.conj g)) := fun h => by
  have h0 := h j
  rw [MulEquiv.trans_apply, he j, MulAut.conj_apply] at h0
  exact hg (mul_inv_eq_iff_eq_mul.1 h0)

/-- Two neighbouring half twists of three points do not commute, so some inner automorphism
destroys the property. -/
theorem exists_not_isHalfTwistIso_conj :
    ∃ (e : _root_.Braid.BraidGroup 3 ≃* _root_.Braid.ConfigBraidGroup 3)
      (g : _root_.Braid.ConfigBraidGroup 3),
      IsHalfTwistIso e ∧ ¬ IsHalfTwistIso (e.trans (MulAut.conj g)) := by
  obtain ⟨e, he⟩ := exists_isHalfTwistIso 3
  refine ⟨e, _root_.Braid.halfTwistClass 0, he, not_isHalfTwistIso_conj he (j := 1) fun h => ?_⟩
  rw [← he 0, ← he 1, ← map_mul, ← map_mul] at h
  have hp := congrArg (fun b => _root_.Braid.BraidGroup.toPerm 3 b 0) (e.injective h)
  simp [_root_.Braid.BraidGroup.toPerm, _root_.Braid.BraidGroup.lift_σ,
    _root_.Braid.BraidGroup.adjSwap, Equiv.swap_apply_def, Fin.ext_iff] at hp

/-- On three points an isomorphism that numbers the points backwards is not one. -/
theorem not_isHalfTwistIso_rev {e : _root_.Braid.BraidGroup 3 ≃* _root_.Braid.ConfigBraidGroup 3}
    (h : e (_root_.Braid.BraidGroup.σ 0) = _root_.Braid.halfTwistClass (Fin.rev 0)) :
    ¬ IsHalfTwistIso e := fun he =>
  halfTwistClass_rev_ne (h.symm.trans (he 0))

/-- There is such a backwards isomorphism. -/
theorem exists_rev_not_isHalfTwistIso :
    ∃ e : _root_.Braid.BraidGroup 3 ≃* _root_.Braid.ConfigBraidGroup 3, ¬ IsHalfTwistIso e := by
  obtain ⟨e, he⟩ := exists_isHalfTwistIso 3
  obtain ⟨a, ha⟩ := exists_mulEquiv_σ_rev 3
  exact ⟨a.trans e, not_isHalfTwistIso_rev (by rw [MulEquiv.trans_apply, ha, he])⟩

/-- The generator goes to the loop in which the points `1` and `2` turn counterclockwise by
half a turn about `3/2`, written out. -/
theorem isHalfTwistIso_counterclockwise
    {e : _root_.Braid.BraidGroup 2 ≃* _root_.Braid.ConfigBraidGroup 2} (he : IsHalfTwistIso e) :
      ∀ γ : Path (_root_.Braid.planeBase 2) (_root_.Braid.planeBase 2),
        (∀ t, ∃ w, γ t = UnorderedConfigurationSpace.mk w ∧
          w.1 = ![3 / 2 - Complex.exp (Real.pi * (t : ℝ) * Complex.I) / 2,
            3 / 2 + Complex.exp (Real.pi * (t : ℝ) * Complex.I) / 2]) →
        e (_root_.Braid.BraidGroup.σ 0) =
          MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := fun γ hγ => by
  refine (he 0).trans (congrArg (fun p => MulOpposite.op
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) (Path.ext (funext fun t => ?_)))
  obtain ⟨w, hw, hw'⟩ := hγ t
  rw [hw]
  refine congrArg UnorderedConfigurationSpace.mk (Subtype.ext ?_)
  rw [hw']
  funext k
  fin_cases k <;> simp [_root_.Braid.halfTwistPoints, _root_.Braid.slot] <;> ring

end RefAgreement.Braid.ArtinPresentationSanity
