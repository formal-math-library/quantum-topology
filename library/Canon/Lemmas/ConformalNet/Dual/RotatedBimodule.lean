/-
The bimodules of sectors after a half turn.
-/
import Canon.ConformalNet.Sector
import Canon.Lemmas.ConformalNet.Dual.Rotated
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic
import Canon.Lemmas.VonNeumann.TransposeBimodule.Opposite

/-!
# The bimodules of rotated sectors

Between the standard interval with the colours exchanged and the standard interval the identity
of points reverses the orientation, so it gives an antiisomorphism of the algebras of a defect.
Through these the bimodule of a rotated sector is the old one with left and right exchanged: the
half turn keeps vacuum sectors and reverses vertical fusion.

## Main results

* `ConformalNet.Sector.rotated_toBimodule_left`, `ConformalNet.Sector.rotated_toBimodule_right`.
* `ConformalNet.Sector.IsVacuum.rotated`, `ConformalNet.Sector.IsVerticalFusion.rotated`.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BiInterval

/-- The standard interval with the colours exchanged has the points of the standard one. -/
def standardExchanged : Emb standard.exchanged standard :=
  Emb.incl (by norm_num [standard, exchanged]) (by norm_num [standard, exchanged])

/-- It reverses the orientation. -/
theorem not_isPreserving_standardExchanged : ¬ standardExchanged.IsPreserving := by
  show ¬ standard.exchanged.positive = standard.positive
  simp [standard, exchanged]

end BiInterval

open BiInterval

variable {A B : Net}

/-- The identity of points is bijective on the algebras. -/
theorem BicolouredNet.bijective_map_standardExchanged (D : BicolouredNet A B) :
    Function.Bijective (D.map standardExchanged) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨D.map (Emb.incl (I := standard) (J := standard.exchanged)
      (show -standard.hi ≤ standard.lo by norm_num [standard])
      (show standard.hi ≤ -standard.lo by norm_num [standard])),
      fun x => ?_, fun x => ?_⟩ <;> exact (D.map_comp _ _ x).symm.trans (D.map_id _ x)

/-- A standard form of `D` on the standard interval, for the defect with the colours exchanged. -/
def BicolouredNet.exchangedStandard (D : BicolouredNet A B) (S : StandardForm (D.alg standard).alg)
    :
    StandardForm (D.exchanged.alg standard).alg :=
  S.opposite (N' := (D.exchanged.alg standard).alg) (D.map standardExchanged)
    (D.map_oriented standardExchanged).map_one (D.map_oriented standardExchanged).map_star
    ((D.map_oriented standardExchanged).map_mul_rev not_isPreserving_standardExchanged)
    (D.map_oriented standardExchanged).normal D.bijective_map_standardExchanged

namespace Sector

variable {D E F : BicolouredNet A B}

/-- The left action after the half turn is the right one before. -/
theorem rotated_toBimodule_left (H : Sector D E) (x : (E.exchanged.alg standard).Elements) :
    H.rotated.toBimodule.left x = (H.toBimodule.right (E.map standardExchanged x)).unop := by
  refine ((H.lower_incl isUpper_standard.isLower_exchanged isLower_standard_reverse
    (by norm_num [standard, exchanged, BiInterval.reverse])
    (by norm_num [standard, exchanged, BiInterval.reverse]) x).symm.trans ?_)
  exact congrArg (H.lower standard.reverse isLower_standard_reverse)
    (E.map_comp standard.flip standardExchanged x)

/-- The right action after the half turn is the left one before. -/
theorem rotated_toBimodule_right (H : Sector D E) (y : (D.exchanged.alg standard).Elements) :
    (H.rotated.toBimodule.right y).unop = H.toBimodule.left (D.map standardExchanged y) := by
  show H.upper _ isLower_standard_reverse.isUpper_exchanged (D.map standard.flip.exchanged y) = _
  refine ((H.upper_incl isLower_standard_reverse.isUpper_exchanged isUpper_standard
    (by norm_num [standard, exchanged, BiInterval.reverse])
    (by norm_num [standard, exchanged, BiInterval.reverse]) _).symm.trans ?_)
  refine congrArg (H.upper standard isUpper_standard)
    ((D.map_comp _ standard.flip.exchanged y).symm.trans ?_)
  exact congrArg (fun f => D.map f y) (Emb.ext (funext fun u => Subtype.ext (neg_neg (u : ℝ))))

/-- **A vacuum sector stays one after the half turn.** -/
theorem IsVacuum.rotated {H : Sector D D} (h : H.IsVacuum) : H.rotated.IsVacuum := by
  obtain ⟨S, U, hl, hr⟩ := h
  refine ⟨D.exchangedStandard S, U, fun x v => ?_, fun y v => ?_⟩
  · rw [rotated_toBimodule_left]
    refine Eq.trans ?_ (hr (D.map standardExchanged x) v)
    exact congrArg (fun a : S.space →L[ℂ] S.space => U (a v))
      (by first | exact S.transpose_rep (D.map standardExchanged x) | rfl)
  · rw [rotated_toBimodule_right]
    exact hl (D.map standardExchanged y) v

/-- **The half turn reverses vertical fusion.** -/
theorem IsVerticalFusion.rotated {H : Sector D E} {K : Sector E F} {L : Sector D F}
    (h : IsVerticalFusion H K L) : IsVerticalFusion K.rotated H.rotated L.rotated := by
  obtain ⟨S, R, U, hl, hr⟩ := h
  obtain ⟨R'⟩ := (E.exchangedStandard S).nonempty_relativeTensorProduct
    K.rotated.toBimodule H.rotated.toBimodule
  obtain ⟨e, he⟩ := R.exists_opposite R' (E.map standardExchanged)
    E.bijective_map_standardExchanged.2 (LinearIsometryEquiv.refl ℂ S.space)
    (fun y v => congrArg (fun a : S.space →L[ℂ] S.space => a v)
      (by first | exact S.transpose_rep (E.map standardExchanged y) | rfl))
    (fun _ _ => rfl) (LinearIsometryEquiv.refl ℂ K.space)
    (fun y v => congrArg (fun a : K.space →L[ℂ] K.space => a v) (K.rotated_toBimodule_right y))
    (LinearIsometryEquiv.refl ℂ H.space)
    (fun y v => congrArg (fun a : H.space →L[ℂ] H.space => a v) (H.rotated_toBimodule_left y))
  have hB : ∀ (η : (E.exchangedStandard S).boundedVectors K.rotated.toBimodule)
      (n : (E.alg standard).Elements),
      η.1 ∘L S.rep n = K.toBimodule.left n ∘L η.1 := fun η n => by
    obtain ⟨y, rfl⟩ := E.bijective_map_standardExchanged.2 n
    exact (StandardForm.mem_boundedVectors.1 η.2 y).trans
      (congrArg (fun a : K.space →L[ℂ] K.space => a ∘L η.1) (K.rotated_toBimodule_right y))
  refine ⟨E.exchangedStandard S, R', e.trans U, fun x v => ?_, fun y v => ?_⟩
  · rw [rotated_toBimodule_left]
    refine Eq.trans (congrArg U ?_) (hr (F.map standardExchanged x) (e v))
    refine DFunLike.congr_fun (R'.ext_tmul
      (A := (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space) ∘L R'.toBimodule.left x)
      (B := (R.toBimodule.right (F.map standardExchanged x)).unop ∘L
        (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space)) fun η w => ?_) v
    show e (R'.toBimodule.left x (R'.tmul η w)) =
      (R.toBimodule.right (F.map standardExchanged x)).unop (e (R'.tmul η w))
    set η' := (E.exchangedStandard S).boundedVectorsComp (K.rotated.toBimodule.left x)
      (ConnesFusion.left_comp_right _ x) η
    rw [R'.left_tmul_comp]
    refine (he η' η'.1 (hB η') (fun _ => rfl) w).trans (Eq.trans ?_ (congrArg _
      (he η η.1 (hB η) (fun _ => rfl) w)).symm)
    refine (DFunLike.congr_fun (R.comp_pairing_of_second
      (K.toBimodule.right (F.map standardExchanged x)).unop
      (R.toBimodule.right (F.map standardExchanged x)).unop (fun ξ y => R.tmul_right _ ξ y)
      η.1 η'.1 (hB η) (hB η') ?_) w).symm
    exact congrArg (fun a : K.space →L[ℂ] K.space => a ∘L η.1) (K.rotated_toBimodule_left x).symm
  · rw [rotated_toBimodule_right]
    refine Eq.trans (congrArg U ?_) (hl (D.map standardExchanged y) (e v))
    refine DFunLike.congr_fun (R'.ext_tmul
      (A := (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space) ∘L (R'.toBimodule.right y).unop)
      (B := R.toBimodule.left (D.map standardExchanged y) ∘L
        (e : R'.toBimodule.space →L[ℂ] R.toBimodule.space)) fun η w => ?_) v
    show e ((R'.toBimodule.right y).unop (R'.tmul η w)) =
      R.toBimodule.left (D.map standardExchanged y) (e (R'.tmul η w))
    rw [R'.tmul_right]
    refine (he η η.1 (hB η) (fun _ => rfl) _).trans (Eq.trans ?_ (congrArg _
      (he η η.1 (hB η) (fun _ => rfl) w)).symm)
    refine Eq.trans (congrArg (R.pairing η.1 (hB η)) ?_)
      (DFunLike.congr_fun (R.pairing_comp_left η.1 (hB η) (D.map standardExchanged y)) w)
    exact DFunLike.congr_fun (H.rotated_toBimodule_right y) w

end Sector

end ConformalNet
