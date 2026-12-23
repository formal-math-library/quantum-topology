/-
Vacuum sectors and vertical fusions of defects are unique.
-/
import Canon.Lemmas.ConformalNet.Intertwiners
import Canon.Lemmas.ConformalNet.Dual.VacuumUnique
import Canon.Lemmas.VonNeumann.ConnesFusion.ChangeStandard
import Canon.Lemmas.VonNeumann.ConnesFusion.Equivariant

/-!
# Uniqueness of vacuum sectors and of vertical fusions

Vacuum sectors and vertical fusions prescribe the actions of the two halves. Between defects of
conformal nets these determine all the others, so both are unique up to an isomorphism of sectors.
A vacuum sector is a left unit of vertical fusion.

## Main results

* `ConformalNet.Sector.IsVacuum.exists_iso`, `ConformalNet.Sector.IsVerticalFusion.exists_iso`:
  uniqueness.
* `ConformalNet.Sector.IsVacuum.isVerticalFusion_self`: the left unit law.
-/

open VonNeumannAlgebra CategoryTheory

noncomputable section

namespace ConformalNet.Sector

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net} {D E F : BicolouredNet A B}

/-- An equivalence of the bimodules of two sectors between defects is one of the sectors. -/
theorem exists_iso_of_isUnitarilyEquivalent {H K : Sector D E} (hA : A.IsConformal)
    (hB : B.IsConformal) (hD : D.IsDefect) (hE : E.IsDefect)
    (h : H.toBimodule.IsUnitarilyEquivalent K.toBimodule) :
    ∃ (U : H.space ≃ₗᵢ[ℂ] K.space) (f : Hom H K) (g : Hom K H),
      (∀ v, f.toCLM v = U v) ∧ ∀ v, g.toCLM v = U.symm v := by
  obtain ⟨U, hl, hr⟩ := h
  obtain ⟨f, hf⟩ := exists_hom hA hB hD hE (Bimodule.isoOfUnitary U hl hr).hom
  obtain ⟨g, hg⟩ := exists_hom hA hB hD hE (Bimodule.isoOfUnitary U hl hr).inv
  exact ⟨U, f, g, fun v => DFunLike.congr_fun hf v, fun v => DFunLike.congr_fun hg v⟩

/-- **A defect has only one vacuum sector.** -/
theorem IsVacuum.exists_iso {H H' : Sector D D} (hA : A.IsConformal) (hB : B.IsConformal)
    (hD : D.IsDefect) (h : H.IsVacuum) (h' : H'.IsVacuum) :
    ∃ (U : H.space ≃ₗᵢ[ℂ] H'.space) (f : Hom H H') (g : Hom H' H),
      (∀ v, f.toCLM v = U v) ∧ ∀ v, g.toCLM v = U.symm v := by
  obtain ⟨U, hu, hl⟩ := h.exists_unitary_halves h'
  exact exists_iso_of_isUnitarilyEquivalent hA hB hD hD
    ⟨U, hu, fun y v => hl (D.map BiInterval.standard.flip y) v⟩

/-- **Two sectors have only one vertical fusion.** -/
theorem IsVerticalFusion.exists_iso {H : Sector D E} {K : Sector E F} {L L' : Sector D F}
    (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect) (hF : F.IsDefect)
    (h : IsVerticalFusion H K L) (h' : IsVerticalFusion H K L') :
    ∃ (U : L.space ≃ₗᵢ[ℂ] L'.space) (f : Hom L L') (g : Hom L' L),
      (∀ v, f.toCLM v = U v) ∧ ∀ v, g.toCLM v = U.symm v := by
  obtain ⟨S, R, a, hal, har⟩ := h
  obtain ⟨S', R', b, hbl, hbr⟩ := h'
  obtain ⟨e, hel, her⟩ := R.exists_unitary_change R'
  refine exists_iso_of_isUnitarilyEquivalent hA hB hD hF
    ⟨(a.symm.trans e).trans b, fun x w => ?_, fun y w => ?_⟩
  · obtain ⟨v, rfl⟩ := a.surjective w
    show b (e (a.symm (L.toBimodule.left x (a v)))) = L'.toBimodule.left x (b (e (a.symm (a v))))
    rw [← hal, a.symm_apply_apply, a.symm_apply_apply, hel, hbl]
  · obtain ⟨v, rfl⟩ := a.surjective w
    show b (e (a.symm ((L.toBimodule.right y).unop (a v)))) =
      (L'.toBimodule.right y).unop (b (e (a.symm (a v))))
    rw [← har, a.symm_apply_apply, a.symm_apply_apply, her, hbr]

/-- **A vacuum sector is a left unit of vertical fusion.** -/
theorem IsVacuum.isVerticalFusion_self {H : Sector D D} (h : H.IsVacuum) (K : Sector D E) :
    IsVerticalFusion H K K := by
  obtain ⟨S, U, hl, hr⟩ := h
  obtain ⟨R₀⟩ := S.nonempty_relativeTensorProduct S.toBimodule K.toBimodule
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.toBimodule K.toBimodule
  obtain ⟨e, he⟩ := R₀.exists_unitary_of_equivariant R U
    (fun y => ContinuousLinearMap.ext fun v => hr y v) (LinearIsometryEquiv.refl ℂ _)
    fun _ _ => rfl
  obtain ⟨i, hi, -⟩ := R₀.exists_leftUnitor
  let j : R₀.toBimodule.space ≃ₗᵢ[ℂ] K.space :=
    LinearIsometryEquiv.ofSurjective ⟨i.hom.toCLM.toLinearMap, hi⟩ fun v =>
      ⟨i.inv.toCLM v, DFunLike.congr_fun (congrArg Bimodule.Hom.toCLM i.inv_hom_id) v⟩
  have hel : ∀ x v, e (R₀.toBimodule.left x v) = R.toBimodule.left x (e v) := fun x v => by
    have heq : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L R₀.toBimodule.left x =
        R.toBimodule.left x ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      R₀.ext_tmul fun ξ η => by
        show e (R₀.toBimodule.left x (R₀.tmul ξ η)) = R.toBimodule.left x (e (R₀.tmul ξ η))
        rw [R₀.left_tmul_comp, he, he, R.left_tmul_comp]
        exact congrArg (fun ζ => R.tmul ζ η)
          (Subtype.ext (ContinuousLinearMap.ext fun v => hl x (ξ.1 v)))
    exact DFunLike.congr_fun heq v
  have her : ∀ z v,
      e ((R₀.toBimodule.right z).unop v) = (R.toBimodule.right z).unop (e v) := fun z v => by
    have heq : e.toContinuousLinearEquiv.toContinuousLinearMap ∘L (R₀.toBimodule.right z).unop =
        (R.toBimodule.right z).unop ∘L e.toContinuousLinearEquiv.toContinuousLinearMap :=
      R₀.ext_tmul fun ξ η => by
        show e ((R₀.toBimodule.right z).unop (R₀.tmul ξ η)) =
          (R.toBimodule.right z).unop (e (R₀.tmul ξ η))
        rw [R₀.tmul_right, he, he, R.tmul_right]
        rfl
    exact DFunLike.congr_fun heq v
  refine ⟨S, R, e.symm.trans j, fun x w => ?_, fun z w => ?_⟩
  · obtain ⟨v, rfl⟩ := e.surjective w
    show j (e.symm (R.toBimodule.left x (e v))) = K.toBimodule.left x (j (e.symm (e v)))
    rw [← hel, e.symm_apply_apply, e.symm_apply_apply]
    exact DFunLike.congr_fun (i.hom.comp_left x) v
  · obtain ⟨v, rfl⟩ := e.surjective w
    show j (e.symm ((R.toBimodule.right z).unop (e v))) =
      (K.toBimodule.right z).unop (j (e.symm (e v)))
    rw [← her, e.symm_apply_apply, e.symm_apply_apply]
    exact DFunLike.congr_fun (i.hom.comp_right z) v

end ConformalNet.Sector
