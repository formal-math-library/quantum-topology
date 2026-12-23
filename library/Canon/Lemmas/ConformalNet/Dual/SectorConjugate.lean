/-
The bimodules of sectors turned upside down.
-/
import Canon.ConformalNet.Adjunction
import Canon.ConformalNet.Sector.Congr
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.Dual.Turned
import Canon.Lemmas.VonNeumann.TransposeBimodule.Adjunction
import Canon.Lemmas.VonNeumann.TransposeBimodule.Basic
import Canon.Lemmas.ConformalNet.Dual.TurnedVacuum

/-!
# The bimodules of turned sectors

The bimodule of a sector turned upside down is the conjugate bimodule.  Conjugation reverses
Connes fusion and carries adjunctions to adjunctions, so turning keeps dualisable sectors and
reverses vertical fusion.

## Main results

* `ConformalNet.Sector.IsVerticalFusion.turned`: vertical fusion reverses its order.
* `ConformalNet.Sector.IsDualizable.turned`: turning a dualisable sector gives one.
* `ConformalNet.Sector.isDualizable_of_adjunction`: an adjunction with the conjugate bimodule
  makes a sector dualisable.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

namespace Sector

variable {A B : Net} {D E F : BicolouredNet A B} (H : Sector D E) {j : H.space ≃ₗᵢ⋆[ℂ] H.space}
  (hj : ∀ v, j (j v) = v)

/-- The bimodule of the turned sector is the conjugate bimodule. -/
private theorem toBimodule_turned : (H.turned hj).toBimodule = H.toBimodule.conjugate j hj := by
  simp only [toBimodule, Bimodule.conjugate, Sector.turned]
  congr 1
  refine StarAlgHom.ext fun x => congrArg MulOpposite.op (congrArg (transpose j) ?_)
  show H.upper _ _ (D.map BiInterval.standard.reverse.flip (D.map BiInterval.standard.flip x)) =
    H.upper _ BiInterval.isUpper_standard x
  rw [← D.map_comp]
  exact congrArg (H.upper _ BiInterval.isUpper_standard) (D.map_id _ x)

variable {H}

/-- Vertical fusion of turned sectors is in the opposite order. -/
theorem IsVerticalFusion.turned {K : Sector E F} {L : Sector D F}
    (h : IsVerticalFusion H K L) {k : K.space ≃ₗᵢ⋆[ℂ] K.space} (hk : ∀ v, k (k v) = v)
    {l : L.space ≃ₗᵢ⋆[ℂ] L.space} (hl : ∀ v, l (l v) = v) :
    IsVerticalFusion (K.turned hk) (H.turned hj) (L.turned hl) := by
  obtain ⟨S, R, U, hUl, hUr⟩ := h
  obtain ⟨m, hm⟩ := exists_conjugation R.toBimodule.space
  obtain ⟨V, -, hV⟩ := Bimodule.exists_conjugate_unitary m hm l hl U hUl hUr
  unfold IsVerticalFusion
  rw [toBimodule_turned, toBimodule_turned, toBimodule_turned]
  exact ⟨S, R.conjugate j hj k hk m hm, V, hV⟩

/-- An adjunction with the conjugate bimodule makes a sector dualisable. -/
theorem isDualizable_of_adjunction {S : StandardForm (D.alg BiInterval.standard).alg}
    {T : StandardForm (E.alg BiInterval.standard).alg}
    (a : Bimodule.Adjunction S T H.toBimodule (H.toBimodule.conjugate j hj)) : H.IsDualizable := by
  refine ⟨H.turned hj, S, T, ?_⟩
  rw [toBimodule_turned]
  exact ⟨a⟩

/-- Turning a dualisable sector gives a dualisable one. -/
theorem IsDualizable.turned (h : H.IsDualizable) : (H.turned hj).IsDualizable := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  obtain ⟨k, hk⟩ := exists_conjugation K.space
  refine ⟨K.turned hk, T, S, ?_⟩
  rw [toBimodule_turned, toBimodule_turned]
  exact a.nonempty_conjugate hj hk

/-- Two bimodules on one space with the same actions are equal. -/
private theorem bimodule_eq {H K V : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {M : VonNeumannAlgebra H}
    {N : VonNeumannAlgebra K} {X Y : Bimodule M N}
    {l l' : M.toStarSubalgebra →⋆ₐ[ℂ] (V →L[ℂ] V)} {r : N.toStarSubalgebra →⋆ₐ[ℂ] (V →L[ℂ] V)ᵐᵒᵖ}
    (h : l = l') (hX : ∀ hl hr hc, X = ⟨V, l, r, hl, hr, hc⟩)
    (hY : ∀ hl hr hc, Y = ⟨V, l', r, hl, hr, hc⟩) (hl : IsNormalMap fun x => l x)
    (hr : IsNormalMap fun y => (r y).unop) (hc : ∀ x y, l x * (r y).unop = (r y).unop * l x) :
    X = Y := by
  subst h
  exact (hX hl hr hc).trans (hY hl hr hc).symm

open BiInterval in
/-- A sector pulled back below, turned, is the turned sector pulled back above, as a bimodule. -/
theorem turned_congrLower {E' : BicolouredNet A B} (α : DefectIso E E') (K : Sector D E')
    {k : K.space ≃ₗᵢ⋆[ℂ] K.space} (hk : ∀ v, k (k v) = v) :
    ((K.congrLower α).turned hk).toBimodule = ((K.turned hk).congrUpper α).toBimodule :=
  bimodule_eq (V := K.space)
    (l := transposedHom hk ((K.lower _ isUpper_standard.isLower_reverse).comp (α.hom _).toStarAlgHom)
      (E.map standard.flip) (E.map_oriented _) standard.not_isPreserving_flip)
    (l' := (transposedHom hk (K.lower _ isUpper_standard.isLower_reverse) (E'.map standard.flip)
      (E'.map_oriented _) standard.not_isPreserving_flip).comp (α.hom standard).toStarAlgHom)
    (r := opHom (transposedHom hk (K.upper _ isLower_standard_reverse.isUpper_reverse)
      (D.map standard.reverse.flip) (D.map_oriented _) standard.reverse.not_isPreserving_flip)
      (D.map standard.flip) (D.map_oriented _) standard.not_isPreserving_flip)
    (StarAlgHom.ext fun x => congrArg (transpose k)
      (congrArg (K.lower _ isUpper_standard.isLower_reverse) (α.natural standard.flip x)))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) ((K.congrLower α).turned hk).toBimodule.left_normal
    ((K.congrLower α).turned hk).toBimodule.right_normal
    ((K.congrLower α).turned hk).toBimodule.left_right_comm

end Sector

end ConformalNet
