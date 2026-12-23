/-
A vacuum sector read through two collapses.
-/
import Canon.Lemmas.ConformalNet.Dual.CollapsedTwisted
import Canon.Lemmas.ConformalNet.Dual.TriangleTurned
import Canon.Lemmas.ConformalNet.OrientedTensor

/-!
# A vacuum sector read through two collapses

Reading both halves of a vacuum sector of a defect through collapses gives a sector between two
paddings of the defect. Followed by the identity sector of the lower collapse it is that of the
upper one, which is the last condition of a triangle identity.

## Main results

* `ConformalNet.Sector.exists_collapsed_both`: the sector and its three twisted standard
  bimodules.
-/

open VonNeumannAlgebra
open scoped NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

open BiInterval

/-- The map of a padded standard interval onto the standard one is bijective. -/
theorem IsPadCollapse.bijective_map {A B : Net} (D : BicolouredNet A B) {a b : ℝ≥0} {c : ℝ → ℝ}
    (hc : IsPadCollapse a b c) : Function.Bijective (D.map hc.standardEmb) := by
  obtain ⟨g, hg, hg'⟩ := hc.exists_inverseEmb
  refine Function.bijective_iff_has_inverse.2 ⟨D.map g, fun x => ?_, fun x => ?_⟩
  · refine (D.map_comp g hc.standardEmb x).symm.trans ?_
    rw [hg]
    exact D.map_id _ x
  · refine (D.map_comp hc.standardEmb g x).symm.trans ?_
    rw [hg']
    exact D.map_id _ x

namespace Sector

variable {A B : Net} {D : BicolouredNet A B} {a b a' b' : ℝ≥0} {c c' : ℝ → ℝ}

/-- **Both halves read through collapses.** On the space of a vacuum sector there is a sector
between the two padded defects whose halves act through the collapses, and it fuses with the
identity sector of the lower collapse to that of the upper one. -/
theorem exists_collapsed_both {H : Sector D D} (hH : H.IsVacuum) (hc : IsPadCollapse a b c)
    (hc' : IsPadCollapse a' b' c') :
    ∃ (V : Sector (D.padded a b) (D.padded a' b')) (U : H.space ≃ₗᵢ[ℂ] V.space)
      (S : StandardForm (D.alg standard).alg)
      (α : NormalStarAlgHom ((D.padded a b).alg standard).alg (D.alg standard).alg)
      (β : NormalStarAlgHom ((D.padded a' b').alg standard).alg (D.alg standard).alg),
      (∀ x v, U (H.upper _ isUpper_standard (D.map hc.standardEmb x) v) =
        V.toBimodule.left x (U v)) ∧
      (∀ y v, U (H.lower _ isLower_standard_reverse
          (D.map standard.flip (D.map hc'.standardEmb y)) v) =
        (V.toBimodule.right y).unop (U v)) ∧
      Function.Bijective α.toStarAlgHom ∧ Function.Bijective β.toStarAlgHom ∧
      (H.collapsed hc).toBimodule.IsTwistedStandard S α (NormalStarAlgHom.id _) ∧
      (H.collapsed hc').toBimodule.IsTwistedStandard S β (NormalStarAlgHom.id _) ∧
      IsVerticalFusion V (H.collapsed hc') (H.collapsed hc) := by
  obtain ⟨S, U₀, hl, hr⟩ := hH
  obtain ⟨j, hj⟩ := exists_conjugation H.space
  let α : NormalStarAlgHom ((D.padded a b).alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc.standardEmb).toNormalStarAlgHom rfl
  let β : NormalStarAlgHom ((D.padded a' b').alg standard).alg (D.alg standard).alg :=
    (D.map_oriented hc'.standardEmb).toNormalStarAlgHom rfl
  let K : Sector D (D.padded a b) := (H.collapsed hc).turned (j := j) hj
  let V : Sector (D.padded a b) (D.padded a' b') := (K.collapsed hc').turned (j := j) hj
  have hu : ∀ x, H.upper _ isUpper_standard (D.map hc.standardEmb x) =
      V.toBimodule.left x := fun x => by
    refine Eq.trans ?_ ((congrArg (transpose j)
      (K.collapsed_lower_standard hc' ((D.padded a b).map standard.flip x))).symm)
    refine Eq.trans ?_ (congrArg (transpose j) (congrArg (transpose j) (congrArg
      ((H.collapsed hc).upper _ isUpper_standard)
        ((((D.padded a b).map_comp standard.reverse.flip standard.flip x).symm.trans
          ((D.padded a b).map_id standard x))).symm)))
    refine Eq.trans ?_ (transpose_transpose hj _).symm
    exact (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
      x).symm
  have hd : ∀ y, H.lower _ isLower_standard_reverse (D.map standard.flip (D.map hc'.standardEmb y))
      = (V.toBimodule.right y).unop := fun y => by
    refine Eq.trans ?_ (congrArg (transpose j) ((congrArg
      ((K.collapsed hc').upper _ isUpper_standard)
      (((D.padded a' b').map_comp standard.reverse.flip standard.flip y).symm.trans
        ((D.padded a' b').map_id standard y))).trans
      (K.collapsed_upper hc' isUpper_standard isUpper_standard hc'.standardEmb (fun _ => rfl)
        y))).symm
    refine Eq.trans ?_ (transpose_transpose hj _).symm
    exact (H.collapsed_lower_standard hc (D.map standard.flip (D.map hc'.standardEmb y))).symm
  have hT : (H.collapsed hc).toBimodule.IsTwistedStandard S α (NormalStarAlgHom.id _) :=
    ⟨U₀, fun x v => (hl (α x) v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (H.collapsed_upper hc isUpper_standard isUpper_standard hc.standardEmb (fun _ => rfl)
          x).symm),
      fun y v => (hr y v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (H.collapsed_lower_standard hc (D.map standard.flip y)).symm)⟩
  have hT' : (H.collapsed hc').toBimodule.IsTwistedStandard S β (NormalStarAlgHom.id _) :=
    ⟨U₀, fun x v => (hl (β x) v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (H.collapsed_upper hc' isUpper_standard isUpper_standard hc'.standardEmb (fun _ => rfl)
          x).symm),
      fun y v => (hr y v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (H.collapsed_lower_standard hc' (D.map standard.flip y)).symm)⟩
  have hV : V.toBimodule.IsTwistedStandard S α β :=
    ⟨U₀, fun x v => (hl (α x) v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (hu x)),
      fun y v => (hr (β y) v).trans (congrArg (fun T : H.space →L[ℂ] H.space => T (U₀ v))
        (hd y))⟩
  have hβ : Function.Bijective β.toStarAlgHom := hc'.bijective_map D
  obtain ⟨S', R, hR⟩ := hV.exists_fusion hβ hT'
  exact ⟨V, LinearIsometryEquiv.refl ℂ H.space, S, α, β,
    fun x v => congrArg (fun T : H.space →L[ℂ] H.space => T v) (hu x),
    fun y v => congrArg (fun T : H.space →L[ℂ] H.space => T v) (hd y),
    hc.bijective_map D, hβ, hT, hT', S', R, hR.isUnitarilyEquivalent hT⟩

end Sector

end ConformalNet
