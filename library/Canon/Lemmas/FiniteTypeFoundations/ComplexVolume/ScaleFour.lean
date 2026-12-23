/-
Classes modulo π² as four times classes modulo 4π².
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.RogersValue

/-!
# Multiplication by four from `ℂ / π²ℤ` to `ℂ / 4π²ℤ`

## Main definitions and results

* `FiniteTypeFoundations.scaleFour`: the multiplication, injective.
* `FiniteTypeFoundations.scaleFour_extendedRogers`: it carries the extended Rogers dilogarithm of
  the flattening of a decorated tetrahedron to `fourRogers`.
-/

noncomputable section

open Complex DecoratedSimplex RogersSheets
open scoped Real

namespace FiniteTypeFoundations

/-- Multiplication by four from the classes modulo `π²` to those modulo `4π²`. -/
def scaleFour : ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2) →+ ℂ ⧸ periods :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft 4) <| AddSubgroup.zmultiples_le.2 <|
    AddSubgroup.mem_zmultiples_iff.2 ⟨1, one_zsmul _⟩

/-- The multiplication of a class. -/
theorem scaleFour_mk (u : ℂ) :
    scaleFour (QuotientAddGroup.mk u) = ((4 * u : ℂ) : ℂ ⧸ periods) :=
  rfl

/-- The multiplication is injective. -/
theorem scaleFour_injective : Function.Injective scaleFour := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [scaleFour_mk, QuotientAddGroup.eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
  refine (QuotientAddGroup.eq_zero_iff u).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩)
  rw [zsmul_eq_mul] at hk ⊢
  linear_combination hk / 4

/-- Four times the extended Rogers dilogarithm of the flattening of a decorated tetrahedron. -/
theorem scaleFour_extendedRogers (σ : Simplex 4) (F : FlattenedBloch.Flattening)
    (hz : F.z.1 = σ.shape) (hp : F.p = σ.flatP) (hq : F.q = σ.flatQ) :
    scaleFour (extendedRogers F) = fourRogers σ := by
  rw [extendedRogers, scaleFour_mk, fourRogers, rogersLift, hz, hp, hq]

end FiniteTypeFoundations

end
