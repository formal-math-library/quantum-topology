import Canon.Lemmas.ComplementaryLemmas.WeilPairing.NeronSeveri
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Nondegenerate
import Canon.Lemmas.ComplementaryLemmas.WeilPairing.TateMap

/-!
# The polarization form is nondegenerate

## Main results

* `ComplementaryLemmas.WeilPairing.nondegenerate_polarizationForm`: the form `⟨x, p'(y)⟩` on `V_f A` of a
  polarization `p` of an abelian variety `A` over an algebraically closed field of characteristic
  zero is nondegenerate.
* `ComplementaryLemmas.WeilPairing.nondegenerate_toLinearMap`: so is the Weil pairing `V_f A × V_f A^∨`
  of `A`, if it has a polarization.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {A : IsogenyCategory k ℚ}
  (N : NeronSeveri A) (e : N.WeilPairing)

theorem separatingLeft_toLinearMap : e.toLinearMap.SeparatingLeft :=
  LinearMap.separatingLeft_iff_linear_nontrivial.2 fun _ hx =>
    eq_zero_of_rationalPairing_eq_zero N.isDual N.isTensorLaw (toLinearMap_eq N e ▸ hx)

/-- **The polarization form of a polarization is nondegenerate.** -/
theorem nondegenerate_polarizationForm {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) :
    (N.polarizationForm e p).Nondegenerate := by
  have := ComplementaryLemmas.isIso_homQ N hp
  refine (isAlt_polarizationForm N e p).isRefl.nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  refine separatingLeft_toLinearMap N e x fun y => ?_
  obtain ⟨z, rfl⟩ := (bijective_tateMap (N.homQ p)).2 y
  exact hx z

/-- **The Weil pairing of an abelian variety with a polarization is nondegenerate.** -/
theorem nondegenerate_toLinearMap {p : ℚ ⊗[ℤ] N.carrier} (hp : N.IsPolarization p) :
    e.toLinearMap.Nondegenerate := by
  have := ComplementaryLemmas.isIso_homQ N hp
  refine ⟨separatingLeft_toLinearMap N e, fun y hy => ?_⟩
  obtain ⟨z, rfl⟩ := (bijective_tateMap (N.homQ p)).2 y
  rw [(nondegenerate_polarizationForm N e hp).2 z hy, map_zero]

end ComplementaryLemmas.WeilPairing
