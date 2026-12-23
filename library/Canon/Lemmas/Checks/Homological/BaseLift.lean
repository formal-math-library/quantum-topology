/-
The choice of the base point of Bigelow's covering space.
-/
import Canon.BraidRep.Homological.PlatDisc

/-!
# The base point of Bigelow's covering space

Bigelow fixes a point `c̃` of the covering space `C̃` over the boundary points `d_i`.  The group of
covering transformations is in bijection with the possible choices, and the action of the braid
group on the homology of `C̃` is the same for all of them.

## Main results

* `Checks.BaseLift.existsUnique_equiv_baseLift`: the choices of `c̃`.
* `Checks.BaseLift.braidAction_eq`: the action does not depend on `c̃`.
* `Checks.BaseLift.smul_eq_sum`: how a Laurent polynomial in `q` and `t` acts on the homology.
-/

open Braid Braid.PlatDisc

namespace Checks.BaseLift

variable {n : ℕ} {D : PlatDisc n}

/-- **The choices of `c̃`.**  When one of them is fixed, every point over the boundary points is its
image under exactly one covering transformation `q ^ a * t ^ b`. -/
theorem existsUnique_equiv_baseLift (c : D.BaseLift) :
    ∃! e : Multiplicative (ℤ × ℤ) ≃ D.BaseLift, ∀ g, (e g).1 = g • c.1 := by
  have hb : ∀ g : Multiplicative (ℤ × ℤ),
      LogCover.proj (g • c.1) = UnorderedConfigurationSpace.mk D.baseTuple := fun g =>
    (LogCover.proj_deck _ _).trans c.2
  refine ⟨Equiv.ofBijective (fun g => ⟨g • c.1, hb g⟩) ⟨fun g g' h => ?_, fun c' => ?_⟩,
    fun _ => rfl, fun e he => Equiv.ext fun g => Subtype.ext (he g)⟩
  · have h1 : (g⁻¹ * g') • c.1 = c.1 := by
      rw [mul_smul, ← show g • c.1 = g' • c.1 from congrArg Subtype.val h, inv_smul_smul]
    have h2 : exponents (g⁻¹ * g') = 0 := LogCover.eq_zero_of_deck_eq h1
    exact inv_mul_eq_one.1 (Multiplicative.toAdd.injective
      (Prod.ext (congrFun h2 0) (congrFun h2 1)))
  · obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (c.2.trans c'.2.symm)
    exact ⟨_, Subtype.ext ((D.deck_eq_smul a c.1).symm.trans ha)⟩

/-- The lift of a homeomorphism that fixes one point over the boundary points fixes all of them. -/
theorem lift_eq (c c' : D.BaseLift) : D.lift c = D.lift c' := by
  obtain ⟨a, ha⟩ := LogCover.exists_deck_eq (c.2.trans c'.2.symm)
  refine MonoidHom.ext fun h => Homeomorph.ext fun x => congrFun (IsLift.unique (c := c')
    ⟨(D.lift c h).continuous, (D.isLift_liftFun c h).2.1, (D.isLift_liftFun c h).2.2.1, ?_⟩
    (D.isLift_liftFun c' h)) x
  rw [← ha]
  exact ((D.isLift_liftFun c h).2.2.1 a c.1).trans (congrArg _ (D.isLift_liftFun c h).2.2.2)

/-- **The action of the braid group does not depend on the choice of `c̃`.** -/
theorem braidAction_eq (c c' : D.BaseLift) : D.braidAction c = D.braidAction c' := by
  have h : D.homeoAction c = D.homeoAction c' := MonoidHom.ext fun h =>
    congrArg (fun F : D.Cover ≃ₜ D.Cover => D.induced (F : C(D.Cover, D.Cover)))
      (DFunLike.congr_fun (lift_eq c c') h)
  refine MonoidHom.ext fun β => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective β
  exact Units.ext (DFunLike.congr_fun h g)

/-- **The module over `ℤ[q^±1, t^±1]`.**  A Laurent polynomial acts on the homology by the sum of
the maps that its monomials, as covering transformations, induce. -/
theorem smul_eq_sum (p : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) (y : D.Homology) :
    p • y = p.coeff.sum fun g r =>
      r • D.induced ⟨fun x => g • x, continuous_const_smul g⟩ y := by
  have h0 : ∀ g : Multiplicative (ℤ × ℤ),
      (0 : ℤ) • D.induced ⟨fun x => g • x, continuous_const_smul g⟩ y = 0 := fun _ => zero_zsmul _
  induction p using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul, MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  | add p p' hp hp' =>
    rw [add_smul, hp, hp', MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' h0 fun _ _ _ => add_zsmul _ _ _]
  | single g r =>
    rw [MonoidAlgebra.coeff_single, Finsupp.sum_single_index (h0 g)]
    exact (D.deckRep.single_smul r g y).trans (int_smul_eq_zsmul _ r _)

end Checks.BaseLift
