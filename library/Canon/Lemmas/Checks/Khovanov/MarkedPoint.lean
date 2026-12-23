/-
Multiplication at a marked point of a link diagram in the tensor powers of Khovanov's algebra.
-/
import Canon.Khovanov.BasepointAction
import Canon.Lemmas.Checks.Khovanov.BarNatan

/-!
# The module structure of a marked point

Let `A = R[ε]`.  A small circle beside a marked point of a diagram can be merged with the diagram,
which gives a map `f : A ⊗ C(D) → C(D)` on the chains.  In the tensor powers of `A` over the circles
of the smoothings it multiplies the factor of the circle through the point.  This file shows that
`KhovanovB.basepointMap` is `f (ε ⊗ -)`, and that the edges of the cube which merge a circle with
another act in this way on the factor of the first.

## Main results

* `Checks.MarkedPoint.markEquiv_action`: `f` in the tensor powers.
* `Checks.MarkedPoint.edgeMap_single_mul`: merging a circle with a marked one.
-/

open Diagram KhovanovB TensorProduct Module Checks.TensorCube
open scoped DualNumber

noncomputable section

namespace Checks.MarkedPoint

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- The algebra `A` acts on the chains through a marked point, where `ε` acts by
`KhovanovB.basepointMap`. -/
def action (a : D.Edge) : R[ε] →ₐ[R] Module.End R (EnhancedState D → R) :=
  DualNumber.lift ⟨(Algebra.ofId R _, basepointMap R D a), basepointMap_sq R D a,
    fun r => (Algebra.commutes r _).symm⟩

variable {R D}

/-- A tensor of labels times `ε` in the factor of one circle. -/
theorem single_eps_mul_marking (s : D.State) (ℓ : D.Circle s → Bool) (C : D.Circle s) :
    single C ε * marking (markBasis R) ⟨s, ℓ⟩ =
      if ℓ C = true then 0 else marking (markBasis R) ⟨s, Function.update ℓ C true⟩ := by
  rw [marking, PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
  split_ifs with h
  · refine MultilinearMap.map_coord_zero _ C ?_
    simp [markBasis_apply, h]
  · refine congrArg _ (funext fun K => ?_)
    rcases eq_or_ne K C with rfl | hK
    · simp [markBasis_apply, h]
    · simp [hK]

/-- Multiplication at a marked point on a smoothing with labelled circles. -/
theorem basepointMap_single (a : D.Edge) (x : EnhancedState D) :
    basepointMap R D a (Pi.single x 1) = if x.label (D.circleOf x.state a) = true then 0 else
      Pi.single ⟨x.state, Function.update x.label (D.circleOf x.state a) true⟩ 1 := by
  obtain ⟨s, ℓ⟩ := x
  refine funext fun ⟨t, ℓ'⟩ => ?_
  rw [basepointMap_apply]
  rcases eq_or_ne t s with rfl | h
  · have key : (ℓ' (D.circleOf t a) = true ∧ Function.update ℓ' (D.circleOf t a) false = ℓ) ↔
        ¬ ℓ (D.circleOf t a) = true ∧ ℓ' = Function.update ℓ (D.circleOf t a) true := by
      constructor
      · rintro ⟨h, rfl⟩
        simp [← h]
      · rintro ⟨h, rfl⟩
        simp [← Bool.eq_false_iff.2 h]
    simp only [Pi.single_apply, EnhancedState.mk.injEq, heq_eq_eq, true_and, ← ite_and, key]
    split_ifs <;> simp_all
  · split_ifs <;> simp [h]

/-- **The action of a marked point multiplies the factor of its circle.** -/
theorem markEquiv_action (a : D.Edge) (v : R[ε]) (f : EnhancedState D → R) (s : D.State) :
    markEquiv R D (action R D a v f) s = single (D.circleOf s a) v * markEquiv R D f s := by
  have h : (markEquiv R D).toLinearMap ∘ₗ basepointMap R D a =
      DirectSum.lmap (fun s => LinearMap.mulLeft R (single (D.circleOf s a) ε)) ∘ₗ
        (markEquiv R D).toLinearMap := by
    refine (Pi.basisFun R _).ext fun x => ?_
    have hx : ∀ x : EnhancedState D, markEquiv R D (Pi.single x 1) =
        DirectSum.lof R _ (fun s : D.State => ⨂[R] _ : D.Circle s, R[ε]) x.state
          (marking (markBasis R) x) := fun x => by
      rw [← totalBasis_apply]
      refine (totalBasis D (markBasis R)).equivFun.symm_apply_eq.2 (funext fun y => ?_)
      rw [Basis.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe, hx,
      basepointMap_single, DirectSum.lmap_lof, LinearMap.mulLeft_apply]
    rw [single_eps_mul_marking x.state x.label]
    split_ifs
    · rw [map_zero, map_zero]
    · rw [hx]
  have hε : markEquiv R D (basepointMap R D a f) s =
      single (D.circleOf s a) ε * markEquiv R D f s :=
    (congrArg (· s) (LinearMap.congr_fun h f)).trans (DirectSum.lmap_apply ..)
  have hv : v = v.fst • 1 + v.snd • ε := by ext <;> simp
  have ha : action R D a ε = basepointMap R D a := DualNumber.lift_apply_eps ..
  rw [hv]
  simp only [map_add, map_smul, map_one, ha, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, add_mul, smul_mul_assoc, one_mul, ← hε]
  rfl

/-- **Merging a circle with a marked one.** On an edge of the cube that merges the circle through
`(c, 0)` with the one through `(c, 2)`, an element in the factor of the first acts on the result as
it does through a marked point on the second. -/
theorem edgeMap_single_mul {s : D.State} {c : D.Crossing} (hs : s c = false)
    (hne : D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2)) (v : R[ε])
    (t : ⨂[R] _ : D.Circle s, R[ε]) :
    edgeMap (Khovanov.comul R) D s c (single (D.dartCircle s (c, 0)) v * t) =
      single (D.dartCircle _ (c, 2)) v * edgeMap (Khovanov.comul R) D s c t := by
  have hfg := (mergeOrSplit hs).merge hne
  have hfollow : follow (Function.update s c true) (D.dartCircle s (c, 0)) =
      D.dartCircle _ (c, 2) := by
    obtain ⟨y, hy, hy'⟩ := exists_follow_eq (Function.update s c true) (D.dartCircle s (c, 0))
    rw [hy']
    exact (hfg.of_fine_eq hy).trans hfg.2.1
  suffices h : edgeMap (Khovanov.comul R) D s c ∘ₗ
      LinearMap.mulLeft R (single (D.dartCircle s (c, 0)) v) =
        LinearMap.mulLeft R (single (D.dartCircle _ (c, 2)) v) ∘ₗ
          edgeMap (Khovanov.comul R) D s c from LinearMap.congr_fun h t
  refine PiTensorProduct.ext (MultilinearMap.ext fun w => ?_)
  have hfac : ∀ K, factor (Khovanov.comul R) D s c K = (single (follow _ K)).toLinearMap :=
    fun K => if_neg fun h => hne (h.1.trans h.2.symm)
  show edgeMap _ D s c (single _ v * PiTensorProduct.tprod R w) =
    single _ v * edgeMap _ D s c (PiTensorProduct.tprod R w)
  rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod, edgeMap_tprod,
    edgeMap_tprod]
  simp only [hfac, AlgHom.toLinearMap_apply, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single (D.dartCircle s (c, 0)) (fun K _ hK => by
      rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hK, map_one])
    fun h => absurd (Finset.mem_univ _) h, hfollow, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

end Checks.MarkedPoint
