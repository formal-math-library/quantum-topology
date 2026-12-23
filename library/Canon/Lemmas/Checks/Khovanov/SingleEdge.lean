/-
The edge maps of the Khovanov cube on tensor powers of Khovanov's algebra.
-/
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.Frobenius
import Canon.Lemmas.Checks.Khovanov.TotalCube

/-!
# The map of one edge on tensor factors

Bar-Natan puts a tensor factor `V` for each cycle of a smoothing.  The map of an edge is the
identity on the factors of the cycles that do not take part, and on the others it is the product `m`
or the coproduct `Δ` of `V`, the algebra with basis `v₊ = 1` and `v₋ = ε`.  The library has
functions on smoothings with labelled circles and one map for all edges that change a given
crossing.  This file shows that the two agree on the chains over each smoothing.

## Main definitions

* `Checks.TensorCube.khovanovEquiv`: labelled smoothings and tensors.

## Main results

* `Checks.TensorCube.khovanovEquiv_edgeMap`: the edge maps agree.
-/

open Diagram TensorProduct DirectSum Module
open scoped DualNumber

noncomputable section

namespace Checks.TensorCube

universe u

variable (R : Type u) [CommRing R]

/-- The basis `1`, `ε` of Khovanov's algebra, indexed by the labels of circles. -/
def epsBasis : Basis Bool R R[ε] :=
  .ofEquivFun
    { toFun := fun x u => if u then x.snd else x.fst
      map_add' := fun x y => funext fun u => by cases u <;> simp
      map_smul' := fun r x => funext fun u => by cases u <;> simp
      invFun := fun f => TrivSqZeroExt.inl (f false) + TrivSqZeroExt.inr (f true)
      left_inv := fun x => TrivSqZeroExt.inl_fst_add_inr_snd_eq x
      right_inv := fun f => funext fun u => by cases u <;> simp }

/-- The coordinates of an element. -/
theorem epsBasis_repr (x : R[ε]) (u : Bool) :
    (epsBasis R).repr x u = if u then x.snd else x.fst :=
  rfl

/-- The label `false` stands for `1` and `true` for `ε`. -/
theorem epsBasis_apply (u : Bool) : epsBasis R u = if u then ε else 1 := by
  refine (epsBasis R).repr.injective (Finsupp.ext fun v => ?_)
  rw [Basis.repr_self, epsBasis_repr]
  cases u <;> cases v <;> simp

/-- The product of the algebra has the structure constants of the library's edge maps. -/
theorem epsBasis_repr_mul (u v w : Bool) :
    (epsBasis R).repr (epsBasis R u * epsBasis R v) w = KhovanovB.mulCoeff u v w := by
  rw [epsBasis_apply, epsBasis_apply, epsBasis_repr]
  cases u <;> cases v <;> cases w <;> simp [KhovanovB.mulCoeff]

/-- So has the coproduct. -/
theorem epsBasis_repr_comul (u v w : Bool) :
    ((epsBasis R).tensorProduct (epsBasis R)).repr (KhovanovB.comul R (epsBasis R u)) (v, w) =
      KhovanovB.comulCoeff u v w := by
  rw [epsBasis_apply]
  cases u <;> cases v <;> cases w <;>
    simp [KhovanovB.comul, KhovanovB.comulCoeff, epsBasis_repr]

variable (D : PD)

/-- The chains of a diagram, as functions on smoothings with labelled circles and as elements of the
tensor powers of Khovanov's algebra over the circles of the smoothings. -/
def khovanovEquiv : (KhovanovB.EnhancedState D → R) ≃ₗ[R]
    ⨁ s : D.State, ⨂[R] _ : D.Circle s, R[ε] :=
  (totalBasis D (epsBasis R)).equivFun.symm

variable {D}

/-- The map of an edge on the tensors of labels. -/
theorem edgeMap_marking_epsBasis {s : D.State} {c : D.Crossing} (hs : s c = false)
    (ℓ : D.Circle s → Bool) :
    edgeMap (KhovanovB.comul R) D s c (marking (epsBasis R) ⟨s, ℓ⟩) =
      ∑ ℓ' : D.Circle (Function.update s c true) → Bool,
        (KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c ⟨s, ℓ⟩
          ⟨Function.update s c true, ℓ'⟩ : R) •
            marking (epsBasis R) ⟨Function.update s c true, ℓ'⟩ := by
  refine edgeMap_marking _ hs ℓ fun ℓ' => ?_
  rw [epsBasis_repr_mul, epsBasis_repr_comul, KhovanovB.edgeIncidence]
  by_cases hℓ : ∀ z : D.Edge, D.circleOf s z ≠ D.dartCircle s (c, 0) →
      D.circleOf s z ≠ D.dartCircle s (c, 2) → ℓ' (D.circleOf _ z) = ℓ (D.circleOf s z)
  · rw [if_pos hℓ, if_pos ⟨hs, rfl, (KhovanovB.label_condition_iff c _ _ ℓ ℓ').2 hℓ⟩]
    by_cases he : D.dartCircle s (c, 0) = D.dartCircle s (c, 2)
    · rw [if_neg fun h => h.1 he, if_pos ⟨he, ((mergeOrSplit hs).split he).1⟩, if_pos he]
    · rw [if_pos ⟨he, ((mergeOrSplit hs).merge he).2.1⟩, if_neg he]
  · rw [if_neg hℓ, if_neg fun h => hℓ ((KhovanovB.label_condition_iff c _ _ ℓ ℓ').1 h.2.2),
      Int.cast_zero]

/-- **The map of one edge.** On the tensors over a smoothing with the 0-smoothing at `c` the
library's edge map is the map between tensor powers that multiplies the factors of two circles that
merge, applies `Δ` to the factor of a circle that splits and is the identity on the other factors
(`edgeMap_tprod_of_merge` and `edgeMap_tprod_of_split`). -/
theorem khovanovEquiv_edgeMap {s : D.State} {c : D.Crossing} (hs : s c = false)
    (z : ⨂[R] _ : D.Circle s, R[ε]) :
    khovanovEquiv R D (KhovanovB.edgeMap R D c ((khovanovEquiv R D).symm
        (DirectSum.lof R _ (fun s : D.State => ⨂[R] _ : D.Circle s, R[ε]) s z))) =
      DirectSum.lof R _ _ (Function.update s c true) (edgeMap (KhovanovB.comul R) D s c z) := by
  refine LinearMap.congr_fun (f := (khovanovEquiv R D).toLinearMap ∘ₗ KhovanovB.edgeMap R D c ∘ₗ
    (khovanovEquiv R D).symm.toLinearMap ∘ₗ DirectSum.lof R _ _ s)
    (g := DirectSum.lof R _ _ _ ∘ₗ edgeMap (KhovanovB.comul R) D s c)
    ((Basis.piTensorProduct fun _ => epsBasis R).ext fun ℓ => ?_) z
  have hb : Basis.piTensorProduct (fun _ : D.Circle s => epsBasis R) ℓ =
      marking (epsBasis R) ⟨s, ℓ⟩ := Basis.piTensorProduct_apply _ _
  have hx : (khovanovEquiv R D).symm (DirectSum.lof R _ (fun s : D.State =>
      ⨂[R] _ : D.Circle s, R[ε]) s (marking (epsBasis R) ⟨s, ℓ⟩)) = Pi.single ⟨s, ℓ⟩ 1 := by
    rw [← totalBasis_apply (epsBasis R) ⟨s, ℓ⟩]
    refine funext fun y => ((totalBasis D (epsBasis R)).equivFun_self _ y).trans ?_
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have hy : KhovanovB.edgeMap R D c (Pi.single ⟨s, ℓ⟩ 1) = fun y =>
      (KhovanovB.edgeIncidence KhovanovB.mulCoeff KhovanovB.comulCoeff D c ⟨s, ℓ⟩ y : R) := by
    funext y
    simp [KhovanovB.edgeMap]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb, hx, hy, edgeMap_marking_epsBasis R hs,
    map_sum, map_smul]
  rw [khovanovEquiv, Basis.equivFun_symm_apply]
  refine (Finset.sum_of_injOn (fun ℓ' => ⟨Function.update s c true, ℓ'⟩)
    (fun ℓ₁ _ ℓ₂ _ h => by simpa using h) (fun _ _ => Finset.mem_univ _) (fun y _ hy => ?_)
    fun ℓ' _ => by rw [totalBasis_apply]).symm
  obtain ⟨s', ℓ'⟩ := y
  rw [KhovanovB.edgeIncidence, if_neg, Int.cast_zero, zero_smul]
  rintro ⟨-, h, -⟩
  change s' = _ at h
  subst h
  exact hy ⟨ℓ', Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩

end Checks.TensorCube
