import Canon.Hopf.DistinguishedGroupLike
import Canon.Lemmas.Hopf.DoubleDistinguished
import Canon.Lemmas.Hopf.GroupDouble
import Mathlib

/-!
# Tests for the distinguished group-like elements

* The element `g = u⁻¹ S(u)` of the double: the Drinfeld element `u` is invertible, `u g = S(u)`,
  `g` is group-like, its inverse is `u S(u)⁻¹`, and `g S⁴(x) = x g` for every `x` of the double.
* The pair of distinguished group-like elements exists and is unique: `a` is the projection of
  `g` onto `H` and `α⁻¹` its projection onto the linear forms. The form `α` is a character of
  `H`, its inverse is `α ∘ S`, the elements `a` and `α⁻¹` commute in the double and their
  product is the tensor `α⁻¹ ⊗ a` of `H* ⊗ H`.
* Given the splitting of `g`, each of the two group-like conditions follows from the other.
* The pair conjugates `x` to `S⁴(x)`: `(a α⁻¹) S⁴(x) = x (a α⁻¹)` for `x` in `H`. Hence Radford's
  formula: with `β = α⁻¹`, the fourth power of the antipode sends `a (∑ h₁ β(h₂)) a⁻¹` to
  `∑ β(h₁) h₂`.
* The algebra of a finite group: `g = 1`, and the pair is `(1, ε)`; another group element is not
  the distinguished one.
* The Taft algebra of dimension nine, for a root `ζ ≠ 1` of `X² + X + 1`, as in the field with
  seven elements: the fourth power of the antipode is not the identity, so `g ≠ 1` and `(1, ε)`
  is not the pair; Radford's formula at `x` gives `a x a⁻¹ = (ζ α⁻¹(g)) x`.
-/

namespace Hopf

namespace DistinguishedGroupLikeSanity

open TensorProduct DrinfeldDouble

section General

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Property (Drinfeld). The Drinfeld element of the canonical R-matrix of the double is
invertible, so the inverse in `g = u⁻¹ S(u)` is a true inverse. -/
theorem isUnit_drinfeldElement_rMatrix : IsUnit (drinfeldElement k (rMatrix k H)) :=
  (isUniversalRMatrix_rMatrix k H).isUnit_drinfeldElement

/-- Property. `u g = S(u)`: the element `g` is the quotient of `S(u)` by `u`. -/
theorem drinfeldElement_mul_drinfeldGroupLike :
    drinfeldElement k (rMatrix k H) * drinfeldGroupLike k H =
      HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) := by
  rw [drinfeldGroupLike, ← mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_drinfeldElement_rMatrix k H), one_mul]

/-- Property (Drinfeld). The element `g = u⁻¹ S(u)` of the double is group-like. -/
theorem isGroupLikeElem_drinfeldGroupLike : IsGroupLikeElem k (drinfeldGroupLike k H) :=
  (isUniversalRMatrix_rMatrix k H).isGroupLikeElem_inverse_drinfeldElement_mul_antipode

/-- Property. The inverse of `g = u⁻¹ S(u)` is `u S(u)⁻¹`. -/
theorem drinfeldGroupLike_mul_inverse :
    drinfeldGroupLike k H * (drinfeldElement k (rMatrix k H) *
      Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)))) = 1 ∧
    drinfeldElement k (rMatrix k H) *
      Ring.inverse (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H))) *
        drinfeldGroupLike k H = 1 :=
  ⟨(isUniversalRMatrix_rMatrix k H).inverse_drinfeldElement_mul_antipode_mul,
    (isUniversalRMatrix_rMatrix k H).drinfeldElement_mul_inverse_antipode_mul⟩

/-- Property (Drinfeld). `g S⁴(x) = x g` for every `x` of the double: conjugation by `g` undoes
the fourth power of the antipode. -/
theorem drinfeldGroupLike_mul_antipode_iterate_four (x : DrinfeldDouble k H) :
    drinfeldGroupLike k H * HopfAlgebra.antipode k (HopfAlgebra.antipode k
      (HopfAlgebra.antipode k (HopfAlgebra.antipode k x))) = x * drinfeldGroupLike k H :=
  (isUniversalRMatrix_rMatrix k H).inverse_drinfeldElement_mul_antipode_conj x

variable {k H}

/-- Characterisation. The pair of distinguished group-like elements is read off `g` by the two
projections of the double `H* ⊗ H`: `a` is the image of `g` under `f ⊗ h ↦ f 1 • h`, and `α` is
the inverse of the image of `g` under `f ⊗ h ↦ ε h • f`. -/
theorem isDistinguishedGroupLikePair_iff (a : H) (α : Dual k H) :
    IsDistinguishedGroupLikePair k H a α ↔
      a = projRight k H (drinfeldGroupLike k H) ∧
        α = Ring.inverse (projLeft k H (drinfeldGroupLike k H)) := by
  rw [← isGroupLikeElem_and_inr_mul_inl_inverse_eq_iff (isGroupLikeElem_drinfeldGroupLike k H)]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Redundancy. Given the splitting of `g`, the element `a` is group-like as soon as the linear
form `α` is. -/
theorem isDistinguishedGroupLikePair_iff_right (a : H) (α : Dual k H) :
    IsDistinguishedGroupLikePair k H a α ↔
      IsGroupLikeElem k α ∧ inr k H a * inl k H (Ring.inverse α) = drinfeldGroupLike k H :=
  ⟨fun h => ⟨h.isGroupLikeElem_right, h.inr_mul_inl_inverse⟩, fun h =>
    ⟨isGroupLikeElem_left_of_inr_mul_inl_inverse h.1
      (h.2 ▸ isGroupLikeElem_drinfeldGroupLike k H), h.1, h.2⟩⟩

/-- Redundancy. Given the splitting of `g`, the linear form `α` is group-like as soon as the
element `a` is. -/
theorem isDistinguishedGroupLikePair_iff_left (a : H) (α : Dual k H) :
    IsDistinguishedGroupLikePair k H a α ↔
      IsGroupLikeElem k a ∧ inr k H a * inl k H (Ring.inverse α) = drinfeldGroupLike k H :=
  ⟨fun h => ⟨h.isGroupLikeElem_left, h.inr_mul_inl_inverse⟩, fun h =>
    ⟨h.1, isGroupLikeElem_right_of_inr_mul_inl_inverse h.1
      (h.2 ▸ isGroupLikeElem_drinfeldGroupLike k H), h.2⟩⟩

variable (k H) in
/-- Existence and uniqueness. Every finite-dimensional Hopf algebra has exactly one pair of
distinguished group-like elements: the group-like element `g` of the double splits, in one way
only. -/
theorem existsUnique_isDistinguishedGroupLikePair :
    ∃! p : H × Dual k H, IsDistinguishedGroupLikePair k H p.1 p.2 := by
  refine ⟨(projRight k H (drinfeldGroupLike k H),
    Ring.inverse (projLeft k H (drinfeldGroupLike k H))),
    (isDistinguishedGroupLikePair_iff _ _).2 ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨a, α⟩ h
  obtain ⟨rfl, rfl⟩ := (isDistinguishedGroupLikePair_iff _ _).1 h
  rfl

variable {a : H} {α : Dual k H}

/-- Property. The distinguished group-like element of the dual is a character of `H`: a linear
form with `α 1 = 1` and `α (x * y) = α x * α y`. -/
theorem apply_one_and_apply_mul (h : IsDistinguishedGroupLikePair k H a α) :
    α 1 = 1 ∧ ∀ x y : H, α (x * y) = α x * α y :=
  ⟨Dual.apply_one_of_isGroupLikeElem h.isGroupLikeElem_right,
    Dual.apply_mul_of_isGroupLikeElem h.isGroupLikeElem_right⟩

/-- Property. The inverse of the distinguished group-like element `α` of the dual is `α ∘ S`,
and it is a two-sided inverse for the convolution product. -/
theorem inverse_eq (h : IsDistinguishedGroupLikePair k H a α) :
    (∀ x : H, Ring.inverse α x = α (HopfAlgebra.antipode k x)) ∧
      Ring.inverse α * α = 1 ∧ α * Ring.inverse α = 1 := by
  refine ⟨fun x => ?_, Ring.inverse_mul_cancel _ h.isGroupLikeElem_right.isUnit,
    Ring.mul_inverse_cancel _ h.isGroupLikeElem_right.isUnit⟩
  rw [inverse_eq_antipode_of_isGroupLikeElem h.isGroupLikeElem_right]
  rfl

/-- Property. The inverse of the distinguished group-like element `a` of `H` is `S(a)`. -/
theorem antipode_mul_and_mul_antipode (h : IsDistinguishedGroupLikePair k H a α) :
    HopfAlgebra.antipode k a * a = 1 ∧ a * HopfAlgebra.antipode k a = 1 :=
  ⟨h.isGroupLikeElem_left.antipode_mul_cancel, h.isGroupLikeElem_left.mul_antipode_cancel⟩

/-- Property. The two factors of `g` commute in the double, and their product is the tensor
`α⁻¹ ⊗ a` of `H* ⊗ H`: the splitting of `g` as a tensor. -/
theorem inl_inverse_mul_inr_and_tmul (h : IsDistinguishedGroupLikePair k H a α) :
    inl k H (Ring.inverse α) * inr k H a = drinfeldGroupLike k H ∧
      (Ring.inverse α ⊗ₜ[k] a : Dual k H ⊗[k] H) = drinfeldGroupLike k H := by
  have h1 : inl k H (Ring.inverse α) * inr k H a = drinfeldGroupLike k H := by
    rw [← inr_mul_inl_comm_of_isGroupLikeElem h.isGroupLikeElem_left
      (isGroupLikeElem_inverse h.isGroupLikeElem_right)]
    exact h.inr_mul_inl_inverse
  exact ⟨h1, by rw [← inl_mul_inr]; exact h1⟩

/-- Property (towards Radford's formula for `S⁴`). The product `a α⁻¹` of the distinguished
group-like elements conjugates `x` to `S⁴(x)`: `(a α⁻¹) S⁴(x) = x (a α⁻¹)` in the double, for
every `x` of `H`. -/
theorem mul_inr_antipode_iterate_four (h : IsDistinguishedGroupLikePair k H a α) (x : H) :
    inr k H a * inl k H (Ring.inverse α) * inr k H ((HopfAlgebra.antipode k)^[4] x) =
      inr k H x * (inr k H a * inl k H (Ring.inverse α)) := by
  rw [h.inr_mul_inl_inverse]
  exact inverse_drinfeldElement_mul_antipode_mul_inr k H x

/-- Property (Radford's formula for `S⁴`). With `β = α⁻¹`, for every `h` of `H` the fourth power
of the antipode sends `a (∑ h₁ β(h₂)) a⁻¹` to `∑ β(h₁) h₂`: up to the two translations by `α⁻¹`,
it is the conjugation by `a⁻¹`. -/
theorem antipode_iterate_four_conj (hp : IsDistinguishedGroupLikePair k H a α) (h : H) :
    (HopfAlgebra.antipode k)^[4] (a * TensorProduct.rid k H
        ((Dual.linearEquiv k H (Ring.inverse α)).lTensor H (Coalgebra.comul (R := k) h)) *
          HopfAlgebra.antipode k a) =
      TensorProduct.lid k H
        ((Dual.linearEquiv k H (Ring.inverse α)).rTensor H (Coalgebra.comul (R := k) h)) := by
  have ha := hp.isGroupLikeElem_left
  have hβ := isGroupLikeElem_inverse hp.isGroupLikeElem_right
  have hu : IsUnit (inr k H a * inl k H (Ring.inverse α)) := by
    rw [hp.inr_mul_inl_inverse]
    exact (isGroupLikeElem_drinfeldGroupLike k H).isUnit
  have h1 := mul_inr_antipode_iterate_four hp (a * TensorProduct.rid k H
    ((Dual.linearEquiv k H (Ring.inverse α)).lTensor H (Coalgebra.comul (R := k) h)) *
      HopfAlgebra.antipode k a)
  have h3 : inr k H (a * TensorProduct.rid k H
      ((Dual.linearEquiv k H (Ring.inverse α)).lTensor H (Coalgebra.comul (R := k) h)) *
        HopfAlgebra.antipode k a) * (inr k H a * inl k H (Ring.inverse α)) =
      inr k H a * inl k H (Ring.inverse α) * inr k H (TensorProduct.lid k H
        ((Dual.linearEquiv k H (Ring.inverse α)).rTensor H (Coalgebra.comul (R := k) h))) := by
    rw [← mul_assoc, inr_mul_inr, mul_assoc (a * _), ha.antipode_mul_cancel, mul_one,
      ← inr_mul_inr, mul_assoc, inr_mul_inl_of_isGroupLikeElem_dual hβ, ← mul_assoc]
  have h2 := congrArg (projRight k H) (hu.mul_left_cancel (h1.trans h3))
  rwa [projRight_inr, projRight_inr] at h2

/-- Property (Radford's formula on a skew-primitive element). If `Δ x = x ⊗ 1 + c ⊗ x` then,
with `β = α⁻¹`, the fourth power of the antipode sends `a (x + β(x) c) a⁻¹` to
`β(x) 1 + β(c) x`. -/
theorem antipode_iterate_four_conj_of_comul (hp : IsDistinguishedGroupLikePair k H a α) {x c : H}
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ[k] 1 + c ⊗ₜ[k] x) :
    (HopfAlgebra.antipode k)^[4] (a * (x + Ring.inverse α x • c) * HopfAlgebra.antipode k a) =
      Ring.inverse α x • (1 : H) + Ring.inverse α c • x := by
  have hβ := isGroupLikeElem_inverse hp.isGroupLikeElem_right
  have h := antipode_iterate_four_conj hp x
  rw [hx, map_add, map_add, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, TensorProduct.rid_tmul,
    TensorProduct.rid_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
    Dual.linearEquiv_apply, Dual.linearEquiv_apply, Dual.linearEquiv_apply,
    Dual.apply_one_of_isGroupLikeElem hβ, one_smul] at h
  exact h

variable (k H) in
/-- Property. The pair of distinguished group-like elements is `(1, ε)` exactly when `g = 1`. -/
theorem isDistinguishedGroupLikePair_one_one_iff :
    IsDistinguishedGroupLikePair k H 1 1 ↔ drinfeldGroupLike k H = 1 := by
  constructor
  · intro h
    rw [← h.inr_mul_inl_inverse, Ring.inverse_one, inr_one, inl_one, one_mul]
  · intro h
    exact ⟨IsGroupLikeElem.one, IsGroupLikeElem.one, by
      rw [Ring.inverse_one, inr_one, inl_one, one_mul, h]⟩

/-- Property. If the pair of distinguished group-like elements is `(1, ε)`, then the fourth power
of the antipode of `H` is the identity. -/
theorem antipode_iterate_four_of_one_one (h : IsDistinguishedGroupLikePair k H 1 1) (x : H) :
    (HopfAlgebra.antipode k)^[4] x = x := by
  have h1 := mul_inr_antipode_iterate_four h x
  rw [Ring.inverse_one, inr_one, inl_one, mul_one, one_mul, mul_one] at h1
  have h2 := congrArg (projRight k H) h1
  rwa [projRight_inr, projRight_inr] at h2

end General

section Group

variable (k G : Type*) [Field k] [Group G] [Fintype G] [DecidableEq G]

/-- Value (the source's exercise on group algebras). For the algebra of a finite group the
element `g = u⁻¹ S(u)` of the double is `1`. -/
theorem drinfeldGroupLike_group : drinfeldGroupLike k (MonoidAlgebra k G) = 1 := by
  rw [drinfeldGroupLike, antipode_drinfeldElement_rMatrix_group]
  exact Ring.inverse_mul_cancel _ (isUnit_drinfeldElement_rMatrix k (MonoidAlgebra k G))

/-- Value. For the algebra of a finite group the distinguished group-like elements are the unit
of the group algebra and the unit of the dual, the counit. -/
theorem isDistinguishedGroupLikePair_group_iff (a : MonoidAlgebra k G)
    (α : Dual k (MonoidAlgebra k G)) :
    IsDistinguishedGroupLikePair k (MonoidAlgebra k G) a α ↔ a = 1 ∧ α = 1 := by
  have h1 : projRight k (MonoidAlgebra k G) 1 = 1 := by
    rw [← inr_one, projRight_inr]
  have h2 : projLeft k (MonoidAlgebra k G) 1 = 1 := by
    rw [← inl_one, projLeft_inl]
  rw [isDistinguishedGroupLikePair_iff, drinfeldGroupLike_group, h1, h2, Ring.inverse_one]

/-- Example. The unit and the counit of the algebra of a finite group are its distinguished
group-like elements. -/
theorem isDistinguishedGroupLikePair_group_one :
    IsDistinguishedGroupLikePair k (MonoidAlgebra k G) 1 1 :=
  (isDistinguishedGroupLikePair_group_iff k G 1 1).2 ⟨rfl, rfl⟩

/-- Non-example. A group element other than the unit is group-like in the group algebra, but it
is not the distinguished group-like element. -/
theorem not_isDistinguishedGroupLikePair_group_single {x : G} (hx : x ≠ 1)
    (α : Dual k (MonoidAlgebra k G)) :
    IsGroupLikeElem k (MonoidAlgebra.single x (1 : k)) ∧
      ¬ IsDistinguishedGroupLikePair k (MonoidAlgebra k G) (MonoidAlgebra.single x 1) α := by
  refine ⟨MonoidAlgebra.isGroupLikeElem_single_one x, fun h => hx ?_⟩
  have h1 := ((isDistinguishedGroupLikePair_group_iff k G _ _).1 h).1
  rw [MonoidAlgebra.one_def] at h1
  exact (MonoidAlgebra.single_left_injective (one_ne_zero (α := k))) h1

end Group

section Taft

variable {K : Type*} [Field K] (ζ : {ζ : K // ζ ^ 2 + ζ + 1 = 0})

/-- Example. In the Taft algebra of dimension nine, for a root `ζ ≠ 1` of `X² + X + 1`, the
fourth power of the antipode multiplies `x` by `ζ²`; so `(1, ε)` is not the pair of
distinguished group-like elements: the pair is not trivial. -/
theorem not_isDistinguishedGroupLikePair_taft_one_one (hζ : (ζ : K) ≠ 1) :
    ¬ IsDistinguishedGroupLikePair K (Taft ζ) 1 1 := fun h =>
  Taft.antipode_iterate_four_x_ne ζ hζ (antipode_iterate_four_of_one_one h _)

/-- Value. For the Taft algebra of dimension nine, with `ζ ≠ 1`, the element `g = u⁻¹ S(u)` of
the double is not `1`. -/
theorem drinfeldGroupLike_taft_ne_one (hζ : (ζ : K) ≠ 1) :
    drinfeldGroupLike K (Taft ζ) ≠ 1 := fun h =>
  not_isDistinguishedGroupLikePair_taft_one_one ζ hζ
    ((isDistinguishedGroupLikePair_one_one_iff K (Taft ζ)).2 h)

/-- Value. In the Taft algebra of dimension nine the distinguished group-like elements `a` and
`α` are tied by `a x a⁻¹ = (ζ α⁻¹(g)) x`: Radford's formula at the generator `x`, on which the
fourth power of the antipode is the multiplication by `ζ²`. -/
theorem mul_x_mul_antipode_taft {a : Taft ζ} {α : Dual K (Taft ζ)}
    (hp : IsDistinguishedGroupLikePair K (Taft ζ) a α) :
    a * Taft.x ζ * HopfAlgebra.antipode K a =
      ((ζ : K) * Ring.inverse α (Taft.g ζ)) • Taft.x ζ := by
  have ha := hp.isGroupLikeElem_left
  have hβ := isGroupLikeElem_inverse hp.isGroupLikeElem_right
  have hx : Ring.inverse α (Taft.x ζ) = 0 := by
    have h1 : Ring.inverse α (Taft.x ζ) ^ 3 = 0 := by
      rw [pow_succ, pow_two, ← Dual.apply_mul_of_isGroupLikeElem hβ,
        ← Dual.apply_mul_of_isGroupLikeElem hβ, ← pow_two, ← pow_succ, Taft.x_pow_three, map_zero]
    exact pow_eq_zero_iff (by norm_num) |>.1 h1
  have h4 : ∀ y : Taft ζ, (HopfAlgebra.antipode K)^[4] y =
      Taft.scaleHom ζ 1 (ζ : K) (one_pow 3) (Taft.scaleHom ζ 1 (ζ : K) (one_pow 3) y) := fun y => by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [Taft.antipode_antipode_eq, Taft.antipode_antipode_eq]
  have hs : ∀ b : Taft ζ, IsGroupLikeElem K b →
      Taft.scaleHom ζ 1 (ζ : K) (one_pow 3) b = b := fun b hb => by
    rw [← Taft.antipode_antipode_eq, hb.antipode_antipode]
  have h := antipode_iterate_four_conj_of_comul hp (Taft.comul_x ζ)
  rw [hx, zero_smul, add_zero, zero_smul, zero_add, h4, map_mul, map_mul, map_mul, map_mul,
    hs a ha, hs a ha, hs _ ha.antipode, hs _ ha.antipode, Taft.scaleHom_x, map_smul,
    Taft.scaleHom_x, smul_smul, mul_smul_comm, smul_mul_assoc] at h
  have h5 := congrArg (fun y => (ζ : K) • y) h
  simp only [smul_smul] at h5
  rwa [Taft.root_mul_root_mul_root, one_smul] at h5

/-- Example. The field with seven elements has a root of `X² + X + 1` other than `1`, so the
hypothesis `ζ ≠ 1` of the tests above holds there. -/
theorem exists_root_ne_one_zmod_seven : ∃ ζ : ZMod 7, ζ ^ 2 + ζ + 1 = 0 ∧ ζ ≠ 1 :=
  ⟨2, by decide, by decide⟩

end Taft

end DistinguishedGroupLikeSanity

end Hopf
