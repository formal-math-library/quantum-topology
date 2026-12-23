/-
Tests for the chain maps of the birth and of the death of a circle.
-/
import Canon.Khovanov.BirthDeath
import Canon.Khovanov.CircleTensor.Sanity
import Canon.Diagram.Witnesses.Standard

/-!
# Tests for `KhovanovB.birthMap` and `KhovanovB.deathMap`

The birth of a circle sends a chain `y` to `y ⊗ 1`: the chain `y` with the new circle labelled
`1`.  The death of a circle sends `y ⊗ a` to `ε(a) y`: it keeps the part of a chain on the
enhanced states whose deleted circle is labelled `x`.  The tests give these formulas and the
values on the empty diagram and on the round circle, and prove the properties that the theory of
link cobordisms uses: both are chain maps, both raise the degree by one (the Euler characteristic
of a disc), the birth is injective and the death surjective, a birth followed by the death of the
same circle is zero (a sphere), and the death undoes the labelling by `x`.
-/

namespace KhovanovB

namespace BirthDeathSanity

open Diagram Diagram.Example TensorProduct

/-! ### The birth of a circle -/

/-- The formula of the source: the birth sends `y` to `y ⊗ ι(1)`, and `ι(1)` is the unit of the
dual numbers. -/
theorem birthMap_eq_circleTensor_tmul_one {R : Type*} [CommRing R] (D : PD)
    (y : EnhancedState D → R) :
    birthMap R D y = circleTensor R D (y ⊗ₜ[R] algebraMap R (DualNumber R) 1) := by
  show circleTensor R D (LinearMap.lTensor (EnhancedState D → R)
    (Algebra.linearMap R (DualNumber R)) ((TensorProduct.rid R (EnhancedState D → R)).symm y)) = _
  rw [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, Algebra.linearMap_apply]

/-- The birth labels the new circle by `1`: the value of the image of `y` at an enhanced state
is the value of `y` at that state without the new circle if the new circle is labelled `1`, and
zero if it is labelled `x`. -/
theorem birthMap_apply {R : Type*} [CommRing R] (D : PD) (y : EnhancedState D → R)
    (S : EnhancedState D.addLoop) :
    birthMap R D y S =
      if S.label (D.addLoop.loopCircle S.state (Fin.last D.loops)) = true then 0
      else y S.removeLoop := by
  rw [birthMap_eq_circleTensor_tmul_one, map_one]
  exact CircleTensorSanity.circleTensor_tmul_one_apply D y S

/-- Value.  The birth of a circle on the empty diagram: the generator of the chains of the empty
diagram goes to the round circle labelled `1`. -/
theorem birthMap_empty :
    ∀ S : EnhancedState Example.empty.addLoop,
      birthMap ℤ Example.empty (fun _ => 1) S =
        if S.label (Example.empty.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 0
        else 1 := by
  intro S
  rw [birthMap_apply]
  rfl

/-- Value.  The birth of a second circle beside the round circle: the chain with the
coefficient `3` at the label `1` and `5` at the label `x` goes to the chain with the same
coefficients where the second circle is labelled `1`, and zero where it is labelled `x`. -/
theorem birthMap_unknot :
    ∀ S : EnhancedState unknot.addLoop,
      birthMap ℤ unknot
          (fun x => if x.label (unknot.loopCircle x.state ⟨0, by decide⟩) = true then 5 else 3) S =
        (if S.label (unknot.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
          (if S.label (unknot.addLoop.loopCircle S.state ⟨1, by decide⟩) = true then 0 else 1) := by
  intro S
  rw [birthMap_apply]
  revert S
  decide

/-- What fails.  The birth does not label the new circle by `x`. -/
theorem birthMap_empty_ne :
    birthMap ℤ Example.empty (fun _ => 1) ≠
      circleTensor ℤ Example.empty ((fun _ => 1) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) := by
  intro h
  have hS : ∀ S : EnhancedState Example.empty.addLoop,
      birthMap ℤ Example.empty (fun _ => 1) S =
        circleTensor ℤ Example.empty ((fun _ => 1) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) S :=
    fun S => congrFun h S
  simp only [birthMap_apply, CircleTensorSanity.circleTensor_tmul_eps_apply] at hS
  revert hS
  decide

/-- The birth is a chain map: it commutes with the differentials of the two diagrams. -/
theorem differential_comp_birthMap (R : Type*) [CommRing R] (D : PD) :
    differential R D.addLoop ∘ₗ birthMap R D = birthMap R D ∘ₗ differential R D := by
  refine LinearMap.ext fun y => ?_
  have h := LinearMap.congr_fun (CircleTensorSanity.differential_comp_circleTensor R D)
    (y ⊗ₜ[R] algebraMap R (DualNumber R) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, birthMap_eq_circleTensor_tmul_one,
    birthMap_eq_circleTensor_tmul_one]
  exact h

/-- The birth has degree `1`: it keeps the height and raises the degree by one, the Euler
characteristic of a disc. -/
theorem birthMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD) {y : EnhancedState D → R}
    {i j : ℤ} (hy : y ∈ bracketPiece R D i j) :
    birthMap R D y ∈ bracketPiece R D.addLoop i (j + 1) := by
  rw [birthMap_eq_circleTensor_tmul_one, map_one]
  exact CircleTensorSanity.circleTensor_tmul_one_mem_bracketPiece D hy

/-- The birth is injective. -/
theorem birthMap_injective (R : Type*) [CommRing R] (D : PD) :
    Function.Injective (birthMap R D) := by
  intro y z h
  funext x
  have hx := congrFun h (x.addLoop false)
  rw [birthMap_apply, birthMap_apply] at hx
  have hl : (x.addLoop false).label (D.addLoop.loopCircle (x.addLoop false).state
      (Fin.last D.loops)) = false := EnhancedState.loopLabel_addLoop x false
  rwa [hl, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
    EnhancedState.removeLoop_addLoop] at hx

/-- What fails.  The birth is not surjective: no chain of the empty diagram goes to the round
circle labelled `x`. -/
theorem not_surjective_birthMap_empty : ¬ Function.Surjective (birthMap ℤ Example.empty) := by
  intro h
  obtain ⟨y, hy⟩ := h (circleTensor ℤ Example.empty
    ((fun _ => 1) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)))
  have hS : ∀ S : EnhancedState Example.empty.addLoop,
      birthMap ℤ Example.empty y S =
        circleTensor ℤ Example.empty ((fun _ => 1) ⊗ₜ[ℤ] (DualNumber.eps : DualNumber ℤ)) S :=
    fun S => congrFun hy S
  have h₀ := hS ⟨fun _ => true, fun _ => true⟩
  rw [birthMap_apply, CircleTensorSanity.circleTensor_tmul_eps_apply, if_pos rfl, if_pos rfl]
    at h₀
  exact zero_ne_one h₀

/-! ### The death of a circle -/

/-- The formula of the source: the death applies the counit to the tensor factor of the deleted
circle. -/
theorem deathMap_circleTensor_tmul {R : Type*} [CommRing R] (D : PD) (y : EnhancedState D → R)
    (a : DualNumber R) :
    deathMap R D (circleTensor R D (y ⊗ₜ[R] a)) = counit R a • y := by
  show TensorProduct.rid R (EnhancedState D → R) (LinearMap.lTensor (EnhancedState D → R)
    (counit R) ((circleTensorEquiv R D).symm (circleTensor R D (y ⊗ₜ[R] a)))) = _
  have h : (circleTensorEquiv R D).symm (circleTensor R D (y ⊗ₜ[R] a)) = y ⊗ₜ[R] a :=
    (circleTensorEquiv R D).symm_apply_apply (y ⊗ₜ[R] a)
  rw [h, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The death keeps the part of a chain where the deleted circle is labelled `x`: the value of
the image of `f` at an enhanced state `x` of the smaller diagram is the value of `f` at `x`
together with the label `x` on the deleted circle. -/
theorem deathMap_apply {R : Type*} [CommRing R] (D : PD) (f : EnhancedState D.addLoop → R)
    (x : EnhancedState D) :
    deathMap R D f x = f (x.addLoop true) := by
  obtain ⟨t, rfl⟩ := (circleTensor_bijective R D).2 f
  obtain ⟨y, z, rfl⟩ := exists_eq_tmul_one_add_tmul_eps R t
  rw [circleTensor_add_apply_addLoop, if_pos rfl, map_add, map_add, deathMap_circleTensor_tmul,
    deathMap_circleTensor_tmul]
  show TrivSqZeroExt.snd (1 : DualNumber R) • y x + TrivSqZeroExt.snd (DualNumber.eps :
    DualNumber R) • z x = z x
  rw [TrivSqZeroExt.snd_one, DualNumber.snd_eps, zero_smul, zero_add, one_smul]

/-- Value.  The death of the round circle: the chain with the coefficient `3` at the label `1`
and `5` at the label `x` goes to `5` times the generator of the chains of the empty diagram,
since `ε(1) = 0` and `ε(x) = 1`. -/
theorem deathMap_empty :
    ∀ x : EnhancedState Example.empty,
      deathMap ℤ Example.empty
          (fun S => if S.label (Example.empty.addLoop.loopCircle S.state ⟨0, by decide⟩) = true
            then 5 else 3) x = 5 := by
  intro x
  rw [deathMap_apply]
  revert x
  decide

/-- Value.  The death of the second of two circles: the chain with the coefficients `6`, `21`,
`10` and `35` at the labels `(1, 1)`, `(1, x)`, `(x, 1)` and `(x, x)` goes to the chain of the
round circle with the coefficient `21` at the label `1` and `35` at the label `x`. -/
theorem deathMap_unknot :
    ∀ x : EnhancedState unknot,
      deathMap ℤ unknot
          (fun S =>
            (if S.label (unknot.addLoop.loopCircle S.state ⟨0, by decide⟩) = true then 5 else 3) *
              (if S.label (unknot.addLoop.loopCircle S.state ⟨1, by decide⟩) = true then 7
              else 2)) x =
        if x.label (unknot.loopCircle x.state ⟨0, by decide⟩) = true then 35 else 21 := by
  intro x
  rw [deathMap_apply]
  revert x
  decide

/-- The death is a chain map: it commutes with the differentials of the two diagrams. -/
theorem differential_comp_deathMap (R : Type*) [CommRing R] (D : PD) :
    differential R D ∘ₗ deathMap R D = deathMap R D ∘ₗ differential R D.addLoop := by
  refine LinearMap.ext fun f => ?_
  obtain ⟨t, rfl⟩ := (circleTensor_bijective R D).2 f
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul y a =>
    have h := LinearMap.congr_fun (CircleTensorSanity.differential_comp_circleTensor R D)
      (y ⊗ₜ[R] a)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h, deathMap_circleTensor_tmul,
      deathMap_circleTensor_tmul, map_smul]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add]

/-- The death has degree `1`: it keeps the height and raises the degree by one, the Euler
characteristic of a disc. -/
theorem deathMap_mem_bracketPiece {R : Type*} [CommRing R] (D : PD)
    {f : EnhancedState D.addLoop → R} {i j : ℤ} (hf : f ∈ bracketPiece R D.addLoop i j) :
    deathMap R D f ∈ bracketPiece R D i (j + 1) := by
  intro x hx
  rw [deathMap_apply] at hx
  obtain ⟨h1, h2⟩ := hf _ hx
  have h3 := EnhancedState.qDegree_eq_removeLoop (x.addLoop true)
  rw [EnhancedState.loopLabel_addLoop, EnhancedState.removeLoop_addLoop, if_pos rfl, h2] at h3
  exact ⟨h1, by omega⟩

/-- The death undoes the labelling of the added circle by `x`, since `ε(x) = 1`. -/
theorem deathMap_circleTensor_tmul_eps {R : Type*} [CommRing R] (D : PD)
    (y : EnhancedState D → R) :
    deathMap R D (circleTensor R D (y ⊗ₜ[R] DualNumber.eps)) = y := by
  rw [deathMap_circleTensor_tmul]
  show TrivSqZeroExt.snd (DualNumber.eps : DualNumber R) • y = y
  rw [DualNumber.snd_eps, one_smul]

/-- The death is surjective. -/
theorem deathMap_surjective (R : Type*) [CommRing R] (D : PD) :
    Function.Surjective (deathMap R D) :=
  fun y => ⟨_, deathMap_circleTensor_tmul_eps D y⟩

/-- A sphere gives zero: the birth of a circle followed by its death is the zero map, since
`ε(ι(1)) = 0`. -/
theorem deathMap_comp_birthMap (R : Type*) [CommRing R] (D : PD) :
    deathMap R D ∘ₗ birthMap R D = 0 := by
  refine LinearMap.ext fun y => ?_
  rw [LinearMap.comp_apply, birthMap_eq_circleTensor_tmul_one, deathMap_circleTensor_tmul,
    map_one]
  show TrivSqZeroExt.snd (1 : DualNumber R) • y = 0
  rw [TrivSqZeroExt.snd_one, zero_smul]

/-- What fails.  The death does not read the coefficient of `1` of the deleted circle: the round
circle labelled `1` dies to zero and not to the generator of the empty diagram. -/
theorem deathMap_birthMap_empty_ne :
    deathMap ℤ Example.empty (birthMap ℤ Example.empty (fun _ => 1)) ≠ fun _ => 1 := by
  have h := LinearMap.congr_fun (deathMap_comp_birthMap ℤ Example.empty) (fun _ => 1)
  rw [LinearMap.comp_apply] at h
  rw [h]
  intro h'
  exact zero_ne_one (congrFun h' ⟨fun _ => true, fun _ => true⟩)

/-- What fails.  The death is not injective: it kills the round circle labelled `1`, which is
not zero. -/
theorem not_injective_deathMap_empty : ¬ Function.Injective (deathMap ℤ Example.empty) := by
  intro h
  have h0 : birthMap ℤ Example.empty (fun _ => 1) = 0 := h (by
    have h1 := LinearMap.congr_fun (deathMap_comp_birthMap ℤ Example.empty) (fun _ => 1)
    rw [LinearMap.comp_apply] at h1
    rw [h1, map_zero]
    rfl)
  have h2 := congrFun h0 ⟨fun _ => true, fun _ => false⟩
  rw [birthMap_apply, if_neg Bool.false_ne_true] at h2
  exact one_ne_zero h2

end BirthDeathSanity

end KhovanovB
