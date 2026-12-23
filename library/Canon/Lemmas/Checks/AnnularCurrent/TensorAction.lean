/-
The action of `sl₂` on the sutured annular chains is a tensor product of representations.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The annular chains as tensor products of the plane and its dual

Every circle of a smoothing of an annular diagram has a two-dimensional representation of `sl₂`:
the defining one, `V`, if the circle is essential of sign `1`; its dual if it is essential of sign
`-1`; and a plane on which `sl₂` acts by zero if the circle is trivial.  The chains of the diagram,
with the operators `KhovanovB.evenOperator`, are the direct sum over the smoothings of the tensor
products of these representations.

## Main definitions

* `Checks.AnnularTensor.SmoothingSpace`: the tensor product of the planes of the circles.
* `Checks.AnnularTensor.smoothingAction`: the action of a matrix on it.
* `Checks.AnnularTensor.labelVector`: the tensor product of basis vectors named by labels.

## Main results

* `Checks.AnnularTensor.exists_equiv_evenOperator`: the chains are the direct sum of the tensor
  products, equivariantly.
* `Checks.AnnularTensor.exists_equiv_currentOperator`: the same for `sl₂` inside `sl₂(∧)`.
-/

noncomputable section

namespace Checks.AnnularTensor

open Diagram KhovanovB TensorProduct

universe u

section Factors

variable {R : Type*} [CommRing R] {ι N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup N]
  [Module R N]

/-- The sum over the factors of the maps `1 ⊗ ⋯ ⊗ f ⊗ ⋯ ⊗ 1`: the action of `f` on a tensor
product of representations all equal to `N`. -/
def onFactors (ι : Type*) [Fintype ι] [DecidableEq ι] (f : Module.End R N) :
    Module.End R (⨂[R] _ : ι, N) :=
  ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i f)

/-- If `f` has the matrix `c` in the vectors `v`, it sends a tensor product of these vectors to the
sum over the factors and the vectors `v b` of the products with one factor replaced. -/
theorem onFactors_tprod {f : Module.End R N} {v : Bool → N} {c : Bool → Bool → R}
    (h : ∀ a, f (v a) = ∑ b, c b a • v b) (l : ι → Bool) :
    onFactors ι f (⨂ₜ[R] i, v (l i)) =
      ∑ i, ∑ b, c b (l i) • ⨂ₜ[R] j, v (Function.update l i b j) := by
  rw [onFactors, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun j => (Function.update (fun _ => LinearMap.id) i f : ι → Module.End R N) j
      (v (l j))) = Function.update (fun j => v (l j)) i (∑ b, c b (l i) • v b) := by
    funext j
    obtain rfl | hj := eq_or_ne j i
    · simp [h]
    · simp [hj]
  rw [PiTensorProduct.map_tprod, h1, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MultilinearMap.map_update_smul]
  congr 2
  funext j
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

end Factors

variable (R : Type u) [CommRing R] (A : AnnularPD) (s : A.toPD.State)

/-- The essential circles of a smoothing whose sign is `ε`. -/
abbrev SignedCircle (ε : ℤ) : Type := {C : A.toPD.Circle s // A.IsEssential s C ∧
  A.circleSign s C = ε}

/-- The trivial circles of a smoothing. -/
abbrev TrivialCircle : Type := {C : A.toPD.Circle s // ¬ A.IsEssential s C}

/-- The tensor product of a copy of the defining representation for every essential circle of sign
`1`, of its dual for every essential circle of sign `-1`, and of a plane for every trivial
circle. -/
abbrev SmoothingSpace : Type u :=
  (⨂[R] _ : SignedCircle A s 1, (Fin 2 → R)) ⊗[R]
    (⨂[R] _ : SignedCircle A s (-1), Module.Dual R (Fin 2 → R)) ⊗[R]
      (⨂[R] _ : TrivialCircle A s, (Fin 2 → R))

/-- The action of a matrix on the tensor product: by the matrix on each copy of the defining
representation, by minus its transpose on each copy of the dual, and by zero on the planes of the
trivial circles. -/
def smoothingAction (M : Matrix (Fin 2) (Fin 2) R) : Module.End R (SmoothingSpace R A s) :=
  TensorProduct.map (TensorProduct.map (onFactors _ M.toLin') .id +
    TensorProduct.map .id (onFactors _ (-M.toLin'.dualMap))) .id

/-- The tensor product of the basis vectors named by the labels: `v₊` and `v₋` are the basis of the
plane, and in the dual `v̄₊` is the dual vector of `v₋` and `v̄₋` that of `v₊`. -/
def labelVector (l : A.toPD.Circle s → Bool) : SmoothingSpace R A s :=
  (⨂ₜ[R] C : SignedCircle A s 1, Pi.single (labelIndex (l C)) (1 : R)) ⊗ₜ[R]
    (⨂ₜ[R] C : SignedCircle A s (-1), LinearMap.proj (labelIndex !l C)) ⊗ₜ[R]
      (⨂ₜ[R] C : TrivialCircle A s, Pi.single (labelIndex (l C)) (1 : R))

/-- The sign of an essential circle is `1` or `-1`. -/
theorem circleSign_eq_or (C : A.toPD.Circle s) : A.circleSign s C = 1 ∨ A.circleSign s C = -1 :=
  neg_one_pow_eq_or ℤ _

/-- A labelling of the circles is the same as a choice of a basis vector in every factor. -/
theorem bijective_labels : Function.Bijective fun l : A.toPD.Circle s → Bool =>
    ((fun C : SignedCircle A s 1 => labelIndex (l C),
      fun C : SignedCircle A s (-1) => labelIndex !l C),
      fun C : TrivialCircle A s => labelIndex (l C)) := by
  have hl : Function.Injective labelIndex := by decide
  have hs : ∀ i, ∃ b, labelIndex b = i := by decide
  constructor
  · intro l l' h
    simp only [Prod.mk.injEq, funext_iff, Subtype.forall, hl.eq_iff, Bool.not_inj_iff] at h
    funext C
    by_cases hC : A.IsEssential s C
    · exact (circleSign_eq_or A s C).elim (fun h1 => h.1.1 C ⟨hC, h1⟩) fun h1 => h.1.2 C ⟨hC, h1⟩
    · exact h.2 C hC
  · rintro ⟨⟨p, q⟩, r⟩
    choose g hg using hs
    refine ⟨fun C => if h : A.IsEssential s C then if h1 : A.circleSign s C = 1 then
      g (p ⟨C, h, h1⟩) else !g (q ⟨C, h, (circleSign_eq_or A s C).resolve_left h1⟩)
      else g (r ⟨C, h⟩), ?_⟩
    refine Prod.ext (Prod.ext (funext fun C => ?_) (funext fun C => ?_)) (funext fun C => ?_)
    · simp [C.2.1, C.2.2, hg]
    · simp [C.2.1, C.2.2, hg]
    · simp [C.2, hg]

/-- The vectors named by the labellings of the circles are a basis of the tensor product. -/
theorem exists_basis_labelVector :
    ∃ b : Module.Basis (A.toPD.Circle s → Bool) R (SmoothingSpace R A s),
      ∀ l, b l = labelVector R A s l := by
  let e := Pi.basisFun R (Fin 2)
  refine ⟨((Basis.piTensorProduct fun _ : SignedCircle A s 1 => e).tensorProduct
    ((Basis.piTensorProduct fun _ : SignedCircle A s (-1) => e.dualBasis))).tensorProduct
      (Basis.piTensorProduct fun _ : TrivialCircle A s => e) |>.reindex
        (Equiv.ofBijective _ (bijective_labels A s)).symm, fun l => ?_⟩
  have h (i : Fin 2) : e.dualBasis i = LinearMap.proj i := by
    ext j
    simp [e, Pi.single_apply]
  simp [labelVector, e, h]

/-- A sum over the circles that vanishes on the trivial ones is a sum over the essential circles of
sign `1` and of sign `-1`. -/
theorem sum_circle {G : Type*} [AddCommMonoid G] (F : A.toPD.Circle s → G)
    (hF : ∀ C, ¬ A.IsEssential s C → F C = 0) :
    ∑ C, F C = ∑ C : SignedCircle A s 1, F C + ∑ C : SignedCircle A s (-1), F C := by
  have h (ε : ℤ) : ∑ C : SignedCircle A s ε, F C =
      ∑ C, if A.IsEssential s C ∧ A.circleSign s C = ε then F C else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) F).symm
  rw [h, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  by_cases hC : A.IsEssential s C
  · obtain h1 | h1 := circleSign_eq_or A s C <;> simp [hC, h1]
  · simp [hC, hF C hC]

/-- The action of a matrix on the vector of a labelling. -/
theorem smoothingAction_labelVector (M : Matrix (Fin 2) (Fin 2) R) (l : A.toPD.Circle s → Bool) :
    smoothingAction R A s M (labelVector R A s l) = ∑ C, ∑ b : Bool,
      (if A.IsEssential s C then circleEntry R (A.circleSign s C) b (l C) M else 0) •
        labelVector R A s (Function.update l C b) := by
  have hl {p : A.toPD.Circle s → Prop} (C D : Subtype p) (b : Bool) :
      Function.update (fun D : Subtype p => l D) C b D = Function.update l C b D :=
    congrFun (Function.update_comp_eq_of_injective l Subtype.val_injective C b).symm D
  have h1 (a : Bool) : M.toLin' (Pi.single (labelIndex a) 1) =
      ∑ b, M (labelIndex b) (labelIndex a) • Pi.single (labelIndex b) (1 : R) := by
    ext i
    fin_cases i <;> simp [labelIndex]
  have h2 (a : Bool) : (-M.toLin'.dualMap) (LinearMap.proj (labelIndex !a)) =
      ∑ b, (-M (labelIndex !a) (labelIndex !b)) •
        (LinearMap.proj (labelIndex !b) : Module.Dual R (Fin 2 → R)) := by
    ext i
    fin_cases i <;> simp [labelIndex]
  rw [sum_circle A s _ fun C hC => by simp [hC], labelVector, smoothingAction,
    TensorProduct.map_tmul, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
    onFactors_tprod h1, onFactors_tprod h2]
  simp only [LinearMap.id_apply, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  refine congrArg₂ _ (Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_)
    (Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun b _ => ?_)
  · have h3 (D : SignedCircle A s (-1)) : Function.update l C b D = l D :=
      Function.update_of_ne (fun h : D.1 = C.1 => by simpa [← h, D.2.2] using C.2.2) ..
    have h4 (D : TrivialCircle A s) : Function.update l C b D = l D :=
      Function.update_of_ne (fun h : D.1 = C.1 => D.2 (h ▸ C.2.1)) ..
    simp only [labelVector, hl, h3, h4, if_pos C.2.1, circleEntry, if_pos C.2.2]
    rfl
  · have h3 (D : SignedCircle A s 1) : Function.update l C b D = l D :=
      Function.update_of_ne (fun h : D.1 = C.1 => by simpa [← h, D.2.2] using C.2.2) ..
    have h4 (D : TrivialCircle A s) : Function.update l C b D = l D :=
      Function.update_of_ne (fun h : D.1 = C.1 => D.2 (h ▸ C.2.1)) ..
    simp only [labelVector, hl, h3, h4, if_pos C.2.1, circleEntry, C.2.2]
    rfl

/-- The image of a generator under the operator of a matrix. -/
theorem evenOperator_single (M : Matrix (Fin 2) (Fin 2) R) (x : EnhancedState A.toPD) :
    evenOperator R A M (Pi.single x 1) = ∑ C, ∑ b : Bool,
      (if A.IsEssential x.state C then circleEntry R (A.circleSign x.state C) b (x.label C) M
        else 0) • Pi.single ⟨x.state, Function.update x.label C b⟩ 1 := by
  funext y
  change Matrix.vecMul (Pi.single x 1) (evenMatrix R A M) y = _
  rw [Matrix.single_one_vecMul]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ← ite_and, and_comm]
  rfl

/-- The chains of an annular diagram are the direct sum, over its smoothings, of the tensor products
of the representations of the circles: a generator is the tensor product of the basis vectors
named by its labels, and `evenOperator` is the action on the tensor products. -/
theorem exists_equiv_evenOperator :
    ∃ Ψ : (EnhancedState A.toPD → R) ≃ₗ[R] ∀ s, SmoothingSpace R A s,
      (∀ x, Ψ (Pi.single x 1) = Pi.single x.state (labelVector R A x.state x.label)) ∧
        ∀ M v s, Ψ (evenOperator R A M v) s = smoothingAction R A s M (Ψ v s) := by
  choose b hb using exists_basis_labelVector R A
  let Ψ : (EnhancedState A.toPD → R) ≃ₗ[R] ∀ s, SmoothingSpace R A s :=
    LinearEquiv.funCongrLeft R R (EnhancedState.equivSigma A.toPD).symm ≪≫ₗ
      LinearEquiv.piCurry R (fun _ _ => R) ≪≫ₗ LinearEquiv.piCongrRight fun s => (b s).equivFun.symm
  have h0 (v s) : Ψ v s = ∑ l, v ⟨s, l⟩ • labelVector R A s l := by
    simp only [← hb]
    exact (b s).equivFun_symm_apply _
  have h1 (x) : Ψ (Pi.single x 1) = Pi.single x.state (labelVector R A x.state x.label) := by
    obtain ⟨s, l⟩ := x
    funext s'
    rw [h0]
    obtain rfl | hs := eq_or_ne s' s
    · rw [Finset.sum_eq_single l (fun l' _ hl => ?_) (by simp)]
      · simp
      · simp [hl]
    · simp [hs]
  refine ⟨Ψ, h1, fun M v s => ?_⟩
  suffices h : Ψ.toLinearMap ∘ₗ evenOperator R A M =
      LinearMap.piMap (fun s => smoothingAction R A s M) ∘ₗ Ψ.toLinearMap from
    congrFun (LinearMap.congr_fun h v) s
  refine (Pi.basisFun R _).ext fun x => ?_
  have h2 : LinearMap.piMap (fun s => smoothingAction R A s M)
      (Pi.single x.state (labelVector R A x.state x.label)) =
      Pi.single x.state (smoothingAction R A x.state M (labelVector R A x.state x.label)) :=
    funext fun s => Pi.apply_single (fun s => smoothingAction R A s M) (fun _ => map_zero _) ..
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h1, h2,
    evenOperator_single, smoothingAction_labelVector]
  simp only [← LinearMap.single_apply (R := R) (φ := SmoothingSpace R A), map_sum, map_smul, h1]

/-- The elements `a ⊗ 1` of `sl₂(∧)` act on the chains as `a` acts on the tensor products of the
representations of the circles. -/
theorem exists_equiv_currentOperator :
    ∃ Ψ : (EnhancedState A.toPD → ℂ) ≃ₗ[ℂ] ∀ s, SmoothingSpace ℂ A s,
      (∀ x, Ψ (Pi.single x 1) = Pi.single x.state (labelVector ℂ A x.state x.label)) ∧
        ∀ a v s, Ψ (currentOperator A (a, 0) v) s = smoothingAction ℂ A s a.1 (Ψ v s) := by
  obtain ⟨Ψ, h, h'⟩ := exists_equiv_evenOperator ℂ A
  refine ⟨Ψ, h, fun a v s => ?_⟩
  rw [← h']
  simp [currentOperator, slMatrix]

end Checks.AnnularTensor
