/-
The adjoint representation of an affine algebraic group as a comodule on its Lie algebra.
-/
import Canon.Comodule.Basic
import Canon.RingTheory.HopfAlgebra.Points
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Group

/-!
# The adjoint representation

For an affine algebraic group `G = Spec H` over a field `k` the adjoint representation is a
comodule structure on the Lie algebra `HopfAlgebra.PointDerivation k H`. The coaction of a
tangent vector `ξ` is the element of `Lie G ⊗ H` whose value at a function `f` is
`g ↦ ξ (x ↦ f (g x g⁻¹))`.

## Main definitions

* `FDComod.restrict`: restriction of representations along a homomorphism.
* `HopfAlgebra.adjointComodule`: the adjoint representation.

## Main results

* `HopfAlgebra.evalTensor_adjointCoact`: the values of the coaction, which determine it.
-/

noncomputable section

open TensorProduct WithConv Coalgebra

universe u v

namespace FDComod

variable {k : Type u} [Field k] {A B : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]
  [AddCommMonoid B] [Module k B] [Coalgebra k B]

/-- The restriction of a representation `M` along a homomorphism, given on functions by a map
`φ : A → B` of coalgebras: the same space with the coaction `(id ⊗ φ) ∘ coact`.  Only
finite-dimensional representations are restricted here, the standard notion restricts any.

See more: standard textbooks
Convention: restriction is a functor, given here on objects; on maps it is the identity, since a linear map that commutes with the coactions over `A` commutes with the restricted ones. -/
def restrict (φ : A →ₗc[k] B) (M : FDComod k A) : FDComod k B where
  carrier := M
  coact := φ.toLinearMap.lTensor M ∘ₗ M.coact
  coassoc := by
    ext v
    have h1 : ∀ z : M ⊗[k] A,
        TensorProduct.assoc k M B B
            ((φ.toLinearMap.lTensor M ∘ₗ M.coact).rTensor B (φ.toLinearMap.lTensor M z)) =
          (TensorProduct.map φ.toLinearMap φ.toLinearMap).lTensor M
            (TensorProduct.assoc k M A A (M.coact.rTensor A z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x a =>
        simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply]
        induction M.coact x using TensorProduct.induction_on with
        | zero => simp
        | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
        | tmul y b => simp
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h1, M.coassoc_apply, ← LinearMap.lTensor_comp_apply, φ.map_comp_comul,
      LinearMap.lTensor_comp_apply]
  counit := by
    ext v
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.lTensor_comp_apply, φ.counit_comp]
    exact M.counit_apply v

theorem restrict_coact (φ : A →ₗc[k] B) (M : FDComod k A) :
    (M.restrict φ).coact = φ.toLinearMap.lTensor M ∘ₗ M.coact :=
  rfl

end FDComod

namespace HopfAlgebra

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The function `f ↦ f (g x g⁻¹)` of two points: the first tensor factor is that of `x`, the
second that of `g`. -/
def conjugationAlgHom : H →ₐ[k] H ⊗[k] H :=
  WithConv.ofConv (Points.ofAlgHom k H Algebra.TensorProduct.includeRight *
    Points.ofAlgHom k H Algebra.TensorProduct.includeLeft *
      (Points.ofAlgHom k H Algebra.TensorProduct.includeRight)⁻¹).val

variable {k H}

theorem Points.val_ofAlgHom {R : Type*} [CommRing R] [Algebra k R] (f : H →ₐ[k] R) :
    (Points.ofAlgHom k H f).val = toConv f := by
  show toConv (f.comp (AlgHom.id k H)) = toConv f
  rw [AlgHom.comp_id]

theorem Points.val_injective {R : Type*} [CommRing R] [Algebra k R] {g g' : Points k H R}
    (h : g.val.ofConv = g'.val.ofConv) : g = g' :=
  Units.ext (ofConv_injective h)

theorem Points.val_pointsMap {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (g : Points k H R) :
    (pointsMap k H φ g).val.ofConv = φ.comp g.val.ofConv :=
  rfl

theorem Points.pointsMap_ofAlgHom' {R S : Type*} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (f : H →ₐ[k] R) :
    pointsMap k H φ (Points.ofAlgHom k H f) = Points.ofAlgHom k H (φ.comp f) :=
  Points.val_injective (by simp [Points.val_pointsMap, Points.val_ofAlgHom])

theorem Points.ofAlgHom_comp_comul {R : Type*} [CommRing R] [Algebra k R]
    (φ : H ⊗[k] H →ₐ[k] R) :
    Points.ofAlgHom k H (φ.comp (Bialgebra.comulAlgHom k H)) =
      Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeLeft) *
        Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeRight) := by
  refine Points.val_injective (AlgHom.ext fun a => ?_)
  simp only [Units.val_mul, Points.val_ofAlgHom, AlgHom.convMul_apply, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply]
  induction comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp only [Algebra.TensorProduct.lift_tmul, TensorProduct.map_tmul, AlgHom.comp_apply,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      AlgHom.toLinearMap_apply, LinearMap.mul'_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- A point of `G` applied to conjugation. -/
theorem comp_conjugationAlgHom {R : Type*} [CommRing R] [Algebra k R] (φ : H ⊗[k] H →ₐ[k] R) :
    Points.ofAlgHom k H (φ.comp (conjugationAlgHom k H)) =
      Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeRight) *
        Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeLeft) *
          (Points.ofAlgHom k H (φ.comp Algebra.TensorProduct.includeRight))⁻¹ := by
  rw [← Points.pointsMap_ofAlgHom', ← Points.pointsMap_ofAlgHom', ← Points.pointsMap_ofAlgHom',
    ← map_inv, ← map_mul, ← map_mul]
  congr 1
  exact Points.val_injective (by rw [Points.val_ofAlgHom]; rfl)

/-- Conjugation by a point, restricted to the unit, is the counit. -/
theorem counitLeft_conjugationAlgHom (f : H) :
    Algebra.TensorProduct.lid k H
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
        (conjugationAlgHom k H f)) = algebraMap k H (counit f) := by
  let φ : H ⊗[k] H →ₐ[k] H := (Algebra.TensorProduct.lid k H).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H))
  have hl : φ.comp Algebra.TensorProduct.includeLeft =
      (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H) :=
    AlgHom.ext fun a => by simp [φ, Algebra.algebraMap_eq_smul_one]
  have h1 : Points.ofAlgHom k H ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) = 1 :=
    Points.val_injective (by rw [Points.val_ofAlgHom]; rfl)
  have h : Points.ofAlgHom k H (φ.comp (conjugationAlgHom k H)) = 1 := by
    rw [comp_conjugationAlgHom, hl, h1, mul_one, mul_inv_cancel]
  have := congrArg (fun g : Points k H H => g.val.ofConv f) h
  simpa [φ, Points.val_ofAlgHom] using this

section Eval

variable (k H) (A : Type*) [AddCommGroup A] [Module k A]

/-- An element `∑ ξᵢ ⊗ aᵢ` of `Lie G ⊗ A` as the linear map `f ↦ ∑ ξᵢ(f) aᵢ`. -/
def evalTensor : PointDerivation k H ⊗[k] A →ₗ[k] H →ₗ[k] A :=
  TensorProduct.lift
    (LinearMap.mk₂ k (fun ξ a => (PointDerivation.toForm k H ξ).smulRight a)
      (fun ξ η a => by ext; simp [add_smul]) (fun c ξ a => by ext; simp [mul_smul])
      (fun ξ a b => by ext; simp) (fun c ξ a => by ext; simp [smul_comm c]))

variable {k H A}

@[simp]
theorem evalTensor_tmul (ξ : PointDerivation k H) (a : A) (f : H) :
    evalTensor k H A (ξ ⊗ₜ a) f = PointDerivation.toForm k H ξ f • a :=
  rfl

/-- An element of `Lie G ⊗ A` is determined by its values. -/
theorem evalTensor_injective : Function.Injective (evalTensor k H A) := by
  classical
  let b := Module.Basis.ofVectorSpace k A
  refine (injective_iff_map_eq_zero _).mpr fun z hz => ?_
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  rw [map_zero]
  ext i : 1
  refine PointDerivation.ext fun f => ?_
  have key : ∀ z : PointDerivation k H ⊗[k] A, b.repr (evalTensor k H A z f) i =
      PointDerivation.toForm k H (TensorProduct.equivFinsuppOfBasisRight b z i) f := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul ξ a =>
      simp [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, mul_comm]
  rw [← key, hz]
  simp

end Eval

/-- The values `f ↦ (g ↦ ξ (x ↦ f (g x g⁻¹)))` of the coaction on `ξ`. -/
def conjugatedForm : PointDerivation k H →ₗ[k] H →ₗ[k] H where
  toFun ξ := (TensorProduct.lid k H).toLinearMap ∘ₗ
    (PointDerivation.toForm k H ξ).rTensor H ∘ₗ (conjugationAlgHom k H).toLinearMap
  map_add' ξ η := by ext f; simp [LinearMap.rTensor_add]
  map_smul' c ξ := by ext f; simp [LinearMap.rTensor_smul]

theorem conjugatedForm_apply (ξ : PointDerivation k H) (f : H) :
    conjugatedForm ξ f = TensorProduct.lid k H
      ((PointDerivation.toForm k H ξ).rTensor H (conjugationAlgHom k H f)) :=
  rfl

theorem conjugatedForm_mul (ξ : PointDerivation k H) (a b : H) :
    conjugatedForm ξ (a * b) =
      algebraMap k H (counit a) * conjugatedForm ξ b +
        conjugatedForm ξ a * algebraMap k H (counit b) := by
  have key : ∀ z w : H ⊗[k] H,
      TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H (z * w)) =
        Algebra.TensorProduct.lid k H
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) z) *
            TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H w) +
          TensorProduct.lid k H ((PointDerivation.toForm k H ξ).rTensor H z) *
            Algebra.TensorProduct.lid k H
              (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) w) := by
    intro z w
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
    | tmul x₁ x₂ =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; abel
      | tmul y₁ y₂ =>
        simp [PointDerivation.toForm_mul, add_smul, mul_smul, smul_comm (counit (R := k) y₁),
          smul_comm (PointDerivation.toForm k H ξ y₁)]
  rw [conjugatedForm_apply, conjugatedForm_apply, conjugatedForm_apply, map_mul, key,
    counitLeft_conjugationAlgHom, counitLeft_conjugationAlgHom]

theorem conjugatedForm_one (ξ : PointDerivation k H) : conjugatedForm ξ 1 = 0 := by
  simpa [Bialgebra.counit_one] using conjugatedForm_mul ξ 1 1

section Finite

variable [Algebra.FiniteType k H]

/-- A linear form that satisfies the Leibniz rule with values in `H` and vanishes where every
point derivation vanishes is determined by finitely many values. -/
theorem eq_zero_of_forall_toForm_eq_zero {D : H →ₗ[k] H}
    (hD : ∀ a b, D (a * b) = algebraMap k H (counit a) * D b + D a * algebraMap k H (counit b))
    {m : H} (hm0 : counit (R := k) m = 0) (hm : ∀ ξ, PointDerivation.toForm k H ξ m = 0) :
    D m = 0 := by
  let S : Submodule k H := Submodule.span k
    (insert 1 (Set.range fun p : H × H =>
      (p.1 - algebraMap k H (counit p.1)) * (p.2 - algebraMap k H (counit p.2))))
  have hmS : m ∈ S := by
    by_contra h
    obtain ⟨l, hlm, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
    have hl : ∀ y ∈ S, l y = 0 := fun y hy =>
      (Submodule.mem_bot k).mp (hlS ▸ Submodule.mem_map_of_mem hy)
    have h1 : l 1 = 0 := hl 1 (Submodule.subset_span (Set.mem_insert _ _))
    have hleib : ∀ a b, l (a * b) = counit a * l b + l a * counit b := by
      intro a b
      have h2 := hl _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(a, b), rfl⟩))
      simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, map_sub, smul_mul_assoc,
        mul_smul_comm, one_mul, mul_one, map_smul, smul_eq_mul, h1] at h2
      linear_combination h2
    exact hlm (by simpa using hm (PointDerivation.mk l hleib))
  have hD1 : D 1 = 0 := by simpa [Bialgebra.counit_one] using hD 1 1
  have hsub : S ≤ LinearMap.ker D := by
    refine Submodule.span_le.mpr ?_
    rintro y (rfl | ⟨p, rfl⟩)
    · exact hD1
    · simp [hD, map_sub, Bialgebra.counit_algebraMap]
  exact hsub hmS

theorem exists_dual_elements {ι : Type u} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (PointDerivation k H)) :
    ∃ a : ι → H, ∀ i j, PointDerivation.toForm k H (b i) (a j) = if i = j then 1 else 0 := by
  let ev : H →ₗ[k] ι → k := LinearMap.pi fun i => PointDerivation.toForm k H (b i)
  have hev : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr h)
    obtain ⟨l, hly, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    have hl : ∀ f : H, l (ev f) = 0 := fun f =>
      (Submodule.mem_bot k).mp (hlS ▸ Submodule.mem_map_of_mem ⟨f, rfl⟩)
    have hsum : ∀ v, l v = ∑ i, v i • l (Pi.single i 1) := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
      simp only [map_smul]
    have hz : ∑ i, l (Pi.single i 1) • b i = 0 := PointDerivation.ext fun f => by
      have := hl f
      rw [hsum] at this
      simpa [ev, map_sum, mul_comm] using this
    have hc := Fintype.linearIndependent_iff.mp b.linearIndependent _ hz
    exact hly (by rw [hsum]; simp [hc])
  choose a ha using fun j => hev (Pi.single j 1)
  refine ⟨a, fun i j => ?_⟩
  simpa [ev, Pi.single_apply] using congrFun (ha j) i

variable (k H)

/-- The adjoint coaction on `Lie G`, written in a basis; it is characterised by its values,
`HopfAlgebra.evalTensor_adjointCoact`, so the basis does not matter. -/
def adjointCoact : PointDerivation k H →ₗ[k] PointDerivation k H ⊗[k] H :=
  haveI := Classical.decEq (Module.Free.ChooseBasisIndex k (PointDerivation k H))
  ∑ i, (TensorProduct.mk k _ H (Module.Free.chooseBasis k (PointDerivation k H) i)) ∘ₗ
    (conjugatedForm (k := k) (H := H)).flip
      ((exists_dual_elements (Module.Free.chooseBasis k (PointDerivation k H))).choose i)

variable {k H}

/-- The value of `coact ξ` at a function `f` is `g ↦ ξ (x ↦ f (g x g⁻¹))`. -/
theorem evalTensor_adjointCoact (ξ : PointDerivation k H) :
    evalTensor k H H (adjointCoact k H ξ) = conjugatedForm ξ := by
  classical
  let b := Module.Free.chooseBasis k (PointDerivation k H)
  have ha := (exists_dual_elements b).choose_spec
  set a := (exists_dual_elements b).choose
  refine LinearMap.ext fun f => ?_
  let m := f - algebraMap k H (counit f) -
    ∑ i, PointDerivation.toForm k H (b i) f • (a i - algebraMap k H (counit (a i)))
  have hm0 : counit (R := k) m = 0 := by simp [m, Bialgebra.counit_algebraMap]
  have hm : ∀ η, PointDerivation.toForm k H η m = 0 := by
    have hb : ∀ j, PointDerivation.toForm k H (b j) m = 0 := fun j => by
      simp [m, Algebra.algebraMap_eq_smul_one, PointDerivation.toForm_one, ha]
    intro η
    have : LinearMap.applyₗ m ∘ₗ PointDerivation.toForm k H = 0 := b.ext hb
    exact LinearMap.congr_fun this η
  have h0 := eq_zero_of_forall_toForm_eq_zero (conjugatedForm_mul ξ) hm0 hm
  simp only [m, Algebra.algebraMap_eq_smul_one, map_sub, map_smul, map_sum,
    conjugatedForm_one, smul_zero, sub_zero] at h0
  rw [sub_eq_zero.mp h0]
  simp [adjointCoact, b, a]

variable (k H)

/-- Coacting twice agrees with coacting once and comultiplying. -/
theorem adjointCoact_coassoc :
    (TensorProduct.assoc k (PointDerivation k H) H H).toLinearMap ∘ₗ
        (adjointCoact k H).rTensor H ∘ₗ adjointCoact k H =
      (comul (R := k) (A := H)).lTensor (PointDerivation k H) ∘ₗ adjointCoact k H := by
  refine LinearMap.ext fun ξ => evalTensor_injective (LinearMap.ext fun f => ?_)
  let Ψ : H ⊗[k] (H ⊗[k] H) →ₗ[k] H ⊗[k] H :=
    (TensorProduct.lid k (H ⊗[k] H)).toLinearMap ∘ₗ
      (PointDerivation.toForm k H ξ).rTensor (H ⊗[k] H)
  let c := conjugationAlgHom k H
  let τ : H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    ((Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) c)).comp
        ((Algebra.TensorProduct.comm k H H).toAlgHom.comp c)
  let τ' : H →ₐ[k] H ⊗[k] (H ⊗[k] H) :=
    (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H)).comp c
  have hrhs : evalTensor k H _ ((comul (R := k) (A := H)).lTensor _ (adjointCoact k H ξ)) f =
      Ψ (τ' f) := by
    have : ∀ z, evalTensor k H _ ((comul (R := k) (A := H)).lTensor (PointDerivation k H) z) f =
        comul (R := k) (evalTensor k H H z f) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | tmul η a => simp
    rw [this, evalTensor_adjointCoact, conjugatedForm_apply]
    simp only [τ', AlgHom.comp_apply, c]
    induction conjugationAlgHom k H f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [Ψ]
  have hlhs : evalTensor k H _ (TensorProduct.assoc k (PointDerivation k H) H H
      ((adjointCoact k H).rTensor H (adjointCoact k H ξ))) f = Ψ (τ f) := by
    have : ∀ z, evalTensor k H _ (TensorProduct.assoc k (PointDerivation k H) H H
        ((adjointCoact k H).rTensor H z)) f =
          (evalTensor k H H z).lTensor H (TensorProduct.comm k H H (c f)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, hx, hy, LinearMap.lTensor_add]
      | tmul η a =>
        rw [LinearMap.rTensor_tmul]
        have h2 : ∀ y, evalTensor k H _ (TensorProduct.assoc k (PointDerivation k H) H H
            (y ⊗ₜ[k] a)) f = evalTensor k H H y f ⊗ₜ[k] a := by
          intro y
          induction y using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, LinearMap.add_apply,
              hx, hy]
          | tmul θ b => simp [TensorProduct.smul_tmul']
        rw [h2, evalTensor_adjointCoact, conjugatedForm_apply]
        induction c f using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul x y => simp [TensorProduct.smul_tmul]
    rw [this, evalTensor_adjointCoact]
    simp only [τ, AlgHom.comp_apply, c]
    induction conjugationAlgHom k H f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      simp only [AlgEquiv.coe_toAlgHom, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        conjugatedForm_apply]
      induction conjugationAlgHom k H x using TensorProduct.induction_on with
      | zero => simp
      | add u w hu hw => simp only [map_add, TensorProduct.tmul_add, hu, hw]
      | tmul u w => simp [Ψ, TensorProduct.smul_tmul']
  have key : τ = τ' := by
    let R := H ⊗[k] (H ⊗[k] H)
    let e₁ : H →ₐ[k] R := Algebra.TensorProduct.includeLeft
    let e₂ : H →ₐ[k] R :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft
    let e₃ : H →ₐ[k] R :=
      Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight
    let p : (H →ₐ[k] R) → Points k H R := Points.ofAlgHom k H
    have hτ' : p τ' = (p e₂ * p e₃) * p e₁ * (p e₂ * p e₃)⁻¹ := by
      have hl : (Algebra.TensorProduct.map (AlgHom.id k H)
          (Bialgebra.comulAlgHom k H)).comp Algebra.TensorProduct.includeLeft = e₁ :=
        AlgHom.ext fun x => by
          simp [e₁, R, Algebra.TensorProduct.one_def]
      have hr : (Algebra.TensorProduct.map (AlgHom.id k H)
          (Bialgebra.comulAlgHom k H)).comp Algebra.TensorProduct.includeRight =
            Algebra.TensorProduct.includeRight.comp (Bialgebra.comulAlgHom k H) :=
        AlgHom.ext fun x => by simp
      show p (AlgHom.comp _ _) = _
      simp only [p]
      rw [comp_conjugationAlgHom, hl, hr, Points.ofAlgHom_comp_comul]
    have hτ : p τ = p e₂ * (p e₃ * p e₁ * (p e₃)⁻¹) * (p e₂)⁻¹ := by
      let ω := (Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) c)
      let σ := ω.comp (Algebra.TensorProduct.comm k H H).toAlgHom
      have hr : σ.comp Algebra.TensorProduct.includeRight = e₂ :=
        AlgHom.ext fun x => by
          simp [σ, ω, e₂, R, c, map_one, Algebra.TensorProduct.one_def]
      have hl : σ.comp Algebra.TensorProduct.includeLeft =
          ((Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp
            Algebra.TensorProduct.includeRight).comp c :=
        AlgHom.ext fun x => by simp [σ, ω]
      have hll : ((Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp
          Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeLeft = e₁ :=
        AlgHom.ext fun x => by simp [e₁, R, Algebra.TensorProduct.one_def]
      have hlr : ((Algebra.TensorProduct.leftComm k H H H).toAlgHom.comp
          Algebra.TensorProduct.includeRight).comp Algebra.TensorProduct.includeRight = e₃ :=
        AlgHom.ext fun x => by simp [e₃, R]
      have : τ = σ.comp c := AlgHom.ext fun x => rfl
      rw [this]
      simp only [p]
      rw [comp_conjugationAlgHom, hr, hl, comp_conjugationAlgHom, hll, hlr]
    have := hτ.trans (Eq.trans (by group) hτ'.symm)
    simpa [p, Points.val_ofAlgHom] using congrArg (fun g : Points k H R => g.val.ofConv) this
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact hlhs.trans ((congrArg Ψ (DFunLike.congr_fun key f)).trans hrhs.symm)

/-- The counit gives back the tangent vector. -/
theorem adjointCoact_counit :
    (counit (R := k) (A := H)).lTensor (PointDerivation k H) ∘ₗ adjointCoact k H =
      (TensorProduct.mk k (PointDerivation k H) k).flip 1 := by
  refine LinearMap.ext fun ξ => evalTensor_injective (LinearMap.ext fun f => ?_)
  have h : evalTensor k H k ((counit (R := k) (A := H)).lTensor _ (adjointCoact k H ξ)) f =
      counit (R := k) (evalTensor k H H (adjointCoact k H ξ) f) := by
    induction adjointCoact k H ξ using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul η a => simp
  show evalTensor k H k ((counit (R := k) (A := H)).lTensor _ (adjointCoact k H ξ)) f = _
  rw [h, evalTensor_adjointCoact, conjugatedForm_apply]
  let φ : H ⊗[k] H →ₐ[k] H :=
    (Algebra.TensorProduct.rid k k H).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H))
  have hφ : φ.comp (conjugationAlgHom k H) = AlgHom.id k H := by
    have hr : φ.comp Algebra.TensorProduct.includeRight =
        (Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H) :=
      AlgHom.ext fun a => by simp [φ, Algebra.algebraMap_eq_smul_one]
    have hl : φ.comp Algebra.TensorProduct.includeLeft = AlgHom.id k H :=
      AlgHom.ext fun a => by simp [φ]
    have h1 : Points.ofAlgHom k H ((Algebra.ofId k H).comp (Bialgebra.counitAlgHom k H)) = 1 :=
      Points.val_injective (by rw [Points.val_ofAlgHom]; rfl)
    have := comp_conjugationAlgHom φ
    rw [hr, hl, h1] at this
    simpa [Points.val_ofAlgHom] using congrArg (fun g : Points k H H => g.val.ofConv) this
  have hgen : ∀ z : H ⊗[k] H,
      counit (R := k) (TensorProduct.lid k H
        ((PointDerivation.toForm k H ξ).rTensor H z)) =
        PointDerivation.toForm k H ξ (φ z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [φ, mul_comm]
  rw [hgen, show φ (conjugationAlgHom k H f) = f from DFunLike.congr_fun hφ f]
  simp

/-- The adjoint representation of the affine algebraic group `G = Spec H` on its Lie algebra:
the right comodule whose coaction sends a tangent vector `ξ` to the element of `Lie G ⊗ H` with
value `g ↦ ξ (x ↦ f (g x g⁻¹))` at a function `f`. Thus a point `g` acts by
`PointDerivation.adjoint g`.

See more: standard textbooks
Convention: representations are right comodules, so that the points act on the left. -/
def adjointComodule : FDComod k H where
  carrier := PointDerivation k H
  coact := adjointCoact k H
  coassoc := adjointCoact_coassoc k H
  counit := adjointCoact_counit k H

end Finite

end HopfAlgebra
