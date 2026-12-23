/-
The flow of an exponentially entire derivation on the extension to holomorphic functions.
-/
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow.Points
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Exponentials of derivations on the extension to holomorphic functions

Let `A` be a finitely generated commutative `ℂ`-algebra, `U` an `A`-algebra with a finite basis
and `D` a derivation of `U` over `ℂ` restricting to a derivation `δ` of `A`.  If `U` is generated
by exponentially entire elements, the exponentials `σ t` of `t D` are a one-parameter group of
automorphisms of `Ô(A) ⊗[A] U`, composing the holomorphic functions with the flow of `δ` on the
points, and `σ t x` is the sum of the series `t ^ n D ^ n x / n!` for every `x`
(`ExponentialFlow.exists_exponentialFlow`).
-/

noncomputable section

open Algebra Filter Finset Nat Topology TensorProduct
open Algebra.HolomorphicExtension (SeriesSumsTo)

namespace ExponentialFlow

variable {A : Type*} [CommRing A] [Algebra ℂ A] {ι : Type*} [Fintype ι] {a : ι → A}
  {U : Type*} [Ring U] [Algebra A U] [Algebra ℂ U]
  {J : Type*} [Fintype J] (b : Module.Basis J A U)

/-- The basis of the extension given by a basis of `U`. -/
def holomorphicBasis :
    Module.Basis J (holomorphicFunctions A) (HolomorphicExtension A U) :=
  Algebra.TensorProduct.basis (holomorphicFunctions A) b

variable {b}

omit [Algebra ℂ U] [Fintype J] in
/-- The coordinates of a pure tensor. -/
theorem holomorphicBasis_repr_tmul (f : holomorphicFunctions A) (u : U) (j : J) :
    (holomorphicBasis b).repr (f ⊗ₜ u) j = f * algebraMap A _ (b.repr u j) := by
  simp [holomorphicBasis]

variable {D : U →ₗ[ℂ] U} {δ : A →ₗ[ℂ] A} (ha : adjoin ℂ (Set.range a) = ⊤)
  (hD : ∀ x y, D (x * y) = D x * y + x * D y)
  (hDδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f))
  (hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g)
  (hA : ∀ g, IsExpEntire a (Module.Basis.singleton Unit A) δ g)
  (hU : ∀ x, IsExpEntire a b D x)

/-! ### The exponential -/

/-- Composition of holomorphic functions with the flow. -/
def compFlow (z : ℂ) : holomorphicFunctions A →ₐ[ℂ] holomorphicFunctions A where
  toFun f := ⟨fun χ => f.1 (flowPoint hδ hA z χ), comp_flowPoint_mem ha hδ hA f.2 z⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The exponential of `z D` on an element of `U`. -/
def flowElem (z : ℂ) (u : U) : HolomorphicExtension A U :=
  ∑ j, (⟨flowCoord b D z u j, (hU u).flowCoord_mem z j⟩ : holomorphicFunctions A) •
    holomorphicBasis b j

/-- The coordinates of the exponential. -/
theorem repr_flowElem (z : ℂ) (u : U) (j : J) :
    (holomorphicBasis b).repr (flowElem hU z u) j =
      ⟨flowCoord b D z u j, (hU u).flowCoord_mem z j⟩ := by
  rw [flowElem, Module.Basis.repr_sum_self]

include hD hDδ in
/-- The exponential is semilinear. -/
theorem flowElem_smul (z : ℂ) (g : A) (u : U) :
    flowElem hU z (g • u) =
      compFlow ha hδ hA z (algebraMap A _ g) • flowElem hU z u := by
  refine (holomorphicBasis b).ext_elem fun j => ?_
  rw [map_smul, Finsupp.smul_apply, repr_flowElem, repr_flowElem, smul_eq_mul]
  exact Subtype.ext <| funext fun χ => flowCoord_smul hD hDδ (hA g) (hU u) (hU _) z j χ

/-- The exponential of `z D` as an additive map of the extension. -/
def flowMap (z : ℂ) : HolomorphicExtension A U →+ HolomorphicExtension A U :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun u => compFlow ha hδ hA z f • flowElem hU z u)
      fun u v => by
        rw [← smul_add]
        congr 1
        refine (holomorphicBasis b).ext_elem fun j => ?_
        simp only [map_add, Finsupp.add_apply, repr_flowElem]
        exact Subtype.ext <| funext fun χ => flowCoord_map_add (hU u) (hU v) z j χ)
      fun f g => AddMonoidHom.ext fun u => by simp [add_smul])
    fun g f u => by
      simp only [AddMonoidHom.mk'_apply, flowElem_smul ha hD hDδ hδ hA hU, smul_smul,
        Algebra.smul_def g f, map_mul, mul_comm]

/-- The exponential on pure tensors. -/
theorem flowMap_tmul (z : ℂ) (f : holomorphicFunctions A) (u : U) :
    flowMap ha hD hDδ hδ hA hU z (f ⊗ₜ u) = compFlow ha hδ hA z f • flowElem hU z u := rfl

/-- The exponential is semilinear over the holomorphic functions. -/
theorem flowMap_smul (z : ℂ) (g : holomorphicFunctions A) (x : HolomorphicExtension A U) :
    flowMap ha hD hDδ hδ hA hU z (g • x) =
      compFlow ha hδ hA z g • flowMap ha hD hDδ hδ hA hU z x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => rw [smul_tmul', flowMap_tmul, flowMap_tmul, smul_eq_mul, map_mul, mul_smul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

include hD in
/-- The exponential of one is one. -/
theorem flowElem_one (z : ℂ) : flowElem hU z (1 : U) = 1 := by
  refine (holomorphicBasis b).ext_elem fun j => ?_
  rw [repr_flowElem, Algebra.TensorProduct.one_def, holomorphicBasis_repr_tmul, one_mul]
  exact Subtype.ext <| funext fun χ => flowCoord_of_map_eq_zero (by simpa using hD 1 1) z j χ

/-- The exponential as a sum of pure tensors. -/
theorem flowElem_eq_sum_tmul (z : ℂ) (u : U) :
    flowElem hU z u = ∑ p, (⟨flowCoord b D z u p, (hU u).flowCoord_mem z p⟩ :
      holomorphicFunctions A) ⊗ₜ[A] b p :=
  sum_congr rfl fun p _ => Algebra.TensorProduct.basis_repr_symm_apply' b _ p

include hD in
/-- The exponential is multiplicative on `U`. -/
theorem flowElem_mul (z : ℂ) (u v : U) :
    flowElem hU z (u * v) = flowElem hU z u * flowElem hU z v := by
  refine (holomorphicBasis b).ext_elem fun j => ?_
  rw [repr_flowElem hU z (u * v) j, flowElem_eq_sum_tmul hU z u, flowElem_eq_sum_tmul hU z v,
    sum_mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
    holomorphicBasis_repr_tmul]
  refine Subtype.ext <| funext fun χ => ?_
  let ev : holomorphicFunctions A →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ => ℂ) χ).comp (Subalgebra.val _)
  show flowCoord b D z (u * v) j χ = ev _
  rw [map_sum]
  refine (flowCoord_mul hD (hU u) (hU v) z j χ).trans (sum_congr rfl fun p _ => ?_)
  rw [map_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [map_mul ev, map_mul ev]
  rfl

/-- The exponential of `z D` as an algebra endomorphism of the extension. -/
def flowHom (z : ℂ) : HolomorphicExtension A U →ₐ[ℂ] HolomorphicExtension A U where
  toFun := flowMap ha hD hDδ hδ hA hU z
  map_one' := by
    rw [Algebra.TensorProduct.one_def, flowMap_tmul, map_one, one_smul, flowElem_one hD hU,
      Algebra.TensorProduct.one_def]
  map_mul' x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul g v =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, flowMap_tmul, flowMap_tmul, flowMap_tmul,
          map_mul, flowElem_mul hD hU, smul_mul_smul_comm]
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.TensorProduct.algebraMap_apply, flowMap_tmul, AlgHom.commutes,
      flowElem_one hD hU, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]

/-- The exponential on pure tensors. -/
theorem flowHom_tmul (z : ℂ) (f : holomorphicFunctions A) (u : U) :
    flowHom ha hD hDδ hδ hA hU z (f ⊗ₜ u) = compFlow ha hδ hA z f • flowElem hU z u := rfl

/-- On holomorphic functions the exponential is composition with the flow. -/
theorem flowHom_algebraMap (z : ℂ) (f : holomorphicFunctions A) :
    flowHom ha hD hDδ hδ hA hU z (algebraMap _ _ f) = algebraMap _ _ (compFlow ha hδ hA z f) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    flowHom_tmul, flowElem_one hD hU, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul,
    mul_one]
  rfl

/-- The exponential at zero is the identity. -/
theorem flowHom_zero (x : HolomorphicExtension A U) : flowHom ha hD hDδ hδ hA hU 0 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul f u =>
    refine (holomorphicBasis b).ext_elem fun j => ?_
    rw [flowHom_tmul, map_smul, Finsupp.smul_apply, repr_flowElem, holomorphicBasis_repr_tmul]
    refine Subtype.ext <| funext fun χ => ?_
    show f.1 (flowPoint hδ hA 0 χ) * flowCoord b D 0 u j χ = f.1 χ * χ (b.repr u j)
    rw [flowPoint_zero, flowCoord_zero]
  | add x y hx hy => rw [map_add, hx, hy]

/-- **The exponentials form a one-parameter group.** -/
theorem flowHom_add (w z : ℂ) (x : HolomorphicExtension A U) :
    flowHom ha hD hDδ hδ hA hU (w + z) x =
      flowHom ha hD hDδ hδ hA hU w (flowHom ha hD hDδ hδ hA hU z x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    show flowMap ha hD hDδ hδ hA hU (w + z) (f ⊗ₜ u) =
      flowMap ha hD hDδ hδ hA hU w (flowMap ha hD hDδ hδ hA hU z (f ⊗ₜ u))
    rw [flowMap_tmul, flowMap_tmul, flowMap_smul,
      show flowElem hU z u = ∑ j, (⟨flowCoord b D z u j, (hU u).flowCoord_mem z j⟩ :
        holomorphicFunctions A) • holomorphicBasis b j from rfl, map_sum]
    simp only [flowMap_smul]
    refine (holomorphicBasis b).ext_elem fun i => ?_
    simp only [holomorphicBasis, Algebra.TensorProduct.basis_apply, flowMap_tmul, map_one,
      one_smul]
    rw [← holomorphicBasis]
    simp only [map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      repr_flowElem, smul_eq_mul]
    refine Subtype.ext <| funext fun χ => ?_
    simp only [MulMemClass.coe_mul, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Pi.mul_apply]
    rw [flowCoord_add hD hDδ hA hU z w u i χ (flowPoint hδ hA w χ) fun _ => rfl]
    refine congrArg₂ _ ?_ rfl
    show f.1 (flowPoint hδ hA (w + z) χ) = f.1 (flowPoint hδ hA z (flowPoint hδ hA w χ))
    rw [add_comm, flowPoint_add]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The exponential of `z D`** as an automorphism of the extension. -/
def flowEquiv (z : ℂ) : HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U :=
  AlgEquiv.ofAlgHom (flowHom ha hD hDδ hδ hA hU z) (flowHom ha hD hDδ hδ hA hU (-z))
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, ← flowHom_add, add_neg_cancel, flowHom_zero, AlgHom.id_apply])
    (AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, ← flowHom_add, neg_add_cancel, flowHom_zero, AlgHom.id_apply])

/-! ### The derivation of the extension -/

omit [Fintype J] in
/-- `D` on a multiple by an element of `A`. -/
theorem map_smul_of_derivation (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hDδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f)) (g : A) (u : U) :
    D (g • u) = δ g • u + g • D u := by
  rw [Algebra.smul_def, hD, hDδ, ← Algebra.smul_def, ← Algebra.smul_def]

/-- The extension of `D` by the vector field of the flow. -/
def derivMap : HolomorphicExtension A U →+ HolomorphicExtension A U :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun f => AddMonoidHom.mk'
        (fun u => vectorField ha hδ hA f ⊗ₜ[A] u + f ⊗ₜ[A] D u)
      fun u v => by rw [tmul_add, map_add, tmul_add]; abel)
      fun f g => AddMonoidHom.ext fun u => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_tmul]; abel)
    fun g f u => by
      simp only [AddMonoidHom.mk'_apply]
      rw [show vectorField ha hδ hA (g • f) = δ g • f + g • vectorField ha hδ hA f by
          rw [Algebra.smul_def, vectorField_mul, vectorField_algebraMap, ← Algebra.smul_def,
            ← Algebra.smul_def],
        map_smul_of_derivation hD hDδ, tmul_add, add_tmul, smul_tmul, smul_tmul, smul_tmul]
      abel

/-- The extension of `D` as a linear map over `ℂ`. -/
def extDerivation : HolomorphicExtension A U →ₗ[ℂ] HolomorphicExtension A U where
  toFun := derivMap ha hD hDδ hδ hA
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      show vectorField ha hδ hA (c • f) ⊗ₜ[A] u + (c • f) ⊗ₜ[A] D u =
        c • (vectorField ha hδ hA f ⊗ₜ[A] u + f ⊗ₜ[A] D u)
      rw [map_smul, smul_add, smul_tmul', smul_tmul']
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The extension on pure tensors. -/
theorem extDerivation_tmul (f : holomorphicFunctions A) (u : U) :
    extDerivation ha hD hDδ hδ hA (f ⊗ₜ[A] u) =
      vectorField ha hδ hA f ⊗ₜ[A] u + f ⊗ₜ[A] D u := rfl

/-- The extension is a derivation. -/
theorem extDerivation_mul (x y : HolomorphicExtension A U) :
    extDerivation ha hD hDδ hδ hA (x * y) =
      extDerivation ha hD hDδ hδ hA x * y + x * extDerivation ha hD hDδ hδ hA y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul g v =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, extDerivation_tmul, vectorField_mul, hD,
        add_mul, mul_add, add_tmul, tmul_add]
      abel
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']
      abel
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']
    abel

/-- **The coordinates of the exponential solve the differential equation of the extension.** -/
theorem hasDerivAt_flowHom (x : HolomorphicExtension A U) (z : ℂ) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    HasDerivAt (fun w => ((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU w x) j).1 χ)
      (((holomorphicBasis b).repr
        (flowHom ha hD hDδ hδ hA hU z (extDerivation ha hD hDδ hδ hA x)) j).1 χ) z := by
  induction x using TensorProduct.induction_on with
  | zero => simpa using hasDerivAt_const z (0 : ℂ)
  | tmul f u =>
    simp only [extDerivation_tmul, map_add, Finsupp.add_apply, AddMemClass.coe_add, Pi.add_apply,
      flowHom_tmul, map_smul, Finsupp.smul_apply, repr_flowElem, smul_eq_mul, MulMemClass.coe_mul,
      Pi.mul_apply]
    exact (hasDerivAt_comp_flowPoint ha hδ hA f.2 z χ).mul ((hU u).hasDerivAt_flowCoord z j χ)
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, AddMemClass.coe_add, Pi.add_apply]
    exact hx.add hy

/-- The derivatives in time of the coordinates of the exponential. -/
theorem iteratedDeriv_flowHom (n : ℕ) (x : HolomorphicExtension A U) (j : J) (χ : A →ₐ[ℂ] ℂ) :
    iteratedDeriv n
        (fun w => ((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU w x) j).1 χ) =
      fun w => ((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU w
        ((⇑(extDerivation ha hD hDδ hδ hA))^[n] x)) j).1 χ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun w => ((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU w x) j).1 χ) =
        fun w => ((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU w
          (extDerivation ha hD hDδ hδ hA x)) j).1 χ from
        funext fun w => (hasDerivAt_flowHom ha hD hDδ hδ hA hU x w j χ).deriv,
      ih, Function.iterate_succ_apply]

/-- The coordinates of the exponential are bounded on compact discs of times, uniformly near each
point. -/
theorem exists_bound_flowHom (x : HolomorphicExtension A U) (j : J) (χ₀ : A →ₐ[ℂ] ℂ) {r : ℝ}
    (hr : 0 ≤ r) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 fun i => χ₀ (a i), ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v →
      ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ‖((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU z x) j).1 χ‖ ≤ C := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Eventually.of_forall fun v χ _ z _ => by simp⟩
  | tmul f u =>
    obtain ⟨C, hC⟩ := exists_bound_comp_flowPoint ha hδ hA f.2 χ₀ r
    obtain ⟨G, hG, hGeq⟩ := (hU u).exists_continuousOn j (ρ := ‖fun i => χ₀ (a i)‖ + 1) (R := r)
      (by positivity) hr
    obtain ⟨C', hC'⟩ :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hG
    refine ⟨C * C', ?_⟩
    filter_upwards [hC, Metric.closedBall_mem_nhds_of_mem
      (show (fun i => χ₀ (a i)) ∈ Metric.ball 0 (‖fun i => χ₀ (a i)‖ + 1) by simp)]
      with v hv hv' χ hχ z hz
    simp only [flowHom_tmul, map_smul, Finsupp.smul_apply, repr_flowElem, smul_eq_mul,
      MulMemClass.coe_mul, Pi.mul_apply, norm_mul]
    refine mul_le_mul (hv χ hχ z hz) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hv χ hχ z hz))
    rw [hGeq z χ]
    exact hC' _ ⟨hz, hχ ▸ hv'⟩
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨C', hC'⟩ := hy
    refine ⟨C + C', ?_⟩
    filter_upwards [hC, hC'] with v hv hv' χ hχ z hz
    simp only [map_add, Finsupp.add_apply, AddMemClass.coe_add, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hv χ hχ z hz) (hv' χ hχ z hz))

/-- **The exponential is the sum of the exponential series.** -/
theorem seriesSumsTo_flowHom (t : ℂ) (x : HolomorphicExtension A U) :
    SeriesSumsTo (fun n => (t ^ n / (n ! : ℂ)) • (⇑(extDerivation ha hD hDδ hδ hA))^[n] x)
      (flowHom ha hD hDδ hδ hA hU t x) := by
  let e := Fintype.equivFin J
  let B := holomorphicBasis b
  let X : ℕ → HolomorphicExtension A U := fun n => (⇑(extDerivation ha hD hDδ hδ hA))^[n] x
  have hsum : ∀ y, y = ∑ k, B.repr y (e.symm k) ⊗ₜ[A] b (e.symm k) := fun y => by
    conv_lhs => rw [← B.sum_repr y]
    refine (Equiv.sum_comp e.symm fun j => B.repr y j • B j).symm.trans (sum_congr rfl fun k _
      => ?_)
    rw [show B (e.symm k) = 1 ⊗ₜ b (e.symm k) from Algebra.TensorProduct.basis_apply b _,
      smul_tmul', smul_eq_mul, mul_one]
  refine ⟨_, fun k => b (e.symm k), fun n k => B.repr ((t ^ n / (n ! : ℂ)) • X n) (e.symm k),
    fun k => B.repr (flowHom ha hD hDδ hδ hA hU t x) (e.symm k), fun n => hsum _, hsum _,
    fun k => ?_⟩
  let h : (A →ₐ[ℂ] ℂ) → ℂ → ℂ := fun χ w => (B.repr (flowHom ha hD hDδ hδ hA hU w x) (e.symm k)).1 χ
  have hval : ∀ n χ, (B.repr ((t ^ n / (n ! : ℂ)) • X n) (e.symm k)).1 χ =
      t ^ n / (n ! : ℂ) * iteratedDeriv n (h χ) 0 := by
    intro n χ
    simp only [h, B]
    rw [iteratedDeriv_flowHom, ← algebraMap_smul (holomorphicFunctions A) (t ^ n / (n ! : ℂ)),
      map_smul, Finsupp.smul_apply, smul_eq_mul]
    simp only [flowHom_zero, MulMemClass.coe_mul, Pi.mul_apply, X]
    rfl
  have hdiff : ∀ χ, Differentiable ℂ (h χ) := fun χ w =>
    (hasDerivAt_flowHom ha hD hDδ hδ hA hU x w _ χ).differentiableAt
  have hlim : ∀ χ, (B.repr (flowHom ha hD hDδ hδ hA hU t x) (e.symm k)).1 χ =
      ∑' n, (B.repr ((t ^ n / (n ! : ℂ)) • X n) (e.symm k)).1 χ := fun χ => by
    show h χ t = _
    rw [← Complex.taylorSeries_eq_of_entire' (c := 0) (z := t) (hdiff χ)]
    refine tsum_congr fun n => ?_
    rw [hval, sub_zero]
    ring
  let : TopologicalSpace (A →ₐ[ℂ] ℂ) := TopologicalSpace.induced (fun χ g => χ g) inferInstance
  intro s hs χ₀
  set r : ℝ := 2 * (‖t‖ + 1) with hrdef
  have hr : 0 < r := by positivity
  obtain ⟨C, hC⟩ := exists_bound_flowHom ha hD hDδ hδ hA hU x (e.symm k) χ₀ hr.le
  have hcont : Continuous fun χ : A →ₐ[ℂ] ℂ => fun i => χ (a i) :=
    continuous_pi fun i => (continuous_apply (a i)).comp continuous_induced_dom
  refine ⟨_, hcont.continuousAt.preimage_mem_nhds hC, ?_⟩
  have hu : Summable fun n : ℕ => C * (1 / 2 : ℝ) ^ n := summable_geometric_two.mul_left C
  have hunif := tendstoUniformlyOn_tsum_nat
    (f := fun n χ => (B.repr ((t ^ n / (n ! : ℂ)) • X n) (e.symm k)).1 χ) hu
    (s := (fun χ : A →ₐ[ℂ] ℂ => fun i => χ (a i)) ⁻¹'
      {v | ∀ χ : A →ₐ[ℂ] ℂ, (fun i => χ (a i)) = v → ∀ z ∈ Metric.closedBall (0 : ℂ) r,
        ‖((holomorphicBasis b).repr (flowHom ha hD hDδ hδ hA hU z x) (e.symm k)).1 χ‖ ≤ C})
    fun n χ hχ => ?_
  · filter_upwards [hunif s hs] with N hN χ hχ
    rw [hlim χ]
    exact hN χ hχ
  · have hb : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ‖h χ z‖ ≤ C := hχ χ rfl
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hb 0 (Metric.mem_closedBall_self hr.le))
    rw [hval, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      n hr (hdiff χ).diffContOnCl fun z hz => hb z (Metric.sphere_subset_closedBall hz))
      (by positivity)).trans ?_
    rw [show ‖t‖ ^ n / (n ! : ℝ) * ((n ! : ℝ) * C / r ^ n) = C * (‖t‖ / r) ^ n by
      rw [div_pow]; field_simp]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) hC0
    rw [div_le_iff₀ hr]
    linarith

/-! ### The exponential flow -/

omit ha hD hDδ hδ hA hU in
/-- **Exponentials of derivations.**  If `U` is generated by exponentially entire elements, then
`D` extends to a derivation of `Ô(A) ⊗[A] U` whose exponentials are a one-parameter group of
automorphisms, given on the holomorphic functions by composition with bijections of the points
whose orbits solve the differential equation of `δ`. -/
theorem exists_exponentialFlow [IsScalarTower ℂ A U] [Nonempty J] (ha : adjoin ℂ (Set.range a) = ⊤)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hDδ : ∀ f, D (algebraMap A U f) = algebraMap A U (δ f)) {s : Set U}
    (hs : adjoin ℂ s = ⊤) (hexp : ∀ x ∈ s, IsExpEntire a b D x) :
    ∃ (Φ : ℂ → (A →ₐ[ℂ] ℂ) → (A →ₐ[ℂ] ℂ))
      (σ : ℂ → (HolomorphicExtension A U ≃ₐ[ℂ] HolomorphicExtension A U))
      (Dhat : HolomorphicExtension A U →ₗ[ℂ] HolomorphicExtension A U),
      (∀ x y, Dhat (x * y) = Dhat x * y + x * Dhat y) ∧
      (∀ u, Dhat (1 ⊗ₜ[A] u) = 1 ⊗ₜ[A] D u) ∧
      (∀ f : holomorphicFunctions A, ∃ g : holomorphicFunctions A,
        (∀ χ, HasDerivAt (fun w => f.1 (Φ w χ)) (g.1 χ) 0) ∧
          Dhat (algebraMap _ _ f) = algebraMap _ _ g) ∧
      (∀ t, Function.Bijective (Φ t)) ∧
      (∀ χ, Φ 0 χ = χ) ∧ (∀ t t' χ, Φ (t + t') χ = Φ t (Φ t' χ)) ∧
      (∀ t (f : holomorphicFunctions A), ∃ g : holomorphicFunctions A,
        g.1 = f.1 ∘ Φ t ∧ σ t (algebraMap _ _ f) = algebraMap _ _ g) ∧
      (∀ t, σ t '' Set.range (algebraMap (holomorphicFunctions A) (HolomorphicExtension A U)) =
        Set.range (algebraMap (holomorphicFunctions A) (HolomorphicExtension A U))) ∧
      (∀ t t' x, σ (t + t') x = σ t (σ t' x)) ∧
      (∀ t x, SeriesSumsTo (fun n => (t ^ n / (n ! : ℂ)) • (⇑Dhat)^[n] x) (σ t x)) ∧
      (∀ (g : A) (z : ℂ) (χ : A →ₐ[ℂ] ℂ), HasDerivAt (fun w => Φ w χ g) (Φ z χ (δ g)) z) ∧
      ∀ (g : A) (r : ℝ) (χ : A →ₐ[ℂ] ℂ),
        HasDerivAt (fun w : ℝ => Φ w χ g) (Φ r χ (δ g)) r := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have hinj : Function.Injective (algebraMap A U) := fun f g h => by
    have h1 : f • b j₀ = g • b j₀ := by rw [Algebra.smul_def, Algebra.smul_def, h]
    simpa using congrArg (fun u => b.repr u j₀) h1
  have hδ : ∀ f g, δ (f * g) = δ f * g + f * δ g := fun f g => hinj <| by
    rw [← hDδ, map_mul, hD, hDδ, hDδ, map_add, map_mul, map_mul]
  have hU := isExpEntire_of_adjoin_eq_top ha hD hs hexp
  have hA : ∀ g, IsExpEntire a (Module.Basis.singleton Unit A) δ g := fun g =>
    (hU (algebraMap A U g)).restrict ha hDδ
  refine ⟨flowPoint hδ hA, flowEquiv ha hD hDδ hδ hA hU, extDerivation ha hD hDδ hδ hA,
    extDerivation_mul ha hD hDδ hδ hA, fun u => ?_,
    fun f => ⟨vectorField ha hδ hA f, fun χ => ?_, ?_⟩, flowPoint_bijective hδ hA,
    flowPoint_zero hδ hA, flowPoint_add hδ hA,
    fun t f => ⟨compFlow ha hδ hA t f, rfl, flowHom_algebraMap ha hD hDδ hδ hA hU t f⟩,
    fun t => ?_, fun t t' x => flowHom_add ha hD hDδ hδ hA hU t t' x,
    seriesSumsTo_flowHom ha hD hDδ hδ hA hU, hasDerivAt_flowPoint hδ hA,
    hasDerivAt_flowPoint_ofReal hδ hA⟩
  · have h1 : vectorField ha hδ hA 1 = 0 := by simpa using vectorField_mul ha hδ hA 1 1
    rw [extDerivation_tmul, h1, zero_tmul, zero_add]
  · have h1 := hasDerivAt_comp_flowPoint ha hδ hA f.2 0 χ
    rwa [flowPoint_zero] at h1
  · rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      extDerivation_tmul, show D 1 = 0 by simpa using hD 1 1, tmul_zero, add_zero]
    rfl
  · refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨_, (flowHom_algebraMap ha hD hDδ hδ hA hU t f).symm⟩
    · rintro _ ⟨g, rfl⟩
      refine ⟨_, ⟨compFlow ha hδ hA (-t) g, rfl⟩, ?_⟩
      show flowHom ha hD hDδ hδ hA hU t (algebraMap _ _ (compFlow ha hδ hA (-t) g)) = _
      rw [← flowHom_algebraMap ha hD hDδ hδ hA hU (-t) g, ← flowHom_add, add_neg_cancel,
        flowHom_zero]

end ExponentialFlow

end
