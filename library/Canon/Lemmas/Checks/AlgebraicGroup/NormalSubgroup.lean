/-
A closed connected subgroup of a connected linear algebraic group is normal exactly when its Lie
algebra is an ideal.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Adjoint
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Lemmas.LinearAlgebraicGroup.Integrable

/-!
# The Lie algebra of a closed subgroup

Let `H ≤ G` be Zariski closed subgroups of `GL n ℂ`.  The inclusion of `H` in `G` has a
differential, which identifies the Lie algebra of `H` with the Lie subalgebra
`LinearAlgebraicGroup.lieSubalgebra G H` of that of `G`.  If both groups are connected, `H` is
normal in `G` exactly when this subalgebra is an ideal.

## Main results

* `Checks.AlgebraicGroup.exists_lieEquiv_lieSubalgebra`: the differential of the inclusion.
* `Checks.AlgebraicGroup.normal_iff_lie_mem`: normal subgroups and ideals.
-/

open LinearAlgebraicGroup
open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace Checks.AlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G H : Subgroup (GL n ℂ)}

/-- The Lie algebra of a subgroup is contained in that of the group. -/
theorem lieAlgebra_le (h : H ≤ G) : lieAlgebra H ≤ lieAlgebra G :=
  LieSubalgebra.lieSpan_mono fun _ hX t => (hX t).imp fun _ hg => ⟨h hg.1, hg.2⟩

/-- The Lie algebra of a subgroup `H` of `G` is isomorphic to the Lie subalgebra
`lieSubalgebra G H` of the Lie algebra of `G`, by the map that leaves the matrices as they are: the
differential of the inclusion. -/
theorem exists_lieEquiv_lieSubalgebra (h : H ≤ G) :
    ∃ e : lieAlgebra H ≃ₗ⁅ℂ⁆ lieSubalgebra G H,
      ∀ X : lieAlgebra H, ((e X : lieAlgebra G) : Matrix n n ℂ) = (X : Matrix n n ℂ) := by
  have hle := lieAlgebra_le h
  let φ : lieAlgebra H →ₗ⁅ℂ⁆ lieSubalgebra G H :=
    { toFun := fun X => ⟨⟨X, hle X.2⟩, X.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  have hφ : Function.Bijective φ :=
    ⟨fun X Y hXY => Subtype.ext (congrArg (fun Z : lieSubalgebra G H =>
      ((Z : lieAlgebra G) : Matrix n n ℂ)) hXY), fun Y => ⟨⟨Y.1.1, Y.2⟩, rfl⟩⟩
  exact ⟨LieEquiv.ofBijective φ hφ, fun X => rfl⟩

/-- The derivative of the conjugates of `Y` along the one-parameter group of `X`. -/
theorem hasDerivAt_conj_exp (X Y : Matrix n n ℂ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X)))
      (NormedSpace.exp (z • X) * (X * Y - Y * X) * NormedSpace.exp (z • (-X))) z := by
  have h := ((hasDerivAt_exp_smul_const (𝕂 := ℂ) X z).mul_const Y).mul
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-X) z)
  have e : NormedSpace.exp (z • X) * (X * Y - Y * X) * NormedSpace.exp (z • (-X)) =
      NormedSpace.exp (z • X) * X * Y * NormedSpace.exp (z • (-X)) +
        NormedSpace.exp (z • X) * Y * (-X * NormedSpace.exp (z • (-X))) := by
    noncomm_ring
  rw [e]
  exact h

/-- If the conjugates of `Y` along the one-parameter group of `X` stay in `Y + S`, the commutator of
`X` and `Y` lies in `S`. -/
theorem commutator_mem_of_conj_exp_sub_mem {S : Submodule ℂ (Matrix n n ℂ)} {X Y : Matrix n n ℂ}
    (h : ∀ z : ℂ, NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X)) - Y ∈ S) :
    X * Y - Y * X ∈ S := by
  by_contra hne
  obtain ⟨l, hl, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hd := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    ((hasDerivAt_conj_exp X Y 0).sub_const Y)
  have h0 : (LinearMap.toContinuousLinearMap l ∘ fun z : ℂ =>
      NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X)) - Y) = fun _ => 0 := by
    funext z
    have h2 : l (NormedSpace.exp (z • X) * Y * NormedSpace.exp (z • (-X)) - Y) ∈ S.map l :=
      ⟨_, h z, rfl⟩
    rwa [hlS, Submodule.mem_bot] at h2
  rw [h0] at hd
  have h3 := hd.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  exact hl (by simpa using h3)

/-- Conjugation by the exponential of `X` preserves a space of matrices that is stable under the
commutator with `X`. -/
theorem conj_exp_mem {X : Matrix n n ℂ} {S : Submodule ℂ (Matrix n n ℂ)}
    (hS : ∀ Y ∈ S, X * Y - Y * X ∈ S) {Y : Matrix n n ℂ} (hY : Y ∈ S) :
    NormedSpace.exp X * Y * NormedSpace.exp (-X) ∈ S := by
  by_contra hne
  obtain ⟨l, hl, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hl0 : ∀ Z ∈ S, l Z = 0 := fun Z hZ => by
    have : l Z ∈ S.map l := ⟨Z, hZ, rfl⟩
    rwa [hlS, Submodule.mem_bot] at this
  let f : Matrix n n ℂ → ℂ → ℂ := fun Z z =>
    l (NormedSpace.exp (z • X) * Z * NormedSpace.exp (z • (-X)))
  have hf : ∀ Z z, HasDerivAt (f Z) (f (X * Z - Z * X) z) z := fun Z z =>
    (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt z (hasDerivAt_conj_exp X Z z)
  have key : ∀ (k : ℕ), ∀ Z ∈ S, iteratedDeriv k (f Z) 0 = 0 := by
    intro k
    induction k with
    | zero =>
      intro Z hZ
      simpa [f] using hl0 Z hZ
    | succ k ih =>
      intro Z hZ
      rw [iteratedDeriv_succ', show deriv (f Z) = f (X * Z - Z * X) from
        funext fun z => (hf Z z).deriv]
      exact ih _ (hS Z hZ)
  have h1 := Complex.taylorSeries_eq_of_entire' (0 : ℂ) (1 : ℂ)
    (f := f Y) fun z => (hf Y z).differentiableAt
  simp only [key _ Y hY, mul_zero, zero_mul, tsum_zero] at h1
  exact hl (by simpa [f] using h1.symm)

/-- The inverse of an exponential. -/
theorem inv_expUnit (X : Matrix n n ℂ) : (expUnit X)⁻¹ = expUnit (-X) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h := expUnit_add_smul X 1 (-1)
  rwa [add_neg_cancel, zero_smul, expUnit_zero, one_smul, neg_one_smul, eq_comm] at h

/-- The subgroup generated by the exponentials of a Lie algebra conjugates every space of matrices
which is stable under commutators with that Lie algebra into itself. -/
theorem conj_mem_of_mem_closure {L : LieSubalgebra ℂ (Matrix n n ℂ)}
    {S : Submodule ℂ (Matrix n n ℂ)} (hS : ∀ X ∈ L, ∀ Y ∈ S, X * Y - Y * X ∈ S) {g : GL n ℂ}
    (hg : g ∈ Subgroup.closure (expUnit '' (L : Set (Matrix n n ℂ)))) :
    (∀ Y ∈ S, (g : Matrix n n ℂ) * Y * (g⁻¹ : GL n ℂ) ∈ S) ∧
      ∀ Y ∈ S, ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) * Y * (g : GL n ℂ) ∈ S := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨X, hX, rfl⟩ := hx
    rw [inv_expUnit]
    refine ⟨fun Y hY => conj_exp_mem (hS X hX) hY, fun Y hY => ?_⟩
    have h := conj_exp_mem (hS (-X) (neg_mem hX)) hY
    rwa [neg_neg] at h
  | one => exact ⟨fun Y hY => by simpa using hY, fun Y hY => by simpa using hY⟩
  | mul x y _ _ hx hy =>
    refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
    · have h := hx.1 _ (hy.1 Y hY)
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      simpa only [mul_assoc] using h
    · have h := hy.2 _ (hx.2 Y hY)
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      simpa only [mul_assoc] using h
  | inv x _ hx =>
    rw [inv_inv]
    exact ⟨hx.2, hx.1⟩

/-- For a fixed matrix `Y` and a linear form `l`, the function `g ↦ l (g Y g⁻¹)` is regular. -/
theorem conj_mem_regularFunctions (Y : Matrix n n ℂ) (l : Module.Dual ℂ (Matrix n n ℂ)) :
    (fun g : GL n ℂ => l ((g : Matrix n n ℂ) * Y * (g⁻¹ : GL n ℂ))) ∈ regularFunctions n ℂ := by
  have e : (fun g : GL n ℂ => l ((g : Matrix n n ℂ) * Y * (g⁻¹ : GL n ℂ))) =
      ∑ i, ∑ j, ∑ k, ∑ m, (l (Matrix.single i j 1) * Y k m) •
        ((fun g : GL n ℂ => (g : Matrix n n ℂ) i k) *
          fun g : GL n ℂ => ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) m j) := by
    funext g
    conv_lhs => rw [Matrix.matrix_eq_sum_single
      ((g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ))]
    simp only [map_sum, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (((g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) i j),
      ← smul_eq_mul, ← Matrix.smul_single, map_smul, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact sum_mem fun i _ => sum_mem fun j _ => sum_mem fun k _ => sum_mem fun m _ =>
    Subalgebra.smul_mem _ (mul_mem (entry_mem_regularFunctions ℂ i k)
      (inverse_mem_regularFunctions (entry_mem_regularFunctions ℂ m j))) _

section Connected

variable (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
  (hGc : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))
  (hH : IsClosed[zariskiTopology n ℂ] (H : Set (GL n ℂ)))
  (hHc : @IsConnected _ (zariskiTopology n ℂ) (H : Set (GL n ℂ)))

include hG hGc in
/-- A connected group conjugates every space of matrices which is stable under commutators with its
Lie algebra into itself. -/
theorem conj_mem_of_isConnected {S : Submodule ℂ (Matrix n n ℂ)}
    (hS : ∀ X ∈ lieAlgebra G, ∀ Y ∈ S, X * Y - Y * X ∈ S) {g : GL n ℂ} (hg : g ∈ G)
    {Y : Matrix n n ℂ} (hY : Y ∈ S) : (g : Matrix n n ℂ) * Y * (g⁻¹ : GL n ℂ) ∈ S := by
  by_contra hne
  obtain ⟨l, hl, hlS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  refine hl (eq_zero_of_forall_mem_closure_exp hG hGc (conj_mem_regularFunctions Y l)
    (fun h hh => ?_) hg)
  have : l ((h : Matrix n n ℂ) * Y * (h⁻¹ : GL n ℂ)) ∈ S.map l :=
    ⟨_, (conj_mem_of_mem_closure hS hh).1 Y hY, rfl⟩
  rwa [hlS, Submodule.mem_bot] at this

include hH in
/-- An element that normalises a closed subgroup conjugates its Lie algebra into itself. -/
theorem conj_mem_lieAlgebra_of_normalizes {g : GL n ℂ} (hg : ∀ x ∈ H, g * x * g⁻¹ ∈ H)
    {Y : Matrix n n ℂ} (hY : Y ∈ lieAlgebra H) :
    (g : Matrix n n ℂ) * Y * (g⁻¹ : GL n ℂ) ∈ lieAlgebra H := by
  refine mem_lieAlgebra_of_forall_expUnit_mem fun t => ?_
  have hY' : expUnit (t • Y) ∈ H := expUnit_mem_of_mem_lieAlgebra hH (by
    rw [← Complex.coe_smul]
    exact (lieAlgebra H).smul_mem _ hY)
  have e : expUnit (t • ((g : Matrix n n ℂ) * Y * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ))) =
      g * expUnit (t • Y) * g⁻¹ := Units.ext (by
    rw [val_expUnit, Units.val_mul, Units.val_mul, val_expUnit, ← Matrix.exp_units_conj,
      Matrix.mul_smul, Matrix.smul_mul])
  rw [e]
  exact hg _ hY'

include hG hGc hH hHc in
/-- **Normal subgroups and ideals.**  Let `H ≤ G` be closed and connected subgroups of `GL n ℂ`.
Then `H` is normal in `G` exactly when the Lie algebra of `H` is an ideal of that of `G`. -/
theorem normal_iff_lie_mem (h : H ≤ G) :
    (∀ g ∈ G, ∀ x ∈ H, g * x * g⁻¹ ∈ H) ↔
      ∀ X Y : lieAlgebra G, Y ∈ lieSubalgebra G H → ⁅X, Y⁆ ∈ lieSubalgebra G H := by
  constructor
  · intro hN X Y hY
    refine commutator_mem_of_conj_exp_sub_mem (S := (lieAlgebra H).toSubmodule)
      (X := (X : Matrix n n ℂ)) fun z => sub_mem ?_ hY
    have h1 := conj_mem_lieAlgebra_of_normalizes hH (hN (expUnit (z • (X : Matrix n n ℂ)))
      (expUnit_mem_of_mem_lieAlgebra hG ((lieAlgebra G).smul_mem _ X.2))) hY
    rw [inv_expUnit, ← smul_neg] at h1
    exact h1
  · intro hI g hg x hx
    have hS : ∀ X ∈ lieAlgebra G, ∀ Y ∈ (lieAlgebra H).toSubmodule,
        X * Y - Y * X ∈ (lieAlgebra H).toSubmodule := fun X hX Y hY =>
      hI ⟨X, hX⟩ ⟨Y, lieAlgebra_le h hY⟩ hY
    obtain ⟨S, hS'⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) (H : Set (GL n ℂ))).mp hH
    change g * x * g⁻¹ ∈ (H : Set (GL n ℂ))
    rw [hS']
    intro f hf
    have hHf : ∀ y ∈ H, (f : GL n ℂ → ℂ) y = 0 := fun y hy => by
      have hy' : y ∈ (H : Set (GL n ℂ)) := hy
      rw [hS'] at hy'
      exact hy' f hf
    refine eq_zero_of_forall_mem_closure_exp hH hHc (comp_conj_mem_regularFunctions g f.2)
      (fun y hy => hHf _ ?_) hx
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨Z, hZ, rfl⟩ := hy
      have e : g * expUnit Z * g⁻¹ =
          expUnit ((g : Matrix n n ℂ) * Z * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) := Units.ext (by
        rw [val_expUnit, Units.val_mul, Units.val_mul, val_expUnit, ← Matrix.exp_units_conj])
      rw [e]
      exact expUnit_mem_of_mem_lieAlgebra hH (conj_mem_of_isConnected hG hGc hS hg hZ)
    | one => simp
    | mul y z _ _ hy hz => simpa [mul_assoc] using mul_mem hy hz
    | inv y _ hy => simpa [mul_assoc] using inv_mem hy

end Connected

end Checks.AlgebraicGroup

end
