/-
Modules over a quantum torus which are finite over the polynomials in a symmetrised generator.
-/
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Vectors with finite-dimensional orbits under the quantum torus

Let `X` and `Y` be invertible operators on a vector space with `Y X = q X Y` for a scalar `q`
which is no root of unity, and put `x = X + X⁻¹`.  A finite-dimensional subspace stable under
`X` and `Y` vanishes, as the determinant of the relation shows.  If the space is finite over the
polynomials in `x`, the vectors with finite-dimensional orbits under `X` form a finite-dimensional
subspace, which is stable under `Y`, too, and so vanishes. Hence the space has no torsion over the
polynomials in `x`.

## Main results

* `DAHA.RankOne.eq_zero_of_finiteDimensional`
* `DAHA.RankOne.exists_finiteDimensional_ge`
* `DAHA.RankOne.eq_zero_of_mem_locallyFinitePart`
* `DAHA.RankOne.eq_zero_of_aeval_eq_zero`: no torsion.
-/

open Polynomial

namespace DAHA.RankOne

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {q : k}
  (X Y : (Module.End k V)ˣ)

/-- The vectors that lie in a finite-dimensional subspace stable under `X`. -/
def locallyFinitePart : Submodule k V where
  carrier := {m | ∃ U : Submodule k V,
    FiniteDimensional k U ∧ (∀ u ∈ U, (X : Module.End k V) u ∈ U) ∧ m ∈ U}
  zero_mem' := ⟨⊥, inferInstance, fun u hu => by simp_all, zero_mem _⟩
  add_mem' := by
    rintro a b ⟨U, hU, hUX, ha⟩ ⟨W, hW, hWX, hb⟩
    refine ⟨U ⊔ W, inferInstance, fun u hu => ?_, Submodule.add_mem_sup ha hb⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    exact Submodule.add_mem_sup (hUX y hy) (hWX z hz)
  smul_mem' c a := fun ⟨U, hU, hUX, ha⟩ => ⟨U, hU, hUX, U.smul_mem c ha⟩

/-- A vector is locally finite when a finite-dimensional stable subspace contains it. -/
theorem mem_locallyFinitePart {m : V} :
    m ∈ locallyFinitePart X ↔ ∃ U : Submodule k V,
      FiniteDimensional k U ∧ (∀ u ∈ U, (X : Module.End k V) u ∈ U) ∧ m ∈ U :=
  Iff.rfl

/-- An invertible operator is injective. -/
theorem injective_unit (Z : (Module.End k V)ˣ) : Function.Injective (Z : Module.End k V) :=
  fun a b h => by
    simpa [← Module.End.mul_apply] using congrArg ((↑Z⁻¹ : Module.End k V)) h

/-- A finite-dimensional subspace stable under an invertible operator is stable under its
inverse. -/
theorem inv_mem_of_stable {U : Submodule k V} [FiniteDimensional k U]
    (hU : ∀ u ∈ U, (X : Module.End k V) u ∈ U) {u : V} (hu : u ∈ U) :
    (↑X⁻¹ : Module.End k V) u ∈ U := by
  have hs : Function.Surjective ((X : Module.End k V).restrict hU) :=
    LinearMap.injective_iff_surjective.1 fun a b h =>
      Subtype.ext (injective_unit X (congrArg Subtype.val h))
  obtain ⟨w, hw⟩ := hs ⟨u, hu⟩
  have : (X : Module.End k V) (w : V) = u := congrArg Subtype.val hw
  rw [← this, ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply]
  exact w.2

/-- A finite-dimensional subspace stable under `X` is stable under `X + X⁻¹`. -/
theorem mem_of_add_inv {U : Submodule k V} [FiniteDimensional k U]
    (hU : ∀ u ∈ U, (X : Module.End k V) u ∈ U) {u : V} (hu : u ∈ U) :
    ((X : Module.End k V) + (↑X⁻¹ : Module.End k V)) u ∈ U :=
  U.add_mem (hU u hu) (inv_mem_of_stable X hU hu)

/-- A finite-dimensional subspace stable under both operators is zero. -/
theorem eq_zero_of_finiteDimensional (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hYX : (Y : Module.End k V) * X = q • ((X : Module.End k V) * Y))
    {U : Submodule k V} [FiniteDimensional k U]
    (hUX : ∀ u ∈ U, (X : Module.End k V) u ∈ U) (hUY : ∀ u ∈ U, (Y : Module.End k V) u ∈ U)
    {u : V} (hu : u ∈ U) : u = 0 := by
  set x := (X : Module.End k V).restrict hUX
  set y := (Y : Module.End k V).restrict hUY
  have hne : ∀ (f : Module.End k U), Function.Injective f → LinearMap.det f ≠ 0 := fun f hf h =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h).ne' (LinearMap.ker_eq_bot.2 hf)
  have hx := hne x fun a b h => Subtype.ext (injective_unit X (congrArg Subtype.val h))
  have hy := hne y fun a b h => Subtype.ext (injective_unit Y (congrArg Subtype.val h))
  have he : y * x = q • (x * y) := LinearMap.ext fun a => Subtype.ext (by
    simpa [x, y, Module.End.mul_apply] using LinearMap.congr_fun hYX (a : V))
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_smul, map_mul, map_mul, mul_comm (LinearMap.det y)] at hd
  have hd' : q ^ Module.finrank k U = 1 :=
    (mul_right_cancel₀ (mul_ne_zero hx hy) ((one_mul _).trans hd)).symm
  have h0 : Module.finrank k U = 0 := by
    by_contra h
    exact hq _ (Nat.pos_of_ne_zero h) hd'
  exact (Submodule.eq_bot_iff U).1 (Submodule.finrank_eq_zero.1 h0) u hu

/-- The image of a vector with finite-dimensional orbit under `X` has one too. -/
theorem map_mem_locallyFinitePart
    (hYX : (Y : Module.End k V) * X = q • ((X : Module.End k V) * Y)) (hq0 : q ≠ 0)
    {m : V} (hm : m ∈ locallyFinitePart X) :
    (Y : Module.End k V) m ∈ locallyFinitePart X := by
  obtain ⟨U, hU, hUX, hm⟩ := hm
  refine ⟨U.map (Y : Module.End k V), inferInstance, ?_, Submodule.mem_map_of_mem hm⟩
  rintro _ ⟨u, hu, rfl⟩
  refine Submodule.mem_map.2 ⟨q⁻¹ • (X : Module.End k V) u, U.smul_mem _ (hUX u hu), ?_⟩
  rw [map_smul, ← Module.End.mul_apply, hYX, LinearMap.smul_apply, inv_smul_smul₀ hq0]
  rfl

variable [Module.Finite k[X] (Module.AEval' ((X : Module.End k V) + (↑X⁻¹ : Module.End k V)))]

/-- Over a space finite over the polynomials in `x` the vectors with finite-dimensional orbits
form a finite-dimensional subspace. -/
theorem exists_finiteDimensional_ge :
    ∃ W : Submodule k V, FiniteDimensional k W ∧ (∀ u ∈ W, (X : Module.End k V) u ∈ W) ∧
      locallyFinitePart X ≤ W := by
  set x : Module.End k V := (X : Module.End k V) + (↑X⁻¹ : Module.End k V)
  have hstab : locallyFinitePart X ∈ (Algebra.lsmul k k V x).invtSubmodule :=
    fun m ⟨U, hU, hUX, hm⟩ => ⟨U, hU, hUX, mem_of_add_inv X hUX hm⟩
  set N : Submodule k[X] (Module.AEval' x) := Module.AEval.mapSubmodule k V x ⟨_, hstab⟩
  have hsymm : ∀ n ∈ N, ∃ U : Submodule k V, FiniteDimensional k U ∧
      (∀ u ∈ U, (X : Module.End k V) u ∈ U) ∧ (Module.AEval'.of x).symm n ∈ U := fun n hn =>
    (Module.AEval.mem_mapSubmodule_apply k V x).1 hn
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian N
  choose! U hU hUX hUm using fun n (hn : n ∈ s) => hsymm n (hs ▸ Submodule.subset_span hn)
  have hWX : ∀ u ∈ s.sup U, (X : Module.End k V) u ∈ s.sup U := fun u hu => by
    have hle : s.sup U ≤ (s.sup U).comap (X : Module.End k V) := Finset.sup_le fun n hn u hu =>
      Finset.le_sup (f := U) hn (hUX n hn u hu)
    exact hle hu
  have : FiniteDimensional k ↥(s.sup U) := by
    refine Finset.sup_induction (p := fun W : Submodule k V => FiniteDimensional k W) ?_ ?_ hU
    · exact inferInstance
    · intro a ha b hb
      exact inferInstance
  refine ⟨s.sup U, this, hWX, fun m hm => ?_⟩
  have hWstab : s.sup U ∈ (Algebra.lsmul k k V x).invtSubmodule :=
    fun u hu => mem_of_add_inv X hWX hu
  have hle : N ≤ Module.AEval.mapSubmodule k V x ⟨_, hWstab⟩ := by
    rw [← hs, Submodule.span_le]
    exact fun n hn => (Module.AEval.mem_mapSubmodule_apply k V x).2
      (Finset.le_sup (f := U) hn (hUm n hn))
  have h := hle (show Module.AEval'.of x m ∈ N from
    (Module.AEval.mem_mapSubmodule_apply k V x).2 (by simpa using hm))
  simpa using (Module.AEval.mem_mapSubmodule_apply k V x).1 h

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hq0 : q ≠ 0)
  (hYX : (Y : Module.End k V) * X = q • ((X : Module.End k V) * Y))
include hq hq0 hYX

/-- Over a space finite over the polynomials in `x` only zero has a finite-dimensional orbit. -/
theorem eq_zero_of_mem_locallyFinitePart {m : V} (hm : m ∈ locallyFinitePart X) : m = 0 := by
  obtain ⟨W, hW, -, hle⟩ := exists_finiteDimensional_ge X
  have : FiniteDimensional k (locallyFinitePart X) := Submodule.finiteDimensional_of_le hle
  exact eq_zero_of_finiteDimensional (U := locallyFinitePart X) X Y hq hYX
    (fun v ⟨U, hU, hUX, hv⟩ => ⟨U, hU, hUX, hUX v hv⟩)
    (fun v hv => map_mem_locallyFinitePart X Y hYX hq0 hv) hm

/-- **No torsion.** Over a space finite over the polynomials in `x` only zero is killed by a
non-zero one of them. -/
theorem eq_zero_of_aeval_eq_zero {p : k[X]} (hp : p ≠ 0) {m : V}
    (hm : aeval ((X : Module.End k V) + (↑X⁻¹ : Module.End k V)) p m = 0) : m = 0 := by
  set x : Module.End k V := (X : Module.End k V) + (↑X⁻¹ : Module.End k V) with hx
  have : Module.Finite k (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  -- the multiples of `m` are a quotient of the polynomials modulo `p`
  let φ : k[X] →ₗ[k] V := (LinearMap.applyₗ (R := k) m).comp (aeval x).toLinearMap
  let χ : AdjoinRoot p →ₗ[k] V :=
    (Submodule.restrictScalars k (Ideal.span {p})).liftQ φ fun f hf => by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      simp [φ, hm]
  have hχ : ∀ u ∈ LinearMap.range χ, x u ∈ LinearMap.range χ := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
    refine ⟨AdjoinRoot.mk p (Polynomial.X * f), ?_⟩
    show φ _ = x (φ f)
    simp [φ]
  have hXX : ∀ u, (X : Module.End k V) ((X : Module.End k V) u) = (X : Module.End k V) (x u) - u :=
    fun u => by simp [hx, ← Module.End.mul_apply]
  refine eq_zero_of_mem_locallyFinitePart X Y hq hq0 hYX
    ⟨LinearMap.range χ ⊔ (LinearMap.range χ).map (X : Module.End k V), inferInstance, fun u hu => ?_,
      Submodule.mem_sup_left ⟨AdjoinRoot.mk p 1, ?_⟩⟩
  · obtain ⟨v, hv, _, ⟨w, hw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add, hXX]
    exact add_mem (Submodule.mem_sup_right ⟨v, hv, rfl⟩)
      (sub_mem (Submodule.mem_sup_right ⟨x w, hχ w hw, rfl⟩) (Submodule.mem_sup_left hw))
  · show φ 1 = m
    simp [φ]

end DAHA.RankOne
