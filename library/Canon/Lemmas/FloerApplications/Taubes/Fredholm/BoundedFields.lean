/-
Bounded functions on a set, and the maps of order zero between them.
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Bounded fields

The bounded complex functions on a set with the supremum norm.  A map `κ : Y → X` and a bounded
field `B` of real linear maps of the plane on `Y` carry a function `f` on `X` to `B · (f ∘ κ)`.

## Main definitions

* `FarFloer.Taubes.Bounded X`: the bounded functions.
* `FarFloer.Taubes.act κ B`: the map `f ↦ B · (f ∘ κ)`.
-/

open Set Filter Topology
open scoped ENNReal

noncomputable section

namespace FarFloer.Taubes

/-- The bounded functions on a set with values in a normed space. -/
def BoundedMap (X V : Type*) [NormedAddCommGroup V] : Type _ := lp (fun _ : X => V) ∞

/-- The bounded complex functions on a set. -/
abbrev Bounded (X : Type*) : Type _ := BoundedMap X ℂ

/-- The bounded fields of real linear maps of the plane on a set. -/
abbrev Coefficient (X : Type*) : Type _ := BoundedMap X (ℂ →L[ℝ] ℂ)

variable {X Y V : Type*} [NormedAddCommGroup V]

namespace BoundedMap

instance : NormedAddCommGroup (BoundedMap X V) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : X => V) ∞))

instance [NormedSpace ℝ V] : NormedSpace ℝ (BoundedMap X V) :=
  inferInstanceAs (NormedSpace ℝ (lp (fun _ : X => V) ∞))

instance [CompleteSpace V] : CompleteSpace (BoundedMap X V) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : X => V) ∞))

instance : CoeFun (BoundedMap X V) fun _ => X → V := ⟨fun f => f.1⟩

/-- A function with a bound. -/
def mk (f : X → V) (h : ∃ C, ∀ x, ‖f x‖ ≤ C) : BoundedMap X V :=
  ⟨f, memℓp_infty (h.imp fun _ hC => forall_mem_range.2 hC)⟩

@[simp]
theorem mk_apply (f : X → V) (h : ∃ C, ∀ x, ‖f x‖ ≤ C) (x : X) : mk f h x = f x := rfl

@[ext]
theorem ext {f g : BoundedMap X V} (h : ∀ x, f x = g x) : f = g := lp.ext (funext h)

@[simp]
theorem zero_apply (x : X) : (0 : BoundedMap X V) x = 0 := rfl

@[simp]
theorem add_apply (f g : BoundedMap X V) (x : X) : (f + g) x = f x + g x := rfl

@[simp]
theorem sub_apply (f g : BoundedMap X V) (x : X) : (f - g) x = f x - g x := rfl

@[simp]
theorem neg_apply (f : BoundedMap X V) (x : X) : (-f) x = -f x := rfl

@[simp]
theorem smul_apply [NormedSpace ℝ V] (c : ℝ) (f : BoundedMap X V) (x : X) :
    (c • f) x = c • f x := rfl

theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → BoundedMap X V) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun f : BoundedMap X V => f x, rfl⟩, fun _ _ => rfl⟩ : BoundedMap X V →+ V) f s

theorem norm_apply_le (f : BoundedMap X V) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (show lp (fun _ : X => V) ∞ from f) x

theorem norm_le {f : BoundedMap X V} {C : ℝ} (hC : 0 ≤ C) : ‖f‖ ≤ C ↔ ∀ x, ‖f x‖ ≤ C :=
  ⟨fun h x => (norm_apply_le f x).trans h, fun h =>
    lp.norm_le_of_forall_le (f := (show lp (fun _ : X => V) ∞ from f)) hC h⟩

theorem continuous_apply (x : X) : Continuous fun f : BoundedMap X V => f x :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun f g => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    exact (f - g).norm_apply_le x).continuous

end BoundedMap

theorem Coefficient.norm_apply_apply_le (B : Coefficient Y) (y : Y) (z : ℂ) :
    ‖B y z‖ ≤ ‖B‖ * ‖z‖ := (B y).le_of_opNorm_le (B.norm_apply_le y) z

/-- The products with a bounded function. -/
def Coefficient.ofMul (a : Y → ℂ) (h : ∃ C, ∀ y, ‖a y‖ ≤ C) : Coefficient Y :=
  .mk (fun y => a y • .id ℝ ℂ) (h.imp fun C hC y => by
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
    exact hC y)

@[simp]
theorem Coefficient.ofMul_apply (a : Y → ℂ) (h : ∃ C, ∀ y, ‖a y‖ ≤ C) (y : Y) (z : ℂ) :
    Coefficient.ofMul a h y z = a y * z := rfl

/-- The function `B · (f ∘ κ)` for a bounded function `f`. -/
def act (κ : Y → X) (B : Coefficient Y) : Bounded X →L[ℝ] Bounded Y :=
  LinearMap.mkContinuous
    { toFun := fun f => .mk (fun y => B y (f (κ y))) ⟨‖B‖ * ‖f‖, fun y =>
        (Coefficient.norm_apply_apply_le B y _).trans (mul_le_mul_of_nonneg_left
          (f.norm_apply_le _) (norm_nonneg B))⟩
      map_add' := fun f g => BoundedMap.ext fun y => (B y).map_add _ _
      map_smul' := fun c f => BoundedMap.ext fun y => (B y).map_smul c (f (κ y)) } ‖B‖ fun f =>
    (BoundedMap.norm_le (by positivity)).2 fun y => (Coefficient.norm_apply_apply_le B y _).trans
      (mul_le_mul_of_nonneg_left (f.norm_apply_le _) (norm_nonneg B))

@[simp]
theorem act_apply (κ : Y → X) (B : Coefficient Y) (f : Bounded X) (y : Y) :
    act κ B f y = B y (f (κ y)) := rfl

end FarFloer.Taubes
