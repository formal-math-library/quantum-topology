import Canon.Lemmas.ComplementaryLemmas.OperadOverL.OnPoints
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereSection

/-!
# The sphere spectrum is an algebra over every operad over `ℒ`

The linear isometries operad `ℒ` acts on the sphere spectrum over `U`, so every operad over `ℒ`
does. On vectors the operation of `c` is the isometry `Uⁿ → U` of `c`.

## Main definitions

* `ComplementaryLemmas.Sphere.family`: the maps `T ⋉ S^(n) → S` for a space `T` over `ℒ(n)`.
* `ComplementaryLemmas.Sphere.action`: the structure of a `C`-algebra on the sphere spectrum.

## Main statements

* `ComplementaryLemmas.Sphere.action_point`: the operations on vectors.
-/

universe u

open CoordinateFree
open ComplementaryLemmas.FunctionSpectrum (mem_piLevel)
open CoordinateFree.IndexingSet (imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.Sphere

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

section Family

variable {T : Type u} [TopologicalSpace T] {n : ℕ}
  (ξ : C(T, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U))

/-- The maps `T ⋉ S^(n) → S` for a space `T` over `ℒ(n)`. -/
def family : SmashFamily ξ (fun _ => (sphere U).obj) (sphere U).obj :=
  .ofPoints (fun t => isMulti_mul (ξ t).toLinearIsometry) fun _ _ _ _ t V W hW x y hy =>
    continuous_mul (ξ.comp t) V x W hW y hy

theorem onPoints_family (t : T) : (family ξ).onPoints t = mul (ξ t).toLinearIsometry :=
  SmashFamily.onPoints_ofPoints _ _ t

end Family

variable (C : OperadOverL.{u, u} U)

theorem mul_act {n : ℕ} (c : C.ops n) (σ : Equiv.Perm (Fin n))
    (x : Fin n → LevelPoint (sphere U).obj) :
    mul (C.aug n (C.act c σ)).toLinearIsometry (fun i => x (σ i)) =
      mul (C.aug n c).toLinearIsometry x := by
  have h := SmashFamily.aug_act_apply C c σ
  refine congrFun (eq_mul _ ((isMulti_mul _).perm σ h) fun V v => ?_) x
  exact ⟨_, _, mul_point _ (fun i => V (σ i)) fun i => v (σ i), h (toLp 2 fun i => (v i : U))⟩

theorem mul_one (x : LevelPoint (sphere U).obj) :
    mul (C.aug 1 C.one).toLinearIsometry (fun _ => x) = x :=
  (congrFun (eq_mul _ (SmashFamily.isMulti_one C) fun V v => ⟨V 0, v 0, rfl,
    (C.aug_one (toLp 2 fun j => (v j : U))).symm⟩) fun _ => x).symm

theorem mul_comp {k : ℕ} (js : Fin k → ℕ) (c : C.ops k) (d : ∀ i, C.ops (js i))
    (x : Fin (∑ i, js i) → LevelPoint (sphere U).obj) :
    mul (C.aug _ (C.comp js c d)).toLinearIsometry x = mul (C.aug k c).toLinearIsometry fun i =>
      mul (C.aug (js i) (d i)).toLinearIsometry fun l => x (finSigmaFinEquiv ⟨i, l⟩) := by
  refine (congrFun (eq_mul _ ((isMulti_mul _).comp (C.aug_comp js c d) fun i => isMulti_mul _)
    fun V v => ?_) x).symm
  refine ⟨_, _, (congrArg (mul (C.aug k c).toLinearIsometry) (funext fun i =>
    mul_point _ (fun l => V (finSigmaFinEquiv ⟨i, l⟩)) fun l => v (finSigmaFinEquiv ⟨i, l⟩))).trans
      (mul_point _ _ _), (C.aug_comp js c d (toLp 2 fun m => (v m : U))).symm⟩

/-- The sphere spectrum is an algebra over every operad over `ℒ`. -/
def action : C.Action (sphere U) :=
  SmashFamily.action (fun n => family (C.aug n))
    (fun c σ p => by simpa only [onPoints_family] using mul_act C c σ p)
    (fun p => by simpa only [onPoints_family] using mul_one C p)
    fun js c d p => by simpa only [onPoints_family] using mul_comp C js c d p

/-- On vectors the operation of `c` is the isometry of `c`. -/
theorem action_point {n : ℕ} (c : C.ops n) (V : Fin n → allLevels U) (v : ∀ i, (V i).1) :
    ((action C).family n).map c V _ rfl (fun i => point (V i) (v i)) =
      point (imageLevel (C.aug n c) V) ⟨C.aug n c (toLp 2 fun i => (v i : U)),
        Submodule.mem_map_of_mem (mem_piLevel.2 fun i => (v i).2)⟩ :=
  SmashFamily.map_eq_of_onPoints _ rfl ((congrFun (onPoints_family (C.aug n) c) _).trans
    (mul_point (C.aug n c).toLinearIsometry V v))

end ComplementaryLemmas.Sphere
