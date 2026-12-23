import Canon.Lemmas.DefectTQFT.AGS.StandardModelGroup
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold.FlatTorus
import Mathlib.Tactic.Module

/-!
# Shears of the torus and the classes of its loops

A loop of the torus `ℝ² / ℤ²` is known up to homotopy by how often it turns in the two directions.
A shear `x ↦ x + (x × v) v` along an integer vector `v` is a linear Dehn twist about the circle of
slope `v`; it acts on these numbers by the same formula.

## Main definitions

* `DefectTQFT.AGS.turnsHom x i`: the turns of the loops at `x` in the direction `i`.
* `DefectTQFT.AGS.torusShear v`: the shear along `v`.

## Main results

* `DefectTQFT.AGS.injective_turnsHom`: the turns determine the class.
* `DefectTQFT.AGS.turnsHom_torusShear`: the action of a shear on the turns.
-/

open Set Topology unitInterval FundamentalGroup
open scoped Manifold

noncomputable section

namespace DefectTQFT.AGS

open Manifold (FlatTorus)

/-- The coordinate `i` of the torus. -/
def torusCoord (i : Fin 2) : C(FlatTorus 2, AddCircle (1 : ℝ)) :=
  ⟨fun q => q i, continuous_apply (A := fun _ : Fin 2 => AddCircle (1 : ℝ)) i⟩

/-- The turns of the loops at `x` in the direction `i`, written multiplicatively. -/
def turnsHom (x : FlatTorus 2) (i : Fin 2) : Concat (FlatTorus 2) x →* Multiplicative ℤ where
  toFun c := AddCircle.fundamentalGroupEquiv (1 : ℝ) (x i)
    (FundamentalGroup.mapOfEq (torusCoord i) (show torusCoord i x = x i from rfl) c.unop)
  map_one' := by rw [MulOpposite.unop_one, map_one, map_one]
  map_mul' a b := by
    simp only [MulOpposite.unop_mul, map_mul]
    exact mul_comm _ _

/-- The turns of a loop are read off from a lift of its coordinate. -/
theorem turnsHom_mk_eq_iff {x : FlatTorus 2} (i : Fin 2) (p : Path x x) (Γ : C(I, ℝ))
    (hΓ : ∀ t, (Γ t : AddCircle (1 : ℝ)) = p t i) (k : ℤ) :
    turnsHom x i (Concat.mk p) = Multiplicative.ofAdd k ↔ Γ 1 = Γ 0 + k := by
  have h := AddCircle.fundamentalGroupEquiv_apply_eq_iff (1 : ℝ)
    (p.map (torusCoord i).continuous) Γ hΓ k
  rw [mul_one] at h
  refine Iff.trans (Eq.congr_left ?_) h
  show AddCircle.fundamentalGroupEquiv _ _ (FundamentalGroup.mapOfEq _ _ _) = _
  rw [Concat.mk, MulOpposite.unop_op, FundamentalGroup.mapOfEq_apply]
  rfl

/-- Every loop has lifts of its coordinates, which give its turns. -/
theorem exists_lift_turnsHom {x : FlatTorus 2} (i : Fin 2) (p : Path x x) :
    ∃ Γ : C(I, ℝ), (∀ t, (Γ t : AddCircle (1 : ℝ)) = p t i) ∧
      Γ 1 = Γ 0 + (Multiplicative.toAdd (turnsHom x i (Concat.mk p)) : ℤ) := by
  have hc := (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).isCoveringMap
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (p 0 i)
  let Γ := hc.liftPath (p.map (torusCoord i).continuous).toContinuousMap a ha.symm
  have hΓ : ∀ t, (Γ t : AddCircle (1 : ℝ)) = p t i := fun t =>
    congrFun (hc.liftPath_lifts _ a ha.symm) t
  exact ⟨Γ, hΓ, (turnsHom_mk_eq_iff i p Γ hΓ _).1 (ofAdd_toAdd _).symm⟩

/-- The turns determine the class of a loop. -/
theorem injective_turnsHom (x : FlatTorus 2) :
    Function.Injective fun (c : Concat (FlatTorus 2) x) i => turnsHom x i c := by
  refine fun a b hab => div_eq_one.1 ?_
  have h : ∀ i, turnsHom x i (a / b) = 1 := fun i => by
    rw [map_div, div_eq_one]
    exact congrFun hab i
  obtain ⟨c, hc⟩ : ∃ p : Path x x, Concat.mk p = a / b :=
    ⟨Quotient.out (FundamentalGroup.toPath (a / b).unop),
      congrArg MulOpposite.op (Quotient.out_eq _)⟩
  rw [← hc] at h ⊢
  choose Γ hΓ hΓ1 using fun i => exists_lift_turnsHom i c
  have hend : ∀ i, Γ i 1 = Γ i 0 := fun i => by
    rw [hΓ1 i, h i]
    simp
  rw [Concat.one_eq_mk_refl]
  refine congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun q i =>
    (((1 - (q.1 : ℝ)) * Γ i q.2 + (q.1 : ℝ) * Γ i 0 : ℝ) : AddCircle (1 : ℝ)),
      continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)⟩,
      fun t => ?_, fun t => ?_⟩, ?_⟩⟩)
  · funext i
    simp [hΓ]
  · funext i
    show _ = x i
    rw [show x i = c 0 i by rw [c.source]]
    simp [hΓ]
  · rintro s t (rfl | rfl) <;> funext i
    · show (((1 - (s : ℝ)) * Γ i 0 + (s : ℝ) * Γ i 0 : ℝ) : AddCircle (1 : ℝ)) = c 0 i
      rw [← hΓ]
      congr 1
      ring
    · show (((1 - (s : ℝ)) * Γ i 1 + (s : ℝ) * Γ i 0 : ℝ) : AddCircle (1 : ℝ)) = c 1 i
      rw [← hΓ, hend]
      congr 1
      ring

/-- The shear of the torus along the integer vector `v`: `x ↦ x + (x × v) v`. -/
def torusShear (v : Fin 2 → ℤ) : FlatTorus 2 ≃ₜ FlatTorus 2 where
  toFun q i := q i + v i • (v 1 • q 0 - v 0 • q 1)
  invFun q i := q i - v i • (v 1 • q 0 - v 0 • q 1)
  left_inv q := by
    funext i
    module
  right_inv q := by
    funext i
    module
  continuous_toFun := continuous_pi fun i => by
    have h : ∀ j : Fin 2, Continuous fun q : FlatTorus 2 => q j := fun j =>
      (torusCoord j).continuous
    fun_prop
  continuous_invFun := continuous_pi fun i => by
    have h : ∀ j : Fin 2, Continuous fun q : FlatTorus 2 => q j := fun j =>
      (torusCoord j).continuous
    fun_prop

/-- A map of the torus that is linear in integer coordinates acts so on the turns. -/
theorem turnsHom_map_linear (φ : C(FlatTorus 2, FlatTorus 2)) (B : Fin 2 → Fin 2 → ℤ)
    (hφ : ∀ q i, φ q i = B i 0 • q 0 + B i 1 • q 1) {x : FlatTorus 2}
    (c : Concat (FlatTorus 2) x) (i : Fin 2) :
    Multiplicative.toAdd (turnsHom (φ x) i (Concat.map φ rfl c)) =
      B i 0 * Multiplicative.toAdd (turnsHom x 0 c) +
        B i 1 * Multiplicative.toAdd (turnsHom x 1 c) := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, Concat.mk p = c :=
    ⟨Quotient.out (FundamentalGroup.toPath c.unop), congrArg MulOpposite.op (Quotient.out_eq _)⟩
  choose Γ hΓ hΓ1 using fun j => exists_lift_turnsHom j p
  rw [map_concat_mk]
  refine (congrArg Multiplicative.toAdd ((turnsHom_mk_eq_iff i _
    ⟨fun t => B i 0 * Γ 0 t + B i 1 * Γ 1 t, by fun_prop⟩ (fun t => ?_) _).2 ?_)).trans
      (toAdd_ofAdd _)
  · show ((B i 0 * Γ 0 t + B i 1 * Γ 1 t : ℝ) : AddCircle (1 : ℝ)) = φ (p t) i
    rw [hφ, ← hΓ, ← hΓ, AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_zsmul]
  · show _ = _
    simp only [ContinuousMap.coe_mk, hΓ1]
    push_cast
    ring

/-- Change of base point keeps the turns. -/
theorem turnsHom_basepointChange {x y : FlatTorus 2} (q : Path x y)
    (c : Concat (FlatTorus 2) x) (i : Fin 2) :
    turnsHom y i (Concat.basepointChange q c) = turnsHom x i c := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, Concat.mk p = c :=
    ⟨Quotient.out (FundamentalGroup.toPath c.unop), congrArg MulOpposite.op (Quotient.out_eq _)⟩
  have hb : Concat.basepointChange q (Concat.mk p) = Concat.mk (q.symm.trans (p.trans q)) := by
    apply MulOpposite.unop_injective
    rfl
  have h := AddCircle.fundamentalGroupEquiv_mulEquivOfPath (1 : ℝ)
    (q.map (torusCoord i).continuous) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (p.map (torusCoord i).continuous)))
  have e : ∀ {z : FlatTorus 2} (r : Path z z), turnsHom z i (Concat.mk r) =
      AddCircle.fundamentalGroupEquiv (1 : ℝ) (z i) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (r.map (torusCoord i).continuous))) := fun r => by
    show AddCircle.fundamentalGroupEquiv _ _ (FundamentalGroup.mapOfEq _ _ _) = _
    rw [Concat.mk, MulOpposite.unop_op, FundamentalGroup.mapOfEq_apply]
    rfl
  rw [hb, e, e, Path.map_trans, Path.map_trans]
  refine Eq.trans ?_ h
  rfl

/-- The action of a shear on the turns. -/
theorem turnsHom_torusShear (v : Fin 2 → ℤ) {x : FlatTorus 2} (c : Concat (FlatTorus 2) x)
    (i : Fin 2) :
    Multiplicative.toAdd (turnsHom (torusShear v x) i
        (Concat.map (torusShear v : C(FlatTorus 2, FlatTorus 2)) rfl c)) =
      Multiplicative.toAdd (turnsHom x i c) + v i *
        (v 1 * Multiplicative.toAdd (turnsHom x 0 c) -
          v 0 * Multiplicative.toAdd (turnsHom x 1 c)) := by
  refine (turnsHom_map_linear (torusShear v : C(FlatTorus 2, FlatTorus 2))
    (fun a b => (if a = b then 1 else 0) + v a * ![v 1, -v 0] b) (fun q a => ?_) c i).trans ?_
  · show q a + v a • (v 1 • q 0 - v 0 • q 1) = _
    fin_cases a <;> simp <;> module
  · fin_cases i <;> simp <;> ring

/-- The action of the inverse of a shear on the turns. -/
theorem turnsHom_torusShear_symm (v : Fin 2 → ℤ) {x : FlatTorus 2}
    (c : Concat (FlatTorus 2) x) (i : Fin 2) :
    Multiplicative.toAdd (turnsHom ((torusShear v).symm x) i
        (Concat.map ((torusShear v).symm : C(FlatTorus 2, FlatTorus 2)) rfl c)) =
      Multiplicative.toAdd (turnsHom x i c) - v i *
        (v 1 * Multiplicative.toAdd (turnsHom x 0 c) -
          v 0 * Multiplicative.toAdd (turnsHom x 1 c)) := by
  refine (turnsHom_map_linear ((torusShear v).symm : C(FlatTorus 2, FlatTorus 2))
    (fun a b => (if a = b then 1 else 0) - v a * ![v 1, -v 0] b) (fun q a => ?_) c i).trans ?_
  · show q a - v a • (v 1 • q 0 - v 0 • q 1) = _
    fin_cases a <;> simp <;> module
  · fin_cases i <;> simp <;> ring

end DefectTQFT.AGS
