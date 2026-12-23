import Canon.AlgebraicTopology.FundamentalGroupoid.LoopHolonomy
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusLoop

/-!
# Tests for the holonomy of a loop

The holonomy of a loop `L` with respect to a path `γ` is the class of the closed path that runs
once around `L`, carried to the base point along `γ` by Mathlib's change of base point.  A
constant loop has trivial holonomy, another choice of the path gives a conjugate element, and a
continuous map carries holonomies to holonomies.  On the circle the holonomy of the loop
`z ↦ zⁿ` is `n`, whatever the path: `1` for the circle run once in the direction of its
orientation and `-1` for the circle run backwards.  The same is computed on the open annulus,
which is the sphere without two marked points.

The library has a second way to attach group elements to a free loop, the relation
`FundamentalGroup.RepresentsLoop`; the last test shows that the elements it relates to a loop
are exactly the holonomies of the loop from the parameter `1`.
-/

namespace ContinuousMap

open unitInterval CategoryTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The closed path around a loop `L` from the parameter `t₀` is `s ↦ L (t₀ · exp (2πs))`. -/
theorem circlePath_apply (L : C(Circle, X)) (t₀ : Circle) (s : I) :
    L.circlePath t₀ s = L (t₀ * Circle.exp (2 * Real.pi * s)) :=
  rfl

/-- The holonomy of `L` with respect to `γ` is the class of the closed path around `L`, carried
from the point `L t₀` to the base point by Mathlib's change of base point along `γ` run
backwards. -/
theorem loopHolonomy_eq_mulEquivOfPath (L : C(Circle, X)) (t₀ : Circle) {x : X}
    (γ : Path x (L t₀)) :
    L.loopHolonomy t₀ γ = FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L.circlePath t₀))) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_mk, Path.symm_symm]
  rfl

/-- A constant loop has trivial holonomy. -/
theorem loopHolonomy_const (p : X) (t₀ : Circle) {x : X} (γ : Path x p) :
    (ContinuousMap.const Circle p).loopHolonomy t₀ γ = 1 := by
  exact (loopHolonomy_eq_mulEquivOfPath (ContinuousMap.const Circle p) t₀ γ).trans (map_one _)

/-- The holonomies of a loop with respect to two paths `γ` and `γ'` to the same point of the
loop are conjugate, by the class of the loop that runs along `γ` and back along `γ'`. -/
theorem loopHolonomy_eq_conj (L : C(Circle, X)) (t₀ : Circle) {x : X} (γ γ' : Path x (L t₀)) :
    L.loopHolonomy t₀ γ' =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ'.symm)) *
        L.loopHolonomy t₀ γ *
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ'.symm)))⁻¹ := by
  let g : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (L t₀) :=
    Path.Homotopic.Quotient.mk γ
  let g' : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (L t₀) :=
    Path.Homotopic.Quotient.mk γ'
  let l : FundamentalGroupoid.mk (L t₀) ⟶ FundamentalGroupoid.mk (L t₀) :=
    Path.Homotopic.Quotient.mk (L.circlePath t₀)
  have h : L.loopHolonomy t₀ γ = FundamentalGroup.fromArrow (g ≫ l ≫ Groupoid.inv g) := rfl
  have h' : L.loopHolonomy t₀ γ' = FundamentalGroup.fromArrow (g' ≫ l ≫ Groupoid.inv g') := rfl
  have hc : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ'.symm)) =
      FundamentalGroup.fromArrow (g ≫ Groupoid.inv g') := rfl
  rw [h, h', hc]
  show g' ≫ l ≫ Groupoid.inv g' =
    Groupoid.inv (g ≫ Groupoid.inv g') ≫ ((g ≫ l ≫ Groupoid.inv g) ≫ (g ≫ Groupoid.inv g'))
  simp

/-- The holonomies of a loop with respect to two paths to the same point of the loop are
conjugate. -/
theorem isConj_loopHolonomy (L : C(Circle, X)) (t₀ : Circle) {x : X} (γ γ' : Path x (L t₀)) :
    IsConj (L.loopHolonomy t₀ γ) (L.loopHolonomy t₀ γ') :=
  isConj_iff.2 ⟨_, (loopHolonomy_eq_conj L t₀ γ γ').symm⟩

/-- A continuous map `g` carries the holonomy of `L` with respect to `γ` to the holonomy of
`g ∘ L` with respect to `g ∘ γ`. -/
theorem map_loopHolonomy (g : C(X, Y)) (L : C(Circle, X)) (t₀ : Circle) {x : X}
    (γ : Path x (L t₀)) :
    FundamentalGroup.map g x (L.loopHolonomy t₀ γ) =
      (g.comp L).loopHolonomy t₀ (γ.map g.continuous) := by
  show Path.Homotopic.Quotient.mk ((γ.trans ((L.circlePath t₀).trans γ.symm)).map g.continuous) =
    Path.Homotopic.Quotient.mk ((γ.map g.continuous).trans
      (((g.comp L).circlePath t₀).trans (γ.map g.continuous).symm))
  rw [Path.map_trans, Path.map_trans, Path.map_symm]
  rfl

/-- On the circle, the holonomy of the loop `z ↦ zⁿ` is `n`, with respect to every path from
every base point: the loop runs `n` times around the circle in the direction of its
orientation. -/
theorem fundamentalGroupEquiv_loopHolonomy_zpowMap (n : ℤ) (a : ℝ) {x : Circle}
    (γ : Path x (Circle.zpowMap n (Circle.exp a))) :
    Circle.fundamentalGroupEquiv x ((Circle.zpowMap n).loopHolonomy (Circle.exp a) γ) =
      Multiplicative.ofAdd n := by
  rw [loopHolonomy_eq_mulEquivOfPath, Circle.fundamentalGroupEquiv_mulEquivOfPath]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
    ⟨fun s => n * (a + 2 * Real.pi * s), by fun_prop⟩ (fun s => ?_) n).2 ?_
  · show Circle.exp (n * (a + 2 * Real.pi * s)) =
      (Circle.exp a * Circle.exp (2 * Real.pi * s)) ^ n
    rw [← Circle.exp_add, ← Circle.exp_zsmul, zsmul_eq_mul]
  · simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero]
    ring

/-- The circle run once in the direction of its orientation has holonomy `1`. -/
theorem fundamentalGroupEquiv_loopHolonomy_id :
    Circle.fundamentalGroupEquiv (Circle.exp 0)
      ((Circle.zpowMap 1).loopHolonomy (Circle.exp 0)
        ((Path.refl (Circle.exp 0)).cast rfl (zpow_one _))) = Multiplicative.ofAdd 1 :=
  fundamentalGroupEquiv_loopHolonomy_zpowMap 1 0 _

/-- The loop `z ↦ (zⁿ, r)` of the open annulus `Circle × ℝ`. -/
noncomputable def annulusLoop (n : ℤ) (r : ℝ) : C(Circle, Circle × ℝ) :=
  (Circle.zpowMap n).prodMk (ContinuousMap.const Circle r)

/-- On the open annulus `Circle × ℝ`, the sphere without two marked points, the holonomy of the
loop `z ↦ (zⁿ, r)` is `n` with respect to every path from every base point. -/
theorem circleProdEquiv_loopHolonomy_annulusLoop (n : ℤ) (a r : ℝ) {x : Circle × ℝ}
    (γ : Path x (annulusLoop n r (Circle.exp a))) :
    FundamentalGroup.circleProdEquiv x.1 x.2 ((annulusLoop n r).loopHolonomy (Circle.exp a) γ) =
      Multiplicative.ofAdd n := by
  rw [FundamentalGroup.circleProdEquiv_apply, map_loopHolonomy]
  exact fundamentalGroupEquiv_loopHolonomy_zpowMap n a (γ.map continuous_fst)

/-- The closed path around a loop `L` from the parameter `1` is the based loop
`FundamentalGroup.circleLoop L`. -/
theorem circlePath_one (L : C(Circle, X)) : L.circlePath 1 = FundamentalGroup.circleLoop L := by
  ext s
  simp [circlePath, FundamentalGroup.circleLoop]

/-- An element `g` of the fundamental group represents the free loop `L`, in the sense of
`FundamentalGroup.RepresentsLoop`, exactly when it is the holonomy of `L` from the parameter
`1` with respect to some path from the base point. -/
theorem representsLoop_iff_exists_loopHolonomy {x : X} (g : FundamentalGroup X x)
    (L : C(Circle, X)) :
    FundamentalGroup.RepresentsLoop g L ↔ ∃ q : Path x (L 1), L.loopHolonomy 1 q = g := by
  refine exists_congr fun q => ?_
  have h : L.loopHolonomy 1 q = (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop L))) := by
    rw [← circlePath_one]
    rfl
  rw [h, MulEquiv.symm_apply_eq]
  exact eq_comm

end ContinuousMap
