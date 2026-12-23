/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.LocalHomeomorph
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-!
# Closed curves in the punctured torus as maps of the circle

A closed curve in the punctured torus is a continuous map of the circle into the torus `ℝ² / ℤ²`
that misses `0`.  Every such map is covered by a lift `γ : ℝ → ℝ × ℝ` as in
`BorderedFloer.IsClosedCurve`, every such lift covers a map of the circle, and two lifts are freely
homotopic exactly when the two maps of the circle are homotopic.

## Main results

* `BorderedFloer.PuncturedTorus.isClosedCurve_iff_circleMap`
* `BorderedFloer.PuncturedTorus.exists_isClosedCurve_circleMap`
* `BorderedFloer.PuncturedTorus.isFreelyHomotopic_iff_circleMap`
-/

open Set Function Manifold
open scoped unitInterval Real

noncomputable section

namespace BorderedFloer.PuncturedTorus

/-- The covering of the torus `ℝ² / ℤ²` by the plane. -/
def toTorus (x : ℝ × ℝ) : FlatTorus 2 :=
  FlatTorus.proj !₂[x.1, x.2]

/-- The plane covers the torus. -/
theorem isCoveringMap_toTorus : IsCoveringMap toTorus := by
  have h := ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap
    (AddCircle.isCoveringMap_coe (1 : ℝ))).homeomorph_comp
      (Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).symm
  have e : (⇑(Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).symm ∘
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (↑) : ℝ × ℝ → FlatTorus 2) = toTorus := by
    funext x i
    fin_cases i <;> rfl
  exact e ▸ h

/-- Two points of the plane lie over one point exactly when they differ by a lattice vector. -/
theorem toTorus_eq_iff {x y : ℝ × ℝ} : toTorus x = toTorus y ↔ ∃ p, y = x + latticePoint p := by
  refine FlatTorus.proj_eq_proj_iff.trans ⟨fun h => ?_, fun ⟨p, hp⟩ i => ?_⟩
  · obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    exact ⟨(m, n), Prod.ext (eq_add_of_sub_eq' hm) (eq_add_of_sub_eq' hn)⟩
  · subst hp
    fin_cases i
    · exact ⟨p.1, by simp [latticePoint]⟩
    · exact ⟨p.2, by simp [latticePoint]⟩

/-- The origin lies over the puncture. -/
theorem toTorus_zero : toTorus 0 = 0 := by
  funext i
  fin_cases i <;> exact QuotientAddGroup.mk_zero _

/-- The points over the puncture are the points of the lattice. -/
theorem toTorus_ne_zero_iff {x : ℝ × ℝ} : toTorus x ≠ 0 ↔ ∀ p, x ≠ latticePoint p := by
  rw [← toTorus_zero, ← not_exists, not_iff_not, eq_comm, toTorus_eq_iff]
  simp

/-- Two lifts of one map of a connected space differ by a lattice vector. -/
theorem exists_latticePoint_of_toTorus_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    [Nonempty A] {f g : A → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a, toTorus (f a) = toTorus (g a)) : ∃ p, ∀ a, g a = f a + latticePoint p := by
  let a₀ : A := Classical.arbitrary A
  obtain ⟨p, hp⟩ := toTorus_eq_iff.1 (h a₀)
  exact ⟨p, congrFun (isCoveringMap_toTorus.eq_of_comp_eq hg (hf.add continuous_const)
    (funext fun a => (h a).symm.trans (toTorus_eq_iff.2 ⟨p, rfl⟩)) a₀ hp)⟩

/-- The points of the line over one point of the circle differ by integers. -/
theorem circleExp_eq_iff {s t : ℝ} :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ ∃ n : ℤ, s = t + n := by
  refine Circle.exp_eq_exp.trans (exists_congr fun n => ?_)
  rw [mul_comm (n : ℝ), ← mul_add, mul_right_inj' Real.two_pi_pos.ne']

/-- The circle is a quotient of the line. -/
theorem isOpenQuotientMap_circleExp : IsOpenQuotientMap fun t : ℝ => Circle.exp (2 * π * t) where
  surjective z := by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact ⟨t / (2 * π), congrArg Circle.exp (mul_div_cancel₀ t Real.two_pi_pos.ne')⟩
  continuous := by fun_prop
  isOpenMap := (isLocalDiffeomorph_circleExp_mul (n := 1) Real.two_pi_pos.ne').isOpenMap

variable {γ γ' : ℝ → ℝ × ℝ}

/-- **Closed curves in the punctured torus.**  A map of the line into the plane is the lift of a
closed curve exactly when it covers a map of the circle into the punctured torus. -/
theorem isClosedCurve_iff_circleMap (hγ : Continuous γ) :
    IsClosedCurve γ ↔ ∃ c : C(Circle, {x : FlatTorus 2 // x ≠ 0}),
      ∀ t, (c (Circle.exp (2 * π * t))).1 = FlatTorus.proj !₂[(γ t).1, (γ t).2] := by
  constructor
  · rintro ⟨-, ⟨p, hp⟩, h⟩
    have hq := isOpenQuotientMap_circleExp.isQuotientMap
    let g : C(ℝ, {x : FlatTorus 2 // x ≠ 0}) :=
      ⟨fun t => ⟨toTorus (γ t), toTorus_ne_zero_iff.2 (h t)⟩,
        (isCoveringMap_toTorus.continuous.comp hγ).subtype_mk _⟩
    have hg : FactorsThrough g fun t : ℝ => Circle.exp (2 * π * t) := fun s t hst => by
      obtain ⟨n, rfl⟩ := circleExp_eq_iff.1 hst
      refine Subtype.ext (toTorus_eq_iff.2 ⟨-(n • p), ?_⟩)
      rw [apply_add_intCast hp, latticePoint_neg, latticePoint_zsmul, add_neg_cancel_right]
    exact ⟨hq.lift (f := ⟨_, hq.continuous⟩) g hg, fun t => congrArg Subtype.val
      (DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) g hg) t)⟩
  · rintro ⟨c, hc⟩
    refine ⟨hγ, ?_, fun t => toTorus_ne_zero_iff.1 ((hc t).symm.trans_ne (c _).2)⟩
    refine exists_latticePoint_of_toTorus_eq hγ (hγ.comp (continuous_id.add continuous_const))
      fun t => ?_
    refine (hc t).symm.trans (Eq.trans ?_ (hc (t + 1)))
    rw [circleExp_eq_iff (s := t) (t := t + 1) |>.2 ⟨-1, by push_cast; ring⟩]

/-- Every closed curve in the punctured torus has a lift. -/
theorem exists_isClosedCurve_circleMap (c : C(Circle, {x : FlatTorus 2 // x ≠ 0})) :
    ∃ γ, IsClosedCurve γ ∧
      ∀ t, (c (Circle.exp (2 * π * t))).1 = FlatTorus.proj !₂[(γ t).1, (γ t).2] := by
  let g : C(ℝ, FlatTorus 2) := ⟨fun t => c (Circle.exp (2 * π * t)), by fun_prop⟩
  obtain ⟨z, hz⟩ := FlatTorus.proj_surjective (g 0)
  obtain ⟨γ, ⟨-, hγ⟩, -⟩ := isCoveringMap_toTorus.existsUnique_continuousMap_lifts g 0 (z 0, z 1)
    (by
      rw [← hz]
      refine congrArg FlatTorus.proj ?_
      ext i
      fin_cases i <;> rfl)
  have h (t) : (c (Circle.exp (2 * π * t))).1 = toTorus (γ t) := (congrFun hγ t).symm
  exact ⟨γ, (isClosedCurve_iff_circleMap γ.continuous).2 ⟨c, h⟩, h⟩

/-- **Free homotopies in the punctured torus.**  Two lifts are freely homotopic exactly when the
maps of the circle into the punctured torus that they cover are homotopic. -/
theorem isFreelyHomotopic_iff_circleMap (hγ : Continuous γ) (hγ' : Continuous γ')
    {c c' : C(Circle, {x : FlatTorus 2 // x ≠ 0})}
    (hc : ∀ t, (c (Circle.exp (2 * π * t))).1 = FlatTorus.proj !₂[(γ t).1, (γ t).2])
    (hc' : ∀ t, (c' (Circle.exp (2 * π * t))).1 = FlatTorus.proj !₂[(γ' t).1, (γ' t).2]) :
    IsFreelyHomotopic γ γ' ↔ c.Homotopic c' := by
  have hq : IsOpenQuotientMap fun q : I × ℝ => (q.1, Circle.exp (2 * π * q.2)) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_circleExp
  constructor
  · rintro ⟨F, p, hF, h, rfl, h1⟩
    have hq := hq.isQuotientMap
    let g : C(I × ℝ, {x : FlatTorus 2 // x ≠ 0}) :=
      ⟨fun q => ⟨toTorus (F q.1 q.2), toTorus_ne_zero_iff.2 ((h q.1 q.1.2).2 q.2)⟩,
        (isCoveringMap_toTorus.continuous.comp (hF.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))).subtype_mk _⟩
    have hg : FactorsThrough g fun q : I × ℝ => (q.1, Circle.exp (2 * π * q.2)) := by
      rintro ⟨u, s⟩ ⟨v, t⟩ hst
      simp only [Prod.mk.injEq] at hst
      obtain ⟨rfl, hst⟩ := hst
      obtain ⟨n, rfl⟩ := circleExp_eq_iff.1 hst
      obtain ⟨p, hp⟩ := (h u u.2).1
      refine Subtype.ext (toTorus_eq_iff.2 ⟨-(n • p), ?_⟩)
      rw [apply_add_intCast hp, latticePoint_neg, latticePoint_zsmul, add_neg_cancel_right]
    have key (u : I) (t : ℝ) : hq.lift (f := ⟨_, hq.continuous⟩) g hg (u, Circle.exp (2 * π * t)) =
      g (u, t) := DFunLike.congr_fun (hq.lift_comp (f := ⟨_, hq.continuous⟩) g hg) (u, t)
    refine ⟨⟨hq.lift (f := ⟨_, hq.continuous⟩) g hg, fun z => ?_, fun z => ?_⟩⟩
    · obtain ⟨t, rfl⟩ := isOpenQuotientMap_circleExp.surjective z
      exact (key 0 t).trans (Subtype.ext (hc t).symm)
    · obtain ⟨t, rfl⟩ := isOpenQuotientMap_circleExp.surjective z
      refine (key 1 t).trans (Subtype.ext (Eq.trans ?_ (hc' t).symm))
      exact (toTorus_eq_iff.2 ⟨p, h1 t⟩).symm
  · rintro ⟨H⟩
    let K : C(I × ℝ, FlatTorus 2) := ⟨fun q => H (q.1, Circle.exp (2 * π * q.2)), by fun_prop⟩
    have hK (t : ℝ) : K (0, t) = toTorus (γ t) :=
      (congrArg Subtype.val (H.apply_zero _)).trans (hc t)
    let F := isCoveringMap_toTorus.liftHomotopy K ⟨γ, hγ⟩ hK
    have hF (q : I × ℝ) : toTorus (F q) = K q :=
      congrFun (isCoveringMap_toTorus.liftHomotopy_lifts K ⟨γ, hγ⟩ hK) q
    obtain ⟨p, hp⟩ := exists_latticePoint_of_toTorus_eq hγ'
      (F.continuous.comp (continuous_const.prodMk continuous_id) : Continuous fun t : ℝ => F (1, t))
      fun t => (hc' t).symm.trans
        ((congrArg Subtype.val (H.apply_one _)).symm.trans (hF (1, t)).symm)
    refine ⟨fun u t => F (projIcc 0 1 zero_le_one u, t), p,
      F.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd),
      fun u hu => ?_, funext fun t => ?_, fun t => ?_⟩
    · exact ((isClosedCurve_iff_circleMap (F.continuous.comp (continuous_const.prodMk
        continuous_id))).2 ⟨⟨fun z => H (projIcc 0 1 zero_le_one u, z), by fun_prop⟩,
          fun t => (hF (_, t)).symm⟩).2
    · simp only [projIcc_left]
      exact isCoveringMap_toTorus.liftHomotopy_zero K ⟨γ, hγ⟩ hK t
    · simp only [projIcc_right]
      exact hp t

end BorderedFloer.PuncturedTorus
