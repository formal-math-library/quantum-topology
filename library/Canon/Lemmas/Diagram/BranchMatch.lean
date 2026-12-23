/-
Two plane diagrams with the same branches along an arc: the arc is run through by both.
-/
import Canon.Lemmas.Diagram.PlaneMovie
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Arcs common to two plane diagrams

Let every point of an arc of the plane diagram `D` be a point of the plane diagram `D'`, passed in
the same direction (`Diagram.PlaneDiagram.SameBranch`).  Then the arc is an arc of one curve of
`D'`: there is a continuous, strictly increasing change of parameter from the arc of `D` to this
curve of `D'` (`Diagram.PlaneDiagram.exists_strictMonoOn_sameBranch`).

The points of the circles of `D'` are told apart by their images together with their unit
tangent vectors (`Diagram.PlaneDiagram.sameParam_of_deriv_eq_smul`), so the map
`Diagram.PlaneDiagram.unitBranch` embeds the circles of `D'` in the plane times the plane.  The
point of `D'` at a point of the arc therefore depends continuously on the parameter of the arc:
it stays on one curve of `D'`, and its parameter lifts from the circle to the line.  The lift
increases because both curves advance along their common tangent.
-/

open Set
open scoped ContDiff unitInterval

/-- A continuous function on a closed interval which, to the right of every point and arbitrarily
close to it, takes a larger value than at the point, is strictly increasing. -/
theorem strictMonoOn_Icc_of_forall_exists_lt {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b))
    (h : ∀ x ∈ Ico a b, ∀ y ∈ Ioc x b, ∃ z ∈ Ioc x y, f x < f z) : StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxy.le)
    (hf.mono (Icc_subset_Icc hx.1 hy.2))
  have key : ∀ m' ∈ Icc x y, IsMaxOn f (Icc x y) m' → m' = y := by
    intro m' hm' hmax'
    by_contra hne
    have hlt : m' < y := lt_of_le_of_ne hm'.2 hne
    obtain ⟨z, hz, hfz⟩ := h m' ⟨hx.1.trans hm'.1, hlt.trans_le hy.2⟩ y ⟨hlt, hy.2⟩
    exact absurd (hmax' ⟨hm'.1.trans hz.1.le, hz.2⟩) (not_le.2 hfz)
  have hmy := key m hm hmax
  subst hmy
  by_contra hnot
  have hxmax : IsMaxOn f (Icc x m) x := fun z hz => (hmax hz).trans (not_lt.1 hnot)
  exact hxy.ne (key x ⟨le_rfl, hxy.le⟩ hxmax)

namespace Diagram

namespace PlaneDiagram

variable {n n' : ℕ}

/-- Two parameter points of a plane diagram with the same image and tangent vectors that are
positive multiples of each other are the same point of the circles. -/
theorem sameParam_of_deriv_eq_smul (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) {c : ℝ} (hc : 0 < c) (hd : deriv (D i) s = c • deriv (D j) t) :
    SameParam i j s t := by
  by_contra hne
  have hli := D.transversal h hne
  rw [LinearIndependent.pair_iff] at hli
  have h1 := hli 1 (-c) (by rw [hd]; simp)
  exact hc.ne' (neg_eq_zero.1 h1.2)

/-- The point and the unit tangent vector of the `i`-th curve of a plane diagram at the
parameter `t`. -/
noncomputable def unitBranch (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (D i t, ‖deriv (D i) t‖⁻¹ • deriv (D i) t)

/-- The tangent vector of a curve of a plane diagram is continuous. -/
theorem continuous_deriv (D : PlaneDiagram n) (i : Fin n) : Continuous (deriv (D i)) :=
  ContDiff.continuous_deriv (D.contDiff i) (by simp)

/-- The tangent vector of a curve of a plane diagram has period `2π`. -/
theorem periodic_deriv (D : PlaneDiagram n) (i : Fin n) :
    Function.Periodic (deriv (D i)) (2 * Real.pi) := by
  intro t
  have h := deriv_comp_add_const (D i) (2 * Real.pi) t
  rw [← h]
  congr 1
  funext s
  exact D.periodic i s

/-- The point and the unit tangent vector of a curve of a plane diagram depend continuously on
the parameter. -/
theorem continuous_unitBranch (D : PlaneDiagram n) (i : Fin n) : Continuous (D.unitBranch i) :=
  (ContDiff.continuous (D.contDiff i)).prodMk
    (((D.continuous_deriv i).norm.inv₀ fun t => norm_ne_zero_iff.2 (D.deriv_ne_zero i t)).smul
      (D.continuous_deriv i))

/-- The point and the unit tangent vector of a curve of a plane diagram have period `2π`. -/
theorem periodic_unitBranch (D : PlaneDiagram n) (i : Fin n) :
    Function.Periodic (D.unitBranch i) (2 * Real.pi) := by
  intro t
  simp only [unitBranch, D.periodic i t, D.periodic_deriv i t]

/-- Two branches pass through the same point in the same direction exactly when they have the
same point and the same unit tangent vector. -/
theorem sameBranch_iff_unitBranch_eq (D : PlaneDiagram n) (D' : PlaneDiagram n') (i : Fin n)
    (s : ℝ) (j : Fin n') (t : ℝ) :
    D.SameBranch D' i s j t ↔ D'.unitBranch j t = D.unitBranch i s := by
  have hv : ‖deriv (D i) s‖ ≠ 0 := norm_ne_zero_iff.2 (D.deriv_ne_zero i s)
  have hw : ‖deriv (D' j) t‖ ≠ 0 := norm_ne_zero_iff.2 (D'.deriv_ne_zero j t)
  constructor
  · rintro ⟨h1, c, hc, h2⟩
    refine Prod.ext h1 ?_
    show ‖deriv (D' j) t‖⁻¹ • deriv (D' j) t = ‖deriv (D i) s‖⁻¹ • deriv (D i) s
    rw [h2, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_assoc,
      mul_comm _ c, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  · intro h
    have h1 : D' j t = D i s := congrArg Prod.fst h
    have h2 : ‖deriv (D' j) t‖⁻¹ • deriv (D' j) t = ‖deriv (D i) s‖⁻¹ • deriv (D i) s :=
      congrArg Prod.snd h
    refine ⟨h1, ‖deriv (D' j) t‖ * ‖deriv (D i) s‖⁻¹,
      mul_pos (lt_of_le_of_ne (norm_nonneg _) hw.symm)
        (inv_pos.2 (lt_of_le_of_ne (norm_nonneg _) hv.symm)), ?_⟩
    rw [← smul_smul, ← h2, smul_smul, mul_inv_cancel₀ hw, one_smul]

/-- If the arc of `D` over a set `S` of parameters is run through by the curve `j` of `D'` in the
same direction along a change of parameter `ψ` continuous at `s₁`, then `ψ` takes larger values
at the points of `S` just after `s₁`. -/
theorem exists_forall_lt_of_sameBranch (D : PlaneDiagram n) (D' : PlaneDiagram n') {i : Fin n}
    {j : Fin n'} {ψ : ℝ → ℝ} {S : Set ℝ} {s₁ : ℝ} (hs₁ : s₁ ∈ S)
    (hψ : ContinuousWithinAt ψ S s₁) (hb : ∀ s ∈ S, D.SameBranch D' i s j (ψ s)) :
    ∃ ε > 0, ∀ s ∈ S, s₁ < s → s < s₁ + ε → ψ s₁ < ψ s := by
  obtain ⟨v, hv⟩ : ∃ v, v = deriv (D i) s₁ := ⟨_, rfl⟩
  have hv0 : v ≠ 0 := hv ▸ D.deriv_ne_zero i s₁
  -- the coordinate along the tangent vector at `s₁`, on the two curves
  have ha : ∀ s, HasDerivAt (fun x => inner ℝ v (D i x)) (inner ℝ v (deriv (D i) s)) s :=
    fun s => (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s
      (ContDiff.differentiable (D.contDiff i) (by simp) s).hasDerivAt
  have hb' : ∀ t, HasDerivAt (fun x => inner ℝ v (D' j x)) (inner ℝ v (deriv (D' j) t)) t :=
    fun t => (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t
      (ContDiff.differentiable (D'.contDiff j) (by simp) t).hasDerivAt
  have ha0 : 0 < inner ℝ v (deriv (D i) s₁) := by
    rw [← hv]
    exact real_inner_self_pos.2 hv0
  obtain ⟨-, c, hc, hcd⟩ := hb s₁ hs₁
  have hb0 : 0 < inner ℝ v (deriv (D' j) (ψ s₁)) := by
    rw [hcd, inner_smul_right]
    exact mul_pos hc ha0
  have hca : Continuous fun s => inner ℝ v (deriv (D i) s) :=
    continuous_const.inner (D.continuous_deriv i)
  have hcb : Continuous fun t => inner ℝ v (deriv (D' j) t) :=
    continuous_const.inner (D'.continuous_deriv j)
  obtain ⟨ε₁, hε₁, h1⟩ :=
    Metric.eventually_nhds_iff.1 (hca.continuousAt.eventually (lt_mem_nhds ha0))
  obtain ⟨ε₂, hε₂, h2⟩ :=
    Metric.eventually_nhds_iff.1 (hcb.continuousAt.eventually (lt_mem_nhds hb0))
  obtain ⟨ε₃, hε₃, h3⟩ := Metric.continuousWithinAt_iff.1 hψ ε₂ hε₂
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, fun s hs hs1 hs2 => ?_⟩
  have hmonoA : StrictMonoOn (fun x => inner ℝ v (D i x)) (Ioo (s₁ - ε₁) (s₁ + ε₁)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x _ => (ha x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ioo] at hx
        rw [(ha x).deriv]
        exact h1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hmonoB : StrictMonoOn (fun x => inner ℝ v (D' j x)) (Ioo (ψ s₁ - ε₂) (ψ s₁ + ε₂)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x _ => (hb' x).continuousAt.continuousWithinAt) fun x hx => by
        rw [interior_Ioo] at hx
        rw [(hb' x).deriv]
        exact h2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hlt : inner ℝ v (D i s₁) < inner ℝ v (D i s) :=
    hmonoA ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [min_le_left ε₁ ε₃]⟩ hs1
  rw [← (hb s₁ hs₁).1, ← (hb s hs).1] at hlt
  have hψs : ψ s ∈ Ioo (ψ s₁ - ε₂) (ψ s₁ + ε₂) := by
    have h4 := h3 hs (by rw [Real.dist_eq, abs_lt]; constructor <;>
      linarith [min_le_right ε₁ ε₃])
    rw [Real.dist_eq, abs_lt] at h4
    constructor <;> linarith [h4.1, h4.2]
  exact (hmonoB.lt_iff_lt ⟨by linarith, by linarith⟩ hψs).1 hlt

/-- **Common arcs.**  Let every point of the arc `[u, u + δ]` of the `i`-th curve of `D` be a
point of `D'` passed in the same direction, the first one at the parameter `t₀` of the `j₀`-th
curve of `D'`.  Then the whole arc lies on the `j₀`-th curve of `D'`, and is run through by it
in the same direction: there is a continuous strictly increasing function `ψ` on `[u, u + δ]`
with `ψ u = t₀` such that the point of parameter `s` of the arc is the point of parameter `ψ s`
of the `j₀`-th curve of `D'`, passed in the same direction. -/
theorem exists_strictMonoOn_sameBranch (D : PlaneDiagram n) (D' : PlaneDiagram n') {i : Fin n}
    {u δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ s ∈ Icc u (u + δ), ∃ j t, D.SameBranch D' i s j t)
    {j₀ : Fin n'} {t₀ : ℝ} (h₀ : D.SameBranch D' i u j₀ t₀) :
    ∃ ψ : ℝ → ℝ, ψ u = t₀ ∧ ContinuousOn ψ (Icc u (u + δ)) ∧ StrictMonoOn ψ (Icc u (u + δ)) ∧
      ∀ s ∈ Icc u (u + δ), D.SameBranch D' i s j₀ (ψ s) := by
  -- an arc that is a point
  rcases hδ.eq_or_lt with rfl | hδ
  · refine ⟨fun _ => t₀, rfl, continuousOn_const, ?_, ?_⟩
    · rw [add_zero, Icc_self]
      exact subsingleton_singleton.strictMonoOn _
    · intro s hs
      rw [add_zero, Icc_self] at hs
      rw [mem_singleton_iff.1 hs]
      exact h₀
  -- the points and unit tangents of `D'` embed the circles of `D'`
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let Φ : Fin n' × AddCircle (2 * Real.pi) →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun x => (D'.periodic_unitBranch x.1).lift x.2
  have hΦc : Continuous Φ := continuous_prod_of_discrete_left.2 fun j =>
    continuous_coinduced_dom.2 (D'.continuous_unitBranch j)
  have hΦi : Function.Injective Φ := by
    rintro ⟨j, x⟩ ⟨j', x'⟩ hxx
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective x'
    obtain ⟨h1, c, hc, h2⟩ := (sameBranch_iff_unitBranch_eq D' D' j' t' j t).2 hxx
    obtain ⟨rfl, k, hk⟩ := D'.sameParam_of_deriv_eq_smul h1 hc h2
    refine Prod.ext rfl ?_
    show (t : AddCircle (2 * Real.pi)) = t'
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by rw [hk, zsmul_eq_mul]⟩
  have hΦ := hΦc.isClosedEmbedding hΦi
  -- the point of `D'` at each point of the arc, as a continuous map
  have hex : ∀ x : I, ∃ y, Φ y = D.unitBranch i (u + δ * x) := by
    intro x
    obtain ⟨j, t, hjt⟩ := h (u + δ * x)
      ⟨by nlinarith [x.2.1], by nlinarith [x.2.2]⟩
    exact ⟨(j, (t : AddCircle (2 * Real.pi))),
      (sameBranch_iff_unitBranch_eq D D' i _ j t).1 hjt⟩
  choose P hP using hex
  have hPc : Continuous P := by
    rw [hΦ.isEmbedding.continuous_iff]
    have : Φ ∘ P = fun x : I => D.unitBranch i (u + δ * x) := funext hP
    rw [this]
    exact (D.continuous_unitBranch i).comp (by fun_prop)
  have hP0 : P 0 = (j₀, (t₀ : AddCircle (2 * Real.pi))) := by
    apply hΦi
    rw [hP 0]
    have h1 : D'.unitBranch j₀ t₀ = D.unitBranch i u :=
      (sameBranch_iff_unitBranch_eq D D' i u j₀ t₀).1 h₀
    have h2 : u + δ * ((0 : I) : ℝ) = u := by simp
    rw [h2]
    exact h1.symm
  have hP1 : ∀ x, (P x).1 = j₀ := fun x => by
    have := PreconnectedSpace.constant inferInstance (continuous_fst.comp hPc) (x := x) (y := 0)
    simpa [hP0] using this
  -- the lift of the parameter of `D'` to the line
  obtain ⟨Γ, hΓ, hΓ0⟩ := (AddCircle.isCoveringMap_coe (2 * Real.pi)).exists_path_lifts
    ⟨fun x => (P x).2, continuous_snd.comp hPc⟩ t₀ (by simp [hP0])
  have hΓb : ∀ x : I, D.SameBranch D' i (u + δ * x) j₀ (Γ x) := by
    intro x
    rw [sameBranch_iff_unitBranch_eq, ← hP x]
    have h2 : ((Γ x : ℝ) : AddCircle (2 * Real.pi)) = (P x).2 := congrFun hΓ x
    show Φ (j₀, ((Γ x : ℝ) : AddCircle (2 * Real.pi))) = Φ (P x)
    rw [h2, ← hP1 x]
  -- the change of parameter
  have hmem : ∀ s ∈ Icc u (u + δ), (s - u) / δ ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) hδ.le, (div_le_one hδ).2 (by linarith [hs.2])⟩
  have hψb : ∀ s ∈ Icc u (u + δ),
      D.SameBranch D' i s j₀ (Γ (projIcc 0 1 zero_le_one ((s - u) / δ))) := by
    intro s hs
    rw [projIcc_of_mem zero_le_one (hmem s hs)]
    have h1 : D.SameBranch D' i (u + δ * ((s - u) / δ)) j₀ (Γ ⟨(s - u) / δ, hmem s hs⟩) :=
      hΓb ⟨(s - u) / δ, hmem s hs⟩
    have h2 : u + δ * ((s - u) / δ) = s := by
      field_simp
      ring
    rwa [h2] at h1
  have hψc : Continuous fun s : ℝ => Γ (projIcc 0 1 zero_le_one ((s - u) / δ)) :=
    Γ.continuous.comp (continuous_projIcc.comp (by fun_prop))
  refine ⟨fun s => Γ (projIcc 0 1 zero_le_one ((s - u) / δ)), ?_, hψc.continuousOn, ?_, hψb⟩
  · show Γ (projIcc 0 1 zero_le_one ((u - u) / δ)) = t₀
    have h1 : projIcc (0 : ℝ) 1 zero_le_one ((u - u) / δ) = 0 := by
      rw [sub_self, zero_div]
      exact projIcc_left zero_le_one
    rw [h1, hΓ0]
  · refine strictMonoOn_Icc_of_forall_exists_lt hψc.continuousOn fun x hx y hy => ?_
    obtain ⟨ε, hε, hlt⟩ := exists_forall_lt_of_sameBranch D D' (mem_Icc_of_Ico hx)
      hψc.continuousWithinAt hψb
    refine ⟨min y (x + ε / 2), ⟨lt_min hy.1 (by linarith), min_le_left _ _⟩, ?_⟩
    exact hlt _ ⟨hx.1.trans (le_min hy.1.le (by linarith)), (min_le_left _ _).trans hy.2⟩
      (lt_min hy.1 (by linarith)) ((min_le_right _ _).trans_lt (by linarith))

end PlaneDiagram

end Diagram
