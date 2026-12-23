/-
Generators of the fundamental group of a union of blocks.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UrysohnsLemma

/-!
# Generators of the group of a union of blocks

Let a connected union `W` of `b` blocks be glued along `k` pairs of rectangles.  Each pair gives a
map of `W` to the circle, which winds once across the first rectangle in one block and is constant
in the others.  A combination of these maps which winds zero times along all loops has a logarithm,
which differs from the obvious one on each block by an integer; so the combination is the
difference of the integers at the two blocks of each pair.  Hence a family of loops that
generates the fundamental group of `W` has `k - b + 1` members or more.

Route: the standard count of the first Betti number of a graph of contractible pieces, with maps
to the circle for cochains.

## Main results

* `SkeinStructure.Guts.Blocks.lt_add_of_closure_eq_top`
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.Blocks

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P W : Set X} {b k : ℕ}
  (B : Blocks P W b k)

/-- The quotient map from the blocks. -/
def blocksMap : C((_ : Fin b) × (closedBall (0 : ℂ) 1 × I), W) :=
  ⟨fun p => ⟨B.block p.1 p.2, B.iUnion_range.subset (mem_iUnion.2 ⟨p.1, p.2, rfl⟩)⟩,
    (continuous_sigma fun r => (B.block r).continuous).subtype_mk _⟩

/-- The union is a quotient of the blocks. -/
theorem isQuotientMap_blocksMap : IsQuotientMap B.blocksMap := by
  refine B.blocksMap.continuous.isClosedMap.isQuotientMap B.blocksMap.continuous fun w => ?_
  obtain ⟨r, p, hp⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset w.2)
  exact ⟨⟨r, p⟩, Subtype.ext hp⟩

omit [T2Space X] in
/-- On a block there is a function that is `1` on one arc of a pair and `0` on the other arcs. -/
theorem exists_bump (e : Fin k) :
    ∃ φ : C(closedBall (0 : ℂ) 1, ℝ), (∀ t, φ (B.arc (e, false) t) = 1) ∧
      ∀ j, j ≠ (e, false) → B.owner j = B.owner (e, false) → ∀ t, φ (B.arc j t) = 0 := by
  let Z := ⋃ j ∈ {j | j ≠ (e, false) ∧ B.owner j = B.owner (e, false)}, range (B.arc j)
  have hc : ∀ j, IsClosed (range (B.arc j)) := fun j =>
    (isCompact_range (continuous_rimArc _ _)).isClosed
  obtain ⟨φ, h0, h1, -⟩ := exists_continuous_zero_one_of_isClosed
    ((Set.toFinite _).isClosed_biUnion fun j _ => hc j : IsClosed Z) (hc (e, false))
    (disjoint_iUnion₂_left.2 fun j hj => B.disjoint_arcs hj.1 hj.2)
  exact ⟨φ, fun t => h1 ⟨t, rfl⟩, fun j hj hj' t => h0 (mem_biUnion ⟨hj, hj'⟩ ⟨t, rfl⟩)⟩

include B in
/-- **A generating family of the group of `k` glued pairs of `b` blocks has more than `k - b`
members.** -/
theorem lt_add_of_closure_eq_top (hW : IsConnected W) (x₀ : W) {r : ℕ}
    (s : Fin r → FundamentalGroup W x₀) (hs : Subgroup.closure (range s) = ⊤) : k < b + r := by
  classical
  have hq := B.isQuotientMap_blocksMap
  have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1 × I) := by
    have : LocallyPathConnectedSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
    have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    infer_instance
  have : LocallyPathConnectedSpace W := hq.locallyPathConnectedSpace
  have : ConnectedSpace W := Subtype.connectedSpace hW
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  choose φ hφ1 hφ0 using B.exists_bump
  -- the maps to the circle
  let ψ : Fin k → Fin b → C(closedBall (0 : ℂ) 1, ℝ) := fun e i =>
    if i = B.owner (e, false) then φ e else 0
  have hψ : ∀ e j t, ψ e (B.owner j) (B.arc j t) = if j = (e, false) then 1 else 0 := by
    intro e j t
    by_cases hj : j = (e, false)
    · subst hj
      simp [ψ, hφ1]
    · by_cases hi : B.owner j = B.owner (e, false)
      · simp [ψ, hi, hj, hφ0 e j hj hi]
      · simp [ψ, hi, hj]
  let G : Fin k → C(Σ _ : Fin b, closedBall (0 : ℂ) 1 × I, Circle) := fun e =>
    ⟨fun p => Circle.exp (2 * Real.pi * ψ e p.1 p.2.1),
      continuous_sigma fun i => by fun_prop⟩
  have hfac : ∀ e, Function.FactorsThrough (G e) B.blocksMap := by
    rintro e ⟨i, p⟩ ⟨i', p'⟩ h
    rcases B.eq_of_block_eq i i' p p' (congrArg Subtype.val h) with
      ⟨rfl, rfl⟩ | ⟨j, t, rfl, hp, rfl, hp', -⟩
    · rfl
    · show Circle.exp (2 * Real.pi * ψ e _ p.1) = Circle.exp (2 * Real.pi * ψ e _ p'.1)
      rw [hp, hp']
      change Circle.exp (2 * Real.pi * ψ e _ (B.arc j t)) =
        Circle.exp (2 * Real.pi * ψ e _ (B.arc (otherArc j) t))
      rw [hψ, hψ]
      split_ifs <;> simp
  let u : Fin k → C(W, Circle) := fun e => hq.lift (G e) (hfac e)
  let deg : C(W, Circle) →* FundamentalGroup W x₀ →* Multiplicative ℤ :=
    MonoidHom.mk' (Bruschlinsky.loopDegree x₀) (Bruschlinsky.loopDegree_mul x₀)
  let Φ : (Fin k → ℤ) →ₗ[ℤ] (Fin r → ℤ) :=
    LinearMap.pi fun i => ∑ e, (Multiplicative.toAdd (deg (u e) (s i))) •
      (LinearMap.proj e : (Fin k → ℤ) →ₗ[ℤ] ℤ)
  let d : (Fin b → ℤ) →ₗ[ℤ] (Fin k → ℤ) :=
    LinearMap.pi fun e => (LinearMap.proj (B.owner (e, true)) : (Fin b → ℤ) →ₗ[ℤ] ℤ) -
      LinearMap.proj (B.owner (e, false))
  -- a combination that winds nowhere is a difference of integers
  have hker : LinearMap.ker Φ ≤ LinearMap.range d := by
    intro a ha
    let U : C(W, Circle) := ∏ e, u e ^ a e
    have hU : deg U = 1 := by
      refine MonoidHom.eq_of_eqOn_dense hs ?_
      rintro _ ⟨i, rfl⟩
      refine Multiplicative.toAdd.injective ?_
      have := congrFun (LinearMap.mem_ker.1 ha) i
      simp only [Φ, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
        LinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [MonoidHom.one_apply, toAdd_one, map_prod, MonoidHom.finsetProd_apply, toAdd_prod,
        ← this]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [map_zpow]
      show Multiplicative.toAdd ((deg (u e) ^ a e) (s i)) = _
      simp [mul_comm]
    obtain ⟨F, hF⟩ := Bruschlinsky.isNull_of_loopDegree_eq_one x₀ (show _ = 1 from hU)
    -- on each block the logarithm is the obvious one and an integer
    have hblock : ∀ i, ∃ n : ℤ, ∀ p, F (B.blocksMap ⟨i, p⟩) =
        2 * Real.pi * (∑ e, (a e : ℝ) * ψ e i p.1) + n * (2 * Real.pi) := by
      intro i
      let g : closedBall (0 : ℂ) 1 × I → ℝ := fun p =>
        2 * Real.pi * (∑ e, (a e : ℝ) * ψ e i p.1)
      have hexp : ∀ p, Circle.exp (F (B.blocksMap ⟨i, p⟩)) = Circle.exp (g p) := by
        intro p
        rw [← hF]
        have hu : ∀ e, u e (B.blocksMap ⟨i, p⟩) = G e ⟨i, p⟩ := fun e =>
          ContinuousMap.congr_fun (hq.lift_comp (G e) (hfac e)) ⟨i, p⟩
        simp only [U, g, ContinuousMap.prod_apply, Finset.mul_sum]
        rw [show Circle.exp (∑ e, 2 * Real.pi * ((a e : ℝ) * ψ e i p.1)) =
            ∏ e, Circle.exp (2 * Real.pi * ((a e : ℝ) * ψ e i p.1)) from
          (congrArg Additive.toMul (map_sum Circle.expHom _ _)).trans (toMul_sum _ _)]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [ContinuousMap.zpow_apply, hu, show 2 * Real.pi * ((a e : ℝ) * ψ e i p.1) =
          (a e : ℝ) * (2 * Real.pi * ψ e i p.1) by ring, ← zsmul_eq_mul, Circle.exp_zsmul]
        rfl
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        Subtype.preconnectedSpace (convex_closedBall 0 1).isPreconnected
      let o : closedBall (0 : ℂ) 1 × I := (⟨0, by simp⟩, 0)
      obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hexp o)
      refine ⟨n, congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq ?_ ?_ ?_ o hn)⟩
      · exact F.continuous.comp (hq.continuous.comp continuous_sigmaMk)
      · fun_prop
      · funext p
        simp only [Function.comp_apply]
        rw [hexp, Circle.exp_eq_exp]
        exact ⟨-n, by simp only [g]; push_cast; ring⟩
    choose n hn using hblock
    refine ⟨n, funext fun e => ?_⟩
    have h0 : B.blocksMap ⟨B.owner (e, false), (B.arc (e, false) 0, 0)⟩ = B.blocksMap
        ⟨B.owner (e, true), (B.arc (e, true) 0, turnHeight (B.flip e) 0)⟩ :=
      Subtype.ext (B.glue (e, false) 0 0)
    have := congrArg F h0
    rw [hn, hn] at this
    simp only [hψ, Prod.mk.injEq, Bool.true_eq_false, and_false, if_false, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, and_true, Finset.sum_const_zero,
      zero_add] at this
    have h' : (a e : ℝ) + n (B.owner (e, false)) = n (B.owner (e, true)) :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    simp only [d, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply]
    rw [sub_eq_iff_eq_add]
    exact_mod_cast h'.symm
  -- counting
  have key : ∀ {n m : ℕ} (f : (Fin n → ℤ) →ₗ[ℤ] (Fin m → ℤ)),
      Module.finrank ℤ (LinearMap.range f) + Module.finrank ℤ (LinearMap.ker f) = n := fun f => by
    rw [← f.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h1 := key Φ
  have h2 := key d
  have h3 : 1 ≤ Module.finrank ℤ (LinearMap.ker d) := by
    have hb : Nonempty (Fin b) := by
      obtain ⟨r, -⟩ := mem_iUnion.1 (B.iUnion_range.symm.subset x₀.2)
      exact ⟨r⟩
    refine Submodule.one_le_finrank_iff.2 fun hbot => ?_
    have hone : (fun _ : Fin b => (1 : ℤ)) ∈ LinearMap.ker d := by
      ext e
      simp [d]
    rw [hbot, Submodule.mem_bot] at hone
    exact one_ne_zero (congrFun hone hb.some)
  have h4 := Submodule.finrank_mono hker
  have h5 := Submodule.finrank_le (LinearMap.range Φ)
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h5
  omega

end SkeinStructure.Guts.Blocks

end
